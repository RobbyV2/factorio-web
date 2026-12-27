const scope = new URL('..', location.href).href;
const find = (selector) => document.querySelector(selector);
const all = (selector) => document.querySelectorAll(selector);
const text = (name, value) => { for (const e of all(`[data-text=${name}]`)) e.textContent = value; };
const gb = (bytes) => {
  const [unit, scale] = bytes >= 1e9 ? ['GB', 1e9] : bytes >= 1e6 ? ['MB', 1e6] : ['KB', 1e3];
  const value = bytes / scale;
  return `${unit == 'GB' && value < 10 ? value.toFixed(1) : Math.ceil(value)} ${unit}`;
};
const clock = (seconds) => `${Math.floor(seconds / 60)}:${String(Math.floor(seconds % 60)).padStart(2, '0')}`;

function show(state) {
  document.body.dataset.state = state;
  for (const e of all('[data-in]')) e.hidden = !e.dataset.in.split(' ').includes(state) || (e.dataset.text && !e.textContent);
}

// A shared memory of 16 GiB validates only with Memory64.
const bits = WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 5, 6, 1, 7, 0, 128, 128, 16])) ? 64 : 32;
// A compile takes up to 400 MB.
const count = Math.max(1, Math.min(navigator.hardwareConcurrency, navigator.deviceMemory ?? 8));
// The module, executable, objects and first caches. The archive data grows by 3%.
const made = 1.4e9;
const need = (archive) => archive.size * 1.03 + made;

let kit, tools, job, running;
const origin = (game, choice) => {
  const { compile, placement, files } = kit.kits[bits];
  return JSON.stringify([bits, kit.modules, compile, placement, files['libruntime.a'], kit.optimizations[game.version], choice.text]);
};
const files = new Map();

const own = encodeURIComponent(new URL(scope).pathname);
const storage = async (kind) => (await navigator.storage.getDirectory()).getDirectoryHandle(kind, { create: true });
const folder = async (create) => (await storage('.build')).getDirectoryHandle(own, { create });
const drop = async (kind) => (await storage(kind)).removeEntry(own, { recursive: true })
  .catch((e) => { if (e.name != 'NotFoundError') throw e; });

let saving = Promise.resolve();
// Firefox reports an error that leaves the callback as uncaught.
const alone = async (work) => {
  const error = await navigator.locks.request('factorio', { ifAvailable: true }, (lock) => (
    lock ? work().then(() => null, (e) => e).finally(() => saving) : new Error('Factorio is open in another tab. Close it first.')));
  if (error) throw error;
};

// Translation and unpacking can finish together. Drain pending writes before releasing the lock.
function saveJob() {
  const state = JSON.stringify(job);
  const write = saving.then(async () => {
    const writer = await (await (await folder(true)).getFileHandle('job.json', { create: true })).createWritable();
    await writer.write(state);
    await writer.close();
  });
  saving = write.catch(() => {});
  return write;
}

class Task {
  constructor(signal, progress) {
    signal?.throwIfAborted();
    this.worker = new Worker('worker.js');
    this.progress = progress;
    signal?.addEventListener('abort', () => this.worker.terminate(), { once: true });
  }

  run(call, ...args) {
    return new Promise((resolve, reject) => {
      this.worker.onmessage = ({ data }) => {
        if (data.error) reject(Object.assign(new Error(data.error), { name: data.name }));
        else if ('result' in data) resolve(data.result);
        else this.progress(data);
      };
      this.worker.onerror = (e) => reject(new Error(e.message || 'A build worker did not start.'));
      this.worker.postMessage({ call, args });
    });
  }

  static async once(signal, call, args, progress) {
    const task = new Task(signal, progress);
    try {
      return await task.run(call, ...args);
    } finally {
      task.worker.terminate();
    }
  }
}

const fetchTool = (name, signal) => Task.once(signal, 'download', [kit.modules[name]]);
const fwModule = () => (tools ??= fetchTool('fw.wasm').then((b) => WebAssembly.compile(b)).catch((e) => { tools = null; throw e; }));

function notice(e) {
  const dialog = find('dialog');
  dialog.querySelector('p').textContent = e.message;
  if (!dialog.open) dialog.showModal();
}

function describe({ file, game, error }, row) {
  const [dot, details, note] = [row.querySelector('.fui-lamp'), row.querySelector('dl'), row.querySelector('p')];
  row.querySelector('b').textContent = file.name;
  row.querySelector('.num').textContent = gb(file.size);
  details.replaceChildren();
  note.textContent = '';
  if (error) {
    dot.className = 'fui-lamp fui-error';
    note.textContent = error;
    return;
  }
  if (!game) return void (note.textContent = 'Reading the archive');
  const arm = game.arch == 'arm64';
  dot.className = arm && !game.headless ? 'fui-lamp fui-ok' : 'fui-lamp fui-error';
  for (const [name, value, bad] of [
    ['Game', game.headless ? 'Headless server' : title(game), game.headless],
    ['Version', game.version ?? 'Unknown'],
    ['Processor', game.arch, !arm],
  ]) {
    details.append(
      Object.assign(document.createElement('dt'), { textContent: name }),
      Object.assign(document.createElement('dd'), { textContent: value, className: bad ? 'no' : '' }),
    );
  }
  if (game.headless) note.textContent = 'A headless server has no graphics or sound and cannot be played.';
  else if (!arm) note.textContent = 'This is the build for Intel and AMD processors. The page translates arm64 code only, so download the Linux arm64 build of the same game.';
}

// The optimizations to build with, as fw.wasm lists them for a text
const chooser = { version: null, task: null, view: null, last: Promise.resolve() };
const named = ({ title, text }) => (title == 'Custom' ? text : `${title} (${text})`);

function option({ name, title, about }, type) {
  const label = find('#option').content.cloneNode(true).firstElementChild;
  Object.assign(label.querySelector('input'), { type, value: name, name: type == 'radio' ? 'preset' : '' });
  label.querySelector('b').textContent = title;
  label.querySelector('small').textContent = about;
  return label;
}

// `text` answers with the text to change to, from the one shown by then.
function choose(version, text) {
  const next = chooser.last.catch(() => {}).then(async () => {
    const fresh = chooser.version !== version;
    if (fresh) {
      chooser.task?.worker.terminate();
      Object.assign(chooser, { version: null, task: new Task(), view: null });
    }
    const view = await chooser.task.run('choose', await fwModule(), kit.optimizations[version], text(chooser.view?.text), bits);
    Object.assign(chooser, { version, view });
    if (fresh) {
      find('.presets').replaceChildren(...[...view.presets, { name: 'custom', title: 'Custom', about: '' }].map((row) => option(row, 'radio')));
      find('.presets input[value=custom]').disabled = true;
      find('.groups').replaceChildren(...view.groups.map((group) => {
        const part = document.createElement('div');
        part.setAttribute('role', 'group');
        part.setAttribute('aria-label', group.title);
        part.append(...[group, ...group.rows].map((row) => option(row, 'checkbox')));
        return part;
      }));
      find('.noticeable').replaceChildren(...view.groups.filter((group) => group.name == 'unsafe-relaxed').map((group) => option(group, 'checkbox')));
    }
    const rows = new Map([...view.presets, ...view.groups, ...view.groups.flatMap((group) => group.rows)].map((row) => [row.name, row]));
    rows.set('custom', { on: view.title == 'Custom' });
    for (const input of all('.option input')) {
      const { on, rows: single } = rows.get(input.value);
      const count = single?.filter((row) => row.on).length;
      input.checked = on;
      input.indeterminate = !on && count > 0;
      if (single) input.parentElement.querySelector('.num').textContent = `${count} of ${single.length}`;
    }
    find('.presets label:last-child').hidden = view.title != 'Custom';
    find('.written input').value = view.text;
    find('.choice [role=status]').textContent = view.note;
    localStorage.optimizations = view.text;
  });
  chooser.last = next;
  return next;
}

const title = ({ spaceAge }, version) => `Factorio${version ? ` ${version}` : ''}${spaceAge ? ' with Space Age' : ''}`;
const usable = () => [...files.values()].find(({ game }) => game?.arch == 'arm64' && !game.headless);

async function render() {
  const { quota = 0, usage = 0 } = await navigator.storage.estimate();
  if (running && !running.signal.aborted) return;
  const list = find('.files');
  list.replaceChildren(...[...files.values()].map((entry) => {
    const row = find('#file').content.cloneNode(true).firstElementChild;
    describe(entry, row);
    return row;
  }));
  const chosen = usable();
  if (!chosen) return show(files.size ? 'partial' : 'empty');
  const [space, free] = [chosen.file == job ? made : need(chosen.file), quota - usage];
  text('storage', `About ${gb(space)} of ${gb(free)} available`);
  find('progress').value = free > 0 ? Math.min(1, space / free) : 1;
  // The parts of a kept build are made with its choice.
  const kept = chosen.file == job;
  if (kept) text('choice', named(job.choice));
  else if (chooser.version !== (chosen.game.version ?? '')) {
    await choose(chosen.game.version ?? '', () => localStorage.optimizations ?? 'default');
    if (chosen != usable()) return;
  }
  show('ready');
  for (const e of all('.fixed')) e.hidden = !kept;
  find('.choice').hidden = kept;
}

async function add(list) {
  for (const file of list) {
    const entry = { file };
    files.set(file.name, entry);
    fwModule().then((module) => Task.once(null, 'identify', [module, file]).then(
      (game) => { entry.game = { ...game, spaceAge: file.name.includes('space-age') }; },
      (e) => {
        console.warn(`${file.name}: ${e.message}`);
        entry.error = 'This is not a complete Factorio .tar.xz archive for Linux.';
      },
    ), (e) => { entry.error = `This page did not load completely (${e.message}). Reload it to try again.`; }).then(() => {
      if (files.get(file.name) == entry && /empty|partial|ready/.test(document.body.dataset.state)) return render();
    }).catch(notice);
  }
  await render();
}

function mark(name, state, number) {
  const row = find(`[data-step=${name}]`);
  row.querySelector('.fui-lamp').className = state ? `fui-lamp fui-${state}` : 'fui-lamp';
  row.classList.toggle('wait', !state);
  if (number != null) row.querySelector('.num').textContent = number;
}

async function timed(name, work) {
  const start = performance.now();
  mark(name, 'warn');
  try {
    const result = await work();
    mark(name, 'ok', clock((performance.now() - start) / 1000));
    return result;
  } catch (e) {
    if (!running.signal.aborted) mark(name, 'error');
    throw Object.assign(e, { step: name });
  }
}

async function build(file, game, choice, signal, progress) {
  const once = (call, args, on) => Task.once(signal, call, args, on);
  const link = kit.kits[bits];
  const module = await fwModule();
  const archive = file == job ? job.archive : await once('fingerprint', [file, kit.modules['fw.wasm'][1]],
    ({ read }) => mark('unpack', 'warn', `Checking ${gb(read)} of ${gb(file.size)}`));
  const saved = await readJob();
  signal.throwIfAborted();
  if (file == job) {
    if (JSON.stringify(saved) != JSON.stringify(job)) {
      throw new Error('The saved build changed in another tab. Reload this page to continue.');
    }
  } else if (saved?.archive == archive && saved.name == file.name && saved.origin == origin(game, choice)) {
    job = saved;
  } else {
    await drop('.build');
    signal.throwIfAborted();
    job = { origin: origin(game, choice), name: file.name, size: file.size, archive, game, choice };
    await saveJob();
  }

  // The executable comes first in the archive.
  let found;
  const executable = new Promise((resolve) => (found = resolve));
  const unpacked = job.unpacked && job.parts
    ? Promise.resolve(mark('unpack', 'ok'))
    : timed('unpack', () => once('unpack', [scope, module, file, archive], (data) => {
      if (data.executable) found(data.executable);
      else {
        progress.read = data.read / file.size;
        mark('unpack', 'warn', `${gb(data.read)} of ${gb(file.size)}`);
      }
    })).then(async () => {
      job.unpacked = true;
      await saveJob();
    });
  await Promise.all([unpacked, make()]);
  await timed('install', () => once('install', [scope, kit.shell, {
    kit: kit.id, game: { ...game }, choice, built: Date.now(),
  }]));

  async function make() {
    const script = fetchTool('llvm.js', signal).then((bytes) => {
      signal.throwIfAborted();
      const url = URL.createObjectURL(new Blob([bytes], { type: 'text/javascript' }));
      signal.addEventListener('abort', () => URL.revokeObjectURL(url), { once: true });
      return url;
    });
    const llvm = Promise.all([script, fetchTool('llvm.wasm', signal).then((b) => WebAssembly.compile(b))]);
    llvm.catch(() => {});
    if (job.parts) mark('translate', 'ok');
    else {
      job.parts = await timed('translate', async () => (
        once('translate', [scope, module, await executable, link.files['libruntime.a'], kit.optimizations[game.version], choice.text, navigator.hardwareConcurrency])));
      await saveJob();
    }

    // The largest first, so that none is left to finish alone.
    const parts = Object.keys(job.parts).filter((name) => /\.c$/.test(name)).sort((a, b) => job.parts[b] - job.parts[a]);
    const sources = parts.filter((name) => /^f[\d_]/.test(name)).sort();
    const placed = link.placement && job.parts['placement.rsp'] > 0;
    const objects = [...parts, 'shaders.c'].map((name) => name + '.o').concat(placed ? 'placement.o' : []);
    await timed('compile', async () => {
      const slots = find('.slots');
      slots.hidden = false;
      slots.replaceChildren(...objects.map(() => document.createElement('i')));
      const work = await folder(true);
      const have = new Set();
      for await (const [name, handle] of work.entries()) {
        if (handle.kind == 'file' && name.endsWith('.o') && (await handle.getFile()).size) have.add(name);
      }
      const slot = (name, state) => {
        slots.children[objects.indexOf(name)].className = state;
        if (state == 'built') progress.built++;
        mark('compile', 'warn', `${progress.built} of ${objects.length}`);
      };
      Object.assign(progress, { built: 0, parts: objects.length, compiled: 0, compiling: 0 });
      for (const name of objects) if (have.has(name)) slot(name, 'built');
      const queue = objects.filter((name) => !have.has(name));
      if (!queue.length) return;
      const toolchain = [bits, kit.modules['llvm.js'][1], kit.modules['llvm.wasm'][1]];
      let reused = 0;
      const [url, compiler] = await llvm;
      await Promise.all(Array.from({ length: Math.min(count, queue.length) }, async () => {
        const task = new Task(signal);
        await task.run('prepare', url, compiler, toolchain);
        for (let name; (name = queue.shift());) {
          // The shaders come from the archive's data.
          if (name == 'shaders.c.o') await unpacked;
          slot(name, 'busy');
          const start = performance.now();
          const source = name.slice(0, -2);
          const cached = name == 'placement.o'
            ? await task.run('place', scope, link.placement)
            : await task.run('compile', scope, source, name == 'shaders.c.o' ? link.compile.map((f) => (f == '-xc++' ? '-xc' : f)) : link.compile);
          if (cached) reused++;
          else {
            progress.compiled++;
            progress.compiling += (performance.now() - start) / 1000;
          }
          slot(name, 'built');
        }
        task.worker.terminate();
      }));
      console.info(`Reused ${reused} compiled parts, resumed ${have.size}, compiled ${progress.compiled}.`);
    });

    await timed('link', async () => {
      const work = await folder(false);
      const read = async (name) => (await (await work.getFileHandle(name)).getFile()).text();
      const [, base, memory] = (await read('image.rsp')).match(/-sGLOBAL_BASE=(\d+) -sINITIAL_MEMORY=(\d+)/);
      const wraps = placed ? (await read('placement.rsp')).split(/\s+/).filter(Boolean).map((flag) => flag.replace('-Wl,', '')) : [];
      const args = link.link.flatMap((arg) => ({
        '--global-base=': [arg + base],
        '--initial-memory=': [arg + memory],
        'f0000.c.o': sources.map((name) => name + '.o'),
        'placement.o': placed ? [...wraps, arg] : [],
      })[arg] ?? [arg]);
      const [url, linker] = await llvm;
      const task = new Task(signal);
      await task.run('prepare', url, linker);
      await task.run('link', scope, link, args, objects);
      task.worker.terminate();
      await once('glue', [scope, module, link.glue, choice.text, navigator.hardwareConcurrency]);
    });
  }
}

function remaining(progress) {
  const seconds = (performance.now() - progress.start) / 1000;
  const left = [progress.read ? (seconds * (1 - progress.read)) / progress.read : 0];
  if (progress.compiled) left.push((progress.compiling / progress.compiled) * (progress.parts - progress.built) / count);
  else if (progress.parts !== progress.built) return 'estimating';
  return progress.parts ? `about ${clock(Math.max(...left) + 10)}` : 'estimating';
}

async function start() {
  await chooser.last;
  if (running && !running.signal.aborted) return;
  const { file, game } = usable() ?? { file: job, game: job.game };
  const choice = file == job ? job.choice : { title: chooser.view.title, text: chooser.view.text };
  text('game', title(game, game.version));
  for (const row of all('[data-step]')) mark(row.dataset.step, '', '');
  find('.slots').hidden = true;
  show('building');
  running = new AbortController();
  const { signal } = running;
  const progress = { start: performance.now() };
  const tick = () => {
    text('elapsed', clock((performance.now() - progress.start) / 1000));
    text('remaining', remaining(progress));
  };
  tick();
  const timer = setInterval(tick, 1000);
  const leaving = (e) => e.preventDefault();
  addEventListener('beforeunload', leaving);
  const threads = new BroadcastChannel('build');
  const failed = new Promise((_, reject) => {
    threads.onmessage = ({ data }) => reject(Object.assign(new Error(data), { step: 'translate' }));
    signal.addEventListener('abort', () => reject(signal.reason));
  });
  failed.catch(() => {});
  // Firefox asks the player, so only when the build would not fit.
  const { quota = 0, usage = 0 } = await navigator.storage.estimate();
  if (!job && quota - usage < need(file)) await navigator.storage.persist().catch(() => {});
  const screen = await navigator.wakeLock?.request('screen').catch(() => null);
  try {
    await alone(async () => {
      await Promise.race([build(file, game, choice, signal, progress), failed]).finally(() => running.abort());
      await drop('.build');
    });
    job = null;
    files.clear();
    await installed();
  } catch (e) {
    await (e == signal.reason ? kept() : fail(e, file));
  } finally {
    clearInterval(timer);
    removeEventListener('beforeunload', leaving);
    threads.close();
    screen?.release();
    running.abort();
  }
}

async function fail(e, file) {
  console.error(e);
  if (e.step) mark(e.step, 'error');
  const full = e.name == 'QuotaExceededError';
  text('problem', full ? 'Build stopped: not enough storage' : 'Build stopped');
  if (full) {
    const { usage = 0 } = await navigator.storage.estimate();
    text('cause', `The browser stopped this site at ${gb(usage)} of storage. The build takes about ${gb(need(file))}.`);
    text('advice', 'Free up space on this device and press Try again. Private windows get less storage, so use a normal window.');
  } else {
    text('cause', e.message);
    text('advice', 'Try again goes on from the finished parts.');
  }
  show('error');
}

const opened = async () => {
  const site = await (await caches.match(scope, { cacheName: scope }))?.text();
  return site && { site, about: await (await caches.match(scope + 'build/built.json', { cacheName: site }))?.json() };
};

async function installed() {
  const game = await opened();
  if (!game?.about) return kept();
  const { about } = game;
  text('game', title(about.game, about.game.version));
  const { usage = 0 } = await navigator.storage.estimate();
  text('used', `${gb(usage)} on this device`);
  text('built', new Date(about.built).toLocaleDateString('en-GB', { dateStyle: 'long' }));
  if (about.kit == kit.id) text('newer', '');
  if (about.choice) text('choice', named(about.choice));
  show('done');
  for (const e of all('.chosen')) e.hidden = !about.choice;
}

async function readJob() {
  let job;
  try {
    const work = await folder(false);
    job = JSON.parse(await (await (await work.getFileHandle('job.json')).getFile()).text());
    if (job.origin != origin(job.game, job.choice)) job = null;
  } catch {
    job = null;
  }
  return job?.archive ? job : null;
}

async function kept() {
  for (const [name, { file }] of files) if (!(file instanceof File)) files.delete(name);
  job = await readJob();
  text('kept', '');
  if (job?.unpacked && job.parts && !files.size) {
    files.set(job.name, { file: job, game: job.game });
  } else if (job) {
    text('kept', `An interrupted build of ${job.name} is kept. Choose the same archive again to go on with it.`);
  }
  await render();
}

const actions = {
  build: start,
  play: () => (location.href = scope),
  again: () => { files.clear(); return kept(); },
  cancel: () => running.abort(new Error('Cancelled')),
  back: () => kept(),
  async clear() {
    await alone(async () => {
      await drop('.build');
      await drop('.archive');
      await drop('.objects');
      if (!(await opened())) await drop('.data');
    });
    files.clear();
    await installed();
  },
  async remove() {
    await alone(async () => {
      const { site } = await opened();
      await (await caches.open(scope)).delete(scope);
      await caches.delete(site);
      await drop('.data');
      await drop('.build');
      await drop('.archive');
      await drop('.objects');
    });
    await installed();
  },
};

async function begin() {
  if (!navigator.serviceWorker || !WebAssembly.Suspending || !navigator.storage?.getDirectory) {
    throw new Error('This page builds and stores the game with service workers, JavaScript promise integration and private file storage. This browser, or a private window of it, lacks one of them.');
  }
  // Threads need the isolation that the service worker adds.
  const registration = await navigator.serviceWorker.register('../sw.js', { updateViaCache: 'none' });
  if (!crossOriginIsolated) {
    if (navigator.serviceWorker.controller) throw new Error('The browser did not isolate this page across origins.');
    const worker = registration.active ?? registration.waiting ?? registration.installing;
    if (worker.state != 'activated') {
      await new Promise((ok) => worker.addEventListener('statechange', () => worker.state == 'activated' && ok()));
    }
    return location.reload();
  }
  kit = await (await fetch('kit.json', { cache: 'no-store' })).json();
  find('input').addEventListener('change', (e) => { add(e.target.files).catch(notice); e.target.value = ''; });
  find('.written input').addEventListener('keydown', (e) => {
    if (e.key == 'Enter') e.target.blur();
  });
  find('.choice').addEventListener('change', ({ target: { type, value, checked } }) => {
    const change = `${checked ? '+' : '-'}${value}`;
    choose(chooser.version, (text) => (type == 'checkbox' ? `${text} ${change}` : value)).catch(notice);
  });
  const drop = find('.drop');
  for (const type of ['dragenter', 'dragover', 'dragleave', 'drop']) {
    addEventListener(type, (e) => {
      e.preventDefault();
      drop.classList.toggle('over', type.startsWith('dragen') || type == 'dragover');
      if (type == 'drop' && !drop.hidden) add(e.dataTransfer.files).catch(notice);
    });
  }
  for (const button of all('[data-do]')) button.addEventListener('click', async () => {
    try {
      await actions[button.dataset.do]();
    } catch (e) {
      notice(e);
    }
  });
  await installed();
}

show('loading');
begin().catch((e) => {
  text('problem', 'This browser cannot build the game');
  text('cause', e.message);
  text('advice', 'Use a current Chromium or Firefox in a normal window.');
  show('error');
  for (const button of all('footer button')) button.hidden = true;
});
