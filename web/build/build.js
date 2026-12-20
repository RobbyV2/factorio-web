// Builds the game from the visitor's archive: reads it, translates, compiles, links and installs, each in worker.js.
// An interrupted build goes on from what the build's folder in OPFS holds.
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

// Memory64 as in the site's service worker: a shared memory with a 16 GiB maximum.
const bits = WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 5, 6, 1, 7, 0, 128, 128, 16])) ? 64 : 32;
// A compile takes up to 400 MB. Where the browser does not tell the memory, allow for 8 GB.
const count = Math.max(1, Math.min(navigator.hardwareConcurrency, navigator.deviceMemory ?? 8));
// The module and the caches of the first start. The game's data grows by 3% out of the archive.
const made = 1.1e9;
const need = (archive) => archive.size * 1.03 + made;

let kit, tools, job, running;
// All that a compiled part depends on. A page that changes only in other ways goes on with the parts it finds.
const origin = () => JSON.stringify([bits, kit.modules, kit.kits[bits].compile, kit.kits[bits].placement, kit.kits[bits].files['libruntime.a']]);
const files = new Map();

const own = encodeURIComponent(new URL(scope).pathname);
const storage = async (kind) => (await navigator.storage.getDirectory()).getDirectoryHandle(kind, { create: true });
const folder = async (create) => (await storage('.build')).getDirectoryHandle(own, { create });
const drop = async (kind) => (await storage(kind)).removeEntry(own, { recursive: true })
  .catch((e) => { if (e.name != 'NotFoundError') throw e; });

// One tab at a time plays or builds: the game keeps its files open, and a build its parts. Firefox reports an error that
// leaves the callback as uncaught.
const alone = async (work) => {
  const error = await navigator.locks.request('factorio', { ifAvailable: true }, (lock) => (
    lock ? work().then(() => null, (e) => e) : new Error('Factorio is open in another tab. Close it first.')));
  if (error) throw error;
};

async function saveJob() {
  const writer = await (await (await folder(true)).getFileHandle('job.json', { create: true })).createWritable();
  await writer.write(JSON.stringify(job));
  await writer.close();
}

// A worker answers one call at a time. Everything else it posts is progress.
class Task {
  constructor(signal, progress) {
    signal?.throwIfAborted();
    this.worker = new Worker('worker.js');
    this.progress = progress;
    signal?.addEventListener('abort', () => this.worker.terminate());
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

function describe({ file, game, error }, row) {
  const [dot, details, note] = [row.querySelector('.dot'), row.querySelector('dl'), row.querySelector('p')];
  row.querySelector('b').textContent = file.name;
  row.querySelector('.num').textContent = gb(file.size);
  details.replaceChildren();
  note.textContent = '';
  if (error) {
    dot.className = 'dot no';
    note.textContent = error;
    return;
  }
  if (!game) return void (note.textContent = 'Reading the archive');
  const arm = game.arch == 'arm64';
  dot.className = `dot ${arm && !game.headless ? 'ok' : 'no'}`;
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
  find('.meter i').style.width = `${Math.min(100, (100 * space) / free)}%`;
  show('ready');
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
    });
  }
  await render();
}

function mark(name, state, number) {
  const row = find(`[data-step=${name}]`);
  row.querySelector('.dot').className = `dot ${state}`;
  row.classList.toggle('wait', !state);
  if (number != null) row.querySelector('.num').textContent = number;
}

// Runs a step with its row in the list, which then shows how long it took.
async function timed(name, work) {
  const start = performance.now();
  mark(name, 'busy');
  try {
    const result = await work();
    mark(name, 'ok', clock((performance.now() - start) / 1000));
    return result;
  } catch (e) {
    if (!running.signal.aborted) mark(name, 'no');
    throw Object.assign(e, { step: name });
  }
}

async function build(file, game, signal, progress) {
  const once = (call, args, on) => Task.once(signal, call, args, on);
  const link = kit.kits[bits];
  const module = await fwModule();
  const known = file == job || (job?.name == file.name && job.size == file.size && job.modified == file.lastModified);
  if (!known) {
    await drop('.build');
    job = { origin: origin(), name: file.name, size: file.size, modified: file.lastModified, game };
    await saveJob();
  }

  // The executable comes first in the archive and is translated while the data is still being read.
  let found;
  const executable = new Promise((resolve) => (found = resolve));
  const unpacked = job.unpacked && job.parts
    ? Promise.resolve(mark('unpack', 'ok'))
    : timed('unpack', () => once('unpack', [scope, module, file], (data) => {
      if (data.executable) found(data.executable);
      else {
        progress.read = data.read / file.size;
        mark('unpack', 'busy', `${gb(data.read)} of ${gb(file.size)}`);
      }
    })).then(async () => {
      job.unpacked = true;
      await saveJob();
    });
  // A failed read ends the build at once, whatever the other steps are doing.
  await Promise.all([unpacked, make()]);
  await timed('install', () => once('install', [scope, kit.shell, {
    kit: kit.id, game: { ...game }, built: Date.now(),
  }]));

  async function make() {
    const llvm = Promise.all([fetchTool('llvm.js', signal), fetchTool('llvm.wasm', signal).then((b) => WebAssembly.compile(b))]);
    llvm.catch(() => {});
    if (job.parts) mark('translate', 'ok');
    else {
      job.parts = await timed('translate', async () => (
        once('translate', [scope, module, await executable, link.files['libruntime.a'], navigator.hardwareConcurrency])));
      await saveJob();
    }

    // The largest parts first, so that none is left to finish alone.
    const parts = Object.keys(job.parts).filter((name) => /\.c$/.test(name)).sort((a, b) => job.parts[b] - job.parts[a]);
    const sources = parts.filter((name) => /^f\d/.test(name)).sort();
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
        mark('compile', 'busy', `${progress.built} of ${objects.length}`);
      };
      Object.assign(progress, { built: 0, parts: objects.length, compiled: 0, compiling: 0 });
      for (const name of objects) if (have.has(name)) slot(name, 'built');
      const queue = objects.filter((name) => !have.has(name));
      if (!queue.length) return;
      const [script, compiler] = await llvm;
      const url = URL.createObjectURL(new Blob([script], { type: 'text/javascript' }));
      await Promise.all(Array.from({ length: Math.min(count, queue.length) }, async () => {
        const task = new Task(signal);
        await task.run('prepare', url, compiler);
        for (let name; (name = queue.shift());) {
          // The shaders come from the archive's data.
          if (name == 'shaders.c.o') await unpacked;
          slot(name, 'busy');
          const start = performance.now();
          const source = name.slice(0, -2);
          if (name == 'placement.o') await task.run('place', scope, link.placement);
          else await task.run('compile', scope, source, name == 'shaders.c.o' ? link.compile.map((f) => (f == '-xc++' ? '-xc' : f)) : link.compile);
          progress.compiled++;
          progress.compiling += (performance.now() - start) / 1000;
          slot(name, 'built');
        }
        task.worker.terminate();
      }));
      URL.revokeObjectURL(url);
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
      const [script, linker] = await llvm;
      const url = URL.createObjectURL(new Blob([script], { type: 'text/javascript' }));
      const task = new Task(signal);
      await task.run('prepare', url, linker);
      await task.run('link', scope, link, args, objects);
      task.worker.terminate();
      URL.revokeObjectURL(url);
      await once('glue', [scope, module, link.glue]);
    });
  }
}

// The archive takes as long as its unread part, the compiler as long as its parts share the workers.
function remaining(progress) {
  const seconds = (performance.now() - progress.start) / 1000;
  const left = [progress.read ? (seconds * (1 - progress.read)) / progress.read : 0];
  if (progress.compiled) left.push((progress.compiling / progress.compiled) * (progress.parts - progress.built) / count);
  else if (progress.parts !== progress.built) return 'estimating';
  return progress.parts ? `about ${clock(Math.max(...left) + 10)}` : 'estimating';
}

async function start() {
  const { file, game } = usable() ?? { file: job, game: job.game };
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
  // Persistent storage has the larger quota. Firefox asks the player for it, so only when the build would not fit.
  const { quota = 0, usage = 0 } = await navigator.storage.estimate();
  if (!job && quota - usage < need(file)) await navigator.storage.persist().catch(() => {});
  const screen = await navigator.wakeLock?.request('screen').catch(() => null);
  try {
    await alone(async () => {
      await Promise.race([build(file, game, signal, progress), failed]).finally(() => running.abort());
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
  if (e.step) mark(e.step, 'no');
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

// Shows the installed game, or what an interrupted build left.
async function installed() {
  const game = await opened();
  if (!game?.about) return kept();
  const { about } = game;
  text('game', title(about.game, about.game.version));
  const { usage = 0 } = await navigator.storage.estimate();
  text('used', `${gb(usage)} on this device`);
  text('built', new Date(about.built).toLocaleDateString('en-GB', { dateStyle: 'long' }));
  if (about.kit == kit.id) text('newer', '');
  show('done');
}

async function kept() {
  for (const [name, { file }] of files) if (!(file instanceof File)) files.delete(name);
  try {
    const work = await folder(false);
    job = JSON.parse(await (await (await work.getFileHandle('job.json')).getFile()).text());
    if (job.origin != origin()) job = null;
  } catch {
    job = null;
  }
  text('kept', '');
  if (job?.unpacked && job.parts && !files.size) {
    // Nothing more is read from the archive.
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
    });
    await installed();
  },
};

async function begin() {
  if (!navigator.serviceWorker || !WebAssembly.Suspending || !navigator.storage?.getDirectory) {
    throw new Error('This page builds and stores the game with service workers, JavaScript promise integration and private file storage. This browser, or a private window of it, lacks one of them.');
  }
  // The site's service worker isolates the page across origins, which threads need, once it controls the page.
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
  find('input').addEventListener('change', (e) => { add(e.target.files); e.target.value = ''; });
  const drop = find('.drop');
  for (const type of ['dragenter', 'dragover', 'dragleave', 'drop']) {
    addEventListener(type, (e) => {
      e.preventDefault();
      drop.classList.toggle('over', type.startsWith('dragen') || type == 'dragover');
      if (type == 'drop' && !drop.hidden) add(e.dataTransfer.files);
    });
  }
  for (const button of all('[data-do]')) button.addEventListener('click', async () => {
    try {
      await actions[button.dataset.do]();
    } catch (e) {
      alert(e.message);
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
  for (const button of all('footer .btn')) button.hidden = true;
});
