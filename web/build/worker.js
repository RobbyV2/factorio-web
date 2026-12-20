// Runs the steps of a build that build.js asks for, one call at a time. Files pass between steps through OPFS.
importScripts('install.js');

const text = new TextDecoder();

async function folder(kind, scope) {
  const root = await navigator.storage.getDirectory();
  const all = await root.getDirectoryHandle(kind, { create: true });
  return all.getDirectoryHandle(encodeURIComponent(new URL(scope).pathname), { create: true });
}

// Closing the writer publishes the whole file. An interrupted one stays empty.
async function save(dir, name, bytes) {
  const file = await dir.getFileHandle(name, { create: true });
  await chunks(bytes).pipeTo(await file.createWritable());
}

const load = async (dir, name) => new Uint8Array(await (await (await dir.getFileHandle(name)).getFile()).arrayBuffer());

async function download([size, hash, file]) {
  const response = await fetch('../data/' + file);
  if (!response.ok) throw new Error(`${file}: HTTP ${response.status}`);
  const bytes = new Uint8Array(size);
  await verify(response.body, bytes, hash, file);
  return bytes;
}

// Wasm passes addresses above 2 GiB as negative numbers.
const unsigned = (call) => (...args) => call(...args.map((n) => (typeof n == 'number' ? n >>> 0 : n)));

// The little of WASI that Rust's standard library calls. Bad descriptor (8) ends its search for directories.
function system(memory) {
  const view = () => new DataView(memory.buffer);
  const none = (count, bytes) => (view().setUint32(count, 0, true), view().setUint32(bytes, 0, true), 0);
  let message = '';
  const calls = {
    args_sizes_get: none,
    environ_sizes_get: none,
    args_get: () => 0,
    environ_get: () => 0,
    sched_yield: () => 0,
    clock_time_get: (id, precision, out) => (view().setBigUint64(out, BigInt(Math.round(performance.now() * 1e6)), true), 0),
    random_get: (at, len) => (new Uint8Array(memory.buffer, at, len).set(crypto.getRandomValues(new Uint8Array(len))), 0),
    fd_write: (fd, list, count, out) => {
      let written = 0;
      for (let i = 0; i < count; i++) {
        const [at, len] = [0, 4].map((o) => view().getUint32(list + 8 * i + o, true));
        message += text.decode(new Uint8Array(memory.buffer, at, len).slice());
        written += len;
      }
      view().setUint32(out, written, true);
      return 0;
    },
    proc_exit: () => { throw new Error(message || 'The build step stopped.'); },
  };
  return { imports: new Proxy(calls, { get: (all, name) => unsigned(all[name] ?? (() => 8)) }), message: () => message };
}

// Starts `fw` with a thread per worker, made ready beforehand: a step cannot wait for a worker to load.
async function steps(module, threads, read, write) {
  const memory = new WebAssembly.Memory({ initial: 1024, maximum: 65536, shared: true });
  const { imports, message } = system(memory);
  const bytes = (at, len) => new Uint8Array(memory.buffer, at, len).slice();
  const idle = await Promise.all(Array.from({ length: threads - 1 }, () => new Promise((ready, reject) => {
    const worker = new Worker('worker.js');
    worker.onmessage = ({ data }) => (data.error ? reject(new Error(data.error)) : ready(worker));
    worker.onerror = (e) => reject(new Error(e.message));
    worker.postMessage({ call: 'thread', args: [module, memory] });
  })));
  let last = 0;
  const { exports } = await WebAssembly.instantiate(module, {
    env: { memory },
    wasi_snapshot_preview1: imports,
    wasi: {
      'thread-spawn': (start) => {
        const worker = idle.pop();
        worker?.postMessage([++last, start]);
        return worker ? last : -1;
      },
    },
    page: {
      page_read: new WebAssembly.Suspending(unsigned(async (at, len) => {
        const chunk = await read(len);
        new Uint8Array(memory.buffer, at, chunk.length).set(chunk);
        return chunk.length;
      })),
      page_write: new WebAssembly.Suspending(unsigned(async (name, nameLen, at, len) => {
        name = text.decode(bytes(name, nameLen));
        if (name == 'error') throw new Error(text.decode(bytes(at, len)));
        await write(name, bytes(at, len));
      })),
    },
  });
  exports._initialize();
  // Calls an export, passing the bytes of each array, or array of parts, as an address and length.
  return async (name, ...args) => {
    const flat = args.flatMap((arg) => {
      if (typeof arg == 'number') return [arg];
      const parts = Array.isArray(arg) ? arg : [arg];
      const len = parts.reduce((sum, part) => sum + part.length, 0);
      const start = exports.alloc(len) >>> 0;
      let at = start;
      for (const part of parts) {
        new Uint8Array(memory.buffer, at, part.length).set(part);
        at += part.length;
      }
      parts.length = 0;
      return [start, len];
    });
    try {
      await WebAssembly.promising(exports[name])(...flat);
    } catch (e) {
      throw e instanceof WebAssembly.RuntimeError ? new Error(message() || e.message) : e;
    }
  };
}

function reader(file, progress) {
  const stream = file.stream().getReader();
  let chunk = new Uint8Array(), at = 0;
  return async (len) => {
    if (!chunk.length) {
      const { value, done } = await stream.read();
      if (done) return new Uint8Array();
      chunk = value;
      progress?.(at += chunk.length);
    }
    const part = chunk.subarray(0, len);
    chunk = chunk.subarray(len);
    return part;
  };
}

// LLVM's tools keep state for one run, so each run is an instance of its own.
async function llvmRun(module, tool, args, files, output) {
  const log = [];
  const instance = await llvm({
    thisProgram: tool,
    print: () => {},
    printErr: (line) => log.push(line),
    quit: (status, e) => { throw e; },
    instantiateWasm: (imports, done) => done(new WebAssembly.Instance(module, imports), module),
  });
  for (const [name, bytes] of files) instance.FS.writeFile(name, bytes, { canOwn: true });
  let status;
  try {
    status = instance.callMain([...args, '-o', output]);
  } catch (e) {
    status = e.status ?? (log.push(e.message), 1);
  }
  if (status) throw new Error(log.join('\n') || `${tool}: exit status ${status}`);
  return instance.FS.readFile(output);
}

const calls = {
  download,

  async thread(module, memory) {
    const { imports, message } = system(memory);
    const unused = () => { throw new Error('Only the first thread reads and writes.'); };
    const { exports } = await WebAssembly.instantiate(module, {
      env: { memory },
      wasi_snapshot_preview1: imports,
      wasi: { 'thread-spawn': () => -1 },
      page: { page_read: unused, page_write: unused },
    });
    onmessage = ({ data }) => {
      try {
        exports.wasi_thread_start(...data);
      } catch (e) {
        // The thread that started this one now waits for it and hears nothing.
        new BroadcastChannel('build').postMessage(message() || e.message);
      }
    };
  },

  async identify(module, file) {
    let game;
    const call = await steps(module, 1, reader(file), (name, bytes) => (game = JSON.parse(text.decode(bytes))));
    await call('identify', new TextEncoder().encode(file.name));
    return game;
  },

  // Stores the game's data in the site's pack store and what the other steps start from in the build's folder.
  async unpack(scope, module, file) {
    const [data, work] = [await folder('.data', scope), await folder('.build', scope)];
    const [packs, executable] = [[], []];
    const call = await steps(module, 1, reader(file, (read) => postMessage({ read })), async (name, bytes) => {
      if (name == 'factorio') {
        if (bytes.length) return void executable.push(bytes);
        const parts = executable.splice(0);
        return postMessage({ executable: parts }, parts.map((part) => part.buffer));
      }
      if (name == 'icon.png') bytes = await enlarge(bytes);
      if (name != 'pack') return save(work, name, bytes);
      const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
      const hash = [...digest].map((b) => b.toString(16).padStart(2, '0')).join('');
      const old = await data.getFileHandle(hash).then((handle) => handle.getFile(), () => null);
      if (old?.size != bytes.length) await save(data, hash, bytes);
      packs.push([hash, bytes.length, hash, bytes.length]);
    });
    await call('unpack');
    await save(work, 'packs.json', new TextEncoder().encode(JSON.stringify([packs.length, packs, [], packs.length])));
  },

  async translate(scope, module, executable, runtime, threads) {
    const work = await folder('.build', scope);
    const files = {};
    const call = await steps(module, threads, null, async (name, bytes) => {
      await save(work, name, bytes);
      files[name] = bytes.length;
    });
    await call('translate', executable, await download(runtime), threads);
    return files;
  },

  // Loads LLVM once for the runs that follow on this worker.
  prepare(script, module) {
    importScripts(script);
    calls.llvm = (tool, args, files, output) => llvmRun(module, tool, args, files, output);
  },

  async compile(scope, name, flags) {
    const work = await folder('.build', scope);
    const files = await Promise.all([name, 'rt.h'].map(async (file) => [file, await load(work, file)]));
    await save(work, name + '.o', await calls.llvm('clang', [...flags, name], files, 'out.o'));
    await work.removeEntry(name);
  },

  // Memory64 places entities with a unit made for each game.
  async place(scope, { flags, before, after }) {
    const work = await folder('.build', scope);
    const parts = [await download(before), await load(work, 'placement.h'), await download(after)];
    const source = new Uint8Array(await new Blob(parts).arrayBuffer());
    await save(work, 'placement.o', await calls.llvm('clang', [...flags, 'placement.cpp'], [['placement.cpp', source]], 'out.o'));
  },

  async link(scope, kit, args, objects) {
    const work = await folder('.build', scope);
    const files = await Promise.all([
      ...objects.map(async (name) => [name, await load(work, name)]),
      ...Object.entries(kit.files).map(async ([name, file]) => [name, await download(file)]),
    ]);
    await save(work, 'game.wasm', await calls.llvm('wasm-ld', args, files, 'game.wasm'));
  },

  async glue(scope, module, template) {
    const work = await folder('.build', scope);
    const call = await steps(module, 1, null, (name, bytes) => save(work, name, bytes));
    await call('glue', await download(template), await load(work, 'game.wasm'));
  },

  // Puts the game where a site's service worker would have, then commits it as an installation.
  async install(scope, shell, about) {
    const work = await folder('.build', scope);
    const entries = shell.map(([path, size, hash, type, file]) => [path, hash, type, () => download([size, hash, file.slice(5)])]);
    const made = {
      'game.js': 'text/javascript', 'game.wasm': 'application/wasm', 'image.bin': 'application/octet-stream',
      'data.txt': 'text/plain; charset=utf-8', 'packs.json': 'application/json', 'icon.png': 'image/png',
    };
    // A tab closed while installing leaves its cache.
    const installed = await (await (await caches.open(scope)).match(scope))?.text();
    for (const name of await caches.keys()) {
      if (name.startsWith(`${scope} local-`) && name != installed) await caches.delete(name);
    }
    const id = crypto.randomUUID();
    for (const [path, type] of Object.entries(made)) entries.push([path, id, type, () => load(work, path)]);
    const site = `${scope} local-${id}`;
    const cache = await caches.open(site);
    try {
      for (const [path, hash, type, bytes] of entries) {
        await cache.put(`${scope}${path}?${hash}`, new Response(chunks(await bytes()), { headers: { 'Content-Type': type } }));
      }
      await cache.put(scope + 'build/built.json', new Response(JSON.stringify(about)));
      const { failed } = await installGame(scope, `local-${id}`, () => {});
      if (failed) throw failed;
    } catch (e) {
      await caches.delete(site);
      throw e;
    }
  },
};

// The manifest promises 256 pixels, the size installed apps need, and the game's icon has 128.
async function enlarge(bytes) {
  const bitmap = await createImageBitmap(new Blob([bytes]), { resizeWidth: 256, resizeHeight: 256, resizeQuality: 'high' });
  const canvas = new OffscreenCanvas(256, 256);
  canvas.getContext('2d').drawImage(bitmap, 0, 0);
  return new Uint8Array(await (await canvas.convertToBlob()).arrayBuffer());
}

onmessage = async ({ data: { call, args } }) => {
  try {
    postMessage({ result: await calls[call](...args) });
  } catch (error) {
    postMessage({ error: error.message, name: error.name });
  }
};
