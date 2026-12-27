importScripts('install.js');

const text = new TextDecoder();
const encode = (value) => new TextEncoder().encode(JSON.stringify(value));
async function digest(bytes) {
  const hash = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
  return [...hash].map((b) => b.toString(16).padStart(2, '0')).join('');
}

async function folder(kind, scope) {
  const root = await navigator.storage.getDirectory();
  const all = await root.getDirectoryHandle(kind, { create: true });
  return all.getDirectoryHandle(encodeURIComponent(new URL(scope).pathname), { create: true });
}

// An interrupted write leaves an empty file.
async function save(dir, name, bytes) {
  const file = await dir.getFileHandle(name, { create: true });
  await chunks(bytes).pipeTo(await file.createWritable());
}

const load = async (dir, name) => new Uint8Array(await (await (await dir.getFileHandle(name)).getFile()).arrayBuffer());

async function existing(dir, name) {
  try {
    return await (await dir.getFileHandle(name)).getFile();
  } catch (e) {
    if (e.name != 'NotFoundError') throw e;
  }
}

// The key and object become visible together, even if a worker is terminated mid-write.
async function compile(scope, work, name, args, files) {
  const cache = await folder('.objects', scope);
  const inputs = await Promise.all(files.map(async ([path, bytes]) => [path, await digest(bytes)]));
  const key = await digest(encode([calls.compiler, args, inputs]));
  const old = await existing(cache, name);
  const header = 2 * key.length;
  if (old?.size > header && await old.slice(0, key.length).text() == key) {
    const bytes = new Uint8Array(await old.slice(header).arrayBuffer());
    if (await digest(bytes) == await old.slice(key.length, header).text()) {
      await save(work, name, bytes);
      return true;
    }
  }
  const bytes = await calls.llvm('clang', args, files, 'out.o');
  await save(work, name, bytes);
  try {
    const writer = await (await cache.getFileHandle(name, { create: true })).createWritable();
    await writer.write(key + await digest(bytes));
    await chunks(bytes).pipeTo(writer);
  } catch (e) {
    if (e.name != 'QuotaExceededError') throw e;
    console.warn('Not enough space to cache', name);
  }
  return false;
}

async function download([size, hash, file]) {
  const response = await fetch('../data/' + file);
  if (!response.ok) throw new Error(`${file}: HTTP ${response.status}`);
  const bytes = new Uint8Array(size);
  await verify(response.body, bytes, hash, file);
  return bytes;
}

// Wasm passes addresses above 2 GiB as negative numbers.
const unsigned = (call) => (...args) => call(...args.map((n) => (typeof n == 'number' ? n >>> 0 : n)));

// what Rust's std calls of WASI. Bad descriptor (8) ends its search for directories.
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

async function steps(module, threads, read, write) {
  const memory = new WebAssembly.Memory({ initial: 1024, maximum: 65536, shared: true });
  const { imports, message } = system(memory);
  const bytes = (at, len) => new Uint8Array(memory.buffer, at, len).slice();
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
  // The first instance owns the main thread's TLS. Load helpers before the blocking step.
  const idle = await Promise.all(Array.from({ length: threads - 1 }, () => new Promise((ready, reject) => {
    const worker = new Worker('worker.js');
    worker.onmessage = ({ data }) => (data.error ? reject(new Error(data.error)) : ready(worker));
    worker.onerror = (e) => reject(new Error(e.message));
    worker.postMessage({ call: 'thread', args: [module, memory] });
  })));
  let last = 0;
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

// LLVM's tools keep state, so each run is an instance of its own.
async function llvmRun(module, tool, args, files, output, map) {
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
  return map ? [output, map].map((name) => instance.FS.readFile(name)) : instance.FS.readFile(output);
}

let asked;
const calls = {
  download,

  async fingerprint(file, unpacker) {
    const parts = [unpacker, file.size];
    const block = 8 << 20;
    for (let at = 0; at < file.size; at += block) {
      const bytes = await file.slice(at, at + block).arrayBuffer();
      parts.push(await digest(bytes));
      postMessage({ read: at + bytes.byteLength });
    }
    return digest(encode(parts));
  },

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
        // The thread that started this one waits and hears nothing.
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

  async unpack(scope, module, file, archive) {
    const [data, work] = [await folder('.data', scope), await folder('.archive', scope)];
    const ready = await existing(work, 'ready');
    const outputs = ['factorio', 'icon.png', 'shaders.c', 'data.txt', 'packs.json'];
    const available = async () => (await Promise.all(outputs.map((name) => existing(work, name)))).every((f) => f?.size);
    if (ready && await ready.text() == archive && await available()) {
      const [, packs] = JSON.parse(text.decode(await load(work, 'packs.json')));
      const complete = await Promise.all(packs.map(async ([hash, size]) => (await existing(data, hash))?.size == size));
      if (complete.every(Boolean)) {
        const bytes = await load(work, 'factorio');
        return postMessage({ executable: [bytes] }, [bytes.buffer]);
      }
    }
    // Invalidate before replacing any file, publish only after the last close.
    if (ready) await work.removeEntry('ready');
    if (await existing(work, 'icon.png')) await work.removeEntry('icon.png');
    const [packs, executable] = [[], []];
    let sent = false;
    const call = await steps(module, 1, reader(file, (read) => postMessage({ read })), async (name, bytes) => {
      if (name == 'factorio') {
        if (sent) return;
        if (bytes.length) return void executable.push(bytes);
        const parts = executable.splice(0);
        const writer = await (await work.getFileHandle('factorio', { create: true })).createWritable();
        for (const part of parts) await writer.write(part);
        await writer.close();
        sent = true;
        return postMessage({ executable: parts }, parts.map((part) => part.buffer));
      }
      if (name == 'icon.png') bytes = await enlarge(bytes);
      if (name != 'pack') return save(work, name, bytes);
      const hash = await digest(bytes);
      const old = await existing(data, hash);
      if (old?.size != bytes.length) await save(data, hash, bytes);
      packs.push([hash, bytes.length, hash, bytes.length]);
    });
    await call('unpack');
    if (!sent) throw new Error('The archive has no game executable.');
    // The packs follow the archive, so none is worth reading ahead.
    await save(work, 'packs.json', encode([packs.length, packs, [], 0]));
    await save(work, 'ready', new TextEncoder().encode(archive));
  },

  async choose(module, optimizations, choice, bits) {
    asked ??= (async () => {
      const rules = optimizations ? await download(optimizations) : new Uint8Array();
      let view;
      const call = await steps(module, 1, null, (name, bytes) => (view = JSON.parse(text.decode(bytes))));
      return async (choice) => (await call('choose', rules, new TextEncoder().encode(choice), bits), view);
    })();
    return (await asked)(choice);
  },

  async translate(scope, module, executable, runtime, optimizations, choice, threads) {
    const work = await folder('.build', scope);
    const files = {};
    const call = await steps(module, threads, null, async (name, bytes) => {
      if (name == 'optimizations') return console.info(name, text.decode(bytes));
      await save(work, name, bytes);
      files[name] = bytes.length;
    });
    const rules = optimizations ? await download(optimizations) : new Uint8Array();
    await call('translate', executable, await download(runtime), rules, new TextEncoder().encode(choice), threads);
    return files;
  },

  prepare(script, module, compiler) {
    importScripts(script);
    calls.compiler = compiler;
    calls.llvm = (...run) => llvmRun(module, ...run);
  },

  async compile(scope, name, flags) {
    const work = await folder('.build', scope);
    const source = name == 'shaders.c' ? await folder('.archive', scope) : work;
    const files = [[name, await load(source, name)], ['rt.h', await load(work, 'rt.h')]];
    const reused = await compile(scope, work, name + '.o', [...flags, name], files);
    if (source == work) await work.removeEntry(name);
    return reused;
  },

  async place(scope, { flags, before, after }) {
    const work = await folder('.build', scope);
    const parts = [await download(before), await load(work, 'placement.h'), await download(after)];
    const source = new Uint8Array(await new Blob(parts).arrayBuffer());
    return compile(scope, work, 'placement.o', [...flags, 'placement.cpp'], [['placement.cpp', source]]);
  },

  async link(scope, kit, args, objects) {
    const work = await folder('.build', scope);
    const cache = await folder('.objects', scope);
    for await (const name of cache.keys()) if (!objects.includes(name)) await cache.removeEntry(name);
    const files = await Promise.all([
      ...objects.map(async (name) => [name, await load(work, name)]),
      ...Object.entries(kit.files).map(async ([name, file]) => [name, await download(file)]),
    ]);
    const [wasm, map] = await calls.llvm('wasm-ld', [...args, '--Map=game.map'], files, 'game.wasm', 'game.map');
    await save(work, 'game.wasm', wasm);
    await save(work, 'game.map', map);
  },

  async glue(scope, module, template, choice, threads) {
    const work = await folder('.build', scope);
    const call = await steps(module, threads, null, (name, bytes) => save(work, name, bytes));
    await call('settle', await load(work, 'game.wasm'), await load(work, 'game.map'), new TextEncoder().encode(choice), threads);
    await call('glue', await download(template), await load(work, 'game.wasm'));
  },

  async install(scope, shell, about) {
    const work = await folder('.build', scope);
    const archive = await folder('.archive', scope);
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
    for (const [path, type] of Object.entries(made)) {
      const source = ['icon.png', 'packs.json', 'data.txt'].includes(path) ? archive : work;
      entries.push([path, id, type, () => load(source, path)]);
    }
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

// Installed apps need 256 pixels, and the game's icon has 128.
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
