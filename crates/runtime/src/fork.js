// fork.rs's workers: the host is to the child what the page's main thread is to the game.
addToLibrary({
  $forks: {},

  fork_prepare__proxy: 'async',
  fork_prepare__sig: 'vppi',
  fork_prepare__deps: ['$forks', '$forkStart', '$forkWatch', 'fork_end'],
  fork_prepare: (pass, ahead, helpers) => {
    const end = (e) => {
      if (e) err(`Setting up the background save's process failed: ${e.message}`);
      _fork_end();
      Atomics.store(HEAP32, {{{ getHeapOffset('ahead', 'i32') }}}, 0);
    };
    try {
      const host = forkStart(helpers);
      forkWatch(host, () => {}, end);
      forks.unused = setTimeout(end, 120e3);
      host.postMessage({ pass: { memory: wasmMemory, pass, workers: Math.ceil(helpers / 4) } });
    } catch (e) {
      end(e);
    }
  },

  fork_next__proxy: 'sync',
  fork_next__sig: 'vpppi',
  fork_next__deps: ['$forks', '$forkWorkers'],
  fork_next: (entry, job, pass, helpers) => {
    forks.next = { entry, job, pass, helpers };
  },

  fork_end__proxy: 'async',
  fork_end__sig: 'v',
  fork_end__deps: ['$forks', '$terminateWorker'],
  fork_end: () => {
    clearTimeout(forks.unused);
    if (forks.host) terminateWorker(forks.host);
    forks.host = null;
  },

  // MiB, half the device's memory
  fork_room: () => (globalThis.navigator?.deviceMemory ?? 16) * 512,

  fork_child__deps: ['$forks'],
  fork_child: () => (forks.parent ? 1 : 0),

  fork_copy__sig: 'vippp',
  fork_copy__deps: ['$forks'],
  fork_copy: (out, there, here, len) => {
    const other = new Uint8Array(forks.parent.buffer, there, len);
    const own = HEAPU8.subarray(here, here + len);
    if (out) other.set(own);
    else own.set(other);
  },

  fork_ask__sig: 'vpi',
  fork_ask__deps: ['$forks', 'emscripten_unwind_to_js_event_loop'],
  fork_ask: (state, last) => {
    const word = new Int32Array(forks.parent.buffer, state, 1);
    const publish = () => {
      Atomics.store(word, 0, 1);
      Atomics.notify(word, 0);
    };
    if (last) {
      // Let the child leave Wasm before the parent terminates its worker.
      queueMicrotask(publish);
      _emscripten_unwind_to_js_event_loop();
    }
    publish();
    while (Atomics.load(word, 0) == 1) Atomics.wait(word, 0, 1);
  },

  $forkWatch: (worker, copied, fail) => {
    worker.onmessage = ({ data }) => {
      if (data == 'copied') copied();
      else if (data.error) fail(data.error);
    };
    worker.onerror = fail;
#if ENVIRONMENT_MAY_BE_NODE
    if (ENVIRONMENT_IS_NODE) {
      if (worker.heard) worker.off('message', worker.heard);
      worker.on('message', (worker.heard = (data) => worker.onmessage({ data })));
    }
#endif
  },

  $forkStart__deps: ['$forks', '$PThread', 'ends_workers'],
  $forkStart: (helpers) => {
    forks.host = PThread.allocateUnusedWorker();
    PThread.unusedWorkers.pop();
    forks.host.postMessage({ fork: { memory: wasmMemory, module: wasmModule, helpers, endIdle: _ends_workers() } });
    return forks.host;
  },

  // fork.rs's Job: copied (2 if failed), state, died
  $forkFrom__deps: ['$forks', '$forkStart', '$forkWatch', 'fork_end'],
  $forkFrom: ({ job, pass, helpers }, { startRoutine, pthread_ptr, arg }, spawn) => {
    const words = new Int32Array(wasmMemory.buffer, job, 3);
    const thread = { startRoutine, pthread_ptr, arg };
    clearTimeout(forks.unused);
    let copied = false;
    const start = () => {
      if (!copied) spawn({ ...thread, transferList: [] });
      copied = true;
    };
    const fail = (e) => {
      err(`The background save's process failed: ${e.message}`);
      Atomics.store(words, 2, 1);
      const word = copied ? 1 : 0;
      Atomics.store(words, word, copied ? 1 : 2);
      Atomics.notify(words, word);
      _fork_end();
      start();
    };
    try {
      const host = forks.host ?? forkStart(helpers);
      forkWatch(host, start, fail);
      host.postMessage({ pass: { memory: wasmMemory, pass, workers: helpers, job, thread } });
    } catch (e) {
      err(`Starting the background save failed: ${e.message}`);
      _fork_end();
      return {{{ cDefs.EAGAIN }}};
    }
    return 0;
  },

  $forkHost__deps: ['$forks', '$PThread', '_emscripten_thread_free_data'],
  $forkHost: ({ memory, module, helpers, endIdle }) => {
#if MEMORY64 == 1
    const code = new Uint8Array([{{{ Array.from(process.getBuiltinModule('child_process').execFileSync(
      'third_party/emsdk/upstream/bin/wasm-as', [__dirname + '/fork.wat', '--enable-threads',
        '--enable-memory64', '--enable-multimemory', '--enable-simd', '-o', '-'])) }}}]);
    if (WebAssembly.validate(code)) forks.copier = new WebAssembly.Module(code);
#endif
    wasmModule = module;
    // Emscripten's worker code calls these, and the host has no instance.
    _pthread_self = () => 0;
    _ends_workers = () => endIdle;
    let dead = [];
    __emscripten_thread_free_data = (ended) => dead.push(ended);
    const allocate = PThread.allocateUnusedWorker;
    PThread.allocateUnusedWorker = () => {
      const worker = allocate();
      worker.postMessage({ parent: memory });
      return worker;
    };
    const next = PThread.getNewWorker;
    PThread.getNewWorker = () => {
      const worker = next();
      worker.postMessage({ dead });
      dead = [];
      return worker;
    };
    for (let i = 0; i < helpers; i++) PThread.allocateUnusedWorker();
  },

  $forkPass__deps: ['$forks', '$forkHost', '$forkWatch', '$PThread', '$spawnThread', '$terminateWorker'],
  $forkPass: async ({ memory, pass, workers, job, thread }) => {
    const reuse = !!forks.pass;
    await forks.pass;
    const header = new Int32Array(memory.buffer, pass, 2);
    Atomics.wait(header, 1, 0);
    const count = Atomics.load(header, 1);
    if (count < 0) throw Error('no room for the background save');
    const pages = count / 2;
    if (!reuse) {
      wasmMemory = new WebAssembly.Memory({
        initial: {{{ toIndexType('pages') }}},
        maximum: {{{ toIndexType(MAXIMUM_MEMORY / WASM_PAGE_SIZE) }}},
        shared: true,
#if MEMORY64 == 1
        address: 'i64',
#endif
      });
      forkHost(forks.setup);
    } else {
      const more = pages - wasmMemory.buffer.byteLength / {{{ WASM_PAGE_SIZE }}};
      if (more > 0) wasmMemory.grow({{{ toIndexType('more') }}});
    }
    updateMemoryViews();
    await Promise.all(PThread.unusedWorkers.slice(0, workers).map((worker) => new Promise((done, fail) => {
      forkWatch(worker, done, fail);
      worker.postMessage({ copy: { from: memory, to: wasmMemory, pass, count, reuse, copier: forks.copier } });
    })));
    if (!thread) return;
    if (Atomics.load(header, 0) < count || memory.buffer.byteLength != wasmMemory.buffer.byteLength)
      throw Error('incomplete memory copy');
    const words = new Int32Array(memory.buffer, job, 1);
    Atomics.store(words, 0, 1);
    Atomics.notify(words, 0);
    postMessage('copied');
    // A save runs about four threads at a time.
    PThread.unusedWorkers.splice(4).forEach(terminateWorker);
    PThread.unusedWorkers.forEach((worker) => {
#if ENVIRONMENT_MAY_BE_NODE
      if (ENVIRONMENT_IS_NODE) worker.off('message', worker.heard);
#endif
      PThread.loadWasmModuleToWorker(worker);
    });
    spawnThread(thread);
  },

  $forkBlank: (words) => {
    for (let i = 0; i < words.length; i++) if (words[i]) return false;
    return true;
  },

  $forkCopy__deps: ['$forkBlank'],
  $forkCopy: ({ from, to, pass, count, reuse, copier }) => {
    const taken = new Int32Array(from.buffer, pass, 1);
    const free = new Uint32Array(from.buffer, pass + 8, Math.ceil(count / 32));
    const slice = {{{ WASM_PAGE_SIZE }}} / 2;
    const copy = copier && new WebAssembly.Instance(copier, { '': { from, to } }).exports.copy;
    for (let i; (i = Atomics.add(taken, 0, 32)) < count; ) {
      const mask = free[i / 32];
      const length = Math.min(count - i, 32);
      for (let j = 0; j < length; j++) {
        if (mask & (1 << j)) continue;
        const at = (i + j) * slice;
        if (copy) {
          while (j + 1 < length && !(mask & (1 << (j + 1)))) j++;
          copy(BigInt(at), BigInt((i + j + 1) * slice), reuse);
        } else {
          const source = new Int32Array(from.buffer, at, slice / 4);
          const target = new Int32Array(to.buffer, at, source.length);
          if (!forkBlank(source) || (reuse && !forkBlank(target))) target.set(source);
        }
      }
    }
    postMessage('copied');
  },

  $forkWorkers__deps: ['$forks', '$forkFrom', '$forkPass', '$forkCopy', '$PThread', '$spawnThread', '$pthreadCreateProxied'],
  $forkWorkers__postset: `
    if (ENVIRONMENT_IS_PTHREAD) {
      const failed = (e) => postMessage({ error: { message: e.message } });
      const receive = ({ data }) => {
        if (data.fork) {
          forks.setup = data.fork;
        } else if (data.pass) {
          forks.pass = forkPass(data.pass);
          forks.pass.catch(failed);
        } else if (data.parent) {
          forks.parent = data.parent;
          // The host is no instance's main thread, so a proxied call would not reach it.
          pthreadCreateProxied = (pthread_ptr, attr, startRoutine, arg) => {
            postMessage({ cmd: CMD_SPAWN_THREAD, startRoutine, pthread_ptr, arg });
            return 0;
          };
          const init = PThread.threadInitTLS;
          PThread.threadInitTLS = () => {
            init();
            for (const ended of forks.dead.splice(0)) __emscripten_thread_free_data(ended);
          };
        } else if (data.copy) {
          try {
            forkCopy(data.copy);
          } catch (e) {
            failed(e);
          }
        } else if (data.dead) {
          forks.dead = data.dead;
        }
      };
      if (ENVIRONMENT_IS_NODE) worker_threads.parentPort.on('message', (data) => receive({ data }));
      else self.addEventListener('message', receive);
    } else {
      // The worker prepared for an autosave is outside both thread pools.
      const terminate = PThread.terminateAllThreads;
      PThread.terminateAllThreads = () => { _fork_end(); terminate(); };
      const spawn = spawnThread;
      spawnThread = (thread) => {
        const plan = forks.next;
        if (thread.startRoutine != plan?.entry) return spawn(thread);
        forks.next = null;
        return forkFrom(plan, thread, spawn);
      };
    }`,
  $forkWorkers: {},
});
