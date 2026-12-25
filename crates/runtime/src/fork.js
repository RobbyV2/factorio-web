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
    const host = forkStart(helpers);
    forkWatch(host, () => {}, end);
    forks.unused = setTimeout(end, 120e3);
    host.postMessage({ pass: { memory: wasmMemory, pass, workers: Math.ceil(helpers / 4) } });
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
  fork_ask__deps: ['$forks'],
  fork_ask: (state, last) => {
    const word = new Int32Array(forks.parent.buffer, state, 1);
    Atomics.store(word, 0, 1);
    Atomics.notify(word, 0);
    while (!last && Atomics.load(word, 0) == 1) Atomics.wait(word, 0, 1);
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

  $forkStart__deps: ['$forks', '$PThread'],
  $forkStart: (helpers) => {
    forks.host = PThread.allocateUnusedWorker();
    PThread.unusedWorkers.pop();
    forks.host.postMessage({ fork: { memory: wasmMemory, module: wasmModule, helpers } });
    return forks.host;
  },

  // fork.rs's Job: copied (2 if failed), state, died
  $forkFrom__deps: ['$forks', '$forkStart', '$forkWatch', '$terminateWorker'],
  $forkFrom: ({ job, pass, helpers }, { startRoutine, pthread_ptr, arg }, spawn) => {
    const words = new Int32Array(wasmMemory.buffer, job, 3);
    const thread = { startRoutine, pthread_ptr, arg };
    clearTimeout(forks.unused);
    const host = forks.host ?? forkStart(helpers);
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
      terminateWorker(host);
      forks.host = null;
      start();
    };
    forkWatch(host, start, fail);
    host.postMessage({ pass: { memory: wasmMemory, pass, workers: helpers, job, thread } });
    return 0;
  },

  $forkHost__deps: ['$PThread', '_emscripten_thread_free_data'],
  $forkHost: ({ memory, module, helpers }) => {
    wasmMemory = new WebAssembly.Memory({
      initial: {{{ toIndexType(`memory.buffer.byteLength / ${WASM_PAGE_SIZE}`) }}},
      maximum: {{{ toIndexType(MAXIMUM_MEMORY / WASM_PAGE_SIZE) }}},
      shared: true,
#if MEMORY64 == 1
      address: 'i64',
#endif
    });
    wasmModule = module;
    // Emscripten's worker code calls these, and the host has no instance.
    _pthread_self = () => 0;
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

  $forkPass__deps: ['$forks', '$forkWatch', '$PThread', '$spawnThread', '$terminateWorker'],
  $forkPass: async ({ memory, pass, workers, job, thread }) => {
    await forks.pass;
    const more = (memory.buffer.byteLength - wasmMemory.buffer.byteLength) / {{{ WASM_PAGE_SIZE }}};
    if (more > 0) wasmMemory.grow({{{ toIndexType('more') }}});
    updateMemoryViews();
    await Promise.all(PThread.unusedWorkers.slice(0, workers).map((worker) => new Promise((done, fail) => {
      forkWatch(worker, done, fail);
      worker.postMessage({ copy: { from: memory, to: wasmMemory, pass } });
    })));
    if (!thread) return;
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
  $forkCopy: ({ from: { buffer }, to, pass }) => {
    const words = new Int32Array(buffer, pass, 2);
    Atomics.wait(words, 1, 0);
    const count = Atomics.load(words, 1);
    const ends = new BigUint64Array(buffer, pass + 8, 2 * count);
    const step = {{{ WASM_PAGE_SIZE }}};
    for (let i; (i = Atomics.add(words, 0, 1)) < count; ) {
      const [at, end] = ends.subarray(2 * i, 2 * i + 2);
      if (end > buffer.byteLength) throw Error('the memory grew');
      const source = new Int32Array(buffer, Number(at), Number(end - at) / 4);
      const target = new Int32Array(to.buffer, Number(at), source.length);
      for (let from = 0; from < source.length; from += step / 4) {
        const page = source.subarray(from, from + step / 4);
        // Writing zeros would commit the page.
        if (!forkBlank(page) || !forkBlank(target.subarray(from, from + step / 4))) target.set(page, from);
      }
    }
    postMessage('copied');
  },

  $forkWorkers__deps: ['$forks', '$forkFrom', '$forkHost', '$forkPass', '$forkCopy', '$PThread', '$spawnThread', '$pthreadCreateProxied'],
  $forkWorkers__postset: `
    if (ENVIRONMENT_IS_PTHREAD) {
      const receive = ({ data }) => {
        if (data.fork) {
          forkHost(data.fork);
        } else if (data.pass) {
          forks.pass = forkPass(data.pass);
          forks.pass.catch((e) => setTimeout(() => { throw e; }));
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
          forkCopy(data.copy);
        } else if (data.dead) {
          forks.dead = data.dead;
        }
      };
      if (ENVIRONMENT_IS_NODE) worker_threads.parentPort.on('message', (data) => receive({ data }));
      else self.addEventListener('message', receive);
    } else {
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
