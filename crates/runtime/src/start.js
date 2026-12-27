addToLibrary({
#if WASMFS
  $imageBytes: null,
  $imageBytes__postset: `if (!ENVIRONMENT_IS_PTHREAD) {
    const readImage = () => fetch(locateFile('image.bin')).then((r) => r.ok ? r.arrayBuffer() : null).catch(() => null);
    imageBytes = Module['imageBytes']?.then((bytes) => bytes ?? readImage()) ?? readImage();
    delete Module['imageBytes'];
  }`,
  image_load__proxy: 'sync',
  image_load__async: 'auto',
  image_load__deps: ['$imageBytes', '$workerPoolCap', '$workerReuse', '$nodeStdio'],
  image_load: async (at, len) => {
    const image = await imageBytes;
    imageBytes = null;
    if (image?.byteLength != len) return -1;
    HEAPU8.set(new Uint8Array(image), at);
    return 0;
  },
#else
  image_load__deps: ['$workerPoolCap', '$workerReuse', '$nodeStdio'],
  image_load: (at, len) => {
    const image = readBinary(locateFile('image.bin'));
    if (image.length != len) return -1;
    HEAPU8.set(image, at);
    return 0;
  },
  data_spare: () => 0,
#endif
  // Runs what works beside the tick thread, on memory that may change under it: a trap there only ends it.
  attempt__sig: 'ipp',
  attempt__deps: ['$stackSave', '$stackRestore'],
  attempt: (f, of) => {
    const stack = stackSave();
    try {
      {{{ makeDynCall('vp', 'f') }}}(of);
      return 1;
    } catch (e) {
      if (!(e instanceof WebAssembly.RuntimeError || e instanceof RangeError)) throw e;
      stackRestore(stack);
      return 0;
    }
  },
  page_stop__sig: 'vpp',
  page_stop__deps: ['$UTF8ToString'],
  page_stop: (message, len) => {
    if (!ENVIRONMENT_IS_NODE) abort(UTF8ToString(message, len));
  },
  // files.cpp replaces these in the page.
  web_mount: () => 0,
  web_sample: () => 0,
  game_scenes__sig: 'vpppp',
  game_scenes__deps: ['$UTF8ToString'],
  game_scenes: (first, len, second, nextLen) => {
    if (ENVIRONMENT_IS_NODE) return;
    const scene = [];
    if (len) scene.push(UTF8ToString(first, len));
    if (nextLen) scene.push(UTF8ToString(second, nextLen));
    try {
      const channel = new BroadcastChannel('packs:' + new URL('.', location.href).href);
      channel.postMessage({ scene });
      channel.close();
    } catch {
    }
  },
  // the browser's region, then the same writing system (zh-HK, zh-TW)
  game_language__sig: 'ppp',
  game_language__deps: ['$FS', '$stringToUTF8'],
  game_language: (buf, size) => {
    if (ENVIRONMENT_IS_NODE) return 0;
    const locales = FS.readdir('/usr/share/factorio/core/locale')
      .filter((id) => /^[a-z]{2,3}(-[A-Z]{2})?$/.test(id))
      .map((id) => new Intl.Locale(id));
    for (const tag of navigator.languages) {
      let want;
      try { want = new Intl.Locale(tag).maximize(); } catch { continue; }
      const matches = locales.filter((l) => l.language == want.language && l.maximize().script == want.script);
      const chosen = matches.find((l) => l.region == want.region) ?? matches[0];
      if (chosen) return stringToUTF8(chosen.baseName, buf, size);
    }
    return 0;
  },
  game_restart__proxy: 'sync',
  game_restart__sig: 'ip',
  game_restart__deps: ['$UTF8ToString'],
  game_restart: (argv) => {
    if (!Module.onRestart) return 0;
    const args = [];
    for (let p = argv; ; p += {{{ POINTER_SIZE }}}) {
      const arg = {{{ makeGetValue('p', 0, '*') }}};
      if (!arg) break;
      args.push(UTF8ToString(arg));
    }
    Module.onRestart(args);
    return 1;
  },
  // Each idle worker keeps a 6 MB instance in Chromium.
  $workerPoolCap__deps: ['$PThread', '$terminateWorker', 'emscripten_num_logical_cores', 'ends_workers'],
  $workerPoolCap__postset: `{
    // A join can publish a worker before its JSPI call unwinds, hence the later task.
    if (!ENVIRONMENT_IS_NODE && ENVIRONMENT_IS_PTHREAD) {
      self.addEventListener('message', ({ data }) => {
        if (data === 'retire') self.postMessage('retired');
      });
    }
    const toPool = PThread.returnWorkerToPool;
    let timer;
    const retire = (worker) => {
      const fallback = setTimeout(() => terminateWorker(worker), 10000);
      worker.onmessage = ({ data }) => {
        if (data !== 'retired') return;
        clearTimeout(fallback);
        terminateWorker(worker);
      };
      worker.postMessage('retire');
    };
    const trim = () => {
      timer = 0;
      const idle = PThread.unusedWorkers;
      while (idle.length > 4) {
        const now = performance.now();
        const left = (idle[0].expires ??= now + 10000) - now;
        if (left > 0) {
          timer = setTimeout(trim, left);
          break;
        }
        retire(idle.shift());
      }
    };
    PThread.returnWorkerToPool = (worker) => {
      if (!ENVIRONMENT_IS_NODE) worker.expires = performance.now() + 10000;
      toPool(worker);
      const idle = PThread.unusedWorkers;
      if (!_ends_workers()) return;
      if (idle.length > _emscripten_num_logical_cores()) {
        if (ENVIRONMENT_IS_NODE) terminateWorker(idle.pop());
        else retire(idle.shift());
      }
      if (!ENVIRONMENT_IS_NODE && !timer && idle.length > 4) trim();
    };
  }`,
  $workerPoolCap: {},
  // Emscripten returns a worker only at the join, and a save joins all its threads at the end.
  $workerReuse__deps: ['$PThread', '$cleanupThread', '$invokeEntryPoint', '_emscripten_thread_free_data', 'pthread_self', 'reuses_workers'],
  $workerReuse__postset: `{
    const ended = new Set();
    const allocate = PThread.allocateUnusedWorker;
    PThread.allocateUnusedWorker = () => {
      const worker = allocate();
      const receive = (data) => {
        // late: a join was faster
        if (!worker.pthread_ptr || data.ended != worker.runs) return;
        ended.add(worker.pthread_ptr);
        const free = __emscripten_thread_free_data;
        __emscripten_thread_free_data = () => {};
        PThread.returnWorkerToPool(worker);
        __emscripten_thread_free_data = free;
      };
      if (ENVIRONMENT_IS_NODE) worker.on('message', receive);
      else worker.addEventListener('message', ({ data }) => receive(data));
      worker.runs = 0;
      return worker;
    };
    const next = PThread.getNewWorker;
    PThread.getNewWorker = () => {
      const worker = next();
      worker.runs++;
      return worker;
    };
    const cleanup = cleanupThread;
    cleanupThread = (thread) => {
      if (ended.delete(thread)) __emscripten_thread_free_data(thread);
      else cleanup(thread);
    };
    if (ENVIRONMENT_IS_PTHREAD) {
      let runs = 0;
      const enter = invokeEntryPoint;
      invokeEntryPoint = (entry, arg) => {
        runs++;
        const leave = () => {
          if (!_pthread_self() && _reuses_workers()) postMessage({ ended: runs });
        };
        let result;
        try {
          result = enter(entry, arg);
        } catch (e) {
          leave();
          throw e;
        }
        if (result?.then) return result.finally(leave);
        leave();
        return result;
      };
    }
  }`,
  $workerReuse: {},
  // Node's pipes are non-blocking and lose output when full.
  $nodeStdio__postset: 'if (ENVIRONMENT_IS_NODE) for (const s of [process.stdout, process.stderr]) s._handle?.setBlocking?.(true);',
  $nodeStdio: {},
});
