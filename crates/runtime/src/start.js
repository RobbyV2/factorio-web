addToLibrary({
  // image.bin sits next to the module, as the translator wrote them
  image_load__deps: ['$workerPoolCap', '$nodeStdio'],
#if WASMFS
  // Stream from Cache Storage into the reserved image range without a second full copy.
  image_load__async: 'auto',
  image_load: async (at, len) => {
    const response = await fetch(locateFile('image.bin'));
    if (!response.ok || !response.body) return -1;
    for await (const chunk of response.body) {
      if (chunk.length > len) return -1;
      HEAPU8.set(chunk, at);
      at += chunk.length;
      len -= chunk.length;
    }
    return len ? -1 : 0;
  },
#else
  image_load: (at, len) => {
    const image = readBinary(locateFile('image.bin'));
    if (image.length != len) return -1;
    HEAPU8.set(image, at);
    return 0;
  },
#endif
  // Node reads real files; the browser module links files.cpp, whose web_mount replaces this one.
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
      // A hint is optional. Normal file opens request the exact pack.
    }
  },
  // Use an installed locale, preferring the browser's region, then the same writing system (e.g. zh-HK and zh-TW).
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
  // execv's new command line (argv, a NUL-ended array of strings) for a page's Module.onRestart, which starts the game
  // with it once this one has exited. Without one, as in node, execv fails.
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
  // Map generation can start hundreds of threads. Emscripten frees the pthread's stack
  // on return, but its worker keeps a module instance (6 MB in Chromium). Reuse up to
  // one worker per core during bursts, then keep the four most recently returned.
  $workerPoolCap__deps: ['$PThread', '$terminateWorker', 'emscripten_num_logical_cores'],
  $workerPoolCap__postset: `{
    // A join can publish a worker before its JSPI invocation unwinds.
    // Acknowledge retirement on a later task, after the current microtasks.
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
      if (idle.length > _emscripten_num_logical_cores()) {
        if (ENVIRONMENT_IS_NODE) terminateWorker(idle.pop());
        else retire(idle.shift());
      }
      if (!ENVIRONMENT_IS_NODE && !timer && idle.length > 4) trim();
    };
  }`,
  $workerPoolCap: {},
  // Node leaves its stdout and stderr pipes non-blocking, so a write to a full pipe fails with EAGAIN and its output is
  // lost; the guest writes them as glibc does, blocking.
  $nodeStdio__postset: 'if (ENVIRONMENT_IS_NODE) for (const s of [process.stdout, process.stderr]) s._handle?.setBlocking?.(true);',
  $nodeStdio: {},
});
