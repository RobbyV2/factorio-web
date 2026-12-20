// Starts the game: one tab at a time, the newest build installed by sw.js (which also isolates the page across
// origins), persistent storage, the relay, the graphics backend, then the module.
const status = document.getElementById('status');
const mib = (bytes) => Math.round(bytes / 2 ** 20);
const report = (what, { stored, total, stopped }) => {
  const progress = `${what}: ${mib(stored)} of ${mib(total)} MiB${stopped ? ` (stopped: ${stopped})` : ''}`;
  status.textContent = stopped || stored < total ? progress : '';
};
const settled = (worker) =>
  new Promise((ok) => {
    const check = () => ['activated', 'redundant'].includes(worker.state) && ok(worker.state);
    worker.addEventListener('statechange', check);
    check();
  });

// A standalone launch waits for an entire verified build, even after an
// interrupted installation. A regular first visit can play during the download.
const fullInstall = 'installed:' + new URL('.', location.href).pathname;
const app = () => localStorage.setItem(fullInstall, '1');
const launched = new URL(location.href).searchParams.has('app') || navigator.standalone ||
  ['standalone', 'fullscreen', 'minimal-ui', 'window-controls-overlay'].some((mode) => matchMedia(`(display-mode: ${mode})`).matches);
addEventListener('appinstalled', app);

async function compileGame() {
  const response = await fetch('game.wasm');
  // Chromium can pause simulation for tens of milliseconds each time it
  // serializes optimized code for this large module. Stream the installed
  // bytes without the fetch response's code cache or a second byte buffer.
  return WebAssembly.compileStreaming(new Response(response.body, response));
}

function prepare(scope, build, signal) {
  return new Promise((resolve, reject) => {
    const worker = new Worker('loader.js');
    const listeners = new AbortController();
    const stop = () => {
      listeners.abort();
      signal.removeEventListener('abort', stop);
      worker.terminate();
    };
    signal.addEventListener('abort', stop, { once: true });
    const retry = () => worker.postMessage('retry');
    for (const event of ['online', 'appinstalled', 'storage']) {
      addEventListener(event, (e) => {
        if (event != 'storage' || e.key == fullInstall) retry();
      }, { signal: listeners.signal });
    }
    let playing = false;
    worker.onmessage = ({ data }) => {
      if (data.progress && !playing) {
        if (data.progress.stored == data.progress.total) status.textContent = 'Preparing game';
        else report('Loading', data.progress);
      }
      if (data.error) reject(data.error);
      if (data.paused) console.warn('Background installation paused:', data.paused);
      if (data.ready) {
        playing = true;
        resolve(data.reload);
      }
      // Offer browser installation only when all offline content is committed.
      if (data.done && !data.reload) {
        const manifest = document.createElement('link');
        manifest.rel = 'manifest';
        manifest.href = 'manifest.webmanifest';
        document.head.append(manifest);
      }
      if (data.error || data.done) stop();
    };
    worker.onerror = (e) => {
      stop();
      reject(new Error(e.message || 'Could not load the installer.'));
    };
    worker.postMessage({ scope, build, stream: !localStorage.getItem(fullInstall) });
  });
}

// The page takes the game's place when it ends, offering to start it again.
const end = (text) => {
  status.textContent = '';
  document.getElementById('canvas')?.remove();
  document.querySelector('#end p').textContent = text;
  document.getElementById('end').hidden = false;
};

// The game data files take one tab's exclusive OPFS handles; a second tab waits for the first to close.
const lock = (options) =>
  new Promise((held) =>
    navigator.locks.request('factorio', options, (lock) => (held(!!lock), lock && new Promise(() => {}))),
  );

// Only a server address can enter the game's command line from a link.
function serverAddress(value) {
  const match = /^(?:web\+factorio:(?:\/\/)?)?(\[[\da-f:.]+\]|[a-z\d][a-z\d.-]*)(?::(\d{1,5}))?\/?$/i.exec(value);
  if (!match) return;
  const [, host, port] = match;
  try { new URL('http://' + host); } catch { return; }
  if (port && (+port < 1 || +port > 65535)) return;
  return port ? host + ':' + port : host;
}

function relayAddress(value) {
  let url;
  try { url = new URL(value); } catch { return; }
  if (url && /^wss?:\/\//i.test(value) && !url.href.includes('#')) return url;
}

// The page stores only an address. Strip credentials from addresses saved by earlier builds.
function network() {
  const own = `${location.protocol == 'https:' ? 'wss' : 'ws'}://${location.hostname}:4000/`;
  const saved = localStorage.getItem('relay');
  const previous = relayAddress(saved);
  if (previous) {
    previous.username = previous.password = '';
    if (previous.href != saved) localStorage.setItem('relay', previous.href);
  } else if (saved != null) localStorage.removeItem('relay');
  let relay = previous?.href ?? own;
  const useRelay = (value, fromLink = false) => {
    const url = relayAddress(value);
    if (!url || url.username || url.password) {
      alert('Enter a ws:// or wss:// address without a login or fragment. Use the separate login fields in Settings → Relay.');
      return false;
    }
    if (url.href != relay && (fromLink || url.hostname != location.hostname) &&
        !confirm(`Send the game’s network traffic through ${url.href}?`)) return false;
    relay = url.href;
    localStorage.setItem('relay', relay);
    return true;
  };
  const link = new URL(location);
  const via = link.searchParams.get('relay');
  const join = link.searchParams.get('connect');
  if (via != null || join != null) {
    link.searchParams.delete('relay');
    link.searchParams.delete('connect');
    history.replaceState(history.state, '', link);
  }
  let server;
  if ((via == null || useRelay(via, true)) && join != null) {
    const address = serverAddress(join);
    if (!address) alert('Use a server name or IP address, optionally followed by a port.');
    else if (confirm(`Join ${address} through ${relay}?`)) server = address;
  }
  return { relay, useRelay, server };
}

function playSession(signal) {
  let playing = false;
  let screen;
  let requesting = false;
  const active = () => playing && !document.hidden && !signal.aborted;
  const update = async () => {
    if (!navigator.wakeLock || requesting) return;
    if (!active()) {
      screen?.release();
      screen = null;
    } else if (!screen || screen.released) {
      requesting = true;
      try {
        screen = await navigator.wakeLock.request('screen');
        if (!active()) await screen.release();
      } catch (e) {
        console.warn('No screen wake lock:', e.name);
      } finally {
        requesting = false;
      }
    }
  };
  document.addEventListener('visibilitychange', update, { signal });
  signal.addEventListener('abort', update, { once: true });
  const leaving = (e) => e.preventDefault();
  return (inGame) => {
    playing = inGame;
    if (playing) addEventListener('beforeunload', leaving, { signal });
    else removeEventListener('beforeunload', leaving);
    update();
  };
}

async function start() {
  if (launched) app();
  const running = new AbortController();
  const live = { signal: running.signal };
  // A launch can deliver file handles before the service worker reloads the page to install a new build.
  const { factorioExit, ...state } = history.state ?? {};
  const openedFiles = state.openedFiles ?? [];
  const reload = (message) => {
    if (openedFiles.length || message) {
      const next = { ...history.state };
      if (openedFiles.length) next.openedFiles = openedFiles;
      if (message) next.factorioExit = message;
      history.replaceState(next, '');
    }
    location.reload();
  };
  const openFiles = (files) => {
    if (!files.length) return;
    for (const file of files) openedFiles.push(file);
    if (factorioExit) return reload();
    window.Module?.onFiles?.();
  };
  window.launchQueue?.setConsumer(({ files }) => openFiles(files));
  // Reloading drops the Wasm heap, workers and game lock. Consume the exit message once,
  // before taking the lock or compiling the game. Leave pending files for Start again.
  if (factorioExit) {
    history.replaceState(state, '');
    return end(factorioExit);
  }
  if (openedFiles.length) {
    delete state.openedFiles;
    history.replaceState(state, '');
  }
  // Take files before SDL copies them into its temporary filesystem. SDL keeps text drops.
  for (const type of ['dragover', 'drop']) {
    addEventListener(type, (e) => {
      if (!e.dataTransfer.types.includes('Files')) return;
      e.preventDefault();
      e.stopPropagation();
      if (type == 'drop') openFiles(e.dataTransfer.files);
    }, { ...live, capture: true });
  }
  const { controller } = navigator.serviceWorker;
  const registration = await navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' });
  if (!(await lock({ ifAvailable: true }))) {
    status.textContent = 'Factorio is open in another tab. It starts here when that tab closes.';
    await lock({});
    status.textContent = '';
  }
  if (navigator.serviceWorker.controller != controller) return reload();
  // The installed build compiles and the graphics adapter comes while the host is asked for its build (the first line
  // of its sw.js), which installs when it is another (registration.update() alone takes 3 s in Chromium). A host that
  // does not answer within 5 s counts as offline, and the installed build starts.
  const compiled = controller && crossOriginIsolated ? compileGame() : null;
  compiled?.catch(() => {});
  // Browsers fall back to nothing when WebGPU has no adapter; the module then renders with WebGL2.
  const gpu = navigator.gpu?.requestAdapter();
  let installed;
  if (controller) {
    const channel = new MessageChannel();
    controller.postMessage('build', [channel.port2]);
    installed = new Promise((ok) => (channel.port1.onmessage = (e) => ok(e.data)));
    const check = async () => {
      const host = await (await fetch('sw.js', { cache: 'no-store' })).text();
      if (!host.startsWith(`const build = ${JSON.stringify(await installed)};`)) await registration.update();
    };
    const timeout = new Promise((ok) => setTimeout(ok, 5000));
    await Promise.race([check(), timeout]).catch((e) => console.warn(`No update check: ${e.message}`));
  }
  const update = registration.installing ?? registration.waiting;
  if (update) {
    status.textContent = 'Downloading the game';
    new BroadcastChannel('install').onmessage = ({ data }) => report('Downloading the game', data);
    update.postMessage('activate');
    if ((await settled(update)) == 'activated') return reload();
    if (!crossOriginIsolated) throw new Error(`${status.textContent}. Reloading the page continues the download.`);
  }
  // Another tab's update, activated while this one waited, serves another build's files.
  if (navigator.serviceWorker.controller != controller) return reload();
  // A page loaded around the service worker, as with a forced reload, goes through it once reloaded.
  if (!crossOriginIsolated || !controller) {
    if (!registration.active) throw new Error('Installing the game failed. Reloading the page tries again.');
    if (controller) throw new Error('The page is not cross-origin isolated.');
    return reload();
  }
  if (await prepare(registration.scope, await installed, running.signal)) return reload();
  status.textContent = 'Starting Factorio';
  // Firefox asks the player, so only once. Chromium (userAgentData) decides silently and may agree later.
  const noticed = localStorage.getItem('storageNotice');
  const asked = (!noticed || navigator.userAgentData) && navigator.storage.persist().catch(() => {});
  if (navigator.userAgentData) await asked;
  if (!noticed && !(await navigator.storage.persisted())) {
    localStorage.setItem('storageNotice', '1');
    status.textContent += '\n\nIf this device runs out of space, the browser may delete your saves. You can export copies from Load game.';
  }
  const { relay, useRelay, server } = network();
  const adapter = await gpu;
  const canvas = document.getElementById('canvas');
  // SDL gives the game keyboard focus, which text input needs, at each window focus event only while the canvas is
  // the focused element; otherwise a tab switch during loading leaves text fields dead.
  canvas.focus();
  // While the game runs it takes the input it uses before the browser acts on it (SDL passes keys and the wheel to
  // the game's thread, too late to cancel them), and leaving during play asks first. Page dialogs keep their keys.
  const stop = (e) => e.preventDefault();
  canvas.addEventListener('contextmenu', stop, live);
  canvas.addEventListener('wheel', stop, { ...live, passive: false });
  // middle-click scrolling and paste, back and forward
  for (const type of ['mousedown', 'mouseup', 'auxclick']) {
    canvas.addEventListener(type, (e) => (e.button == 1 || e.button > 2) && stop(e), live);
  }
  const game = (e) => !e.target.closest?.('dialog');
  addEventListener('keydown', (e) => {
    if (!game(e)) return;
    if (e.isComposing || e.keyCode == 229) return e.stopImmediatePropagation();
    if (canvas.onpaste && ((e.ctrlKey || e.metaKey) && !e.altKey && e.code == 'KeyV' ||
        e.shiftKey && e.key == 'Insert')) return;
    const named = e.key.length > 1 && e.key != 'Dead' && [...e.key].length > 1;
    const combined = (e.ctrlKey || e.altKey || e.metaKey) && !e.getModifierState('AltGraph');
    if (named || combined) stop(e);
  }, live);
  // EditContext delivers text through textupdate. Otherwise SDL receives keypress, and the browser skips its
  // find-as-you-type action.
  addEventListener('keypress', (e) => {
    if (!game(e)) return;
    if (canvas.editContext) e.stopImmediatePropagation();
    else stop(e);
  }, live);
  // Escape and the browser's reserved combinations reach the game only through a keyboard lock (Chromium).
  document.addEventListener('fullscreenchange', () => {
    if (document.fullscreenElement) navigator.keyboard?.lock().catch((e) => console.warn(`No keyboard lock: ${e.message}`));
  }, live);
  // The game restarts itself (after mod changes, for one) with new arguments, which the reloaded page passes on.
  const restart = JSON.parse(sessionStorage.getItem('arguments') ?? '[]');
  sessionStorage.removeItem('arguments');
  if (server && !restart.length) restart.push('--mp-connect', server);
  const finish = (message) => {
    if (running.signal.aborted) return;
    running.abort();
    try {
      reload(message);
    } catch (e) {
      // If the browser cannot save the history entry, keep the original error visible.
      end(message ?? e.message);
    }
  };
  window.Module = {
    onFirstFrame: () => { status.textContent = ''; },
    onPlaying: playSession(running.signal),
    openedFiles,
    // Emscripten moves Module.canvas to the game's thread, where WebGL2 draws; wink draws WebGPU from this thread.
    canvas: adapter ? document.createElement('canvas') : canvas,
    winkCanvas: canvas,
    // The backend, then the command line; at /usr/bin the game looks for its data in /usr/share/factorio.
    arguments: [adapter ? 'webgpu' : 'webgl2', '/usr/bin/factorio', ...restart],
    preRun: [() => (Module.ENV.WISP_URL = relay)],
    useRelay,
    locateFile: (path) => (path.endsWith('.wasm') ? 'game.wasm' : path),
    instantiateWasm:
      compiled &&
      ((imports, done) =>
        void compiled
          .then(async (module) => done(await WebAssembly.instantiate(module, imports), module))
          .catch((e) => Module.onAbort(e.message))),
    // Defined here, output of every thread reaches the page's console.
    print: (text) => console.log(text),
    printErr: (text) => console.error(text),
    onAbort: (what) => finish(`Stopped: ${what}`),
    onRestart: (args) => sessionStorage.setItem('arguments', JSON.stringify(args.slice(1))),
    onExit: (code) => {
      if (sessionStorage.getItem('arguments')) return finish();
      finish(code ? `Factorio stopped with exit status ${code}.` : 'Factorio has exited.');
    },
  };
  const script = document.createElement('script');
  script.src = 'game.js';
  document.body.append(script);
}

start().catch((e) => {
  end(e.name == 'QuotaExceededError' ? 'Not enough storage to install the game. Free up disk space and try again.' : e.message);
});
