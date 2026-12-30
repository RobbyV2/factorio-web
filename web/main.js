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

// An installed app waits for the whole build, a tab can play during the download.
const fullInstall = 'installed:' + new URL('.', location.href).pathname;
const app = () => localStorage.setItem(fullInstall, '1');
const launched = new URL(location.href).searchParams.has('app') || navigator.standalone ||
  ['standalone', 'fullscreen', 'minimal-ui', 'window-controls-overlay'].some((mode) => matchMedia(`(display-mode: ${mode})`).matches);
addEventListener('appinstalled', app);

async function compileGame() {
  const response = await fetch('game.wasm');
  // Chromium's code cache for a fetched response pauses the game for tens of ms.
  return WebAssembly.compileStreaming(new Response(response.body, response));
}

const installError = (e) => e.name == 'QuotaExceededError'
  ? 'Not enough storage to install the game. Free up disk space and try again.' : e.message;

function prepare(scope, build, signal, finish, overlap) {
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
    const fail = (e) => playing ? finish(installError(e)) : reject(e);
    worker.onmessage = ({ data }) => {
      if (data.progress && !playing) {
        if (data.progress.stored == data.progress.total) status.textContent = 'Preparing game';
        else report('Loading', data.progress);
      }
      if (data.error) fail(data.error);
      if (data.paused) console.warn('Background installation paused:', data.paused);
      if (data.ready) {
        playing = true;
        resolve(data.reload);
      }
      // only once the game works offline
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
      fail(new Error(e.message || 'Could not load the installer.'));
    };
    worker.postMessage({ scope, build, stream: !localStorage.getItem(fullInstall), overlap });
  });
}

const end = (text) => {
  status.textContent = '';
  document.getElementById('canvas')?.remove();
  document.querySelector('#end p').textContent = text;
  document.getElementById('end').hidden = false;
};

// The data's OPFS handles are exclusive to one tab.
const lock = (options) =>
  new Promise((held) =>
    navigator.locks.request('factorio', options, (lock) => (held(!!lock), lock && new Promise(() => {}))),
  );

// Only an address can enter the command line from a link.
function serverAddress(value) {
  const match = /^(?:web\+factorio:(?:\/\/)?)?(\[[\da-f:.]+\]|[a-z\d][a-z\d.-]*)(?::(\d{1,5}))?\/?$/i.exec(value);
  if (!match) return;
  const [, host, port] = match;
  try { new URL('http://' + host); } catch { return; }
  if (port && (+port < 1 || +port > 65535)) return;
  return port ? host + ':' + port : host;
}

// The page keeps a relay's address, never a login.
function relayAddress(value) {
  let url;
  try { url = new URL(value); } catch { return; }
  if (/^wss?:\/\//i.test(value) && !url.href.includes('#') && !url.username && !url.password) return url;
}

function network() {
  const own = `${location.protocol == 'https:' ? 'wss' : 'ws'}://${location.hostname}:4000/`;
  const saved = relayAddress(localStorage.getItem('relay'));
  if (!saved) localStorage.removeItem('relay');
  let relay = saved?.href ?? own;
  const useRelay = (value, fromLink = false, invalid = alert) => {
    const url = relayAddress(value);
    if (!url) {
      invalid('Enter a ws:// or wss:// address without a login or fragment. Use the separate login fields in Settings → Relay.');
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

// SDL handles input on the game's thread, too late to cancel it.
function takeInput(canvas, live) {
  // SDL gives text input focus only while the canvas has it.
  canvas.focus();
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
  // With EditContext text comes by textupdate. Otherwise this stops find-as-you-type.
  addEventListener('keypress', (e) => {
    if (!game(e)) return;
    if (canvas.editContext) e.stopImmediatePropagation();
    else stop(e);
  }, live);
  // Escape and reserved combinations need a keyboard lock (Chromium).
  document.addEventListener('fullscreenchange', () => {
    if (document.fullscreenElement) navigator.keyboard?.lock().catch((e) => console.warn(`No keyboard lock: ${e.message}`));
  }, live);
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
  // Files can arrive before the reload to a new build.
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
  // Reloading drops the heap, the workers and the lock.
  if (factorioExit) {
    history.replaceState(state, '');
    return end(factorioExit);
  }
  if (openedFiles.length) {
    delete state.openedFiles;
    history.replaceState(state, '');
  }
  // SDL would copy them into its temporary file system.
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
  // registration.update() alone takes 3 s in Chromium.
  let compiled, installed;
  // Without an adapter the game draws with WebGL2.
  const gpu = navigator.gpu?.requestAdapter();
  if (controller) {
    const channel = new MessageChannel();
    controller.postMessage('build', [channel.port2]);
    installed = new Promise((ok) => (channel.port1.onmessage = (e) => ok(e.data)));
    const check = async () => {
      const host = await (await fetch('sw.js', { cache: 'no-store' })).text();
      if (!host.startsWith(`const build = ${JSON.stringify(await installed)};`)) await registration.update();
    };
    const timeout = new Promise((ok) => setTimeout(ok, 5000));
    const checking = Promise.race([check(), timeout]).catch((e) => console.warn(`No update check: ${e.message}`));
    // Activation and publishing a new build each reload the page.
    if (crossOriginIsolated) {
      const { scope } = registration;
      const current = await (await caches.match(scope, { cacheName: scope }))?.text();
      const stable = !current || current.startsWith(`${scope} local-`) || current == `${scope} ${await installed}`;
      if (stable && !registration.installing && !registration.waiting) {
        compiled = compileGame();
        compiled.catch(() => {});
      }
    }
    await checking;
  }
  const update = registration.installing ?? registration.waiting;
  if (update) {
    status.textContent = 'Downloading the game';
    new BroadcastChannel('install').onmessage = ({ data }) => report('Downloading the game', data);
    update.postMessage('activate');
    if ((await settled(update)) == 'activated') return reload();
    if (!crossOriginIsolated) throw new Error(`${status.textContent}. Reloading the page continues the download.`);
  }
  // Another tab's update serves another build's files.
  if (navigator.serviceWorker.controller != controller) return reload();
  // A forced reload goes around the service worker.
  if (!crossOriginIsolated || !controller) {
    if (!registration.active) throw new Error('Installing the game failed. Reloading the page tries again.');
    if (controller) throw new Error('The page is not cross-origin isolated.');
    return reload();
  }
  const finish = (message) => {
    if (running.signal.aborted) return;
    running.abort();
    try {
      reload(message);
    } catch (e) {
      // If the history entry cannot be saved, the error stays visible.
      end(message ?? e.message);
    }
  };
  const overlap = (navigator.deviceMemory ?? 8) > 4 && !localStorage.getItem('memoryLimit');
  const image = compiled && overlap ? fetch('image.bin').then((r) => r.ok ? r.arrayBuffer() : null).catch(() => null) : null;
  if (await prepare(registration.scope, await installed, running.signal, finish, overlap)) return reload();
  status.textContent = 'Starting Factorio';
  // Firefox asks the player, so only once. Chromium decides silently and may agree later.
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
  takeInput(canvas, live);
  const restart = JSON.parse(sessionStorage.getItem('arguments') ?? '[]');
  sessionStorage.removeItem('arguments');
  if (server && !restart.length) restart.push('--mp-connect', server);
  if (running.signal.aborted) return;
  window.Module = {
    imageBytes: image,
    onFirstFrame: () => { status.textContent = ''; },
    onPlaying: playSession(running.signal),
    openedFiles,
    // Emscripten moves Module.canvas to the game's thread. wink draws from this one.
    canvas: adapter ? document.createElement('canvas') : canvas,
    winkCanvas: canvas,
    // At /usr/bin the game looks for its data in /usr/share/factorio.
    arguments: [adapter ? 'webgpu' : 'webgl2', '/usr/bin/factorio', ...restart],
    preRun: [() => (Module.ENV.WISP_URL = relay)],
    useRelay,
    locateFile: (path) => (path.endsWith('.wasm') ? 'game.wasm' : path),
    instantiateWasm: (imports, done) =>
      void (compiled ?? compileGame())
        .then(async (module) => done(await WebAssembly.instantiate(module, imports), module))
        .catch((e) => Module.onAbort(e.message)),
    // Defined here, output of every thread reaches the console.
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

start().catch((e) => end(installError(e)));
