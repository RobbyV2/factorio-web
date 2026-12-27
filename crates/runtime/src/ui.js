addToLibrary({
  // Every worker asks this on each heap growth.
  $getHeapMax__deps: ['ui_memory_limit'],
  $getHeapMax: () => _ui_memory_limit() * 1048576 || {{{ MEMORY64 == 1 ? MAXIMUM_MEMORY : Math.min(MAXIMUM_MEMORY, FOUR_GB - WASM_PAGE_SIZE) }}},
  ui_memory_load__proxy: 'sync',
  ui_memory_load: () => {
    if (ENVIRONMENT_IS_NODE) return 0;
    // An interrupted start must not keep the player out of Settings.
    if (sessionStorage.getItem('memoryBoot')) {
      sessionStorage.removeItem('memoryBoot');
      localStorage.removeItem('memoryLimit');
      console.warn('Startup did not finish. Removed the game memory limit.');
      return 0;
    }
    const limit = Number(localStorage.getItem('memoryLimit'));
    if (limit) sessionStorage.setItem('memoryBoot', '1');
    return limit;
  },
  ui_memory_ready__proxy: 'async',
  ui_memory_ready: () => {
    if (!ENVIRONMENT_IS_NODE) sessionStorage.removeItem('memoryBoot');
  },
  ui_memory_save__proxy: 'sync',
  ui_memory_save: (limit) => {
    try {
      if (limit) localStorage.setItem('memoryLimit', limit);
      else localStorage.removeItem('memoryLimit');
      return true;
    } catch {
      return false;
    }
  },
  // where Ctrl+W closes the page
  ui_ask_controls__proxy: 'sync',
  ui_ask_controls: () => {
    if (ENVIRONMENT_IS_NODE || /Mac/.test(navigator.platform) || !matchMedia('(display-mode: browser)').matches) return false;
    try {
      if (localStorage.getItem('controlsAsked')) return false;
      localStorage.setItem('controlsAsked', '1');
      return true;
    } catch {
      return false;
    }
  },
  ui_firefox__proxy: 'sync',
  ui_firefox: () => !navigator.userAgentData,
  ui_playing__proxy: 'async',
  ui_playing__deps: ['ui_memory_ready'],
  ui_playing: (playing) => {
    if (playing) _ui_memory_ready();
    Module.onPlaying?.(!!playing);
  },
  // Importing a mod restarts the game, so its thread waits for the menus.
  ui_watch_files__proxy: 'async',
  ui_watch_files__sig: 'vp',
  ui_watch_files: (ready) => {
    if (!Module.openedFiles) return;
    Module.onFiles = () => Atomics.store(HEAP32, {{{ getHeapOffset('ready', 'i32') }}}, 1);
    if (Module.openedFiles.length) Module.onFiles();
  },
  // Saves can contain info.json, mods nested scenarios.
  $uiArchive: async (file) => {
    if (file.size < 22 || !Number.isSafeInteger(file.size)) return;
    let start, view;
    const read = async (at) => {
      start = at;
      view = new DataView(await file.slice(at, at + (128 << 10)).arrayBuffer());
    };
    const word = (at) => view.getUint16(at - start, true);
    const dword = (at) => view.getUint32(at - start, true);
    const qword = (at) => Number(view.getBigUint64(at - start, true));
    const text = new TextDecoder();
    let end = file.size - 22;
    const first = Math.max(0, end - 65535);
    await read(Math.max(0, first - 20));
    while (end >= first && (dword(end) != 0x06054b50 || end + 22 + word(end + 20) != file.size)) end--;
    if (end < first || dword(end + 4) || word(end + 8) != word(end + 10)) return;
    let at = dword(end + 16);
    let entries = word(end + 10);
    if (at + dword(end + 12) != end) {
      // ZIP64's locator precedes the end record.
      const locator = end - 20;
      if (locator < 0 || dword(locator) != 0x07064b50 || dword(locator + 4) || dword(locator + 16) != 1) return;
      end = qword(locator + 8);
      if (end + 56 > locator) return;
      if (end < start) await read(end);
      if (dword(end) != 0x06064b50 || end + 12 + qword(end + 4) != locator || qword(end + 16)) return;
      entries = qword(end + 32);
      at = qword(end + 48);
      if (qword(end + 24) != entries || at + qword(end + 40) != end) return;
    }
    if (entries > (end - at) / 46) return;
    const header = start ? new DataView(await file.slice(0, 4).arrayBuffer()) : view;
    if (header.getUint32(0, true) != 0x04034b50) return;
    let kind;
    for (let n = entries; n; n--) {
      if (at + 46 > end) return;
      if (at < start || at + 46 > start + view.byteLength) await read(at);
      if (dword(at) != 0x02014b50 || (word(at + 8) & 1)) return;
      const len = word(at + 28);
      const name = at + 46;
      at = name + len + word(at + 30) + word(at + 32);
      if (at > end) return;
      if (name + len > start + view.byteLength) await read(name);
      const path = text.decode(new Uint8Array(view.buffer, name - start, len));
      if (/^\/|[\\\x00-\x1f]|(^|\/)\.\.(\/|$)/.test(path)) return;
      if (/^[^/]+\/level\.dat0?$/.test(path)) kind = 'save';
      if (/^[^/]+\/info\.json$/.test(path)) kind ??= 'mod';
    }
    return at == end ? kind : undefined;
  },
  $uiFiles: new Map(),
  $uiAnswer: (word, value) => {
    const index = {{{ getHeapOffset('word', 'i32') }}};
    Atomics.store(HEAP32, index, value);
    Atomics.notify(HEAP32, index);
  },
  $uiNotice__deps: ['ui_notice', '$stringToNewUTF8'],
  $uiNotice: (title, message) =>
    _ui_notice({{{ to64('stringToNewUTF8(title)') }}}, {{{ to64('stringToNewUTF8(message)') }}}),
  ui_pick__proxy: 'async',
  ui_pick__sig: 'vpp',
  ui_pick__deps: ['malloc', '$UTF8ToString', '$stringToNewUTF8', '$uiArchive', '$uiFiles', '$uiAnswer', '$uiNotice'],
  ui_pick: (pick, target) => {
    const expected = UTF8ToString(target);
    let input;
    const done = (n) => {
      input?.remove();
      if (input) input.oncancel = input.onchange = null;
      uiAnswer(pick, n);
    };
    const read = async (files) => {
      if (!files.length) return done(0);
      const stride = {{{ 2 * POINTER_SIZE + 8 }}};
      const list = _malloc(stride * files.length);
      if (!list) {
        uiNotice('Opening files', 'Not enough memory to open these files.');
        return done(0);
      }
      let count = 0;
      for (const item of files) {
        try {
          const file = item.getFile ? await item.getFile() : item;
          if (!/^[^/\\\x00-\x1f]+\.zip$/i.test(file.name)) throw new Error('Choose a .zip file.');
          const kind = await uiArchive(file);
          if (!kind || (expected && expected != kind)) {
            throw new Error(`Choose a Factorio ${expected || 'save or mod'} zip.`);
          }
          const name = file.name.slice(0, -4) + '.zip';
          const filename = stringToNewUTF8(name);
          if (!filename) throw new Error('Not enough memory.');
          uiFiles.set(filename, file);
          const entry = list + stride * count++;
          {{{ makeSetValue('entry', 0, 'filename', '*') }}};
          {{{ makeSetValue('entry', POINTER_SIZE, "kind == 'mod'", 'i32') }}};
          {{{ makeSetValue('entry', 2 * POINTER_SIZE, 'file.size', 'u64') }}};
        } catch (e) {
          uiNotice(item.name, e.message);
        }
      }
      {{{ makeSetValue('pick', POINTER_SIZE, 'list', '*') }}};
      done(count);
    };
    if (!expected) return void read(Module.openedFiles.splice(0));
    input = document.createElement('input');
    Object.assign(input, { type: 'file', accept: '.zip', multiple: true });
    input.oncancel = () => done(0);
    input.onchange = () => {
      const files = [...input.files];
      input.remove();
      input.oncancel = input.onchange = null;
      read(files);
    };
    input.hidden = true;
    document.body.append(input);
    try {
      if (input.showPicker) input.showPicker();
      else input.click();
    } catch {
      done(-1);
    }
  },
  ui_chunk__proxy: 'async',
  ui_chunk__sig: 'vpdppp',
  ui_chunk__deps: ['$uiFiles', '$uiAnswer'],
  ui_chunk: async (name, at, buf, len, ready) => {
    try {
      const bytes = await uiFiles.get(name).slice(at, at + len).arrayBuffer();
      if (bytes.byteLength != len) throw new Error('Incomplete file read');
      HEAPU8.set(new Uint8Array(bytes), buf);
      uiAnswer(ready, 1);
    } catch (e) {
      err(e.message);
      uiAnswer(ready, 0);
    }
  },
  ui_release__proxy: 'sync',
  ui_release__sig: 'vp',
  ui_release__deps: ['$uiFiles'],
  ui_release: (name) => uiFiles.delete(name),

  ui_download__proxy: 'sync',
  ui_download__sig: 'vpi',
  ui_download__deps: ['$UTF8ToString', '$uiExport', '$uiNotice'],
  ui_download: (path, direct) => {
    uiExport(UTF8ToString(path), direct).catch((e) => uiNotice('Export failed', e.message));
  },
  $uiExport__deps: ['ui_share_cancelled', '$stringToNewUTF8'],
  $uiExport: async (path, direct) => {
    if (!path.startsWith('/home/web_user/') || !/\.zip$/i.test(path)) throw new Error('Select a saved game zip.');
    const parts = path.slice('/home/'.length).split('/');
    const name = parts.pop();
    let dir = await navigator.storage.getDirectory();
    for (const part of parts) dir = await dir.getDirectoryHandle(part);
    const snapshot = await (await dir.getFileHandle(name)).getFile();
    const file = new File([snapshot], name, { type: 'application/zip' });
    const download = () => {
      const a = document.createElement('a');
      a.download = file.name;
      a.href = URL.createObjectURL(file);
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 60000);
    };
    const share = { files: [file] };
    if (!direct && navigator.userActivation.isActive && navigator.canShare?.(share)) {
      try {
        await navigator.share(share);
      } catch (e) {
        if (e.name == 'AbortError') _ui_share_cancelled({{{ to64('stringToNewUTF8(path)') }}});
        else download();
      }
    } else download();
  },
  ui_open__proxy: 'sync',
  ui_open__sig: 'ip',
  ui_open__deps: ['$UTF8ToString'],
  ui_open: (url) => navigator.userActivation.isActive && !!window.open(UTF8ToString(url), '_blank'),
  // Credentials belong to the page, so the ID names the destination too.
  ui_login_store__proxy: 'sync',
  ui_login_store__sig: 'vppp',
  ui_login_store__deps: ['$UTF8ToString'],
  ui_login_store: (address, name, password) => {
    if (!globalThis.PasswordCredential || !navigator.credentials) return;
    const relay = UTF8ToString(address);
    const user = UTF8ToString(name);
    try {
      const target = relay ? new URL(relay).href : 'factorio.com';
      const login = new PasswordCredential({
        id: target + '#' + encodeURIComponent(user),
        name: user + ' at ' + target,
        password: UTF8ToString(password),
      });
      navigator.credentials.store(login).catch((e) => console.warn('Could not save login:', e.name));
    } catch (e) {
      console.warn('Could not save login:', e.name);
    }
  },
  // kind: 1 for the game's account, 2 for the relay
  $loginRequest: null,
  ui_login_offer__proxy: 'async',
  ui_login_offer__deps: ['$loginRequest', '$stringToNewUTF8', 'ui_login_chosen'],
  ui_login_offer: (dialog, request) => {
    if (!globalThis.PasswordCredential || !navigator.credentials) return;
    loginRequest?.abort();
    if (!dialog) return;
    loginRequest = new AbortController();
    const { signal } = loginRequest;
    navigator.credentials.get({ password: true, mediation: 'required', signal }).then((login) => {
      if (!login || signal.aborted || login.type != 'password') return;
      const split = login.id.indexOf('#');
      if (split < 1) return;
      const target = login.id.slice(0, split);
      const user = decodeURIComponent(login.id.slice(split + 1));
      let url;
      try { url = new URL(target); } catch {}
      if (dialog == 1 ? target != 'factorio.com'
        : !['ws:', 'wss:'].includes(url?.protocol) || url.username || url.password) return;
      if (!user || !login.password || (user + login.password).includes('\0')) return;
      const values = [url?.href ?? '', user, login.password];
      _ui_login_chosen(request, ...values.map((s) => {{{ to64('stringToNewUTF8(s)') }}}));
    }).catch((e) => {
      if (!signal.aborted) console.warn('Could not get login:', e.name);
    });
  },
});
