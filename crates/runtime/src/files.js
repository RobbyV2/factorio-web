// The OPFS side of files.cpp, on each backend's proxy thread.
//
// Game file positions come from the build. Each immutable OPFS pack opens once.
addToLibrary({
  $opfsErrno: (e) => {
    const errno = {
      NotFoundError: {{{ cDefs.ENOENT }}},
      NoModificationAllowedError: {{{ cDefs.EBUSY }}},
      InvalidModificationError: {{{ cDefs.ENOTEMPTY }}},
      TypeMismatchError: {{{ cDefs.ENOTDIR }}},
      QuotaExceededError: {{{ cDefs.ENOSPC }}},
      NS_ERROR_FILE_NO_DEVICE_SPACE: {{{ cDefs.ENOSPC }}},
    }[e.name];
    if (!errno) err(`${e.message} (${e.name})`);
    return -(errno ?? {{{ cDefs.EIO }}});
  },

  $opfsAnswer__deps: ['$opfsErrno', 'emscripten_proxy_finish'],
  $opfsAnswer: async (ctx, out, call) => {
    let result;
    try {
      result = (await call()) ?? 0;
    } catch (e) {
      result = opfsErrno(e);
    }
    {{{ makeSetValue('out', 0, 'result', 'i32') }}};
    _emscripten_proxy_finish({{{ to64('ctx') }}});
  },

  $opfsSync__deps: ['$opfsErrno'],
  $opfsSync: (call) => {
    try {
      return call() ?? 0;
    } catch (e) {
      return opfsErrno(e);
    }
  },

  // A reloaded page's previous workers can hold the file for a moment.
  $opfsRetry: async (call) => {
    for (let wait = 50; ; wait *= 2) {
      try {
        return await call();
      } catch (e) {
        if (e.name != 'NoModificationAllowedError' || wait > 3200) throw e;
        await new Promise((ok) => setTimeout(ok, wait));
      }
    }
  },

  $gamePacks: [],
  $soundCache: new Map(),
  // A writer creates an empty file before it publishes the verified contents.
  // Check the size without taking an exclusive lock that could block the writer.
  $openPack__deps: ['$opfsRetry'],
  $openPack: async (pack) => {
    let file;
    try {
      file = await pack.dir.getFileHandle(pack.hash);
      if ((await file.getFile()).size != pack.size) return false;
    } catch (e) {
      if (e.name == 'NotFoundError') return false;
      throw e;
    }
    pack.access = await opfsRetry(() => file.createSyncAccessHandle());
    return true;
  },

  _data_list__sig: 'vppp',
  _data_list__deps: ['$gamePacks', '$soundCache', '$openPack', '$opfsAnswer', '$stringToNewUTF8'],
  _data_list: (ctx, list, out) =>
    opfsAnswer(ctx, out, async () => {
      const [text, [count, packs, , , sounds = []], root] = await Promise.all([
        fetch('data.txt').then((r) => r.text()),
        fetch('packs.json').then((r) => r.json()),
        navigator.storage.getDirectory(),
      ]);
      const scope = encodeURIComponent(new URL('.', location.href).pathname);
      const dir = await (await root.getDirectoryHandle('.data')).getDirectoryHandle(scope);
      // Repeated identical packs use the same exclusive handle.
      const unique = new Map();
      for (const [hash, size] of packs.slice(0, count)) {
        if (!unique.has(hash)) unique.set(hash, { dir, hash, size });
        gamePacks.push(unique.get(hash));
      }
      for (const [length, ...entry] of sounds) soundCache.set(length, entry);
      const results = await Promise.allSettled(Array.from(unique.values(), openPack));
      const failed = results.find((r) => r.status == 'rejected');
      if (failed) {
        for (const { access } of unique.values()) access?.close();
        gamePacks.length = 0;
        throw failed.reason;
      }
      {{{ makeSetValue('list', 0, 'stringToNewUTF8(text)', '*') }}};
    }),

  $requestPack__deps: ['$openPack'],
  $requestPack: async (pack) => {
    const channel = new BroadcastChannel('packs:' + new URL('.', location.href).href);
    let timer;
    try {
      // A finished installer may have closed its channel. Check disk immediately
      // after asking, then again on reply. Retry once if the worker disappears.
      for (const timeout of [30000, 120000]) {
        const reply = new Promise((resolve) => {
          channel.onmessage = ({ data }) => {
            if (data?.complete || data?.ready == pack.hash) resolve(data);
          };
          timer = setTimeout(resolve, timeout);
        });
        channel.postMessage({ need: pack.hash });
        if (await openPack(pack)) return;
        const result = await reply;
        clearTimeout(timer);
        if (await openPack(pack)) return;
        if (result?.error) throw new Error(result.error);
      }
      throw new Error(`Game data unavailable: ${pack.hash}`);
    } finally {
      clearTimeout(timer);
      channel.close();
    }
  },

  _data_open__sig: 'vpip',
  _data_open__deps: ['$gamePacks', '$opfsAnswer', '$requestPack'],
  _data_open: (ctx, index, out) =>
    opfsAnswer(ctx, out, async () => {
      const pack = gamePacks[index];
      if (!pack.access) {
        pack.pending ??= requestPack(pack).finally(() => { pack.pending = null; });
        await pack.pending;
      }
    }),

  $readPack__deps: ['$gamePacks'],
  $readPack: (pack, offset, bytes) => {
    const access = gamePacks[pack].access;
    if (!access) return -{{{ cDefs.EAGAIN }}};
    let done = 0;
    while (done < bytes.length) {
      const n = access.read(bytes.subarray(done), { at: offset + done });
      if (!n) throw new Error('short game data read');
      done += n;
    }
    return done;
  },

  _data_read__sig: 'pppii',
  _data_read__deps: ['$readPack', '$opfsSync'],
  _data_read: (buf, len, pack, offset) =>
    opfsSync(() => readPack(pack, offset, HEAPU8.subarray(buf, buf + len))),

  // Length is only an index. Compare the complete input, including for mods.
  // Never wait on a download for this optional cache.
  _data_sample__sig: 'ipipi',
  _data_sample__deps: ['$soundCache', '$gamePacks', '$readPack'],
  _data_sample: (source, length, dest, size) => {
    const entry = soundCache.get(length);
    if (!entry) return 0;
    const [pack, offset, bytes, pcm, start] = entry;
    if (!gamePacks[pcm]?.access || !gamePacks[pack]?.access) return 0;
    try {
      if (!dest) {
        const input = new Uint8Array(length);
        if (readPack(pack, offset, input) !== length) return 0;
        const live = HEAPU8.subarray(source, source + length);
        for (let i = 0; i < length; ++i) if (input[i] !== live[i]) return 0;
        return bytes;
      }
      if (size === bytes && readPack(pcm, start, HEAPU8.subarray(dest, dest + size)) === size) return size;
    } catch {}
    return 0;
  },

  $home: { next: 1, handles: new Map(), names: new Map(), access: new Map(), snapshots: new Map() },

  // Retire a removed or replaced handle after the disk operation succeeds. Never
  // reuse an id: an open descriptor keeps its own snapshot until the last close.
  $homeEntry__deps: ['$home'],
  $homeEntry: (parent, name, handle, id) => {
    if (id !== undefined) home.names.delete(home.handles.get(id).key);
    const key = `${parent}/${name}`;
    home.handles.delete(home.names.get(key));
    if (!handle) {
      home.names.delete(key);
      return;
    }
    id ??= home.next++;
    home.handles.set(id, { handle, key });
    home.names.set(key, id);
    return id;
  },

  // Finishes the replacements a crash cut short, and removes files a closed tab left half written: fs.rs's, and the
  // game's name.tmp.zip saves, which it would offer as the newest. A whole one has a ZIP end record of 22 bytes ahead of
  // a comment of at most 65535.
  $homeRecover__deps: ['$opfsRetry'],
  $homeRecover: async (dir, path) => {
    for (const file of await Array.fromAsync(dir.values())) {
      const { name, kind } = file;
      if (kind != 'file') continue;
      const to = name.replace(/\.factorio-web-replacing$/, '');
      let partial = name.endsWith('.factorio-web-new');
      if (path == '.factorio/saves/' && name.endsWith('.tmp.zip')) {
        const end = new TextDecoder('latin1').decode(await (await file.getFile()).slice(-65557).arrayBuffer());
        partial = end.lastIndexOf('PK\x05\x06', end.length - 22) < 0;
      }
      const step = to != name ? () => file.move(dir, to) : partial && (() => dir.removeEntry(name));
      if (step) await opfsRetry(step).catch((e) => err(`Recovering ${name} failed (${e.message})`));
    }
  },

  // An entry's handle gets its line number as id.
  _home_list__sig: 'vppp',
  _home_list__deps: ['$home', '$homeEntry', '$homeRecover', '$opfsAnswer', '$stringToNewUTF8'],
  _home_list: (ctx, list, out) =>
    opfsAnswer(ctx, out, async () => {
      const opfs = await navigator.storage.getDirectory();
      const root = await opfs.getDirectoryHandle('web_user', { create: true });
      const lines = [];
      const walk = async (dir, path, parent) => {
        await homeRecover(dir, path);
        for await (const handle of dir.values()) {
          const at = path + handle.name;
          // files.cpp refuses to make names that would split a line.
          if (handle.name.includes('\n')) {
            err(`Left out ${JSON.stringify(at)} in web_user: its name has a newline`);
            continue;
          }
          const id = homeEntry(parent, handle.name, handle);
          if (handle.kind == 'file') {
            const file = await handle.getFile();
            lines.push(`0 ${file.size} ${file.lastModified} ${at}\n`);
          } else {
            lines.push(`${at}/\n`);
            await walk(handle, `${at}/`, id);
          }
        }
      };
      home.handles.set(0, { handle: root });
      await walk(root, '', 0);
      const text = lines.join('');
      {{{ makeSetValue('list', 0, 'stringToNewUTF8(text)', '*') }}};
    }),

  _home_insert__sig: 'vpipip',
  _home_insert__deps: ['$home', '$homeEntry', '$opfsAnswer', '$UTF8ToString'],
  _home_insert: (ctx, parent, name, dir, out) =>
    opfsAnswer(ctx, out, async () => {
      const get = dir ? 'getDirectoryHandle' : 'getFileHandle';
      const path = UTF8ToString(name);
      const handle = await home.handles.get(parent).handle[get](path, { create: true });
      return homeEntry(parent, path, handle);
    }),

  _home_remove__sig: 'vpipp',
  _home_remove__deps: ['$home', '$homeEntry', '$opfsAnswer', '$UTF8ToString'],
  _home_remove: (ctx, parent, name, out) =>
    opfsAnswer(ctx, out, async () => {
      const path = UTF8ToString(name);
      await home.handles.get(parent).handle.removeEntry(path);
      homeEntry(parent, path);
    }),

  // Moves a file. Firefox removes a replaced file before it renames the new one, so the new one, complete, first takes
  // the free name `to`.factorio-web-replacing, from which homeRecover finishes after a crash. Once the file has moved,
  // the call succeeds: a snapshot is taken again, because Chromium's no longer reads.
  _home_move__sig: 'vpiipp',
  _home_move__deps: ['$home', '$homeEntry', '$opfsAnswer', '$UTF8ToString'],
  _home_move: (ctx, id, parent, name, out) =>
    opfsAnswer(ctx, out, async () => {
      const { handle, key } = home.handles.get(id);
      const dir = home.handles.get(parent).handle;
      const to = UTF8ToString(name);
      const replaces = home.names.has(`${parent}/${to}`);
      if (replaces) await handle.move(dir, `${to}.factorio-web-replacing`);
      try {
        await handle.move(dir, to);
      } catch (e) {
        const [from, old] = key.split('/');
        if (replaces) await handle.move(home.handles.get(+from).handle, old);
        throw e;
      }
      homeEntry(parent, to, handle, id);
      if (home.snapshots.has(id)) {
        await handle.getFile().then(
          (file) => home.snapshots.set(id, { file }),
          (e) => err(`Reading after moving ${to} failed (${e.message})`),
        );
      }
    }),

  _home_open__sig: 'vpiip',
  _home_open__deps: ['$home', '$opfsAnswer', '$opfsRetry'],
  _home_open: (ctx, id, write, out) =>
    opfsAnswer(ctx, out, async () => {
      const { handle } = home.handles.get(id);
      if (!write) return void home.snapshots.set(id, { file: await handle.getFile() });
      home.access.set(id, await opfsRetry(() => handle.createSyncAccessHandle()));
      home.snapshots.delete(id);
    }),

  // A file the game finished writing is on disk before its close returns, ahead of the rename that publishes it.
  _home_close__deps: ['$home', '$opfsSync'],
  _home_close: (id) =>
    opfsSync(() => {
      const access = home.access.get(id);
      home.access.delete(id);
      home.snapshots.delete(id);
      try {
        access?.flush();
      } finally {
        access?.close();
      }
    }),

  _home_read__sig: 'vpippdp',
  _home_read__deps: ['$home', '$opfsAnswer'],
  _home_read: (ctx, id, buf, len, at, out) =>
    opfsAnswer(ctx, out, async () => {
      const access = home.access.get(id);
      if (access) return access.read(HEAPU8.subarray(buf, buf + len), { at });
      // ZIP directory seeks stay small. Sequential reads share a window, discarded on close or rename.
      const s = home.snapshots.get(id);
      let done = 0;
      while (done < len && at + done < s.file.size) {
        const pos = at + done;
        if (!s.bytes || pos < s.start || pos >= s.end) {
          const sequential = pos == s.end;
          const window = sequential && s.file.size >= 16 << 20 ? 4 << 20 : 256 << 10;
          const size = Math.min(4 << 20, Math.max(len - done, sequential ? window : 0));
          s.bytes = new Uint8Array(await s.file.slice(pos, pos + size).arrayBuffer());
          if (!s.bytes.length) throw new Error('Short file read');
          s.start = pos;
          s.end = pos + s.bytes.length;
        }
        const n = Math.min(s.end - pos, len - done);
        HEAPU8.set(s.bytes.subarray(pos - s.start, pos - s.start + n), buf + done);
        done += n;
      }
      return done;
    }),

  _home_write__sig: 'pippd',
  _home_write__deps: ['$home', '$opfsSync'],
  // Firefox reports a full quota only by writing nothing.
  _home_write: (id, buf, len, at) =>
    opfsSync(() => home.access.get(id).write(HEAPU8.subarray(buf, buf + len), { at }) || (len && -{{{ cDefs.ENOSPC }}})),

  _home_truncate__deps: ['$home', '$opfsSync'],
  _home_truncate: (id, size) => opfsSync(() => home.access.get(id).truncate(size)),

  _home_flush__deps: ['$home', '$opfsSync'],
  _home_flush: (id) => opfsSync(() => home.access.get(id).flush()),
});
