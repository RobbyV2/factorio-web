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
  // An empty pack is still being written, and a lock would block its writer.
  $openPack__deps: ['$opfsRetry'],
  // Firefox commits each handle's open: all 359 at mount took 24 s.
  $openPack: (pack) =>
    pack.access ? true : (pack.opening ??= (async () => {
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
    })().finally(() => (pack.opening = null))),

  _data_list__sig: 'vppp',
  _data_list__deps: ['$gamePacks', '$soundCache', '$holdPacks', 'holds_packs', '$opfsAnswer', '$stringToNewUTF8'],
  _data_list: (ctx, list, out) =>
    opfsAnswer(ctx, out, async () => {
      const [text, [count, packs, , start, sounds = []], root] = await Promise.all([
        fetch('data.txt').then((r) => r.text()),
        fetch('packs.json').then((r) => r.json()),
        navigator.storage.getDirectory(),
      ]);
      const scope = encodeURIComponent(new URL('.', location.href).pathname);
      const dir = await (await root.getDirectoryHandle('.data')).getDirectoryHandle(scope);
      const unique = new Map();
      for (const [hash, size] of packs.slice(0, count)) {
        if (!unique.has(hash)) unique.set(hash, { dir, hash, size });
        gamePacks.push(unique.get(hash));
      }
      for (const [length, ...entry] of sounds) soundCache.set(length, entry);
      if (_holds_packs()) holdPacks(start).catch((e) => err(`Reading ahead failed: ${e.message}`));
      {{{ makeSetValue('list', 0, 'stringToNewUTF8(text)', '*') }}};
    }),

  $requestPack__deps: ['$openPack'],
  $requestPack: async (pack) => {
    const channel = new BroadcastChannel('packs:' + new URL('.', location.href).href);
    let timer;
    try {
      // The installer may be gone: check the disk after asking and again on reply.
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
  _data_open__deps: ['$gamePacks', '$opfsAnswer', '$openPack', '$requestPack'],
  _data_open: (ctx, index, out) =>
    opfsAnswer(ctx, out, async () => {
      const pack = gamePacks[index];
      if (!(await openPack(pack))) {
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

  $holdPacks__deps: ['$gamePacks', '$openPack', '$readPack', 'data_hold', 'data_reached', 'malloc', 'free'],
  $holdPacks: async (count) => {
    const ahead = 4, behind = 4, end = performance.now() + 30000;
    const held = [], opening = [];
    const limit = Math.min(count, 64);
    const running = () => (_data_reached() >>> 0) < 64 && performance.now() < end;
    const wait = () => new Promise((ok) => setTimeout(ok, 5));
    const release = (n) => { while (held.length > n) _data_hold(held.shift(), {{{ to64('0') }}}); };
    setTimeout(release, 30000, 0);
    for (let i = 0; i < limit; i++) {
      while (i > _data_reached() + ahead && running()) await wait();
      if (!running()) break;
      const last = Math.min(i, _data_reached()) + ahead;
      while (opening.length < limit && opening.length <= last) {
        const next = gamePacks[opening.length];
        opening.push(Promise.resolve(openPack(next)).catch((e) => {
          err(`Opening a startup pack failed: ${e.message}`);
          return false;
        }));
      }
      const pack = gamePacks[i];
      if (!(await opening[i]) && !(await openPack(pack))) {
        // A foreground read can catch up to the download. Resume with the next pack.
        while (!pack.access && _data_reached() <= i && running()) await wait();
        if (!pack.access) continue;
      }
      if (!running()) break;
      const bytes = _malloc(pack.size);
      if (!bytes) break;
      if (!running()) {
        _free(bytes);
        break;
      }
      try {
        readPack(i, 0, HEAPU8.subarray(bytes, bytes + pack.size));
      } catch (e) {
        _free(bytes);
        throw e;
      }
      _data_hold(i, {{{ to64('bytes') }}});
      held.push(i);
      release(ahead + behind);
    }
  },

  _data_read__sig: 'pppii',
  _data_read__deps: ['$readPack', '$opfsSync'],
  _data_read: (buf, len, pack, offset) =>
    opfsSync(() => readPack(pack, offset, HEAPU8.subarray(buf, buf + len))),

  // Never waits for a download: this cache is optional.
  _data_sample__sig: 'vppipip',
  _data_sample__deps: ['$soundCache', '$gamePacks', '$openPack', '$opfsAnswer', '$readPack'],
  _data_sample: (ctx, source, length, dest, size, out) => opfsAnswer(ctx, out, async () => {
    const entry = soundCache.get(length);
    if (!entry) return 0;
    const [pack, offset, bytes, pcm, start] = entry;
    for (const p of [pack, pcm]) if (!gamePacks[p] || !(await openPack(gamePacks[p]))) return 0;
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
  }),

  $home: {
    next: 1, handles: new Map(), names: new Map(), access: new Map(), snapshots: new Map(),
    caches: new Set(), ahead: new Map(), part: 1 << 20, most: 256,
  },

  $homeAhead__deps: ['$home', '$homeForget'],
  $homeAhead: async (ids) => {
    const { port1, port2 } = new MessageChannel();
    for (const id of ids) {
      const handle = home.handles.get(id)?.handle;
      const size = (await handle?.getFile())?.size ?? 0;
      if (size < 16 << 20 || home.access.has(id) || home.snapshots.has(id)) continue;
      const sync = await handle.createSyncAccessHandle({ mode: 'read-only' }).catch(() => null);
      if (!sync) continue;
      // The game may have opened it meanwhile.
      if (home.access.has(id) || home.snapshots.has(id)) {
        sync.close();
        continue;
      }
      const file = { sync, parts: [], next: 0, at: 0 };
      home.ahead.set(id, file);
      setTimeout(() => { if (home.ahead.get(id) == file) homeForget(id); else file.parts = null; }, 30000);
      while (file.parts && file.next * home.part < size) {
        if (file.next > file.at + home.most) {
          await new Promise((ok) => setTimeout(ok, 5));
          continue;
        }
        const i = file.next++;
        const part = new Uint8Array(Math.min(home.part, size - i * home.part));
        sync.read(part, { at: i * home.part });
        file.parts[i] = part;
        // The game's own calls come first.
        await new Promise((ok) => { port1.onmessage = ok; port2.postMessage(0); });
      }
    }
    port1.close();
  },
  $homeForget__deps: ['$home'],
  $homeForget: (id) => {
    for (const files of [home.ahead, home.snapshots]) {
      const file = files.get(id);
      file?.sync?.close();
      if (file?.parts) file.parts = null;
      files.delete(id);
    }
  },
  $homeSeed__deps: ['$home'],
  $homeSeed: async (id) => {
    const entry = home.handles.get(id);
    const size = entry.seed;
    // The installer holds this lock until the verified cache replaces the empty file.
    await navigator.locks.request('seeds:' + new URL('.', location.href).href, { mode: 'shared' }, async () => {
      if ((await entry.handle.getFile()).size != size) throw new Error('Incomplete game cache');
      delete entry.seed;
    });
  },
  $homeUnlock__deps: ['$home', '$homeForget', '$homeSeed'],
  $homeUnlock: async (id) => {
    if (home.handles.get(id)?.seed) await homeSeed(id);
    const file = home.snapshots.has(id) && (await home.handles.get(id).handle.getFile());
    homeForget(id);
    if (file) home.snapshots.set(id, { file });
  },

  // An id is never reused: an open descriptor reads its snapshot until the last close.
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

  // A whole ZIP ends in a 22-byte record and a comment of at most 65535 bytes.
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

  _home_list__sig: 'vppp',
  _home_list__deps: ['$home', '$homeEntry', '$homeRecover', '$opfsAnswer', '$stringToNewUTF8'],
  _home_list: (ctx, list, out) =>
    opfsAnswer(ctx, out, async () => {
      const key = 'seeds:' + new URL('.', location.href).href;
      const [caches, root] = await Promise.all([
        fetch('packs.json').then((r) => r.json()).then(([, packs, seeds]) =>
          new Map(seeds.map(([path, start, end]) => [path, packs.slice(start, end)])),
        ).catch((e) => {
          err(`Finding the caches failed: ${e.message}`);
          return navigator.locks.request(key, { mode: 'shared' }, () => new Map());
        }),
        navigator.storage.getDirectory().then((dir) => dir.getDirectoryHandle('web_user', { create: true })),
      ]);
      const lines = [];
      const walk = async (dir, path, parent) => {
        await homeRecover(dir, path);
        for await (const handle of dir.values()) {
          const at = path + handle.name;
          if (handle.name.includes('\n')) {
            err(`Left out ${JSON.stringify(at)} in web_user: its name has a newline`);
            continue;
          }
          const id = homeEntry(parent, handle.name, handle);
          if (handle.kind == 'file') {
            const file = await handle.getFile();
            let size = file.size;
            const parts = caches.get(at);
            if (parts) {
              home.caches.add(id);
              if (!size && parts.length > 1) {
                if (await navigator.locks.request(key, { ifAvailable: true }, (lock) => !!lock)) {
                  size = (await handle.getFile()).size;
                } else {
                  size = parts.reduce((sum, [, bytes]) => sum + bytes, 0);
                  home.handles.get(id).seed = size;
                }
              }
            }
            lines.push(`0 ${size} ${file.lastModified} ${at}\n`);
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
  _home_remove__deps: ['$home', '$homeEntry', '$homeUnlock', '$opfsAnswer', '$UTF8ToString'],
  _home_remove: (ctx, parent, name, out) =>
    opfsAnswer(ctx, out, async () => {
      const path = UTF8ToString(name);
      await homeUnlock(home.names.get(`${parent}/${path}`));
      await home.handles.get(parent).handle.removeEntry(path);
      homeEntry(parent, path);
    }),

  // Firefox removes a replaced file before the rename. Chromium's snapshot dies with the move.
  _home_move__sig: 'vpiipp',
  _home_move__deps: ['$home', '$homeEntry', '$homeUnlock', '$opfsAnswer', '$UTF8ToString'],
  _home_move: (ctx, id, parent, name, out) =>
    opfsAnswer(ctx, out, async () => {
      const { handle, key } = home.handles.get(id);
      const dir = home.handles.get(parent).handle;
      const to = UTF8ToString(name);
      const old = home.names.get(`${parent}/${to}`);
      const replaces = old !== undefined;
      for (const file of [id, old]) await homeUnlock(file);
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
  _home_open__deps: ['$home', '$homeAhead', '$homeUnlock', '$homeSeed', 'by_handle', '$opfsAnswer', '$opfsRetry'],
  _home_open: (ctx, id, write, out) =>
    opfsAnswer(ctx, out, async () => {
      const { handle, seed } = home.handles.get(id);
      if (seed) await homeSeed(id);
      if (home.caches.delete(id)) {
        homeAhead([...home.caches]).catch((e) => err(`Reading ahead failed: ${e.message}`));
        home.caches.clear();
      }
      if (!write && home.ahead.has(id)) {
        home.snapshots.set(id, home.ahead.get(id));
        return void home.ahead.delete(id);
      }
      if (!write) {
        // In Chromium 60-140 MB/s through a blob, 1.4-2.8 GB/s through a handle
        const file = await handle.getFile();
        const sync = file.size >= 16 << 20 && _by_handle() && (await handle.createSyncAccessHandle({ mode: 'read-only' }).catch(() => null));
        return void home.snapshots.set(id, sync ? { sync } : { file });
      }
      await homeUnlock(id);
      home.access.set(id, await opfsRetry(() => handle.createSyncAccessHandle()));
      home.snapshots.delete(id);
    }),

  // The rename that publishes the file comes after the close.
  _home_close__deps: ['$home', '$homeForget', '$opfsSync'],
  _home_close: (id) =>
    opfsSync(() => {
      const access = home.access.get(id);
      home.access.delete(id);
      homeForget(id);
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
      const s = home.snapshots.get(id);
      let done = 0;
      while (s.parts && done < len) {
        const i = Math.floor((at + done) / home.part);
        s.at = i;
        s.next = Math.max(s.next, i + 1);
        const part = s.parts[i]?.subarray(at + done - i * home.part, at + len - i * home.part);
        if (!part?.length) break;
        HEAPU8.set(part, buf + done);
        done += part.length;
        if (at + done == s.parts[i].length + i * home.part) delete s.parts[i];
      }
      if (s.sync) return done + (done < len ? s.sync.read(HEAPU8.subarray(buf + done, buf + len), { at: at + done }) : 0);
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
