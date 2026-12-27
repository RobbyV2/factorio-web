// Stops a corrupt response at the declared size.
async function verify(stream, bytes, hash, name) {
  if (name.endsWith('.gz')) stream = stream.pipeThrough(new DecompressionStream('gzip'));
  let at = 0;
  for await (const chunk of stream) {
    if (at + chunk.length > bytes.length) throw new Error(`Oversized download: ${name}`);
    bytes.set(chunk, at);
    at += chunk.length;
  }
  if (at != bytes.length) throw new Error(`Incomplete download: ${name}`);
  const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
  if (digest.some((b, i) => b != parseInt(hash.slice(i * 2, i * 2 + 2), 16)))
    throw new Error(`Changed download: ${name}`);
}

const writeSize = 4 << 20;

// Response(BufferSource) would copy its input.
function chunks(bytes) {
  let offset = 0;
  return new ReadableStream({
    pull(controller) {
      const part = bytes.subarray(offset, offset + writeSize);
      if (part.length) controller.enqueue(part);
      offset += part.length;
      if (offset == bytes.length) controller.close();
    },
  });
}

async function manifest(scope, cacheName) {
  const res = await caches.match(new URL('packs.json', scope), { cacheName, ignoreSearch: true });
  if (!res) throw new Error('Missing game manifest. Reconnect and reload.');
  return res.json();
}

// Closing an OPFS writer publishes the pack.
function downloads(scope, objects, existing, [count, packs, , startup = count], progress, stream) {
  const files = new Map();
  packs.forEach(([hash, size, file, encoded], i) => {
    const name = i < count ? hash : file;
    if (!files.has(name)) files.set(name, { hash, size, file, name, encoded, i });
    if (i >= count) files.get(name).seed = true;
  });
  const all = [...files.values()];
  let total, stored = 0;
  async function write({ hash, size, file, name, encoded, i, seed, hint }, worker, signal) {
    const handle = existing.get(name);
    if (!handle || (await handle.getFile()).size != (name == hash ? size : encoded)) {
      const first = !signal || i < startup || hint || (seed && !worker.overlap);
      const priority = first ? 'high' : stream && !seed ? 'low' : 'auto';
      const res = await fetch(new URL('data/' + file, scope), { cache: 'no-store', priority, signal });
      if (!res.ok) throw new Error(`${file}: HTTP ${res.status}`);
      const wire = name == hash ? null : await res.blob();
      if (wire && wire.size != encoded) throw new Error(`Incomplete download: ${file}`);
      if (!worker.buffer || size > worker.buffer.length) worker.buffer = new Uint8Array(size);
      const bytes = worker.buffer.subarray(0, size);
      await verify(wire ? wire.stream() : res.body, bytes, hash, file);
      const target = handle ?? await objects.getFileHandle(name, { create: true });
      const writer = await target.createWritable();
      try {
        if (wire) await writer.write(wire);
        else await chunks(bytes).pipeTo(writer, { preventClose: true });
        await writer.close();
      } catch (e) {
        await writer.abort().catch(() => {});
        throw e;
      }
      if (seed) await worker.place?.(name, bytes);
    }
    progress({ stored: (stored += size), total });
  }

  // A read joins a running transfer and tries again if the installation stopped.
  let urgent = Promise.resolve();
  function start(p, worker, signal) {
    if (!p.request) {
      p.urgent = !worker;
      const request = worker ? write(p, worker, signal) : urgent.then(() => write(p, {}));
      if (!worker) urgent = request.catch(() => {});
      p.request = request.catch((e) => {
        p.request = null;
        throw e;
      });
    }
    return p.request;
  }
  async function pack(hash) {
    const p = files.get(hash);
    if (!p || p.i >= count) throw new Error('Unknown game pack');
    if (p.request && !p.urgent) {
      try { return await p.request; } catch {}
    }
    return start(p);
  }

  // No blocking read may queue behind a slow speculative download.
  const hints = [];
  function hint(hash) {
    const p = files.get(hash);
    if (p && p.i < count && !p.request && !p.hint) {
      p.hint = true;
      hints.push(p);
    }
  }

  async function run(needed, place, overlap = false) {
    const queue = needed ? all.filter((p) => needed.has(p.name) || (startup && p.i == 0)) : all.slice();
    total = needed && !overlap
      ? queue.reduce((sum, p) => sum + (p.request ? 0 : p.size), stored)
      : all.reduce((sum, p) => sum + p.size, 0);
    const abort = new AbortController();
    const workers = Array.from({ length: 3 }, async (_, slot) => {
      const worker = { place, overlap };
      // One worker follows the recorded reads while the others assemble the atlas.
      const ahead = overlap && !slot;
      let next = 0;
      while (queue.length && !abort.signal.aborted) {
        if (ahead && !(all[next]?.i < startup)) break;
        // leaves disk and CPU time for the running game
        if (stream && !needed && slot && queue[0].i >= startup) break;
        const p = ahead ? all[next++] : !needed && hints.shift();
        if (p) {
          try {
            await start(p, worker, abort.signal);
          } catch (e) {
            if (!abort.signal.aborted) console.warn('Could not prepare a game pack', e);
            if (ahead) break;
          }
        } else await start(queue.shift(), worker, abort.signal);
      }
    });
    try {
      // The full install joins any speculative request still running.
      await Promise.all(overlap ? workers.slice(1) : workers);
    } catch (e) {
      abort.abort();
      await Promise.allSettled(workers);
      throw e;
    }
  }
  return { files, run, pack, hint };
}

// A file appears only after all its parts are verified.
async function seedHome(scope, state, root, objects, [, packs, seeds], fill) {
  const home = await root.getDirectoryHandle('web_user', { create: true });
  const outputs = [];
  const pending = new Map();
  let empty = true;
  async function place(stored, bytes) {
    const part = pending.get(stored);
    if (!part) return;
    for (const [writer, offset] of part.targets) {
      for (let i = 0; i < bytes.length; i += writeSize) {
        await writer.write({ type: 'write', position: offset + i, data: bytes.subarray(i, i + writeSize) });
      }
    }
    pending.delete(stored);
  }
  try {
    for (const [path, start, end] of seeds) {
      const parts = packs.slice(start, end);
      const id = parts.map(([hash]) => hash).join('/');
      const names = path.split('/');
      const name = names.pop();
      let dir = home;
      for (const part of names) dir = await dir.getDirectoryHandle(part, { create: true });
      const file = await dir.getFileHandle(name, { create: true });
      const key = new URL('.seed/' + path, scope);
      // The game replaces its own caches when mods change.
      if ((await file.getFile()).size) {
        if (await (await state.match(key))?.text() == id) continue;
        empty = false;
      }
      const writer = (await file.createWritable()).getWriter();
      outputs.push({ key, id, writer });
      let offset = 0;
      for (const [hash, size, stored] of parts) {
        if (!pending.has(stored)) pending.set(stored, { hash, size, targets: [] });
        pending.get(stored).targets.push([writer, offset]);
        offset += size;
      }
    }

    // verified bytes, before the downloads reuse their buffers
    if (fill) await fill(place, pending, empty);
    let buffer;
    for (const [stored, { hash, size }] of pending) {
      const src = await (await objects.getFileHandle(stored)).getFile();
      if (!buffer || size > buffer.length) buffer = new Uint8Array(size);
      const bytes = buffer.subarray(0, size);
      await verify(src.stream(), bytes, hash, stored);
      await place(stored, bytes);
    }
    for (const { key, id, writer } of outputs) {
      await state.delete(key);
      await writer.close();
      await state.put(key, new Response(id));
    }
  } catch (e) {
    await Promise.allSettled(outputs.map(({ writer }) => writer.abort()));
    throw e;
  }
}

async function installGame(scope, build, progress, stream = false, play) {
  const site = scope + ' ' + build;
  const state = await caches.open(scope);
  const previous = await (await state.match(scope))?.text();
  const root = await navigator.storage.getDirectory();
  const storage = await root.getDirectoryHandle('.data', { create: true });
  const objects = await storage.getDirectoryHandle(encodeURIComponent(new URL(scope).pathname), { create: true });
  const existing = new Map();
  for await (const handle of objects.values()) existing.set(handle.name, handle);

  // One entry selects the shell and its data, so a running game never changes builds.
  async function publish(wanted) {
    if (previous != site) await state.put(scope, new Response(site));
    try {
      for (const name of existing.keys()) if (!wanted.has(name)) await objects.removeEntry(name);
      if (previous && previous != site) await caches.delete(previous);
    } catch (e) {
      console.warn('Could not remove obsolete game files', e);
    }
  }

  try {
    const next = await manifest(scope, site);
    const early = stream && !previous;
    const jobs = downloads(scope, objects, existing, next, progress, early);
    if (!previous) {
      const [count, packs, seeds, startup] = next;
      const seed = (files, launch = false) => seedHome(scope, state, root, objects, [count, packs, files],
        (place, pending, empty) => {
          const overlap = launch && empty && pending.size > 0;
          if (overlap) play(jobs);
          return jobs.run(early && pending, place, overlap);
        });
      const later = early && play && startup && seeds.filter(([, a, b]) => b - a > 1);
      if (later?.length) {
        await seed(seeds.filter((s) => !later.includes(s)));
        await navigator.locks.request('seeds:' + scope, () => seed(later, true));
      } else await seed(seeds);
    } else {
      await jobs.run();
      await seedHome(scope, state, root, objects, next);
    }
    if (early) {
      let active;
      const retry = () => active ??= jobs.run()
        .then(() => publish(jobs.files))
        .catch((e) => {
          active = null;
          throw e;
        });
      const complete = retry();
      complete.catch(() => {}); // may fail before the caller receives it
      return { reload: false, pack: jobs.pack, hint: jobs.hint, complete, retry };
    }
    await publish(jobs.files);
    return { reload: !!previous && previous != site, pack: jobs.pack, complete: Promise.resolve() };
  } catch (e) {
    if (!previous || previous == site) throw e;
    // A game built in this browser has no update on the host.
    if (!previous.startsWith(`${scope} local-`)) console.warn('Update incomplete. Starting the installed game.', e);
    await seedHome(scope, state, root, objects, await manifest(scope, previous))
      .catch((error) => console.warn('The game may need to regenerate its sprite caches.', error));
    return { reload: false, failed: e, complete: Promise.resolve() };
  }
}
