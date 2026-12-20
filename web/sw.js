// The worker can activate when the last window closes, even midway through a multi-GB
// download. Keep serving the committed build until install.js publishes its replacement.
importScripts('install.js');
// A shared Memory64 with a 16 GiB maximum. Validate the type without reserving the memory.
const memory64 = WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 5, 6, 1, 7, 0, 128, 128, 16]));
shell.push(...(memory64 && modules[1] ? modules[1] : modules[0]));
const scope = self.registration.scope;
const site = scope + ' ' + build;
const current = () => caches.open(scope).then((cache) => cache.match(scope)).then((r) => r?.text());

self.addEventListener('install', (e) => e.waitUntil(install()));
self.addEventListener('message', (e) => {
  if (e.data == 'activate') e.waitUntil(self.skipWaiting());
  if (e.data == 'build') e.ports[0].postMessage(build);
});
self.addEventListener('fetch', (e) => {
  if (e.request.method != 'GET' || !e.request.url.startsWith(scope)) return;
  const path = e.request.url.slice(scope.length).split('?')[0];
  if (path == 'sw.js' || path.startsWith('data/')) return;
  e.respondWith(respond(e.request));
});

// Install only the shell here. Large game packs are resumable outside the worker's install timeout.
async function install() {
  const cache = await caches.open(site);
  const progress = new BroadcastChannel('install');
  const total = shell.reduce((sum, [, size]) => sum + size, 0);
  let stored = 0;
  try {
    await Promise.all(shell.map(async ([path, size, hash, type, file]) => {
      const key = `${path}?${hash}`;
      if (!(await cache.match(key))) {
        let response = await caches.match(key);
        if (!response) {
          const res = await fetch(file, { cache: 'no-store' });
          if (!res.ok) throw new Error(`${file}: HTTP ${res.status}`);
          const bytes = new Uint8Array(size);
          await verify(res.body, bytes, hash, file);
          response = new Response(chunks(bytes), { headers: { 'Content-Type': type } });
        }
        await cache.put(key, response);
      }
      progress.postMessage({ stored: (stored += size), total });
    }));
  } catch (e) {
    progress.postMessage({ stored, total, stopped: e.message });
    throw e;
  } finally {
    progress.close();
  }
}

async function respond(request) {
  const cacheName = await current() ?? site;
  const key = request.url.split('?')[0] == scope + 'index.html' ? scope : request;
  const res = (await caches.match(key, { cacheName, ignoreSearch: true })) ?? (await fetch(request));
  if (res.type == 'opaqueredirect' || !/html|javascript/.test(res.headers.get('Content-Type'))) return res;
  const headers = new Headers(res.headers);
  headers.set('Cross-Origin-Opener-Policy', 'same-origin');
  headers.set('Cross-Origin-Embedder-Policy', 'require-corp');
  return new Response(res.body, { status: res.status, statusText: res.statusText, headers });
}
