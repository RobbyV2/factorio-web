// A WasmFS read can block the window. Downloads and demand replies run independently.
importScripts('install.js');

// The game chooses its scenes. A variant can share a map with its parent.
// Names are hints only. The filesystem always asks for the actual file's pack.
async function scenePacks(scope, build) {
  const site = scope + ' ' + build;
  const [[, packs], listing] = await Promise.all([
    manifest(scope, site),
    caches.match(new URL('data.txt', scope), { cacheName: site, ignoreSearch: true }).then((r) => r.text()),
  ]);
  const scenes = new Map();
  const zip = /^([0-9a-f]{8})[0-9a-f]{8} \d+ \d+ [^/\n]+\/menu-simulations\/(?:menu-simulation-)?(.+)\.zip$/gm;
  for (const [, index, stem] of listing.matchAll(zip)) {
    scenes.set(stem.replaceAll('-', '_'), packs[parseInt(index, 16)][0]);
  }
  return scenes;
}

onmessage = async ({ data: { scope, build, stream } }) => {
  onmessage = null;
  try {
    const task = await installGame(scope, build, (progress) => postMessage({ progress }), stream);
    if (!task.retry) {
      postMessage({ ready: true, reload: task.reload, done: true });
      return;
    }

    const channel = new BroadcastChannel('packs:' + scope);
    let scenes, complete = false;
    channel.onmessage = async ({ data: { need, scene } }) => {
      if (need) {
        try {
          await task.pack(need);
          if (!complete) channel.postMessage({ ready: need });
          if (!busy) finish(task.retry());
        } catch (e) {
          if (!complete) channel.postMessage({ ready: need, error: e.message });
        }
      } else if (scene) {
        try {
          const index = await (scenes ??= scenePacks(scope, build));
          for (let name of scene) {
            while (name) {
              const hash = index.get(name) ?? index.get(name.slice(name.indexOf('_') + 1));
              if (hash) {
                task.hint(hash);
                break;
              }
              name = name.substring(0, name.lastIndexOf('_'));
            }
          }
        } catch (e) {
          console.warn('Could not prepare a menu scene', e);
        }
      }
    };

    postMessage({ ready: true });
    let busy = false;
    const finish = async (attempt) => {
      busy = true;
      try {
        await attempt;
        complete = true;
        channel.postMessage({ complete: true });
        channel.close();
        postMessage({ done: true });
      } catch (e) {
        busy = false;
        postMessage({ paused: e.message });
      }
    };
    onmessage = () => { if (!busy) finish(task.retry()); };
    finish(task.complete);
  } catch (error) {
    postMessage({ error });
  }
};
