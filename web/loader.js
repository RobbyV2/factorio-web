// A WASMFS read can block the window, so downloads run here.
importScripts('install.js');

// Only hints: the file system asks for the pack it needs.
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

onmessage = async ({ data: { scope, build, stream, overlap } }) => {
  onmessage = null;
  try {
    let channel, scenes, task, complete = false, busy = true;
    const play = (jobs) => {
      task = jobs;
      channel = new BroadcastChannel('packs:' + scope);
      channel.onmessage = request;
      postMessage({ ready: true });
    };
    const request = async ({ data: { need, scene } }) => {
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
    task = await installGame(scope, build, (progress) => !channel && postMessage({ progress }), stream, overlap && play);
    if (!task.retry) {
      postMessage({ ready: true, reload: task.reload, done: true });
      return;
    }
    if (!channel) play(task);
    onmessage = () => { if (!busy) finish(task.retry()); };
    finish(task.complete);
  } catch (error) {
    postMessage({ error });
  }
};
