import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { runInNewContext } from 'node:vm';

const code = readFileSync(new URL('../src/gl/motion.js', import.meta.url), 'utf8');

function screen(period = 8) {
  let time = 0, frame = 0, wakes = 0, captures = 0, pending = false, busy = false;
  const events = {}, callbacks = [], draws = [];
  const listen = (event, fn) => { events[event] = fn; };
  const document = { addEventListener: listen };
  const wink = { afterFrame: (frames, wake) => wake() };
  const queue = { onSubmittedWorkDone: () => busy ? new Promise(() => {}) : Promise.resolve() };
  const context = { getConfiguration: () => ({ usage: 16, device: { queue } }) };
  const canvas = { width: 100, height: 50, getContext: () => context };
  const sandbox = {
    addToLibrary: (lib) => { sandbox.cameraFrames = lib.$cameraFrames; },
    GPUTextureUsage: { RENDER_ATTACHMENT: 16 },
    performance: { now: () => time },
    requestAnimationFrame: (fn) => callbacks.push(fn),
    navigator: { scheduling: { isInputPending: () => pending } },
    addEventListener: listen, document, console,
    cameraPipeline: () => ({
      matches: () => true, ready: true, capture: () => captures++, destroy: () => {},
      draw: (_, { tick, dx, dy }) => draws.push([tick, dx, dy]),
    }),
  };
  runInNewContext(code, sandbox);
  const camera = sandbox.cameraFrames(canvas, wink);
  const refresh = async (at) => {
    time = at;
    for (const fn of callbacks.splice(0)) fn(at);
    await Promise.resolve();
  };
  const swap = (change = {}, vsync = 1) => {
    time = ++frame * 16;
    if (change) camera({ x: frame * 6, y: -frame * 4, zoom: 1, surface: 0, w: 100, h: 50, tick: frame, ...change });
    wink.afterFrame(vsync, () => wakes++);
    assert.equal(wakes, frame);
  };
  const show = async (change, vsync) => {
    swap(change, vsync);
    for (let t = 2; t < 16; t += period) await refresh(frame * 16 + t);
  };
  return {
    draws, swap, show, refresh, canvas, document, events,
    captures: () => captures, pending: () => pending = true, busy: () => busy = true,
  };
}

test('one prediction per spare refresh, with every game frame released immediately', async () => {
  const s = screen();
  for (let i = 0; i < 6; i++) await s.show();
  assert.deepEqual(s.draws, [[5, 6, -4], [6, 6, -4]]);
  await s.refresh(118);
  assert.equal(s.draws.length, 2);
  const fast = screen(4);
  for (let i = 0; i < 4; i++) await fast.show();
  fast.swap();
  await fast.refresh(82);
  await fast.refresh(86);
  assert.deepEqual(fast.draws, []);
  await fast.refresh(90);
  assert.deepEqual(fast.draws, [[5, 6, -4]]);
  const slow = screen(16);
  for (let i = 0; i < 8; i++) await slow.show();
  assert.equal(slow.captures(), 0);
});

test('jumps, resize, missing world, vsync off and skipped ticks break the pair', async () => {
  for (const change of [{ x: 120 }, { zoom: 2 }, { surface: 2 }, { w: 99 }, { tick: 7 }, null]) {
    const s = screen();
    for (let i = 0; i < 4; i++) await s.show();
    await s.show(change);
    await s.show({}, 0);
    await s.show();
    assert.deepEqual(s.draws, []);
    assert.equal(s.captures(), 1);
  }
});

test('abandon a queued prediction as soon as it is stale or too expensive', async () => {
  for (const stop of [
    (s) => s.events.keyup({}), (s) => s.pending(), (s) => s.events.visibilitychange(),
    (s) => s.document.hidden = true, (s) => s.canvas.width++, (s) => s.swap(),
  ]) {
    const s = screen();
    for (let i = 0; i < 4; i++) await s.show();
    s.swap();
    await s.refresh(82);
    stop(s);
    await s.refresh(90);
    assert.deepEqual(s.draws, []);
  }
});

test('late refresh and unfinished GPU work stop further captures', async () => {
  for (const late of [true, false]) {
    const s = screen();
    for (let i = 0; i < 4; i++) await s.show();
    if (!late) s.busy();
    s.swap();
    await s.refresh(82);
    await s.refresh(late ? 95 : 90);
    await s.show();
    assert.deepEqual(s.draws, []);
    assert.equal(s.captures(), 2);
  }
});
