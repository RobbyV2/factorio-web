import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { runInNewContext } from 'node:vm';

const sdk = resolve('third_party/emsdk/upstream/emscripten/src');
const { applySettings, loadDefaultSettings } = await import(sdk + '/utility.mjs');
const { preprocess, processMacros } = await import(sdk + '/parseTools.mjs');
loadDefaultSettings();
applySettings({ MEMORY64: 1, MAXIMUM_MEMORY: 2 ** 34, ENVIRONMENT_MAY_BE_NODE: true });
const file = resolve(import.meta.dirname, '../src/fork.js');
const context = {
  WebAssembly, PThread: {}, postMessage: (data) => assert.equal(data, 'copied'),
  addToLibrary(lib) {
    for (const key in lib) context[key.replace(/^\$/, '')] = lib[key];
  },
};
runInNewContext(processMacros(preprocess(file), file), context);
const stopped = [];
Object.assign(context, {
  ENVIRONMENT_IS_PTHREAD: false, spawnThread() {}, _fork_end: context.fork_end,
  clearTimeout: id => stopped.push(id), terminateWorker: worker => stopped.push(worker),
});
context.PThread.terminateAllThreads = () => stopped.push("pool");
Object.assign(context.forks, { unused: "timer", host: "prepared" });
runInNewContext(context.forkWorkers__postset, context);
context.PThread.terminateAllThreads();
assert.deepEqual(stopped, ["timer", "prepared", "pool"]);
assert.equal(context.forks.host, null);

context.forkHost({ helpers: 0, endIdle: 1 });
assert.equal(context._ends_workers(), 1);
assert.ok(context.forks.copier);

const memory = () => new WebAssembly.Memory({ initial: 17n, maximum: 128n, shared: true, address: 'i64' });
const slice = 32768;
for (const copier of [context.forks.copier, null]) {
  const from = memory(), to = memory();
  const pass = (reuse, free) => {
    const count = from.buffer.byteLength / slice;
    new Uint32Array(from.buffer, 0, 4).set([0, count, free, 0]);
    context.forkCopy({ from, to, pass: 0, count, reuse, copier });
  };
  new Uint8Array(from.buffer).fill(0xff, slice);
  pass(false, 1 << 31);
  assert.equal(new Uint8Array(to.buffer)[31 * slice], 0);
  from.grow(1n);
  to.grow(1n);
  const live = new Uint8Array(from.buffer);
  live.fill(0, slice, 3 * slice);
  for (let i = 0; i < 64; i++) live[3 * slice + i * 65] = i;
  live[live.length - 1] = 1;
  pass(true, 1 << 2);
  const saved = new Uint8Array(to.buffer);
  assert.equal(saved[2 * slice], 0xff);
  assert.deepEqual(saved.subarray(slice, 2 * slice), live.subarray(slice, 2 * slice));
  assert.deepEqual(saved.subarray(3 * slice), live.subarray(3 * slice));
}

const done = new Int32Array(memory().buffer, 32, 1);
const unwind = new Error('unwind');
context.forks.parent = { buffer: done.buffer };
context.queueMicrotask = queueMicrotask;
context._emscripten_unwind_to_js_event_loop = () => { throw unwind; };
const waiting = Atomics.waitAsync(done, 0, 0, 2000);
assert.throws(() => context.fork_ask(done.byteOffset, 1), e => e === unwind);
assert.equal(Atomics.load(done, 0), 0);
assert.equal(await waiting.value, 'ok');
assert.equal(Atomics.load(done, 0), 1);
