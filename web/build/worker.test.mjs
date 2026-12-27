import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';

// OPFS publishes on close. A failed replacement retains the previous bytes.
const files = new Map();
let fail;
function directory(path = '') {
  return {
    getDirectoryHandle: (name) => directory(path + '/' + name),
    *keys() {
      for (const name of files.keys()) if (name.startsWith(path + '/')) yield name.slice(path.length + 1);
    },
    removeEntry: (name) => files.delete(path + '/' + name),
    getFileHandle(name, { create } = {}) {
      const key = path + '/' + name;
      if (!files.has(key)) {
        if (!create) throw new DOMException(name, 'NotFoundError');
        files.set(key, new Blob());
      }
      return {
        getFile: () => files.get(key),
        createWritable() {
          const parts = [];
          const stream = new WritableStream({
            write: (part) => parts.push(part),
            close() {
              if (key == fail) throw new Error('interrupted');
              files.set(key, new Blob(parts));
            },
          });
          stream.write = (part) => parts.push(part);
          return stream;
        },
      };
    },
  };
}

const read = (file) => readFileSync(new URL(file, import.meta.url), 'utf8');
const context = {
  Blob, TextDecoder, TextEncoder, URL, crypto, ReadableStream, Uint8Array,
  importScripts() {}, postMessage() {}, navigator: { storage: { getDirectory: directory } },
};
const { calls, save, load, folder } = runInNewContext(
  read('../install.js') + read('worker.js') + '\n({ calls, save, load, folder })', context);
const scope = 'https://example.test/builds/';
const work = await folder('.build', scope);
const cache = await folder('.objects', scope);
const bytes = (value) => new TextEncoder().encode(value);
let compiled = 0;
calls.llvm = () => bytes(String(++compiled));
calls.compiler = [64, 'js', 'wasm'];
async function part(c, h = 'a', flags = ['-O2']) {
  await save(work, 'f.c', bytes(c));
  await save(work, 'rt.h', bytes(h));
  return calls.compile(scope, 'f.c', flags);
}
assert.equal(await part('first'), false);
assert.equal(await part('first'), true);
assert.deepEqual(await load(work, 'f.c.o'), bytes('1'));
assert.equal(await part('other'), false);
assert.equal(await part('other', 'b'), false);
assert.equal(await part('other', 'b', ['-O3']), false);
for (const compiler of [[32, 'js', 'wasm'], [32, 'new', 'wasm'], [32, 'new', 'new']]) {
  calls.compiler = compiler;
  assert.equal(await part('other', 'b', ['-O3']), false);
}
const bad = await load(cache, 'f.c.o');
bad[bad.length - 1] ^= 1;
await save(cache, 'f.c.o', bad);
assert.equal(await part('other', 'b', ['-O3']), false);
fail = '/.objects/%2Fbuilds%2F/f.c.o';
await assert.rejects(part('first'), /interrupted/);
fail = null;
assert.equal(await part('other', 'b', ['-O3']), true);

context.download = async (part) => bytes(part);
const place = (after) => calls.place(scope, { flags: ['-O2'], before: 'prefix', after });
await save(work, 'placement.h', bytes('header'));
assert.equal(await place('suffix'), false);
assert.equal(await place('suffix'), true);
assert.equal(await place('change'), false);
await save(work, 'placement.h', bytes('edited'));
assert.equal(await place('change'), false);

const archive = (end, tool = 'fw') => calls.fingerprint(new Blob([new Uint8Array(8 << 20), end]), tool);
const a = await archive('a');
assert.equal(await archive('a'), a);
assert.notEqual(await archive('b'), a);
assert.notEqual(await archive('a', 'changed'), a);

let initialized = false;
const spawned = [];
context.WebAssembly = {
  Memory: WebAssembly.Memory,
  Suspending: class {},
  promising: fn => fn,
  instantiate: async (_, { wasi }) => ({
    exports: {
      _initialize() { initialized = true; },
      translate() {
        assert.equal(wasi['thread-spawn'](7), 1);
        assert.equal(wasi['thread-spawn'](8), 2);
        assert.equal(wasi['thread-spawn'](9), -1);
      },
    },
  }),
};
context.Worker = class {
  postMessage(data) {
    if (data.call != 'thread') return spawned.push([...data]);
    assert(initialized);
    queueMicrotask(() => this.onmessage({ data: {} }));
  }
};
const step = await context.steps(null, 3);
await step('translate');
assert.deepEqual(spawned, [[1, 7], [2, 8]]);

let unpacked = 0, executable;
context.enlarge = async (icon) => icon;
context.postMessage = (message) => { executable = message.executable; };
context.steps = async (module, threads, read, write) => async () => {
  unpacked++;
  await write('factorio', bytes(module));
  await write('factorio', bytes(''));
  await write('icon.png', bytes('icon'));
  await write('pack', bytes('assets'));
  await write('shaders.c', bytes('shaders'));
  await write('data.txt', bytes('data'));
};
const unpack = (key) => calls.unpack(scope, key, new Blob(), key);
await unpack(a);
await unpack(a);
assert.equal(unpacked, 1);
assert.deepEqual(executable[0], bytes(a));
fail = '/.archive/%2Fbuilds%2F/packs.json';
await assert.rejects(unpack('changed'), /interrupted/);
fail = null;
await unpack(a);
assert.equal(unpacked, 3);
assert.deepEqual(executable[0], bytes(a));
files.delete([...files.keys()].find((key) => key.startsWith('/.data/')));
await unpack(a);
assert.equal(unpacked, 4);
