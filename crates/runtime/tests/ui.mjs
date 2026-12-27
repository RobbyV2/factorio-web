import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { runInNewContext } from 'node:vm';
import { setImmediate } from 'node:timers/promises';
import { applySettings, loadDefaultSettings } from '../../../third_party/emsdk/upstream/emscripten/src/utility.mjs';
import { preprocess, processMacros } from '../../../third_party/emsdk/upstream/emscripten/src/parseTools.mjs';

const wide = process.env.WASM_BITS == '64';
loadDefaultSettings();
applySettings({ MEMORY64: +wide, MAXIMUM_MEMORY: 2 ** (wide ? 34 : 32) });
const src = resolve(import.meta.dirname, '../src/ui.js');
const strings = [''], notices = [], downloads = [], cancelled = [];
const read = p => {
  assert.equal(typeof p, wide ? 'bigint' : 'number');
  return strings[Number(p)];
};
const path = '/home/web_user/.factorio/saves/café.zip';
const bytes = new Blob(['saved world']);
const directory = (parent = '/home/') => ({
  getDirectoryHandle: name => directory(parent + name + '/'),
  getFileHandle(name) {
    if (parent + name != path) throw new Error('Missing save');
    return { getFile: () => bytes };
  },
});
const memory = new SharedArrayBuffer(128);
const context = {
  File, TextDecoder, HEAP32: new Int32Array(memory), HEAPU32: new Uint32Array(memory), HEAPU64: new BigUint64Array(memory),
  Module: { openedFiles: [new File([], 'invalid.zip')] },
  navigator: { storage: { getDirectory: directory }, userActivation: { isActive: true } },
  document: { createElement: () => ({ click() { downloads.push(this); } }) },
  URL: { createObjectURL: file => file }, setTimeout() {},
  UTF8ToString: s => s, stringToNewUTF8: s => strings.push(s) - 1, _malloc: () => 32,
  _ui_notice: (title, message) => notices.push([read(title), read(message)]),
  _ui_share_cancelled: p => cancelled.push(read(p)),
  addToLibrary(lib) {
    for (const key in lib) context[key.replace(/^\$/, '')] = lib[key];
  },
};
runInNewContext(processMacros(preprocess(src), src), context);

context.HEAP32[0] = -1;
context.ui_pick(0, '');
await setImmediate();
assert.equal(context.HEAP32[0], 0);
assert.deepEqual(notices.shift(), ['invalid.zip', 'Choose a Factorio save or mod zip.']);
async function download(name, direct = 0) {
  context.ui_download(name, direct);
  await setImmediate();
}
await download(path.replace('café', 'missing'));
assert.deepEqual(notices.shift(), ['Export failed', 'Missing save']);
assert.equal(downloads.length, 0);

context.navigator.canShare = () => true;
context.navigator.share = async () => { throw new DOMException('Cancelled', 'AbortError'); };
await download(path);
assert.deepEqual(cancelled, [path]);
assert.equal(downloads.length, 0);
await download(path, 1);
assert.equal(downloads.length, 1);
assert.equal(downloads[0].download, 'café.zip');
assert.equal(downloads[0].href.type, 'application/zip');
assert.deepEqual(await downloads[0].href.bytes(), await bytes.bytes());
context.navigator.share = async () => {};
await download(path);
assert.equal(downloads.length, 1);
context.navigator.canShare = () => false;
await download(path);
assert.equal(downloads.length, 2);
assert.deepEqual(notices, []);
