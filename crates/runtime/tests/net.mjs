// node crates/runtime/tests/net.mjs
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';

const src = readFileSync(new URL('../src/net.js', import.meta.url), 'utf8');
const page = readFileSync(new URL('../../../web/main.js', import.meta.url), 'utf8');
const network = page.slice(page.indexOf('function serverAddress('), page.indexOf('function takeInput('));
for (const MEMORY64 of [false, true]) {
  const to64 = x => MEMORY64 ? `BigInt(${x})` : x;
  const pointer = MEMORY64 ? BigInt : Number;
  const HEAPU8 = new Uint8Array(new SharedArrayBuffer(256));
  const netSockets = [], sent = [], received = [], notices = [], prompts = [];
  const buffers = new Set();
  let lib, next = 32;
  const env = {
    HEAPU8, netSockets, ArrayBuffer,
    Module: runInNewContext(network + '\nnetwork()', {
      URL, location: new URL('https://example.test/'),
      localStorage: { getItem: () => null, removeItem() {}, setItem: () => assert.fail('unexpected relay change') },
      confirm: message => { prompts.push(message); return false; },
    }),
    uiNotice: (title, message) => notices.push([title, message]),
    addToLibrary: value => lib = value,
    UTF8ToString: url => url,
    WebSocket: class {
      constructor(url, protocols) {
        assert.equal(protocols[0], 'wisp-v2');
        if (url.endsWith('blocked')) throw new Error();
      }
      send(data) {
        assert.ok(!(data.buffer instanceof SharedArrayBuffer));
        buffers.add(data.buffer);
        sent.push([...data]);
      }
      close() {}
    },
    _net_close: id => lib.net_close(id),
    _net_buffer(n) {
      const p = next;
      next += Number(n);
      return pointer(p);
    },
    _net_input(id, p, n) {
      assert.equal(id, pointer(0));
      assert.equal(typeof n, typeof id);
      assert.equal(typeof p, typeof id);
      received.push(p && HEAPU8.subarray(Number(p), Number(p + n)));
    },
  };
  runInNewContext(src.replace(/{{{ (.*?) }}}/g, (_, expr) => runInNewContext(expr, { MEMORY64, to64 })), env);
  assert.equal(lib.net_relay('wss://example.test/#fragment'), false);
  assert.equal(notices.length, 1);
  assert.equal(notices[0][0], 'Relay');
  assert.match(notices[0][1], /fragment/);
  assert.equal(lib.net_relay('wss://other.test/'), false);
  assert.deepEqual(prompts, ['Send the game’s network traffic through wss://other.test/?']);
  assert.equal(lib.net_open(0, 'invalid'), 1);
  assert.equal(lib.net_open(0, 'ws://blocked'), 2);
  assert.equal(lib.net_open(0, 'wss://example.invalid'), 0);
  const socket = netSockets[0];
  const packets = [[2, 7, 0, 0, 0, 8, 9], [2, 7, 0, 0, 0], [4, 7, 0, 0, 0, 0x42]];
  socket.onmessage({ data: new ArrayBuffer(0) });
  for (const bytes of packets) {
    HEAPU8.set(bytes, 3);
    lib.net_send(0, 3, bytes.length);
    socket.onmessage({ data: Uint8Array.from(bytes).buffer });
    assert.equal(received.length, sent.length);
  }
  assert.deepEqual(sent, packets);
  assert.equal(buffers.size, 1);
  assert.deepEqual(received.map(view => [...view]), packets);
  socket.onclose();
  assert.equal(received.at(-1), pointer(0));
  lib.net_close(0);
  assert.equal(socket.onmessage, null);
  assert.equal(socket.onclose, null);
}
