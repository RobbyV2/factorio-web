// Emscripten converts 'p' arguments to JS numbers. Calls back into Wasm take native-width pointers.
addToLibrary({
  // by session (net.rs): the game's, and the relay settings' check of another relay
  $netSockets: [],
  // 0 once the WebSocket opens, 1 for an address that is not a WebSocket URL, 2 when the browser refuses it: ws:// from
  // an HTTPS page.
  net_open__sig: 'ipp',
  net_open__deps: ['$netSockets', '$UTF8ToString', 'malloc', 'net_input', 'net_close'],
  net_open: (id, url) => {
    _net_close(id);
    url = UTF8ToString(url);
    // browsers resolve other addresses against the page's own
    if (!/^wss?:\/\//i.test(url)) return 1;
    let socket;
    try {
      socket = netSockets[id] = new WebSocket(url, ['wisp-v2']);
    } catch (e) {
      return e.name == 'SyntaxError' ? 1 : 2;
    }
    socket.binaryType = 'arraybuffer';
    const receive = (p, n) => _net_input({{{ to64('id') }}}, {{{ to64('p') }}}, {{{ to64('n') }}});
    socket.onmessage = ({ data }) => {
      const p = _malloc(data.byteLength);
      if (!p) abort('net: out of memory');
      HEAPU8.set(new Uint8Array(data), p);
      receive(p, data.byteLength);
    };
    socket.onclose = () => receive(0, 0);
    return 0;
  },
  // Ends a session whose events no longer reach the runtime.
  net_close__sig: 'vp',
  net_close__deps: ['$netSockets'],
  net_close: (id) => {
    const socket = netSockets[id];
    if (!socket) return;
    socket.onmessage = socket.onclose = null;
    socket.close();
    netSockets[id] = null;
  },
  net_send__sig: 'vppp',
  net_send__deps: ['$netSockets'],
  net_send: (id, p, n) => netSockets[id].send(HEAPU8.slice(p, p + n)),
  // Whether the page takes `url` as the relay (web/main.js), which it keeps for later visits.
  net_relay__proxy: 'sync',
  net_relay__sig: 'ip',
  net_relay__deps: ['$UTF8ToString'],
  net_relay: (url) => Module.useRelay(UTF8ToString(url)),
});
