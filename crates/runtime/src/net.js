// Emscripten passes 'p' arguments as numbers. Calls back take native-width pointers.
addToLibrary({
  $netSockets: [],
  // 1: no WebSocket URL, 2: refused, as ws:// from an HTTPS page
  net_open__sig: 'ipp',
  net_open__deps: ['$netSockets', '$UTF8ToString', 'net_buffer', 'net_input', 'net_close'],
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
    const session = {{{ to64('id') }}};
    socket.onmessage = ({ data }) => {
      if (!(data instanceof ArrayBuffer) || data.byteLength < 5) return;
      const n = {{{ to64('data.byteLength') }}};
      const p = _net_buffer(n);
      HEAPU8.set(new Uint8Array(data), {{{ MEMORY64 ? 'Number(p)' : 'p >>> 0' }}});
      _net_input(session, p, n);
    };
    socket.onclose = () => _net_input(session, {{{ to64('0') }}}, {{{ to64('0') }}});
    return 0;
  },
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
  net_send: (id, p, n) => {
    // WebSocket.send snapshots a view, but rejects shared Wasm memory.
    const socket = netSockets[id];
    if (!socket.output || socket.output.length < n) socket.output = new Uint8Array(Math.max(n, 2048));
    socket.output.set(HEAPU8.subarray(p, p + n));
    socket.send(socket.output.subarray(0, n));
  },
  net_relay__proxy: 'sync',
  net_relay__sig: 'ip',
  net_relay__deps: ['$UTF8ToString', '$uiNotice'],
  net_relay: (url) => Module.useRelay(UTF8ToString(url), false, message => uiNotice('Relay', message)),
});
