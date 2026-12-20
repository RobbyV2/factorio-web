import { readFileSync, writeSync } from 'node:fs';

const [wasm, image] = process.argv.slice(2);
let memory;
const env = {
  host_write: (fd, p, n) => writeSync(fd, Buffer.from(new Uint8Array(memory.buffer, p, n))),
  host_exit: (code) => { throw { exit: code }; },
  host_trap: (a) => { throw new Error(`trap at 0x${a.toString(16)}`); },
  host_clock: () => process.hrtime.bigint(),
  host_trace: (c, pc) => {
    const v = new DataView(memory.buffer, c, 1024);
    const r = (o) => v.getBigUint64(o, true).toString(16);
    const x = Array.from({ length: 33 }, (_, i) => r(8 * i));
    const q = Array.from({ length: 32 }, (_, i) => `${r(272 + 16 * i + 8)}:${r(272 + 16 * i)}`);
    writeSync(2, `${pc.toString(16)} ${x.join(' ')} ${q.join(' ')}\n`);
  },
};
const { instance } = await WebAssembly.instantiate(readFileSync(wasm), { env });
memory = instance.exports.memory;
new Uint8Array(memory.buffer).set(readFileSync(image), instance.exports.image());
try {
  instance.exports.run();
} catch (e) {
  if (e.exit === undefined) throw e;
  process.exitCode = e.exit;
}
