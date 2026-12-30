#include "rt.h"

namespace {
struct Signals {
  u64 at, end;
  explicit Signals(u64 wire) : at(wire ? MEM(U64, wire, 16) : 0), end(wire ? MEM(U64, wire, 24) : 0) {}
};

// Count overlapping IDs only if the two maps would not fit side by side.
bool fits(Signals a, Signals b, u64 capacity) {
  u64 bytes = (a.end - a.at) + (b.end - b.at);
  if (bytes <= capacity) return true;
  if (a.end - a.at > capacity || b.end - b.at > capacity) return false;
  while (a.at != a.end && b.at != b.end) {
    const u32 x = MEM(U32, a.at, 0), y = MEM(U32, b.at, 0);
    if (x <= y) a.at += 8;
    if (y <= x) b.at += 8;
    if (x == y && (bytes -= 8) <= capacity) return true;
  }
  return false;
}
}

extern "C" void wrap__ZN35ArithmeticCombinatorControlBehavior13computeOutputER13SignalMapping(Ctx *c, Fn *game) {
  const u64 self = c->x[0];
  if (!MEM(U8, self, 752) || MEM(U8, self, 772)) return game(c);
  // Each op constant -> Each. The high byte is outside the prototype ID.
  const u32 signal = MEM(U32, self, 760) & 0xffffff, id = signal & 65535;
  if (!id || (signal >> 16) != 2 || (MEM(U32, self, 792) & 0xffffff) != signal) return game(c);
  const u64 prototypes = MEM(U64, @_ZN13PrototypeListI22VirtualSignalPrototypeE16indexToPrototypeE, 0);
  if (MEM(U8, MEM(U64, prototypes + id * 8, 0), 632) != 3) return game(c);

  Signals red(MEM(U8, self, 768) & 1 ? MEM(U64, self, 192) : 0);
  Signals green(MEM(U8, self, 769) & 1 ? MEM(U64, self, 328) : 0);
  u64 out = MEM(U64, self, 704);
  if (out != MEM(U64, self, 712) || !fits(red, green, MEM(U64, self, 720) - out)) return game(c);

  const u32 k = MEM(U32, self, 776);
  auto each = [&](auto op) __attribute__((always_inline)) {
    auto append = [&](u32 key, u32 n) __attribute__((always_inline)) {
      if (u32 value = op(n)) {
        MEM(U32, out, 0) = key;
        MEM(U32, out, 4) = value;
        out += 8;
      }
    };
    // Cancel equal and opposite inputs before applying the operation.
    while (red.at != red.end && green.at != green.end) {
      const u32 x = MEM(U32, red.at, 0), y = MEM(U32, green.at, 0);
      if (x == y) {
        if (u32 n = MEM(U32, red.at, 4) + MEM(U32, green.at, 4)) append(x, n);
        red.at += 8;
        green.at += 8;
      } else if (x < y) {
        append(x, MEM(U32, red.at, 4));
        red.at += 8;
      } else {
        append(y, MEM(U32, green.at, 4));
        green.at += 8;
      }
    }
    for (Signals rest = red.at != red.end ? red : green; rest.at != rest.end; rest.at += 8)
      append(MEM(U32, rest.at, 0), MEM(U32, rest.at, 4));
    MEM(U64, self, 712) = out;
  };
  switch (MEM(U8, self, 770)) {
    case 0: return each([=](u32 n) { return n * k; });
    case 1: return each([=](u32 n) { return k == ~0u && n == 0x80000000u ? 0u : sdiv32(n, k); });
    case 2: return each([=](u32 n) { return n + k; });
    case 3: return each([=](u32 n) { return n - k; });
    case 4: return each([=](u32 n) { return k ? n - sdiv32(n, k) * k : 0u; });
    case 6: return each([=](u32 n) { return n << (k & 31); });
    case 7: return each([=](u32 n) { return (u32)((i32)n >> (k & 31)); });
    case 8: return each([=](u32 n) { return n & k; });
    case 9: return each([=](u32 n) { return n | k; });
    case 10: return each([=](u32 n) { return n ^ k; });
    default: return game(c);
  }
}
