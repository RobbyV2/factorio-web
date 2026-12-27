#include "rt.h"

namespace {
f64 temperature(u64 b) {
  const u64 kind = MEM(U64, b, 0);
  return MEM(F64, b, 96) / MEM(F64, kind, 136) + MEM(F64, kind, 128);
}

f64 less(f64 a, f64 b) { return a < b ? a : b; }

void transfer(u64 from, u64 to) {
  const u64 p = MEM(U64, from, 0), q = MEM(U64, to, 0);
  const f64 have = MEM(F64, from, 96), held = MEM(F64, to, 96), least = MEM(F64, p, 160);
  f64 amount;
  if (p == q) {
    const f64 excess = (have - held) - least;
    if (!(excess > 0)) return;
    amount = excess * 0.2;
  } else {
    const f64 a = MEM(F64, p, 136), b = MEM(F64, q, 136), both = b + a;
    const f64 level = ((MEM(F64, q, 128) - MEM(F64, p, 128)) * b + (have + held)) / both;
    const f64 excess = (have - a * level) - (b * least) / both;
    if (!(excess > 0)) return;
    amount = excess / 2.5;
  }
  const f64 move = less(less(have, MEM(F64, q, 120) - held), less(MEM(F64, p, 144), amount));
  if (!(move > 0)) return;
  MEM(F64, to, 96) = fadd64(held, move);
  MEM(F64, from, 96) = fsub64(have, move);
}

void sample(u64 b, u8 tick) {
  const f32 sum = fadd32(__builtin_bit_cast(f32, MEM(U32, b, 108)), fcvt32(MEM(F64, b, 96)));
  if (tick & 31) MEM(U32, b, 108) = __builtin_bit_cast(u32, sum);
  else {
    MEM(U32, b, 108) = 0;
    MEM(U32, b, 104) = __builtin_bit_cast(u32, fmul32(sum, 0.03125f));
  }
}

// The remaining byte count is a multiple of 16. Its low bits hold the open slots in the first four.
u64 pending(u64 block, u64 end) {
  while (block != end) {
    const u64 left = end - block;
    if (left < 64) {
      unsigned tail = MEM(U8, block, 9) == 1;
      if (left >= 32) tail |= (MEM(U8, block, 25) == 1) << 1;
      if (left >= 48) tail |= (MEM(U8, block, 41) == 1) << 2;
      return tail ? left | tail : 0;
    }
    const unsigned mask = (MEM(U8, block, 9) == 1) | ((MEM(U8, block, 25) == 1) << 1) |
                          ((MEM(U8, block, 41) == 1) << 2) | ((MEM(U8, block, 57) == 1) << 3);
    if (mask) return left | mask;
    block += 64;
  }
  return 0;
}
}

extern "C" void hook__ZN10HeatBuffer6updateE7MapTick(Ctx *c) {
  u64 b = c->x[0], sp = c->sp;
  const u8 tick = c->x[1];
  if (MEM(U8, b, 113) == tick) return;
  MEM(U8, b, 113) = tick;
  u64 links = pending(MEM(U64, b, 80), MEM(U64, b, 88));
  f64 hot = 0;
  bool known = false;
  for (;;) {
    u64 to;
    if (links) {
      const u64 left = links & ~15ull, end = MEM(U64, b, 88), block = end - left;
      to = MEM(U64, block + 16 * __builtin_ctz((u32)links), 0);
      links &= links - 1;
      if (links == left) links = left > 64 ? pending(block + 64, end) : 0;
      // Rounding can tie temperatures of one kind but cannot reverse their order.
      const u64 kind = MEM(U64, b, 0);
      if (MEM(F64, b, 96) <= MEM(F64, to, 96) && kind == MEM(U64, to, 0) && MEM(F64, kind, 136) > 0) continue;
      if (!known) hot = temperature(b), known = true;
      const f64 cold = temperature(to);
      if (!(hot > cold)) continue;
      if (MEM(U8, to, 113) != tick) {
        // One suspended visit fits in 16 of the guest frame's 48 bytes.
        sp -= 16;
        MEM(U64, sp, 0) = b;
        MEM(U64, sp, 8) = links;
        b = to;
        MEM(U8, b, 113) = tick;
        links = pending(MEM(U64, b, 80), MEM(U64, b, 88));
        hot = cold;
        continue;
      }
    } else {
      sample(b, tick);
      if (sp == c->sp) return;
      to = b;
      b = MEM(U64, sp, 0);
      links = MEM(U64, sp, 8);
      sp += 16;
    }
    transfer(b, to);
    known = false;
  }
}
