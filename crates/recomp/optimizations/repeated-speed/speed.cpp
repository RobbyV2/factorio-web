#include "rt.h"

namespace {
struct Inputs {
  u64 modifier, base, scale;
  Inputs(f64 m, f64 b, f64 s) : modifier(__builtin_bit_cast(u64, m)), base(__builtin_bit_cast(u64, b)), scale(__builtin_bit_cast(u64, s)) {}
};
struct Speed {
  u64 modifier, base, scale, speed, scaled;
  bool ready;
};
thread_local Speed last;

bool reuse(Inputs k, f64 &speed, f64 &scaled) {
  if (!last.ready || last.modifier != k.modifier || last.base != k.base || last.scale != k.scale) return false;
  speed = __builtin_bit_cast(f64, last.speed);
  scaled = __builtin_bit_cast(f64, last.scaled);
  return true;
}

void remember(Inputs k, f64 speed, f64 scaled) {
  last = {k.modifier, k.base, k.scale, __builtin_bit_cast(u64, speed), __builtin_bit_cast(u64, scaled), true};
}

template <u64 address> void call(Ctx *);
COPIES
}

extern "C" void wrap__ZNK15CraftingMachine16getCraftingSpeedEv(Ctx *c, Fn *) {
  call<@_ZNK15CraftingMachine16getCraftingSpeedEv>(c);
}
