#include "rt.h"

namespace {
struct Reads {
  u64 logic;
  u32 left, count, lines[12];
};
alignas(64) Reads history[512];
Reads *recording;
u64 pages_, stack;
u32 seen;

__attribute__((noinline)) u8 *note(u8 *p, u32 k) {
  const u64 last_ = ((u64)(__UINTPTR_TYPE__)p + k) & ~63ull, span_ = 0;
  if (recording->count == 12 || !(CAN_READ) || last_ >> 38 || stack - last_ <= 4096) return p;
  const u32 line = last_ >> 6, bit = 1u << (line * 0x9e3779b1u >> 27);
  if (!(seen & bit)) {
    seen |= bit;
    recording->lines[recording->count++] = line;
  }
  return p;
}

Reads &slot(u64 logic) { return history[((logic >> 4) * 0x9e3779b97f4a7c15ull) >> 55]; }

void visit(Ctx *c, Fn *game, Fn *sample) {
  if (c != &guest_registers || border_on || recording) return game(c);
  const u64 logic = c->x[0];
  Reads &r = slot(logic);
  if (r.left) {
    --r.left;
    if (r.logic == logic) {
      // Addresses validated while recording stay in bounds as Wasm memory grows.
#pragma clang loop unroll_count(4)
      for (u32 i = 0; i < r.count; ++i)
        (void)__atomic_load_n((volatile u8 *)M((u64)r.lines[i] << 6), __ATOMIC_RELAXED);
    }
    return game(c);
  }
  r.logic = logic;
  r.left = 31 + ((logic >> 6) & 31);
  r.count = seen = 0;
  pages_ = __builtin_wasm_memory_size(0);
  stack = c->sp;
  struct Scope { ~Scope() { recording = nullptr; } } scope;
  recording = &r;
  sample(c);
}
}

extern "C" void wrap__ZN16TrainSignalLogic5clearER5TrainPSt3setIP14RailSignalBaseSt4lessIS4_ESaIS4_EE(Ctx *c, Fn *game) {
  if (c == &guest_registers) {
    Reads &r = slot(c->x[0]);
    if (r.logic == c->x[0]) r.left = 0;
  }
  game(c);
}

#undef MEM
#define OBSERVE(T, a, k) (*(T *)(note(M(a), k) + (k)))
#define MEM OBSERVE
SAMPLES
