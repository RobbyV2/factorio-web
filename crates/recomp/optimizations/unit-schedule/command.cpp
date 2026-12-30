#include "rt.h"

extern "C" void f_@_ZN14WanderBehavior15executeInternalEv(Ctx *);
extern "C" void f_@_ZN13GroupBehavior15executeInternalEv(Ctx *);
extern "C" void f_@_ZN12GotoBehavior15executeInternalEv(Ctx *);

namespace {
extern "C" void leaf_@_ZN23HeuristicEntityIteratorI7SurfaceE20moveUntilEntityFoundEv(Ctx *, u64);

inline void execute(Ctx *c, u64 method) {
  if (__builtin_expect(method == @_ZN14WanderBehavior15executeInternalEv, 1)) return f_@_ZN14WanderBehavior15executeInternalEv(c);
  if (method == @_ZN13GroupBehavior15executeInternalEv) return f_@_ZN13GroupBehavior15executeInternalEv(c);
  if (method == @_ZN12GotoBehavior15executeInternalEv) return f_@_ZN12GotoBehavior15executeInternalEv(c);
  guest_call(c, method);
}

template <u64 address> void call(Ctx *c) { guest_call(c, address); }
#define PUT MEM
COPIES
#undef PUT
}

extern "C" void wrap__ZN11Commandable11runBehaviorEv(Ctx *c, Fn *game) {
  if (c != &guest_registers || border_on) return game(c);
  call<@_ZN11Commandable11runBehaviorEv>(&guest_registers);
}
