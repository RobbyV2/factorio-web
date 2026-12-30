#include "rt.h"
extern "C" void w_@_ZN10ThreadPool11synchronizeEv(Ctx *);

namespace {
template <u64 F> void call(Ctx *c) { guest_call(c, F); }
#define PUT MEM
COPIES
#undef PUT

bool readable(u64 base, u64 bytes, u64 pages_) {
  const u64 span_ = bytes - 1, last_ = base + span_;
  return CAN_READ;
}
}

extern "C" void wrap__ZNSt17_Function_handlerIFvSt16initializer_listIP22MultithreadedUpdatableEEZN3Map31createMultiThreadedUpdateRunnerEjE3$_0E9_M_invokeERKSt9_Any_dataOS3_(Ctx *c, Fn *game) {
  if (c->x[30] != @_ZN3Map14updateEntitiesEb + 0xff0) return game(c);
  const u64 pages = __builtin_wasm_memory_size(0);
  if (!readable(c->x[1], 16, pages) || MEM(U64, c->x[1], 8) != 1 ||
      !readable(c->x[0], 8, pages) || !readable(@global, 8, pages)) return game(c);
  const u64 runner = MEM(U64, c->x[0], 0), context = MEM(U64, @global, 0);
  if (!readable(runner, 28, pages) || MEM(U32, runner, 24) <= 8 ||
      !readable(context, 584, pages)) return game(c);
  const u64 config = MEM(U64, context, 576), map = MEM(U64, runner, 0);
  if (!readable(config, 11401, pages) || MEM(U8, config, 11400) ||
      !readable(map, 368, pages)) return game(c);
  const u64 list = MEM(U64, c->x[1], 0);
  if (!readable(list, 8, pages)) return game(c);
  const u64 manager = MEM(U64, list, 0);
  if (!readable(manager, 8, pages) || manager != MEM(U64, map, 360)) return game(c);
  const u64 table = MEM(U64, manager, 0);
  if (!readable(table, 24, pages) || MEM(U64, table, 0) != @_ZN19TurretTargetManager7prepareE7MapTickj ||
      MEM(U64, table, 8) != @_ZN19TurretTargetManager6updateEj ||
      MEM(U64, table, 16) != @_ZN19TurretTargetManager6finishEv) return game(c);
  // Turrets claim work from a shared counter. Results stay indexed by turret.
  call<@_ZNSt17_Function_handlerIFvSt16initializer_listIP22MultithreadedUpdatableEEZN3Map31createMultiThreadedUpdateRunnerEjE3$_0E9_M_invokeERKSt9_Any_dataOS3_>(c);
}
