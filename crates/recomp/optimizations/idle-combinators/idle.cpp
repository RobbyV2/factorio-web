#include "rt.h"

namespace {
extern "C" void f_@_ZN20MultithreadingOutput6finishEm(Ctx *);
extern "C" u64 leaf_@__aarch64_ldadd8_acq_rel(Ctx *, u64, u64);

bool changed(u64 network) { return network && MEM(U8, network, 40); }

bool reuse(u64 update, u64 input, u64 tick) {
  if (update != @_ZThn24_N35ArithmeticCombinatorControlBehavior6updateE7MapTickR20MultithreadingOutput &&
      update != @_ZThn24_N32DeciderCombinatorControlBehavior6updateE7MapTickR20MultithreadingOutput) return false;
  const u64 behavior = input - 24;
  if (MEM(U8, behavior, 49) == 1 && changed(MEM(U64, behavior, 192))) return false;
  if (MEM(U8, behavior, 50) == 1 && changed(MEM(U64, behavior, 328))) return false;
  // A pending update survives power loss. Rewiring affects this tick and the next.
  if (MEM(U8, behavior, 696) || tick - MEM(U64, behavior, 360) <= 1) return false;

  const u64 entity = MEM(U64, behavior, 8), source = MEM(U64, entity, 184);
  if (MEM(U64, MEM(U64, source, 0), 72) != @_ZN20ElectricEnergySource24extractEnergyIfAvailableEd) return false;
  const f64 left = fsub64(MEM(F64, source, 32), MEM(F64, MEM(U64, entity, 72), 1816));
  if (!(left < 0)) MEM(F64, source, 32) = left;
  if (MEM(U8, behavior, 728)) --MEM(U8, behavior, 728);
  return true;
}

template <u64> void call(Ctx *);
template <> void call<@_ZN20MultithreadingOutput6finishEm>(Ctx *c) { TAIL(f_@_ZN20MultithreadingOutput6finishEm); }
#define PUT MEM
COPIES
#undef PUT
}

extern "C" void wrap__ZN22ControlBehaviorManager6updateEj(Ctx *c, Fn *) {
  call<@_ZN22ControlBehaviorManager6updateEj>(c);
}
