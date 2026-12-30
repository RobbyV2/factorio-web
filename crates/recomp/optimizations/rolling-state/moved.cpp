#include "rt.h"

extern "C" void wrap__ZN15EntityWithOwner16onChangePositionERK11MapPosition(Ctx *c, Fn *game) {
  const u64 low = (u64)(__UINTPTR_TYPE__)c + sizeof(Ctx), end = (u64)__builtin_wasm_memory_size(0) << 16;
  const u64 a = c->x[0], old = c->x[1], sp = c->sp, frame = sp - 240;
  const auto valid = [=](u64 p, u32 n) {
    return p - low <= end - low - n && (p >= sp || p + n <= frame);
  };
  const auto validTable = [=](u64 p, u32 n) {
    return (p && p <= end - n && p + n <= low - sizeof(Ctx)) || valid(p, n);
  };
  if (border_on || end < low + 12480 || frame - low > end - low - 240 || !valid(a, 120) || !valid(old, 8)) return game(c);
  const u64 table = MEM(U64, a, 0), proto = MEM(U64, a, 72), surface = MEM(U64, a, 112);
  if ((MEM(U16, a, 110) & 32) ||
      ((MEM(U64, a, 80) ^ MEM(U64, old, 0)) & 0xffffe000ffffe000ull) ||
      !validTable(table, 3344) || !valid(proto, 810) || !valid(surface, 12480)) return game(c);
  const u64 type = MEM(U64, proto, 0), energy = MEM(U64, table, 976);
  u64 next = MEM(U64, a, 8), last = 0;
  if (!validTable(type, 400) || (surface + 12472 < a + 24 && surface + 12480 > a + 20)) return game(c);
  u64 changed = ((MEM(U16, proto, 808) & 4128) ^ 32) | MEM(U64, surface, 12472) |
      (MEM(U64, table, 2872) ^ @_ZN6Entity21asCargoBayConnectableEv) |
      (MEM(U64, table, 2592) ^ @_ZN6Entity26getControlBehaviorInternalEv) |
      (MEM(U64, table, 3336) ^ @_ZN6Entity11asFreezableEv) |
      (MEM(U64, table, 1784) ^ @_ZNK12RollingStock19usesDefaultChartingEv) |
      (MEM(U64, type, 392) ^ @_ZNK16VehiclePrototype10isBuildingEv);
  if (energy != @_ZN6Entity15getEnergySourceEv) {
    if (energy != @_ZN10Locomotive15getEnergySourceEv || !valid(a, 816)) return game(c);
    const u64 source = MEM(U64, a, 808);
    if (source && (!valid(source, 17) || MEM(U8, source, 16))) return game(c);
  }
  u32 n = 0;
  while (next) {
    if (++n > 4 || !valid(next, 24)) return game(c);
    last = next;
    const u64 methods = MEM(U64, last, 0);
    next = MEM(U64, last, 16);
    if (!validTable(methods, 48)) return game(c);
    changed |= MEM(U64, methods, 40) ^ @_ZN12TargeterBase13getNotifiableEv;
  }
  if (changed) return game(c);

  const u64 link = @_ZN15EntityWithOwner16onChangePositionERK11MapPosition + 0x118;
  const v128 saved = {sp - 80, link};
  MEM(V128, frame, 160) = (v128){c->x[29], c->x[30]};
  MEM(V128, frame, 80) = saved;
  MEM(U64, frame, 96) = c->x[23];
  MEM(V128, frame, 112) = (v128){c->x[22], old};
  MEM(U64, frame, 128) = c->x[20];
  MEM(V128, frame, 48) = saved;
  MEM(V128, frame, 0) = (v128){sp - 432, sp - 432};
  const u32 flags = MEM(U32, a, 20) & 0xffff7fffu;
  MEM(U32, a, 20) = flags;
  c->x[0] = 0;
  c->x[8] = surface;
  c->x[9] = flags;
  c->x[19] = last ? last : a;
  if (n > 1) c->x[20] = 0;
  c->x[21] = old;
  if (last) {
    c->x[25] = sp - 432;
    c->x[28] = 0x0555555555555555ull;
  }
}
