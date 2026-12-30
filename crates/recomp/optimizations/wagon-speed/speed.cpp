#include "rt.h"

extern "C" void wrap__ZN7Vehicle30checkApplySpeedChangedTriggersEd(Ctx *c, Fn *game) {
  const u64 low = (u64)(__UINTPTR_TYPE__)c + sizeof(Ctx), end = (u64)__builtin_wasm_memory_size(0) << 16;
  const u64 a = c->x[0], frame = c->sp - 40, speed = c->v[0][0], mask = 0x7fffffffffffffffull;
  if (border_on || !(speed & mask) || end < low + 5112 || frame - low > end - low - 16 ||
      a - low > end - low - 248 || (a < frame + 16 && a + 248 > frame)) return game(c);
  const u64 table = MEM(U64, a, 0), proto = MEM(U64, a, 72), old = MEM(U64, a, 240);
  if (!(old & mask) || !table || table > end - 5112 || (table < low && table + 5112 > low - sizeof(Ctx)) ||
      proto - low > end - low - 1848 ||
      (table + 5104 < frame + 16 && table + 5112 > frame) ||
      (proto + 1840 < frame + 16 && proto + 1848 > frame)) return game(c);
  const u64 stop = MEM(U64, proto, 1840);
  const u32 above = cfcmp64(old & mask, stop, 12);
  const u64 changed = MEM(U64, table, 5104) ^ @_ZNK7Vehicle31isStopTriggerConditionSatisfiedEd;
  if (changed | (above & !cfcmp64(speed & mask, stop, 8))) return game(c);
  MEM(V128, frame, 0) = (v128){c->x[29], c->x[30]};
  MEM(U64, a, 240) = speed;
  c->x[0] = 0;
  c->x[8] = above;
  c->x[19] = a;
  c->v[0] = (v128){old};
  c->v[1] = (v128){old & mask};
  c->v[2] = (v128){stop};
  c->v[8] = (v128){speed};
}
