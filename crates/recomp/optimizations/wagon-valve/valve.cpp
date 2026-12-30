#include "rt.h"

namespace {
// The unsnapped valve uses two drawings of one wagon in the same output slot.
struct Drawing {
  Ctx *owner;
  u64 stack, wagon;
  u64 x[29];
  v128 v[16];
};
thread_local Drawing drawn;
}

extern "C" void wrap__ZNK12RollingStock11getDrawDataEv(Ctx *c, Fn *game) {
  const u64 back = c->x[30], sp = c->sp, wagon = c->x[1];
  const u64 valve = @_ZNK10FluidWagon20getTankValvePositionEh9NamedBoolI15SnapToSpriteTagE;
  if (back == valve + 0x2d0 && drawn.owner == c && drawn.stack == sp &&
      drawn.wagon == wagon && c->x[0] == sp + 32 && !border_on) {
    drawn.owner = nullptr;
    __builtin_memcpy(c->x, drawn.x, sizeof drawn.x);
    __builtin_memcpy(c->v, drawn.v, sizeof drawn.v);
    MEM(U64, sp - 88, 0) = back;
    return;
  }
  drawn.owner = nullptr;
  if (back != valve + 0x40 || c->x[0] != sp + 32 || (c->x[2] & 1) || border_on) return game(c);
  const u64 front = MEM(U64, wagon, 352), rear = MEM(U64, wagon, 400);
  if (!front || !rear) return game(c);
  const u64 table = MEM(U64, MEM(U64, front, 72), 0);
  if (table != MEM(U64, MEM(U64, rear, 72), 0) ||
      MEM(U64, table, 1952) != @_ZNK21StraightRailPrototype11getPositionEPK4Rail13RailDirectiond ||
      MEM(U64, table, 1960) != @_ZNK13RailPrototype9getHeightE13RailDirectiond) return game(c);
  game(c);
  if (c->x[30] != back || c->sp != sp ||
      MEM(U64, sp - 136, 0) != front || MEM(U64, sp - 160, 0) != rear) return;
  drawn.stack = sp, drawn.wagon = wagon, drawn.owner = c;
  __builtin_memcpy(drawn.x, c->x, sizeof drawn.x);
  __builtin_memcpy(drawn.v, c->v, sizeof drawn.v);
}
