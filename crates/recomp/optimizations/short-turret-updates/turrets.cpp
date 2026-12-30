// Idle turrets. The Archipelago updates 3,143 turrets a tick, and 99% of them are folded and find nobody. Each of the
// two functions they go through first looks for the case where next to nothing happens, and else runs the game's own.
#include "rt.h"

namespace {
f32 less(u32 timer) { return fadd32(__builtin_bit_cast(f32, timer), -1.0f); }
u32 bits(f32 x) { return __builtin_bit_cast(u32, x); }
}

extern "C" {
// Of turrets, units and others: no sound, no delayed shot and no shot under way, so only the two timers run.
void wrap__ZN7Shooter6updateEPK16AttackParameters13IDWithQualityI2IDI13ItemPrototypetEER7Surface7ForceIDRK6VectorbRK11MapPosition(Ctx *c, Fn *game) {
  const u64 shooter = c->x[0];
  // Beside a helper only the game's own code knows where it has to stop it.
  if (border_on || MEM(U64, shooter, 48) || MEM(U64, shooter, 40) || MEM(U64, shooter, 56) != MEM(U64, shooter, 64)) return game(c);
  const f32 cooldown = less(MEM(U32, shooter, 24));
  MEM(U32, shooter, 24) = bits(cooldown);
  MEM(U32, shooter, 36) = bits(fmaxnm32(less(MEM(U32, shooter, 36)), 0.0f));
  c->x[0] = !(cooldown > 0);
}

// A folded turret without a target whose cooldown is over, with the same shooter: it only queues for a search.
void wrap__ZN6Turret6updateEv(Ctx *c, Fn *game) {
  const u64 turret = c->x[0], table = MEM(U64, turret, 0);
  if (border_on || MEM(U8, turret, 336) || MEM(U64, turret, 392) || MEM(U64, turret, 264) || MEM(U64, turret, 256) ||
      MEM(U64, turret, 272) != MEM(U64, turret, 280) || MEM(U64, table, 4840) != @_ZN6Turret12tryFindEnemyEb ||
      MEM(U64, table, 536) != @_ZNK15EntityWithOwner10getForceIDEv) return game(c);
  const f32 cooldown = less(MEM(U32, turret, 240));
  const u64 map = MEM(U64, turret, 120), queue = MEM(U64, map, 360), entry = MEM(U64, queue, 24);
  if (!(cooldown <= 0) || !(MEM(U8, queue, 8) & 1) || entry == MEM(U64, queue, 32)) return game(c);
  u64 seen = MEM(U64, turret, 432);
  if (seen + 300 < MEM(U64, map, 400)) seen = ~0ull;
  if (seen == ~0ull && MEM(U8, turret, 144) == 2 && MEM(U8, MEM(U64, MEM(U64, turret, 112), 216), 188) == 1) return game(c);

  MEM(U32, turret, 240) = bits(cooldown);
  MEM(U32, turret, 252) = bits(fmaxnm32(less(MEM(U32, turret, 252)), 0.0f));
  MEM(U64, turret, 432) = seen;
  const u64 next = MEM(U64, turret, 8);
  MEM(U64, entry, 0) = @_ZTV8TargeterI6TurretL12TargeterType0EL13TargeterFlags0EE + 16;
  MEM(U64, entry, 8) = turret;
  MEM(U64, entry, 16) = next;
  MEM(U64, entry, 24) = 0;
  if (next) MEM(U64, next, 24) = entry;
  MEM(U64, turret, 8) = entry;
  MEM(U64, queue, 24) = entry + 32;
}
}
