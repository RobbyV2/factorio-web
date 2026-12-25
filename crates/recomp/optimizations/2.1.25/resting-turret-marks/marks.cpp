// skip-resting-turrets has the workers mark turrets that TurretTargetManager::finish can skip. Whatever finish can reach that
// writes what a mark rests on (state, dying, list, target, progress, force, the force's bonus on gun speed) is one of the
// functions below, the turret's own finishUpdate, or a script. During finish they take all marks back first.
#include "rt.h"

namespace {
thread_local u64 finishing; // the manager; menu scenes update other maps beside the game's

void clear() {
  if (__builtin_expect(!finishing, 1)) return;
  for (u64 at = MEM(U64, finishing, 40), end = MEM(U64, finishing, 48); at != end; at += 8)
    if (MEM(U64, at, 0) == 1) MEM(U64, at, 0) = 0;
}
}

extern "C" {
void wrap__ZN19TurretTargetManager6finishEv(Ctx *c, Fn *game) {
  struct Finishing {
    explicit Finishing(u64 manager) { finishing = manager; }
    ~Finishing() { finishing = 0; }
  } now(c->x[0]);
  game(c);
}

void wrap__ZN6Turret3dieE7ForceIDP6Entity2IDI10DamageTypehE(Ctx *c, Fn *game) { clear(); game(c); }
void wrap__ZN6Turret9onDestroyEv(Ctx *c, Fn *game) { clear(); game(c); }
void wrap__ZN6TurretD2Ev(Ctx *c, Fn *game) { clear(); game(c); }
void wrap__ZN15EntityWithOwner8setForceE7ForceID(Ctx *c, Fn *game) { clear(); game(c); }
void wrap__ZNK16GunSpeedModifier11applyEffectER9ForceDataP6Playerb9NamedBoolI19NotifyNewRecipesTagE(Ctx *c, Fn *game) { clear(); game(c); }
void wrap__ZNK16GunSpeedModifier13reverseEffectER9ForceData(Ctx *c, Fn *game) { clear(); game(c); }
void wrap_lua_pcallk(Ctx *c, Fn *game) { clear(); game(c); }
}
