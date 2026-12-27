#include "rt.h"
constexpr u32 NODE = 0xb8, WARM = 0x400;
// What the helper adds to the map's counts
struct Kept {
  u32 active, polluting;
  Kept operator-(Kept other) const { return {active - other.active, polluting - other.polluting}; }
};
#include "beside.h"
namespace {
constexpr u32 LISTS = 68, WIDTH = 0x58, TIMES = 0x10; // a list of the walk: its head, its times
constexpr u32 PARTS = 2, TRIES = 2; // times the helper may begin anew in a walk

struct Walk {
  Walk *before;
  u64 lists, cursor;
  u32 next, tries; // of AHEAD
};
thread_local Walk *walk;

COPIES
Fn *copy_of(u64 f) {
  switch (f) {
CASES
  default: return leave;
  }
}
// Nests, then units: both draw from one random generator.
const Ahead AHEAD[] = {{34, call<@_ZN18EntityOrderHelpers15EntityOrderListIJ13LogisticRobot17ConstructionRobot8Inserter8Roboport6Loader17AssemblingMachine17AgriculturalTower20OldAgriculturalTower7Furnace11MiningDrill10FluidWagon14ArtilleryWagon18InfinityCargoWagon10CargoWagon10Locomotive9Character6Boiler9Generator15BurnerGenerator7Reactor3Lab8LandMine14ArtilleryFlare19ArtilleryProjectile15ArtilleryTurret4Beam3Car13SpiderVehicle18TemporaryContainer15CharacterCorpse11CombatRobot12CaptureRobot6Corpse23ElectricEnergyInterface12EnemySpawner9Explosion21FlameThrowerExplosion11FluidStream11FluidTurret16FlyingTextEntity15FusionGenerator13FusionReactor4Gate13HeatInterface18HighlightBoxEntity17InfinityContainer12InfinityPipe16ItemRequestProxy12OffshorePump14ParticleSource11PowerSwitch10Projectile4Pump5Valve5Radar19ProgrammableSpeaker10RocketSilo16RocketSiloRocket8CargoPod16SmokeWithTrigger12SpeechBubble7Sticker6Turret17AsteroidCollector8Asteroid8Thruster10SpiderUnit4UnitEE6updateERSt5arrayINS_19ActiveEntitiesEntryELm68EEbRN27IntrusiveListImplementationI15UpdatableEntityvLb0ELb0EE8IteratorE>}, {67, call<@_ZN4Unit6updateEv>}};

void at(Ctx *c, Walk &w, u32 list) {
  next_list();
  if (w.next == PARTS) return;
  if (list == AHEAD[w.next].list) {
    ++w.next;
    if (!beside()) return;
    Kept kept;
    border_done = turn(border_next, kept);
    if (!border_done) return;
    border_list = w.lists + list * WIDTH;
    // the counts lie behind the cursor
    *(u32 *)M(w.cursor + 8) += kept.active;
    *(u32 *)M(w.cursor + 12) += kept.polluting;
  } else if (!border_on && w.tries) {
    w.tries = begin(c, w.lists, WIDTH, w.next, PARTS) ? w.tries - 1 : 0;
  }
}
}

extern "C" {
void wrap__ZN18EntityOrderHelpers15EntityOrderListIJ13LogisticRobot17ConstructionRobot8Inserter8Roboport6Loader17AssemblingMachine17AgriculturalTower20OldAgriculturalTower7Furnace11MiningDrill10FluidWagon14ArtilleryWagon18InfinityCargoWagon10CargoWagon10Locomotive9Character6Boiler9Generator15BurnerGenerator7Reactor3Lab8LandMine14ArtilleryFlare19ArtilleryProjectile15ArtilleryTurret4Beam3Car13SpiderVehicle18TemporaryContainer15CharacterCorpse11CombatRobot12CaptureRobot6Corpse23ElectricEnergyInterface12EnemySpawner9Explosion21FlameThrowerExplosion11FluidStream11FluidTurret16FlyingTextEntity15FusionGenerator13FusionReactor4Gate13HeatInterface18HighlightBoxEntity17InfinityContainer12InfinityPipe16ItemRequestProxy12OffshorePump14ParticleSource11PowerSwitch10Projectile4Pump5Valve5Radar19ProgrammableSpeaker10RocketSilo16RocketSiloRocket8CargoPod16SmokeWithTrigger12SpeechBubble7Sticker6Turret17AsteroidCollector8Asteroid8Thruster10SpiderUnit4UnitEE6updateERSt5arrayINS_19ActiveEntitiesEntryELm68EEbRN27IntrusiveListImplementationI15UpdatableEntityvLb0ELb0EE8IteratorE(Ctx *c, Fn *real) {
  struct Now : Walk {
    ~Now() { border_crossed(), next_list(), walk = before; }
  } now{{walk, c->x[0], c->x[2], 0, TRIES}};
  walk = &now;
  real(c);
}
// Called for each list before its loop, with where its times are
void wrap__ZN14CircularBufferIdE12emplace_backIJRdEEES2_DpOT_(Ctx *c, Fn *real) {
  const u64 times = c->x[0];
  real(c);
  if (walk && (times - walk->lists - TIMES) / WIDTH < LISTS) at(c, *walk, (times - walk->lists - TIMES) / WIDTH);
}
}
