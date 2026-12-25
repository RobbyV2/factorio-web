#include "rt.h"
// A tank as FluidBuffer has it: fluid and temperature, amount, capacity, then the filter and flags
struct Fluid { u64 kind; i64 amount; u64 room, rest; };
constexpr u32 NODE = 0xb8;
#include "ahead.h"
extern "C" {
void f_@_ZNK11SmokeSource11createSmokeER7SurfaceRK11MapPositionRK15RealOrientationj20SmokeCreationOptions(Ctx *);
void f_@_ZN5Chunk7polluteEd2IDI15EntityPrototypetE(Ctx *);
}
namespace {
// A pump that moves fluid never gets this far in a copy.
u64 leaf_@_ZN11FluidBuffer9takeFluidER5Fluid24FixedPointNumberTemplateIlLj24ELb1EE(Ctx *c, u64, u64, u64) { leave(c); return 0; }
u64 leaf_@_ZN10FluidWagon9takeFluidER5Fluid24FixedPointNumberTemplateIlLj24ELb1EE(Ctx *c, u64, u64, u64) { leave(c); return 0; }

// FlowStatistics::onFlow for an id that has a total: rows of an id and a total, sorted by id, inputs at 1024, outputs at
// 1048. The rows may move while a helper reads them.
template <> void call<@_ZN14FlowStatisticsI2IDI14FluidPrototypetEdvE6onFlowES2_f>(Ctx *c) {
  const u16 id = c->x[1];
  const f32 v = ((f32x4)c->v[0])[0];
  if (!id || !(v > 0 || v < 0)) return;
  const u64 rows = c->x[0] + (v > 0 ? 1024 : 1048), end = load<u64>(rows + 8);
  u64 a = load<u64>(rows);
  if (end - a > 1 << 20 || end > (u64)__builtin_wasm_memory_size(0) << 16) return leave(c);
  while (a < end && load<u16>(a) != id) a += 16;
  if (a == end) return leave(c);
  add(c, {a + 8, rows, id}, v < 0 ? -v : v);
}
bool fits(const Sum &s) {
  const u64 *rows = (u64 *)M(s.in), a = s.at - 8;
  return a - rows[0] < rows[1] - rows[0] && *(u16 *)M(a) == s.id;
}
template <> void call<@_ZNK11SmokeSource11createSmokeER7SurfaceRK11MapPositionRK15RealOrientationj20SmokeCreationOptions>(Ctx *c) {
  later(c, f_@_ZNK11SmokeSource11createSmokeER7SurfaceRK11MapPositionRK15RealOrientationj20SmokeCreationOptions);
}
template <> void call<@_ZN5Chunk7polluteEd2IDI15EntityPrototypetE>(Ctx *c) {
  later(c, f_@_ZN5Chunk7polluteEd2IDI15EntityPrototypetE);
}

COPIES
void indirect(Ctx *c, u64 f) {
  among<@_ZN12EnergySource6updateER3MapP6Entityb22EnergySourceUpdateMode,
        @_ZN16HeatEnergySource23extractEnergyAndPolluteEdR5Chunk2IDI15EntityPrototypetEdb,
        @_ZN20ElectricEnergySource23extractEnergyAndPolluteEdR5Chunk2IDI15EntityPrototypetEdb,
        @_ZNK20ElectricEnergySource7isEmptyEv,
        @_ZNK18GeneratorPrototype18maximumPowerOutputE2IDI16QualityPrototypehE,
        @_ZNK27GenericOnOffControlBehavior22isControlledExternallyEv,
        @_ZNK27GenericOnOffControlBehavior16isEntityDisabledEv>(c, f);
}

// Boilers, generators and pumps: the size of one, the head of their list in the EntityOrderList (0x50 behind it the number
// of its last updates), and what holds their energy
const Kind KINDS[] = {
  {0x328, call<@_ZN6Boiler6updateEv>},
  {0x228, call<@_ZN9Generator6updateEv>},
  {0x3a0, call<@_ZN4Pump6updateEv>},
};
constexpr u32 LIST[] = {0x580, 0x5d8, 0x11e0}, ENERGY[] = {744, 488, 504};
void warm_far(u32 kind, u64 entity) {
  static constexpr u16 LINES[][10] = {
    {0x40, 0x80, 0xc0, 0x180, 0x1c0, 0x200, 0x280, 0x2c0, 0x300},
    {0x40, 0x80, 0x180, 0x1c0, 0x200},
    {0x40, 0x80, 0x180, 0x1c0, 0x200, 0x240, 0x2c0, 0x300, 0x340, 0x380},
  };
  for (u32 at : LINES[kind]) load<u8>(entity + at);
}
void warm_near(u32 kind, u64 entity) {
  const u64 heat = load<u64>(load<u64>(entity + ENERGY[kind]) + 32) + 96; // of a boiler that takes heat
  if (!kind && heat < (u64)__builtin_wasm_memory_size(0) << 16) load<u8>(heat);
}

// The lists a thread is updating, the cursor of their loops, and the updates those did not count
struct Order {
  Ctx *c;
  u64 lists, cursor;
  u32 more[3];
} *order;

template <u32 kind> void update(Ctx *c, Fn *real) {
  if (order && order->c == c && load<u64>(order->lists + LIST[kind]) == c->x[0] + NODE)
    if (const u32 n = share(c, kind, real, order->lists + LIST[kind], order->cursor)) {
      order->more[kind] += n - 1;
      return;
    }
  real(c);
}
}

extern "C" {
void wrap__ZN18EntityOrderHelpers15EntityOrderListIJ13LogisticRobot17ConstructionRobot8Inserter8Roboport6Loader17AssemblingMachine17AgriculturalTower20OldAgriculturalTower7Furnace11MiningDrill10FluidWagon14ArtilleryWagon18InfinityCargoWagon10CargoWagon10Locomotive9Character6Boiler9Generator15BurnerGenerator7Reactor3Lab8LandMine14ArtilleryFlare19ArtilleryProjectile15ArtilleryTurret4Beam3Car13SpiderVehicle18TemporaryContainer15CharacterCorpse11CombatRobot12CaptureRobot6Corpse23ElectricEnergyInterface12EnemySpawner9Explosion21FlameThrowerExplosion11FluidStream11FluidTurret16FlyingTextEntity15FusionGenerator13FusionReactor4Gate13HeatInterface18HighlightBoxEntity17InfinityContainer12InfinityPipe16ItemRequestProxy12OffshorePump14ParticleSource11PowerSwitch10Projectile4Pump5Valve5Radar19ProgrammableSpeaker10RocketSilo16RocketSiloRocket8CargoPod16SmokeWithTrigger12SpeechBubble7Sticker6Turret17AsteroidCollector8Asteroid8Thruster10SpiderUnit4UnitEE6updateERSt5arrayINS_19ActiveEntitiesEntryELm68EEbRN27IntrusiveListImplementationI15UpdatableEntityvLb0ELb0EE8IteratorE(Ctx *c, Fn *real) {
  struct Now : Order { ~Now() { order = nullptr; } } now{{c, c->x[0], c->x[2]}};
  order = &now;
  real(c);
  for (u32 i = 0; i < 3; ++i) *(u32 *)M(now.lists + LIST[i] + 0x50) += now.more[i];
}
void wrap__ZN6Boiler6updateEv(Ctx *c, Fn *real) { update<0>(c, real); }
void wrap__ZN9Generator6updateEv(Ctx *c, Fn *real) { update<1>(c, real); }
void wrap__ZN4Pump6updateEv(Ctx *c, Fn *real) { update<2>(c, real); }
// Wakes other pumps that wait at a pump's rails: what ran ahead is taken back first.
void wrap__ZN4Pump5alarmEv(Ctx *c, Fn *real) {
  if (job) job->stop();
  real(c);
}
}
