#include "rt.h"
extern "C" {
void f_@_ZNK15CraftingMachine18hasProductOverloadERK15RecipePrototype(Ctx *);
void f_@_ZN29CraftingMachineAnimationState17updateVisualStateERK12VisualStates7MapTickb(Ctx *);
}

namespace {
// Group by the values in the calculation. Even reuse of a prototype's address after a reload is harmless.
struct Rates {
  v128 effects, base, scale, recipe;
  i32 research;
  f64 need, rate, step, productivity, extra, pollution;
};
thread_local Rates groups[128];

const Rates &rates(u64 m, u64 p, u64 r) {
  const u64 q = (u64)MEM(U8, m, 145) << 3;
  const v128 effects = MEM(V128, m, 536);
  const i32 research = MEM(I32, m, 660);
  const v128 base = MEM(V128, p, 1808), recipe = MEM(V128, r, 640);
  const u64 powerScale = MEM(U8, p, 1803) == 1 ? MEM(U64, MEM(U64, p, 5200) + q, 0) : __builtin_bit_cast(u64, 1.0);
  const v128 scale = {powerScale, MEM(U64, MEM(U64, p, 5136) + q, 0)};
  const u64 hash = (effects[0] ^ effects[1] ^ (p >> 4) ^ (r >> 3) ^ q ^ (u32)research) * 0x9e3779b97f4a7c15ull;
  Rates &g = groups[hash >> 57];
  const v128 changed = (g.effects ^ effects) | (g.base ^ base) | (g.scale ^ scale) | (g.recipe ^ recipe);
  if (__builtin_expect(!__builtin_wasm_any_true_v128((i8x16)changed) && g.research == research, 1)) return g;
  const i32x4 mod = (i32x4)effects;
  const f64x2 pair = (f64x2)base * (f64x2)scale * ((f64x2){(f64)mod[0], (f64)mod[1]} / 10000.0 + 1.0);
  const f64 step = pair[1] / 60, sum = mod[2] / 10000.0 + research / 10000.0;
  const f64 positive = sum > 0 ? sum : 0, limit = ((f64x2)recipe)[1];
  const f64 productivity = positive < limit ? positive : limit;
  const f64 extra = productivity * step, pollution = (mod[3] / 10000.0 + 1) * ((f64x2)recipe)[0];
  if (broken_f64x2(pair) || __builtin_wasm_any_true_v128((i8x16)((pair <= 0.0) | (pair > __DBL_MAX__))) ||
      !fused64(step) || !fused64(productivity) || !fused64(extra) || !fused64(pollution))
    return g = {};
  g = {effects, base, scale, recipe, research, pair[0], pair[1], step, productivity, extra, pollution};
  return g;
}

// Only the open per-tick table and chunks already on both required lists. A wake runs the whole update in the game.
bool pollute(u64 chunk, u64 p, f64 amount) {
  if (amount == 0) return true;
  const u64 surface = MEM(U64, chunk, 5184);
  if (!MEM(U16, surface, 2180)) return true;
  if (MEM(U8, surface, 2178) != 1) return false;
  const f64 old = MEM(F64, chunk, 5288), sum = amount + old;
  const f64 held = sum < 0 ? 0 : sum, more = held - old;
  if (!fused64(held) || !fused64(more)) return false;
  if (more > 0 && (MEM(U64, chunk, 16) == chunk + 16 ||
      (MEM(U64, chunk, 5256) != chunk + 5256 && MEM(U64, chunk, 0) == chunk))) return false;
  const u64 table = MEM(U64, surface, 1880);
  const u64 entry = MEM(U64, table, 0) + 8 * (u64)MEM(U16, p, 456) + (more > 0x1p-150 ? 0 : 4);
  MEM(F64, chunk, 5288) = held;
  MEM(U32, entry, 0) = __builtin_bit_cast(u32, fadd32(__builtin_bit_cast(f32, MEM(U32, entry, 0)), fcvt32(more)));
  if (more > 0) MEM(F64, table, 24) = fadd64(more, MEM(F64, table, 24));
  return true;
}

void visualState(Ctx *c, u64 state, u64 visual, u64 tick) {
  if (tick - MEM(U64, state, 16) != 1) {
    c->x[0] = state, c->x[1] = visual, c->x[2] = tick, c->x[3] = 1;
    return f_@_ZN29CraftingMachineAnimationState17updateVisualStateERK12VisualStates7MapTickb(c);
  }
  const u32 a = MEM(U16, state, 4), b = MEM(U16, state, 6);
  const f32 pace = (f32)(a > b ? a : b) / 256.0f;
  const u64 list = MEM(U64, visual, 0);
  const bool jump = pace > MEM(U16, visual, 26);
  const u64 frame = list + 56 * (jump ? MEM(U8, visual, 24) : MEM(U8, state, 1));
  if (!jump) {
    const i32 step = trunc_s_i32_f32(pace * (f32)MEM(I32, frame, 36));
    const u32 next = MEM(U16, state, 2) + (u32)(step > 1 ? step : 1);
    if (next < 65536) {
      MEM(U16, state, 2) = next;
      return;
    }
  }
  MEM(U8, state, 1) = MEM(U8, frame, 33);
  MEM(U16, state, 2) = 0;
}

void animate(Ctx *c, u64 m, u64 shape, u64 tick, f64 frames) {
  const u64 rise = MEM(U64, m, 680) - tick + MEM(U8, m, 664) + 2;
  const u8 ramp = (i64)rise > 1 ? (u8)rise : 1;
  MEM(U8, m, 664) = ramp < 20 ? ramp : 20;
  MEM(U32, m, 672) += trunc_u_i32_f64(frames);
  if (const u64 visual = MEM(U64, shape, 800)) {
    visualState(c, m + 664, visual, tick);
    MEM(U16, m, 670) = MEM(U16, m, 668);
    MEM(U16, m, 668) = frames > 65535 ? 65535 : trunc_u_i32_f64(frames);
  }
  MEM(U64, m, 680) = tick;
}

bool advance(Ctx *c, u64 m) {
  const u32 id = MEM(U16, m, 652), flags = MEM(U8, m, 650);
  const f64 progress = MEM(F64, m, 584);
  if (!(progress > 0) || !id || (flags & 1) || (MEM(U64, m, 640) && !(flags & 64))) return false;
  const u64 source = MEM(U64, m, 496), v = MEM(U64, m, 0), p = MEM(U64, m, 72);
  if (MEM(U8, source, 16) != 1 || MEM(U8, source, 17) == 2 || MEM(U64, p, 5112)) return false;
  const u64 use = MEM(U64, v, 5000);
  if ((use != @_ZN15CraftingMachine17useRecipeOnSourceEv && use != @_ZN7Furnace17useRecipeOnSourceEv) ||
      MEM(U64, v, 4880) != @_ZNK15CraftingMachine16getCraftingSpeedEv ||
      MEM(U64, v, 5056) != @_ZN15CraftingMachine20updateAnimationStateEd) return false;
  const u64 r = MEM(U64, MEM(U64, @_ZN13PrototypeListI15RecipePrototypeE16indexToPrototypeE, 0) + 8 * (u64)id, 0);
  const f64 end = MEM(F64, r, 632), bonus = MEM(F64, m, 504);
  // tryToProduceAndEject checks productivity with a tolerance, progress without it.
  if ((MEM(U8, r, 410) & 1) || !(progress < end && bonus + 1e-6 < end)) return false;
  const Rates &g = rates(m, p, r);
  const f64 stock = MEM(F64, source, 32), rest = stock - g.need;
  if (!g.need || !(stock >= 0)) return false;
  const bool fluid = MEM(U16, r, 912) && MEM(U32, r, 900);
  if (stock == 0 && !fluid) {
    MEM(F64, source, 32) = 0;
    MEM(U8, m, 650) = flags & ~8u;
    return true;
  }
  const bool partial = rest < 0;
  const f64 speed = partial ? stock / g.need * g.rate : g.rate;
  const f64 step = partial ? speed / 60 : g.step;
  if (!(speed > 0 && step < end - progress)) return false;
  const f64 next = step + progress, extra = (partial ? g.productivity * step : g.extra) + bonus;
  const u64 shape = p + ((MEM(U8, m, 649) & 1) && (MEM(U8, p, 5085) & 1) ? 3592 : 2096);
  const f64 low = MEM(F64, p, 5088), high = MEM(F64, p, 5096);
  const f64 pace = speed > low ? speed : low;
  const f64 frames = ((MEM(U8, p, 2092) & 16) ? (pace < high ? pace : high) : 1) *
                     (f64)__builtin_bit_cast(f32, MEM(U32, shape, 1488)) * 256;
  if (!fused64(rest) || !fused64(next) || !fused64(extra) || !fused64(frames) || !__builtin_isfinite(frames)) return false;
  if (fluid) {
    if (MEM(U64, v, 4848) != @_ZNK15CraftingMachine23isFluidBoxManagerActiveEv ||
        MEM(U64, v, 5032) != @_ZNK15CraftingMachine18hasProductOverloadERK15RecipePrototype) return false;
    // With a fluid output the manager is active. This read-only query includes the live segment and item limits.
    c->x[1] = r;
    f_@_ZNK15CraftingMachine18hasProductOverloadERK15RecipePrototype(c);
    const bool full = (u8)c->x[0] == 7;
    c->x[0] = m;
    if (full) return false;
  }
  const f64 emission = __builtin_bit_cast(f32, MEM(U32, source, 20));
  if (emission != 0) {
    const f64 amount = g.pollution * ((partial ? stock : g.need) * emission);
    if (!fused64(amount) || !pollute(MEM(U64, m, 200), p, amount)) return false;
  }
  MEM(F64, source, 32) = partial ? 0 : rest;
  animate(c, m, shape, MEM(U64, MEM(U64, m, 120), 400), frames);
  MEM(F64, m, 584) = next;
  MEM(F64, m, 504) = extra;
  MEM(U8, m, 650) = flags | 8;
  return true;
}
}

extern "C" void wrap__ZN15CraftingMachine6updateEv(Ctx *c, Fn *game) {
  const u64 m = c->x[0];
  if (!advance(c, m)) return game(c);
  MEM(U32, m, 20) = (MEM(U32, m, 20) & ~4u) | ((MEM(U8, m, 208) & 1u) << 2);
}
