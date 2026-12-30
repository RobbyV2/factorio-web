// The game draws one sprite to establish the state for each run.
#include "rt.h"
extern "C" {
void imp_memcpy(Ctx *);
void w_@_Z26renderSpriteDrawOrderRangeI20RenderSpriteIdentityEjPK4PairImP15SpriteDrawOrderES6_OT_(Ctx *);
}
extern "C" struct Run { u32 open, count, atlases, last, textures[8], samplers[8]; u64 keys[8]; const void *records; } sprite_run;
extern "C" bool sprite_run_open(u32 sampler), sprite_run_atlas(u32 texture), sprite_run_next();
extern "C" bool sprite_records_enabled();

namespace {
struct __attribute__((aligned(8), may_alias)) Record { f32 x0, y0, x1, y1, u0, v0, u1, v1; u32 tint, extra; };
constexpr u32 ROOM = 16384, ATLASES = 8;
Record records[ROOM];
static_assert(sizeof(Record) == 40);

// an order: 0 sprite, 8 effect, 16 position, 24 orientation, 28 flags, 32 blend mode, 33 sampling, 36 scale, 44 tint, 48 offset, 56 size
bool plain(u64 order) {
  // hidden, or drawn by another shader
  if (MEM(U32, order, 28) & 0x3cb70400 || MEM(U32, order, 24) || MEM(U8, order, 32) || MEM(U8, order, 33) >= 4) return false;
  const u64 bitmap = MEM(U64, MEM(U64, order, 0), 0);
  return !MEM(U32, bitmap, 52) && MEM(U32, bitmap, 44) - 14 >= 2;
}

typedef f32 f32x2 __attribute__((vector_size(8)));
typedef f32x4 F32X4 __attribute__((aligned(4), may_alias));
f32x4 pair(u64 a, u64 k) { f32x2 v; __builtin_memcpy(&v, M(a + k), 8); return __builtin_shufflevector(v, v, 0, 1, 0, 1); }

// The operations of DrawCommandBatch::drawSprite, in their order. False: the game has to draw.
bool emit(Record *r, u64 order, u32 slot) {
  const u64 sprite = MEM(U64, order, 0), bitmap = MEM(U64, sprite, 0);
  const u32 flags = MEM(U32, order, 28);
  const u32x4 flip = {flags << 23 & 0x80000000, flags << 22 & 0x80000000, 0, 0};
  const f32x4 scale = (f32x4)((u32x4)pair(order, 36) ^ flip), size = pair(order, 56), whole = pair(bitmap, 32);
  const f32x4 at = pair(order, 16) + 0.01f, offset = pair(order, 48);
  const i32x4 corner = {MEM(I32, sprite, 8), MEM(I32, sprite, 12)};
  const f32x4 a = at - size * 0.5f * scale;
  const f32x4 b = size * scale + a, u = (offset + __builtin_convertvector(corner, f32x4)) * whole, v = u + size * whole;
  if (broken_f32x4(b) | broken_f32x4(v)) return false;
  *(F32X4 *)&r->x0 = __builtin_shufflevector(a, b, 0, 1, 4, 5);
  *(F32X4 *)&r->u0 = __builtin_shufflevector(u, v, 0, 1, 4, 5);
  r->tint = MEM(U32, order, 44);
  r->extra = (flags & 0x3f) | slot << 8;
  return true;
}

u32 game(Ctx *c, Fn *real, u64 from, u64 to) {
  if (from == to) return 0;
  c->x[0] = from;
  c->x[1] = to;
  real(c);
  return (u32)c->x[0];
}

// the GL name of a sampling mode's sampler
u32 sampler(u32 mode) {
  const u64 graphics = MEM(U64, MEM(U64, MEM(U64, @global, 0), 88), 8);
  return MEM(U32, MEM(U64, MEM(U64, graphics, 456) + 8 * mode, 1496), 12);
}

// the number in the run of the order's atlas and sampling mode, ATLASES if it cannot join
u32 joins(u64 order) {
  Run &run = sprite_run;
  if (!run.open || run.count >= ROOM) return ATLASES;
  const u64 key = MEM(U64, MEM(U64, order, 0), 0) | (u64)MEM(U8, order, 33) << 56;
  if (run.last < run.atlases && run.keys[run.last] == key) return run.last;
  u32 slot = 0;
  while (slot != run.atlases && run.keys[slot] != key) ++slot;
  if (slot == ATLASES) return slot;
  if (slot == run.atlases) {
    const u32 texture = MEM(U32, MEM(U64, MEM(U64, order, 0), 0), 56);
    if (!sprite_run_atlas(texture)) return ATLASES;
    const u32 filter = sampler(MEM(U8, order, 33));
    if (!filter) return ATLASES;
    run.keys[slot] = key;
    run.textures[slot] = texture;
    run.samplers[slot] = filter;
    ++run.atlases;
  }
  return run.last = slot;
}

// A run opens behind a sprite with normal blending that the game draws, if more like it follow.
bool opens(u64 at, u64 end) {
  for (u32 i = 0; i < 4 && (at += 16) != end; ++i)
    if (!plain(MEM(U64, at, 8)) && !(MEM(U32, MEM(U64, at, 8), 28) & 0x400)) return false;
  return true;
}

u32 refused;
void orders(Ctx *c, Fn *real) {
  const u64 end = c->x[1], batch = MEM(U64, MEM(U64, MEM(U64, MEM(U64, @global, 0), 88), 8), 472);
  u32 drawn = 0;
  u64 games = c->x[0]; // from here on the game draws
  for (u64 at = games; at != end; at += 16) {
    if (at + 128 < end) (void)*(volatile u8 *)M(MEM(U64, at, 136));
    const u64 order = MEM(U64, at, 8);
    if (MEM(U32, order, 28) & 0x400) {
      if (games == at) games += 16;
      continue;
    }
    if (!plain(order)) continue;
    if (games == at && MEM(U64, batch, 8) == MEM(U64, batch, 0)) {
      u32 slot = joins(order);
      // a full run is drawn, and the next one begins in the same state
      if (slot == ATLASES && sprite_run_next()) slot = joins(order);
      if (slot != ATLASES && emit(records + sprite_run.count, order, slot)) {
        ++sprite_run.count;
        ++drawn;
        games += 16;
        continue;
      }
    }
    if (refused) { // another program draws here
      --refused;
      continue;
    }
    if (!opens(at, end)) continue;
    drawn += game(c, real, games, at + 16);
    games = at + 16;
    c->x[0] = batch;
    c->x[1] = 0;
    guest_call(c, @_ZN16DrawCommandBatch17flushSpritesBatchEb);
    sprite_run.records = records;
    refused = sprite_run_open(sampler(MEM(U8, order, 33))) ? 0 : 2000;
  }
  c->x[0] = drawn + game(c, real, games, end);
}
}

extern "C" void wrap__Z26renderSpriteDrawOrderRangeI20RenderSpriteIdentityEjPK4PairImP15SpriteDrawOrderES6_OT_(Ctx *c, Fn *real) {
  if (!sprite_records_enabled()) return real(c);
  orders(c, real);
}

template <u64 F> void call(Ctx *c) { guest_call(c, F); }
#define PUT MEM
COPIES
extern "C" void wrap__ZN10DrawEngine12drawEntitiesERKSt6vectorIPK9DrawQueueSaIS3_EEN11RenderLayer4EnumES9_(Ctx *c, Fn *real) {
  (sprite_records_enabled() ? call<@_ZN10DrawEngine12drawEntitiesERKSt6vectorIPK9DrawQueueSaIS3_EEN11RenderLayer4EnumES9_> : real)(c);
}
