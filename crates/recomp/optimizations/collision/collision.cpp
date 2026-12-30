#include "rt.h"

extern "C" void f_@_ZNK11BoundingBox7getAABBEv(Ctx *);

namespace {
constexpr u64 nowhere = 0x7fffffff7fffffffull, retry = ~0ull;

struct Mask {
  v128 low, high;
  u32 flags;
  u64 address;

  explicit Mask(u64 m) : low(MEM(V128, m, 0)), high(MEM(V128, m, 16)), flags(MEM(U8, m, 32)), address(m) {}
};

bool overlaps(const Mask &q, u64 m) {
  return __builtin_wasm_any_true_v128((i8x16)((q.low & MEM(V128, m, 0)) | (q.high & MEM(V128, m, 16))));
}

bool blocks(const Mask &q, u64 m) {
  if (!overlaps(q, m)) return false;
  const u32 other = MEM(U8, m, 32);
  if ((other & 4) && !(q.flags & 8)) return false;
  return ((q.flags | other) & 1) ||
         __builtin_wasm_any_true_v128((i8x16)((q.low ^ MEM(V128, m, 0)) | (q.high ^ MEM(V128, m, 16))));
}

u64 firstClear(const Mask &mask, u64 masks, bool rotated) {
  return (rotated || (mask.flags & 1)) ? masks - 1 : mask.address;
}

u64 maskRow(u64 masks, u64 e) {
  return masks + 40u * MEM(U16, e, 108);
}

struct Query {
  u64 surface;
  i32x4 box;
  Mask mask;
  i32 cx = 0x7fffffff, cy = 0x7fffffff;
  u64 page = 0;

  Query(u64 s, u64 b, u64 m) : surface(s), box((i32x4)MEM(V128, b, 0)), mask(m) {}

  u64 chunk(i32 x, i32 y) {
    if (x == cx && y == cy) return page;
    const i32 left = MEM(I32, surface, 32);
    const u64 columns = MEM(U64, surface, 24);
    if (!columns || x < left || x >= MEM(I32, surface, 36)) return 0;
    const u64 column = columns + 16 * (u64)((i64)x - left), rows = MEM(U64, column, 0);
    const i32 top = MEM(I32, column, 8);
    if (!rows || y < top || y >= MEM(I32, column, 12)) return 0;
    cx = x;
    cy = y;
    page = MEM(U64, rows + 8 * (u64)((i64)y - top), 0);
    return page;
  }

  __attribute__((always_inline)) u64 entities(u64 self, bool rotated = false) {
    if (mask.flags & 4) return 0;
    if (self && MEM(U64, MEM(U64, self, 0), 1088) != @_ZNK6Entity15bypassCollisionERK14BuildCheckDataPKS_) return retry;
    const u64 masks = MEM(U64, @_ZN18CollisionMaskIndex20indexToCollisionMaskE, 0);
    u64 clear = firstClear(mask, masks, rotated);
    u64 missed = 0;
    for (i32 x = box[0] >> 9; x <= box[2] >> 9; ++x) {
      for (i32 y = box[1] >> 9; y <= box[3] >> 9;) {
        const u64 p = chunk(x >> 4, y >> 4);
        const i32 end = __builtin_elementwise_min(y | 15, box[3] >> 9);
        if (!p) {
          y = end + 1;
          continue;
        }
        for (; y <= end; ++y) {
          const u64 cell = p + 128 * (x & 15) + 8 * (y & 15);
          for (u64 node = MEM(U64, cell, 3104); node; node = MEM(U64, node, 8)) {
            const u64 e = MEM(U64, node, 32);
            if (e == self || e == missed) continue;
            const u64 other = maskRow(masks, e);
            if (other == clear) continue;
            if (!blocks(mask, other)) {
              clear = other;
              continue;
            }
            if (rotated) return retry;
            const v128 own = MEM(V128, e, 88);
            if (MEM(U16, e, 104) || own[0] == own[1] ||
                MEM(U64, MEM(U64, e, 0), 584) != @_ZNK6Entity7collideERK11BoundingBox) return retry;
            const i32x4 from = __builtin_shufflevector((i32x4)own, box, 0, 1, 4, 5);
            const i32x4 to = __builtin_shufflevector(box, (i32x4)own, 2, 3, 6, 7);
            if (!__builtin_wasm_any_true_v128((i8x16)(from > to))) return e;
            missed = e;
          }
        }
      }
    }
    return 0;
  }

  bool inMap() const {
    return box[0] <= box[2] && box[1] <= box[3] && box[0] >= -0x10000000 && box[1] >= -0x10000000 &&
           box[2] < 0x10000000 && box[3] < 0x10000000;
  }

  // Only an all-clear answer bypasses the game's transition and effective-tile logic.
  bool clearTerrain(u64 m) {
    if (!overlaps(mask, @_ZN4Tile26collisionLayersUsedByTilesE)) return true;
    const bool transitions = mask.flags & 2;
    if (!transitions) {
      const u64 settings = MEM(U64, MEM(U64, @global, 0), 232);
      const u64 layers = MEM(U64, @_ZN13PrototypeListI23CollisionLayerPrototypeE16indexToPrototypeE, 0);
      const u64 ghost = MEM(U64, layers + 8 * MEM(U16, settings, 8320), 0);
      if (MEM(U64, m + 8 * MEM(U16, ghost, 472), 0) & MEM(U64, ghost, 464)) return false;
    }
    const u64 p = chunk(box[0] >> 13, box[1] >> 13);
    if (!p || (box[0] >> 13) != (box[2] >> 13) || (box[1] >> 13) != (box[3] >> 13)) return false;
    u32 clear = ~0u;
    for (i32 x = box[0] >> 8; x <= box[2] >> 8; ++x) {
      for (i32 y = box[1] >> 8; y <= box[3] >> 8; ++y) {
        const u32 id = MEM(U16, p + 96 * (x & 31) + 3 * (y & 31), 32);
        if (id == clear) continue;
        if (!id) return false;
        const u64 table = MEM(U64, @_ZN13PrototypeListI13TilePrototypeE16indexToPrototypeE, 0);
        const u64 row = transitions ? @_ZN4Tile14collisionMasksE + 32 * id : MEM(U64, table + 8 * id, 0) + 464;
        if (overlaps(mask, row)) return false;
        clear = id;
      }
    }
    return true;
  }
};

// Keep the game's vertex rounding and restore the movement arguments for a possible fallback.
__attribute__((noinline)) i32x4 rotatedBounds(Ctx *c) {
  u32 bounds[5];
  u64 args[6];
  __builtin_memcpy(args, c->x, sizeof(args));
  c->x[0] = (__UINTPTR_TYPE__)bounds;
  c->x[1] = args[2];
  f_@_ZNK11BoundingBox7getAABBEv(c);
  __builtin_memcpy(c->x, args, sizeof(args));
  return (i32x4)MEM(V128, bounds, 0);
}

void move(Ctx *c, Fn *game, bool tiles) {
  if (__builtin_expect(border_on, 0)) return game(c);
  const u64 result = c->x[0], box = c->x[2], mask = c->x[3];
  const bool rotated = MEM(U16, box, 16);
  Query q(c->x[1], box, mask);
  if (!q.inMap() || MEM(U64, box, 0) == MEM(U64, box, 8)) return game(c);
  if (rotated) {
    if (q.mask.flags & 2) return game(c);
    q.box = rotatedBounds(c);
    if (!q.inMap()) return game(c);
  }
  if ((tiles || (q.mask.flags & 2)) && !q.clearTerrain(mask)) return game(c);
  const u64 e = q.entities(c->x[4], rotated);
  if (e == retry) return game(c);
  u32 info = 0;
  if (e) {
    const u64 force = MEM(U64, MEM(U64, e, 0), 536);
    if (force == @_ZNK15EntityWithOwner10getForceIDEv) info = MEM(U8, e, 144);
    else if (force == @_ZNK6Entity10getForceIDEv) info = 3;
    else return game(c);
    info = (info << 16) | MEM(U16, MEM(U64, e, 72), 456);
  }
  MEM(U32, result, 0) = e ? 3 : 0;
  MEM(U16, result, 4) = 0;
  MEM(U64, result, 8) = nowhere;
  MEM(U32, result, 16) = info;
  MEM(U64, result, 24) = e ? MEM(U64, e, 112) : 0;
  MEM(U64, result, 32) = e;
  MEM(U64, result, 40) = 0;
}

__attribute__((noinline)) void objects(Ctx *c, Fn *game, u64 self, u64 first, u64 second) {
  if (__builtin_expect(border_on, 0)) return game(c);
  if (MEM(U16, c->x[1], 16) || MEM(U64, first, 16) || MEM(U64, second, 16)) return game(c);
  Query q(c->x[0], c->x[1], c->x[2]);
  const u64 e = q.entities(self);
  if (e == retry) return game(c);
  c->x[0] = e;
}
}

extern "C" {
void wrap__ZNK7Surface7collideERK11BoundingBoxRK13CollisionMaskPK6Entity27ForPlayerControlledMovement(Ctx *c, Fn *game) {
  move(c, game, true);
}
void wrap__ZNK7Surface7collideERK11BoundingBoxRK13CollisionMaskPK6Entity9NamedBoolI22CheckTileCollisionsTagE(Ctx *c, Fn *game) {
  move(c, game, c->x[5] & 1);
}
void wrap__ZNK7Surface17collideWithEntityERK11BoundingBoxRK13CollisionMaskPK6EntityRKSt8functionIFbS8_EESD_(Ctx *c, Fn *game) {
  objects(c, game, c->x[3], c->x[4], c->x[5]);
}
void wrap__ZNK7Surface26collideWithEntityPredicateERK11BoundingBoxRK13CollisionMaskRKSt8functionIFbPK6EntityEESD_(Ctx *c, Fn *game) {
  objects(c, game, 0, c->x[3], c->x[4]);
}
void wrap__ZN7Surface22mutableCollideWithTileERK11BoundingBoxRK13CollisionMask27ForPlayerControlledMovement(Ctx *c, Fn *game) {
  if (__builtin_expect(border_on, 0)) return game(c);
  if (MEM(U16, c->x[1], 16)) return game(c);
  Query q(c->x[0], c->x[1], c->x[2]);
  if (!q.inMap() || (q.mask.flags & 2)) return game(c);
  u64 hit = 0, position = nowhere;
  if (overlaps(q.mask, @_ZN4Tile26collisionLayersUsedByTilesE)) {
    const i32x4 tiles = q.box >> 8;
    u32 clear = ~0u;
    for (i32 top = tiles[1]; top <= tiles[3] && !hit; top = (top | 31) + 1) {
      // Columns are contiguous. Only a strictly earlier row can beat a hit to the left.
      i32 stop = __builtin_elementwise_min(top | 31, tiles[3]) + 1;
      for (i32 x = tiles[0]; x <= tiles[2] && top < stop; ++x) {
        const u64 p = q.chunk(x >> 5, top >> 5);
        if (!p) return game(c); // the getter creates missing chunks
        u64 tile = p + 32 + 96 * (x & 31) + 3 * (top & 31);
        for (i32 y = top; y < stop; ++y) {
          const u32 id = MEM(U16, tile, 0);
          if (id != clear) {
            if (overlaps(q.mask, @_ZN4Tile14collisionMasksE + 32 * id)) {
              stop = y;
              hit = 0xffffffffull | ((u64)id << 32);
              position = (u32)x | ((u64)(u32)y << 32);
              break;
            }
            clear = id;
          }
          if (stop - y >= 6) {
            const u8x16 next = (u8x16)MEM(V128, tile, 2);
            const u16x8 ids = (u16x8)__builtin_shufflevector(next, next, 1,2, 4,5, 7,8, 10,11, 13,14, 1,2, 4,5, 7,8);
            if (!__builtin_wasm_any_true_v128((i8x16)(ids ^ (u16)id))) {
              y += 5;
              tile += 15;
            }
          }
          tile += 3;
        }
      }
    }
  }
  c->x[0] = hit;
  c->x[1] = position;
}
}
