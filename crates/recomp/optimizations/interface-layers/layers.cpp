#include "rt.h"

namespace {
// A non-tiled layer with edges asks only for clip, dimensions and scaled tinted images.
// The sprite's atlas is looked up through sprite+104 when rendering, not captured here.
struct Slice {
  u64 sprite, sizeAndBlend;
  v128 shift, scale, tint;
};

struct Inputs {
  v128 rect, margins, clip, bounds, color, modulation;
  u64 point, origin, scale;
  u32 opacity, layerOpacity;
  Slice images[9];
};
static_assert(sizeof(Inputs) == 128 + 9 * 64);

bool inputs(Inputs &key, Ctx *c, u64 layer, u64 graphics, u64 queue) {
  if (MEM(U8, queue, 43)) return false; // ghost tint also depends on time
  key.rect = MEM(V128, c->x[2], 0);
  key.margins = MEM(V128, layer, 104);
  key.clip = MEM(V128, graphics, 32);
  key.bounds = MEM(V128, graphics, 100);
  key.color = (v128)(u32x4){(u32)c->v[1][0], (u32)c->v[2][0], (u32)c->v[3][0], (u32)c->v[4][0]};
  key.modulation = MEM(V128, queue, 8);
  key.point = MEM(U64, c->x[3], 0);
  key.origin = MEM(U64, graphics, 48);
  key.scale = MEM(U64, @_ZN4agui3Gui5scaleE, 0);
  key.opacity = (u32)c->v[0][0];
  key.layerOpacity = MEM(U32, layer, 192);
  for (u32 i = 0; i < 9; ++i) {
    const u64 image = MEM(U64, layer + 8 * i, 120);
    if (!image) {
      key.images[i] = {};
      continue;
    }
    if (MEM(U64, image, 0) != @_ZTV8GuiImage + 16) return false;
    const u64 s = MEM(U64, image, 8);
    if (!s || MEM(I16, s, 22) <= 0 || MEM(I16, s, 24) <= 0 || !MEM(U64, s, 104) || MEM(U64, s, 128)) return false;
    key.images[i] = {s, MEM(U32, s, 22) | (u64)MEM(U8, s, 34) << 32,
                     MEM(V128, s, 40), MEM(V128, s, 56), MEM(V128, s, 71)};
  }
  return true;
}

struct Entry {
  Inputs key;
  u8 orders[9][96];
  u32 count;
};

struct Set {
  u32 busy, next;
  Entry ways[2];
  bool take() { return !__atomic_exchange_n(&busy, 1, __ATOMIC_ACQUIRE); }
  void release() { __atomic_store_n(&busy, 0, __ATOMIC_RELEASE); }
};
Set sets[128];

bool same(const Inputs &a, const Inputs &b) {
  if (a.origin != b.origin || a.point != b.point || a.rect[0] != b.rect[0]) return false;
  const V128 *x = (const V128 *)&a, *y = (const V128 *)&b;
  v128 diff = {};
  for (u32 i = 0; i < sizeof(Inputs) / 16; ++i) diff |= x[i] ^ y[i];
  return !(diff[0] | diff[1]);
}

// Use the same ImageDrawOrder pool slots and vector entries as addImageDrawOrder.
// Leave growth to the game. Nothing is written until the entire run fits.
bool replay(const Entry &entry, u64 list, u64 pool) {
  const u64 end = MEM(U64, list, 8), limit = MEM(U64, list, 16);
  const u64 used = MEM(U64, pool, 40), size = MEM(U64, pool, 24), block = MEM(U64, pool, 32);
  const u64 n = entry.count;
  if (end > limit || limit - end < 8 * n || used > size || size < n) return false;
  const u64 blocks = MEM(U64, pool, 0), count = (MEM(U64, pool, 8) - blocks) / 8;
  const u64 left = size - used;
  if (block >= count || (left < n && block + 1 == count)) return false;
  u64 order = MEM(U64, MEM(U64, blocks + 8 * block, 0), 0) + 104 * used;
  for (u32 i = 0; i < n; ++i, order += 104) {
    if (i == left) order = MEM(U64, MEM(U64, blocks + 8 * block, 8), 0);
    // The constructor leaves bytes 12..15 and 100..103 alone.
    __builtin_memcpy(M(order), entry.orders[i], 12);
    __builtin_memcpy(M(order) + 16, entry.orders[i] + 12, 84);
    MEM(U64, end + 8 * i, 0) = order;
  }
  if (left < n) MEM(U64, pool, 32) = block + 1;
  MEM(U64, pool, 40) = left < n ? n - left : used + n;
  MEM(U64, list, 8) = end + 8 * n;
  return true;
}
}

extern "C" void wrap__ZNK4agui15ElementImageSet5Layer4drawERKNS_10PaintEventERKNS_9RectangleERKNS_5PointEfNS_5ColorE(Ctx *c, Fn *game) {
  const u64 layer = c->x[0];
  if (MEM(U8, layer, 0) != 1 || MEM(U8, layer, 1) == 1 || !MEM(U64, layer, 184) ||
      !(MEM(U64, layer, 152) | MEM(U64, layer, 160) | MEM(U64, layer, 168) | MEM(U64, layer, 176))) return game(c);
  const u64 graphics = MEM(U64, c->x[1], 8);
  if (MEM(U64, graphics, 0) != @_ZTV11GuiGraphics + 16) return game(c);
  const u64 queue = MEM(U64, graphics, 88);
  Inputs key;
  if (!queue || !inputs(key, c, layer, graphics, queue)) return game(c);

  const u64 list = queue + 4360;
  const u64 hash = (layer + key.rect[0] + key.origin + key.point) ^ key.rect[1];
  Set &set = sets[(hash * 0x9e3779b97f4a7c15ull) >> 57];
  if (!set.take()) return game(c);
  for (u32 way = 0; way < 2; ++way) {
    const u32 i = way == 0 ? 1 - set.next : set.next;
    const Entry &entry = set.ways[i];
    if (entry.count && same(entry.key, key)) {
      const bool hit = replay(entry, list, MEM(U64, queue, 4808) + 192);
      set.next = 1 - i;
      set.release();
      if (hit) return;
      return game(c);
    }
  }
  set.release();

  // Growth can move the vector. Keep its length, never its storage, across a call.
  const u64 before = MEM(U64, list, 8) - MEM(U64, list, 0), sp = c->sp, lr = c->x[30];
  game(c);
  if (c->sp != sp || c->x[30] != lr) return;
  const u64 first = MEM(U64, list, 0) + before, end = MEM(U64, list, 8);
  if (end <= first || end - first > 9 * 8 || !set.take()) return;
  Entry &entry = set.ways[set.next];
  set.next ^= 1;
  entry.key = key;
  entry.count = (end - first) / 8;
  for (u32 i = 0; i < entry.count; ++i) {
    const u64 order = MEM(U64, first + 8 * i, 0);
    __builtin_memcpy(entry.orders[i], M(order), 12);
    __builtin_memcpy(entry.orders[i] + 12, M(order) + 16, 84);
  }
  set.release();
}
