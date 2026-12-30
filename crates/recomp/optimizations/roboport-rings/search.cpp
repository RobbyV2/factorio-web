#include "rt.h"

extern "C" void f_@_ZNK12LogisticCell10canStationE17IDWithCountSimpleI13IDWithQualityI2IDI13ItemPrototypetEEjE(Ctx *);

namespace {
struct Spiral {
  struct { u8 x, y; } at[81] = {{4, 4}};
  constexpr Spiral() {
    u32 n = 1;
    for (u8 r = 1; r <= 4; ++r) {
      const u8 lo = 4 - r, hi = 4 + r;
      for (u8 x = lo; x < hi; ++x) at[n++] = {x, lo};
      for (u8 y = lo; y < hi; ++y) at[n++] = {hi, y};
      for (u8 x = hi; x > lo; --x) at[n++] = {x, hi};
      for (u8 y = hi; y > lo; --y) at[n++] = {lo, y};
    }
  }
};
constexpr Spiral spiral;

bool hasChargingSpots(u64 node, u64 port) {
  const u64 type = MEM(U64, node, 80);
  if (MEM(U32, type, 64) || MEM(U64, type, 40) != MEM(U64, type, 48)) return true;
  const u32 quality = MEM(U8, port, 145);
  if (!quality || MEM(U8, type, 68) != 1) return false;
  const u64 list = MEM(U64, @_ZN13PrototypeListI16QualityPrototypeE16indexToPrototypeE, 0);
  return MEM(U32, MEM(U64, list + 8 * quality, 0), 1076);
}
}

extern "C" void wrap__ZN23LogisticCellSearchLogic14findCellNearbyEP15LogisticNetworkRK11MapPosition17IDWithCountSimpleI13IDWithQualityI2IDI13ItemPrototypetEEjE8OptionalIS2_18OptionalEmptyValueIS2_EE(Ctx *c, Fn *game) {
  const u64 directions = @_ZN14CircleIteratorI11MapPositionE10directionsE;
  if ((u32)c->x[3] != 0x7fffffffu || MEM(U64, directions, 0) != 1 || MEM(U64, directions, 8) != (1ull << 32) ||
      MEM(U64, directions, 16) != 0xffffffffu || MEM(U64, directions, 24) != 0xffffffff00000000ull) return game(c);

  const u64 network = c->x[0], robot = c->x[1], item = c->x[2];
  const u32 rx = MEM(U32, robot, 0), ry = MEM(U32, robot, 4);
  const i32 left = MEM(I32, network, 240), right = MEM(I32, network, 244);
  const u64 grid = MEM(U64, network, 232);
  if (!grid || left >= right) return game(c);

  // Only the offsets survive a search. Even the next robot can see a different network.
  struct Column { u64 heads; u32 first, count; } columns[9];
  static constexpr u8 order[] = {4, 3, 5, 2, 6, 1, 7, 0, 8};
  const i32 x0 = ((i32)rx >> 13) - 4, y0 = ((i32)ry >> 13) - 4;
  u64 best = 0;
  f64 limit = 0x1p32;
  u32 queue = ~0u, loaded = 0, next = 0;
  for (u32 side = 3; side <= 9 && queue >= 16; side += 2) {
    while (loaded < side) {
      const u32 x = order[loaded++];
      const i32 index = x0 + (i32)x;
      if (index < left || index >= right) {
        columns[x] = {};
        continue;
      }
      const u64 col = grid + 16ull * ((u32)index - (u32)left);
      const u64 heads = MEM(U64, col, 0);
      const i32 first = MEM(I32, col, 8), last = MEM(I32, col, 12);
      columns[x] = {heads, (u32)first - (u32)y0, heads && first < last ? (u32)last - (u32)first : 0};
    }
    while (next < side * side) {
      const auto pos = spiral.at[next++];
      const Column col = columns[pos.x];
      const u32 row = pos.y - col.first;
      if (row >= col.count) continue;
      const u64 head = col.heads + 16ull * row;
      for (u64 node = MEM(U64, head, 0); node != head; node = MEM(U64, node, 0)) {
        u32 waiting = MEM(U32, node, 104) + MEM(U32, node, 136) + MEM(U32, node, 192);
        const u64 pads = MEM(U64, node, 112), end = MEM(U64, node, 120);
        // All pads free is a lower bound. The first port wins ties.
        const i64 least = (i32)waiting - (i64)((end - pads) >> 4);
        if (least >= limit) continue;
        const u64 port = MEM(U64, node, 72);
        const f64 dx = (i32)(MEM(U32, port, 80) - rx), dy = (i32)(MEM(U32, port, 84) - ry);
        const f64 distance = __builtin_elementwise_sqrt(dx * dx + dy * dy) / 1024.0;
        if (distance + least >= limit || !hasChargingSpots(node, port)) continue;

        if (end == pads + 64) {
          waiting -= !MEM(U64, pads, 0) + !MEM(U64, pads, 16) + !MEM(U64, pads, 32) + !MEM(U64, pads, 48);
        } else {
          for (u64 p = pads; p != end; p += 16) waiting -= !MEM(U64, p, 0);
        }
        if ((i32)waiting < 0) waiting = 0;
        const f64 score = distance + waiting;
        if (score >= limit) continue;
        if ((u16)item) {
          c->x[0] = node - 32;
          c->x[1] = item;
          f_@_ZNK12LogisticCell10canStationE17IDWithCountSimpleI13IDWithQualityI2IDI13ItemPrototypetEEjE(c);
          if (!(c->x[0] & 1)) continue;
        }
        best = node - 32;
        limit = score;
        queue = waiting;
      }
    }
  }
  c->x[0] = best;
}
