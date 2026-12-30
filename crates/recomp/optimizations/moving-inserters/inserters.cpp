#include "rt.h"

namespace {
f64 wave(f64 phase) {
  const f64 x = __builtin_fabs(__builtin_fabs(phase) - 0.5) - 0.25;
  const f64 s = x * x, t = s * s;
  const f64 a = t * (s * -76.56887678023256 + 81.60201529595571);
  const f64 b = s * -41.34167506665737 + 6.283185269630412;
  return x * (t * t * 39.65735524898863 + (b + a));
}

bool apart(u32 origin, f64 pickup, f64 hand) {
  const u32 to = origin + (u32)TRUNC(s, 32, f64, pickup * 256.0);
  const i32 at = (i32)(origin + (u32)TRUNC(s, 32, f64, hand * 256.0));
  return (i32)(to - 0x99) > at || (i32)(to + 0x99) < at;
}

bool travel(u64 i, u64 source, u32 flags, bool pickup) {
  const u32 angle = MEM(U32, i, 584);
  const f64 reach = MEM(F64, i, 592);
  if (pickup) {
    const f64 phase = (f32)angle * 0x1p-32f;
    if (!apart(MEM(U32, i, 80), MEM(F64, i, 656), reach * wave(phase - 0.25)) &&
        !apart(MEM(U32, i, 84), MEM(F64, i, 664), reach * -wave(phase))) return false;
  }

  const u64 goal = i + (pickup ? 688 : 672);
  const u32 target = MEM(U32, goal, 8), rate = MEM(U32, i, 576), gap = target - angle;
  if (!rate || rate >= 0x80000000u) return false;
  const bool back = gap > 0x80000000u || (gap == 0x80000000u && !(flags & 0x400));
  const u32 distance = back ? -gap : gap, turn = distance < rate ? distance : rate;
  const f64 end = MEM(F64, goal, 0), limit = MEM(F64, i, 568);
  if (!distance && end == reach) return false;
  const f64 delta = end - reach, lower = delta > -limit ? delta : -limit;
  const f64 step = lower < limit ? lower : limit, length = reach + step;
  // moveHandTo snaps the last fraction of a step to the target.
  if (!fused64(length) || (distance - turn < rate && !(__builtin_fabs(end - length) >= limit))) return false;
  const f64 energy = MEM(F64, source, 32);
  const f64 cost = __builtin_fabs(step) * MEM(F64, i, 552) + MEM(F64, i, 560) * ((f64)turn * 0x1p-32);
  const f64 left = energy - cost;
  if (!(energy >= 1e-5 && left >= 0) || !fused64(left)) return false;

  const u32 next = back ? angle - turn : angle + turn;
  f32 bend = 0;
  if (turn) {
    const f32 d = __builtin_fabsf((f32)target * 0x1p-32f - (f32)next * 0x1p-32f);
    const f32 offset = (d < 1 - d ? d : 1 - d) - 0.25f;
    bend = __builtin_bit_cast(f32, MEM(U32, i, 588)) + (f32)turn * 0x1p-32f * 20 * offset;
    if (!fused32(bend)) return false;
  }

  if (!pickup) {
    MEM(U8, i, 441) = 0;
    MEM(U64, i, 444) = 0xffffffffu;
    flags &= 0xff73;
  }
  MEM(U16, i, 452) = back ? flags & ~0x400u : flags | 0x400;
  MEM(F64, source, 32) = left;
  MEM(F64, i, 592) = length;
  if (turn) {
    MEM(U32, i, 584) = next;
    MEM(U32, i, 588) = __builtin_bit_cast(u32, bend > 0 ? (bend < 0.75f ? bend : 0.75f) : 0);
  }
  return true;
}

struct Lab {
  u64 entity, inputs, stacks;
  u32 count;

  bool hasEmptySlot() const {
    for (u32 k = count; k; --k)
      if (!MEM(U16, stacks + 24 * (k - 1), 4)) return true;
    return false;
  }

  bool refuses(u64 item) const {
    const u32 id = MEM(U16, item, 12);
    if (!id || MEM(U64, item, 16)) return false;
    for (u32 k = 0; k < count; ++k) {
      if (MEM(U16, inputs + 16 * k, 0) != id) continue;
      const u64 slot = stacks + 24 * k;
      if (!MEM(U16, slot, 4)) return false;
      if (MEM(U16, slot, 4) != id || MEM(U8, slot, 6) != MEM(U8, item, 14)) return true;
      const u64 types = MEM(U64, @_ZN13PrototypeListI13ItemPrototypeE16indexToPrototypeE, 0);
      const u32 amount = MEM(U32, slot, 0);
      if (MEM(U8, MEM(U64, types + 8 * id, 0), 1024) & 0x80) return amount != 0;
      const u64 research = MEM(U64, entity, 224);
      const u32 base = MEM(U32, entity, 256);
      if (research) {
        const u64 end = MEM(U64, research, 536);
        for (u64 p = MEM(U64, research, 528); p != end; p += 24)
          if (MEM(U16, p, 0) == id) return amount >= base * MEM(U16, p, 16);
      }
      return amount >= base;
    }
    return false;
  }
};

bool missed(const Lab &lab, u64 connector, u64 line, u32 held) {
  const u32 n = MEM(U32, line, 96);
  if (!n) return true;
  if (MEM(U64, connector, 8) == ~0ull) return false;
  const i32 begin = MEM(I32, connector, 24), end = MEM(I32, connector, 28);
  u32 pos = MEM(U32, line, 56);
  if ((i32)pos >= end) return true;
  const u64 items = MEM(U64, line, 80);
  const u32 capacity = MEM(U32, line, 88);
  u32 index = MEM(U32, line, 92);
  if (!items || n > capacity || index >= capacity || n > ~index) return false;
  for (u32 k = 0; k < n && (i32)pos < end; ++k) {
    const u64 item = items + (u64)index * 32;
    if ((i32)pos >= begin) {
      if (held) {
        if (MEM(U64, item, 16) || (MEM(U32, item, 12) & 0xffffffu) == held) return false;
      } else if (!lab.refuses(item)) return false;
    }
    const u32 next = pos + MEM(U32, item, 0);
    if ((i32)next < (i32)pos) return false;
    pos = next;
    if (++index == capacity) index = 0;
  }
  return true;
}

bool waiting(u64 i, u64 source, u64 target, u64 belt, u32 flags) {
  if ((flags & 0xc118) != 0x10 || MEM(U32, i, 444) != 0xffffffffu ||
      MEM(U32, i, 584) != MEM(U32, i, 696) || MEM(F64, i, 592) != MEM(F64, i, 688) ||
      !(MEM(F64, source, 32) >= 1e-5)) return false;
  const u64 t = MEM(U64, target, 0), b = MEM(U64, belt, 0);
  const u64 full = MEM(U64, t, 384);
  const u32 held = MEM(U16, i, 340) ? MEM(U32, i, 340) & 0xffffffu : 0;
  if (held && (border_on || !MEM(U32, i, 336) || MEM(U8, MEM(U64, i, 72), 1847) || MEM(U64, i, 344))) return false;
  Lab lab{};
  if (full == @_ZNK3Lab18isFullForInsertersEv) {
    if (MEM(U64, t, 392) != @_ZNK3Lab9canInsertE13CanInsertData ||
        MEM(U64, t, 192) != @_ZNK6Entity21canInputInserterSleepEv ||
        MEM(U64, t, 4472) != @_ZN6Entity26asTransportBeltConnectableEv ||
        MEM(U64, t, 200) != @_ZN3Lab21getWakeUpListForInputEv ||
        MEM(U64, MEM(U64, MEM(U64, target, 416), 0), 168) != @_ZNK12EnergySource18isFullForInsertersEv)
      return false;
    const u64 proto = MEM(U64, target, 72), inputs = MEM(U64, proto, 2080);
    lab = {target, inputs, MEM(U64, target, 296), (u16)((MEM(U64, proto, 2088) - inputs) >> 4)};
    if (!lab.hasEmptySlot()) return false;
  } else if (held && full == @_ZNK15ContainerEntity18isFullForInsertersEv) {
    const u64 inventory = MEM(U64, target, 232);
    if (MEM(U64, MEM(U64, inventory, 0), 296) != @_ZNK16InventoryWithBar6getBarEv ||
        MEM(U16, inventory, 20) >= MEM(U16, inventory, 36)) return false;
  } else if (!held || full != @_ZNK6Entity18isFullForInsertersEv) return false;
  if (MEM(U64, b, 4840) != @_ZNK24TransportBeltConnectable27getPickupOrderSpecificationERK12TilePosition17TransportLineSide) return false;
  const u64 get = MEM(U64, b, 4952);
  if (get != @_ZN24TransportBeltConnectable16getTransportLineEh && get != @_ZN15UndergroundBelt16getTransportLineEh)
    return false;

  const bool reverse = MEM(U8, i, 440);
  const u64 first = belt + (reverse ? 256 : 216), second = belt + (reverse ? 216 : 256);
  const u64 line1 = MEM(U64, first, 16), line2 = MEM(U64, second, 16);
  if (!line1 || !line2) return false;
  if (!held && MEM(U64, line1, 24) == line1 + 24 && MEM(U64, line2, 24) == line2 + 24) return false;
  const u64 tick = MEM(U64, MEM(U64, i, 120), 400);
  if (held && MEM(U64, i, 544) + 20 < tick) return false;
  if (!missed(lab, first, line1, held) || !missed(lab, second, line2, held)) return false;
  if (MEM(U32, line1, 96)) MEM(U64, first, 8) = tick;
  if (MEM(U32, line2, 96)) MEM(U64, second, 8) = tick;
  return true;
}

bool blocked(u64 line, u32 at) {
  const u32 length = MEM(U32, line, 76), back = MEM(U32, line, 60);
  const u32 count = MEM(U32, line, 96);
  u32 pos = MEM(U32, line, 56);
  if (length > 0x7fffffff || at >= length || back > length - at || pos > at || !count) return false;
  if (length - back == at) return true;
  const u64 items = MEM(U64, line, 80);
  const u32 capacity = MEM(U32, line, 88);
  u32 index = MEM(U32, line, 92);
  if (count < 2 || count > capacity || index >= capacity || count > ~index || at > 0x7fffffbf) return false;
  const u64 span_ = (u64)capacity * 32 - 1, last_ = items + span_, pages_ = __builtin_wasm_memory_size(0);
  if (!(CAN_READ)) return false;
  for (u32 k = 1; k < count; ++k) {
    const u32 gap = MEM(U32, items + (u64)index * 32, 0);
    if (pos == at) return true;
    // Within one slot the game shifts the drop to pos + 64. A packed pair blocks it there too.
    if (at - pos < 64) return gap <= 64;
    if (gap > at - pos) return false;
    pos += gap;
    if (++index == capacity) index = 0;
  }
  return true;
}

bool stopped(u64 i, u64 source, u64 belt, u32 flags) {
  if (border_on || MEM(U32, i, 584) != MEM(U32, i, 680) || MEM(F64, i, 592) != MEM(F64, i, 672) ||
      !(MEM(F64, source, 32) >= 1e-5)) return false;
  const u64 b = MEM(U64, belt, 0);
  if (MEM(U64, b, 4472) != @_ZN24TransportBeltConnectable26asTransportBeltConnectableEv ||
      MEM(U64, b, 4832) != @_ZN13TransportBelt29getItemInsertionSpecificationERK11MapPosition9NamedBoolI12MirroringTagE ||
      MEM(U8, belt, 298)) return false;
  u32 side = MEM(U32, i, 80) + (u32)TRUNC(s, 32, f64, MEM(F64, i, 640) * 256.0) - MEM(U32, belt, 80);
  u32 along = MEM(U32, i, 84) + (u32)TRUNC(s, 32, f64, MEM(F64, i, 648) * 256.0) - MEM(U32, belt, 84);
  const u32 direction = MEM(U8, belt, 296);
  if (direction & 3) return false;
  if (direction & 4) {
    const u32 x = side;
    side = along;
    along = -x;
  }
  if (direction & 8) { side = -side; along = -along; }
  const u64 c = belt + (((flags & 0x2000) ? (i32)side <= 0 : (i32)side < 0) ? 216 : 256);
  const u32 begin = MEM(U32, c, 24), at = begin + 128 + along;
  if ((i32)at < (i32)begin || (i32)at >= MEM(I32, c, 28) || MEM(U64, c, 8) == ~0ull) return false;
  const u64 line = MEM(U64, c, 16);
  if (!line || MEM(U64, line, 24) == line + 24 || !blocked(line, at)) return false;
  MEM(U8, i, 441) = 0;
  MEM(U16, i, 452) = flags & 0xff73;
  MEM(U64, i, 444) = 0xffffffffu;
  MEM(U64, c, 8) = MEM(U64, MEM(U64, i, 120), 400);
  return true;
}
}

extern "C" void wrap__ZN8Inserter6updateEv(Ctx *c, Fn *game) {
  const u64 i = c->x[0], target = MEM(U64, i, 464);
  const u32 flags = MEM(U16, i, 452);
  if (!target || (flags & 0x40)) return game(c);
  const u64 source = MEM(U64, i, 600);
  if (MEM(U8, source, 16) != 1) return game(c);
  const bool pickup = (flags & 4) && MEM(U32, i, 336) < MEM(U8, i, 538);
  if (pickup) {
    const u64 belt = MEM(U64, i, 408);
    if (!belt || MEM(U64, i, 608)) return game(c);
    if (flags & 0x80) {
      if (!waiting(i, source, target, belt, flags)) game(c);
      return;
    }
  }
  if (!travel(i, source, flags, pickup) && (pickup || !stopped(i, source, target, flags))) game(c);
}
