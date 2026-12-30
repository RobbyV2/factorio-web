#include "rt.h"

extern "C" {
Fn push __asm__("f_@_ZN14CircularBufferIfE12emplace_backIJfEEERfDpOT_");
Fn items __asm__("f_@_ZN7FlatMapI13IDWithQualityI2IDI13ItemPrototypetEEN14FlowStatisticsIS4_mvE9Precision22ElementUsageStatisticsESt4lessIvEE25private_emplace_hint_implIRKS4_JRjEEESt4pairIN9__gnu_cxx17__normal_iteratorIP4PairIS4_S8_ESt6vectorISK_SaISK_EEEEbESP_OT_DpOT0_");
Fn entities __asm__("f_@_ZN7FlatMapI13IDWithQualityI2IDI15EntityPrototypetEEN14FlowStatisticsIS4_mvE9Precision22ElementUsageStatisticsESt4lessIvEE25private_emplace_hint_implIRKS4_JRjEEESt4pairIN9__gnu_cxx17__normal_iteratorIP4PairIS4_S8_ESt6vectorISK_SaISK_EEEEbESP_OT_DpOT0_");
Fn fluids __asm__("f_@_ZN7FlatMapI2IDI14FluidPrototypetEN14FlowStatisticsIS2_dvE9Precision22ElementUsageStatisticsESt4lessIvEE25private_emplace_hint_implIRKS2_JRjEEESt4pairIN9__gnu_cxx17__normal_iteratorIP4PairIS2_S6_ESt6vectorISI_SaISI_EEEEbESN_OT_DpOT0_");
Fn pollution __asm__("f_@_ZN7FlatMapI2IDI15EntityPrototypetEN14FlowStatisticsIS2_dvE9Precision22ElementUsageStatisticsESt4lessIvEE25private_emplace_hint_implIRKS2_JRjEEESt4pairIN9__gnu_cxx17__normal_iteratorIP4PairIS2_S6_ESt6vectorISI_SaISI_EEEEbESN_OT_DpOT0_");
Fn electricity __asm__("f_@_ZN7FlatMapI13IDWithQualityI2IDI15EntityPrototypetEEN14FlowStatisticsIS4_d14ElectricityTagE9Precision22ElementUsageStatisticsESt4lessIvEE25private_emplace_hint_implIRKS4_JRjEEESt4pairIN9__gnu_cxx17__normal_iteratorIP4PairIS4_S9_ESt6vectorISL_SaISL_EEEEbESQ_OT_DpOT0_");
}

namespace {
// The eight windows usually have the same keys in the same order. Only an index survives a call.
constexpr u32 SLOTS = 2048;
thread_local u16 positions[SLOTS];

template <bool quality>
bool credit(Ctx *c, Fn *find, u64 map, u64 list, u64 flow, u64 end, u32 period) {
  if (flow == end) return true;
  constexpr u32 mask = quality ? 0xffffff : 0xffff;
  u64 begin = MEM(U64, map, 0), stop = MEM(U64, map, 8), hint = begin;
  for (; flow != end; flow += 16) {
    const f64 amount = MEM(F64, flow, 8);
    if (amount == 0) continue;
    const u32 key = MEM(U32, flow, 0) & mask;
    u16 &position = positions[(flow >> 4) % SLOTS];
    u64 entry = begin + 64 * position;
    if (__builtin_expect(entry >= stop || (MEM(U32, entry, 0) & mask) != key, 0)) {
      const u64 ret = c->x[30];
      c->x[0] = map;
      c->x[1] = hint;
      c->x[2] = quality ? flow : key;
      c->x[3] = period;
      find(c);
      if (c->x[30] != ret) return false;
      entry = c->x[0];
      begin = MEM(U64, map, 0);
      stop = MEM(U64, map, 8);
      position = (entry - begin) / 64;
    }
    hint = entry;
    MEM(F64, entry, 48) = fadd64(MEM(F64, entry, 48), fcvt64(fcvt32(amount)));
    const u64 link = entry + 8;
    if (MEM(U64, link, 0) == link) {
      const u64 last = MEM(U64, list, 8);
      MEM(U64, link, 0) = list;
      MEM(U64, link, 8) = last;
      MEM(U64, last, 0) = link;
      MEM(U64, list, 8) = link;
    }
  }
  return true;
}

__attribute__((noinline)) bool grow(Ctx *c, u64 ring, f32 value) {
  const u64 ret = c->x[30];
  c->x[0] = ring;
  c->x[1] = (u64)(__UINTPTR_TYPE__)&value;
  push(c);
  return c->x[30] == ret;
}

void sample(Ctx *c, u64 window) {
  for (u64 list = window + 80; list != window + 128; list += 16) {
    for (u64 link = MEM(U64, list, 0), next; link != list; link = next) {
      next = MEM(U64, link, 0);
      const u64 bits = MEM(U64, link, 40);
      const f64 total = __builtin_bit_cast(f64, bits);
      const u32 size = MEM(U32, link, 32), limit = MEM(U32, link, 36);
      if (total == 0) {
        if (!size || ++MEM(U32, link, 48) > limit) {
          const u64 last = MEM(U64, link, 8);
          MEM(U64, next, 8) = last;
          MEM(U64, last, 0) = next;
          MEM(U64, link, 0) = MEM(U64, link, 8) = link;
          continue;
        }
      } else if (MEM(U32, link, 48)) {
        MEM(U32, link, 48) = 0;
      }
      const u32 capacity = MEM(U32, link, 24);
      const u32 used = size - (size == limit);
      const f32 value = fcvt32(total);
      if (!limit || used == capacity) {
        if (!grow(c, link + 16, value)) return;
      } else {
        u32 head = MEM(U32, link, 28);
        if (size == limit) {
          head = !used || head + 1 == capacity ? 0 : head + 1;
          MEM(U32, link, 28) = head;
        } else {
          MEM(U32, link, 32) = size + 1;
        }
        u32 slot = head + used;
        if (slot >= capacity) slot -= capacity;
        MEM(U32, MEM(U64, link, 16) + (u64)slot * 4, 0) = __builtin_bit_cast(u32, value);
      }
      if (bits) MEM(U64, link, 40) = 0; // including -0
    }
  }
}

template <bool quality>
void advance(Ctx *c, Fn *find) {
  const u64 window = c->x[0], tick = c->x[1], out = c->x[4];
  const u32 period = MEM(U32, window, 0);
  if (!credit<quality>(c, find, window + 8, window + 80, c->x[2], c->x[3], period)) return;
  if (!credit<quality>(c, find, window + 32, window + 96, MEM(U64, out, 0), MEM(U64, out, 8), period)) return;
  if ((period ? tick % period : tick) == 0) sample(c, window);
}
}

extern "C" {
void hook__ZN14FlowStatisticsI13IDWithQualityI2IDI13ItemPrototypetEEmvE9Precision10onNextTickE7MapTickRK7FlatMapIS4_dSt4lessIvEESD_(Ctx *c) { advance<true>(c, items); }
void hook__ZN14FlowStatisticsI13IDWithQualityI2IDI15EntityPrototypetEEmvE9Precision10onNextTickE7MapTickRK7FlatMapIS4_dSt4lessIvEESD_(Ctx *c) { advance<true>(c, entities); }
void hook__ZN14FlowStatisticsI2IDI14FluidPrototypetEdvE9Precision10onNextTickE7MapTickRK7FlatMapIS2_dSt4lessIvEESB_(Ctx *c) { advance<false>(c, fluids); }
void hook__ZN14FlowStatisticsI2IDI15EntityPrototypetEdvE9Precision10onNextTickE7MapTickRK7FlatMapIS2_dSt4lessIvEESB_(Ctx *c) { advance<false>(c, pollution); }
void hook__ZN14FlowStatisticsI13IDWithQualityI2IDI15EntityPrototypetEEd14ElectricityTagE9Precision10onNextTickE7MapTickRK7FlatMapIS4_dSt4lessIvEESE_(Ctx *c) { advance<true>(c, electricity); }
}
