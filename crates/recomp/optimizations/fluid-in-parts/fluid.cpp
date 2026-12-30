// The game updates all fluid boxes on one worker. A box moves fluid between buffers it touches only, so boxes that share
// no buffer, directly or through others, can go to different workers. The plan holds such parts of the list from an
// earlier tick. Workers compare every box with it first, then move fluid in the checked link order.
#include "rt.h"

extern "C" {
void *malloc(__SIZE_TYPE__);
void free(void *);
}
extern "C" void f_@_ZNSt6chrono3_V212system_clock3nowEv(Ctx *);

namespace {
// All parts together take the workers longer than one update does, so where there are few workers one of them does it.
constexpr u32 PARTS = 16, WORKERS = 8;
constexpr u64 FEW = 1024, SKIPPED = ~0ull;

u64 at(const void *p) { return (u64)(__UINTPTR_TYPE__)p; }
u64 first(u64 manager) { return MEM(U64, manager, 32); }
u64 count(u64 manager) { return (MEM(U64, manager, 40) - first(manager)) / 8; }
// where the game adds up the time of its fluid updates
u64 &spent() { return MEM(U64, MEM(U64, MEM(U64, @global, 0), 464), 152); }

// The head is a FluidFlowManager as far as the game's update looks at one: its time, whether a worker has it, its list.
struct alignas(64) Part {
  u64 unused, elapsed, began, taken, begin, end, *words, *stop;
};
struct Plan {
  u64 manager, list, count, *memory;
  Part part[PARTS];
  bool fits(u64 m) const { return manager == m && list == first(m) && count == ::count(m); }
};

// As the game's update reads it
struct Box {
  u64 address;
  u64 own() const { u64 s = MEM(U64, address, 168); return s ? s + 24 : address + 8; }
  bool skipped() const { return MEM(U8, address, 160) & 8; }
  bool changed() const { return MEM(U8, address, 144) == 1; }
  u64 outs() const { return MEM(U64, address, 88) - MEM(U64, address, 80); }
  u64 ins() const { return MEM(U64, address, 136) - MEM(U64, address, 128); }
  u64 link(u64 k) const { return k < outs() ? MEM(U64, MEM(U64, address, 80) + k, 0) : MEM(U64, MEM(U64, address, 128) + k - outs(), 0); }
};

// Whether the boxes of a part still stand where they did in the list and touch the same buffers. In words, a box has its
// place in the list, its own buffer and the bytes of its outgoing and incoming links, then the links; a skipped box has
// its place and SKIPPED.
bool holds(const Part &part, u64 list) {
  const u64 *word = part.words;
  for (u64 at = part.begin; at != part.end; at += 8) {
    const Box box{MEM(U64, at, 0)};
    const u64 place = *word++, own = *word++;
    if (MEM(U64, list + 8 * place, 0) != box.address || box.skipped() != (own == SKIPPED)) return false;
    if (own == SKIPPED) continue;
    const u64 outs = (u32)*word, ins = *word++ >> 32;
    if (box.changed() || box.own() != own || box.outs() != outs || box.ins() != ins) return false;
    for (u64 link = MEM(U64, box.address, 80), end = link + outs; link != end; link += 8) if (MEM(U64, link, 0) != *word++) return false;
    for (u64 link = MEM(U64, box.address, 128), end = link + ins; link != end; link += 8) if (MEM(U64, link, 0) != *word++) return false;
  }
  return true;
}

// Makes the plan a slice of the list at a time, so that no tick gets much longer. It runs behind the game's own update
// on the same worker, when nobody writes a box.
struct Maker {
  static constexpr u32 SLICE = 512;
  static constexpr u64 LINKS = 8 * 64;
  struct Slot { u64 buffer; u32 part, occupied; };
  Plan target;
  void *memory;
  Slot *seen;                // a hash table of 1 << bits
  u32 *up, *size, *place;    // for each box: another one of its group, its words, its part
  u32 next, bits, used;
  u64 words;
  bool dealt;

  u32 root(u32 i) {
    while (up[i] != i) i = up[i] = up[up[i]];
    return i;
  }
  Slot &slot(u64 buffer) {
    u32 h = buffer * 0x9e3779b97f4a7c15 >> (64 - bits);
    while (seen[h].buffer && seen[h].buffer != buffer) h = (h + 1) & ((1u << bits) - 1);
    return seen[h];
  }
  // Until the parts are dealt, a slot names a box that touches the buffer.
  bool touch(u64 buffer, u32 i) {
    if (!buffer || (buffer & 7) || buffer > (__UINTPTR_TYPE__)-1 - 39ull) return false;
    Slot &s = slot(buffer);
    if (!s.buffer) {
      // Mark all five words. Hash collisions only trigger an exact check.
      const u32 last = (1u << bits) - 1, h = (buffer >> 8) & last;
      const u64 mask = 31ull << ((buffer >> 3) & 31);
      u32 &lo = seen[h].occupied, &hi = seen[(h + 1) & last].occupied;
      if ((lo & (u32)mask) || (hi & (mask >> 32)))
        for (u64 k = 8; k < 40; k += 8)
          if (slot(buffer - k).buffer || slot(buffer + k).buffer) return false;
      lo |= (u32)mask, hi |= mask >> 32;
      s.buffer = buffer, s.part = i, used++;
      return true;
    }
    u32 a = root(s.part), b = root(i);
    up[a < b ? b : a] = a < b ? a : b;
    return true;
  }
  void drop() {
    free(memory), free(target.memory);
    memory = nullptr, target.memory = nullptr, target.manager = 0;
  }
  bool start(u64 m) {
    drop();
    const u64 n = count(m);
    if (n < FEW || n > ~0u / (3 + 2 * LINKS / 8)) return false;
    bits = 64 - __builtin_clzll(n * 4 | 1);
    const u64 table = sizeof(Slot) << bits;
    if (table + 12 * n > (__SIZE_TYPE__)-1) return false;
    if (!(memory = malloc(table + 12 * n))) return false;
    seen = (Slot *)memory, up = (u32 *)((u8 *)memory + table), size = up + n, place = size + n;
    __builtin_memset(memory, 0, table);
    target.manager = m, target.list = first(m), target.count = n, next = used = 0, words = 0, dealt = false;
    return true;
  }
  // Deals the groups out, large ones first, to the part with the least work, and gives each part its place in memory.
  bool deal() {
    for (u32 i = 0; i < target.count; i++) {
      up[i] = root(i);
      if (up[i] != i) size[up[i]] += size[i];
    }
    // Prepend in reverse to keep the first-box order within each size class.
    u32 head[32] = {};
    for (u32 i = target.count; i--;) if (up[i] == i) {
      u32 &first = head[__builtin_clz(size[i])];
      place[i] = first, first = i + 1;
    }
    u64 load[PARTS] = {}, boxes[PARTS] = {};
    for (u32 first : head)
      while (first) {
        const u32 i = first - 1;
        first = place[i];
        u32 best = 0;
        for (u32 p = 1; p < PARTS; p++) if (load[p] < load[best]) best = p;
        load[best] += size[i], place[i] = best;
      }
    for (u32 i = 0; i < target.count; i++) boxes[place[i] = place[up[i]]]++;
    for (u32 h = 0; h < 1u << bits; h++) if (seen[h].buffer) seen[h].part = place[seen[h].part];
    const u64 bytes = 8 * (target.count + words);
    if (bytes > (__SIZE_TYPE__)-1 || !(target.memory = (u64 *)malloc(bytes))) return false;
    u64 *box = target.memory, *word = box + target.count;
    for (u32 p = 0; p < PARTS; p++) {
      Part &part = target.part[p];
      part.begin = part.end = at(box), part.words = part.stop = word;
      box += boxes[p], word += load[p];
    }
    next = 0, dealt = true;
    return true;
  }
  // The words of the parts lie one after the other.
  const u64 *limit(u32 p) const { return p + 1 < PARTS ? target.part[p + 1].words : target.memory + target.count + words; }

  // Looks at the next box: finds its group, or writes it down and checks that its part alone touches its buffers.
  bool look() {
    const Box box{MEM(U64, target.list + 8 * (u64)next, 0)};
    const bool skipped = box.skipped();
    const u64 bytes = skipped ? 0 : box.outs() + box.ins();
    if (!skipped && (box.changed() || ((box.outs() | box.ins()) & 7) || box.outs() > LINKS || box.ins() > LINKS)) return false;
    const u32 need = skipped ? 2 : 3 + bytes / 8;
    if (!dealt) {
      up[next] = next, size[next] = need, words += need;
      if (!skipped && !touch(box.own(), next)) return false;
      for (u64 k = 0; k < bytes; k += 8) if (!touch(box.link(k), next)) return false;
      return used <= 1u << (bits - 1);
    }
    const u32 p = place[next];
    Part &part = target.part[p];
    if ((u64)(limit(p) - part.stop) < need) return false;
    MEM(U64, part.end, 0) = box.address, part.end += 8;
    *part.stop++ = next, *part.stop++ = skipped ? SKIPPED : box.own();
    if (skipped) return true;
    *part.stop++ = box.outs() | box.ins() << 32;
    const auto apart = [&](u64 buffer) { const Slot &s = slot(buffer); return buffer && s.buffer == buffer && s.part == p; };
    bool alone = apart(box.own());
    for (u64 k = 0; k < bytes; k += 8) alone &= apart(*part.stop++ = box.link(k));
    return alone;
  }
  // Starts over when the list has changed. plan is replaced once the new one is complete. false without memory, or where
  // pipes changed meanwhile or boxes have too many links.
  bool step(Plan &plan, u64 m) {
    if (!target.fits(m)) return start(m);
    if (next == target.count) {
      if (!dealt) return deal();
      const Plan old = plan;
      plan = target, target = old;
      drop();
      return true;
    }
    for (u64 end = next + SLICE; next < target.count && next < end; next++) if (!look()) return false;
    return true;
  }
};

// One map's stage at a time uses the plan. A second map that updates beside it gets the game's own update, and so does a
// list too short to share, as in the scenes of menus and tips, which would otherwise replace the plan of the game behind
// them. thread is the update thread between prepare and finish.
_Atomic(u64) thread, current, ended;
Plan plan;
Maker maker;
_Atomic(u32) turn, claimed, checked, wrong;
bool ready;
u32 pause = 1, wait, age;
bool isPart(u64 manager) { return manager >= at(plan.part) && manager < at(plan.part + PARTS); }
u64 duration(u64 manager, u64 elapsed) {
  if (isPart(manager)) AT(Part, manager)->elapsed = elapsed;
  return elapsed;
}

void prepare(Ctx *c, u64 manager, u32 workers) {
  u64 me = at(c), other = 0;
  if (current == manager) current = 0; // left behind where an exception ended the stage
  if (workers < WORKERS || count(manager) < FEW) return;
  if (!__c11_atomic_compare_exchange_strong(&thread, &other, me, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST) && other != me) return;
  ready = plan.fits(manager);
  if (ready && ++age == 64) pause = 1;
  for (Part &p : plan.part) p.taken = 0;
  turn = 0, claimed = 0, checked = 0, wrong = 0;
  ended = 0;
  current = manager;
}

void finish(Ctx *c) {
  if (thread != at(c)) return;
  if (ready && !wrong) {
    // Every part has added its own time. The update lasted from the start of the first to the end of the last.
    u64 began = ~0ull, total = 0;
    for (const Part &p : plan.part) if (p.begin != p.end) {
      if (p.began < began) began = p.began;
      total += p.elapsed;
    }
    __atomic_fetch_add(&spent(), ended - began - total, __ATOMIC_RELAXED);
  }
  current = 0;
  thread = 0;
}

extern "C" u64 leaf_@__aarch64_swp1_acq_rel(Ctx *, u64, u64);
extern "C" u64 leaf_@__aarch64_ldadd8_relax(Ctx *, u64, u64);
extern "C" u64 leaf_@_ZN11FluidBuffer11getFlowRateERKS_S1_(Ctx *, u64, u64, u64);
extern "C" u64 leaf_@_ZN11FluidBuffer9takeFluidER5Fluid24FixedPointNumberTemplateIlLj24ELb1EE(Ctx *, u64, u64, u64);
extern "C" void f_@_ZN11FluidBuffer11getFlowRateERKS_S1_(Ctx *);
extern "C" void f_@_ZN11FluidBuffer9takeFluidER5Fluid24FixedPointNumberTemplateIlLj24ELb1EE(Ctx *);

void take(Ctx *c, u64 src, u64 dst, u64 n) {
  c->x[0] = dst, c->x[1] = src, c->x[2] = n;
  f_@_ZN11FluidBuffer9takeFluidER5Fluid24FixedPointNumberTemplateIlLj24ELb1EE(c);
  MEM(U64, src, 32) += c->x[0];
}

void transfer(Ctx *c, u64 src, u64 dst) {
  const v128 s = MEM(V128, src, 8), d = MEM(V128, dst, 8);
  const v128 qty = __builtin_shufflevector(d, s, 0, 2), cap = __builtin_shufflevector(d, s, 1, 3);
  const v128 room = cap - qty;
  const u64 have = qty[1], held = qty[0], b = cap[0];
  // Two 51-bit terms imply a 52-bit capacity. Underflow fails the same check.
  if ((__UINTPTR_TYPE__)(src - dst + 39) < 79 || MEM(U16, src, 26) || __builtin_wasm_any_true_v128((i8x16)((qty | room) >> 51))) {
    c->x[0] = src, c->x[1] = held, c->x[2] = b;
    f_@_ZN11FluidBuffer11getFlowRateERKS_S1_(c);
    return take(c, src, dst, c->x[0]);
  }
  // A later kind or filter mismatch leaves x13 from the last compatible link.
  const u16 kind = MEM(U16, src, 0), other = MEM(U16, dst, 0), filter = MEM(U16, dst, 24);
  if (kind && ((other && other != kind) || (filter && filter != kind))) return;
  c->x[13] = room[0];
  if (!__builtin_wasm_all_true_i64x2((i64x2)__builtin_shufflevector(room, qty, 0, 3))) return;
  u64 n = have < room[0] ? have : room[0];
  if (n > 0x199999) {
    // At 2^52 each mantissa bit is worth its integer value.
    const v128 bias = {0x4330000000000000ull, 0x4330000000000000ull};
    const f64x2 amount = (f64x2)(qty | bias) - 0x1p52, capacity = (f64x2)(cap | bias) - 0x1p52;
    const f64x2 level = (__builtin_elementwise_trunc(amount / (capacity * 0x1p-24)) * 0x1p-24);
    const f64x2 first = __builtin_shufflevector(1.0 - level, capacity, 0, 2);
    const f64x2 second = __builtin_shufflevector(level, capacity, 1, 3);
    const f64x2 limits = __builtin_wasm_min_f64x2(first, second);
    const f64 rate = limits[0] * __builtin_elementwise_trunc(limits[1] * 0.8);
    const u64 raw = TRUNC(s, 64, f64, rate), step = raw > 0x199999 ? raw : 0x199999;
    if (step < n) n = step;
  }
  if (n == have || !kind || !other ||
      __builtin_bit_cast(f32, MEM(U32, src, 4)) != __builtin_bit_cast(f32, MEM(U32, dst, 4)))
    return take(c, src, dst, n);
  const v128 pair0 = (v128){MEM(U64, dst, 8), MEM(U64, src, 8)} + (v128){n, 0ull - n};
  MEM(U64, dst, 8) = pair0[0];
  MEM(U64, src, 8) = pair0[1];
  const v128 pair1 = (v128){MEM(U64, dst, 32), MEM(U64, src, 32)} + (v128){n, n};
  MEM(U64, dst, 32) = pair1[0];
  MEM(U64, src, 32) = pair1[1];
}

struct Last {
  u64 own, other;
  bool overlaps(u64 p) const {
    return (p != own && (__UINTPTR_TYPE__)(p - own + 39) < 79) ||
           (p != other && (__UINTPTR_TYPE__)(p - other + 39) < 79);
  }
  bool open(Box box) {
    if (box.skipped()) return false;
    own = box.own();
    const u8 flags = MEM(U8, own, 28);
    if (!(flags & 1))
      for (u64 k = 0; k < box.outs(); k += 8) {
        other = box.link(k);
        if (!(MEM(U8, other, 28) & 2)) return true;
      }
    if (!(flags & 2))
      for (u64 k = box.outs(); k < box.outs() + box.ins(); k += 8) {
        other = box.link(k);
        if (!(MEM(U8, other, 28) & 1)) return true;
      }
    return false;
  }
};

// The original last open box sets x2, x8..12 and v0..3 before the closing clock.
u64 movePrefix(Ctx *c, u64 manager, u64 count) {
  const u64 list = first(manager);
  if (border_on) return 0;
  const bool shared = isPart(manager);
  if (!shared) {
    if (count < FEW) return 0;
    // A connection rebuild can observe the preceding calls' registers or unwind.
    for (u64 i = 0; i < count; ++i)
      if (Box{MEM(U64, list + 8 * i, 0)}.changed()) return 0;
  }
  Last last;
  u64 stop = count - 1;
  while (stop && !last.open({MEM(U64, list + 8 * stop, 0)})) --stop;
  if (!shared) {
    for (u64 i = 0; i < stop; ++i) {
      const Box box{MEM(U64, list + 8 * i, 0)};
      if (box.skipped()) continue;
      const u64 own = box.own();
      // An overlapping counter could disable the link that restores the registers.
      if (last.overlaps(own)) return i;
      for (u64 k = 0; k < box.outs() + box.ins(); k += 8)
        if (last.overlaps(box.link(k))) return i;
      for (u64 k = MEM(U64, box.address, 80), end = MEM(U64, box.address, 88); k != end; k += 8) {
        if (MEM(U8, own, 28) & 1) break;
        const u64 dst = MEM(U64, k, 0);
        if (!(MEM(U8, dst, 28) & 2)) transfer(c, own, dst);
      }
      if (!(MEM(U8, own, 28) & 2))
        for (u64 k = MEM(U64, box.address, 128), end = MEM(U64, box.address, 136); k != end; k += 8) {
          const u64 src = MEM(U64, k, 0);
          if (!(MEM(U8, src, 28) & 1) && !(MEM(U8, own, 28) & 2)) transfer(c, src, own);
        }
    }
    return stop;
  }
  const u64 *w = AT(Part, manager)->words;
  for (u64 i = 0; i < stop; ++i) {
    const u64 own = w[1];
    w += 2;
    if (own == SKIPPED) continue;
    const u64 lengths = *w++;
    const u64 *in = w + (u32)lengths / 8, *end = in + (lengths >> 32) / 8;
    const u8 flags = MEM(U8, own, 28);
    if (!(flags & 1))
      for (; w != in; ++w) if (!(MEM(U8, *w, 28) & 2)) transfer(c, own, *w);
    if (!(flags & 2))
      for (w = in; w != end; ++w) if (!(MEM(U8, *w, 28) & 1)) transfer(c, *w, own);
    w = end;
  }
  return stop;
}

extern "C" void f_@_ZNK8FluidBox24rebuildConnectionBuffersER11SmallVectorIP11FluidBufferLm4ELm0EES4_(Ctx *);
template <u64 F> void call(Ctx *c) { guest_call(c, F); }
template <> void call<@_ZNSt6chrono3_V212system_clock3nowEv>(Ctx *c) { TAIL(f_@_ZNSt6chrono3_V212system_clock3nowEv); }
template <> void call<@_ZNK8FluidBox24rebuildConnectionBuffersER11SmallVectorIP11FluidBufferLm4ELm0EES4_>(Ctx *c) {
  TAIL(f_@_ZNK8FluidBox24rebuildConnectionBuffersER11SmallVectorIP11FluidBufferLm4ELm0EES4_);
}
#define PUT MEM
COPIES
#undef PUT

void flow(Ctx *c, Fn *game) {
  if (border_on) game(c);
  else call<@_ZN16FluidFlowManager6updateEj>(c);
}

void update(Ctx *c, Fn *game, u64 manager) {
  if (!ready) {
    if (turn++) return;
    const u64 caller = c->x[30];
    flow(c, game);
    if (c->x[30] != caller) return;
    if (wait && --wait) return;
    if (!maker.step(plan, manager)) maker.drop(), wait = 64;
    return;
  }
  u32 mine[PARTS], n = 0;
  for (u32 p; (p = claimed++) < PARTS; mine[n++] = p) {
    if (!wrong && !holds(plan.part[p], plan.list)) wrong = 1;
    if (++checked == PARTS) __builtin_wasm_memory_atomic_notify((int *)&checked, PARTS);
  }
  if (!n) return;
  for (u32 spins = 0, seen; (seen = checked) < PARTS;)
    if (++spins > 2000) __builtin_wasm_memory_atomic_wait32((int *)&checked, seen, 100000);
  if (wrong) {
    // Pipes have changed. While they keep changing, wait longer before the next plan.
    if (turn++) return;
    plan.manager = 0, age = 0, wait = pause, pause = pause < 32 ? pause * 2 : 64;
    c->x[0] = manager;
    return game(c);
  }
  for (u32 k = 0; k < n; k++) {
    const Part &part = plan.part[mine[k]];
    if (part.begin == part.end) continue;
    c->x[0] = at(&part);
    const u64 caller = c->x[30];
    call<@_ZN16FluidFlowManager6updateEj>(c);
    if (c->x[30] != caller) return;
  }
  f_@_ZNSt6chrono3_V212system_clock3nowEv(c);
  for (u64 end = ended; end < c->x[0] && !__c11_atomic_compare_exchange_weak(&ended, &end, c->x[0], __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST););
}
}

extern "C" {
void wrap__ZN16FluidFlowManager7prepareE7MapTickj(Ctx *c, Fn *game) {
  u64 manager = c->x[0], workers = c->x[2];
  game(c);
  prepare(c, manager, workers);
}
void wrap__ZN16FluidFlowManager6finishEv(Ctx *c, Fn *game) {
  game(c);
  finish(c);
}
void wrap__ZN16FluidFlowManager6updateEj(Ctx *c, Fn *game) {
  if (current == c->x[0]) update(c, game, c->x[0]);
  else flow(c, game);
}
}
