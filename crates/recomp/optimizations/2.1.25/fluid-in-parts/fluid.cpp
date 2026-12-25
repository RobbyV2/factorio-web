// The game updates all fluid boxes on one worker. A box moves fluid between buffers it touches only, so boxes that share
// no buffer, directly or through others, can go to different workers. The plan holds such parts of the list from an
// earlier tick. Workers compare every box with it first, and then run the game's own update on their parts of the list.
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
  u64 unused[2], began, taken, begin, end, *words, *stop;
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
  struct Slot { u64 buffer, part; };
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
  void touch(u64 buffer, u32 i) {
    Slot &s = slot(buffer);
    if (!s.buffer) s = {buffer, i}, used++;
    u32 a = root(s.part), b = root(i);
    up[a < b ? b : a] = a < b ? a : b;
  }
  void drop() {
    free(memory), free(target.memory);
    memory = nullptr, target.memory = nullptr, target.manager = 0;
  }
  bool start(u64 m) {
    drop();
    const u64 n = count(m);
    bits = 64 - __builtin_clzll(n * 4 | 1);
    const u64 table = sizeof(Slot) << bits;
    if (!(memory = malloc(table + 12 * n))) return false;
    seen = (Slot *)memory, up = (u32 *)((u8 *)memory + table), size = up + n, place = size + n;
    __builtin_memset(memory, 0, table);
    target.manager = m, target.list = first(m), target.count = n, next = used = 0, words = 0, dealt = false;
    return true;
  }
  // Deals the groups out, large ones first, to the part with the least work, and gives each part its place in memory.
  bool deal() {
    for (u32 i = 0; i < target.count; i++) if (root(i) != i) size[root(i)] += size[i];
    u64 load[PARTS] = {}, boxes[PARTS] = {};
    for (u32 least = 1u << 31; least; least >>= 1)
      for (u32 i = 0; i < target.count; i++) {
        if (up[i] != i || size[i] < least || size[i] >= 2ull * least) continue;
        u32 best = 0;
        for (u32 p = 1; p < PARTS; p++) if (load[p] < load[best]) best = p;
        load[best] += size[i], place[i] = best;
      }
    for (u32 i = 0; i < target.count; i++) boxes[place[i] = place[root(i)]]++;
    for (u32 h = 0; h < 1u << bits; h++) if (seen[h].buffer) seen[h].part = place[seen[h].part];
    if (!(target.memory = (u64 *)malloc(8 * (target.count + words)))) return false;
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
    if (!skipped && (box.changed() || box.outs() > LINKS || box.ins() > LINKS)) return false;
    const u32 need = skipped ? 2 : 3 + bytes / 8;
    if (!dealt) {
      up[next] = next, size[next] = need, words += need;
      if (!skipped) touch(box.own(), next);
      for (u64 k = 0; k < bytes; k += 8) touch(box.link(k), next);
      return used <= 1u << (bits - 1);
    }
    const u32 p = place[next];
    Part &part = target.part[p];
    if (part.stop + need > limit(p)) return false;
    MEM(U64, part.end, 0) = box.address, part.end += 8;
    *part.stop++ = next, *part.stop++ = skipped ? SKIPPED : box.own();
    if (skipped) return true;
    *part.stop++ = box.outs() | box.ins() << 32;
    const auto apart = [&](u64 buffer) { const Slot &s = slot(buffer); return s.buffer == buffer && s.part == p; };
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
u64 before;

void prepare(Ctx *c, u64 manager, u32 workers) {
  u64 me = at(c), other = 0;
  if (current == manager) current = 0; // left behind where an exception ended the stage
  if (workers < WORKERS || count(manager) < FEW) return;
  if (!__c11_atomic_compare_exchange_strong(&thread, &other, me, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST) && other != me) return;
  ready = plan.fits(manager);
  if (ready && ++age == 64) pause = 1;
  for (Part &p : plan.part) p.taken = 0;
  turn = 0, claimed = 0, checked = 0, wrong = 0;
  ended = 0, before = spent();
  current = manager;
}

void finish(Ctx *c) {
  if (thread != at(c)) return;
  if (ready && !wrong) {
    // Every part has added its own time. The update lasted from the start of the first to the end of the last.
    u64 began = ~0ull;
    for (const Part &p : plan.part) if (p.begin != p.end && p.began < began) began = p.began;
    spent() = before + ended - began;
  }
  current = 0;
  thread = 0;
}

void update(Ctx *c, Fn *game, u64 manager) {
  if (!ready) {
    if (turn++) return;
    game(c);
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
    if (part.begin != part.end) c->x[0] = at(&part), game(c);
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
  else game(c);
}
}
