// A made-up walk over the lists of a surface. With a helper beside it each walk has to leave what it leaves alone.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <emscripten/em_js.h>
#include "rt.h"
enum : u64 { ID = 0, VALUE = 8, BUFFER = 16, LENGTH = 24, HOME = 32, ASLEEP = 40, CALLED = 48, SIZE = 1536 };
enum : u64 { DRAW = 1 << 24, UNLINK, LINK, FRONT, CREATE, DESTROY, SLEEP, WAKE, FOUND, ENTITY, UNSEEN };
alignas(1 << 14) u8 worlds[2][1 << 14]; // two threads walk one each
thread_local u64 here;
#define IN_WORLD(k) (here + (k))
#define MAP IN_WORLD(0x400)
#define RANDOM IN_WORLD(0x800)
#define OTHERS IN_WORLD(0x808)
#define NAMES IN_WORLD(0x810)
#define SECRET IN_WORLD(0x818)
#define BLOCKS IN_WORLD(0x820)
#define SLEEPERS IN_WORLD(0x880)
#define WEATHER IN_WORLD(0x900)
#define SIGNALS IN_WORLD(0x980)
#define ROADS IN_WORLD(0x9c0)
#define TIDES IN_WORLD(0xa00)
#define HERD IN_WORLD(0xa80)
#define HEAD(list) IN_WORLD(0x1000 + (list) * 0x58)
#define NESTS HEAD(34)
#define UNITS HEAD(67)
extern "C" {
u32 border_on, border_done, border_pages[2][BORDER_PAGES];
u64 border_list, border_next;
int cores;
int pthread_join(void *, void **);
int logical_cores(void) { return cores; }
// as crates/runtime/src/start.js has it
EM_JS(int, attempt, (void *f, void *of), {
  const stack = stackSave();
  try {
    getWasmTableEntry(Number(f))(of);
    return 1;
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError || e instanceof RangeError)) throw e;
    stackRestore(stack);
    return 0;
  }
});
EM_JS_DEPS(attempt, "$getWasmTableEntry,$stackSave,$stackRestore");
int attempted(void (*f)(void *), void *of) { return attempt((void *)f, of); }
void imp_malloc(Ctx *c) {
  __atomic_fetch_add((u64 *)M(BLOCKS), 1, __ATOMIC_RELAXED);
  c->x[0] = (u64)(__UINTPTR_TYPE__)malloc(c->x[0]);
}
void imp_free(Ctx *c) {
  if (border_on && border_freed(c->x[0])) return;
  if (c->x[0]) __atomic_fetch_sub((u64 *)M(BLOCKS), 1, __ATOMIC_RELAXED);
  free(M(c->x[0]));
}
void imp_memset(Ctx *c) { memset(M(c->x[0]), (int)c->x[1], c->x[2]); }
}
namespace {
u64 now() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000ull + t.tv_nsec;
}
u64 chance() {
  static thread_local u64 r;
  if (!r) r = now() ^ (u64)(__UINTPTR_TYPE__)&r;
  r = r * 6364136223846793005 + 1442695040888963407;
  return r >> 33;
}
void wait(u64 ns) { for (const u64 from = now(); now() - from < ns; ) {} }
// Waits now and then, up to 8 us and rarely longer
void pace() {
  if (chance() % 256) return;
  wait(chance() % 1024 ? chance() % 8192 : LONGEST);
}
}
#include "units.cpp"

#undef OWNER
#undef PUT
#undef MEM
#undef LOOK_MEM
#undef READ_MEM
#undef CURSOR
#undef ACTIVE
#undef POLLUTING
#define MEM(T, a, k) (*(T *)(M(a) + (k)))
namespace {
template <u64> void real(Ctx *);
#include "updates.h"

u64 other() { return (MEM(U64, OTHERS, 0) = MEM(U64, OTHERS, 0) * 6364136223846793005 + 1442695040888963407) >> 33; }
u64 nth(u64 head, u64 n) {
  u64 node = MEM(U64, head, 0);
  while (n-- && node != head) node = MEM(U64, node, 0);
  return node;
}
// What only happens after the helper's work is taken back
void rare(Ctx *c, u64 r) {
  const u64 node = r % 3 ? nth(UNITS, (r >> 4) % 128) : MEM(U64, UNITS, r % 2 * 8);
  c->x[0] = node - NODE;
  switch ((r >> 16) % 8) {
  case 0: if (node != UNITS) real<DESTROY>(c); break;
  case 1: if (node != UNITS) real<SLEEP>(c); break;
  case 2: if (node != UNITS) MEM(U64, node - NODE, VALUE) = r; break;
  case 3: real<WAKE>(c); break;
  case 4: c->x[0] = NESTS, real<CREATE>(c); break;
  case 5: c->x[0] = UNITS, real<CREATE>(c); break;
  case 6: real<DRAW>(c); break;
  case 7: MEM(U64, SIGNALS, 0) ^= r; break;
  }
}
#define PUT_CHECKED(T, a, k, v) if (!BORDER_STORE(T, a, k, v)) MEM(T, a, k) = v
// A block with a number in it, asked for by the tick thread
u64 number(u64 value) {
  Ctx c = {};
  c.x[0] = 32, imp_malloc(&c);
  MEM(U64, c.x[0], 0) = value;
  return c.x[0];
}
void drop(u64 block) {
  Ctx c = {};
  c.x[0] = block, imp_free(&c);
}
// The second of the herd goes, linked to itself as the game does it, another comes behind it, and the first has a new number.
void replace(u64 value) {
  const u64 first = MEM(U64, HERD, 0), gone = MEM(U64, first, 0), next = MEM(U64, gone, 0), come = number(0);
  PUT_CHECKED(U64, first, 0, next);
  PUT_CHECKED(U64, gone, 0, gone);
  drop(MEM(U64, gone, 8)), drop(gone);
  MEM(U64, come, 0) = MEM(U64, next, 0), MEM(U64, come, 8) = number(value);
  PUT_CHECKED(U64, next, 0, come);
  drop(MEM(U64, first, 8));
  const u64 now = number(value + 1);
  PUT_CHECKED(U64, first, 8, now);
}
// A unit goes or comes with nothing but checked loads and stores between it and the helper.
void fall(u64 node) {
  const u64 e = node - NODE, next = BORDER_MEM(U64, node, 0), prev = BORDER_MEM(U64, node, 8);
  if (node == UNITS) return;
  PUT_CHECKED(U64, next, 8, prev);
  PUT_CHECKED(U64, prev, 0, next);
  PUT_CHECKED(U64, node, 0, node);
  PUT_CHECKED(U64, node, 8, node);
  drop(BORDER_MEM(U64, e, BUFFER)), drop(e);
  --MEM(U32, MAP, 0x88), --MEM(U32, MAP, 0x8c);
}
void rise(u64 value) {
  Ctx c = {};
  c.x[0] = SIZE, imp_malloc(&c);
  const u64 e = c.x[0], node = e + NODE, last = BORDER_MEM(U64, UNITS, 8), id = BORDER_MEM(U64, NAMES, 0);
  memset(M(e), 0, SIZE);
  MEM(U64, e, ID) = id, MEM(U64, e, HOME) = UNITS, MEM(U64, e, CALLED) = FOUND, MEM(U64, e, VALUE) = value;
  MEM(U64, node, 0) = UNITS, MEM(U64, node, 8) = last;
  PUT_CHECKED(U64, NAMES, 0, id + 1);
  PUT_CHECKED(U64, last, 0, node);
  PUT_CHECKED(U64, UNITS, 8, node);
  ++MEM(U32, MAP, 0x88), ++MEM(U32, MAP, 0x8c);
}
u64 nth_checked(u64 head, u64 n) {
  u64 node = BORDER_MEM(U64, head, 0);
  while (n-- && node != head) node = BORDER_MEM(U64, node, 0);
  return node;
}
void machine(Ctx *c) {
  const u64 e = c->x[0], r = other(), k = (r >> 10) % 4 * 8;
  u64 value = MEM(U64, e, VALUE) * 31 + r + MEM(U64, SECRET, 0);
  pace();
  if (r % 16 == 0) value ^= BORDER_MEM(U64, SIGNALS, k);
  if (r % 128 == 1) MEM(U64, WEATHER, k) = value;
  if (r % 32 == 2) MEM(U32, MAP, 0x88) += k, MEM(U32, MAP, 0x8c) += 1;
  if (r % 512 == 4) PUT_CHECKED(U64, ROADS, k, value);
  if (r % 512 == 6) PUT_CHECKED(U64, TIDES, k, value);
  if (r % 512 == 7) replace(value);
  if (r % 2048 == 8) fall(nth_checked(UNITS, k * 3));
  if (r % 2048 == 9) rise(value);
  if (r % 64 == 5) value ^= BORDER_MEM(U64, ROADS, k);
  if (r % 1024 == 3) {
    BORDER;
    rare(c, other());
  }
  MEM(U64, SECRET, 0) = value;
  MEM(U64, e, VALUE) = value;
}

u64 whole, partly, none; // about
// Comes to a list while the helper is somewhere in it
void meet(u32 i) {
  const u64 until = now() + 200000;
  const u32 updates = chance() % 128;
  if (chance() % 4 && helper)
    while (beside() && read(passed) <= i && helper->mark[i].updates < updates && now() < until) {}
}
void lists(Ctx *c) {
  const u64 cursor = c->x[2];
  for (u32 i = 0; i < 68; ++i) {
    const u64 head = c->x[0] + i * 0x58;
    if (i == 34 || i == 67) meet(i == 67);
    Ctx d = *c;
    d.x[0] = head + 0x10;
    wrap_list(&d, [](Ctx *) {});
    if (i == 34 || i == 67) ++(border_list != head ? none : border_next == head ? whole : partly);
    u64 node = MEM(U64, head, 0);
    u32 n = 0;
    if (node == head) continue;
    pace();
#include "begin.h"
    for (; node != head; node = MEM(U64, cursor, 0), ++n) {
      MEM(U64, cursor, 0) = MEM(U64, node, 0);
      d.x[0] = node - NODE, d.x[1] = head, d.x[2] = cursor;
      (i == 34 || i == 67 ? real<ENTITY> : machine)(&d);
    }
    MEM(U32, head, 0x50) = n;
  }
}

thread_local u64 sum;
void add(u64 v) { sum = (sum ^ v) * 0x9e3779b97f4a7c15 ^ sum >> 29; }
void digest(u64 head) {
  for (u64 node = MEM(U64, head, 0), before = head;; before = node, node = MEM(U64, node, 0)) {
    if (MEM(U64, node, 8) != before) add(~0ull);
    if (node == head) break;
    const u64 e = node - NODE, block = MEM(U64, e, BUFFER);
    add(MEM(U64, e, ID)), add(MEM(U64, e, VALUE)), add(MEM(U64, e, LENGTH));
    for (u64 k = 0; block && k < MEM(U64, e, LENGTH); ++k) add(MEM(U8, block, k));
  }
}
u64 length(u64 head) {
  u64 n = 0;
  for (u64 node = MEM(U64, head, 0); node != head; node = MEM(U64, node, 0)) ++n;
  return n;
}

int walks;
u64 sums[2][1000];
void *play(void *map) {
  const u32 m = (u8 *)map != worlds[0];
  here = (u64)(__UINTPTR_TYPE__)map;
  alignas(Ctx) Ctx c = {};
  MEM(U64, RANDOM, 0) = m + 1, MEM(U64, OTHERS, 0) += m;
  for (u32 i = 0; i < 68; ++i) MEM(U64, HEAD(i), 0) = MEM(U64, HEAD(i), 8) = HEAD(i);
  MEM(U64, SLEEPERS, 0) = MEM(U64, SLEEPERS, 8) = SLEEPERS;
  MEM(U64, HERD, 0) = HERD;
  for (u32 i = 0; i < 12; ++i) {
    const u64 one = number(MEM(U64, HERD, 0));
    MEM(U64, one, 8) = number(i), MEM(U64, HERD, 0) = one;
  }
  for (u32 i = 0; i < 240; ++i) c.x[0] = HEAD(i * 13 % 34 + i % 2 * 33), real<CREATE>(&c);
  for (int i = 0; i < walks; ++i) {
    while (length(NESTS) < 12) c.x[0] = NESTS, real<CREATE>(&c);
    while (length(UNITS) < 70) c.x[0] = UNITS, real<CREATE>(&c);
    c.x[0] = HEAD(0), c.x[2] = MAP + 0x80;
    wrap_walk(&c, lists);
    for (u32 k = 0; k < 68; ++k) digest(HEAD(k)), add(MEM(U32, HEAD(k), 0x50));
    digest(SLEEPERS), add(MEM(U64, MAP, 0x88));
    for (u64 at = RANDOM; at < SLEEPERS; at += 8) add(MEM(U64, at, 0));
    for (u64 at = WEATHER; at < TIDES + 32; at += 8) add(MEM(U64, at, 0));
    sums[m][i / 50] = sum;
  }
  return nullptr;
}
}

void limits(void *which) {
  const u64 end = (u64)(__UINTPTR_TYPE__)space.stack + STACK;
  switch ((__UINTPTR_TYPE__)which) {
  case 0: (void)bounded<U64>(1ull << 40); break;
  case 1: frame<U64>(end - 7) = 1; break;
  case 2: store<U64>(&space.c, end - 1, 1); break;
  case 3: space.c.x[0] = end - 4, space.c.x[2] = 8, own_memset(&space.c); break;
  case 4: (void)bounded<U32>(0); break;
  }
}

int main(int, char **args) {
  space.memory = ((u64)__builtin_wasm_memory_size(0) << 16) - LOWEST - 16;
  for (__UINTPTR_TYPE__ i = 0; i < 5; ++i) if (attempted(limits, (void *)i)) abort();
  const u64 invalid[] = {0, 1ull << 40, space.memory + LOWEST};
  for (u64 a : invalid) {
    space.left = false;
    store<U64>(&space.c, a, 1);
    if (!space.left || space.at.undo) abort();
  }
  space.left = false;
  static Helper::Notes notes[PAGES];
  helper = &space, space.notes = notes, space.run = 1ull << 48;
  set_note(space, 0x2000, WRITTEN);
  if (!noted(0x1fff, 16, WRITTEN) || noted(0x1ff8, 8, WRITTEN)) abort();
  helper = nullptr;
  cores = atoi(args[1]), walks = atoi(args[3]);
  void *threads[2];
  for (u32 m = 0; m < 2; ++m) {
    *(u64 *)(worlds[m] + 0x808) = atoi(args[2]);
    pthread_create(&threads[m], nullptr, play, worlds[m]);
  }
  for (void *t : threads) pthread_join(t, nullptr);
  for (int i = 0; i < walks / 50; ++i) printf("%d %016llx %016llx\n", i * 50, sums[0][i], sums[1][i]);
  fprintf(stderr, "whole %llu partly %llu none %llu\n", whole, partly, none);
  exit(0);
}
