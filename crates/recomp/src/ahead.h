// Updates of a long list run on several threads, a chunk at a time. An update writes what belongs to its entity in place,
// with an undo log. What entities share goes to the chunk's log, and the tick thread settles it in list order: amounts
// taken from tanks, additions to totals, calls. An update whose log no longer fits runs again as before.
//
// A rule's replacement defines, before it includes this: Fluid, which begins with u64 kind and i64 amount and is as long as
// what the updates read of a tank, and NODE, where an entity is in the list. Behind it: what is declared here and not
// defined, and COPIES, the updates that run ahead.
extern "C" {
int logical_cores(void);
int pthread_create(void *, const void *, void *(*)(void *), void *);
}

namespace {
constexpr u32 N = 32, LOOKS = 160, SUMS = 6, ADDS = 96, CALLS = 64, UNDO = 1024;
constexpr u32 LISTS = 256, STACK = 32 << 10, HELPERS = 3;
constexpr u32 LEAST = 32, REST = 60; // chunks worth sharing, ticks before a list that was not is tried again
constexpr u32 WINDOW = 32; // chunks between the first unsettled one and the last to start, whose logs stay in cache
constexpr u32 SPIN = 20000; // looks at a word before sleeping, some 20 us

struct Tank { u64 at; Fluid was; i64 low, taken; };
struct Look { u64 at; Fluid was; };
struct Sum { u64 at, in, id; }; // where a total is, and what finds it there again
struct Add { u32 sum; f32 value; };
struct Call { Fn *f; u64 x[7]; v128 v0; };
struct Old { u64 at, value; };
struct Ends { u32 undo, look, add, call; };
struct Unit { Ends end; u32 tank; bool left; i64 taken; };
struct alignas(128) Chunk {
  u64 done;
  u32 units, tanks, sums; bool left;
  Tank tank[N]; Look look[LOOKS]; Sum sum[SUMS]; Add add[ADDS]; Call call[CALLS]; Unit unit[N + 1]; Old undo[UNDO];
};
struct Lane { Ctx c; Chunk *k; u64 stack, entity, size; Ends at; u32 seen; bool left; i64 taken; };
struct List { u64 end, *node; u32 kind, n, cap, rest; };
struct Kind { u32 size; Fn *ahead; };

extern const Kind KINDS[];
// Read the lines an update is going to use: its entity's first, then what that points to.
void warm_far(u32 kind, u64 entity);
void warm_near(u32 kind, u64 entity);
bool fits(const Sum &);
void indirect(Ctx *, u64);

#define LANE (*(Lane *)c)
template <class T> T load(u64 a) { return __atomic_load_n((T *)M(a), __ATOMIC_RELAXED); }

// Gives the update back to the original code. What it stores from here on is dropped.
void leave(Ctx *c) { LANE.left = true; }

void keep(Ctx *c, u64 a, u64 end) {
  if (LANE.at.undo + 3 > UNDO) leave(c);
  if (LANE.left) return;
  for (a &= ~7ull; a < end; a += 8) LANE.k->undo[LANE.at.undo++] = {a, *(u64 *)M(a)};
}
// Where a copy stores: its stack or its entity
template <class T> struct Place {
  Ctx *c;
  u64 a;
  void operator=(T v) const {
    if (a - LANE.stack >= STACK) {
      if (a - LANE.entity < LANE.size) keep(c, a, a + sizeof v); else leave(c);
      if (LANE.left) return;
    }
    __builtin_memcpy(M(a), &v, sizeof v);
  }
};
template <class T> Place<T> place(T, Ctx *c, u64 a) { return {c, a}; }
// The energy an entity owns, outside it
void charge(Ctx *c, u64 a, u64 value) {
  keep(c, a, a + 8);
  if (!LANE.left) *(u64 *)M(a) = value;
}

Fluid read(u64 a) {
  Fluid v;
  for (u32 i = 0; i < sizeof v / 8; ++i) ((u64 *)&v)[i] = load<u64>(a + i * 8);
  return v;
}
// The tank an update draws from, as the chunk first saw it. What it decides holds while at least low is there.
Tank &tank(Ctx *c, u64 a) {
  Chunk &k = *LANE.k;
  u32 i = 0;
  while (i < k.tanks && k.tank[i].at != a) ++i;
  if (LANE.seen != ~0u && LANE.seen != i) return leave(c), k.tank[0];
  LANE.seen = i;
  if (i == k.tanks) k.tank[k.tanks++] = {a, read(a), 0, 0};
  return k.tank[i];
}
// An amount to decide by that is more than the update takes. What a chunk takes stays below the amount first seen, so
// the sum cannot overflow, and nothing is put back, so the tank only falls.
i64 enough(Ctx *c, u64 a, i64 use) {
  Tank &t = tank(c, a);
  if (use < 0 || use >= t.was.amount - t.taken) leave(c);
  if (!LANE.left && t.low <= use) t.low = use + 1;
  return t.low;
}
// An amount to decide by when the level counts, with a quarter left for the updates before
i64 most(Ctx *c, u64 a) { return enough(c, a, tank(c, a).was.amount / 4 * 3); }
void take(Ctx *c, u64 a, i64 use) {
  Tank &t = tank(c, a);
  if (!LANE.left) t.taken += use, LANE.taken += use;
}

// Exact contents that decided something
const Fluid &see(Ctx *c, u64 a) {
  Look *k = LANE.k->look;
  for (u32 i = LANE.k->unit[LANE.k->units].end.look; i < LANE.at.look; ++i) if (k[i].at == a) return k[i].was;
  if (LANE.at.look == LOOKS) return leave(c), k[0].was;
  k += LANE.at.look++;
  *k = {a, read(a)};
  return k->was;
}

// An addition to a total, made in list order
void add(Ctx *c, const Sum &s, f32 value) {
  Chunk &k = *LANE.k;
  u32 i = 0;
  while (i < k.sums && __builtin_memcmp(&k.sum[i], &s, sizeof s)) ++i;
  if (i == SUMS || LANE.at.add == ADDS) return leave(c);
  if (i == k.sums) k.sum[k.sums++] = s;
  k.add[LANE.at.add++] = {i, value};
}
// A call made when the update's turn comes. It may use x0 to x6 and v0.
void later(Ctx *c, Fn *f) {
  if (LANE.at.call == CALLS) return leave(c);
  Call &q = LANE.k->call[LANE.at.call++];
  q.f = f;
  __builtin_memcpy(q.x, c->x, sizeof q.x);
  q.v0 = c->v[0];
}

// The copy of the function at an address. Calls of any other give the update back.
template <u64 address> void call(Ctx *c) { leave(c); }
// Those that are called through pointers
template <u64... address> void among(Ctx *c, u64 f) {
  if (!((f == address && (call<address>(c), true)) || ...)) leave(c);
}

struct alignas(Lane) Work {
  Chunk chunk[WINDOW];
  Lane lane[HELPERS + 1]; // the first is the tick thread's
  u8 stack[HELPERS + 1][STACK];
} work;
List lists[LISTS], *list;
// generation << 32 | chunks << 16 | next chunk
u64 turn;
u32 generation, open, asleep, awaited, ready;

// The run of a chunk: its generation and number
u64 name(u32 now, u32 chunk) { return (u64)now << 32 | chunk; }
Chunk &slot(u32 chunk) { return work.chunk[chunk % WINDOW]; }
bool done(u32 now, u32 chunk) { return __atomic_load_n(&slot(chunk).done, __ATOMIC_SEQ_CST) == name(now, chunk); }
void sleep(u32 &word, u32 value, i64 ns) { __builtin_wasm_memory_atomic_wait32((int *)&word, value, ns); }
void wake(u32 &word) { __builtin_wasm_memory_atomic_notify((int *)&word, ~0u); }

void undo(const Chunk &k, u32 from, u32 to) { while (to-- > from) *(u64 *)M(k.undo[to].at) = k.undo[to].value; }

void run(Lane &l, u32 now, u32 chunk) {
  const List &t = *list;
  Chunk &k = slot(chunk);
  const u64 *node = t.node + chunk * N, *end = t.node + t.n;
  k.units = k.tanks = k.sums = k.left = 0;
  l.k = &k, l.at = {}, l.size = KINDS[t.kind].size;
  for (; k.units < N && node + 1 < end; ++node) {
    if (node + 4 < end) warm_far(t.kind, node[4] - NODE);
    if (node + 2 < end) warm_near(t.kind, node[2] - NODE);
    const Ends from = l.at;
    l.left = false, l.seen = ~0u, l.taken = 0;
    l.c.x[0] = l.entity = *node - NODE;
    l.c.sp = l.stack + STACK - 1024;
    KINDS[t.kind].ahead(&l.c);
    if (l.left) {
      undo(k, from.undo, l.at.undo);
      if (l.seen != ~0u) k.tank[l.seen].taken -= l.taken;
      l.at = from, k.left = true;
    }
    k.unit[++k.units] = {l.at, l.seen, l.left, l.taken};
  }
  __atomic_store_n(&k.done, name(now, chunk), __ATOMIC_SEQ_CST);
  if (__atomic_load_n(&awaited, __ATOMIC_SEQ_CST) && __atomic_exchange_n(&awaited, 0, __ATOMIC_SEQ_CST)) wake(awaited);
}

int claim(u64 &w) {
  w = __atomic_load_n(&turn, __ATOMIC_ACQUIRE);
  while ((w & 0xffff) < (w >> 16 & 0xffff) && (w & 0xffff) < __atomic_load_n(&open, __ATOMIC_ACQUIRE))
    if (__atomic_compare_exchange_n(&turn, &w, w + 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return w & 0xffff;
  return -1;
}
// Between jobs a helper sleeps, holds nothing and has no update begun. On few cores it leaves them to others at once.
void *help(void *lane) {
  const u32 spin = logical_cores() > 4 ? SPIN : SPIN / 10;
  __atomic_store_n(&ready, 1, __ATOMIC_RELEASE);
  u64 w;
  for (u32 idle = 0;;) {
    if (const int i = claim(w); i >= 0) {
      run(*(Lane *)lane, w >> 32, i);
      idle = 0;
    } else if (++idle >= spin) {
      __atomic_fetch_add(&asleep, 1, __ATOMIC_SEQ_CST);
      sleep(generation, w >> 32, -1);
      __atomic_fetch_sub(&asleep, 1, __ATOMIC_SEQ_CST);
      idle = 0;
    }
  }
}
// How many helpers there is memory for
int hire() {
  int n = 0;
  for (u32 i = 0; i <= HELPERS; ++i) work.lane[i].stack = (u64)(__UINTPTR_TYPE__)work.stack[i];
  for (void *thread; n < (int)HELPERS && n + 1 < logical_cores(); ++n)
    if (pthread_create(&thread, nullptr, help, &work.lane[n + 1])) break;
  return n;
}
// Waits for a chunk a helper has begun. One that has lost its CPU gets this thread's.
void await(u32 now, u32 chunk) {
  for (u32 i = 0; !done(now, chunk); ++i) {
    if (i < SPIN) continue;
    __atomic_store_n(&awaited, 1, __ATOMIC_SEQ_CST);
    if (!done(now, chunk)) sleep(awaited, 1, 1000000);
  }
}

bool fits(const Tank &t, i64 taken) {
  Fluid now = read(t.at);
  if (now.amount - taken < t.low) return false;
  now.amount = t.was.amount;
  return !__builtin_memcmp(&now, &t.was, sizeof now);
}
bool fits(const Look &k) { return !__builtin_memcmp(M(k.at), &k.was, sizeof(Fluid)); }
void apply(Ctx *c, const Chunk &k, const Ends &from, const Ends &to) {
  for (u32 i = from.add; i < to.add; ++i) {
    f64 &total = *(f64 *)M(k.sum[k.add[i].sum].at);
    total = fadd64(total, fcvt64(k.add[i].value));
  }
  for (u32 i = from.call; i < to.call; ++i) {
    __builtin_memcpy(c->x, k.call[i].x, sizeof k.call[i].x);
    c->v[0] = k.call[i].v0;
    k.call[i].f(c);
  }
}

// A list being updated. stop takes back what ran ahead of the update whose turn it is.
struct Job {
  const u32 now;
  Fn *const update;
  u32 settled = 0, updated = 0, again = 0;
  Chunk *k = nullptr; // the chunk being settled, whose stores up to kept are done
  u32 kept = 0;
  bool stopped = false;

  void stop() {
    if (stopped) return;
    stopped = true;
    const u32 claimed = __atomic_exchange_n(&turn, (u64)now << 32, __ATOMIC_ACQ_REL) & 0xffff;
    for (u32 i = settled; i < claimed; ++i) await(now, i);
    for (u32 i = claimed; i-- > settled;) undo(slot(i), 0, slot(i).unit[slot(i).units].end.undo);
    if (k) undo(*k, kept, k->unit[k->units].end.undo);
  }
  void settle(Ctx *c, const List &t, u64 cursor);
  ~Job();
} *job;
Job::~Job() { stop(), job = nullptr; }

// Settles the next chunk and leaves the cursor after it. The job stops where the list, which an update may have changed,
// no longer goes on as it did.
// All tanks are checked before the first is drawn from, which holds as long as no chunk also looks at exact contents.
void Job::settle(Ctx *c, const List &t, u64 cursor) {
  const u64 *node = t.node + settled * N;
  k = &slot(settled++);
  const Ends last = k->unit[k->units].end;
  bool ok = !k->left && !(k->tanks && last.look);
  for (u32 i = 0; i < k->sums; ++i) ok &= fits(k->sum[i]);
  for (u32 i = 0; i < k->tanks; ++i) ok &= fits(k->tank[i], k->tank[i].taken);
  for (u32 i = 0; i < last.look; ++i) ok &= fits(k->look[i]);
  if (again) {
    ok &= load<u64>(cursor) == node[0];
    for (u32 i = 0; i < k->units; ++i) ok &= load<u64>(node[i]) == node[i + 1];
  }
  if (ok) {
    kept = last.undo;
    for (u32 i = 0; i < k->tanks; ++i) if (k->tank[i].taken) ((Fluid *)M(k->tank[i].at))->amount -= k->tank[i].taken;
    *(u64 *)M(cursor) = node[k->units];
    updated += k->units;
    return apply(c, *k, {}, last);
  }
  kept = 0;
  for (u32 j = 0; j < k->units && !stopped; ++j, ++node, ++updated) {
    // the loop is at node[0] and goes on to node[1]
    if (load<u64>(node[0]) != node[1] || (updated && load<u64>(cursor) != node[0])) return stop();
    const Ends &from = k->unit[j].end;
    const Unit &u = k->unit[j + 1];
    ok = !u.left && (u.tank == ~0u || fits(k->tank[u.tank], u.taken));
    for (u32 i = from.look; i < u.end.look; ++i) ok &= fits(k->look[i]);
    for (u32 i = from.add; i < u.end.add; ++i) ok &= fits(k->sum[k->add[i].sum]);
    *(u64 *)M(cursor) = node[1];
    kept = u.end.undo;
    if (ok) {
      if (u.taken) ((Fluid *)M(k->tank[u.tank].at))->amount -= u.taken;
      apply(c, *k, from, u.end);
      continue;
    }
    undo(*k, from.undo, u.end.undo);
    ++again;
    c->x[0] = *node - NODE;
    update(c);
  }
}

// Brings the nodes of the last tick in line with the list: each points to the next, from its head round to it. False
// without memory for them.
bool follow(List &t) {
  u64 at = t.end;
  u32 moves = 0;
  for (u32 i = 0;; at = t.node[i++]) {
    for (; i + 8 < t.n; i += 8, at = t.node[i - 1]) {
      u64 bad = *(u64 *)M(at) ^ t.node[i];
      for (u32 j = i; j < i + 7; ++j) bad |= *(u64 *)M(t.node[j]) ^ t.node[j + 1];
      if (bad) break;
    }
    const u64 next = *(u64 *)M(at);
    if (next == t.end) { t.n = i; return true; }
    if (i < t.n && t.node[i] == next) continue;
    // each change moves all behind it, so of many the rest is read anew
    if (++moves > 64) t.n = i;
    u32 j = i + 1;
    while (j < t.n && j < i + 16 && t.node[j] != next) ++j;
    if (j < t.n && j < i + 16) {
      __builtin_memmove(t.node + i, t.node + j, (t.n - j) * 8);
      t.n -= j - i;
      continue;
    }
    if (t.n == t.cap) {
      u64 *const more = (u64 *)__builtin_realloc(t.node, (2 * t.cap + 1024) * 8);
      if (!more) return false;
      t.node = more, t.cap = 2 * t.cap + 1024;
    }
    __builtin_memmove(t.node + i + 1, t.node + i, (t.n++ - i) * 8);
    t.node[i] = next;
  }
}

// What is known of the list with this head. With all places taken a new one gets another's.
List &record(u64 end) {
  const u32 first = (end >> 4 ^ end >> 12) % LISTS;
  for (u32 i = 0; i < LISTS; ++i)
    if (List &t = lists[(first + i) % LISTS]; t.end == end || !t.end) return t;
  return lists[first] = {0, lists[first].node, 0, 0, lists[first].cap, 0};
}

// Called for the first update of a list. Its loop, which has set the cursor to the second, is told from another caller by
// that. Returns how many updates it did, up to the cursor: 0, or all but the last or those before one that changed the list.
u32 share(Ctx *c, u32 kind, Fn *update, u64 end, u64 cursor) {
  static int helpers = -1;
  if (!helpers || load<u64>(cursor) != load<u64>(load<u64>(end))) return 0;
  List &t = record(end);
  t.end = end, t.kind = kind;
  if (t.rest && t.rest--) return 0;
  const u32 total = follow(t) ? (t.n + N - 2) / N : 0;
  if (total < LEAST || total >> 16) return t.rest = REST, 0;
  if (helpers < 0) helpers = hire();
  if (!__atomic_load_n(&ready, __ATOMIC_ACQUIRE)) return 0;
  list = &t;
  Job j{__atomic_add_fetch(&generation, 1, __ATOMIC_SEQ_CST), update};
  job = &j;
  __atomic_store_n(&open, WINDOW, __ATOMIC_RELAXED);
  __atomic_store_n(&turn, (u64)j.now << 32 | total << 16, __ATOMIC_SEQ_CST);
  if (__atomic_load_n(&asleep, __ATOMIC_SEQ_CST)) wake(generation);
  while (j.settled < total && !j.stopped) {
    u64 w;
    if (done(j.now, j.settled)) {
      j.settle(c, t, cursor);
      __atomic_store_n(&open, j.settled + WINDOW, __ATOMIC_RELEASE);
    } else if (const int i = claim(w); i >= 0) {
      run(work.lane[0], j.now, i);
    } else {
      await(j.now, j.settled);
    }
  }
  if (j.again > t.n / 3) t.rest = REST;
  return j.updated;
}
}

// From here on for the copies, whose stores are PUT(T, a, k) = value
#undef CALL_RET
#define CALL_RET(call, cond) call if (LANE.left) return;
#define guest_call indirect
#define PUT(T, a, k) place(T(), c, (a) + (k))
#undef MEM
#define GET(T, a, k) (*(const T *)(M(a) + (k)))
#define MEM GET
