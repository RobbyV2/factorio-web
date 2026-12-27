// Nests and units run ahead. Nothing is committed until the list reaches its turn.
extern "C" {
int logical_cores(void);
int attempted(void (*)(void *), void *); // 0 after a trap
int pthread_create(void *, const void *, void *(*)(void *), void *);
void free(void *);
void *malloc(__SIZE_TYPE__);
void imp_malloc(Ctx *);
void imp_free(Ctx *);
}

namespace {
constexpr u32 STACK = 256 << 10, UNDO = 1 << 17, HELD = 1 << 12, LOOKS = 1 << 9, PAGES = 1 << 13;
constexpr u32 BATCH = 512; // words of the last run that are noted at a time, those of some 20 updates
enum { WRITTEN, READ };
constexpr u32 LOWEST = 4096; // no memory of the game lies below
constexpr u32 LEAST = 32, REST = 64; // updates worth a wake, the most walks to leave out after work was taken back
constexpr u32 SPIN = 20000; // looks at a word before sleeping, some 20 us

enum { IDLE, CLAIMED, POSTED, RUNNING, DONE, SETTLED };
struct Old { u64 at, value; u32 size; };
struct Ends { u32 undo, made, freed, looks; Kept kept; };
// A list of the walk by its number, and the copy that updates one entity: x0 is the entity, x1 the head of the list, x2
// where the cursor of the loop is
struct Ahead { u32 list; Fn *update; };
extern const Ahead AHEAD[];
constexpr u32 MOST = 4;
struct Mark { Ends at; u32 updates; u64 next; }; // how far a list is
struct Look { u64 at, value[2]; u32 size, undo; Mark before; }; // what an update read that the tick thread may still change
struct Room; // what a helper needs besides, asked for when there is something to do
struct alignas(1024) Helper {
  Ctx c; // below all memory of the game, as a rule's code may expect of the tick thread's
  bool left;
  Ends at;
  u64 cursor;
  u32 now; // the list it is at
  Mark mark[MOST];
  Look look[LOOKS];
  Old *undo, *past; // logs of this run and of one before
  u32 written, wrote, told; // how much of them holds, and how much of the latter is noted
  u64 run, pages[PAGES]; // the number of the run, and the 4 KB of memory with notes, each below the run it is of
  struct Notes { u64 words[2][8]; } *notes; // a bit for each word there that was written or read
  u32 paged;
  u64 memory; // from LOWEST on, less one access
  u64 made[HELD], freed[HELD];
  alignas(16) u8 stack[STACK];
} space, *helper;
struct Room {
  Old logs[2][UNDO];
  Helper::Notes notes[PAGES];
};
u64 heads[MOST]; // of the lists the helper has
u32 first, last; // of them, whose turn has not come
Ends floor;      // what is done of those before
alignas(128) u32 state, halt, asleep, awaited, passed;
thread_local bool tick;
u32 rest, pause = 1;
u64 later[HELD]; // memory the tick thread freed while the helper may still read it
u32 held;

#define OWNER space
void leave(Ctx *c) { OWNER.left = true; }
template <class... A> u64 far(Ctx *c, A...) { leave(c); return 0; }

void sleep(u32 &word, u32 value, i64 ns) { __builtin_wasm_memory_atomic_wait32((int *)&word, value, ns); }
void wake(u32 &word) { __builtin_wasm_memory_atomic_notify((int *)&word, ~0u); }
u32 read(u32 &word) { return __atomic_load_n(&word, __ATOMIC_SEQ_CST); }
void write(u32 &word, u32 value) { __atomic_store_n(&word, value, __ATOMIC_SEQ_CST); }

// Where the notes about 4 KB of memory are, if there are any in this run
u32 place(u64 a) { return (a >> 12) * 0x9e3779b97f4a7c15ull >> 51; }
static_assert(PAGES == 1 << 13);
bool set_note(Helper &h, u64 a, u32 how) {
  const u64 name = a >> 12 | h.run;
  u32 i = place(a);
  while (h.pages[i] != name) {
    if (h.pages[i] >> 48 == h.run >> 48) {
      i = (i + 1) % PAGES;
      continue;
    }
    if (++h.paged > PAGES / 4 * 3) return leave(&h.c), false;
    h.notes[i] = {};
    __atomic_store_n(&h.pages[i], name, __ATOMIC_SEQ_CST);
  }
  u64 &notes = h.notes[i].words[how][a >> 9 & 7];
  const u64 bit = 1ull << (a >> 3 & 63);
  const u64 old = __atomic_load_n(&notes, __ATOMIC_RELAXED);
  if (old & bit) return false;
  __atomic_store_n(&notes, old | bit, __ATOMIC_RELAXED);
  if (u32 &run = border_pages[how][a / 4096 % BORDER_PAGES]; run != h.run >> 48) write(run, h.run >> 48);
  return true;
}
void barrier() { __atomic_thread_fence(__ATOMIC_SEQ_CST); }
// Before the word is written, so that whoever reads the new value finds the note. Before it is read, so that either the
// one who writes it finds the note or the new value is read.
void note(Ctx *c, u64 a, u32 how) {
  if (set_note(OWNER, a, how)) barrier();
}
// Notes what an earlier run wrote, some updates ahead: a barrier for each word would cost more than the update itself.
// The load brings the word into the cache.
void announce(Helper &h) {
  if (h.told == h.wrote || h.told > h.at.undo + BATCH || h.paged > PAGES / 2) return;
  const u32 end = h.told + BATCH < h.wrote ? h.told + BATCH : h.wrote;
  bool any = false;
  for (; h.told < end; ++h.told) {
    const u64 a = h.past[h.told].at;
    any |= set_note(h, a, WRITTEN);
    __atomic_load_n(M(a), __ATOMIC_RELAXED);
  }
  if (any) barrier();
}
bool noted(const Helper &h, u64 a, u32 how) {
  const u64 name = a >> 12 | h.run;
  for (u32 i = place(a);; i = (i + 1) % PAGES) {
    const u64 is = __atomic_load_n(&h.pages[i], __ATOMIC_SEQ_CST);
    if (is == name) return __atomic_load_n(&h.notes[i].words[how][a >> 9 & 7], __ATOMIC_SEQ_CST) >> (a >> 3 & 63) & 1;
    if (is >> 48 != h.run >> 48) return false;
  }
}

void note(Ctx *c, u64 a, u64 n, u32 how) {
  for (u64 word = a & ~7ull; word < a + n; word += 8) note(c, word, how);
}
void keep(Ctx *c, u64 a, u64 n) {
  if (OWNER.at.undo + n / 8 + 2 > UNDO) leave(c);
  if (OWNER.left) return;
  note(c, a, n, WRITTEN);
  if (OWNER.left) return;
  for (; n; ) {
    const u32 size = n < 8 ? n : 8;
    Old &old = OWNER.undo[OWNER.at.undo++];
    old = {a, 0, size};
    __builtin_memcpy(&old.value, M(a), size);
    a += size, n -= size;
  }
}
// The notes are by the whole address, of which an access in 32 bits only takes the lower half.
bool inside(const Helper &h, u64 a) { return a - LOWEST < h.memory; }
bool halted() { return read(halt); }
bool own(u64 a, u64 n) {
  const u64 base = (u64)(__UINTPTR_TYPE__)OWNER.stack;
  if (a - base <= STACK - n) return true;
  if (a < base + STACK && a + n > base) __builtin_trap();
  return false;
}
template<class T> T &frame(u64 a) {
  if (a - (u64)(__UINTPTR_TYPE__)OWNER.stack > STACK - sizeof(T)) __builtin_trap();
  return *(T *)M(a);
}
template<class T> const T *bounded(u64 a) {
  if (!inside(OWNER, a)) __builtin_trap();
  return (const T *)M(a);
}
// Where a copy stores: what is not its stack can be taken back. A call, so that the code around it stays as it was.
template <class T> __attribute__((noinline)) void store(Ctx *c, u64 a, T v) {
  Helper &h = OWNER;
  if (!own(a, sizeof(T))) {
    constexpr u32 size = sizeof v < 8 ? sizeof v : 8;
    if (!inside(h, a)) {
      leave(c);
    } else if (a & (size - 1) || h.at.undo + 2 > UNDO) {
      keep(c, a, sizeof v);
    } else if (!h.left) {
      for (u32 k = 0; k < sizeof v; k += 8) {
        note(c, a + k, WRITTEN);
        Old &old = h.undo[h.at.undo++];
        old = {a + k, 0, size};
        __builtin_memcpy(&old.value, M(a + k), size);
      }
    }
  }
  if (!h.left) *(T *)M(a) = v;
}
template <class T> struct Place {
  Ctx *c;
  u64 a;
  __attribute__((always_inline)) void operator=(T v) const { store<T>(c, a, v); }
};
template <class T> T seen(Ctx *c, u64 a) {
  if (!own(a, sizeof(T))) {
    if (!inside(OWNER, a)) return leave(c), T{};
    note(c, a, sizeof(T), READ);
  }
  return *(const T *)M(a);
}
// A load from memory the tick thread was seen to write. What it gave is compared when the list's turn comes.
template <class T> T look(Ctx *c, u64 a) {
  const T value = seen<T>(c, a);
  if (OWNER.at.looks == LOOKS) return leave(c), value;
  Look &look = OWNER.look[OWNER.at.looks++];
  look.at = a, look.size = sizeof value, look.undo = OWNER.at.undo, look.before = OWNER.mark[OWNER.now];
  __builtin_memcpy(look.value, &value, sizeof value);
  return value;
}
// Whether the memory of a look was changed by another than the helper: what it held when the helper wrote there first, or
// holds now, is not what the look gave
bool stale(const Helper &h, const Look &look) {
  u8 bytes[16];
  __builtin_memcpy(bytes, M(look.at), look.size);
  u32 found = 0; // bytes whose first write behind the look is known
  for (u32 i = look.undo; i < h.at.undo && found != (1u << look.size) - 1; ++i) {
    const Old &old = h.undo[i];
    if (old.at >= look.at + look.size || look.at >= old.at + old.size) continue;
    for (u32 k = 0; k < old.size; ++k) {
      const u64 at = old.at + k - look.at;
      if (at < look.size && !(found >> at & 1)) found |= 1u << at, bytes[at] = old.value >> k * 8;
    }
  }
  return __builtin_memcmp(bytes, look.value, look.size);
}
void undo(Helper &h, const Ends &to) {
  if (h.written < h.at.undo) h.written = h.at.undo;
  while (h.at.undo > to.undo) {
    const Old &old = h.undo[--h.at.undo];
    __builtin_memcpy(M(old.at), &old.value, old.size);
  }
  while (h.at.made > to.made) h.c.x[0] = h.made[--h.at.made], imp_free(&h.c);
  h.at = to;
}

void own_malloc(Ctx *c) {
  if (OWNER.at.made == HELD || c->x[0] != (__SIZE_TYPE__)c->x[0]) return leave(c);
  imp_malloc(c);
  if (!c->x[0]) return leave(c);
  OWNER.made[OWNER.at.made++] = c->x[0];
}
// Freed when the list's turn has come: until then the update may be taken back.
void own_free(Ctx *c) {
  if (OWNER.at.freed == HELD) return leave(c);
  if (c->x[0] && !inside(OWNER, c->x[0])) return leave(c);
  if (c->x[0]) OWNER.freed[OWNER.at.freed++] = c->x[0];
}
bool spans(Ctx *c, u64 a, u64 n) { return n < STACK && inside(OWNER, a) && inside(OWNER, a + n); }
void own_memmove(Ctx *c) {
  const u64 to = c->x[0], from = c->x[1], n = c->x[2];
  if (!spans(c, to, n) || !spans(c, from, n)) return leave(c);
  if (!own(from, n)) note(c, from, n, READ);
  if (!own(to, n)) keep(c, to, n);
  if (!OWNER.left) __builtin_memmove(M(to), M(from), n);
}
void own_memcpy(Ctx *c) { own_memmove(c); }
void own_memset(Ctx *c) {
  const u64 to = c->x[0], n = c->x[2];
  if (!spans(c, to, n)) return leave(c);
  if (!own(to, n)) keep(c, to, n);
  if (!OWNER.left) __builtin_memset(M(to), (int)c->x[1], n);
}

template <u64 address> void call(Ctx *);
Fn *copy_of(u64 f); // or leave
// A call through a pointer: the last ones are remembered.
void indirect(Ctx *c, u64 f) {
  static struct { u64 f; Fn *copy; } known[256];
  auto &last = known[f / 4 % 256];
  if (!last.copy || last.f != f) last = {f, copy_of(f)};
  last.copy(c);
}
// Updates the entities of a list. False where it stops before the end.
bool run(Helper &h, u32 i) {
  const u64 head = heads[i];
  Mark &mark = h.mark[h.now = i];
  mark = {h.at, 0, seen<u64>(&h.c, head)};
  while (mark.next != head) {
    if (read(halt)) return false;
    announce(h);
    const u64 node = mark.next, next = seen<u64>(&h.c, node);
    if (h.left) return false;
    for (u32 k = 0; k < WARM && inside(h, next - NODE + k); k += 64) __atomic_load_n(M(next - NODE + k), __ATOMIC_RELAXED);
    h.cursor = next;
    h.c.x[0] = node - NODE, h.c.x[1] = head, h.c.x[2] = (u64)(__UINTPTR_TYPE__)&h.cursor;
    h.c.sp = (u64)(__UINTPTR_TYPE__)h.stack + STACK - 1024;
    AHEAD[i].update(&h.c);
    if (h.left) return false;
    mark = {h.at, mark.updates + 1, h.cursor};
  }
  return true;
}
void part(void *i) {
  if (run(space, (u32)(__UINTPTR_TYPE__)i)) write(passed, (u32)(__UINTPTR_TYPE__)i + 1);
}
void *help(void *) {
  const u32 spin = logical_cores() > 4 ? SPIN : SPIN / 10;
  for (u32 idle = 0;;) {
    u32 posted = POSTED;
    if (__atomic_compare_exchange_n(&state, &posted, RUNNING, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
      // what the tick thread changes meanwhile can make no sense here, until this is told to stop
      for (u32 i = first; i < last && attempted(part, (void *)(__UINTPTR_TYPE__)i) && read(passed) > i; ++i) {}
      write(state, DONE);
      if (read(awaited)) wake(state);
      idle = 0;
    } else if (++idle >= spin) {
      write(asleep, 1);
      if (const u32 now = read(state); now != POSTED) sleep(state, now, -1);
      write(asleep, 0);
      idle = 0;
    }
  }
}

// Stops the helper. False if it had not begun.
bool stopped() {
  border_on = 0;
  u32 posted = POSTED;
  if (__atomic_compare_exchange_n(&state, &posted, SETTLED, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return false;
  write(halt, 1);
  for (u32 i = 0; read(state) != DONE; ++i) {
    if (i < SPIN) continue;
    write(awaited, 1);
    if (read(state) != DONE) sleep(state, RUNNING, 1000000);
    write(awaited, 0);
  }
  return true;
}

bool hire(Ctx *c) {
  static bool tried;
  if (helper || tried || logical_cores() < 3) return helper;
  tried = true;
  Room *const room = (Room *)malloc(sizeof(Room));
  void *thread;
  if (!room) return false;
  helper = &space;
  helper->undo = room->logs[0], helper->past = room->logs[1], helper->notes = room->notes;
  if (pthread_create(&thread, nullptr, help, nullptr)) free(room), helper = nullptr;
  return helper;
}
// Lets the helper begin with the lists from `from` on. False if this walk does without it: the last list is short, work
// was taken back lately, or another map's walk has the helper.
bool begin(Ctx *c, u64 walk, u64 width, u32 from, u32 to) {
  const u64 end = walk + AHEAD[to - 1].list * width;
  u64 node = end;
  for (u32 i = 0; i <= LEAST; ++i) if ((node = *(u64 *)M(node)) == end) return false;
  u32 idle = IDLE;
  if (!__atomic_compare_exchange_n(&state, &idle, CLAIMED, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return false;
  if ((rest && rest--) || !hire(c)) return write(state, IDLE), false;
  // Numbers from 1 to 65535: with each round of them the notes start empty.
  if (!(helper->run += 1ull << 48)) {
    __builtin_memset(helper->pages, 0, sizeof helper->pages), __builtin_memset(border_pages, 0, sizeof border_pages);
    helper->run = 1ull << 48;
  }
  Helper &h = *helper;
  if (h.written < h.at.undo) h.written = h.at.undo;
  if (h.written > h.wrote / 2) {
    Old *const log = h.past;
    h.past = h.undo, h.undo = log, h.wrote = h.written;
  }
  h.written = h.told = 0;
  for (u32 i = from; i < to; ++i) heads[i] = walk + AHEAD[i].list * width;
  tick = true, first = from, last = to, floor = {}, h.at = {}, h.left = false, h.paged = 0;
  h.c.tpidr = c->tpidr, h.c.fpcr = c->fpcr;
  h.memory = ((u64)__builtin_wasm_memory_size(0) << 16) - LOWEST - 16;
  write(halt, 0), write(passed, from);
  border_on = h.run >> 48;
  write(state, POSTED);
  if (read(asleep)) wake(state);
  return true;
}
// Whether this thread has work beside it
bool beside() { return tick && border_on; }
// Takes back all the helper has done of lists whose turn has not come.
void take_back() {
  if (stopped()) undo(*helper, floor), write(state, SETTLED);
  pause = pause < REST ? pause * 2 : REST, rest = pause;
}
// Called when the turn of the first list has come. Returns how many of its updates are done, and which one is next. The
// first that read what has changed since is taken back with all behind it.
u32 turn(u64 &next, Kept &kept) {
  const bool whole = read(passed) > first;
  if (!whole || first + 1 == last) if (!stopped()) return 0;
  Mark &mark = helper->mark[first];
  for (u32 i = floor.looks; i < mark.at.looks; ++i) {
    const Look &look = helper->look[i];
    if (!__builtin_memcmp(M(look.at), look.value, look.size) &&
        !border_near(look.at, look.size, WRITTEN)) continue;
    if (border_on) stopped();
    if (!stale(*helper, look)) continue;
    mark = look.before;
    break;
  }
  if (!border_on) undo(*helper, mark.at); // an update it left, or what it began of the next list
  const Ends before = floor;
  floor = mark.at; // nothing takes this back any more
  static Ctx c;
  for (u32 i = before.freed; i < floor.freed; ++i) c.x[0] = helper->freed[i], imp_free(&c);
  kept = floor.kept - before.kept, next = mark.next;
  const u32 updates = mark.updates;
  ++first, pause = 1;
  if (!border_on) write(state, SETTLED);
  return updates;
}
// Called when a list begins, and behind the last: the loop over the one before has read where it begins, so another walk
// may have the helper.
void next_list() {
  if (!tick) return;
  border_list = 0;
  if (read(state) != SETTLED) return;
  tick = false;
  static Ctx c;
  while (held) c.x[0] = later[--held], imp_free(&c);
  write(state, IDLE);
}
}

namespace {
bool noted(u64 a, u32 n, u32 how) {
  const u32 span = (a & 7) + n;
  return noted(*helper, a, how) || (span > 8 && noted(*helper, a + 8, how)) ||
         (span > 16 && noted(*helper, a + 16, how));
}
// Whether the helper's work had to be taken back, because it read or wrote what this thread is about to write
bool met(u64 a, u32 n) {
  if (!beside()) return false;
  const bool read = border_near(a, n, READ) && noted(a, n, READ), wrote = border_near(a, n, WRITTEN) && noted(a, n, WRITTEN);
  if (!(read || wrote)) return false;
  take_back();
  return true;
}
// A store of 1 to 16 bytes behind all before it and before all behind it
void store_between(u64 a, u32 n, v128 v) {
  if (a & ((n > 8 ? 8 : n) - 1)) {
    barrier();
    __builtin_memcpy(M(a), &v, n);
    return barrier();
  }
  switch (n) {
  case 1: return __atomic_store_n(M(a), (u8)v[0], __ATOMIC_SEQ_CST);
  case 2: return __atomic_store_n((u16 *)M(a), (u16)v[0], __ATOMIC_SEQ_CST);
  case 4: return __atomic_store_n((u32 *)M(a), (u32)v[0], __ATOMIC_SEQ_CST);
  case 16: __atomic_store_n((u64 *)M(a) + 1, v[1], __ATOMIC_SEQ_CST); // and the lower half
  default: __atomic_store_n((u64 *)M(a), v[0], __ATOMIC_SEQ_CST);
  }
}
}
extern "C" {
void border_crossed(void) {
  if (beside()) take_back();
}
int border_written(u64 a, u32 n) {
  if (!beside() || !noted(a, n, WRITTEN)) return 0;
  take_back();
  return 1;
}
// Looks before the store, so that the helper is not at what is about to go, and behind it, for when it came by in between
void border_store(u64 a, u32 n, v128 v) {
  met(a, n);
  store_between(a, n, v);
  if (border_on && met(a, n)) __builtin_memcpy(M(a), &v, n);
}
// Whether the tick thread's memory is freed later, because the helper may be at what it held
int border_freed(u64 a) {
  if (!beside()) return 0;
  if (held == HELD) return take_back(), 0;
  later[held++] = a;
  return 1;
}
}

// From here on for the copies
#undef CALL_RET
#undef CALL_PAD
#undef JUMP
#undef MEM
#undef AT
#define HERE c = &space.c
#define LEFT if (__builtin_expect(OWNER.left, 0)) return
#define OUT leave(c); return
#define CALL_RET(run, cond) run LEFT;
#define CALL_PAD CALL_RET
#define JUMP(a) { indirect(c, a); return; }
#define PUT(T, a, k) Place<T>{c, (a) + (k)}
#define OWN(T, a, k) frame<T>((a) + (k))
#define LOAD(T, a, k) (*bounded<T>((a) + (k)))
#define MEM LOAD
#define AT(T, a) bounded<T>(a)
#define guest_trap(...) __builtin_trap()
#define LOOKED(T, a, k) look<T>(c, (a) + (k))
#define LOOK_MEM LOOKED
#define SEEN(T, a, k) seen<T>(c, (a) + (k))
#define READ_MEM SEEN
#define guest_call indirect
// rt.h stores in these itself
#define stn(...) leave(c)
#define stx8(...) (leave(c), 1u)
#define stx16 stx8
#define stx32 stx8
#define stx64 stx8
#define stxp stx8
