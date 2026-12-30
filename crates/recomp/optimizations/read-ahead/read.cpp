#include "rt.h"

namespace {
constexpr u32 SLOTS = 1024, LINES = 512;
constexpr u32 GROUPS = 2, ACCESSES = 8192, READS = 192 * 1024;
struct Block {
  u64 epoch, first, second, learned, used;
  u32 count;
};
Block blocks[SLOTS];
u32 lines[SLOTS][LINES], seen[2048];
u64 map, tick, epoch, serial, retired;
u64 first, pages_, kind;
u32 slot, length, cursor, groups, sampled, left, reads, previous, run;
Block *recording;
bool busy;

void begin(u64 world, u64 now) {
  u64 version = __atomic_load_n(&retired, __ATOMIC_RELAXED);
  if (world != map || serial != version || (now != tick && now != tick + 1)) {
    ++epoch;
    map = world;
    serial = version;
    cursor = 0;
  } else if (now == tick) {
    return;
  } else if (!sampled || cursor >= groups) {
    cursor = 0;
  }
  tick = now;
  groups = sampled = length = 0;
  left = ACCESSES;
  reads = READS;
  recording = nullptr;
  pages_ = __builtin_wasm_memory_size(0);
}

__attribute__((noinline)) u8 *note(u8 *p, u32 offset) {
  if (!left || recording->count == LINES) return p;
  --left;
  const u64 last_ = ((u64)(__UINTPTR_TYPE__)p + offset) & ~63ull, span_ = 0;
  if (!(CAN_READ) || last_ >> 38) return p;
  u32 line = last_ >> 6;
  u32 &recent = seen[line * 0x9e3779b1u >> 21];
  if (recent == line) return p;
  recent = line;
  run = line == previous + 1 ? run + 1 : 0;
  previous = line;
  if (run < 2 || !(run & 1)) lines[slot][recording->count++] = line;
  return p;
}

// A second consecutive match rejects most groups broken up by construction.
void start(u64 second) {
  Block &b = blocks[slot];
  const u32 index = groups++;
  if (b.epoch == epoch) {
    if (b.used == tick) return;
    if (b.first == first && b.second == second && tick - b.learned < 1024) {
      b.used = tick;
      if (b.count >= 24 && reads >= b.count) {
        reads -= b.count;
        // Checked by note. Wasm memory can only grow.
#pragma clang loop unroll_count(8)
        for (u32 i = 0; i < b.count; ++i)
          (void)__atomic_load_n((volatile u8 *)M((u64)lines[slot][i] << 6), __ATOMIC_RELAXED);
      }
      if (tick - b.learned < 512) return;
    } else if (b.first != first && tick - b.used <= 1) return;
  }
  if (index < cursor || sampled == GROUPS || !left) return;
  cursor = index + 1;
  ++sampled;
  b = {epoch, first, second, tick, tick, 0};
  recording = &b;
  previous = 0;
  __builtin_memset(seen, 0, sizeof seen);
}

inline void visit(Ctx *c, Fn *real, Fn *sample) {
  if (c != &guest_registers || !map || busy) return real(c);
  const u64 entity = c->x[0], type = (u64)(__UINTPTR_TYPE__)real;
  const u32 hash = ((entity >> 4) * 0x9e3779b97f4a7c15ull) >> 32;
  // Address-based boundaries survive insertions earlier in the list.
  if (type != kind || !length || length == 64 || !(hash & 31)) {
    kind = type;
    length = 1;
    first = entity;
    slot = hash >> 22;
    recording = nullptr;
  } else if (++length == 2) {
    start(entity);
  }
  if (!recording || !left || recording->count == LINES) return real(c);
  struct Scope { ~Scope() { busy = false; } } scope;
  busy = true;
  sample(c);
}
}

extern "C" void wrap__ZN3MapD2Ev(Ctx *c, Fn *real) {
  __atomic_fetch_add(&retired, 1, __ATOMIC_RELAXED);
  real(c);
}

extern "C" void wrap__ZN7Surface6updateEv(Ctx *c, Fn *real) {
  if (c == &guest_registers && !busy) {
    const u64 world = MEM(U64, c->x[0], 208);
    begin(world, MEM(U64, world, 392));
    length = 0;
  }
  real(c);
}

#undef PRIMARY_CACHE
#define PRIMARY_CACHE(key, size) 0
#undef MEM
// Leave the offset on the memory instruction, including at the end of memory32.
#define OBSERVE(T, a, k) (*(T *)(note(M(a), k) + (k)))
#define MEM OBSERVE
SAMPLES
