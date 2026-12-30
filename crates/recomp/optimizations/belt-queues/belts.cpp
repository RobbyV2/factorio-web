#include "rt.h"

namespace {
constexpr u32 LIMIT = 4096, QUEUES = 3;
u64 address(const void *p) { return (__UINTPTR_TYPE__)p; }
u64 count(u64 m) { return (MEM(U64, m, 48) - MEM(U64, m, 40)) / 8; }
bool fits(u64 groups, u32 n) { return groups >= 4ull * n && groups <= LIMIT; }

// TransportLineManager::update reads only the map, group range, output range and atomic cursor.
struct alignas(64) Queue {
  u64 unused, map, pad[3], first, last, gap[10], output, end, rest[5], next;
  alignas(64) u64 groups[LIMIT];
};
static_assert(__builtin_offsetof(Queue, next) == 192);
Queue queues[QUEUES];
_Atomic(u64) active;
u32 workers;

bool split(u64 m, u32 n) {
  const u64 total = count(m), list = MEM(U64, m, 40);
  if (!fits(total, n)) return false; // prepare can remerge groups
  u64 lines = 0, largest = 0;
  for (u32 i = 0; i < total; ++i) {
    const u64 group = MEM(U64, list + 8 * i, 0);
    if (MEM(U32, group, 56) != i) return false;
    const u64 size = MEM(U64, group, 64);
    lines += size;
    if (size > largest) largest = size;
  }
  const u64 share = lines / n, large = share / 3, medium = share / 12;
  if (share < 128 || largest < medium) return false;
  u64 output = MEM(U64, m, 136);
  for (Queue &q : queues) {
    q.map = MEM(U64, m, 8);
    q.first = q.last = address(q.groups);
    q.output = output;
    output += 56 * n;
    q.end = output;
    q.next = 0;
  }
  // Each queue keeps group order, so the game's merge sees one sorted stream per worker and queue.
  for (u32 i = 0; i < total; ++i) {
    const u64 group = MEM(U64, list + 8 * i, 0), size = MEM(U64, group, 64);
    Queue &q = queues[size >= large ? 0 : size >= medium ? 1 : 2];
    MEM(U64, q.last, 0) = group;
    q.last += 8;
  }
  workers = n;
  return true;
}
}

extern "C" {
void wrap__ZN20TransportLineManager7prepareE7MapTickj(Ctx *c, Fn *game) {
  const u64 m = c->x[0], ret = c->x[30], sp = c->sp;
  const u32 n = c->x[2];
  if (active == m) active = 0; // a previous stage left by exception
  if (n < 8 || !fits(count(m), n) || active) return game(c);
  c->x[2] = n * QUEUES; // prepare uses the count only to size the output vector
  game(c);
  if (c->x[30] != ret || c->sp != sp || MEM(U64, m, 144) - MEM(U64, m, 136) != 56 * n * QUEUES) return;
  // Menu scenes can update a second map while the first uses the queues.
  u64 idle = 0;
  if (__c11_atomic_compare_exchange_strong(&active, &idle, ~0ull, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
    active = split(m, n) ? m : 0;
}

void wrap__ZN20TransportLineManager6updateEj(Ctx *c, Fn *game) {
  if (active != c->x[0]) return game(c);
  const u64 worker = c->x[1], ret = c->x[30], sp = c->sp;
  for (Queue &q : queues) {
    if (q.first == q.last) continue;
    c->x[0] = address(&q);
    c->x[1] = worker;
    game(c);
    if (c->x[30] != ret || c->sp != sp) return;
  }
}

void wrap__ZN20TransportLineManager6finishEv(Ctx *c, Fn *game) {
  const u64 m = c->x[0];
  if (active == m) {
    __atomic_store_n(AT(u64, m + 192), count(m) + workers, __ATOMIC_SEQ_CST);
    active = 0;
  }
  game(c);
}
}
