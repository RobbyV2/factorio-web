// Record unresolved indirect calls only on the thread running the simulation.
#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include "placement.h"

struct Ctx;
extern "C" void real_tick(Ctx*);
extern "C" void __real_guest_call(Ctx*, uint64_t);

namespace {
struct Edge {
  uint64_t target;
  uint32_t pc, hits;
};
static_assert(sizeof(Edge) == 16);
constexpr unsigned capacity = 1u << 16;
Edge edges[capacity];
uint64_t ticks;
thread_local Ctx* current;

[[noreturn]] void fail(const char* why) {
  std::fprintf(stderr, "RECORD_CALLS: %s\n", why);
  std::abort();
}

// One little-endian tick count, then 16-byte records sorted by return PC and target.
void save() {
  auto* end = std::remove_if(edges, edges + capacity, [](Edge e) { return !e.hits; });
  std::sort(edges, end, [](Edge a, Edge b) {
    return a.pc == b.pc ? a.target < b.target : a.pc < b.pc;
  });
  const auto* path = std::getenv("RECORD_CALLS");
  if (!path || !*path) fail("missing output path");
  auto* file = std::fopen(path, "wb");
  if (!file) fail("cannot open call profile");
  const size_t n = end - edges;
  if (std::fwrite(&ticks, sizeof(ticks), 1, file) != 1 ||
      std::fwrite(edges, sizeof(Edge), n, file) != n || std::fclose(file))
    fail("cannot write call profile");
}

bool start() {
  static std::atomic<bool> claimed{};
  if (claimed.exchange(true, std::memory_order_relaxed)) return false;
  if (std::atexit(save)) fail("cannot register call profile writer");
  return true;
}

void count(uint64_t target) {
  // The first member of Ctx is the guest register array. BLR publishes x30 before lookup.
  uint64_t pc;
  std::memcpy(&pc, reinterpret_cast<const unsigned char*>(current) + 30 * sizeof(pc), sizeof(pc));
  if (pc > UINT32_MAX) fail("return address exceeds 32 bits");
  const auto hash = (uint32_t(pc) * 0x9e3779b1u) ^ (uint32_t(target) * 0x85ebca77u);
  unsigned i = hash >> 16;
  for (unsigned n = 0; n < capacity; ++n, i = (i + 1) & (capacity - 1)) {
    auto& e = edges[i];
    if (!e.hits) {
      e = {target, uint32_t(pc), 1};
      return;
    }
    if (e.pc == pc && e.target == target) {
      if (++e.hits == 0) fail("edge count exceeds 32 bits");
      return;
    }
  }
  fail("call profile full (65536 distinct edges)");
}
} // namespace

extern "C" void wrap_tick(Ctx* c) {
  const int saved = errno;
  thread_local const bool owner = start();
  struct Restore {
    Ctx* old;
    ~Restore() { current = old; }
  } restore{current};
  if (owner) {
    if (!restore.old) ++ticks;
    current = c;
  }
  errno = saved;
  real_tick(c);
}

extern "C" void __wrap_guest_call(Ctx* c, uint64_t target) {
  if (current && current == c) count(target);
  __real_guest_call(c, target);
}
