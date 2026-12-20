#include <cassert>
#include <cstdint>

struct Ctx;
constexpr unsigned small = 4096;
constexpr uint64_t sites[] = {0};
#include "groups.h"

int main() {
  constexpr unsigned length = groups::Surface::width + 1;
  uint32_t refs[2 + length] = {0, length};
  for (unsigned i = 0; i < length; ++i) refs[i + 2] = i + 1;

  // The guest vector grows by one pointer before each constructor runs.
  uint64_t objects[length]{};
  struct {
    uint64_t prefix[7], first, last;
  } targets{};
  groups::Slice slice{0, 0, uintptr_t(&targets), 0, length, nullptr};
  groups::Budget budget;
  const auto initial = budget.available;
  unsigned char* claimed[length]{};
  {
    groups::Surface surface(budget, slice, refs);
    assert(surface.prepare());
    assert(groups::count(uintptr_t(&targets.first), sizeof(*objects)) == 0);
    assert(!surface.take(16));
    targets.first = uintptr_t(objects);
    for (unsigned i = 0; i < length; ++i) {
      targets.last = uintptr_t(objects + i + 1);
      if (i == 2) {
        // Exhausted reservations still consume the first attempt for this rank.
        const auto saved = surface.available;
        surface.available = 0;
        assert(!surface.take(128));
        surface.available = saved;
        assert(!surface.take(16));
        continue;
      }
      const auto bytes = i % 2 ? 96 : 16;
      auto* p = static_cast<unsigned char*>(surface.take(bytes));
      assert(p && uintptr_t(p) % 16 == 0 && mi_usable_size(p) >= bytes);
      assert(mi_heap_contains(surface.heap, p));
      assert(!surface.take(32));
      p[0] = i + 1;
      claimed[i] = p;
    }
  }
  assert(budget.available == initial);
  for (unsigned i = 0; i < length; ++i) {
    auto* p = claimed[i];
    if (!p) continue;
    assert(mi_heap_contains(mi_heap_main(), p) && p[0] == i + 1);
    mi_free(p);
  }
}
