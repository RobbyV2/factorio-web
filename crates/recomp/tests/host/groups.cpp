#include <cassert>
#include <cstdint>

struct Ctx;
constexpr unsigned small = 4096;
constexpr uint64_t sites[] = {0};
#define intercept_factory load_factory
#define delegate_factory original_factory
#define intercept_package open_package
#define delegate_package original_package
#define intercept_chunked open_chunked
#define delegate_chunked original_chunked
#include "groups.h"

// Stand-ins for the translated functions. A corrupt save leaves them as a guest exception.
struct Ctx {
  uint64_t x[31];
};
extern "C" uint32_t* groups::entity_references(const char*) { return nullptr; }
extern "C" void original_package(Ctx*) {}
extern "C" void original_chunked(Ctx*) {}
extern "C" void original_factory(Ctx*) {
  assert(groups::archive);
  throw 1;
}

template <class F>
void fails(F load) {
  bool thrown = false;
  try {
    load();
  } catch (int) {
    thrown = true;
  }
  assert(thrown);
}

void failed_loads_leave_no_pointers() {
  char name[] = "save.zip";
  uint64_t path[2] = {uintptr_t(name), 8};
  Ctx c{};
  c.x[1] = uintptr_t(path);
  fails([&] { groups::load_factory(&c); });
  assert(!groups::archive);

  uint64_t map[6]{}, targets[12]{};
  map[5] = uintptr_t(targets);
  groups::Layout layout;
  layout.refs = static_cast<uint32_t*>(std::calloc(3, 4));
  layout.refs[1] = layout.refs[2] = 1;
  layout.lists = layout.metadata.array<groups::Slice>(1);
  *layout.lists = {uintptr_t(map), 7, uintptr_t(targets), 0, 1, nullptr};
  fails([&] {
    layout.surface(7, uintptr_t(map), [&] {
      assert(layout.current);
      throw 1;
    });
  });
  assert(!layout.current);
}

int main() {
  failed_loads_leave_no_pointers();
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
