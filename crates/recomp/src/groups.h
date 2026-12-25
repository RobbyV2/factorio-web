#pragma once
#include "archive.h"
#include <cerrno>
#include <cstdlib>
#include <mimalloc.h>

namespace groups {
extern "C" uint32_t* entity_references(const char*);
extern "C" uint32_t ui_memory_limit();

inline uint64_t count(uint64_t vector, unsigned width) {
  if (!mapped(vector, 16)) return UINT64_MAX;
  const auto first = load(vector), last = load(vector + 8);
  if (last < first || (last - first) % width || (last && !mapped(first, last - first))) return UINT64_MAX;
  return (last - first) / width;
}

// Only the first allocation in a recognized entity constructor gets a hint.
inline bool entity(uint64_t pc, uint64_t bytes) {
  if (!pc || pc > UINT32_MAX || !bytes || bytes > small) return false;
  constexpr auto mask = sizeof(sites) / sizeof(*sites) - 1;
  for (auto i = ((pc >> 2) ^ (pc >> 13)) & mask; sites[i]; i = (i + 1) & mask)
    if (sites[i] == ((pc << 16) | bytes)) return true;
  return false;
}

// The queue is read before the entities. Record its slice of the reference
// table and use it only while the corresponding surface is being loaded.
struct Capture {
  uint64_t map, vector, targets = 0, surface = 0, first = UINT64_MAX;

  Capture(uint64_t m, uint64_t v) : map(m), vector(v) {
    if (!mapped(map, 0x100) || !mapped(vector, 16)) return;
    // Older maps can register targets by explicit ID instead of appending.
    if ((load(map + 0x18) >> 48) < 2) return;
    targets = load(map + 0x28);
    surface = load(map + 0xf8);
    if (surface && mapped(targets, 0x60)) first = count(targets + 0x50, 24);
  }
};

struct Slice {
  uint64_t map, surface, targets;
  uint32_t start, length;
  Slice* next;
};

struct Budget {
  size_t available = 16u << 20;

  template<class T> T* array(size_t n) {
    if (!n || n > available / sizeof(T)) return nullptr;
    auto* p = static_cast<T*>(mi_calloc(n, sizeof(T)));
    if (!p) return nullptr;
    const auto charge = mi_usable_size(p);
    if (!admit(charge, available)) {
      mi_free(p);
      return nullptr;
    }
    available -= charge;
    return p;
  }

  void release(void* p) {
    if (p) {
      available += mi_usable_size(p);
      mi_free(p);
    }
  }
};

struct Surface {
  // A window groups nearby update ranks. Every returned pointer remains
  // an independent, aligned allocation with the normal free/realloc ABI.
  static constexpr unsigned width = 32;
  struct Block {
    Block* next;
    size_t bytes;
    void* slots[width];
  };
  struct Window {
    Block* first;
    uint32_t used;
  };

  Budget& metadata;
  const Slice& slice;
  const uint32_t* ids;
  const unsigned windows;
  Window* directory = nullptr;
  uint32_t* index = nullptr;
  unsigned mask = 0;
  mi_heap_t* heap = nullptr;
  size_t available = 16u << 20;

  Surface(Budget& budget, const Slice& s, const uint32_t* refs)
      : metadata(budget), slice(s), ids(refs + 2 + s.start), windows((s.length + width - 1) / width) {}
  Surface(const Surface&) = delete;
  Surface& operator=(const Surface&) = delete;

  unsigned slot(uint32_t id) const {
    unsigned i = (id * 0x9e3779b9u ^ (id >> 16)) & mask;
    for (unsigned n = 0; n < 64; ++n, i = (i + 1) & mask)
      if (!index[i] || ids[index[i] - 1] == id) return i;
    return UINT32_MAX;
  }

  bool prepare() {
    unsigned capacity = 1;
    while (capacity < slice.length * 2) capacity *= 2;
    mask = capacity - 1;
    index = metadata.array<uint32_t>(capacity);
    if (!index) return false;
    for (unsigned rank = 0; rank < slice.length; ++rank) {
      const auto i = slot(ids[rank]);
      if (i == UINT32_MAX || index[i]) return false;
      index[i] = rank + 1;
    }
    directory = metadata.array<Window>(windows);
    if (directory) heap = mi_heap_new();
    return heap != nullptr;
  }

  void* take(size_t bytes) {
    const auto id = count(slice.targets + 0x38, 8);
    if (!id || id > UINT32_MAX) return nullptr;
    const auto i = slot(uint32_t(id));
    if (i == UINT32_MAX || !index[i]) return nullptr;
    const auto rank = index[i] - 1, lane = rank % width;
    auto& window = directory[rank / width];
    if (attempted(window.used, lane)) return nullptr;
    window.used = mark(window.used, lane);
    Block* b = window.first;
    while (b && b->bytes != bytes) b = b->next;
    if (!b) {
      if (bytes > available) return nullptr;
      b = metadata.array<Block>(1);
      if (!b) return nullptr;
      b->next = window.first;
      window.first = b;
      b->bytes = bytes;
      const auto left = slice.length - (rank - lane);
      for (unsigned j = 0; j < width && j < left && bytes <= available; ++j) {
        if (j != lane && attempted(window.used, j)) continue;
        void* p = mi_heap_malloc_aligned(heap, bytes, 16);
        if (!p) break;
        const auto charge = mi_usable_size(p);
        if (!admit(charge, available)) {
          mi_free(p);
          break;
        }
        b->slots[j] = p;
        available -= charge;
      }
    }
    void* p = b->slots[lane];
    if (p) {
      b->slots[lane] = nullptr;
      available += mi_usable_size(p);
    }
    return p;
  }

  ~Surface() {
    metadata.release(index);
    if (!directory) return;
    for (unsigned i = 0; i < windows; ++i) {
      auto* b = directory[i].first;
      while (b) {
        for (auto* p : b->slots) if (p) mi_free(p);
        auto* next = b->next;
        metadata.release(b);
        b = next;
      }
    }
    metadata.release(directory);
    // Delete transfers claimed blocks to the backing heap.
    if (heap) mi_heap_delete(heap);
  }
};

struct Layout {
  Budget metadata;
  const char* path = nullptr;
  uint32_t* refs = nullptr;
  Slice* lists = nullptr;
  Surface* current = nullptr;
  unsigned accepted = 0;

  void add(const Capture& c) {
    if (c.first > UINT32_MAX || accepted >= 4096) return;
    const auto length = count(c.vector, 8);
    if (!length || length > (1u << 20) || count(c.targets + 0x50, 24) != c.first + length) return;
    if (path) {
      const int saved = errno;
      refs = entity_references(path);
      errno = saved;
      path = nullptr;
    }
    if (!refs || c.first + length > refs[1]) return;
    auto* list = metadata.array<Slice>(1);
    if (!list) return;
    *list = {c.map, c.surface, c.targets, uint32_t(c.first), uint32_t(length), lists};
    lists = list;
    ++accepted;
  }

  template<class Run> void surface(uint64_t object, uint64_t map, Run run) {
    Slice* s = lists;
    while (s && (object != s->surface || map != s->map)) s = s->next;
    if (!s || !object || !mapped(map, 0x30) || load(map + 0x28) != s->targets) return run();
    s->surface = 0;
    {
      Surface active(metadata, *s, refs);
      if (active.prepare()) {
        Reset<Surface*> outer{current, nullptr};
        current = &active;
        return run();
      }
    }
    // Release any partial index before the ordinary load.
    run();
  }

  ~Layout() {
    while (lists) {
      auto* next = lists->next;
      metadata.release(lists);
      lists = next;
    }
    std::free(refs);
  }
};
} // namespace groups
