// Only placement changes. The game keeps its normal construction and update order.
#include <cstdint>
#include <mimalloc.h>
#ifdef RECORD
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
#endif
#include "placement.h"

extern "C" {
struct Ctx;
void real_load(Ctx*);
void real_new(Ctx*);
void __real_imp_malloc(Ctx*);
void __real_imp_free(Ctx*);
}

#include "archive.h"
#ifdef ENTITY_LAYOUT
#include <emscripten/heap.h>
#include "groups.h"
#endif

namespace {
using Word = uint64_t;
using groups::arg;

#ifndef RECORD
// The allocation result goes in x0, the first word of the guest context.
void allocated(Ctx* c, void* p) {
  const Word address = reinterpret_cast<uintptr_t>(p);
  std::memcpy(c, &address, sizeof(address));
}
#endif

#ifdef ENTITY_LAYOUT
bool room() {
  // A user cap takes precedence over speculative reservations.
  constexpr size_t headroom = 128u << 20;
  return !groups::ui_memory_limit() && emscripten_get_heap_size() + headroom <= emscripten_get_heap_max();
}
#endif

struct History {
#ifdef ENTITY_LAYOUT
  groups::Layout layout;
#endif
  uint64_t ring[32]{}, key = 0, caller = 0;
  unsigned index = 0;
#ifdef RECORD
  struct Event {
    uint64_t key;
    uint32_t size;
    uint32_t alive;
  };
  std::vector<Event> events;
  std::unordered_map<Word, size_t> active;
  bool finalizing = false;
#elif defined(TEMPORARY_HEAP)
  mi_heap_t* heap = mi_heap_new();
  ~History() { if (heap) mi_heap_delete(heap); }
#endif

  uint64_t push(Word pc, bool freeing) {
    uint64_t incoming = ((pc << 1) | freeing) * 0x9e3779b97f4a7c15ull;
    key = roll(key, ring[index], incoming);
    ring[index] = incoming;
    index = (index + 1) % 32;
    return key;
  }
};

// Only the loader thread predicts. A cross-thread release during recording
// leaves a conservative survivor. Repeated addresses never name old objects.
thread_local History* history;
template <class T>
struct Reset {
  T& slot;
  T old;
  ~Reset() { slot = old; }
};
} // namespace

extern "C" void wrap_load(Ctx* c) {
#ifdef RECORD
  if (history) return real_load(c);
  history = new History;
  real_load(c);
  // Label survivors through setup, but predict only the allocations made by load.
  if (history) history->finalizing = true;
#else
  History local;
#ifdef ENTITY_LAYOUT
  local.layout.path = groups::current_archive(c);
#endif
  Reset<History*> restore{history, history};
  history = &local;
  real_load(c);
#endif
}

#ifdef ENTITY_LAYOUT
extern "C" void real_active(Ctx*);
extern "C" void wrap_active(Ctx* c) {
  if (!history || arg(c, 30) != active_return) return real_active(c);
  auto& layout = history->layout;
  if ((!layout.path && !layout.refs) || !room()) return real_active(c);
  groups::Capture capture(arg(c, 0), arg(c, 1));
  real_active(c);
  if (arg(c, 30) == active_return) layout.add(capture);
}

extern "C" void real_surface(Ctx*);
extern "C" void wrap_surface(Ctx* c) {
  if (!history) return real_surface(c);
  if (history->layout.current) {
    Reset<History*> restore{history, history};
    history = nullptr;
    real_surface(c);
    return;
  }
  if (arg(c, 30) != surface_return || !history->layout.lists || !room()) return real_surface(c);
  history->layout.surface(arg(c, 0), arg(c, 1), [&] { real_surface(c); });
}
#endif

#ifdef RECORD
extern "C" void real_tick(Ctx*);
extern "C" void wrap_tick(Ctx* c) {
  if (auto* h = history) {
    history = nullptr;
    const auto* path = getenv("RECORD_PLACEMENT");
    auto* file = path ? fopen(path, "wb") : nullptr;
    if (!file || fwrite(h->events.data(), sizeof(History::Event), h->events.size(), file) != h->events.size() ||
        fclose(file)) {
      perror("writing allocation profile");
      abort();
    }
    delete h;
  }
  real_tick(c);
}
#endif

// Attribute the allocation to the caller of operator new, retaining the
// original operator, including its failure handler and guest stack writes.
extern "C" void wrap_new(Ctx* c) {
  auto* h = history;
  if (!h) return real_new(c);
  Reset<Word> restore{h->caller, h->caller};
  h->caller = arg(c, 30);
  real_new(c);
}

extern "C" void __wrap_imp_malloc(Ctx* c) {
  auto* h = history;
  if (!h) return __real_imp_malloc(c);
  const auto size = arg(c, 0);
#if defined(RECORD) || defined(TEMPORARY_HEAP)
  const auto key = h->push(h->caller ? h->caller : arg(c, 30), false) ^ (size * 0x94d049bb133111ebull);
#endif
#ifdef RECORD
  __real_imp_malloc(c);
  if (!h->finalizing && arg(c, 0) && size && size <= small) {
    h->active[arg(c, 0)] = h->events.size();
    h->events.push_back({key, uint32_t(size), 1});
  }
#else
#ifdef ENTITY_LAYOUT
  if (auto* surface = h->layout.current; surface && groups::entity(h->caller, size) &&
      groups::load(surface->slice.map + 0x28) == surface->slice.targets) {
    if (void* p = surface->take(size)) {
      allocated(c, p);
      return;
    }
  }
#endif
#ifdef TEMPORARY_HEAP
  if (h->heap && key && size && size <= small) {
    const size_t mask = sizeof(keys) / sizeof(*keys) - 1;
    for (size_t i = key & mask; keys[i]; i = (i + 1) & mask) {
      if (keys[i] != key) continue;
      if (void* p = mi_heap_malloc_aligned(h->heap, size, 16)) {
        allocated(c, p);
        return;
      }
      break;
    }
  }
#endif
  __real_imp_malloc(c);
#endif
}

extern "C" void __wrap_imp_free(Ctx* c) {
#if defined(RECORD) || defined(TEMPORARY_HEAP)
  if (auto* h = history; h && arg(c, 0)) {
    h->push(arg(c, 30), true);
#ifdef RECORD
    auto it = h->active.find(arg(c, 0));
    if (it != h->active.end()) {
      h->events[it->second].alive = 0;
      h->active.erase(it);
    }
#endif
  }
#endif
  __real_imp_free(c);
}
