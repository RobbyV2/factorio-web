#include <mimalloc.h>
#include <stdatomic.h>

#define MIB ((size_t)1 << 20)

// Keep temporary images and thread stacks out of long-lived object arenas.
__attribute__((constructor)) static void configure_arenas() {
  mi_option_set(mi_option_arena_max_object_size, 4096);
}

struct mi_subproc_s;
extern "C" {
bool __real__mi_arena_reserve(struct mi_subproc_s*, size_t, bool, mi_arena_id_t*);

// mimalloc normally doubles every eight reservations. Wasm linear memory
// cannot shrink. Grow more slowly after the first 24 arenas, leaving room
// for the full 16 GiB heap within mimalloc's 160 arena slots.
bool __wrap__mi_arena_reserve(struct mi_subproc_s* process, size_t bytes, bool large, mi_arena_id_t* id) {
  static atomic_uint requests;
  if (process == mi_subproc_main()._mi_subproc_id && id && mi_option_get(mi_option_arena_reserve)) {
    unsigned n = atomic_fetch_add_explicit(&requests, 1, memory_order_relaxed);
    if (n >= 24 && bytes <= 4 * MIB) {
      size_t size = (n < 56 ? 64 : n < 88 ? 128 : 256) * MIB;
      if (bytes + mi_arena_min_size() <= size && !mi_reserve_os_memory_ex(size, false, large, false, id))
        return true;
    }
  }
  return __real__mi_arena_reserve(process, bytes, large, id);
}
}
