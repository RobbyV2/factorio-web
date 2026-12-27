#include <mimalloc.h>
#include <stdatomic.h>

#define MIB ((size_t)1 << 20)

extern "C" bool rare_walks(void);
extern "C" bool slower_growth(void);

// keeps images and thread stacks out of long-lived arenas
__attribute__((constructor)) static void configure_arenas() {
  mi_option_set(mi_option_arena_max_object_size, 4096);
  // The default, 10,000, stalls a tick for 1 to 3 ms on a large save.
  if (rare_walks()) mi_option_set(mi_option_generic_collect, 1000000);
}

struct mi_subproc_s;
extern "C" {
bool __real__mi_arena_reserve(struct mi_subproc_s*, size_t, bool, mi_arena_id_t*);

// Wasm memory cannot shrink, and mimalloc has 160 arena slots for 16 GiB.
bool __wrap__mi_arena_reserve(struct mi_subproc_s* process, size_t bytes, bool large, mi_arena_id_t* id) {
  static atomic_uint requests;
  if (slower_growth() && process == mi_subproc_main()._mi_subproc_id && id && mi_option_get(mi_option_arena_reserve)) {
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
