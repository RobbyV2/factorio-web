// mimalloc as Emscripten configures it (tools/system_libs.py)
#define MI_ARENA_SLICE_SHIFT (12 + MI_SIZE_SHIFT)
#define MI_MAX_ALIGN_SIZE 8
#define MI_DEBUG 0
#include <mimalloc/types.h>

#include <algorithm>
#include <cstdint>
#include <cstring>

extern "C" {
#include <mimalloc/heap/subproc.h>

#include "bitmap.h"
mi_page_t* mi_arena_page_at_slice(mi_arena_t* arena, size_t slice);
}

extern "C" void fork_spans(uint64_t* free, size_t words) {
  static_assert(MI_ARENA_SLICE_SIZE == 32768 && MI_BFIELD_BITS == 64);
  memset(free, 0, words * sizeof(*free));
  mi_subproc_t* process = _mi_subproc_main();
  for (size_t i = 0; i < std::min<size_t>(process->arena_count, MI_MAX_ARENAS); i++) {
    mi_arena_t* a = process->arenas[i];
    if (!a) continue;
    size_t size = 0;
    uintptr_t start = uintptr_t(mi_arena_area(a, &size));
    if (!start || start % MI_ARENA_SLICE_SIZE || size != a->slice_count * MI_ARENA_SLICE_SIZE) continue;
    size_t first = start / MI_ARENA_SLICE_SIZE;
    if (first >= words * 64 || a->slice_count > words * 64 - first) continue;
    size_t chunks = a->slice_count / MI_BCHUNK_BITS;
    if (a->slice_count % MI_BCHUNK_BITS || mi_bbitmap_chunk_count(a->slices_free) != chunks) continue;
    size_t word = first / 64, shift = first % 64;
    for (size_t j = 0; j < chunks; j++) {
      for (auto& field : a->slices_free->chunks[j].bfields) {
        uint64_t bits = field.load(std::memory_order_acquire);
        free[word] |= bits << shift;
        if (shift) free[word + 1] |= bits >> (64 - shift);
        word++;
      }
    }
  }
}

// A free list copied while in use hands out live memory: the child leaves the old pages alone.
extern "C" void fork_disown() {
  mi_subproc_t* process = _mi_subproc_main();
  for (auto& count : process->heap_main.load()->abandoned_count) count = 0;
  for (size_t i = 0; i < std::min<size_t>(process->arena_count, MI_MAX_ARENAS); i++) {
    mi_arena_t* a = process->arenas[i];
    if (!a) continue;
    for (size_t slice = 0; slice < a->slice_count; slice++) {
      if (mi_bitmap_is_set(a->pages_main.pages, slice)) mi_arena_page_at_slice(a, slice)->xthread_free |= 1;
    }
    for (mi_bitmap_t* pages : a->pages_main.pages_abandoned) {
      if (!pages->chunk_count) continue;
      memset(&pages->chunkmap, 0, sizeof(pages->chunkmap));
      memset(pages->chunks, 0, pages->chunk_count * sizeof(pages->chunks[0]));
    }
  }
}
