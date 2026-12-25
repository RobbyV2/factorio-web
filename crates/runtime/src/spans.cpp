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

extern "C" size_t fork_spans(uint64_t (*out)[2], size_t room, uint64_t end) {
  constexpr uint64_t step = 4 << 20;
  size_t n = 0;
  auto copy = [&](uint64_t from, uint64_t to) {
    for (; from < to; from = out[n++][1]) {
      if (n && out[n - 1][1] == from && out[n - 1][1] - out[n - 1][0] < step) from = out[--n][0];
      out[n][0] = from;
      out[n][1] = std::min(to, from + step);
    }
  };
  uint64_t done = 0;
  // Arenas lie in no particular order.
  mi_subproc_t* process = _mi_subproc_main();
  mi_arena_t* arenas[MI_MAX_ARENAS];
  size_t count = 0;
  for (size_t i = 0; i < std::min<size_t>(process->arena_count, MI_MAX_ARENAS); i++) {
    mi_arena_t* a = process->arenas[i];
    size_t size = 0;
    if (!a || !mi_arena_area(a, &size) || size != a->slice_count * MI_ARENA_SLICE_SIZE) continue;
    if (mi_bbitmap_chunk_count(a->slices_free) != (a->slice_count + MI_BCHUNK_BITS - 1) / MI_BCHUNK_BITS) continue;
    arenas[count++] = a;
  }
  auto start = [](mi_arena_t* a) { return uint64_t(uintptr_t(mi_arena_area(a, nullptr))); };
  std::sort(arenas, arenas + count, [&](auto a, auto b) { return start(a) < start(b); });
  for (size_t i = 0; i < count; i++) {
    for (size_t slice = 0; slice < arenas[i]->slice_count; slice++) {
      if (!mi_bbitmap_is_setN(arenas[i]->slices_free, slice, 1)) continue;
      uint64_t at = start(arenas[i]) + slice * MI_ARENA_SLICE_SIZE;
      if (n + 2 + (end - done) / step >= room) break;
      copy(done, at);
      done = at + MI_ARENA_SLICE_SIZE;
    }
  }
  copy(done, end);
  return n;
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
