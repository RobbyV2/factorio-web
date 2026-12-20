// Count both sides of every conditional branch. `fw branches` passes each condition through count_branch.
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {
// Threads count without synchronization: a lost count changes a hint at most.
uint64_t counts[1u << 21][2];

struct Writer {
  Writer() {
    std::atexit([] {
      const auto* path = std::getenv("RECORD_BRANCHES");
      auto* file = path && *path ? std::fopen(path, "wb") : nullptr;
      if (!file || std::fwrite(counts, sizeof(counts), 1, file) != 1 || std::fclose(file)) {
        std::fputs("RECORD_BRANCHES: cannot write the branch profile\n", stderr);
        std::abort();
      }
    });
  }
} writer;
} // namespace

extern "C" __attribute__((export_name("count_branch"), noinline)) uint32_t count_branch(uint32_t taken, uint32_t branch) {
  ++counts[branch][taken != 0];
  return taken;
}
