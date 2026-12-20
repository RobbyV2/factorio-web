#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>

struct Noisy {
  int id;
  ~Noisy() { std::printf("unwound %d\n", id); }
};

__attribute__((noinline)) static int thrower(int n) {
  Noisy a{n};
  if (n == 0) throw std::runtime_error("bottom " + std::to_string(n));
  return thrower(n - 1) + 1;
}

thread_local std::vector<int> per_thread{1, 2, 3};

// leaves the runtime's qsort, which called it, at its one comparison
static int refuse(const void *a, const void *b) { throw *static_cast<const int *>(a) + *static_cast<const int *>(b); }

int main() {
  try {
    thrower(3);
  } catch (const std::exception &e) {
    std::printf("caught %s\n", e.what());
  }
  try {
    throw 7;
  } catch (int v) {
    std::printf("int %d, vector %zu\n", v, per_thread.size());
  }
  int v[] = {20, 22};
  try {
    std::qsort(v, 2, sizeof *v, refuse);
  } catch (int sum) {
    std::printf("qsort threw %d\n", sum);
  }
  return 0;
}
