#include <atomic>
#include <chrono>
#include <cstdio>
#include <memory>
#include <thread>
#include <vector>

constexpr int THREADS = 6, ROUNDS = 2000, TRIES = 200000;
constexpr auto relaxed = std::memory_order_relaxed;
static std::atomic<int> attempts, wrong, freed, started;
// External, or clang removes accesses.
std::atomic<int> count, last, want[2], turn, *names[] = {&count, &last};
volatile int state;

template <class F> static void crowd(int n, F f) {
  std::vector<std::thread> threads;
  for (int i = 0; i < n; i++) threads.emplace_back(f, i);
  for (auto &t : threads) t.join();
}

struct Shared {
  int seen[THREADS] = {};
  ~Shared() {
    for (const int s : seen) wrong += s != 1;
    ++freed;
  }
};

struct Table {
  int value[64];
  Table() {
    if (attempts++ < 2) throw 1;
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
    for (int &v : value) v = 7;
  }
};

__attribute__((noinline)) static const Table &table() {
  static const Table t;
  return t;
}

template <int N> static void statics() {
  static const auto made = std::make_unique<int>(N);
  wrong += *made != N;
  if constexpr (N > 0) statics<N - 1>();
}

// p and q name one object: the last load may reuse nothing.
__attribute__((noinline)) static bool reread(std::atomic<int> *p, std::atomic<int> *q) {
  const int a = p->load(relaxed), b = q->load(relaxed), c = p->load(relaxed);
  return a <= b && b <= c;
}
__attribute__((noinline)) static bool overwritten(std::atomic<int> *p, std::atomic<int> *q, int v) {
  p->store(v, relaxed);
  const int b = q->load(relaxed), c = p->load(relaxed);
  return b == v || c != v;
}

// Its loop closes only through the jump table.
__attribute__((noinline)) static int poll(const volatile int *state, int a, int b) {
  for (;;) switch (*state) {
      case 0: case 3: case 6: case 9: case 12: continue;
      case 1: return a * b;
      case 2: return a / b;
      case 4: return a ^ b;
      case 5: return a - b;
      case 7: return a << b;
      case 8: return a & ~b;
      case 10: return a % b;
      case 11: return a | b;
      case 13: return a >> b;
      case 14: return a + b;
      default: return 0;
    }
}

int main() {
  crowd(THREADS, [](int) {
    for (;;) try {
        for (const int v : table().value) wrong += v != 7;
        return statics<60>();
      } catch (int) {
      }
  });
  std::printf("statics: attempts %d, wrong %d\n", attempts.load(), wrong.load());

  static std::shared_ptr<Shared> objects[THREADS][ROUNDS];
  for (int r = 0; r < ROUNDS; r++) {
    const auto shared = std::make_shared<Shared>();
    for (auto &o : objects) o[r] = shared;
  }
  crowd(THREADS, [](int i) {
    for (++started; started < THREADS;) std::this_thread::yield();
    for (auto &o : objects[i]) {
      o->seen[i] = 1;
      if (const std::weak_ptr<Shared> weak = o; weak.lock() != o) ++wrong;
      o.reset();
    }
  });
  std::printf("owners: freed %d, wrong %d\n", freed.load(), wrong.load());

  crowd(2, [](int i) {
    for (int n = 1; n <= TRIES; n++) {
      if (i) count.store(n, relaxed);
      else wrong += !reread(&count, names[0]);
      wrong += !overwritten(&last, names[1], 2 * n + i);
    }
  });
  std::printf("one object: wrong %d\n", wrong.load());

  // Peterson's lock needs a store seen before the next load.
  static int total;
  crowd(2, [](int i) {
    for (int n = 0; n < TRIES; n++) {
      want[i] = 1;
      turn = !i;
      while (want[!i] && turn != i) {}
      total++;
      want[i] = 0;
    }
  });
  std::printf("lock: total %d\n", total);

  std::thread later([] {
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
    state = 14;
  });
  std::printf("poll: %d\n", poll(&state, 17, 5));
  later.join();
}
