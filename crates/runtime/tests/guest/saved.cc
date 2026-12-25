// Values in all of x19-x28 and d8-d15 across every way control leaves a call: returns, exceptions through several
// frames, longjmp, threads that end early, and callbacks the C library makes.
#include <csetjmp>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <pthread.h>

typedef uint64_t u64;
#define OPAQUE(x) ({ auto v_ = (x); __asm__ volatile("" : "+r"(v_)); v_; })

// ten integers and eight doubles made from a seed, and what they fold to
#define LIVE(s) \
  u64 s_ = OPAQUE(u64(s)), a0 = OPAQUE(s_ * 3 + 1), a1 = OPAQUE(s_ ^ 0x55), a2 = OPAQUE(s_ + 7), a3 = OPAQUE(s_ << 9), \
      a4 = OPAQUE(~s_), a5 = OPAQUE(s_ * s_), a6 = OPAQUE(s_ >> 1), a7 = OPAQUE(s_ * 31), a8 = OPAQUE(s_ - 99); \
  double d0 = some(s_ + 1), d1 = some(s_ + 2), d2 = some(s_ + 3), d3 = some(s_ + 4), d4 = some(s_ + 5), \
         d5 = some(s_ + 6), d6 = some(s_ + 7), d7 = some(s_ + 8)
#define BITS(d) __builtin_bit_cast(u64, d)
#define FOLD \
  ((((((((((((((((((s_ * 7 + a0) * 7 + a1) * 7 + a2) * 7 + a3) * 7 + a4) * 7 + a5) * 7 + a6) * 7 + a7) * 7 + a8) * 7 + BITS(d0)) * 7 + \
           BITS(d1)) * 7 + BITS(d2)) * 7 + BITS(d3)) * 7 + BITS(d4)) * 7 + BITS(d5)) * 7 + BITS(d6)) * 7 + BITS(d7)))
#define APART __attribute__((noinline))

APART static double some(u64 v) { return __builtin_bit_cast(double, v * 0x9e3779b97f4a7c15 >> 2); }

static u64 log_;
static void note(u64 v) { log_ = log_ * 1000003 + v; }

struct Note {
  u64 v;
  ~Note() { note(v); }
};

APART static u64 bottom(u64 n) {
  LIVE(n);
  if (n % 5 == 0) throw n;
  note(FOLD);
  return FOLD;
}

// changes all of them before the call that throws
APART static u64 cleanup(u64 n) {
  LIVE(n + 11);
  Note end{a1};
  u64 r = bottom(n);
  Note later{a2 + a8};
  return r + bottom(n + 1) + FOLD;
}

APART static u64 rethrow(u64 n) {
  LIVE(n + 23);
  try {
    return cleanup(n) ^ FOLD;
  } catch (u64 v) {
    note(FOLD + v);
    if (n % 2) throw;
  }
  return FOLD;
}

APART static u64 passes(u64 n) {
  LIVE(n + 31);
  u64 r = rethrow(n);
  return r + FOLD;
}

APART static u64 catches(u64 n) {
  LIVE(n + 43);
  u64 sum = 0;
  for (u64 i = 0; i < 12; i++) {
    try {
      sum += passes(n + i);
    } catch (u64 v) {
      sum ^= FOLD + v;
    }
    sum = sum * 5 + FOLD;
  }
  return sum;
}

static jmp_buf env;

APART static u64 jumps(u64 n) {
  LIVE(n + 3);
  note(FOLD);
  if (n == 0) longjmp(env, 5);
  return jumps(n - 1) + FOLD;
}

APART static u64 lands(u64 n) {
  LIVE(n + 57);
  int r = setjmp(env);
  if (r == 0) return jumps(n) + FOLD;
  return FOLD * u64(r);
}

APART static u64 around(u64 n) {
  LIVE(n + 61);
  u64 r = lands(n);
  return r * 3 + FOLD;
}

static pthread_key_t key;
static u64 ended[3];

static void destroy(void *p) {
  LIVE(u64(p));
  ended[1] += FOLD + catches(2);
}

APART static void leave(u64 n) {
  LIVE(n + 5);
  if (n == 0) {
    pthread_setspecific(key, (void *)uintptr_t(77));
    pthread_exit((void *)uintptr_t(uint32_t(FOLD)));
  }
  leave(n - 1);
  ended[2] += FOLD;
}

static void *worker(void *arg) {
  LIVE(u64(arg));
  leave(3);
  ended[0] = FOLD;
  return nullptr;
}

APART static u64 threads(u64 n) {
  LIVE(n + 71);
  u64 sum = 0;
  for (u64 i = 0; i < 3; i++) {
    pthread_t t;
    void *r;
    if (pthread_create(&t, nullptr, worker, (void *)uintptr_t(n + i)) || pthread_join(t, &r)) abort();
    sum += u64(r) + FOLD;
  }
  return sum;
}

static int depth;

static int compare(const void *x, const void *y) {
  u64 p = *(const u64 *)x, q = *(const u64 *)y;
  LIVE(p + q);
  if (depth == 0) {
    depth = 1;
    u64 inner[5] = {p, q, p ^ q, p + q, 3};
    qsort(inner, 5, sizeof *inner, compare);
    depth = 0;
    note(inner[2]);
  } else if (depth == 2 && p + q == 5) {
    throw FOLD;
  }
  note(FOLD);
  return p < q ? -1 : p > q;
}

APART static u64 sorts(u64 n) {
  LIVE(n + 83);
  u64 v[9];
  for (u64 i = 0; i < 9; i++) v[i] = (a7 >> i) % 97;
  qsort(v, 9, sizeof *v, compare);
  u64 sum = FOLD;
  for (u64 x : v) sum = sum * 131 + x;
  u64 pair[2] = {2, 3};
  depth = 2;
  try {
    qsort(pair, 2, sizeof *pair, compare);
  } catch (u64 thrown) {
    sum ^= thrown + FOLD;
  }
  depth = 0;
  return sum + FOLD;
}

static pthread_once_t once = PTHREAD_ONCE_INIT;

APART static u64 initializes(u64 n) {
  LIVE(n + 91);
  pthread_once(&once, [] { note(catches(4)); });
  return FOLD;
}

static void last() {
  LIVE(5);
  std::printf("atexit %lx %lx\n", catches(7), FOLD);
}

int main() {
  std::atexit(last);
  pthread_key_create(&key, destroy);
  LIVE(1);
  std::printf("catches %lx\n", catches(1));
  std::printf("around %lx\n", around(4));
  std::printf("threads %lx\n", threads(6));
  std::printf("ended %lx %lx %lx\n", ended[0], ended[1], ended[2]);
  std::printf("sorts %lx\n", sorts(8));
  std::printf("initializes %lx\n", initializes(9));
  std::printf("log %lx, own %lx\n", log_, FOLD);
  return 0;
}
