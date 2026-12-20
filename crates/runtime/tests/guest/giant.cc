// A function above the translator's piece size, so it is cut into pieces: calls whose cleanup pads sit in other
// pieces, an early return that branches across them, a recursive call whose pad directly follows another pad's
// call to _Unwind_Resume, and a loop that catches an exception on every iteration.
#include <cstdio>
#include <initializer_list>

static unsigned long sink;

struct Cleanup {
  unsigned long v;
  ~Cleanup() { sink = sink * 3 + v; }
};

__attribute__((noinline)) void step(unsigned long n, unsigned long k) {
  if (n == k) throw n;
  sink += n;
}

unsigned long giant(unsigned long k, unsigned long depth, unsigned long catches);

__attribute__((noinline)) void recurse(unsigned long k, unsigned long depth) {
  if (depth) giant(k, depth - 1, 0);
}

#define S {Cleanup c{__COUNTER__}; step(__COUNTER__, at);}
#define S10 S S S S S S S S S S
#define S100 S10 S10 S10 S10 S10 S10 S10 S10 S10 S10
#define S1000 S100 S100 S100 S100 S100 S100 S100 S100 S100 S100

// Only the innermost copy throws, at step k.
__attribute__((noinline)) unsigned long giant(unsigned long k, unsigned long depth, unsigned long catches) {
  if (k == 0) return 7;
  unsigned long at = depth ? 0 : k;
  S1000 S1000 S1000 S1000
  {Cleanup c{__COUNTER__}; recurse(k, depth);}
  S
  for (unsigned long i = 1; i <= catches; i++) {
    try {
      step(i, i);
    } catch (unsigned long) {
      sink++;
    }
  }
  return sink;
}

int main() {
  for (unsigned long k : {0ul, 1ul, 2001ul, 5999ul, 7999ul, 100000ul}) {
    sink = 0;
    try {
      std::printf("giant(%lu) = %lu\n", k, giant(k, 2, 0));
    } catch (unsigned long n) {
      std::printf("thrown at %lu, sink %lu\n", n, sink);
    }
  }
  sink = 0;
  std::printf("caught %lu\n", giant(100000, 0, 30000));
  return 0;
}
