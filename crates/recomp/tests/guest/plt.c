#include "sys.h"
#include "stub.h"

static int twice(int x) { return x * 2 + 1; }

int (*volatile add3)(int, int, int) = stub_add3;

int main(void) {
  hex("add3", (u64)stub_add3(OPAQUE(1), 2, -10));
  hex("sum10", (u64)stub_sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, OPAQUE(10l)));
  hex("scale", bits(stub_scale(OPAQUE(0.5), 6)));
  hex("apply", (u64)stub_apply(twice, OPAQUE(20)));
  stub_bump();
  stub_bump();
  hex("counter", (u64)stub_counter);
  stub_counter = 100;
  stub_bump();
  hex("counter2", (u64)stub_counter);
  hex("pointer", (u64)add3(5, 6, 7));
  return 0;
}
