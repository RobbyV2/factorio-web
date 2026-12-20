#include "sys.h"

__attribute__((noinline)) u64 hooked(u64 x) { return x + 1; }
__attribute__((noinline)) u64 wrapped(u64 x) { return x + 2; }
__attribute__((noinline)) u64 twice(u64 x) { return x * 2; }
u64 (*volatile pointer)(u64) = hooked;
u64 (*volatile wrapped_pointer)(u64) = wrapped;

int main(void) {
  hex("direct", hooked(OPAQUE(1)));
  hex("pointer", pointer(2));
  hex("wrapped", wrapped(OPAQUE(3)));
  hex("wrapped pointer", wrapped_pointer(4));
  return 0;
}
