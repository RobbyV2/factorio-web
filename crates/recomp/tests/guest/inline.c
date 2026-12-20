#include "sys.h"

typedef u64 (*Operation)(u64);
static volatile u64 calls;

u64 observe(u64 x) {
  calls++;
  return x * 13 + 5;
}

u64 adjust(u64 x);
__asm__(".type adjust, %function\nadjust:\n"
        " tbnz x0, #1, 1f\n stp x19, x30, [sp, #-16]!\n mov x19, x0\n"
        " bl observe\n eor x0, x0, x19\n ldp x19, x30, [sp], #16\n ret\n"
        "1: add x0, x0, #7\n b observe\n.size adjust, .-adjust\n");

static u64 other(u64 x) { return x + 1; }
static u64 nested(u64 x) { return observe(x) + 7; }
static u64 fallback(u64 x) { return observe(x) ^ 77; }
static Operation operations[] = {adjust, other, 0, fallback};

__attribute__((noinline)) static u64 combine(u64 x) { return observe(x) - x; }

int main(void) {
  operations[2] = nested;
  u64 result = 0;
  for (u64 i = 0; i < 256; i++)
    result = result * 31 + combine(i) + operations[i & 3](i);
  hex("result", result);
  hex("calls", calls);
  return 0;
}
