#include "sys.h"

// The merge has all four arithmetic flag producers. Check the packed result
// on both sides of an indirect jump, with intervening carry and flag writes.
u64 observe(u64);
u64 choose(u64 mode, u64 a, u64 b, u64 (*exit)(u64));
__asm__(".globl observe\n.type observe, %function\nobserve:\n"
        " mrs x1, nzcv\n eor x0, x0, x1\n ret\n.size observe, .-observe\n"
        ".globl choose\n.type choose, %function\nchoose:\n"
        " tbnz x0, #1, 2f\n tbnz x0, #0, 1f\n adds w4, w1, w2\n b 4f\n"
        "1: subs w4, w1, w2\n b 4f\n"
        "2: tbnz x0, #0, 3f\n adds x4, x1, x2\n b 4f\n"
        "3: subs x4, x1, x2\n"
        "4: mrs x5, nzcv\n adc x6, x1, x2\n csel x7, x2, x1, gt\n"
        " tbz x0, #2, 5f\n adcs x4, x4, x6\n"
        "5: tbz x0, #3, 6f\n ccmp x1, x7, #7, ne\n"
        "6: tbz x0, #4, 7f\n ands x4, x7, x4\n"
        "7: tbz x0, #5, 8f\n eor x9, x5, x1\n msr nzcv, x9\n"
        "8: tbz x0, #6, 9f\n fmov d0, x1\n fcmp d0, #0.0\n"
        "9: add x0, x4, x5, lsl #8\n eor x0, x0, x6\n add x0, x0, x7\n"
        " br x3\n.size choose, .-choose\n");

int main(void) {
  u64 values[] = {0, 1, 0x7ffffffful, 0x80000000ul, 0xfffffffful, 0x100000000ul,
                  0x7ffffffffffffffful, 0x8000000000000000ul, ~0ul};
  for (int mode = 0; mode < 128; mode++) {
    u64 hash = 0;
    for (int i = 0; i < 9; i++)
      for (int j = 0; j < 9; j++)
        hash = hash * 131 + choose(mode, values[i], values[j], observe);
    hex("flags", hash);
  }
  return 0;
}
