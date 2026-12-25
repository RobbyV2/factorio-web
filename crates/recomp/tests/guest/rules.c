#include "sys.h"

#ifdef MOVED
const volatile u64 before[3] = {1, 2, 3};
__attribute__((noinline, used)) u64 padding(u64 x) { return x * before[x % 3]; }
#endif
#ifndef LIMIT
#define LIMIT 7
#endif
#ifndef STEP
#define STEP 1
#endif
#define TEXT(x) #x
#define VALUE(x) TEXT(x)

u64 bias[2] = {5, 9};
u64 scan(const u64 *p);
__attribute__((noinline, used)) u64 finish(u64 x) { return x ^ bias[0]; }
__attribute__((noinline)) u64 replaced(u64 x) { return x + 1; }
// Adds as many words as an unnamed constant says, then bias[1].
__asm__(".section .rodata\n.balign 4\n9: .word " VALUE(LIMIT) "\n.text\n.type scan, %function\nscan:\n"
        " adrp x8, 9b\n ldr w1, [x8, :lo12:9b]\n mov x2, #0\n adrp x9, bias\n add x9, x9, :lo12:bias\n"
        "1: ldr x10, [x0], #8\n add x2, x2, x10\n subs x1, x1, #" VALUE(STEP) "\n b.ne 1b\n"
        " ldr x9, [x9, #8]\n add x0, x2, x9\n b finish\n.size scan, .-scan\n");

int main(void) {
  u64 words[] = {0, 1, (u64)words, (u64)words + 1, 64ul << 20, 1ul << 32, ~7ul, 2};
  hex("scan", (scan(words) ^ bias[0]) - 2 * (u64)words);
  hex("replaced", replaced(OPAQUE(1)));
  return 0;
}
