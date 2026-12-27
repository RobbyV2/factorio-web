#include "sys.h"

u64 seen[2];
u64 inner(u64 x, u64 *to);
// 0xc: where an odd x goes on
__asm__(".text\n.type inner, %function\ninner:\n"
        " add x2, x0, #3\n str x2, [x1]\n tbz x0, #0, 1f\n add x2, x2, #4\n str x2, [x1, #8]\n"
        "1: mov x0, x2\n ret\n.size inner, .-inner\n");
u64 look(u64 a, u64 *from);
__asm__(".text\n.type look, %function\nlook:\n ldr x1, [x1]\n add x0, x0, x1\n ret\n.size look, .-look\n");
__attribute__((noinline, used)) u64 outer(u64 x) { return inner(x, seen) + 0x100; }
__attribute__((noinline, used)) u64 far(u64 x) { return x + 7; }
u64 (*volatile pointer)(u64) = far;

int main(void) {
  hex("before", look(1, seen));
  hex("within", outer(OPAQUE(0x10)));
  hex("beyond", outer(OPAQUE(0x11)));
  hex("pointer", pointer(1));
  hex("again", outer(OPAQUE(0x10)));
  hex("written", look(1, seen));
  return 0;
}
