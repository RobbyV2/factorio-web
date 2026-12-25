#include "sys.h"
#define FN(name, body) ".globl " #name "\n.type " #name ", %function\n" #name ":\n" body ".size " #name ", .-" #name "\n"

// Functions called through a pointer that read x19 and d8 of their caller and return them changed, or leave them alone
u64 through(u64 a, void *f);
__asm__(FN(through, " stp x29, x30, [sp, #-48]!\n stp x19, x20, [sp, #16]\n str d8, [sp, #32]\n mov x19, x0\n"
                    " scvtf d8, x0\n mov x20, #5\n blr x1\n add x0, x0, x19, lsl #8\n fcvtzs x1, d8\n"
                    " add x0, x0, x1, lsl #32\n add x0, x0, x20, lsl #48\n ldr d8, [sp, #32]\n"
                    " ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(count, " add x0, x19, #1\n add x19, x19, #3\n fadd d8, d8, d8\n ret\n")
        FN(onward, " add x19, x19, #1\n adrp x2, keep\n add x2, x2, :lo12:keep\n br x2\n")
        FN(keep, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, #40\n bl count\n"
                 " ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n"));
extern char count[], onward[], keep[];
static void *volatile table[] = {count, onward, keep};

int main(void) {
  for (int i = 0; i < 3; i++) hex("bank", through(OPAQUE(7 + i), table[i]));
  return 0;
}
