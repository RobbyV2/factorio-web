#include "sys.h"

u64 observe(void);
u64 pass(u64 (*fn)(void));

#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"

__asm__(FN(observe, " str x21, [sp, #-16]!\n fmov x0, d8\n add x0, x21, x0, lsl #32\n ldr x21, [sp], #16\n ret\n")
        FN(relay, " stp x19, x21, [sp, #-32]!\n str x30, [sp, #16]\n str d8, [sp, #24]\n"
                  " mov x19, x0\n mov x21, #7\n fmov d8, x21\n blr x19\n mov x16, x19\n"
                  " ldr d8, [sp, #24]\n ldr x30, [sp, #16]\n ldp x19, x21, [sp], #32\n br x16\n")
        FN(pass, " stp x21, x30, [sp, #-32]!\n str d8, [sp, #16]\n mov x21, #37\n mov x9, #13\n fmov d8, x9\n"
                 " bl relay\n ldr d8, [sp, #16]\n ldp x21, x30, [sp], #32\n ret\n"));

int main(void) {
  hex("restored", pass(observe));
  return 0;
}
