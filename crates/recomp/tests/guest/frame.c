#include "sys.h"
#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"
// shows what a callee makes of x19, x20 and d8
#define SHOWS(callee) \
  u64 shows_##callee(u64 a); \
  __asm__(FN(shows_##callee, " stp x29, x30, [sp, #-48]!\n stp x19, x20, [sp, #16]\n str d8, [sp, #32]\n mov x19, #0x77\n" \
                             " mov x20, #0x66\n mov x9, #0x55\n fmov d8, x9\n bl " #callee "\n add x0, x0, x19, lsl #16\n" \
                             " add x0, x0, x20, lsl #32\n fmov x9, d8\n add x0, x0, x9, lsl #48\n ldr d8, [sp, #32]\n" \
                             " ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n"))
#define SAVES(callee, body) \
  SHOWS(callee); \
  __asm__(FN(callee, " stp x29, x30, [sp, #-64]!\n mov x29, sp\n stp x19, x20, [sp, #16]\n str d8, [sp, #32]\n" body \
                     " mov x19, x0\n mov x20, x0\n fmov d8, x0\n add x0, x19, #1\n ldr d8, [sp, #32]\n" \
                     " ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #64\n ret\n"))

// a store where a register was saved, so that another value comes back
SAVES(direct, " str x0, [sp, #16]\n");
SAVES(vector, " str q0, [sp, #32]\n");
SAVES(half, " str w0, [sp, #28]\n");
SAVES(copied, " mov x9, x29\n str x0, [x9, #24]\n");
SAVES(swapped, " add x9, sp, #16\n.arch_extension lse\n swp x0, x10, [x9]\n");
SAVES(looped, " mov x9, #2\n1: str x9, [sp, #16]\n subs x9, x9, #1\n b.ne 1b\n");
SAVES(either, " cbz x0, 1f\n str x0, [sp, #24]\n1:\n");
// the same place again, then the register once more
SAVES(again, " str x0, [sp, #16]\n str x19, [sp, #16]\n");
// a loop that starts at the slot of x19 and is not run
SAVES(skipped, " mov x9, sp\n add x9, x9, #0x30\n mov x10, xzr\n cbz x10, 2f\n1: stp x0, x0, [x9, #-0x20]\n"
               " add x9, x9, #0x20\n subs x10, x10, #1\n b.ne 1b\n2:\n");

int main(void) {
#define SHOW(callee) hex(#callee, shows_##callee(OPAQUE(3)))
  SHOW(direct);
  SHOW(vector);
  SHOW(half);
  SHOW(copied);
  SHOW(swapped);
  SHOW(looped);
  SHOW(either);
  SHOW(again);
  SHOW(skipped);
  return 0;
}
