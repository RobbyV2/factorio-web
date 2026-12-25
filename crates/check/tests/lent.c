// x19 is saved, and the place read by another piece of the function, by a callee through its own sp, and by one that is
// given the address in x8. The last function sets the rounding mode, which no row has a place for.
#include "sys.h"
#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"
#define SAVES(name, body) \
  FN(name, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, #0x77\n" body \
           " add x0, x0, x19\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
u64 through_a_piece(u64 a), through_sp(u64 a), through_x8(u64 a);
__asm__(SAVES(through_a_piece, " cbnz x0, reads_and_goes_on\n") SAVES(through_sp, " bl reads_above\n")
        SAVES(through_x8, " add x8, sp, #16\n bl reads_x8\n")
        FN(reads_and_goes_on, " ldr x0, [sp, #16]\n b restores\n")
        FN(restores, " add x0, x0, x19\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(reads_above, " ldr x0, [sp, #16]\n ret\n") FN(reads_x8, " ldr x0, [x8]\n ret\n")
        FN(rounds, " msr fpcr, x0\n ret\n"));

int main(void) {
  hex("piece", through_a_piece(OPAQUE(3)));
  hex("sp", through_sp(OPAQUE(3)));
  hex("x8", through_x8(OPAQUE(3)));
  return 0;
}
