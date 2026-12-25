// x19 comes back changed from copies_frame, as a store through a copy of the frame pointer lands where it was saved, and
// as it was from copies_register, which saves it twice and restores it from the second place, and from splits_frame, which
// goes on in another function that restores it.
#include "sys.h"
#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"
#define CALLS(name, callee) \
  FN(name, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, #0x77\n bl " #callee "\n" \
           " add x0, x0, x19, lsl #16\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
u64 copied_frame(u64 a);
u64 copied_register(u64 a);
u64 split_frame(u64 a);
__asm__(CALLS(copied_frame, copies_frame) CALLS(copied_register, copies_register)
        CALLS(split_frame, splits_frame)
        FN(copies_frame, " stp x29, x30, [sp, #-32]!\n mov x29, sp\n str x19, [sp, #16]\n mov x9, x29\n"
                         " str x0, [x9, #16]\n mov x19, x0\n add x0, x19, #1\n ldr x19, [sp, #16]\n"
                         " ldp x29, x30, [sp], #32\n ret\n")
        FN(copies_register, " stp x29, x30, [sp, #-48]!\n str x19, [sp, #16]\n str x19, [sp, #32]\n mov x19, x0\n"
                            " add x0, x19, #1\n ldr x19, [sp, #32]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(splits_frame, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, x0\n b rest_of_frame\n")
        FN(rest_of_frame, " add x0, x19, #2\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n"));

int main(void) {
  hex("copied", copied_frame(OPAQUE(3)));
  hex("again", copied_register(OPAQUE(3)));
  hex("split", split_frame(OPAQUE(3)));
  return 0;
}
