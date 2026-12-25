// Functions that read a register nothing has set, x21 at their entry or x9 after a call. In those of `DECIDES` something
// depends on what it holds, in those of `IDLES` nothing does. Only translated and checked, never run.
#include "sys.h"
#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"
// x19 is x0; 32 bytes at sp + 48 are free
#define KEEPS(name, body) \
  FN(name, " stp x29, x30, [sp, #-80]!\n stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n mov x19, x0\n" body \
           " ldp x21, x22, [sp, #32]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #80\n ret\n")
#define UPPER " and x21, x21, #0xffffffff00000000\n orr x21, x21, x1\n"

// x21 is unset where the first branch goes, and stored unless the second one is taken
#define WAY(first, second) first " mov x21, x1\n1:\n" second " str x21, [x19]\n2:\n"

// w8 is 0 where x21 is set, and w22 is 1
#define FORK " ands w9, w2, #1\n csel x21, x1, x21, ne\n sub w8, w9, #1\n"
#define NUMBER \
  " mov w22, #2\n cbz w1, 1f\n mov w22, #3\n cbz w2, 1f\n mov x21, x1\n mov w22, #1\n1:\n bl nothing\n"

// w22 is 1 where x21 is not set, and 0 where it is
#define ONE " mov w22, #1\n cbz w2, 1f\n mov x21, x1\n mov w22, wzr\n1:\n"

// x22 is a copy of x2, unless `then` changes it, and x21 is unset where x2 is 0
#define COPY(then) " mov x22, x2\n" then " cbz x2, 1f\n mov x21, x1\n1:\n"

#define DECIDES(X) \
  X(d_stored, " str x21, [x19]\n") \
  X(d_low, " and x9, x21, #0xff\n str x9, [x19]\n") \
  X(d_upper, UPPER " lsr x9, x21, #32\n str x9, [x19]\n") \
  X(d_shifted, " lsr x9, x21, #60\n str x9, [x19]\n") \
  X(d_carried, " mov w9, w21\n add x9, x9, x1\n lsr x9, x9, #40\n str x9, [x19]\n") \
  X(d_signed, " sxtb x9, w21\n lsr x9, x9, #32\n str x9, [x19]\n") \
  X(d_inserted, " bfi x1, x21, #8, #4\n str x1, [x19]\n") \
  X(d_multiplied, " mul x9, x21, x1\n str x9, [x19]\n") \
  X(d_floated, " fmov d0, x21\n fadd d0, d0, d0\n str d0, [x19]\n") \
  X(d_lane, " ins v0.d[1], x21\n str q0, [x19]\n") \
  X(d_chosen, " cmp x1, #0\n csel x9, x21, x1, eq\n str x9, [x19]\n") \
  X(d_compared, " cmp x21, #3\n cset w9, eq\n str w9, [x19]\n") \
  X(d_condition, " cmp x1, #0\n ccmp x21, #3, #0, eq\n cset w9, eq\n str w9, [x19]\n") \
  X(d_branch, " cbz x21, 1f\n str xzr, [x19]\n1:\n") \
  X(d_bit, " tbz x21, #40, 1f\n str xzr, [x19]\n1:\n") \
  X(d_address, " ldr x9, [x21]\n") \
  X(d_index, " ldr x9, [x19, x21, lsl #3]\n") \
  X(d_returned, " mov x0, x21\n") \
  X(d_through, " mov x0, x21\n bl leaves\n") \
  X(d_computed, " mov x0, x21\n bl adds\n str x0, [x19]\n mov x0, #0\n") \
  X(d_given, " mov x0, x21\n bl tests\n") \
  X(d_pointer, " mov x9, x2\n mov x0, x21\n blr x9\n") \
  X(d_method, " ldr x8, [x0]\n mov x1, x21\n ldr x8, [x8, #8]\n blr x8\n") \
  X(d_spilled, " str x21, [sp, #48]\n bl nothing\n ldr x9, [sp, #48]\n str x9, [x19]\n") \
  X(d_byte, " str x21, [sp, #48]\n strb wzr, [sp, #48]\n ldr x9, [sp, #48]\n str x9, [x19]\n") \
  X(d_narrow, " stp x21, x21, [sp, #48]\n str h1, [sp, #48]\n ldrh w9, [sp, #50]\n str w9, [x19]\n") \
  X(d_half, " stp x21, x21, [sp, #48]\n add x9, sp, #48\n st1 {v0.8b}, [x9]\n ldr x9, [sp, #56]\n str x9, [x19]\n") \
  X(d_lent, " str x21, [sp, #48]\n add x0, sp, #48\n bl loads\n") \
  X(d_argument, " sub sp, sp, #16\n str x21, [sp]\n bl pops\n add sp, sp, #16\n") \
  X(d_left, " mov x0, x21\n add x1, sp, #48\n bl fills\n mov x0, #0\n ldr x9, [sp, #48]\n str x9, [x19]\n") \
  X(d_lost, " add x9, sp, #64\n str x9, [x19]\n str x21, [sp, #48]\n bl nothing\n") \
  X(d_flag, " cbz w2, 1f\n mov x21, x1\n1:\n bl nothing\n cbz w0, 2f\n str x21, [x19]\n2:\n") \
  X(d_one, ONE " cbz w22, 2f\n str x21, [x19]\n2:\n") \
  X(d_zero, WAY(" cbz w2, 1f\n", " cbnz w2, 2f\n")) \
  X(d_some, WAY(" cbnz w2, 1f\n", " cmp w2, #0\n b.eq 2f\n")) \
  X(d_clear, WAY(" tbz w2, #3, 1f\n", " tbnz w2, #3, 2f\n")) \
  X(d_set, WAY(" tbnz w2, #3, 1f\n", " tbz w2, #3, 2f\n")) \
  X(d_tested, WAY(" tbz w2, #3, 1f\n", " tst w2, #8\n b.ne 2f\n")) \
  X(d_equal, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #5\n b.ne 2f\n")) \
  X(d_less, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #6\n b.ge 2f\n")) \
  X(d_carry, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #6\n b.hs 2f\n")) \
  X(d_same_flags, WAY(" cmp w2, w1\n b.eq 1f\n", " b.ne 2f\n")) \
  X(d_other_flags, WAY(" cmp w2, w1\n b.eq 1f\n", " b.gt 2f\n")) \
  X(d_picked, " cbz w2, 1f\n mov x21, x1\n1:\n cmp w2, #0\n csel x9, x21, x1, eq\n str x9, [x19]\n") \
  X(d_fork, FORK " tbz w8, #0, 2f\n str x21, [x19]\n2:\n") \
  X(d_number, NUMBER " cmp w22, #2\n b.ne 2f\n str x21, [x19]\n2:\n") \
  X(d_range, " and w9, w21, #0xff\n cmp w9, #0x80\n b.hs 2f\n str xzr, [x19]\n2:\n") \
  X(d_above, " and w9, w21, #0xff\n orr w9, w9, #0x100\n cmp w9, #0x180\n b.lo 2f\n str xzr, [x19]\n2:\n") \
  X(d_copy, COPY(" nop\n") " cbnz x22, 2f\n str x21, [x19]\n2:\n") \
  X(d_copied, COPY(" ldr x22, [x19]\n") " cbz x22, 2f\n str x21, [x19]\n2:\n") \
  X(d_restored, " stp x21, x22, [sp, #48]\n mov x21, x1\n ldp x21, x22, [sp, #48]\n str x21, [x19]\n") \
  X(d_after, " bl clobbers\n str x9, [x19]\n") \
  X(d_extended, " and w9, w21, #0x80000000\n add x10, x1, w9, uxtw #1\n str x10, [x19]\n") \
  X(d_extended_flags, " and w9, w21, #0x80000000\n cmp x1, w9, uxtw #1\n cset w10, lo\n str w10, [x19]\n")
#define IDLES(X) \
  X(i_masked, UPPER " str w21, [x19]\n") \
  X(i_out, " lsl x9, x21, #32\n lsl x9, x9, #32\n str x9, [x19]\n") \
  X(i_given, UPPER " mov x0, x21\n bl tests_half\n") \
  X(i_flag, " cbz w2, 1f\n mov x21, x1\n mov w22, #1\n b 2f\n1:\n mov w22, wzr\n2:\n bl nothing\n cbz w22, 3f\n str x21, [x19]\n3:\n") \
  X(i_one, ONE " cbnz w22, 2f\n str x21, [x19]\n2:\n") \
  X(i_zero, WAY(" cbz w2, 1f\n", " cbz w2, 2f\n")) \
  X(i_clear, WAY(" tbz w2, #3, 1f\n", " tbz w2, #3, 2f\n")) \
  X(i_set, WAY(" tbnz w2, #3, 1f\n", " tbnz w2, #3, 2f\n")) \
  X(i_tested, WAY(" tbnz w2, #3, 1f\n", " tst w2, #8\n b.ne 2f\n")) \
  X(i_equal, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #5\n b.eq 2f\n")) \
  X(i_less, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #6\n b.lt 2f\n")) \
  X(i_carry, WAY(" cmp w2, #5\n b.eq 1f\n", " cmp w2, #6\n b.lo 2f\n")) \
  X(i_same_flags, WAY(" cmp w2, w1\n b.eq 1f\n", " b.eq 2f\n")) \
  X(i_other_flags, WAY(" cmp w2, w1\n b.eq 1f\n", " b.le 2f\n")) \
  X(i_fork, FORK " tbnz w8, #0, 2f\n str x21, [x19]\n2:\n") \
  X(i_number, NUMBER " cmp w22, #1\n b.ne 2f\n str x21, [x19]\n2:\n") \
  X(i_range, " and w9, w21, #0xff\n cmp w9, #0x100\n b.hs 2f\n str xzr, [x19]\n2:\n") \
  X(i_above, " and w9, w21, #0xff\n orr w9, w9, #0x100\n cmp w9, #0x100\n b.lo 2f\n str xzr, [x19]\n2:\n") \
  X(i_copy, COPY(" nop\n") " cbz x22, 2f\n str x21, [x19]\n2:\n") \
  X(i_choice, " cbz w2, 1f\n mov x21, x1\n1:\n cmp w2, #0\n csel x9, x1, x21, eq\n str x9, [x19]\n") \
  X(i_bit, " tbz w2, #3, 1f\n mov x21, x1\n1:\n tst w2, #8\n b.eq 2f\n str x21, [x19]\n2:\n") \
  X(i_overwritten, " str x21, [sp, #48]\n str xzr, [sp, #48]\n ldr x9, [sp, #48]\n str x9, [x19]\n") \
  X(i_beside, " str x21, [sp, #48]\n str w1, [sp, #48]\n ldr w9, [sp, #48]\n str w9, [x19]\n") \
  X(i_lent, " str x21, [sp, #48]\n str w1, [sp, #48]\n add x0, sp, #48\n bl loads_half\n") \
  X(i_filled, " str x21, [sp, #56]\n mov x0, x1\n add x1, sp, #56\n bl fills\n ldr x9, [sp, #56]\n str x9, [x19]\n") \
  X(i_ignored, " mov x0, x21\n bl nothing\n") \
  X(i_half, UPPER " mov x0, x21\n")

#define DEFINE(name, body) KEEPS(name, body)
#define DECLARE(name, body) u64 name(void *p, u64 v, void *q);
DECIDES(DECLARE)
IDLES(DECLARE)
// look like saves, but are values that a callee reads: beside a save, and without a restore. The first loads x21 and x22
// back from the second copy, so its caller passes them and nothing is unset.
u64 sets_payload(void *p, u64 v, void *q);
u64 d_unrestored(void *p, u64 v, void *q);
// x20 comes back changed by what x21 held, through a return and through a jump, and the caller stores it
#define HANDS(name, end) \
  FN(name, " stp x29, x30, [sp, #-32]!\n str x21, [sp, #16]\n add x20, x20, x21\n mov x21, #1\n ldr x21, [sp, #16]\n" \
           " ldp x29, x30, [sp], #32\n" end) \
  FN(takes_##name, " stp x29, x30, [sp, #-32]!\n stp x19, x20, [sp, #16]\n mov x19, x0\n mov x20, #5\n bl " #name "\n" \
                   " str x20, [x19]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
u64 takes_d_handed(void *p, u64 v, void *q);
u64 takes_d_jumped(void *p, u64 v, void *q);
__asm__(DECIDES(DEFINE) IDLES(DEFINE) HANDS(d_handed, " ret\n") HANDS(d_jumped, " b lands\n") FN(lands, " ret\n")
        FN(payload, " stp x29, x30, [sp, #-80]!\n stp x21, x22, [sp, #48]\n stp x21, x22, [sp, #16]\n mov x21, x0\n"
                    " add x0, sp, #48\n bl loads\n ldp x21, x22, [sp, #16]\n ldp x29, x30, [sp], #80\n ret\n")
        FN(sets_payload, " stp x29, x30, [sp, #-32]!\n stp x21, x22, [sp, #16]\n mov x21, #1\n mov x22, #2\n bl payload\n"
                         " ldp x21, x22, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(d_unrestored, " stp x29, x30, [sp, #-48]!\n str x21, [sp, #16]\n str x1, [sp, #32]\n add x0, sp, #16\n bl loads\n"
                         " str xzr, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(tests, " cbz x0, 1f\n mov x0, #1\n1:\n ret\n")
        FN(tests_half, " cbz w0, 1f\n mov x0, #1\n1:\n ret\n")
        FN(loads, " ldr x9, [x0]\n cbz x9, 1f\n mov x0, #1\n1:\n ret\n")
        FN(loads_half, " ldr w9, [x0]\n mov x0, #0\n cbz w9, 1f\n mov x0, #1\n1:\n ret\n")
        FN(pops, " ldr x9, [sp]\n cbz x9, 1f\n mov x0, #1\n1:\n ret\n")
        FN(fills, " str x0, [x1]\n ret\n")
        FN(leaves, " ret\n")
        FN(adds, " add x0, x0, #1\n ret\n")
        FN(clobbers, " mov x9, #1\n ret\n")
        FN(nothing, " mov x0, #0\n ret\n"));

int main(void) {
  u64 p[2], n = 0;
#define CALL(name, body) n += name(p, n, p);
#define CALL_HALF(name, body) n += (u32)name(p, n, p);
  DECIDES(CALL)
  CALL(sets_payload, )
  CALL(d_unrestored, )
  CALL(takes_d_handed, )
  CALL(takes_d_jumped, )
  IDLES(CALL_HALF)
  hex("unset", n);
  return 0;
}
