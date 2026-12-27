// Registers read outside what AAPCS64 gives them: set by a caller or a callee that the translator knows, so that the C has to
// hand them over, and such as nobody has set, on which nothing printed here depends.
#include <stdarg.h>
#include "sys.h"
#define FN(name, body) \
  ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"
// 48 bytes at sp + 48 are free, and x19 to x22 and d8 to d9 are given back
#define KEEPS(name, body) \
  FN(name, " stp x29, x30, [sp, #-112]!\n stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n stp d8, d9, [sp, #96]\n" body \
           " ldp d8, d9, [sp, #96]\n ldp x21, x22, [sp, #32]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #112\n ret\n")

#define CASES(X) \
  /* a caller-saved register a callee sets */ \
  X(incoming, " mov x9, x0\n add x10, x0, #2\n bl takes_hidden\n") \
  X(indirect_entry, " mov x9, x0\n add x10, x0, #2\n ldr x11, [x2, #16]\n blr x11\n") \
  X(indirect_exit, " ldr x11, [x2, #24]\n blr x11\n fmov x12, d20\n add x0, x9, x12\n") \
  X(typed_entry, " mov x1, #7\n fmov d0, x0\n fmov d1, x1\n fmov d2, x1\n bl holds_results\n bl read_results\n") \
  X(through_pointer, " mov x1, #7\n fmov d0, x0\n fmov d1, x1\n fmov d2, x1\n ldr x9, [x2, #32]\n blr x9\n bl read_results\n") \
  X(after_call, " bl sets_x9\n add x0, x9, x0\n") \
  X(after_vector, " fmov d0, x0\n bl sets_v16\n fmov x9, d16\n mov x10, v16.d[1]\n add x0, x9, x10\n") \
  X(after_jump, " bl jumps_x12\n add x0, x0, x12\n") \
  X(after_flags, " bl sets_flags\n cset x9, hi\n orr x0, x0, x9, lsl #40\n") \
  /* the upper half of a register whose lower half is kept */ \
  X(vector_result, " bl set_vector\n bl take_vector\n") \
  X(upper_vector, " movi v8.2d, #0\n fmov d8, x0\n bl sets_v8_upper\n mov x9, v8.d[1]\n fmov x10, d8\n eor x0, x9, x10\n") \
  /* a callee-saved register a function reads that has not set it: all of it, half of it, on its stack, in a jump */ \
  X(at_entry, " mov x21, x0\n mov x22, #3\n bl reads_x21\n") \
  X(at_entry_double, " fmov d9, x0\n bl reads_d9\n") \
  X(half_kept, " mov x21, #7\n lsl x21, x21, #40\n mov w1, w0\n bl merges_x21\n") \
  X(kept_as_data, " mov x21, x0\n mov x22, #5\n bl loads_saves\n") \
  X(changed, " mov x20, x0\n mov x21, #9\n bl adds_x20\n add x0, x0, x20\n") \
  X(changed_by_jump, " mov x20, x0\n mov x21, #11\n bl adds_x20_and_jumps\n add x0, x0, x20\n") \
  X(through_two, " mov x21, x0\n bl leaves_x21\n") \
  /* nobody has set these: the upper half of an int, one side of a select, what is only stored or passed on */ \
  X(half_passed, " mov x21, x0\n and x8, x22, #0xffffffff00000000\n orr x22, x8, x0\n mov x1, x22\n ldr x9, [x2]\n blr x9\n") \
  X(chosen, " mov x8, x0\n cbz x8, 1f\n add x9, x8, #1\n1:\n cmp x8, #0\n csel x0, x8, x9, eq\n") \
  X(spilled, " str x22, [sp, #48]\n str x0, [sp, #56]\n bl nothing\n ldr x22, [sp, #48]\n ldr x0, [sp, #56]\n") \
  X(half_stored, " and x8, x22, #0xffffffff00000000\n orr x22, x8, x0\n str x22, [sp, #48]\n bl nothing\n ldr w0, [sp, #48]\n") \
  X(half_returned, " ldr x9, [x2, #8]\n mov w1, w0\n blr x9\n mov w0, w0\n")

#define DECLARE(name, body) u64 name(u64 v, u64 w, const void *table);
#define DEFINE(name, body) KEEPS(name, body)
CASES(DECLARE)
u64 takes_int(u64 v, unsigned w), returns_int(u64 v, unsigned w);
u64 takes_hidden(u64), sets_hidden(u64), holds_results(u64);
__asm__(CASES(DEFINE)
        FN(takes_hidden, " add x0, x9, x10\n ret\n")
        FN(sets_hidden, " add x9, x0, #17\n movi v20.16b, #1\n ret\n")
        FN(holds_results, " add x0, x0, #5\n ret\n")
        FN(read_results, " add x0, x0, x1\n fmov x9, d0\n add x0, x0, x9\n fmov x9, d1\n add x0, x0, x9, lsl #1\n fmov x9, d2\n add x0, x0, x9, lsl #2\n ret\n")
        FN(sets_x9, " add x9, x0, #17\n mov x0, #1\n ret\n")
        FN(sets_v16, " dup v16.2d, v0.d[0]\n add v16.2d, v16.2d, v16.2d\n ret\n")
        FN(sets_x12, " mov x12, #23\n ret\n")
        FN(jumps_x12, " add x0, x0, #2\n b sets_x12\n")
        FN(sets_flags, " cmp x0, #40\n ret\n")
        FN(set_vector, " dup v8.2d, x0\n ret\n")
        FN(take_vector, " mov x0, v8.d[1]\n ret\n")
        FN(sets_v8_upper, " mov v8.d[1], x0\n ret\n")
        FN(reads_x21, " add x0, x21, x22\n ret\n")
        FN(reads_d9, " fmov x0, d9\n add x0, x0, #1\n ret\n")
        FN(merges_x21, " stp x21, x30, [sp, #-16]!\n and x8, x21, #0xffffffff00000000\n orr x21, x8, x1\n mov x0, x21\n ldp x21, x30, [sp], #16\n ret\n")
        FN(loads_saves, " stp x21, x22, [sp, #-16]!\n mov x21, #1\n mov x22, #2\n mov x9, sp\n ldp x10, x11, [x9]\n add x0, x10, x11\n add x0, x0, x21\n"
                        " ldp x21, x22, [sp], #16\n ret\n")
        FN(adds_x20, " add x20, x20, x21\n mov x0, #0\n ret\n")
        FN(adds_x20_and_jumps, " add x20, x20, x21, lsl #1\n b sets_x9\n")
        FN(leaves_x21, " stp x29, x30, [sp, #-16]!\n bl reads_x21_too\n ldp x29, x30, [sp], #16\n ret\n")
        FN(reads_x21_too, " mvn x0, x21\n ret\n")
        FN(takes_int, " add w0, w0, w1\n ret\n")
        FN(returns_int, " and x8, x22, #0xffffffff00000000\n orr x0, x8, x1\n ret\n")
        FN(nothing, " mov x8, #0\n ret\n"));

// Saves all argument registers, whatever the caller has set.
__attribute__((noinline)) static u64 sum(int count, ...) {
  va_list list;
  va_start(list, count);
  u64 n = 0;
  while (count--) n = n * 31 + va_arg(list, u64);
  double d = va_arg(list, double);
  va_end(list);
  return n + (u64)d;
}

int main(void) {
  static const void *const table[] = {(void *)takes_int, (void *)returns_int, (void *)takes_hidden, (void *)sets_hidden, (void *)holds_results};
  static u64 (*volatile added)(int, ...) = sum;
  static const u64 values[] = {0, 1, 41, 0x80000000, 0x123456789abcdef0};
#define RUN(name, body) \
  for (u64 k = 0; k < sizeof values / sizeof *values; k++) hex(#name, name(values[k], 0, table));
  CASES(RUN)
  hex("sum", added(1, 7ul, 2.5));
  hex("sum", added(3, 7ul, 8ul, 9ul, 3.5));
  hex("sum", sum(2, 7ul, 8ul, 1.5));
  return 0;
}
