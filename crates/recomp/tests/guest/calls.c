#include "sys.h"

struct pair { u64 a, b; };
struct triple { u64 a, b, c; };
struct hfa { double x, y, z; };

__attribute__((noinline)) static u64 many(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g, u64 h, u64 i, u64 j, u32 k, u8 l) {
  return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + i * 9 + j * 10 + k * 11 + l * 12;
}
__attribute__((noinline)) static struct pair mkpair(u64 a) { return (struct pair){a, ~a}; }
__attribute__((noinline)) static struct triple mktriple(u64 a) { return (struct triple){a, a * 3, a ^ 7}; }
__attribute__((noinline)) static struct hfa mkhfa(double a) { return (struct hfa){a, a * 2, a + 0.5}; }
__attribute__((noinline)) static double fmany(double a, float b, double c, float d, double e, float f, double g, float h, double i, float j) {
  return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + i * 9 + j * 10;
}

__attribute__((noinline)) static u64 vsum(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, n);
  u64 s = 0;
  for (int i = 0; i < n; i++) s = s * 3 + (i & 1 ? (u64)(__builtin_va_arg(ap, double) * 4) : __builtin_va_arg(ap, u64));
  __builtin_va_end(ap);
  return s;
}

__attribute__((noinline)) static u64 ack(u64 m, u64 n) {
  return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1));
}

static u64 depth;
__attribute__((noinline)) static u64 deep(u64 n) {
  volatile u64 frame[4] = {n, n + 1, n + 2, n + 3};
  depth = depth > n ? depth : n;
  return n ? deep(n - 1) + frame[2] : frame[0];
}

// Callees with their own conventions, as hand-written assembly has: inputs in x9 and x12 and results in x13 and x14,
// passed untouched through a function between, called and tail-called
u64 custom(u64 a);
u64 custom_tail(u64 a);
#define FN(name, body) ".globl " #name "\n.type " #name ", %function\n" #name ":\n" body ".size " #name ", .-" #name "\n"
__asm__(FN(custom, " stp x29, x30, [sp, #-16]!\n mov x12, x0\n add x9, x0, #7\n bl between\n add x0, x13, x14\n"
                   " ldp x29, x30, [sp], #16\n ret\n")
        FN(custom_tail, " stp x29, x30, [sp, #-16]!\n mov x12, #3\n mov x9, x0\n bl inner\n bl tail\n"
                        " eor x0, x13, x14\n ldp x29, x30, [sp], #16\n ret\n")
        FN(between, " stp x29, x30, [sp, #-16]!\n bl inner\n ldp x29, x30, [sp], #16\n ret\n")
        FN(tail, " add x9, x13, x14\n b inner\n")
        FN(inner, " mul x13, x9, x12\n eor x14, x9, #0xff\n ret\n"));

// A typed leaf may leave x0 unchanged. The caller also observes x1 and v0 after returning.
u64 leaf_caller(u64 a);
u64 leaf_sum(u64 a, u64 b, double c);
__asm__(FN(leaf_caller, " stp x29, x30, [sp, #-16]!\n mov x1, #7\n fmov d0, #2.0\n bl leaf_sum\n"
                       " mov x2, x0\n add x0, x0, x1\n fmov x3, d0\n eor x0, x0, x3\n bl partial\n"
                       " fmov x2, d0\n add x0, x0, x2\n ldp x29, x30, [sp], #16\n ret\n")
        FN(leaf_sum, " cbz x0, 1f\n fcvtzu x2, d0\n madd x0, x0, x1, x2\n1: ret\n")
        FN(partial, " fmov d0, x2\n cbz x2, 1f\n add x0, x2, #5\n1: ret\n"));

// x19 set before a loop and read by the callee in every iteration, as an unwinder reads the callee-saved registers a
// frame leaves: Ctx gets it on the way into the loop
u64 loop_x19(u64 a);
__asm__(FN(loop_x19, " stp x29, x30, [sp, #-48]!\n stp x19, x20, [sp, #16]\n str x21, [sp, #32]\n mov x19, x0\n"
                     " mov x20, #4\n mov x21, #0\n1: bl triple_x19\n add x21, x21, x0\n subs x20, x20, #1\n b.ne 1b\n"
                     " mov x0, x21\n ldr x21, [sp, #32]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(triple_x19, " add x0, x19, x19, lsl #1\n ret\n"));

// a function that ends in the middle of one placed before it, as OpenSSL's point addition jumps into its doubling
u64 shortcut_owner(u64 a);
u64 shortcut(u64 a);
__asm__(FN(shortcut_owner, " add x0, x0, #3\n.Lshortcut:\n lsl x0, x0, #1\n ret\n")
        FN(shortcut, " add x0, x0, #10\n b .Lshortcut\n"));

// a callee that changes callee-saved registers which its caller has saved and reads after the call, as OpenSSL's Keccak
// permutation does with d8-d15; the callee also uses the upper half of v8, which its caller never names
u64 keeps_state(u64 a);
__asm__(FN(keeps_state, " stp x29, x30, [sp, #-48]!\n stp x19, x20, [sp, #16]\n stp d8, d9, [sp, #32]\n mov x19, x0\n"
                        " fmov d8, x0\n bl next_state\n bl next_state\n fmov x0, d8\n add x0, x0, x19, lsl #16\n"
                        " ldp d8, d9, [sp, #32]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(next_state, " ext v8.16b, v8.16b, v8.16b, #8\n add v8.2d, v8.2d, v8.2d\n add x19, x19, #5\n ret\n"));

// the same behind a jump that follows the callee's own epilogue, and after a store of the register that is no save
u64 passes_state(u64 a, u64 *p);
__asm__(FN(passes_state, " stp x29, x30, [sp, #-48]!\n stp x19, x20, [sp, #16]\n stp d8, d9, [sp, #32]\n"
                         " mov x19, x0\n mov x20, #1\n fmov d8, x0\n bl jump_state\n bl store_state\n add x0, x19, x20, lsl #16\n"
                         " ldp d8, d9, [sp, #32]\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        FN(jump_state, " str x19, [sp, #-16]!\n mov x19, #9\n ldr x19, [sp], #16\n b next_state\n")
        FN(store_state, " str x20, [x1]\n add x20, x20, #7\n ret\n"));

// x19 comes back changed from a function that only a jump without a frame leads to
u64 owes_jump(u64 a);
__asm__(FN(owes_jump, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, x0\n bl hop_state\n"
                      " add x0, x0, x19, lsl #24\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(hop_state, " b smash_state\n")
        FN(smash_state, " mov x19, #77\n add x0, x19, #1\n ret\n"));

// one return leaves x19 changed, the other as the caller had it
u64 either_state(u64 a, u64 set);
__asm__(FN(either_state, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, x0\n mov x0, x1\n"
                         " bl set_state\n mov x0, x19\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(set_state, " cbz x0, 1f\n mov x19, #21\n ret\n1:\n ret\n"));

// x19 comes back changed through a jump to a function that keeps it, but passes its own x19 to another meanwhile
u64 owes_state(u64 a);
__asm__(FN(owes_state, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, x0\n bl leave_state\n"
                       " add x0, x0, x19, lsl #16\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(leave_state, " add x19, x19, #2\n b own_state\n")
        FN(own_state, " stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, #77\n bl read_state\n"
                      " ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n")
        FN(read_state, " add x0, x19, #1\n ret\n"));

// x19 and d8 come back by a way that is no restore: from a second copy, and in a 16-byte load
u64 second_copy(u64 a);
__asm__(FN(second_copy, ".cfi_startproc\n stp x29, x30, [sp, #-48]!\n str x19, [sp, #16]\n str d8, [sp, #32]\n mov x19, #0x77\n"
                        " mov x9, #0x55\n fmov d8, x9\n bl copies_twice\n bl loads_wide\n add x0, x0, x19, lsl #16\n"
                        " fmov x9, d8\n add x0, x0, x9, lsl #32\n ldr d8, [sp, #32]\n ldr x19, [sp, #16]\n"
                        " ldp x29, x30, [sp], #48\n ret\n.cfi_endproc\n")
        FN(copies_twice, ".cfi_startproc\n stp x29, x30, [sp, #-48]!\n str x19, [sp, #16]\n str x19, [sp, #32]\n"
                         " mov x19, x0\n add x0, x19, #1\n ldr x19, [sp, #32]\n ldp x29, x30, [sp], #48\n ret\n"
                         ".cfi_endproc\n")
        FN(loads_wide, ".cfi_startproc\n stp x29, x30, [sp, #-48]!\n stp d8, d9, [sp, #16]\n fmov d8, x0\n fmov x0, d8\n"
                       " add x0, x0, #1\n ldr q8, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n.cfi_endproc\n"));

int main(void) {
  hex("many", many(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12));
  struct pair p = mkpair(OPAQUE(0x1234));
  hex("pair", p.a ^ p.b);
  struct triple t = mktriple(OPAQUE(99));
  hex("triple", t.a + t.b + t.c);
  struct hfa h = mkhfa(OPAQUE(1.25));
  hex("hfa", bits(h.x + h.y * 3 + h.z));
  hex("fmany", bits(fmany(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)));
  hex("vsum", vsum(9, 1ul, 2.5, 3ul, 4.25, 5ul, 6.5, 7ul, 8.75, 9ul));
  hex("ack", ack(2, OPAQUE(3)));
  hex("deep", deep(OPAQUE(3000)) + depth);
  hex("custom", custom(OPAQUE(5)) ^ custom_tail(OPAQUE(11)) << 20);
  hex("shortcut", shortcut_owner(OPAQUE(5)) << 16 | shortcut(OPAQUE(5)));
  u64 (*volatile via_pointer)(u64, u64, double) = leaf_sum;
  hex("leaf", leaf_caller(OPAQUE(0)) ^ leaf_caller(OPAQUE(4)) ^ via_pointer(9, 5, 3.0));
  hex("loop", loop_x19(OPAQUE(7)));
  hex("state", keeps_state(OPAQUE(3)));
  u64 kept;
  hex("passed", passes_state(OPAQUE(3), &kept) + kept);
  hex("jump", owes_jump(OPAQUE(3)));
  hex("owed", owes_state(OPAQUE(3)));
  hex("either", either_state(OPAQUE(3), OPAQUE(0)) | either_state(OPAQUE(3), OPAQUE(1)) << 16);
  hex("second", second_copy(OPAQUE(3)));
  return 3;
}
