#include "sys.h"

typedef u64 jmpbuf[21];
int _setjmp(jmpbuf b);
_Noreturn void jump(jmpbuf b, int v);
u64 catcher(u64 depth);
u64 nested(u64 outer);

// glibc-style setjmp/longjmp, and a frame whose landing pad is reached like libgcc's uw_install_context:
// callee-saved registers and sp restored, then br to the pad listed in the frame's LSDA
__asm__(".globl _setjmp\n.type _setjmp, %function\n_setjmp:\n"
        " stp x19, x20, [x0]\n stp x21, x22, [x0, #16]\n stp x23, x24, [x0, #32]\n stp x25, x26, [x0, #48]\n"
        " stp x27, x28, [x0, #64]\n stp x29, x30, [x0, #80]\n mov x2, sp\n str x2, [x0, #96]\n"
        " stp d8, d9, [x0, #104]\n stp d10, d11, [x0, #120]\n stp d12, d13, [x0, #136]\n stp d14, d15, [x0, #152]\n"
        " mov w0, #0\n ret\n.size _setjmp, .-_setjmp\n"
        ".globl jump\n.type jump, %function\njump:\n"
        " ldp x19, x20, [x0]\n ldp x21, x22, [x0, #16]\n ldp x23, x24, [x0, #32]\n ldp x25, x26, [x0, #48]\n"
        " ldp x27, x28, [x0, #64]\n ldp x29, x30, [x0, #80]\n ldr x2, [x0, #96]\n mov sp, x2\n"
        " ldp d8, d9, [x0, #104]\n ldp d10, d11, [x0, #120]\n ldp d12, d13, [x0, #136]\n ldp d14, d15, [x0, #152]\n"
        " mov w0, w1\n br x30\n.size jump, .-jump\n"
        ".globl catcher\n.type catcher, %function\ncatcher:\n"
        " .cfi_startproc\n .cfi_lsda 0x1b, .Llsda\n"
        " stp x29, x30, [sp, #-32]!\n .cfi_def_cfa_offset 32\n .cfi_offset 29, -32\n .cfi_offset 30, -24\n"
        " mov x29, sp\n str x19, [sp, #16]\n .cfi_offset 19, -16\n"
        " mov x19, #77\n adr x1, .Lpad\n mov x2, sp\n"
        ".Lcall:\n bl thrower\n mov x0, #0\n b .Lout\n"
        ".Lpad:\n add x0, x0, x19\n"
        ".Lout:\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n"
        " .cfi_endproc\n.size catcher, .-catcher\n"
        ".pushsection .gcc_except_table, \"a\"\n.Llsda:\n .byte 0xff, 0xff, 0x01\n .uleb128 .Lcs_end - .Lcs\n"
        ".Lcs:\n .uleb128 .Lcall - catcher\n .uleb128 4\n .uleb128 .Lpad - catcher\n .uleb128 0\n.Lcs_end:\n.popsection\n");

// The outer copy of `nested` calls the inner one at .Lncall, covered by .Lnpad. The inner copy calls `transfer`, whose
// return address is .Lnpad, and `transfer` lands at .Lnpad in the outer frame: the inner frame sees its own return
// address and must still unwind.
__asm__(".globl transfer\n.type transfer, %function\ntransfer:\n"
        " mov x19, #77\n mov x29, x2\n mov sp, x2\n br x1\n.size transfer, .-transfer\n"
        ".globl nested\n.type nested, %function\nnested:\n"
        " .cfi_startproc\n .cfi_lsda 0x1b, .Lnlsda\n"
        " stp x29, x30, [sp, #-32]!\n .cfi_def_cfa_offset 32\n .cfi_offset 29, -32\n .cfi_offset 30, -24\n"
        " mov x29, sp\n str x19, [sp, #16]\n .cfi_offset 19, -16\n"
        " cbz x0, .Lninner\n"
        " mov x19, #77\n adr x1, .Lnpad\n mov x2, sp\n mov x0, #0\n"
        ".Lncall:\n bl nested\n mov x0, #0\n b .Lnout\n"
        ".Lninner:\n mov x19, #55\n mov x0, #5\n bl transfer\n"
        ".Lnpad:\n add x0, x0, x19\n"
        ".Lnout:\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n"
        " .cfi_endproc\n.size nested, .-nested\n"
        ".pushsection .gcc_except_table, \"a\"\n.Lnlsda:\n .byte 0xff, 0xff, 0x01\n .uleb128 .Lncs_end - .Lncs\n"
        ".Lncs:\n .uleb128 .Lncall - nested\n .uleb128 4\n .uleb128 .Lnpad - nested\n .uleb128 0\n.Lncs_end:\n.popsection\n");

__attribute__((noinline)) u64 thrower(u64 depth, u64 pad, u64 sp) {
  volatile u64 frame[3] = {depth, pad, sp};
  if (depth) return thrower(depth - 1, pad, sp) + frame[0];
  register u64 x0 __asm__("x0") = frame[0] + 5, x6 __asm__("x6") = frame[1], x7 __asm__("x7") = frame[2];
  __asm__ volatile("mov x19, #77\n mov x29, x7\n mov sp, x7\n br x6" : : "r"(x0), "r"(x6), "r"(x7));
  __builtin_unreachable();
}

// x21 is read only on the way back through the exception handler.
u64 through_handler(u64);
__asm__(".globl through_handler\n.type through_handler, %function\nthrough_handler:\n"
        " .cfi_startproc\n stp x21, x30, [sp, #-16]!\n mov x21, x0\n bl handler\n ldp x21, x30, [sp], #16\n ret\n"
        " .cfi_endproc\n.size through_handler, .-through_handler\n"
        ".globl handler\n.type handler, %function\nhandler:\n"
        " .cfi_startproc\n .cfi_lsda 0x1b, .Lhlsda\n"
        " stp x29, x30, [sp, #-32]!\n mov x29, sp\n str x19, [sp, #16]\n"
        " mov x19, #77\n adr x1, .Lhpad\n mov x2, sp\n mov x0, #5\n"
        ".Lhcall:\n bl transfer\n mov x0, #0\n b .Lhout\n"
        ".Lhpad:\n add x0, x0, x21\n"
        ".Lhout:\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n"
        " .cfi_endproc\n.size handler, .-handler\n"
        ".pushsection .gcc_except_table, \"a\"\n.Lhlsda:\n .byte 0xff, 0xff, 0x01\n .uleb128 .Lhcs_end - .Lhcs\n"
        ".Lhcs:\n .uleb128 .Lhcall - handler\n .uleb128 4\n .uleb128 .Lhpad - handler\n .uleb128 0\n.Lhcs_end:\n.popsection\n");

static jmpbuf buf;
static volatile u64 trail;

__attribute__((noinline)) static u64 dive(u64 n, u64 acc) {
  volatile u64 local[4] = {n, acc, n * acc, ~n};
  trail = trail * 31 + local[2];
  if (n == 0) jump(buf, (int)(acc & 0xff) + 1);
  return dive(n - 1, acc * 3 + n) + local[3];
}

__attribute__((noinline)) static u64 guarded(u64 n) {
  u64 keep = OPAQUE(n * 1000 + 7);
  int r = _setjmp(buf);
  if (r == 0) return dive(n, keep);
  return keep + (u64)r;
}

int main(void) {
  u64 h = 0;
  for (u64 n = 0; n < 6; n++) h = h * 131 + guarded(OPAQUE(n * 3));
  hex("longjmp", h);
  hex("trail", trail);
  for (u64 d = 0; d < 5; d++) h = h * 131 + catcher(OPAQUE(d));
  hex("landing", h);
  hex("handler", through_handler(37));
  register u64 keep __asm__("x19") = OPAQUE(1234);
  u64 r = nested(OPAQUE(1));
  __asm__ volatile("" : "+r"(keep));
  hex("nested", r ^ keep << 8);
  return 9;
}
