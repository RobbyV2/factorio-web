#define FN(name, body) ".globl " #name "\n.type " #name ", %function\n" #name ":\n.cfi_startproc\n" body ".cfi_endproc\n.size " #name ", .-" #name "\n"

// linked with throw.cc, whose main calls `catches`
extern "C" {
void throws(unsigned long v) { if (v) throw v; }
}
// `leaves` changes x19 and has no unwind rule for it, `keeps` has one: what x19 is at a pad is the unwinder's to say
__asm__(FN(leaves, " stp x29, x30, [sp, #-16]!\n .cfi_def_cfa_offset 16\n .cfi_offset 29, -16\n .cfi_offset 30, -8\n"
                   " add x19, x19, #5\n bl throws\n ldp x29, x30, [sp], #16\n ret\n")
        FN(keeps, " stp x29, x30, [sp, #-32]!\n .cfi_def_cfa_offset 32\n .cfi_offset 29, -32\n .cfi_offset 30, -24\n"
                  " str x19, [sp, #16]\n .cfi_offset 19, -16\n mov x19, #9\n bl throws\n ldr x19, [sp, #16]\n"
                  " ldp x29, x30, [sp], #32\n ret\n")
        FN(catches, " .cfi_personality 0x1b, __gxx_personality_v0\n .cfi_lsda 0x1b, .Llsda\n"
                    " stp x29, x30, [sp, #-48]!\n .cfi_def_cfa_offset 48\n .cfi_offset 29, -48\n .cfi_offset 30, -40\n"
                    " stp x19, x20, [sp, #16]\n .cfi_offset 19, -32\n .cfi_offset 20, -24\n"
                    " mov x20, x0\n mov x19, #0x70\n"
                    ".Lfirst:\n bl keeps\n b 1f\n.Lpad1:\n str x19, [sp, #32]\n bl __cxa_begin_catch\n bl __cxa_end_catch\n ldr x19, [sp, #32]\n"
                    "1: mov x0, x20\n"
                    ".Lsecond:\n bl leaves\n b 2f\n.Lpad2:\n str x19, [sp, #32]\n bl __cxa_begin_catch\n bl __cxa_end_catch\n ldr x19, [sp, #32]\n"
                    "2: add x0, x20, x19, lsl #16\n ldp x19, x20, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n")
        ".pushsection .gcc_except_table, \"a\"\n.balign 4\n.Llsda:\n .byte 0xff, 0x9b\n .uleb128 .Ltypes - .Lsites\n"
        ".Lsites:\n .byte 1\n .uleb128 .Lend - .Lbegin\n"
        ".Lbegin:\n .uleb128 .Lfirst - catches\n .uleb128 4\n .uleb128 .Lpad1 - catches\n .uleb128 1\n"
        " .uleb128 .Lsecond - catches\n .uleb128 4\n .uleb128 .Lpad2 - catches\n .uleb128 1\n"
        ".Lend:\n .byte 1, 0\n .balign 4\n .4byte 0\n.Ltypes:\n.popsection\n");
