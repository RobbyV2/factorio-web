#include "sys.h"

static const u64 vals[] = {0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0x7fffffff, 0x80000000, 0xffffffff,
                           0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
                           0x123456789abcdef0, 0xfedcba9876543210, 3, 0xfffffffffffffffd};
#define N (sizeof vals / sizeof vals[0])

#define FLAGS2(name, insn, a, b)                                                    \
  ({                                                                                \
    u64 r_, f_;                                                                     \
    __asm__ volatile(insn " %0, %2, %3\n mrs %1, nzcv" : "=&r"(r_), "=r"(f_) : "r"(a), "r"(b) : "cc"); \
    r_ ^ f_;                                                                        \
  })
#define FLAGS2W(name, insn, a, b)                                                     \
  ({                                                                                  \
    u64 r_, f_;                                                                       \
    __asm__ volatile(insn " %w0, %w2, %w3\n mrs %1, nzcv" : "=&r"(r_), "=r"(f_) : "r"(a), "r"(b) : "cc"); \
    r_ ^ f_;                                                                          \
  })
#define CARRY(insn, a, b, cin)                                                                       \
  ({                                                                                                 \
    u64 r_, f_;                                                                                      \
    __asm__ volatile("msr nzcv, %4\n" insn " %0, %2, %3\n mrs %1, nzcv" : "=&r"(r_), "=&r"(f_) : "r"(a), "r"(b), "r"(cin) : "cc"); \
    r_ ^ f_ * 3;                                                                                     \
  })
#define OP2(insn, a, b)                                          \
  ({                                                             \
    u64 r_;                                                      \
    __asm__ volatile(insn " %0, %1, %2" : "=r"(r_) : "r"(a), "r"(b)); \
    r_;                                                          \
  })
#define OP2W(insn, a, b)                                             \
  ({                                                                 \
    u64 r_;                                                          \
    __asm__ volatile(insn " %w0, %w1, %w2" : "=r"(r_) : "r"(a), "r"(b)); \
    r_;                                                              \
  })
#define OP1(insn, a)                                     \
  ({                                                     \
    u64 r_;                                              \
    __asm__ volatile(insn " %0, %1" : "=r"(r_) : "r"(a)); \
    r_;                                                  \
  })
#define OP1W(insn, a)                                        \
  ({                                                         \
    u64 r_;                                                  \
    __asm__ volatile(insn " %w0, %w1" : "=r"(r_) : "r"(a)); \
    r_;                                                      \
  })

// every condition after a compare, which the translation evaluates from the compared operands
#define CSET(set, cnd, a, b)                                                               \
  ({                                                                                       \
    u64 r_;                                                                                \
    __asm__ volatile(set "\n cset %0, " cnd : "=r"(r_) : "r"(a), "r"(b) : "cc");          \
    r_;                                                                                    \
  })
#define CONDS(set, a, b)                                                                                    \
  (CSET(set, "eq", a, b) | CSET(set, "ne", a, b) << 1 | CSET(set, "hs", a, b) << 2 |                       \
   CSET(set, "lo", a, b) << 3 | CSET(set, "mi", a, b) << 4 | CSET(set, "pl", a, b) << 5 |                  \
   CSET(set, "vs", a, b) << 6 | CSET(set, "vc", a, b) << 7 | CSET(set, "hi", a, b) << 8 |                  \
   CSET(set, "ls", a, b) << 9 | CSET(set, "ge", a, b) << 10 | CSET(set, "lt", a, b) << 11 |                \
   CSET(set, "gt", a, b) << 12 | CSET(set, "le", a, b) << 13)

static u64 mix(u64 h, u64 v) { return (h ^ v) * 0x100000001b3ull + (h >> 29); }

// Retain the high word before a destructive shift. The last two products
// have a near-miss reciprocal and a second predecessor at the shift.
u64 quotients(u64, u64);
__asm__(".globl quotients\n.type quotients, %function\nquotients:\n"
        " mov x2, #0xcccccccccccccccc\n movk x2, #0xcccd\n"
        " umulh x3, x0, x2\n umulh x2, x1, x2\n eor x0, x3, x0\n"
        " lsr x3, x3, #3\n lsr x2, x2, #3\n add x0, x0, x3\n eor x0, x0, x2\n"
        " mov x4, #0x8888888888888888\n movk x4, #0x8889\n"
        " umulh x1, x4, x1\n lsr x1, x1, #5\n eor x0, x0, x1\n"
        " movk x4, #0x888a\n umulh x5, x0, x4\n lsr x5, x5, #5\n add x0, x0, x5\n"
        " movk x4, #0x8889\n tbz x0, #0, 1f\n umulh x5, x0, x4\n"
        "1: lsr x5, x5, #5\n eor x0, x0, x5\n ret\n.size quotients, .-quotients\n");

__attribute__((noinline)) static u64 cond(u64 a, u64 b) {
  u64 h = 0;
  h = mix(h, a < b), h = mix(h, (i64)a < (i64)b), h = mix(h, a == b), h = mix(h, a >= b);
  h = mix(h, (i64)a > (i64)b ? a : b), h = mix(h, a <= b ? a + 1 : ~b), h = mix(h, (i32)a < (i32)b ? -a : b);
  h = mix(h, a > b && (i64)b > 0), h = mix(h, (u32)a > (u32)b);
  return h;
}

int main(void) {
  u64 h = 0;
  for (u64 i = 0; i < N; i++)
    for (u64 j = 0; j < N; j++) {
      u64 a = OPAQUE(vals[i]), b = OPAQUE(vals[j]);
      h = mix(h, quotients(a, b));
      h = mix(h, FLAGS2(x, "adds", a, b));
      h = mix(h, FLAGS2(x, "subs", a, b));
      h = mix(h, FLAGS2W(x, "adds", a, b));
      h = mix(h, FLAGS2W(x, "subs", a, b));
      h = mix(h, FLAGS2(x, "ands", a, b));
      h = mix(h, FLAGS2W(x, "bics", a, b));
      for (u64 c = 0; c < 2; c++) {
        h = mix(h, CARRY("adcs", a, b, c << 29));
        h = mix(h, CARRY("sbcs", a, b, c << 29));
        h = mix(h, CARRY("adc", a, b, c << 29));
        h = mix(h, CARRY("sbc", a, b, c << 29));
      }
      h = mix(h, OP2("udiv", a, b));
      h = mix(h, OP2("sdiv", a, b));
      h = mix(h, OP2W("udiv", a, b));
      h = mix(h, OP2W("sdiv", a, b));
      h = mix(h, OP2("umulh", a, b));
      h = mix(h, OP2("smulh", a, b));
      h = mix(h, OP2("lsl", a, b));
      h = mix(h, OP2("asr", a, b));
      h = mix(h, OP2W("ror", a, b));
      h = mix(h, OP2W("lsr", a, b));
      h = mix(h, OP2("eon", a, b));
      h = mix(h, a * b + (a >> (b & 63)) - (b << (a & 31)));
      h = mix(h, (u32)a * (u32)b);
      h = mix(h, (i64)(i32)a * (i64)(i32)b);
      h = mix(h, (u64)(u32)a * (u32)b + b);
      h = mix(h, cond(a, b));
      h = mix(h, CONDS("cmp %1, %2", a, b) | CONDS("cmp %w1, %w2", a, b) << 14);
      h = mix(h, CONDS("cmn %1, %2", a, b) | CONDS("cmn %w1, %w2", a, b) << 14);
      h = mix(h, CONDS("tst %1, %2", a, b) | CONDS("tst %w1, %w2", a, b) << 14);
      h = mix(h, CONDS("cmp %w1, %w2\n ccmp %w2, #11, #8, ge", a, b));
      h = mix(h, CONDS("cmp %1, %2\n ccmp %2, %1, #4, le\n ccmn %1, %2, #10, gt", a, b));
      h = mix(h, a % (b | 1) + (i64)a % ((i64)b | 1));
      __asm__ volatile("cmp %1, %2\n ccmp %1, #3, #5, ne\n mrs %0, nzcv" : "=r"(b) : "r"(a), "r"(b) : "cc");
      h = mix(h, b);
    }
    hex("pairs", h);
  for (u64 i = 0; i < N; i++) {
    u64 a = OPAQUE(vals[i]);
    hex("clz", OP1("clz", a) | OP1W("clz", a) << 8 | OP1("cls", a) << 16 | OP1W("cls", a) << 24);
    hex("rbit", OP1("rbit", a) ^ OP1W("rbit", a));
    hex("rev", OP1("rev", a) ^ OP1W("rev", a) ^ OP1("rev16", a) ^ OP1("rev32", a));
    u64 x;
    __asm__("ubfx %0, %1, #5, #17" : "=r"(x) : "r"(a));
    hex("ubfx", x);
    __asm__("sbfx %0, %1, #3, #40" : "=r"(x) : "r"(a));
    hex("sbfx", x);
    __asm__("sbfiz %0, %1, #7, #9" : "=r"(x) : "r"(a));
    hex("sbfiz", x);
    __asm__("ubfiz %w0, %w1, #30, #2" : "=r"(x) : "r"(a));
    hex("ubfiz", x);
    x = 0x5555555555555555;
    __asm__("bfi %0, %1, #12, #20" : "+r"(x) : "r"(a));
    hex("bfi", x);
    __asm__("bfxil %w0, %w1, #4, #8" : "+r"(x) : "r"(a));
    hex("bfxil", x);
    __asm__("extr %0, %1, %2, #13" : "=r"(x) : "r"(a), "r"(~a));
    hex("extr", x);
    __asm__("extr %w0, %w1, %w2, #31" : "=r"(x) : "r"(a), "r"(a * 3));
    hex("extrw", x);
    __asm__("sxtb %0, %w1\n sxth %w0, %w0" : "=r"(x) : "r"(a));
    hex("sxt", x);
    __asm__("movk %0, #0xbeef, lsl #32\n movk %w0, #0x1234, lsl #16" : "+r"(a));
    hex("movk", a);
    __asm__("mov %0, #-2\n mov %w1, #-3" : "=r"(x), "=r"(a));
    hex("movn", x ^ a);
    // a word index zero-extended to 64 bits before the shift
    __asm__("add %0, %1, %w1, uxtw #3\n subs %0, %0, %w1, uxtw #4\n cinc %0, %0, hi" : "=&r"(x) : "r"(a) : "cc");
    hex("uxtw", x);
  }
  u64 crc;
  __asm__(".arch_extension crc\n crc32x %w0, %w1, %2\n crc32cb %w0, %w0, %w2" : "=r"(crc) : "r"(0xffffffffu), "r"(0x1234567890abcdefull));
  hex("crc", crc);
  u64 frq, t0, t1;
  __asm__ volatile("mrs %0, cntfrq_el0\n mrs %1, cntvct_el0\n mrs %2, cntvct_el0" : "=r"(frq), "=r"(t0), "=r"(t1));
  hex("counter", frq ^ (t0 != 0 && t1 >= t0));
  return (int)(h & 63);
}

// never called: SVE and SME encodings, SME state and breakpoints trap on the modeled CPU
__asm__(".globl undefined\n.type undefined, %function\nundefined:\n .arch_extension sve\n .arch_extension sme\n"
        " cntd x0\n mrs x1, tpidr2_el0\n smstart\n str za[w12, 0], [x0]\n brk #0x3e8\n.size undefined, .-undefined\n");
