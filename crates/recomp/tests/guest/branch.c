#include "sys.h"

__attribute__((noinline)) static u64 dense(u64 x) {
  switch (x) {
  case 0: return 11;
  case 1: return x * 7;
  case 2: return 5;
  case 3: return x << 9;
  case 4: return 99;
  case 5: return x ^ 0x55;
  case 6: return 1;
  case 7: return 1234;
  case 8: return x + 8;
  case 9: return 3;
  case 10: return x * x;
  case 12: return 77;
  case 13: return 0;
  default: return x * 3 + 1;
  }
}

__attribute__((noinline)) static int small(int x) {
  switch (x & 15) {
  case 0: return 3; case 1: return 8; case 2: return 1; case 3: return 9;
  case 4: return 2; case 5: return 7; case 6: return 0; case 7: return 5;
  case 8: return 6; case 9: return 4; case 10: return 13; case 11: return 12;
  default: return -1;
  }
}

__attribute__((noinline)) static u64 sparse(u64 x) {
  switch (x) {
  case 3: return 1;
  case 1000: return 2;
  case 77777: return 3;
  case 0xffffffff: return 4;
  default: return 0;
  }
}

static u64 f0(u64 x) { return x + 1; }
static u64 f1(u64 x) { return x * 3; }
static u64 f2(u64 x) { return x ^ 0xff; }
static u64 f3(u64 x) { return x >> 1; }
static u64 (*const ops[])(u64) = {f0, f1, f2, f3};

// Cross a dispatch group boundary, alternating indirect calls and tail jumps.
typedef u64 (*Hop)(u64, u64);
enum { HOPS = 257 };
static const Hop hops[HOPS];
#define ROW(M, h) M(h,0) M(h,1) M(h,2) M(h,3) M(h,4) M(h,5) M(h,6) M(h,7) \
                  M(h,8) M(h,9) M(h,a) M(h,b) M(h,c) M(h,d) M(h,e) M(h,f)
#define ALL(M) ROW(M,0) ROW(M,1) ROW(M,2) ROW(M,3) ROW(M,4) ROW(M,5) ROW(M,6) ROW(M,7) \
               ROW(M,8) ROW(M,9) ROW(M,a) ROW(M,b) ROW(M,c) ROW(M,d) ROW(M,e) ROW(M,f) M(1,00)
#define HOP(h,l) static u64 hop##h##l(u64 left, u64 value) { \
  if (!left) return value; \
  __attribute__((musttail)) return hops[left % HOPS](left - 1, value * 33 + 0x##h##l); \
}
ALL(HOP)
#define ENTRY(h,l) hop##h##l,
static const Hop hops[HOPS] = { ALL(ENTRY) };
#undef ENTRY
#undef HOP
#undef ALL
#undef ROW

static u64 grouped(u64 h) {
  for (u64 i = 0; i < HOPS; i++) h = hops[OPAQUE(i)](HOPS + 1, h);
  return h;
}

// The stack pair has the opposite lane order to the register file. The callee reads both.
u64 pair(u64 a, u64 b);
__asm__(".globl pair\n.type pair, %function\npair:\n"
        " stp x29, x30, [sp, #-48]!\n stp x20, x19, [sp, #16]\n"
        " mov x19, x0\n mov x20, x1\n cbz x0, 1f\n stp x20, x19, [sp, #32]\n"
        " add x16, x0, #7\n sub x17, x1, #3\n bl observe_pair\n"
        "1: ldp x20, x19, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n.size pair, .-pair\n"
        ".type observe_pair, %function\nobserve_pair:\n"
        " ldr x1, [sp, #32]\n ldr x2, [sp, #40]\n sub x0, x19, x20\n"
        " add x0, x0, x1, lsl #2\n sub x0, x0, x2, lsl #3\n eor x0, x0, x16\n"
        " add x0, x0, x17\n ret\n.size observe_pair, .-observe_pair\n");

// Observe the result immediately after return. Modes 0 and 1 restore the entry state
// except for a live result. Mode 2 follows a store and mode 3 adjusts the result after
// dismantling the frame. Both must keep the ordinary epilogue.
u64 probe_frame(u64 mode);
__asm__(".globl probe_frame\n.type probe_frame, %function\nprobe_frame:\n"
        " stp x29, x30, [sp, #-32]!\n stp x20, x19, [sp, #16]\n mov x19, #7\n mov x20, #11\n"
        " mov x1, x0\n bl early\n add x0, x0, x19\n add x0, x0, x20, lsl #4\n"
        " ldp x20, x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n.size probe_frame, .-probe_frame\n"
        ".type early, %function\nearly:\n"
        " sub sp, sp, #48\n stp x29, x30, [sp]\n str x21, [sp, #16]\n stp x20, x19, [sp, #32]\n"
        " mov x29, sp\n mov x19, x0\n cbz x1, 1f\n add x0, x0, #17\n cmp x1, #1\n b.eq 1f\n"
        " cmp x1, #3\n b.eq 2f\n str x0, [sp, #24]\n cbnz x1, 1f\n add x0, x0, #1\n"
        "1: ldp x20, x19, [sp, #32]\n ldr x21, [sp, #16]\n ldp x29, x30, [sp]\n add sp, sp, #48\n ret\n"
        "2: ldp x20, x19, [sp, #32]\n ldr x21, [sp, #16]\n ldp x29, x30, [sp]\n add sp, sp, #48\n"
        " add x0, x0, #9\n ret\n.size early, .-early\n");

__attribute__((noinline)) static u64 fib(u64 n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }

__attribute__((noinline)) static u64 collatz(u64 n) {
  u64 steps = 0;
  while (n != 1) n = n & 1 ? 3 * n + 1 : n / 2, steps++;
  return steps;
}

__attribute__((noinline)) static u64 tail(u64 n, u64 acc) { return n ? tail(n - 1, acc * 3 + n) : acc; }

u64 compare_then_branch(u64 x, u64 a, u64 b);
// flags set in one function and consumed after a branch into another entry
__asm__(".globl compare_then_branch\n.type compare_then_branch, %function\ncompare_then_branch:\n cmp x0, #5\n b select_lt\n"
        ".size compare_then_branch, .-compare_then_branch\n"
        ".globl select_lt\n.type select_lt, %function\nselect_lt:\n csel x0, x1, x2, lt\n ret\n.size select_lt, .-select_lt\n");

static u64 acc;
__attribute__((noinline)) static void act(u64 x) {
  switch (x) {
  case 0: acc += 3; break;
  case 1: acc ^= acc << 7; break;
  case 2: acc = fib(5) + acc; break;
  case 3: acc *= 11; break;
  case 4: acc -= 2; break;
  case 5: acc = acc >> 3 | 1; break;
  case 6: acc += dense(acc & 15); break;
  case 7: acc = ~acc; break;
  case 9: acc += 1000; break;
  case 10: acc = acc * acc; break;
  case 11: acc = fib(3) * 7; break;
  case 12: acc -= 999; break;
  case 13: acc = acc << 2; break;
  case 14: acc |= 0x10; break;
  case 15: acc = tail(3, acc); break;
  case 16: acc ^= 0x5555; break;
  case 17: acc = acc / 3; break;
  default: acc += x; break;
  }
}

__attribute__((noinline)) static i32 signed_cases(i32 x) {
  i32 r = 0;
  switch (x) {
  case -3: r = collatz(7); break;
  case -2: r = 17; acc++; break;
  case -1: r = (i32)fib(7); break;
  case 0: r = -5; acc--; break;
  case 1: r = (i32)tail(5, 2); break;
  case 2: r = 9; acc += 2; break;
  case 3: r = (i32)collatz(9); break;
  case 4: r = 4; acc *= 3; break;
  case 5: r = (i32)fib(4); break;
  case 6: r = 66; acc ^= 6; break;
  case 7: r = (i32)collatz(11); break;
  case 8: r = 88; acc += 8; break;
  case 9: r = (i32)tail(2, 9); break;
  case 10: r = 1010; acc -= 10; break;
  case 11: r = (i32)collatz(13); break;
  }
  return r;
}

// The address of the jump table is set outside the loop.
__attribute__((noinline)) static u64 interpret(const u8 *code) {
  u64 a = 1, b = 0;
  for (;;) {
    switch (*code++) {
    case 0: return a ^ b;
    case 1: a += b; break;
    case 2: b = a * 3; break;
    case 3: a ^= b >> 2; break;
    case 4: b -= 7; break;
    case 5: a = a << 5 | a >> 59; break;
    case 6: b += *code++; break;
    case 7: acc += a; a = b; b = acc; break;
    case 8: a = ~a; break;
    case 9: a -= b >> 1; break;
    case 10: b *= b; break;
    case 11: a |= b << 3; break;
    case 12: b += a >> 7; break;
    case 13: a ^= 0x55; break;
    default: b ^= 0x9e37; break;
    }
  }
}

#define CASES case 0: return x + 9; case 1: return x * 5; case 2: return x << 3; case 3: return fib(x & 3); case 4: return x ^ 77; \
  case 5: return x - 1; case 6: return acc + x; case 7: return ~x; case 8: return x % 7; case 9: return x | 0x100;
// The index is masked again behind the comparison, and lies on the stack over it.
__attribute__((noinline)) static u64 masked(u64 x) { switch ((u8)x) { CASES } return 1; }
__attribute__((noinline, optnone)) static u64 spilled(u64 x) { switch (x) { CASES } return 2; }

int main(void) {
  u64 h = 0;
  static const u8 program[] = {2, 1, 3, 6, 200, 4, 5, 7, 8, 9, 1, 2, 77, 5, 12, 10, 11, 255, 3, 8, 13, 14, 7, 6, 0, 1, 0};
  hex("interpret", interpret(program));
  for (u64 i = 0; i < 12; i++) h = h * 31 + masked(OPAQUE(i + 256 * i)) + spilled(OPAQUE(i));
  hex("masked, spilled", h);
  for (u64 i = 0; i < 20; i++) h = h * 31 + dense(OPAQUE(i));
  hex("dense", h);
  for (int i = -20; i < 40; i++) h = h * 31 + (u64)small(OPAQUE(i));
  hex("small", h);
  u64 sv[] = {0, 3, 1000, 77777, 0xffffffff, 5};
  for (int i = 0; i < 6; i++) h = h * 31 + sparse(OPAQUE(sv[i]));
  hex("sparse", h);
  for (u64 i = 0; i < 32; i++) h = ops[OPAQUE(i) & 3](h);
  hex("indirect", h);
  hex("grouped", grouped(h));
  hex("pair", pair(OPAQUE(0x123456789abcdef0ul), OPAQUE(0xfedcba9876543210ul)));
  hex("pair exit", pair(OPAQUE(0), 17));
  for (u64 i = 0; i < 4; i++) hex("frame", probe_frame(OPAQUE(i)));
  for (u64 i = 0; i < 60; i++) act(OPAQUE(i * 7 % 23));
  hex("act", acc);
  for (i32 i = -6; i < 14; i++) h = h * 31 + (u64)signed_cases(OPAQUE(i));
  hex("signed", h + acc);
  hex("flags", compare_then_branch(OPAQUE(3), 10, 20) * 100 + compare_then_branch(OPAQUE(7), 10, 20));
  hex("fib", fib(OPAQUE(24)));
  hex("collatz", collatz(OPAQUE(27)) + collatz(OPAQUE(97)));
  hex("tail", tail(OPAQUE(1000), 1));
  return (int)(h & 31);
}
