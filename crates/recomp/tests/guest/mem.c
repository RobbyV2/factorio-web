#include "sys.h"

struct big {
  u64 a, b, c, d;
  u32 e;
  u16 f;
  u8 g;
  i8 h;
};

static u8 buf[512] __attribute__((aligned(16)));
static struct big table[8];

__attribute__((noinline)) static u64 sum(const u8 *p, u64 n) {
  u64 s = 0;
  for (u64 i = 0; i < n; i++) s = s * 131 + p[i];
  return s;
}

__attribute__((noinline)) static void copy(struct big *d, const struct big *s) { *d = *s; }

__attribute__((noinline)) static i64 loads(const void *p) {
  const i8 *b = p;
  const i16 *h = p;
  const i32 *w = p;
  const u16 *uh = p;
  return b[3] + h[5] * 3 + w[7] * 5 + uh[9] + *(const i64 *)((const u8 *)p + 1) + *(const i32 *)((const u8 *)p + 3);
}

__attribute__((noinline)) static void stores(u8 *p, u64 v) {
  p[1] = (u8)v;
  *(u16 *)(p + 3) = (u16)(v >> 8);
  *(u32 *)(p + 7) = (u32)(v >> 16);
  *(u64 *)(p + 13) = v * 3;
}

int main(void) {
  u64 hints[] = {(u64)(buf + 64), 0, 32, (64ul << 20) - 64, 1ul << 32, ~0ul};
  for (int i = 0; i < sizeof(hints) / sizeof(hints[0]); i++)
    __asm__ volatile("prfum pldl1keep, [%0, #-64]\n prfm pldl1keep, [%0]\n prfm pldl1keep, [%0, #64]"
                     : : "r"(hints[i]));
  for (int i = 0; i < 512; i++) buf[i] = (u8)(i * 37 + 11);
  hex("sum", sum(buf, 512));
  hex("loads", (u64)loads(buf + OPAQUE(5)));
  hex("loads2", (u64)loads(buf + OPAQUE(200)));
  stores(buf + OPAQUE(17), 0x0123456789abcdef);
  hex("stores", sum(buf, 64));
  for (int i = 0; i < 8; i++) table[i] = (struct big){i, i * 2u, ~(u64)i, i * 3u, (u32)-i, (u16)(i * 1000), (u8)(250 + i), (i8)(-i * 20)};
  for (int i = 0; i < 7; i++) copy(&table[i + 1], &table[i]);
  hex("copy", sum((const u8 *)table, sizeof table));
  u64 acc = 0;
  for (int i = 0; i < 8; i++) acc = acc * 7 + (u64)table[i].h + table[i].g + table[i].f + table[i].e;
  hex("fields", acc);
  u64 pairs[16];
  for (int i = 0; i < 16; i++) pairs[i] = (u64)i << 40 | (u64)i * 0x1111;
  u64 *q = pairs;
  u64 t = 0;
  for (int i = 0; i < 8; i++) {
    u64 x, y;
    __asm__("ldp %0, %1, [%2], #16" : "=r"(x), "=r"(y), "+r"(q));
    t += x ^ y * 3;
  }
  hex("ldp-post", t);
  u8 *p = buf + OPAQUE(67);
#pragma clang loop unroll(disable)
  for (int i = 0; i < 8; i++) {
    u64 hi, x, y;
    __asm__ volatile("stur %4, [%0, #-24]\n ldur %w1, [%0, #-20]\n"
                     "ldp %2, %3, [%0], #8\n stp %3, %2, [%0, #8]!"
                     : "+&r"(p), "=&r"(hi), "=&r"(x), "=&r"(y) : "r"(t) : "memory");
    t = t * 7 + hi + x + y;
  }
  hex("grouped", t ^ sum(buf + 43, 168));
  q = pairs + 15;
  for (int i = 0; i < 4; i++) {
    u64 x;
    __asm__("ldr %0, [%1, #-8]!" : "=r"(x), "+r"(q));
    t = t * 5 + x;
  }
  hex("ldr-pre", t);
  i64 idx = OPAQUE(-3);
  i32 widx = OPAQUE(-2);
  u64 r;
  __asm__("ldrsh %0, [%1, %2, lsl #1]" : "=r"(r) : "r"(buf + 64), "r"(idx));
  hex("ldrsh-reg", r);
  __asm__("ldrsb %w0, [%1, %w2, sxtw]" : "=r"(r) : "r"(buf + 64), "r"(widx));
  hex("ldrsb-sxtw", r);
  __asm__("ldr %w0, [%1, %w2, uxtw #2]" : "=r"(r) : "r"(buf), "r"(7));
  hex("ldr-uxtw", r);
  u64 lit;
  __asm__("ldr %0, 1f\n b 2f\n .p2align 3\n1: .quad 0x1122334455667788\n2:" : "=r"(lit));
  hex("literal", lit);
  return (int)(t & 127);
}
