#include "sys.h"

static u8 a8;
static u16 a16;
static u32 a32;
static u64 a64;
static i32 s32;
static u64 pair[2] __attribute__((aligned(16)));

#define ROUND(a, T, v)                                                  \
  do {                                                                  \
    T e_ = (T)(v);                                                      \
    h = h * 31 + __atomic_fetch_add(&a, (T)(v), __ATOMIC_SEQ_CST);     \
    h = h * 31 + __atomic_fetch_sub(&a, (T)3, __ATOMIC_ACQ_REL);       \
    h = h * 31 + __atomic_fetch_and(&a, (T)~(v), __ATOMIC_RELEASE);    \
    h = h * 31 + __atomic_fetch_or(&a, (T)(v) << 1, __ATOMIC_ACQUIRE); \
    h = h * 31 + __atomic_fetch_xor(&a, (T)0x5a5a5a5a5a5a5a5a, 5);     \
    h = h * 31 + __atomic_exchange_n(&a, (T)(v) * 7, __ATOMIC_SEQ_CST); \
    h = h * 31 + __atomic_compare_exchange_n(&a, &e_, (T)1, 0, 5, 5);   \
    h = h * 31 + e_;                                                    \
    e_ = __atomic_load_n(&a, __ATOMIC_ACQUIRE);                         \
    h = h * 31 + __atomic_compare_exchange_n(&a, &e_, (T)(v) + 9, 1, 5, 5); \
    __atomic_store_n(&a, (T)(v) ^ 0x33, __ATOMIC_RELEASE);              \
    h = h * 31 + __atomic_load_n(&a, __ATOMIC_RELAXED);                 \
  } while (0)

int main(void) {
  u64 h = 0;
  for (u64 i = 0; i < 20; i++) {
    u64 v = OPAQUE(i * 0x9e3779b97f4a7c15ull);
    ROUND(a8, u8, v);
    ROUND(a16, u16, v);
    ROUND(a32, u32, v);
    ROUND(a64, u64, v);
    h = h * 31 + (u64)__atomic_fetch_max(&s32, (i32)v, 5) + (u64)__atomic_fetch_min(&s32, (i32)(v >> 7), 5);
    h = h * 31 + __atomic_fetch_max(&a32, (u32)v, 5) + __atomic_fetch_min(&a64, v >> 3, 5);
  }
  u64 t;
  __asm__ volatile("1: ldxr %0, [%1]\n add %0, %0, #3\n stxr wzr, %0, [%1]\n" : "=&r"(t) : "r"(&a64) : "memory");
  h = h * 31 + a64;
  u32 st;
  __asm__ volatile("ldxr %0, [%2]\n clrex\n stxr %w1, %0, [%2]" : "=&r"(t), "=&r"(st) : "r"(&a64) : "memory");
  h = h * 31 + st;
  for (u64 i = 0; i < 4; i++) {
    u64 lo, hi;
    u32 fail;
    __asm__ volatile("1: ldxp %0, %1, [%3]\n adds %0, %0, %4\n adc %1, %1, xzr\n stxp %w2, %0, %1, [%3]\n cbnz %w2, 1b"
                     : "=&r"(lo), "=&r"(hi), "=&r"(fail) : "r"(pair), "r"(OPAQUE(0xc000000000000001 + i)) : "memory", "cc");
    __asm__ volatile("1: ldaxp %0, %1, [%3]\n eor %0, %0, %1\n stlxp %w2, %1, %0, [%3]\n cbnz %w2, 1b"
                     : "=&r"(lo), "=&r"(hi), "=&r"(fail) : "r"(pair) : "memory");
    __asm__ volatile("1: ldxp %w0, %w1, [%3]\n add %w0, %w0, %w1\n stxp %w2, %w1, %w0, [%3]\n cbnz %w2, 1b"
                     : "=&r"(lo), "=&r"(hi), "=&r"(fail) : "r"(pair + 1) : "memory");
    h = h * 31 + pair[0], h = h * 31 + pair[1];
  }
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  hex("atomic", h);
  return (int)(h & 63);
}
