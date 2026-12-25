typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned u32;
typedef unsigned long u64;
typedef signed char i8;
typedef short i16;
typedef int i32;
typedef long i64;

__attribute__((noinline)) static long sys(long n, long a, long b, long c) {
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
}

void *memcpy(void *d, const void *s, u64 n) {
  u8 *p = (u8 *)d;
  const u8 *q = (const u8 *)s;
  while (n--) {
    *p++ = *q++;
    __asm__ volatile("");
  }
  return d;
}

void *memset(void *d, int c, u64 n) {
  u8 *p = (u8 *)d;
  while (n--) {
    *p++ = (u8)c;
    __asm__ volatile("");
  }
  return d;
}

static void put(const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  sys(64, 1, (long)s, n);
}

static void hex(const char *label, u64 v) {
  char b[17];
  for (int i = 15; i >= 0; i--, v >>= 4) b[i] = "0123456789abcdef"[v & 15];
  b[16] = '\n';
  put(label);
  put(" ");
  sys(64, 1, (long)b, 17);
}

static u64 bits(double d) {
  u64 v;
  __builtin_memcpy(&v, &d, 8);
  return v;
}

static u32 fbits(float f) {
  u32 v;
  __builtin_memcpy(&v, &f, 4);
  return v;
}

static u64 nzcv(void) {
  u64 v;
  __asm__ volatile("mrs %0, nzcv" : "=r"(v));
  return v;
}

#define OPAQUE(x) ({ __typeof__(+(x)) v_ = (x); __asm__ volatile("" : "+r"(v_)); v_; })

int main(void);

extern const u64 _DYNAMIC[] __attribute__((visibility("hidden")));
extern const char __ehdr_start[] __attribute__((visibility("hidden")));

__attribute__((used)) void start_c(void) {
  u64 base = (u64)__ehdr_start, rela = 0, size = 0;
  for (const u64 *d = _DYNAMIC; d[0]; d += 2) {
    if (d[0] == 7) rela = base + d[1];
    if (d[0] == 8) size = d[1];
  }
  for (u64 i = 0; i < size / 24; i++) {
    const u64 *r = (const u64 *)rela + 3 * i;
    if ((u32)r[1] == 1027) *(u64 *)(base + r[0]) = base + r[2];
  }
  sys(93, main(), 0, 0);
  for (;;) {}
}

__asm__(".globl _start\n_start:\n mov x29, #0\n mov x30, #0\n bl start_c\n");
