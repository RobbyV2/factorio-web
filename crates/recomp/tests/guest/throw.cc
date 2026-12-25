// A C++ exception thrown by libstdc++ and unwound by libgcc through translated frames, with cleanups and a rethrow.
extern "C" {
#include "sys.h"
}

// The C library calls libsupc++ and libgcc make on this path; everything else they link traps if reached.
extern "C" {
static u8 heap[1 << 16] __attribute__((aligned(16)));
static u64 used;
void *malloc(u64 n) {
  void *p = heap + used;
  used += (n + 15) & ~15ul;
  return used <= sizeof heap ? p : nullptr;
}
void free(void *) {}
[[noreturn]] void abort(void) {
  sys(93, 134, 0, 0);
  __builtin_trap();
}
int memcmp(const void *a, const void *b, u64 n) {
  const u8 *p = (const u8 *)a, *q = (const u8 *)b;
  for (; n; n--, p++, q++)
    if (*p != *q) return *p - *q;
  return 0;
}
int strcmp(const char *a, const char *b) {
  for (; *a && *a == *b; a++, b++) {}
  return (u8)*a - (u8)*b;
}
u64 strlen(const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  return n;
}
int pthread_once(int *once, void (*init)(void)) {
  if (!*once) *once = 1, init();
  return 0;
}
int pthread_mutex_lock(void *) { return 0; }
int pthread_mutex_unlock(void *) { return 0; }
void *stderr;

// glibc's lookup of the unwind table covering a code address: here the one PT_GNU_EH_FRAME of this executable
struct dl_find_object {
  u64 flags;
  const void *map_start, *map_end, *link_map, *eh_frame;
  u64 reserved[7];
};
int _dl_find_object(void *, dl_find_object *r) {
  const u8 *base = (const u8 *)__ehdr_start, *ph = base + *(const u64 *)(base + 32);
  for (u16 i = 0; i < *(const u16 *)(base + 56); i++, ph += *(const u16 *)(base + 54))
    if (*(const u32 *)ph == 0x6474e550) {
      *r = {0, base, (const void *)-1ul, nullptr, base + *(const u64 *)(ph + 16), {}};
      return 0;
    }
  return -1;
}

[[noreturn]] void unreached(void) { __builtin_trap(); }
#define UNREACHED(n) __asm__(".globl " #n "\n.set " #n ", unreached")
UNREACHED(realloc);
UNREACHED(memmove);
UNREACHED(strncmp);
UNREACHED(strchr);
UNREACHED(sprintf);
UNREACHED(fputs);
UNREACHED(fputc);
UNREACHED(fwrite);
UNREACHED(secure_getenv);
UNREACHED(__isoc23_strtoul);
UNREACHED(__getauxval);
UNREACHED(pthread_cond_wait);
UNREACHED(pthread_cond_broadcast);
}

struct Base {
  u64 v;
  virtual ~Base() {}
};
struct Derived : Base {
  explicit Derived(u64 x) { v = x; }
};
// a frame whose destructor runs while the exception passes through it
struct Guard {
  u64 *trail, k;
  ~Guard() { *trail = *trail * 31 + k; }
};

__attribute__((noinline)) static u64 thrower(u64 depth, u64 *trail) {
  Guard g{trail, depth};
  if (depth == 0) throw Derived(OPAQUE(77));
  return thrower(depth - 1, trail) + OPAQUE(depth);
}

__attribute__((noinline)) static u64 rethrower(u64 depth, u64 *trail) {
  try {
    return thrower(depth, trail);
  } catch (Base &b) {
    b.v += depth;
    throw;
  }
}

static u8 tls[256] __attribute__((aligned(64)));

extern "C" __attribute__((weak, noinline)) u64 catches(u64 v) { return v; }

int main(void) {
  __asm__ volatile("msr tpidr_el0, %0" : : "r"(tls));
  u64 h = 0, trail = 0;
  for (u64 d = 0; d < 6; d++) {
    try {
      h += rethrower(OPAQUE(d), &trail);
    } catch (Derived &e) {
      h = h * 131 + e.v;
    }
    try {
      throw (int)OPAQUE(d * 3);
    } catch (long) {
      h += 1000;
    } catch (int x) {
      h = h * 7 + (u64)x;
    }
  }
  hex("throw", h);
  hex("trail", trail);
  hex("thrown", catches(OPAQUE(3)));
  hex("returned", catches(OPAQUE(0)));
  return 3;
}
