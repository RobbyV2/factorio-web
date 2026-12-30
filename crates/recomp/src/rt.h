typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned u32;
typedef unsigned long long u64;
typedef signed char i8;
typedef short i16;
typedef int i32;
typedef long long i64;
typedef unsigned __int128 u128;
typedef float f32;
typedef double f64;
typedef u8 u8x16 __attribute__((vector_size(16)));
typedef i8 i8x16 __attribute__((vector_size(16)));
typedef u16 u16x8 __attribute__((vector_size(16)));
typedef i16 i16x8 __attribute__((vector_size(16)));
typedef u32 u32x4 __attribute__((vector_size(16)));
typedef i32 i32x4 __attribute__((vector_size(16)));
typedef u64 u64x2 __attribute__((vector_size(16)));
typedef i64 i64x2 __attribute__((vector_size(16)));
typedef f32 f32x4 __attribute__((vector_size(16)));
typedef f64 f64x2 __attribute__((vector_size(16)));
typedef u8 u8x8 __attribute__((vector_size(8)));
typedef i8 i8x8 __attribute__((vector_size(8)));
typedef u16 u16x4 __attribute__((vector_size(8)));
typedef i16 i16x4 __attribute__((vector_size(8)));
typedef u32 u32x2 __attribute__((vector_size(8)));
typedef i32 i32x2 __attribute__((vector_size(8)));
typedef f32 f32x2 __attribute__((vector_size(8)));
typedef u64 u64x1 __attribute__((vector_size(8)));
typedef u64x2 v128;

typedef struct __attribute__((aligned(256))) Ctx {
  u64 x[31], sp, nzcv, tpidr;
  v128 v[32];
  u32 fpcr, fpsr;
} Ctx;
_Static_assert(sizeof(Ctx) == 1024 && __builtin_offsetof(Ctx, v) == 272, "Ctx layout");

typedef void Fn(Ctx *);
// One cold entry point serves up to 256 functions. A byte offset inside
// Ctx carries the selector through a tail call without shared state.
typedef Ctx Ticket __attribute__((aligned(1)));
typedef void Jump(Ticket *);
_Static_assert(_Alignof(Ctx) >= 256 && _Alignof(Ticket) == 1, "dispatch alignment");
typedef struct { u32 address, slot; Jump *f; } Target;
#ifdef __cplusplus
extern "C" {
#endif
extern const Target guest_targets[];
u64 guest_find(u64);
void guest_call(Ctx *, u64);
void guest_unwind(void);
int guest_try_call(Ctx *, u64);

// The top 4 GiB of guest addresses name callbacks in the Wasm table.
// Ordinary keys name a row in guest_targets, one-based so zero is a miss.
static inline Target resolve_target(u64 key) {
  if (key >> 32) return (Target){0, 0, (Jump *)(__UINTPTR_TYPE__)(u32)key};
  return guest_targets[key - 1];
}
#define BRANCH(b, ctx) (b).f((Ticket *)((u8 *)(ctx) + (b).slot))
_Noreturn void guest_trap(Ctx *, u64);
_Noreturn void guest_missing(Ctx *, const char *);
void guest_svc(Ctx *);
void guest_trace(Ctx *, u64);

// What the runtime starts from: guest addresses, 0 where absent, ranges [start, end). Data import slots take
// the address of imp_<name> plus addend; the list ends at a null name.
typedef struct { u64 slot, addend; const char *name; const void *addr; } DataImport;
typedef struct {
  u64 base, end, entry, phdr, phnum, eh_frame_hdr, init, fini, preinit_array[2], init_array[2], fini_array[2];
  u64 tls, tls_filesz, tls_memsz, tls_align;
  const DataImport *data;
} Image;
extern const Image guest_image;
extern u32 pair_lock;
#ifdef __cplusplus
}
#endif

#define M(a) ((u8 *)(__UINTPTR_TYPE__)(a))
typedef u64 U64 __attribute__((aligned(1), may_alias));
typedef u32 U32 __attribute__((aligned(1), may_alias));
typedef u16 U16 __attribute__((aligned(1), may_alias));
typedef u8 U8 __attribute__((may_alias));
typedef i32 I32 __attribute__((aligned(1), may_alias));
typedef i16 I16 __attribute__((aligned(1), may_alias));
typedef i8 I8 __attribute__((may_alias));
typedef f64 F64 __attribute__((aligned(1), may_alias));
typedef v128 V128 __attribute__((aligned(1), may_alias));
// A nonnegative constant folds into the memory instruction without wrapping the base address.
#define MEM(T, a, k) (*(T *)(M(a) + (k)))
#define AT(T, a) ((T *)M(a))
// plain guest loads are racy in C; a loop header barrier keeps a polling loop re-reading memory
#define BARRIER __asm__ volatile("" ::: "memory")
// The number of its run while a helper runs part of the tick ahead (beside.h), otherwise 0. Code never seen beside it takes
// that back first.
#ifdef __cplusplus
extern "C" {
#endif
extern u32 border_on;
// The run in which the helper last wrote (0) or read (1) something in 4 KB of memory: most checks end here.
#define BORDER_PAGES (1 << 14)
extern u32 border_pages[2][BORDER_PAGES];
// The list whose first updates the helper has done, how many those are, and where the loop over it goes on
extern u64 border_list, border_next;
extern u32 border_done;
void border_crossed(void);
int border_written(u64, u32);
void border_store(u64, u32, v128);
int border_freed(u64);
#ifdef __cplusplus
}
extern "C" Ctx guest_registers;
template <u64 Key, u32 Bytes> inline u64 primary_cache(Ctx *c) {
  alignas(16) static u8 storage[Bytes];
  return c == &guest_registers && !border_on ? (u64)(__UINTPTR_TYPE__)storage : 0;
}
#define PRIMARY_CACHE(key, size) primary_cache<key, size>(c)
#endif
#define BORDER if (__builtin_expect(border_on, 0)) border_crossed()
// Loads of 1 to 16 bytes that come before all loads behind them
static inline v128 load_first(u64 a, u32 n) {
  v128 v = {};
  if (a & ((n > 8 ? 8 : n) - 1)) {
    __builtin_memcpy(&v, M(a), n);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    return v;
  }
  switch (n) {
  case 1: v[0] = __atomic_load_n((u8 *)M(a), __ATOMIC_SEQ_CST); break;
  case 2: v[0] = __atomic_load_n((u16 *)M(a), __ATOMIC_SEQ_CST); break;
  case 4: v[0] = __atomic_load_n((u32 *)M(a), __ATOMIC_SEQ_CST); break;
  case 16: v[1] = __atomic_load_n((u64 *)M(a) + 1, __ATOMIC_SEQ_CST); // and the lower half
  default: v[0] = __atomic_load_n((u64 *)M(a), __ATOMIC_SEQ_CST);
  }
  return v;
}
static inline int border_near(u64 a, u32 n, u32 how) {
  const u32 *pages = border_pages[how];
  return __atomic_load_n(&pages[a / 4096 % BORDER_PAGES], __ATOMIC_SEQ_CST) == border_on ||
         __atomic_load_n(&pages[(a + n - 1) / 4096 % BORDER_PAGES], __ATOMIC_SEQ_CST) == border_on;
}
// A load from memory the helper may have written: then its work is taken back, and the load is made again.
#define BORDER_MEM(T, a, k) ({ const u64 at_ = (u64)(a) + (k); __typeof__(+(T){0}) read_; \
  if (__builtin_expect(border_on, 0)) { \
    T first_; \
    const v128 bits_ = load_first(at_, sizeof(T)); \
    __builtin_memcpy(&first_, &bits_, sizeof(T)); \
    read_ = border_near(at_, sizeof(T), 0) && border_written(at_, sizeof(T)) ? MEM(T, at_, 0) : first_; \
  } else { \
    read_ = MEM(T, at_, 0); \
  } \
  read_; })
// Whether a store to memory the helper may have written or read is made with its work taken back: only beside a helper.
#define BORDER_STORE(T, a, k, ...) (__builtin_expect(border_on, 0) && ({ \
  const T value_ = __VA_ARGS__; \
  v128 bits_ = {}; \
  __builtin_memcpy(&bits_, &value_, sizeof(T)); \
  border_store((u64)(a) + (k), sizeof(T), bits_); \
  1; }))
// The vector conversion saturates as Arm's does, without a branch, in fewer instructions than the scalar one.
static inline i32 trunc_s_i32_f64(f64 x) { return __builtin_wasm_trunc_sat_s_zero_f64x2_i32x4((f64x2){x, 0})[0]; }
static inline i32 trunc_s_i32_f32(f32 x) { return __builtin_wasm_trunc_saturate_s_i32x4_f32x4((f32x4){x, 0, 0, 0})[0]; }
static inline u32 trunc_u_i32_f64(f64 x) { return __builtin_wasm_trunc_saturate_u_i32_f64(x); }
static inline u32 trunc_u_i32_f32(f32 x) { return __builtin_wasm_trunc_saturate_u_i32_f32(x); }
static inline i64 trunc_s_i64_f64(f64 x) { return __builtin_wasm_trunc_saturate_s_i64_f64(x); }
static inline i64 trunc_s_i64_f32(f32 x) { return __builtin_wasm_trunc_saturate_s_i64_f32(x); }
static inline u64 trunc_u_i64_f64(f64 x) { return __builtin_wasm_trunc_saturate_u_i64_f64(x); }
static inline u64 trunc_u_i64_f32(f32 x) { return __builtin_wasm_trunc_saturate_u_i64_f32(x); }
#define TRUNC(s, n, f, x) trunc_##s##_i##n##_##f(x)
#define TAIL(f) __attribute__((musttail)) return f(c)
#define PX(n) c->x[n] = x##n
#define GX(n) x##n = c->x[n]
#define PV(n) c->v[n] = v##n
#define GV(n) v##n = c->v[n]

static inline u64 add64(u64 a, u64 b, u32 ci, u32 *f) {
  u64 r = a + b + ci;
  *f = (u32)(r >> 63) << 31 | (u32)(r == 0) << 30 | (u32)(ci ? r <= a : r < a) << 29 |
       (u32)(((a ^ r) & (b ^ r)) >> 63) << 28;
  return r;
}
static inline u32 add32(u32 a, u32 b, u32 ci, u32 *f) {
  u64 w = (u64)a + b + ci;
  u32 r = (u32)w;
  *f = r >> 31 << 31 | (u32)(r == 0) << 30 | (u32)(w >> 32) << 29 | ((a ^ r) & (b ^ r)) >> 31 << 28;
  return r;
}
// The captured operands are those used for the fast condition tests below.
static inline u32 packed_flags(u32 f, u32 tag, u64 a, u64 b) {
  if (!tag) return f;
  u32 sub = tag & 1;
  if (sub) b = ~b;
  if (tag & 2) add64(a, b, sub, &f);
  else add32((u32)a, (u32)b, sub, &f);
  return f;
}
static inline u32 nz64(u64 r) { return (u32)(r >> 63) << 31 | (u32)(r == 0) << 30; }
static inline u32 nz32(u32 r) { return r >> 31 << 31 | (u32)(r == 0) << 30; }
static inline int cond(int n, int z, int c, int v, int k) {
  int r = 1;
  switch (k >> 1) {
  case 0: r = z; break;
  case 1: r = c; break;
  case 2: r = n; break;
  case 3: r = v; break;
  case 4: r = c && !z; break;
  case 5: r = n == v; break;
  case 6: r = !z && n == v; break;
  }
  return (k & 1) && k != 15 ? !r : r;
}
static inline int cc(u32 f, int k) { return cond(f >> 31 & 1, f >> 30 & 1, f >> 29 & 1, f >> 28 & 1, k); }
// Condition k of the flags that a - b, a + b, a & b or a floating-point comparison of the bits a and b set, from the
// operands: each folds to a comparison or two where the packed flags take a dozen operations.
#define CMP(B)                                                                                                         \
  static inline int csub##B(u##B a, u##B b, int k) {                                                                  \
    i##B d;                                                                                                            \
    int r = 1;                                                                                                         \
    switch (k >> 1) {                                                                                                  \
    case 0: r = a == b; break;                                                                                         \
    case 1: r = a >= b; break;                                                                                         \
    case 2: r = (i##B)(a - b) < 0; break;                                                                              \
    case 3: r = __builtin_sub_overflow((i##B)a, (i##B)b, &d); break;                                                   \
    case 4: r = a > b; break;                                                                                          \
    case 5: r = (i##B)a >= (i##B)b; break;                                                                             \
    case 6: r = (i##B)a > (i##B)b; break;                                                                              \
    }                                                                                                                  \
    return (k & 1) && k != 15 ? !r : r;                                                                                \
  }                                                                                                                    \
  static inline int cadd##B(u##B a, u##B b, int k) {                                                                  \
    u##B s;                                                                                                            \
    i##B d;                                                                                                            \
    int c = __builtin_add_overflow(a, b, &s), v = __builtin_add_overflow((i##B)a, (i##B)b, &d);                       \
    return cond((i##B)s < 0, s == 0, c, v, k);                                                                         \
  }                                                                                                                    \
  static inline int cand##B(u##B a, u##B b, int k) { return cond((i##B)(a & b) < 0, (a & b) == 0, 0, 0, k); }      \
  static inline int cfcmp##B(u##B ia, u##B ib, int k) {                                                               \
    f##B a = __builtin_bit_cast(f##B, ia), b = __builtin_bit_cast(f##B, ib);                                          \
    int r = 1;                                                                                                         \
    switch (k >> 1) {                                                                                                  \
    case 0: r = a == b; break;                                                                                         \
    case 1: r = !(a < b); break;                                                                                       \
    case 2: r = a < b; break;                                                                                          \
    case 3: r = a != a || b != b; break;                                                                               \
    case 4: r = !(a <= b); break;                                                                                      \
    case 5: r = a >= b; break;                                                                                         \
    case 6: r = a > b; break;                                                                                          \
    }                                                                                                                  \
    return (k & 1) && k != 15 ? !r : r;                                                                                \
  }                                                                                                                    \
  static inline u32 fcmp##B(f##B a, f##B b) { return a == b ? 0x60000000 : a < b ? 0x80000000 : a > b ? 0x20000000 : 0x30000000; }
CMP(32) CMP(64)
// A skipped CCMP installs literal flags. The recompiler has evaluated them for every condition.
#define CC_IF(test, mask, k) (((mask) >> (k) & 1) ? (!fg_ || test(fa_, fb_, k)) : (fg_ && test(fa_, fb_, k)))

static inline u64 udiv64(u64 a, u64 b) { return b ? a / b : 0; }
static inline u32 udiv32(u32 a, u32 b) { return b ? a / b : 0; }
static inline u64 sdiv64(u64 a, u64 b) { return !b ? 0 : b == (u64)-1 ? -a : (u64)((i64)a / (i64)b); }
static inline u32 sdiv32(u32 a, u32 b) { return !b ? 0 : b == (u32)-1 ? -a : (u32)((i32)a / (i32)b); }
// the barrier keeps LLVM from folding this back into a 128-bit multiply libcall
static inline u64 mulhu(u64 a, u64 b) {
  u64 a0 = (u32)a, a1 = a >> 32, b0 = (u32)b, b1 = b >> 32;
  __asm__("" : "+r"(a1));
  u64 t = a1 * b0 + (a0 * b0 >> 32), w = (u32)t + a0 * b1;
  return a1 * b1 + (t >> 32) + (w >> 32);
}
static inline u64 mulhs(u64 a, u64 b) { return mulhu(a, b) - ((i64)a < 0 ? b : 0) - ((i64)b < 0 ? a : 0); }
static inline u64 clz64(u64 x) { return x ? __builtin_clzll(x) : 64; }
static inline u32 clz32(u32 x) { return x ? __builtin_clz(x) : 32; }
static inline u64 rev16(u64 x) { return (x >> 8 & 0x00ff00ff00ff00ffull) | (x & 0x00ff00ff00ff00ffull) << 8; }
static inline u64 crc32(u32 crc, u64 v, int bytes, u32 poly) {
  for (int i = 0; i < bytes * 8; i++, v >>= 1) crc = (crc ^ (v & 1)) & 1 ? crc >> 1 ^ poly : crc >> 1;
  return crc;
}

static inline int clz128(u128 x) { u64 h = (u64)(x >> 64); return h ? __builtin_clzll(h) : 64 + __builtin_clzll((u64)x); }
static inline u128 shr128(u128 m, int d) { return d >= 127 ? m != 0 : m >> d | ((m & (((u128)1 << d) - 1)) != 0); }
// exact a*b+c rounded once to nearest even: significands as integers, product exact in 128 bits
static inline u64 fma_bits(u64 ma, int ea, u64 mb, int eb, int sp, u64 mc, int ec, int sc, int p, int bias) {
  u128 x = (u128)ma * mb, y = mc;
  int ex = ea + eb, ey = ec, s = 125 - (127 - clz128(x)), t = 125 - (127 - clz128(y));
  x <<= s, ex -= s, y <<= t, ey -= t;
  if (ex < ey || (ex == ey && x < y)) {
    u128 m = x; x = y; y = m;
    int e = ex; ex = ey; ey = e;
    e = sp; sp = sc; sc = e;
  }
  y = shr128(y, ex - ey);
  u128 m = sp == sc ? x + y : x - y;
  if (!m) return 0;
  int k = 127 - clz128(m), lead = ex + k, emin = 1 - bias, drop = lead >= emin ? k - p : emin - p - ex;
  u64 r;
  if (drop <= 0) r = (u64)(m << -drop);
  else if (drop >= 128) r = 0;
  else {
    u128 rem = m & (((u128)1 << drop) - 1), half = (u128)1 << (drop - 1);
    r = (u64)(m >> drop);
    r += rem > half || (rem == half && (r & 1));
  }
  u64 sign = (u64)sp << (p + (p == 52 ? 11 : 8)), inf = (u64)(2 * bias + 1) << p;
  if (lead < emin) return sign | r;
  r += (u64)(lead + bias - 1) << p;
  return sign | (r >= inf ? inf : r);
}
// A guard must stay in the module and test the result itself: the checker looks for it there. clang would drop one it
// proves needless, or test the operand of a conversion or square root instead.
#define TESTED(x, test) ({ int t_; __asm__("local.get %1\n local.get %1\n " test "\n local.set %0" : "=r"(t_) : "r"(x)); t_; })
#define OPAQUE(x) __asm__("" : "+r"(x))
// One set of scalar helpers per width B, of an unsigned type U, with M mantissa bits. A NaN result follows ARM
// rules (FPCR.DN = 0): the first signaling NaN operand quieted, else the first quiet NaN operand, else the default
// NaN. wasm leaves NaN sign and payload open, and x86 hosts produce a negative default NaN. In fma a quiet NaN addend
// with an infinity times zero gives the default NaN.
#define FP(B, U, M)                                                                                                    \
  static inline int solid##B(f##B x) { return TESTED(x, "f" #B ".eq"); }                                               \
  /* the same for a chain, spelled so that clang does not merge it with the tests of the slow path */                  \
  static inline int fused##B(f##B x) { return TESTED(x, " f" #B ".eq"); }                                              \
  static inline int snan##B(U x) { return (x & (Q##B | E##B)) == E##B && x << (B - M); }                           \
  static inline f##B nan##B(f##B a, f##B b, f##B c) {                                                                  \
    U x = __builtin_bit_cast(U, a), y = __builtin_bit_cast(U, b), z = __builtin_bit_cast(U, c);                        \
    x = (snan##B(x) ? x : snan##B(y) ? y : snan##B(z) ? z : a != a ? x : b != b ? y : c != c ? z : E##B) | Q##B;       \
    /* or clang runs what follows on a constant NaN and on the result, before the test */                              \
    OPAQUE(x);                                                                                                         \
    return __builtin_bit_cast(f##B, x);                                                                                \
  }                                                                                                                    \
  static inline f##B fadd##B(f##B a, f##B b) { f##B r = a + b; return solid##B(r) ? r : nan##B(a, b, b); }             \
  static inline f##B fsub##B(f##B a, f##B b) { f##B r = a - b; return solid##B(r) ? r : nan##B(a, b, b); }             \
  static inline f##B fmul##B(f##B a, f##B b) { f##B r = a * b; return solid##B(r) ? r : nan##B(a, b, b); }             \
  static inline f##B fdiv##B(f##B a, f##B b) { f##B r = a / b; return solid##B(r) ? r : nan##B(a, b, b); }             \
  static inline f##B fsqrt##B(f##B a) { f##B r = __builtin_elementwise_sqrt(a); return solid##B(r) ? r : nan##B(a, a, a); } \
  static inline f##B fmax##B(f##B a, f##B b) { f##B r = __builtin_wasm_max_f##B(a, b); return solid##B(r) ? r : nan##B(a, b, b); } \
  static inline f##B fmin##B(f##B a, f##B b) { f##B r = __builtin_wasm_min_f##B(a, b); return solid##B(r) ? r : nan##B(a, b, b); } \
  static __attribute__((cold, noinline)) f##B nannm##B(f##B a, f##B b) {                                               \
    U x = __builtin_bit_cast(U, a), y = __builtin_bit_cast(U, b);                                                      \
    if (snan##B(x)) return __builtin_bit_cast(f##B, x | Q##B);                                                        \
    if (snan##B(y)) return __builtin_bit_cast(f##B, y | Q##B);                                                        \
    return a != a && b == b ? b : a;                                                                                  \
  }                                                                                                                    \
  /* Equal numbers differ in bits only for signed zero. AND chooses +0, OR chooses -0. */                               \
  static inline f##B fmaxnm##B(f##B a, f##B b) {                                                                       \
    if (a > b) return a;                                                                                              \
    if (a < b) return b;                                                                                              \
    if (a == b) return __builtin_bit_cast(f##B, __builtin_bit_cast(U, a) & __builtin_bit_cast(U, b));                  \
    return nannm##B(a, b);                                                                                             \
  }                                                                                                                    \
  static inline f##B fminnm##B(f##B a, f##B b) {                                                                       \
    if (a < b) return a;                                                                                              \
    if (a > b) return b;                                                                                              \
    if (a == b) return __builtin_bit_cast(f##B, __builtin_bit_cast(U, a) | __builtin_bit_cast(U, b));                  \
    return nannm##B(a, b);                                                                                             \
  }                                                                                                                    \
  /* where nothing sees the bits of a NaN result */                                                                    \
  static inline f##B raw_fadd##B(f##B a, f##B b) { return a + b; }                                                     \
  static inline f##B raw_fsub##B(f##B a, f##B b) { return a - b; }                                                     \
  static inline f##B raw_fmul##B(f##B a, f##B b) { return a * b; }                                                     \
  static inline f##B raw_fdiv##B(f##B a, f##B b) { return a / b; }                                                     \
  /* a rounded NaN is the operand, quieted */                                                                          \
  static inline f##B round##B(f##B r, f##B x) { return solid##B(r) ? r : __builtin_bit_cast(f##B, __builtin_bit_cast(U, x) | Q##B); } \
  /* to nearest, ties away: the largest number below one half goes on, with the sign of x */                           \
  static inline f##B rnda##B(f##B x) {                                                                                 \
    return __builtin_elementwise_trunc(x + __builtin_elementwise_copysign((f##B)(0.5 - 0.25 / (Q##B * 2)), x));        \
  }                                                                                                                    \
  static inline f##B fma##B(f##B a, f##B b, f##B c) {                                                                  \
    U ia = __builtin_bit_cast(U, a), ib = __builtin_bit_cast(U, b), ic = __builtin_bit_cast(U, c), m = Q##B * 2 - 1;     \
    int bias = (int)(E##B >> (M + 1)), fa = ia >> M & (2 * bias + 1), fb = ib >> M & (2 * bias + 1), fc = ic >> M & (2 * bias + 1); \
    if (__builtin_isinf(c) && __builtin_isfinite(a) && __builtin_isfinite(b)) return c;                                \
    if (!__builtin_isfinite(a) || !__builtin_isfinite(b) || !__builtin_isfinite(c) || a == 0 || b == 0) {              \
      f##B r = a * b + c;                                                                                              \
      if (solid##B(r)) return r;                                                                                       \
      int def = c != c && !snan##B(ic) && (__builtin_isinf(a) ? b == 0 : a == 0 && __builtin_isinf(b));               \
      return def ? nan##B(0, 0, 0) : nan##B(c, a, b);                                                                  \
    }                                                                                                                  \
    if (c == 0) return fmul##B(a, b);                                                                                  \
    return __builtin_bit_cast(f##B, (U)fma_bits((ia & m) | (U)!!fa << M, (fa ? fa : 1) - bias - M, (ib & m) | (U)!!fb << M, \
                                                (fb ? fb : 1) - bias - M, (ia ^ ib) >> (B - 1), (ic & m) | (U)!!fc << M, \
                                                (fc ? fc : 1) - bias - M, ic >> (B - 1), M, bias));                    \
  }
#define Q32 0x400000u
#define E32 0x7f800000u
#define Q64 0x8000000000000ull
#define E64 0x7ff0000000000000ull
FP(32, u32, 23) FP(64, u64, 52)
// FCVT keeps the sign of a NaN and the top bits of its payload, and quiets it.
static inline f32 fcvt32(f64 x) {
  f32 r = (f32)x;
  u64 b = __builtin_bit_cast(u64, x);
  r = solid32(r) ? r : __builtin_bit_cast(f32, (u32)(b >> 32 & 0x80000000u) | E32 | Q32 | (u32)(b >> 29 & (Q32 - 1)));
  // Keep adjacent demotions scalar until each NaN has its Arm payload.
  OPAQUE(r);
  return r;
}
static inline f64 fcvt64(f32 x) {
  f64 r = x;
  u64 b = __builtin_bit_cast(u32, x);
  return solid64(r) ? r : __builtin_bit_cast(f64, b >> 31 << 63 | E64 | Q64 | (b & (Q32 - 1)) << 29);
}

// a target that is no function entry is a landing pad or setjmp return in an outer frame
#ifdef __cpp_exceptions
struct GuestUnwind {};
#define JUMP(a) { u64 t_ = (a); u64 k_ = guest_find(t_); \
  if (k_) { Target b_ = resolve_target(k_); __attribute__((musttail)) return BRANCH(b_, c); } \
  c->x[30] = t_; guest_unwind(); }
#define CALL_RET(call, cond) call
#define CALL_PAD(call, cond) try { call } catch (...) { goto unwind_; }
#define UNWIND_END guest_unwind();
#else
#define JUMP(a) { u64 t_ = (a); u64 k_ = guest_find(t_); \
  if (k_) { Target b_ = resolve_target(k_); __attribute__((musttail)) return BRANCH(b_, c); } \
  c->x[30] = t_; return; }
#define CALL_RET(call, cond) call if (cond) return;
#define CALL_PAD(call, cond) call if (cond) goto unwind_;
#define UNWIND_END return;
#endif
#define STX(n) static inline u32 stx##n(u64 ea, u64 ev, u64 a, u64 v) { u##n e = (u##n)ev; return !(ea == a && __atomic_compare_exchange_n(AT(u##n, a), &e, (u##n)v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)); }
STX(8) STX(16) STX(32) STX(64)
// wasm has no 128-bit atomic: every 128-bit exclusive pair access holds one lock, defined in dispatch.c
static inline void lock_pair(void) { while (__atomic_exchange_n(&pair_lock, 1, __ATOMIC_ACQUIRE)) {} }
static inline void unlock_pair(void) { __atomic_store_n(&pair_lock, 0, __ATOMIC_RELEASE); }
static inline u64 ldxp(u64 a, u64 *hi) {
  lock_pair();
  u64 lo = MEM(U64, a, 0);
  *hi = MEM(U64, a, 8);
  unlock_pair();
  return lo;
}
static inline u32 stxp(u64 ea, u64 ev, u64 ev2, u64 a, u64 x, u64 y) {
  lock_pair();
  u32 fail = ea != a || MEM(U64, a, 0) != ev || MEM(U64, a, 8) != ev2;
  if (!fail) MEM(U64, a, 0) = x, MEM(U64, a, 8) = y;
  unlock_pair();
  return fail;
}

struct timespec;
#ifdef __cplusplus
extern "C"
#endif
int clock_gettime(int, struct timespec *);
// CNTVCT_EL0 counts at the 1 GHz CNTFRQ_EL0 of Armv8.6
static inline u64 cntvct(void) {
  struct { i64 s; long ns; } t;
  clock_gettime(1, (struct timespec *)&t);
  return (u64)t.s * 1000000000 + (u64)t.ns;
}

#define VSHL(T, E, B) static inline T vshl_##T(T a, T b) { T r = a; for (int i = 0; i < 128 / B; i++) { int s = (i8)b[i]; r[i] = s >= B ? 0 : s <= -B ? ((E)-1 > 0 ? 0 : a[i] >> (B - 1)) : s >= 0 ? (E)((u64)a[i] << s) : a[i] >> -s; } return r; }
VSHL(u8x16, u8, 8) VSHL(i8x16, i8, 8) VSHL(u16x8, u16, 16) VSHL(i16x8, i16, 16) VSHL(u32x4, u32, 32) VSHL(i32x4, i32, 32) VSHL(u64x2, u64, 64) VSHL(i64x2, i64, 64)
#define vshl(a, b) _Generic((a), u8x16: vshl_u8x16, i8x16: vshl_i8x16, u16x8: vshl_u16x8, i16x8: vshl_i16x8, u32x4: vshl_u32x4, i32x4: vshl_i32x4, u64x2: vshl_u64x2, i64x2: vshl_i64x2)(a, b)
// (2ab) >> B saturates only for the most negative value squared
#define SQDMULH(T, W, B) static inline T sqdmulh_##T(T a, T b) { T r = a; for (int i = 0; i < 128 / B; i++) { W p = (W)a[i] * b[i] >> (B - 1); r[i] = p == (W)1 << (B - 1) ? p - 1 : p; } return r; }
SQDMULH(i16x8, i32, 16) SQDMULH(i32x4, i64, 32)
#define sqdmulh(a, b) _Generic((a), i16x8: sqdmulh_i16x8, i32x4: sqdmulh_i32x4)(a, b)
#define VCLZ(T, B) static inline T vclz_##T(T a) { T r = a; for (int i = 0; i < 128 / B; i++) r[i] = a[i] ? __builtin_clzll(a[i]) - (64 - B) : B; return r; }
VCLZ(u8x16, 8) VCLZ(u16x8, 16) VCLZ(u32x4, 32)
#define vclz(a) _Generic((a), u8x16: vclz_u8x16, u16x8: vclz_u16x8, u32x4: vclz_u32x4)(a)
#define FV(f, a, ...) _Generic((a), f32x4: f##_f32x4, f64x2: f##_f64x2)(a __VA_OPT__(,) __VA_ARGS__)
#define VF(name, f32op, f64op) \
  static inline f32x4 name##_f32x4(f32x4 a, f32x4 b) { f32x4 r = a; for (int i = 0; i < 4; i++) r[i] = f32op(a[i], b[i]); return r; } \
  static inline f64x2 name##_f64x2(f64x2 a, f64x2 b) { f64x2 r = a; for (int i = 0; i < 2; i++) r[i] = f64op(a[i], b[i]); return r; }
VF(vfmax, fmax32, fmax64) VF(vfmin, fmin32, fmin64) VF(vfmaxnm, fmaxnm32, fmaxnm64) VF(vfminnm, fminnm32, fminnm64)
static inline int broken_f32x4(f32x4 x) { return TESTED(x, "f32x4.ne\n v128.any_true"); }
static inline int broken_f64x2(f64x2 x) { return TESTED(x, "f64x2.ne\n v128.any_true"); }
// Whole-vector operations. If a lane is NaN, all are computed again from the operands, one by one.
#define LANES(T, name, n, params, call) \
  static __attribute__((cold, noinline)) T name##_lanes_##T params { T r = a; _Pragma("clang loop unroll(full)") for (int i = 0; i < n; i++) { __typeof__(a[0] + 0) x = call; OPAQUE(x); r[i] = x; } return r; }
#define WHOLE(T, name, params, args, e) \
  static inline T name##_##T params { T r = e; return __builtin_expect(broken_##T(r), 0) ? name##_lanes_##T args : r; }
#define VOP(name, op) \
  LANES(f32x4, vf##name, 4, (f32x4 a, f32x4 b), f##name##32(a[i], b[i])) WHOLE(f32x4, vf##name, (f32x4 a, f32x4 b), (a, b), a op b) \
  LANES(f64x2, vf##name, 2, (f64x2 a, f64x2 b), f##name##64(a[i], b[i])) WHOLE(f64x2, vf##name, (f64x2 a, f64x2 b), (a, b), a op b)
VOP(add, +) VOP(sub, -) VOP(mul, *) VOP(div, /)
#define VUN(name, e, e32, e64) \
  LANES(f32x4, name, 4, (f32x4 a), e32) WHOLE(f32x4, name, (f32x4 a), (a), e) LANES(f64x2, name, 2, (f64x2 a), e64) WHOLE(f64x2, name, (f64x2 a), (a), e)
VUN(vfsqrt, __builtin_elementwise_sqrt(a), fsqrt32(a[i]), fsqrt64(a[i]))
#define VROUND(name, f) VUN(v##name, __builtin_elementwise_##f(a), round32(__builtin_elementwise_##f(a[i]), a[i]), round64(__builtin_elementwise_##f(a[i]), a[i]))
VROUND(floor, floor) VROUND(ceil, ceil) VROUND(trunc, trunc) VROUND(rint, roundeven)
#define AWAY(T, below) static inline T away_##T(T a) { return __builtin_elementwise_trunc(a + __builtin_elementwise_copysign((T){} + below, a)); }
AWAY(f32x4, 0x1.fffffep-2f) AWAY(f64x2, 0x1.fffffffffffffp-2)
VUN(vrnda, FV(away, a), round32(rnda32(a[i]), a[i]), round64(rnda64(a[i]), a[i]))
static __attribute__((cold, noinline)) f32x4 vfcvt32_lanes(f64 a, f64 b) { f32 x = fcvt32(a), y = fcvt32(b); return (f32x4){x, y, 0, 0}; }
static inline f32x2 vfcvt32(f64x2 a) {
  typedef f64 f64x4 __attribute__((vector_size(32)));
  f32x4 r = __builtin_convertvector((f64x4)__builtin_shufflevector(a, (f64x2){}, 0, 1, 2, 3), f32x4);
  if (__builtin_expect(broken_f32x4(r), 0)) r = vfcvt32_lanes(a[0], a[1]);
  return __builtin_shufflevector(r, r, 0, 1);
}
static __attribute__((cold, noinline)) f64x2 vfcvt64_lanes(f32 a, f32 b) { f64 x = fcvt64(a), y = fcvt64(b); return (f64x2){x, y}; }
static inline f64x2 vfcvt64(f32x2 a) {
  f64x2 r = __builtin_convertvector(a, f64x2);
  return __builtin_expect(broken_f64x2(r), 0) ? vfcvt64_lanes(a[0], a[1]) : r;
}
static inline f32x4 vfma_f32x4(f32x4 a, f32x4 b, f32x4 c) { for (int i = 0; i < 4; i++) c[i] = fma32(a[i], b[i], c[i]); return c; }
static inline f64x2 vfma_f64x2(f64x2 a, f64x2 b, f64x2 c) { for (int i = 0; i < 2; i++) c[i] = fma64(a[i], b[i], c[i]); return c; }
static inline v128 tbl(const v128 *t, int n, v128 idx, v128 def) {
  u8x16 r = (u8x16)def, i = (u8x16)idx;
  for (int k = 0; k < 16; k++) if (i[k] < n) r[k] = ((const u8 *)t)[i[k]];
  return (v128)r;
}
static inline void ldn(u64 a, int k, int es, int bytes, v128 *r) {
  for (int i = 0; i < bytes / es; i++)
    for (int j = 0; j < k; j++) __builtin_memcpy((u8 *)&r[j] + i * es, M(a + (u64)(i * k + j) * es), es);
}
static inline void stn(u64 a, int k, int es, int bytes, const v128 *r) {
  for (int i = 0; i < bytes / es; i++)
    for (int j = 0; j < k; j++) __builtin_memcpy(M(a + (u64)(i * k + j) * es), (const u8 *)&r[j] + i * es, es);
}

static const char AES_S[257] =
    "\x63\x7c\x77\x7b\xf2\x6b\x6f\xc5\x30\x01\x67\x2b\xfe\xd7\xab\x76\xca\x82\xc9\x7d\xfa\x59\x47\xf0\xad\xd4\xa2\xaf\x9c\xa4\x72\xc0"
    "\xb7\xfd\x93\x26\x36\x3f\xf7\xcc\x34\xa5\xe5\xf1\x71\xd8\x31\x15\x04\xc7\x23\xc3\x18\x96\x05\x9a\x07\x12\x80\xe2\xeb\x27\xb2\x75"
    "\x09\x83\x2c\x1a\x1b\x6e\x5a\xa0\x52\x3b\xd6\xb3\x29\xe3\x2f\x84\x53\xd1\x00\xed\x20\xfc\xb1\x5b\x6a\xcb\xbe\x39\x4a\x4c\x58\xcf"
    "\xd0\xef\xaa\xfb\x43\x4d\x33\x85\x45\xf9\x02\x7f\x50\x3c\x9f\xa8\x51\xa3\x40\x8f\x92\x9d\x38\xf5\xbc\xb6\xda\x21\x10\xff\xf3\xd2"
    "\xcd\x0c\x13\xec\x5f\x97\x44\x17\xc4\xa7\x7e\x3d\x64\x5d\x19\x73\x60\x81\x4f\xdc\x22\x2a\x90\x88\x46\xee\xb8\x14\xde\x5e\x0b\xdb"
    "\xe0\x32\x3a\x0a\x49\x06\x24\x5c\xc2\xd3\xac\x62\x91\x95\xe4\x79\xe7\xc8\x37\x6d\x8d\xd5\x4e\xa9\x6c\x56\xf4\xea\x65\x7a\xae\x08"
    "\xba\x78\x25\x2e\x1c\xa6\xb4\xc6\xe8\xdd\x74\x1f\x4b\xbd\x8b\x8a\x70\x3e\xb5\x66\x48\x03\xf6\x0e\x61\x35\x57\xb9\x86\xc1\x1d\x9e"
    "\xe1\xf8\x98\x11\x69\xd9\x8e\x94\x9b\x1e\x87\xe9\xce\x55\x28\xdf\x8c\xa1\x89\x0d\xbf\xe6\x42\x68\x41\x99\x2d\x0f\xb0\x54\xbb\x16";
static const char AES_SI[257] =
    "\x52\x09\x6a\xd5\x30\x36\xa5\x38\xbf\x40\xa3\x9e\x81\xf3\xd7\xfb\x7c\xe3\x39\x82\x9b\x2f\xff\x87\x34\x8e\x43\x44\xc4\xde\xe9\xcb"
    "\x54\x7b\x94\x32\xa6\xc2\x23\x3d\xee\x4c\x95\x0b\x42\xfa\xc3\x4e\x08\x2e\xa1\x66\x28\xd9\x24\xb2\x76\x5b\xa2\x49\x6d\x8b\xd1\x25"
    "\x72\xf8\xf6\x64\x86\x68\x98\x16\xd4\xa4\x5c\xcc\x5d\x65\xb6\x92\x6c\x70\x48\x50\xfd\xed\xb9\xda\x5e\x15\x46\x57\xa7\x8d\x9d\x84"
    "\x90\xd8\xab\x00\x8c\xbc\xd3\x0a\xf7\xe4\x58\x05\xb8\xb3\x45\x06\xd0\x2c\x1e\x8f\xca\x3f\x0f\x02\xc1\xaf\xbd\x03\x01\x13\x8a\x6b"
    "\x3a\x91\x11\x41\x4f\x67\xdc\xea\x97\xf2\xcf\xce\xf0\xb4\xe6\x73\x96\xac\x74\x22\xe7\xad\x35\x85\xe2\xf9\x37\xe8\x1c\x75\xdf\x6e"
    "\x47\xf1\x1a\x71\x1d\x29\xc5\x89\x6f\xb7\x62\x0e\xaa\x18\xbe\x1b\xfc\x56\x3e\x4b\xc6\xd2\x79\x20\x9a\xdb\xc0\xfe\x78\xcd\x5a\xf4"
    "\x1f\xdd\xa8\x33\x88\x07\xc7\x31\xb1\x12\x10\x59\x27\x80\xec\x5f\x60\x51\x7f\xa9\x19\xb5\x4a\x0d\x2d\xe5\x7a\x9f\x93\xc9\x9c\xef"
    "\xa0\xe0\x3b\x4d\xae\x2a\xf5\xb0\xc8\xeb\xbb\x3c\x83\x53\x99\x61\x17\x2b\x04\x7e\xba\x77\xd6\x26\xe1\x69\x14\x63\x55\x21\x0c\x7d";
// AES state bytes are column-major: ShiftRows takes byte 5i mod 16, its inverse byte 13i mod 16
static inline v128 aese(v128 d, v128 n) { u8x16 s = (u8x16)(d ^ n), r; for (int i = 0; i < 16; i++) r[i] = (u8)AES_S[s[i * 5 % 16]]; return (v128)r; }
static inline v128 aesd(v128 d, v128 n) { u8x16 s = (u8x16)(d ^ n), r; for (int i = 0; i < 16; i++) r[i] = (u8)AES_SI[s[i * 13 % 16]]; return (v128)r; }
static inline u8 gmul(u8 a, u8 b) { u8 p = 0; for (; b; b >>= 1, a = (u8)(a << 1 ^ (a >> 7) * 0x1b)) if (b & 1) p ^= a; return p; }
// each output byte of a column mixes the column's bytes from its own row onward with the four coefficients of m
static inline v128 aesmix(v128 n, u32 m) {
  u8x16 s = (u8x16)n, r = {};
  for (int i = 0; i < 16; i++) for (int k = 0; k < 4; k++) r[i] ^= gmul(s[(i & 12) | ((i + k) & 3)], (u8)(m >> 8 * k));
  return (v128)r;
}
static inline v128 aesmc(v128 n) { return aesmix(n, 0x01010302); }
static inline v128 aesimc(v128 n) { return aesmix(n, 0x090d0b0e); }
static inline v128 pmull8(v128 n, v128 m, int hi) {
  u8x16 x = (u8x16)n, y = (u8x16)m;
  u16x8 r = {};
  for (int i = 0; i < 8; i++) for (int k = 0; k < 8; k++) r[i] ^= (u16)((y[8 * hi + i] >> k & 1) * x[8 * hi + i] << k);
  return (v128)r;
}
static inline v128 pmull64(v128 n, v128 m, int hi) {
  u64 x = n[hi], y = m[hi], lo = 0, up = 0;
  for (int k = 0; k < 64; k++) if (y >> k & 1) lo ^= x << k, up ^= k ? x >> (64 - k) : 0;
  return (v128){lo, up};
}
static inline u32 rol32(u32 x, int k) { return __builtin_rotateleft32(x, k); }
static inline u32 ror32(u32 x, int k) { return __builtin_rotateright32(x, k); }
static inline u64 ror64(u64 x, int k) { return __builtin_rotateright64(x, k); }
// f: 0 choose, 1 parity, 2 majority
static inline v128 sha1(v128 d, v128 n, v128 m, int f) {
  u32x4 x = (u32x4)d, w = (u32x4)m;
  u32 y = ((u32x4)n)[0];
  for (int e = 0; e < 4; e++) {
    u32 a = x[1], b = x[2], c = x[3];
    y += rol32(x[0], 5) + (f == 0 ? ((b ^ c) & a) ^ c : f == 1 ? a ^ b ^ c : (a & b) | ((a | b) & c)) + w[e];
    x[1] = rol32(x[1], 30);
    u32 top = x[3];
    x = (u32x4){y, x[0], x[1], x[2]}, y = top;
  }
  return (v128)x;
}
static inline v128 sha1c(v128 d, v128 n, v128 m) { return sha1(d, n, m, 0); }
static inline v128 sha1p(v128 d, v128 n, v128 m) { return sha1(d, n, m, 1); }
static inline v128 sha1m(v128 d, v128 n, v128 m) { return sha1(d, n, m, 2); }
static inline v128 sha1h(v128 n) { return (v128)(u32x4){rol32(((u32x4)n)[0], 30)}; }
static inline v128 sha1su0(v128 d, v128 n, v128 m) { return (v128){d[1], n[0]} ^ d ^ m; }
static inline v128 sha1su1(v128 d, v128 n) {
  u32x4 t = (u32x4)d ^ (u32x4)(v128){n[0] >> 32 | n[1] << 32, n[1] >> 32}, r;
  for (int e = 0; e < 4; e++) r[e] = rol32(t[e], 1);
  r[3] ^= rol32(t[0], 2);
  return (v128)r;
}
static inline v128 sha256(v128 xv, v128 yv, v128 m, int part1) {
  u32x4 x = (u32x4)xv, y = (u32x4)yv, w = (u32x4)m;
  for (int e = 0; e < 4; e++) {
    u32 chs = ((y[1] ^ y[2]) & y[0]) ^ y[2], maj = (x[0] & x[1]) | ((x[0] | x[1]) & x[2]);
    u32 t = y[3] + (ror32(y[0], 6) ^ ror32(y[0], 11) ^ ror32(y[0], 25)) + chs + w[e];
    x[3] += t;
    y[3] = t + (ror32(x[0], 2) ^ ror32(x[0], 13) ^ ror32(x[0], 22)) + maj;
    u32x4 nx = {y[3], x[0], x[1], x[2]}, ny = {x[3], y[0], y[1], y[2]};
    x = nx, y = ny;
  }
  return (v128)(part1 ? x : y);
}
static inline v128 sha256h(v128 d, v128 n, v128 m) { return sha256(d, n, m, 1); }
static inline v128 sha256h2(v128 d, v128 n, v128 m) { return sha256(n, d, m, 0); }
static inline v128 sha256su0(v128 d, v128 n) {
  u32x4 x = (u32x4)d, t = {x[1], x[2], x[3], ((u32x4)n)[0]};
  return (v128)(x + ((t >> 7 | t << 25) ^ (t >> 18 | t << 14) ^ t >> 3));
}
static inline v128 sha256su1(v128 d, v128 n, v128 m) {
  u32x4 x = (u32x4)d, y = (u32x4)n, z = (u32x4)m, t = {y[1], y[2], y[3], z[0]}, r;
  for (int e = 0; e < 4; e++) {
    u32 v = e < 2 ? z[e + 2] : r[e - 2];
    r[e] = (ror32(v, 17) ^ ror32(v, 19) ^ v >> 10) + x[e] + t[e];
  }
  return (v128)r;
}
static inline u64 sig512(u64 x, int a, int b, int c) { return ror64(x, a) ^ ror64(x, b) ^ ror64(x, c); }
static inline v128 sha512h(v128 d, v128 n, v128 m) {
  u64 hi = ((m[1] & n[0]) ^ (~m[1] & n[1])) + sig512(m[1], 14, 18, 41) + d[1], t = hi + m[0];
  return (v128){((t & m[1]) ^ (~t & n[0])) + sig512(t, 14, 18, 41) + d[0], hi};
}
static inline v128 sha512h2(v128 d, v128 n, v128 m) {
  u64 hi = ((n[0] & m[1]) ^ (n[0] & m[0]) ^ (m[1] & m[0])) + sig512(m[0], 28, 34, 39) + d[1];
  return (v128){((hi & m[0]) ^ (hi & m[1]) ^ (m[1] & m[0])) + sig512(hi, 28, 34, 39) + d[0], hi};
}
static inline v128 sha512su0(v128 d, v128 n) {
  return d + (v128){ror64(d[1], 1) ^ ror64(d[1], 8) ^ d[1] >> 7, ror64(n[0], 1) ^ ror64(n[0], 8) ^ n[0] >> 7};
}
static inline v128 sha512su1(v128 d, v128 n, v128 m) {
  return d + m + (v128){ror64(n[0], 19) ^ ror64(n[0], 61) ^ n[0] >> 6, ror64(n[1], 19) ^ ror64(n[1], 61) ^ n[1] >> 6};
}
static inline v128 eor3(v128 n, v128 m, v128 a) { return n ^ m ^ a; }
static inline v128 bcax(v128 n, v128 m, v128 a) { return n ^ (m & ~a); }
static inline v128 xar(v128 n, v128 m, int k) { v128 t = n ^ m; return (v128){ror64(t[0], k), ror64(t[1], k)}; }
static inline v128 rax1(v128 n, v128 m) { return n ^ (m << 1 | m >> 63); }
