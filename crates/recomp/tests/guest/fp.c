#include <arm_neon.h>
#include "sys.h"

static const double dv[] = {0.0, -0.0, 1.0, -1.5, 0.1, 3.0e300, -2.5e-310, 1e-320, 4294967296.5, -9.3e18, 1.8e19, 2.5, 3.5, -2.5, 0.49999999999999994, 1e308, __builtin_inf(), -__builtin_inf()};
#define N (sizeof dv / sizeof dv[0])

static u64 mix(u64 h, u64 v) { return (h ^ v) * 0x100000001b3ull + (h >> 29); }
#define Q(v) ({ __typeof__(v) t_ = (v); u64 w_[2]; __builtin_memcpy(w_, &t_, 16); h = mix(mix(h, w_[0]), w_[1]); })
static u64 dmix(u64 h, double d) { return mix(h, bits(d)); }
static u64 fmix(u64 h, float f) { return mix(h, fbits(f)); }
static double dbl(u64 v) { double d; __builtin_memcpy(&d, &v, 8); return d; }
static float flt(u32 v) { float f; __builtin_memcpy(&f, &v, 4); return f; }

// quiet and signaling NaNs of both signs with payloads, then numbers that make invalid operations
static const u64 dn[] = {0x7ff800003f800000, 0xfff8000000000abc, 0x7ff0000000000123, 0xfff4000000000000, 0x4000000000000000,
                         0x7ff0000000000000, 0xfff0000000000000, 0x8000000000000000, 0, 1, 0x8000000000000001};
static const u32 fn[] = {0x7fc00001, 0xffc00abc, 0x7f800123, 0xffa00000, 0x40000000,
                         0x7f800000, 0xff800000, 0x80000000, 0, 1, 0x80000001};
#define NN (sizeof dn / sizeof dn[0])

#define CVT(insn, reg, src)                                   \
  ({                                                          \
    u64 r_;                                                   \
    __asm__(insn " %" reg "0, %d1" : "=r"(r_) : "w"(src)); \
    r_;                                                       \
  })
#define CVTS(insn, reg, src)                                  \
  ({                                                          \
    u64 r_;                                                   \
    __asm__(insn " %" reg "0, %s1" : "=r"(r_) : "w"(src)); \
    r_;                                                       \
  })
#define FOP(insn, a, b)                                        \
  ({                                                           \
    double r_;                                                 \
    __asm__(insn " %d0, %d1, %d2" : "=w"(r_) : "w"(a), "w"(b)); \
    r_;                                                        \
  })
#define FOPS(insn, a, b)                                        \
  ({                                                            \
    float r_;                                                   \
    __asm__(insn " %s0, %s1, %s2" : "=w"(r_) : "w"(a), "w"(b)); \
    r_;                                                         \
  })
#define FMA3(insn, r, a, b, c) __asm__(insn " %" r "0, %" r "1, %" r "2, %" r "3" : "=w"(a) : "w"(a), "w"(b), "w"(c))
#define FCMP(a, b)                                                    \
  ({                                                                  \
    u64 f_;                                                           \
    __asm__("fcmp %d1, %d2\n mrs %0, nzcv" : "=r"(f_) : "w"(a), "w"(b) : "cc"); \
    f_;                                                               \
  })

// every condition after a compare, which the translation evaluates from the compared operands
#define FSET(r, cnd, a, b)                                                                                    \
  ({                                                                                                          \
    u64 r_;                                                                                                   \
    __asm__ volatile("fcmp %" r "1, %" r "2\n cset %0, " cnd : "=r"(r_) : "w"(a), "w"(b) : "cc");             \
    r_;                                                                                                       \
  })
#define FCONDS(r, a, b)                                                                                       \
  (FSET(r, "eq", a, b) | FSET(r, "ne", a, b) << 1 | FSET(r, "hs", a, b) << 2 | FSET(r, "lo", a, b) << 3 |      \
   FSET(r, "mi", a, b) << 4 | FSET(r, "pl", a, b) << 5 | FSET(r, "vs", a, b) << 6 | FSET(r, "vc", a, b) << 7 | \
   FSET(r, "hi", a, b) << 8 | FSET(r, "ls", a, b) << 9 | FSET(r, "ge", a, b) << 10 |                          \
   FSET(r, "lt", a, b) << 11 | FSET(r, "gt", a, b) << 12 | FSET(r, "le", a, b) << 13)

int main(void) {
  u64 h = 0;
  for (u64 i = 0; i < N; i++) {
    double a = OPAQUE(dv[i]);
    float f = (float)a;
    h = fmix(h, f);
    h = mix(h, CVT("fcvtzs", "", a)), h = mix(h, CVT("fcvtzu", "", a)), h = mix(h, CVT("fcvtzs", "w", a)), h = mix(h, CVT("fcvtzu", "w", a));
    h = mix(h, CVT("fcvtms", "", a)), h = mix(h, CVT("fcvtps", "w", a)), h = mix(h, CVT("fcvtas", "", a)), h = mix(h, CVT("fcvtns", "w", a));
    h = mix(h, CVTS("fcvtzs", "w", f)), h = mix(h, CVTS("fcvtau", "", f));
    h = dmix(h, __builtin_floor(a)), h = dmix(h, __builtin_ceil(a)), h = dmix(h, __builtin_round(a)), h = dmix(h, __builtin_trunc(a));
    h = dmix(h, __builtin_rint(a)), h = fmix(h, __builtin_roundf(f)), h = fmix(h, __builtin_floorf(f));
    // ties go away from zero, and the numbers next to them and past the last fraction do not move
    for (int k = -3; k <= 3; k++) {
      double t = dbl(bits(a) + (u64)(i64)k);
      float u = flt(fbits(f) + (u32)k), w = flt(fbits((float)i + 0.5f) + (u32)k);
      Q(vrndaq_f64(((float64x2_t){t, -t}))), Q(vrndaq_f32(((float32x4_t){u, -u, w, flt(0x4affffff + (u32)(k * i))})));
      h = dmix(h, __builtin_round(t)), h = fmix(h, __builtin_roundf(w)), h = fmix(h, __builtin_roundf(-w));
    }
    h = dmix(h, __builtin_sqrt(__builtin_fabs(a))), h = fmix(h, __builtin_sqrtf(__builtin_fabsf(f)));
    // fraction bits: a number, scaled exactly
    Q(vcvtq_n_f64_s64(vdupq_n_s64(OPAQUE((i64)i * -123456789123ll)), 8)), Q(vcvtq_n_f32_u32(vdupq_n_u32(OPAQUE((u32)i * 0xdeadbeefu)), 16));
    Q(vcvtq_n_s64_f64(vdupq_n_f64(a), 8)), h = dmix(h, vcvtd_n_f64_s64(OPAQUE((i64)i * 77777777777ll), 32)), h = fmix(h, vcvts_n_f32_s32(OPAQUE(i * -77777), 8));
    h = dmix(h, (double)(i64)OPAQUE((i64)i * -123456789123ll)), h = fmix(h, (float)OPAQUE((u64)i * 0x123456789abcdefull));
    h = dmix(h, (double)OPAQUE((u32)i * 0xdeadbeefu)), h = fmix(h, (float)OPAQUE((i32)i * -77777777));
    for (u64 j = 0; j < N; j++) {
      double b = OPAQUE(dv[j]);
      float g = (float)b;
      h = dmix(h, a + b), h = dmix(h, a - b), h = dmix(h, a * b), h = dmix(h, a / b);
      h = fmix(h, f + g), h = fmix(h, f * g), h = fmix(h, f / g);
      h = dmix(h, FOP("fmax", a, b)), h = dmix(h, FOP("fmin", a, b)), h = dmix(h, FOP("fmaxnm", a, b)), h = dmix(h, FOP("fminnm", a, b));
      h = dmix(h, FOP("fabd", a, b)), h = dmix(h, FOP("fnmul", a, b));
      h = mix(h, FCMP(a, b));
      h = mix(h, FCONDS("d", a, b) | FCONDS("s", f, g) << 14);
      h = dmix(h, __builtin_fma(a, b, dv[(i + j) % N])), h = fmix(h, __builtin_fmaf(f, g, (float)dv[(i * j) % N]));
      h = dmix(h, a < b ? a : b), h = mix(h, (a <= b) + 2 * (a > b) + 4 * (a != b));
    }
  }
  hex("fp", h);
  for (u64 i = 0; i < NN; i++) {
    double a = OPAQUE(dbl(dn[i]));
    float f = OPAQUE(flt(fn[i]));
    double r;
    float q;
    __asm__("fsqrt %d0, %d1" : "=w"(r) : "w"(a));
    h = dmix(h, r), h = dmix(h, FOP("fsub", -a, a));
    __asm__("fsqrt %s0, %s1" : "=w"(q) : "w"(f));
    h = fmix(h, q);
    // Rounding and conversion keep the sign and payload of a NaN, and integers have a value for it.
    h = fmix(h, (float)a), h = dmix(h, (double)f);
    h = dmix(h, __builtin_floor(a)), h = dmix(h, __builtin_ceil(a)), h = dmix(h, __builtin_trunc(a)), h = dmix(h, __builtin_rint(a)), h = dmix(h, __builtin_round(a));
    h = fmix(h, __builtin_floorf(f)), h = fmix(h, __builtin_ceilf(f)), h = fmix(h, __builtin_truncf(f)), h = fmix(h, __builtin_rintf(f)), h = fmix(h, __builtin_roundf(f));
    h = mix(h, CVT("fcvtzs", "w", a)), h = mix(h, CVTS("fcvtzs", "w", f)), h = mix(h, CVT("fcvtms", "w", a)), h = mix(h, CVTS("fcvtas", "w", f));
    float64x2_t da = {dbl(dn[(i + 1) % NN]), a};
    float32x4_t sa = {f, flt(fn[(i + 1) % NN]), 2.5f, flt(fn[(i + 2) % NN])};
    Q(vrndmq_f64(da)), Q(vrndpq_f64(da)), Q(vrndq_f64(da)), Q(vrndnq_f64(da)), Q(vrndaq_f64(da)), Q(vsqrtq_f64(da));
    Q(vrndmq_f32(sa)), Q(vrndpq_f32(sa)), Q(vrndq_f32(sa)), Q(vrndnq_f32(sa)), Q(vrndaq_f32(sa));
    Q(vcvt_f64_f32(vget_low_f32(sa))), Q(vcvt_high_f64_f32(sa)), Q(vcvt_high_f32_f64(vget_low_f32(sa), da));
    // A conversion whose result is only compared needs no guard, one that is also stored does.
    u64 order;
    float kept;
    __asm__("fcvt s26, %d2\n fcvt d27, s26\n frintm d27, d27\n fsqrt d27, d27\n fcmp d27, #0.0\n cset %w0, vs\n"
            "fcvt %s1, %d2\n fcmp %s1, #0.0\n cinc %w0, %w0, vs\n fmov d26, xzr\n fmov d27, xzr"
            : "=&r"(order), "=&w"(kept) : "w"(a) : "v26", "v27", "cc");
    h = fmix(mix(h, order), kept);
    for (u64 j = 0; j < NN; j++) {
      double b = OPAQUE(dbl(dn[j]));
      float g = OPAQUE(flt(fn[j]));
      // Reuse an input register and observe the shared intermediate and both sinks,
      // including when only one sink is a NaN.
      double u = a, v, w;
      __asm__("fadd %d0, %d0, %d3\n fmul %d1, %d0, %d3\n fsub %d2, %d1, %d0\n fdiv %d0, %d0, %d3"
              : "+&w"(u), "=&w"(v), "=&w"(w) : "w"(b));
      h = dmix(dmix(dmix(h, u), v), w);
      // Both branches consume only the numeric value before the register dies.
      u64 numeric, payload;
      __asm__("fdiv d27, %d1, %d2\n fcmp d27, #0.0\n b.vs 1f\n"
              "fcvtzs %0, d27\n b 2f\n1: mov %0, #5\n2: fmov d27, xzr"
              : "=r"(numeric) : "w"(a), "w"(b) : "v27", "cc");
      h = mix(h, numeric);
      // The second result can be a generic NaN. The first must retain its payload.
      __asm__("fadd d28, %d2, %d3\n fmul d29, d28, %d3\n"
              "fcvtzu %0, d29\n fmov %1, d28\n fmov d28, xzr\n fmov d29, xzr"
              : "=r"(numeric), "=r"(payload) : "w"(a), "w"(b) : "v28", "v29");
      h = mix(mix(h, numeric), payload);
      // Reading the low half as a float can expose a double's payload.
      __asm__("fadd d30, %d1, %d2\n fcvtzs %0, s30\n fmov d30, xzr"
              : "=r"(numeric) : "w"(a), "w"(b) : "v30");
      h = mix(h, numeric);
      float t = f;
      __asm__("fsub %s0, %s0, %s1\n fdiv %s0, %s0, %s1" : "+&w"(t) : "w"(g));
      h = fmix(h, t);
      h = dmix(h, FOP("fadd", a, b)), h = dmix(h, FOP("fsub", a, b)), h = dmix(h, FOP("fmul", a, b)), h = dmix(h, FOP("fdiv", a, b));
      h = dmix(h, FOP("fmax", a, b)), h = dmix(h, FOP("fmin", a, b)), h = dmix(h, FOP("fmaxnm", a, b)), h = dmix(h, FOP("fminnm", a, b));
      h = dmix(h, FOP("fabd", a, b)), h = dmix(h, FOP("fnmul", a, b));
      h = fmix(h, FOPS("fadd", f, g)), h = fmix(h, FOPS("fdiv", f, g)), h = fmix(h, FOPS("fmin", f, g));
      h = fmix(h, FOPS("fmaxnm", f, g)), h = fmix(h, FOPS("fminnm", f, g));
      h = mix(h, FCONDS("d", a, b) | FCONDS("s", f, g) << 14);
      u64 select;
      __asm__("fcmp %d1, %d2\n fccmp %d2, %d1, #3, vc\n cset %0, vs" : "=r"(select) : "w"(a), "w"(b) : "cc");
      h = mix(h, select);
      float64x2_t va = {a, b}, vb = {b, dbl(dn[(i + j) % NN])};
      float32x4_t fa = {f, g, flt(fn[(i + j) % NN]), 1.0f}, fb = {g, f, 0.0f, flt(fn[(i * j) % NN])};
      Q(vaddq_f64(va, vb)), Q(vmulq_f64(va, vb)), Q(vdivq_f32(fa, fb)), Q(vsubq_f32(fa, fb)), Q(vsqrtq_f32(fa));
      Q(vmaxq_f32(fa, fb)), Q(vminnmq_f64(va, vb)), Q(vabdq_f32(fa, fb)), Q(vpaddq_f32(fa, fb)), Q(vfmaq_f32(fa, fb, fa));
      Q(vmaxnmq_f64(va, vb)), Q(vmaxnmq_f32(fa, fb)), Q(vminnmq_f32(fa, fb));
      // a lane is an operand as it is: -0.0 stays negative
      Q(vmulq_laneq_f64(va, vb, 0)), Q(vmulq_laneq_f64(vb, va, 1)), Q(vmulq_laneq_f32(fa, fb, 1)), Q(vfmaq_laneq_f64(va, vb, va, 1)), Q(vfmsq_laneq_f32(fa, fb, fa, 0));
      for (u64 k = 0; k < NN; k++) {
        double c = OPAQUE(dbl(dn[k])), x = a, y = a, z = a;
        float fc = OPAQUE(flt(fn[k])), fx = f;
        FMA3("fmadd", "d", x, b, c);
        FMA3("fmsub", "d", y, b, c);
        FMA3("fnmadd", "d", z, b, c);
        FMA3("fmadd", "s", fx, g, fc);
        h = dmix(h, x), h = dmix(h, y), h = dmix(h, z), h = fmix(h, fx);
      }
    }
  }
  hex("nan", h);
  double x = 1.0;
  for (int i = 0; i < 100; i++) x = x * 1.0000001 + 1e-9 / x;
  hex("series", bits(x));
  float y = 1.0f;
  for (int i = 0; i < 100; i++) y = y * 0.999f + 0.5f / (y + 1.0f);
  hex("seriesf", fbits(y));
  double s;
  __asm__("scvtf %d0, %1, #16" : "=w"(s) : "r"(OPAQUE(-123456789l)));
  hex("scvtf-fixed", bits(s));
  u64 z;
  __asm__("fcvtzs %w0, %d1, #8" : "=r"(z) : "w"(OPAQUE(-3.75)));
  hex("fcvtzs-fixed", z);
  __asm__("fmov %d0, #-1.25" : "=w"(s));
  hex("fmov-imm", bits(s));
  hex("fma-inf", bits(__builtin_fma(OPAQUE(1e200), 1e200, -__builtin_inf())) ^ fbits(__builtin_fmaf(OPAQUE(1e30f), 1e30f, __builtin_inff())));
  __asm__("ucvtf %d0, %1, #64" : "=w"(s) : "r"(OPAQUE(0xc000000000000001ul)));
  hex("ucvtf-64", bits(s));
  __asm__("fcvtzu %0, %d1, #64" : "=r"(z) : "w"(OPAQUE(0.75)));
  hex("fcvtzu-64", z);
  return (int)(h & 63);
}
