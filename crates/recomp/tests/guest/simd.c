#include <arm_neon.h>
#include "sys.h"

static u64 h;
static void mix(u64 v) { h = (h ^ v) * 0x100000001b3ull + (h >> 29); }
static void mixb(const void *p, u64 n) {
  for (u64 i = 0; i < n; i += 8) {
    u64 v;
    __builtin_memcpy(&v, (const u8 *)p + i, 8);
    mix(v);
  }
}
#define Q(v) ({ __typeof__(v) t_ = (v); mixb(&t_, sizeof t_); })
#define D(v) Q(v)

static u8 src[256] __attribute__((aligned(16)));
static u8 dst[256] __attribute__((aligned(16)));

__attribute__((noinline)) static void saxpy(float *y, const float *x, float a, int n) {
  for (int i = 0; i < n; i++) y[i] = a * x[i] + y[i];
}

__attribute__((noinline)) static u32 bytesum(const u8 *p, int n) {
  u32 s = 0;
  for (int i = 0; i < n; i++) s += p[i] * (u32)(i & 7);
  return s;
}

int main(void) {
  for (int i = 0; i < 256; i++) src[i] = (u8)(i * 73 + 5);
  uint8x16_t a = vld1q_u8(src + OPAQUE(3)), b = vld1q_u8(src + OPAQUE(100));
  uint32x4_t a32 = vreinterpretq_u32_u8(a), b32 = vreinterpretq_u32_u8(b);
  uint16x8_t a16 = vreinterpretq_u16_u8(a), b16 = vreinterpretq_u16_u8(b);
  int16x8_t s16 = vreinterpretq_s16_u8(a), t16 = vreinterpretq_s16_u8(b);
  float32x4_t fa = vcvtq_f32_s32(vreinterpretq_s32_u8(a)), fb = vcvtq_n_f32_u32(b32, 8);
  float64x2_t da = vcvt_f64_f32(vget_low_f32(fa)), db = vcvt_high_f64_f32(fb);
  Q((vaddq_u8(a, b))), Q((vsubq_u8(a, b))), Q((vmulq_u16(a16, b16))), Q((vmlaq_u32(a32, b32, a32)));
  Q((vandq_u8(a, b))), Q((vorrq_u8(a, b))), Q((veorq_u8(a, b))), Q((vbicq_u8(a, b))), Q((vornq_u8(a, b))), Q((vmvnq_u8(a)));
  Q((vceqq_u8(a, b))), Q((vcgtq_u8(a, b))), Q((vcgtq_s16(s16, t16))), Q((vcgeq_s16(s16, t16))), Q((vtstq_u8(a, b))), Q((vcltzq_s16(s16)));
  Q((vmaxq_u8(a, b))), Q((vminq_s16(s16, t16))), Q((vabdq_u8(a, b))), Q((vhaddq_u8(a, b))), Q((vrhaddq_u8(a, b)));
  Q((vqaddq_u8(a, b))), Q((vqsubq_s16(s16, t16))), Q((vcntq_u8(a))), Q((vabsq_s16(s16))), Q((vnegq_s16(s16))), Q((vclzq_u8(a)));
  Q((vshlq_n_u32(a32, 5))), Q((vshrq_n_u32(a32, 7))), Q((vshrq_n_s16(s16, 3))), Q((vsraq_n_u32(a32, b32, 9))), Q((vrshrq_n_u16(a16, 4)));
  Q((vsliq_n_u8(a, b, 3))), Q((vsriq_n_u8(a, b, 2))), Q((vshlq_u16(a16, vreinterpretq_s16_u8(vandq_u8(b, vdupq_n_u8(0x8f))))));
  Q((vmovl_u8(vget_low_u8(a)))), Q((vmovl_high_u8(a))), Q((vmovl_s16(vget_high_s16(s16)))), Q((vshll_n_u8(vget_low_u8(b), 3)));
  D((vmovn_u16(a16))), Q((vmovn_high_u16(vget_low_u8(b), a16))), D((vshrn_n_u16(a16, 5))), D((vrshrn_n_u16(b16, 3)));
  Q((vmull_u8(vget_low_u8(a), vget_low_u8(b)))), Q((vmull_high_s16(s16, t16))), Q((vmlal_u8(a16, vget_low_u8(a), vget_high_u8(b))));
  Q((vaddl_u8(vget_low_u8(a), vget_low_u8(b)))), Q((vaddw_u8(a16, vget_high_u8(b)))), Q((vsubl_s16(vget_low_s16(s16), vget_low_s16(t16))));
  Q((vzip1q_u8(a, b))), Q((vzip2q_u8(a, b))), Q((vuzp1q_u16(a16, b16))), Q((vuzp2q_u16(a16, b16))), Q((vtrn1q_u32(a32, b32))), Q((vtrn2q_u32(a32, b32)));
  D((vzip1_u8(vget_low_u8(a), vget_low_u8(b)))), D((vuzp2_u16(vget_low_u16(a16), vget_high_u16(b16))));
  Q((vextq_u8(a, b, 5))), D((vext_u8(vget_low_u8(a), vget_low_u8(b), 3))), Q((vrev64q_u8(a))), Q((vrev32q_u16(a16))), Q((vrev16q_u8(b)));
  Q((vqtbl1q_u8(a, vandq_u8(b, vdupq_n_u8(0x1f))))), Q((vqtbx2q_u8(b, (uint8x16x2_t){{a, b}}, vandq_u8(a, vdupq_n_u8(0x3f)))));
  Q((vbslq_u8(a, b, vdupq_n_u8(0x5a)))), Q((vdupq_laneq_u32(a32, 2))), Q((vdupq_n_u16((u16)OPAQUE(0x1234)))), Q((vsetq_lane_u32(77, a32, 3)));
  mix(vgetq_lane_u16(a16, 5)), mix((u64)vgetq_lane_s16(s16, 6)), mix(vgetq_lane_u64(vreinterpretq_u64_u8(b), 1));
  Q((vpaddq_u32(a32, b32))), mix(vaddvq_u8(a)), mix(vmaxvq_u16(a16)), mix((u64)vminvq_s16(s16)), mix(vaddvq_u32(b32)), mix(vaddv_u8(vget_low_u8(b)));
  Q((vaddq_f32(fa, fb))), Q((vmulq_f32(fa, fb))), Q((vdivq_f32(fa, fb))), Q((vsubq_f32(fa, fb))), Q((vmulq_laneq_f32(fa, fb, 1)));
  Q((vfmaq_f32(fa, fb, fa))), Q((vfmsq_f32(fb, fa, fb))), Q((vfmaq_laneq_f32(fa, fb, fa, 3))), Q((vmaxq_f32(fa, fb))), Q((vminnmq_f32(fa, fb)));
  Q((vabsq_f32(fa))), Q((vnegq_f32(fb))), Q((vsqrtq_f32(vabsq_f32(fb)))), Q((vrndmq_f32(fb))), Q((vrndaq_f32(fb))), Q((vabdq_f32(fa, fb)));
  Q((vcgtq_f32(fa, fb))), Q((vceqq_f32(fa, fa))), Q((vcageq_f32(fa, fb))), Q((vcvtq_s32_f32(fb))), Q((vcvtq_n_u32_f32(fb, 4)));
  Q((vpaddq_f32(fa, fb))), mix(fbits(vpadds_f32(vget_low_f32(fb)))), mix(fbits(vmaxnmvq_f32(fa)));
  Q((vaddq_f64(da, db))), Q((vmulq_f64(da, db))), Q((vfmaq_f64(da, db, da))), Q((vcvtq_s64_f64(db))), Q((vcvtq_f64_u64(vreinterpretq_u64_u8(a))));
  Q((vcvt_high_f32_f64(vget_low_f32(fa), db))), D((vcvt_f32_f64(da))), Q((vmovq_n_f32(-2.5f))), Q((vmovq_n_u32(0xff00)));
  D((vaddhn_u16(a16, b16))), Q((vsubhn_high_u32(vget_low_u16(a16), a32, b32))), D((vqmovn_s32(vreinterpretq_s32_u8(a)))), Q((vqmovn_high_u32(vget_low_u16(b16), b32)));
  D((vqrshrun_n_s16(s16, 3))), Q((vqrshrun_high_n_s16(vqshrun_n_s16(t16, 7), s16, 1))), D((vqrshrn_n_s32(vreinterpretq_s32_u8(a), 9))), D((vqrshrn_n_u16(b16, 4)));
  int16x8_t m16 = vsetq_lane_s16((i16)OPAQUE(-32768), s16, 2);
  Q((vqdmulhq_s16(m16, m16))), Q((vqdmulhq_laneq_s16(s16, t16, 5))), Q((vqdmulhq_s32(vreinterpretq_s32_u8(a), vreinterpretq_s32_u8(b)))), D((vqdmulh_s16(vget_low_s16(m16), vget_high_s16(t16))));
  D((vqshrn_n_s32(vreinterpretq_s32_u8(b), 8))), Q((vabaq_u8(a, b, vdupq_n_u8(0x77)))), D((vaba_s32(vget_low_s32(vreinterpretq_s32_u8(a)), vget_low_s32(vreinterpretq_s32_u8(b)), vget_high_s32(vreinterpretq_s32_u8(a)))));
  Q((vrbitq_u8(a))), Q((vshll_n_u16(vget_low_u16(a16), 16))), Q((vshll_high_n_u8(b, 8)));
  mix(vgetq_lane_u64(vreinterpretq_u64_u8(a), 0) >= vgetq_lane_u64(vreinterpretq_u64_u8(b), 0) ? 1 : 0);
  D((vcge_s64(vget_low_s64(vreinterpretq_s64_u8(a)), vget_high_s64(vreinterpretq_s64_u8(b))))), D((vcgt_u64(vget_low_u64(vreinterpretq_u64_u8(b)), vget_high_u64(vreinterpretq_u64_u8(a)))));
  D((vshl_u64(vget_low_u64(vreinterpretq_u64_u8(a)), vget_low_s64(vreinterpretq_s64_u8(vandq_u8(b, vdupq_n_u8(0x3f))))))), mix(fbits(vmulq_laneq_f32(fa, fb, 2)[1] * vgetq_lane_f32(fb, 3)));
  uint8x16x2_t z2 = vld2q_u8(src + OPAQUE(7));
  Q((z2.val[0])), Q((z2.val[1]));
  uint16x8x3_t z3 = vld3q_u16((const u16 *)(src + OPAQUE(16)));
  Q((z3.val[0])), Q((z3.val[1])), Q((z3.val[2]));
  uint32x4x4_t z4 = vld4q_u32((const u32 *)(src + OPAQUE(32)));
  Q((z4.val[0])), Q((z4.val[3]));
  vst2q_u8(dst, z2), vst3q_u16((u16 *)(dst + 32), z3), vst4q_u32((u32 *)(dst + 96), z4), vst1q_u8(dst + 200, a);
  Q((vld1q_dup_u8(src + OPAQUE(9)))), Q((vld1q_lane_u32((const u32 *)(src + 40), a32, 2)));
  vst1q_lane_u16((u16 *)(dst + 230), a16, 3);
  for (int i = 0; i < 256; i += 8) mix(*(u64 *)(dst + i));
  float xs[37], ys[37];
  for (int i = 0; i < 37; i++) xs[i] = (float)i * 0.75f, ys[i] = 100.0f - (float)i;
  saxpy(ys, xs, OPAQUE(1.5f), 37);
  for (int i = 0; i < 37; i++) mix(fbits(ys[i]));
  mix(bytesum(src, OPAQUE(255)));
  hex("simd", h);
  return (int)(h & 63);
}
