#include <arm_neon.h>
#include "sys.h"

static u64 h, seed = 0x9e3779b97f4a7c15ull;
static void mix(u64 v) { h = (h ^ v) * 0x100000001b3ull + (h >> 29); }
#define Q(v) ({ __typeof__(v) t_ = (v); u64 w_[2]; __builtin_memcpy(w_, &t_, 16); mix(w_[0]), mix(w_[1]); })
#define CHECK(c) ((c) ? (void)0 : __builtin_trap())
// compilers fold the high-half multiplies into ext and pmull
#define PMULL2(ops, a, b) ({ uint8x16_t r_; __asm__("pmull2 " ops : "=w"(r_) : "w"(a), "w"(b)); r_; })

static u64 rnd(void) { return seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17; }
static uint8x16_t rnd16(void) { return vreinterpretq_u8_u64(vcombine_u64(vcreate_u64(rnd()), vcreate_u64(rnd()))); }

// FIPS 180-4: SHA-256 uses the top 32 bits of the SHA-512 round constants
static const u64 K[80] = {
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b,
    0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1,
    0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275,
    0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
    0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8,
    0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec, 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915,
    0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
    0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817};

// one padded block holding "abc"
static void abc(u8 *b, int n) {
  for (int i = 0; i < n; i++) b[i] = 0;
  b[0] = 'a', b[1] = 'b', b[2] = 'c', b[3] = 0x80, b[n - 1] = 24;
}

static void sha1(u32 st[5]) {
  u8 b[64];
  abc(b, 64);
  uint32x4_t abcd = vld1q_u32(st), m[4];
  u32 e = st[4];
  for (int i = 0; i < 4; i++) m[i] = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(b + 16 * i)));
  for (int i = 0; i < 20; i++) {
    uint32x4_t wk = vaddq_u32(m[i % 4], vdupq_n_u32((u32[]){0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6}[i / 5]));
    u32 next = vsha1h_u32(vgetq_lane_u32(abcd, 0));
    abcd = i < 5 ? vsha1cq_u32(abcd, e, wk) : i < 10 || i >= 15 ? vsha1pq_u32(abcd, e, wk) : vsha1mq_u32(abcd, e, wk);
    e = next;
    if (i < 16) m[i % 4] = vsha1su1q_u32(vsha1su0q_u32(m[i % 4], m[(i + 1) % 4], m[(i + 2) % 4]), m[(i + 3) % 4]);
  }
  vst1q_u32(st, vaddq_u32(vld1q_u32(st), abcd));
  st[4] += e;
}

static void sha256(u32 st[8]) {
  u8 b[64];
  abc(b, 64);
  uint32x4_t abcd = vld1q_u32(st), efgh = vld1q_u32(st + 4), m[4];
  for (int i = 0; i < 4; i++) m[i] = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(b + 16 * i)));
  for (int i = 0; i < 16; i++) {
    u32 k[4];
    for (int j = 0; j < 4; j++) k[j] = (u32)(K[4 * i + j] >> 32);
    uint32x4_t wk = vaddq_u32(m[i % 4], vld1q_u32(k)), old = abcd;
    if (i < 12) m[i % 4] = vsha256su1q_u32(vsha256su0q_u32(m[i % 4], m[(i + 1) % 4]), m[(i + 2) % 4], m[(i + 3) % 4]);
    abcd = vsha256hq_u32(abcd, efgh, wk);
    efgh = vsha256h2q_u32(efgh, old, wk);
  }
  vst1q_u32(st, vaddq_u32(vld1q_u32(st), abcd));
  vst1q_u32(st + 4, vaddq_u32(vld1q_u32(st + 4), efgh));
}

// two rounds per step: sha512h yields both round sums for e, sha512h2 the next two values of a
static void sha512(u64 st[8]) {
  u8 b[128];
  u64 w[80];
  abc(b, 128);
  for (int i = 0; i < 16; i += 2) vst1q_u64(w + i, vreinterpretq_u64_u8(vrev64q_u8(vld1q_u8(b + 8 * i))));
  for (int t = 0; t < 64; t += 2)
    vst1q_u64(w + t + 16, vsha512su1q_u64(vsha512su0q_u64(vld1q_u64(w + t), vld1q_u64(w + t + 2)), vld1q_u64(w + t + 14), vld1q_u64(w + t + 9)));
  u64 a = st[0], b2 = st[1], c = st[2], d = st[3], e = st[4], f = st[5], g = st[6], hh = st[7];
  for (int t = 0; t < 80; t += 2) {
    uint64x2_t t1 = vsha512hq_u64((uint64x2_t){g + K[t + 1] + w[t + 1], hh + K[t] + w[t]}, (uint64x2_t){f, g}, (uint64x2_t){d, e});
    uint64x2_t a2 = vsha512h2q_u64(t1, (uint64x2_t){c, 0}, (uint64x2_t){a, b2});
    hh = f, g = e, f = d + t1[1], e = c + t1[0], d = b2, c = a, b2 = a2[1], a = a2[0];
  }
  u64 out[8] = {a, b2, c, d, e, f, g, hh};
  for (int i = 0; i < 8; i++) st[i] += out[i];
}

// FIPS-197 appendix C.1 with the round keys expanded through aese, whose ShiftRows leaves a splat column alone
static void aes128(void) {
  u32 rk[44];
  for (int i = 0; i < 4; i++) rk[i] = 0x03020100u + 0x04040404u * (u32)i;
  for (int i = 4; i < 44; i++) {
    u32 t = rk[i - 1];
    if (i % 4 == 0) {
      u32 s = vgetq_lane_u32(vreinterpretq_u32_u8(vaeseq_u8(vreinterpretq_u8_u32(vdupq_n_u32(t)), vdupq_n_u8(0))), 0);
      t = (s >> 8 | s << 24) ^ (u8[]){1, 2, 4, 8, 16, 32, 64, 128, 27, 54}[i / 4 - 1];
    }
    rk[i] = rk[i - 4] ^ t;
  }
  uint8x16_t k[11], pt = vreinterpretq_u8_u64(vcombine_u64(vcreate_u64(0x7766554433221100), vcreate_u64(0xffeeddccbbaa9988))), s = pt;
  for (int i = 0; i < 11; i++) k[i] = vreinterpretq_u8_u32(vld1q_u32(rk + 4 * i));
  for (int i = 0; i < 9; i++) s = vaesmcq_u8(vaeseq_u8(s, k[i]));
  s = veorq_u8(vaeseq_u8(s, k[9]), k[10]);
  CHECK(vgetq_lane_u64(vreinterpretq_u64_u8(s), 0) == 0x30047b6ad8e0c469 && vgetq_lane_u64(vreinterpretq_u64_u8(s), 1) == 0x5ac5b47080b7cdd8);
  Q(s);
  for (int i = 0; i < 9; i++) s = vaesimcq_u8(vaesdq_u8(s, i ? vaesimcq_u8(k[10 - i]) : k[10]));
  s = veorq_u8(vaesdq_u8(s, vaesimcq_u8(k[1])), k[0]);
  CHECK(vgetq_lane_u64(vreinterpretq_u64_u8(s), 0) == vgetq_lane_u64(vreinterpretq_u64_u8(pt), 0) &&
        vgetq_lane_u64(vreinterpretq_u64_u8(s), 1) == vgetq_lane_u64(vreinterpretq_u64_u8(pt), 1));
}

int main(void) {
  for (int i = 0; i < 64; i++) {
    uint8x16_t a = rnd16(), b = rnd16(), c = rnd16();
    uint32x4_t a32 = vreinterpretq_u32_u8(a), b32 = vreinterpretq_u32_u8(b), c32 = vreinterpretq_u32_u8(c);
    uint64x2_t a64 = vreinterpretq_u64_u8(a), b64 = vreinterpretq_u64_u8(b), c64 = vreinterpretq_u64_u8(c);
    poly8x16_t ap = vreinterpretq_p8_u8(a), bp = vreinterpretq_p8_u8(b);
    Q(vaeseq_u8(a, b)), Q(vaesdq_u8(a, b)), Q(vaesmcq_u8(a)), Q(vaesimcq_u8(a));
    Q(vmull_p8(vget_low_p8(ap), vget_high_p8(bp))), Q(vmull_p64(vgetq_lane_u64(a64, 0), vgetq_lane_u64(b64, 1)));
    Q(PMULL2("%0.8h, %1.16b, %2.16b", a, b)), Q(PMULL2("%0.1q, %1.2d, %2.2d", a, b));
    Q(vsha1cq_u32(a32, vgetq_lane_u32(b32, 2), c32)), Q(vsha1pq_u32(a32, vgetq_lane_u32(b32, 1), c32)), Q(vsha1mq_u32(a32, vgetq_lane_u32(b32, 0), c32));
    mix(vsha1h_u32(vgetq_lane_u32(c32, 3))), Q(vsha1su0q_u32(a32, b32, c32)), Q(vsha1su1q_u32(a32, b32));
    Q(vsha256hq_u32(a32, b32, c32)), Q(vsha256h2q_u32(a32, b32, c32)), Q(vsha256su0q_u32(a32, b32)), Q(vsha256su1q_u32(a32, b32, c32));
    Q(vsha512hq_u64(a64, b64, c64)), Q(vsha512h2q_u64(a64, b64, c64)), Q(vsha512su0q_u64(a64, b64)), Q(vsha512su1q_u64(a64, b64, c64));
    Q(veor3q_u8(a, b, c)), Q(vbcaxq_u8(a, b, c)), Q(vrax1q_u64(a64, b64));
    Q(vxarq_u64(a64, b64, 0)), Q(vxarq_u64(a64, b64, 17)), Q(vxarq_u64(a64, b64, 63));
  }
  hex("random", h);
  u32 s1[5] = {0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0};
  sha1(s1);
  CHECK(s1[0] == 0xa9993e36 && s1[1] == 0x4706816a && s1[2] == 0xba3e2571 && s1[3] == 0x7850c26c && s1[4] == 0x9cd0d89d);
  u32 s2[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  sha256(s2);
  CHECK(s2[0] == 0xba7816bf && s2[3] == 0x5dae2223 && s2[7] == 0xf20015ad);
  u64 s5[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
               0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
  sha512(s5);
  CHECK(s5[0] == 0xddaf35a193617aba && s5[3] == 0x0a9eeee64b55d39a && s5[7] == 0x2a9ac94fa54ca49f);
  aes128();
  for (int i = 0; i < 5; i++) mix(s1[i]);
  for (int i = 0; i < 8; i++) mix(s2[i]), mix(s5[i]);
  hex("digests", h);
  return (int)(h & 63);
}
