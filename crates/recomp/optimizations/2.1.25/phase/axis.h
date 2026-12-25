{
  u32 angle_ = MEM(U32, x19, 584);
  x12 = MEM(U32, x19, 80);
  v7 = (v128){MEM(U64, G0, 0)};
  x11 = MEM(U64, x19, 80);
  f32 phase_ = (f32)angle_ * 0x1p-32f;
  f64 u_ = phase_;
  // These values remain visible on early X rejection.
  v0 = (v128)(f64x2){u_};
  v1 = (v128)(f32x4){phase_};
  v2 = (v128)(f64x2){-0.5};
  v3 = (v128)(f64x2){0.5};
  v4 = (v128)(f64x2){0.25};
  v5 = (v128){MEM(U64, G1, 0)};
  v6 = (v128){MEM(U64, G2, 0)};
  v16 = (v128){MEM(U64, G3, 0)};
  v17 = (v128){MEM(U64, G4, 0)};

  // For -1/4 <= t <= 1, 1/4 - |t - round(t)| = ||t| - 1/2| - 1/4.
  // All differences are exact multiples of 2^-32 after rounding angle_.
  f64 q_ = __builtin_fabs(__builtin_fabs(u_ - 0.25) - 0.5) - 0.25;
  f64 sq_ = q_ * q_;
  f64 q4_ = sq_ * sq_;
  f64 q8_ = q4_ * q4_;
  f64 a_ = q4_ * (sq_ * ((f64x2)v5)[0] + ((f64x2)v7)[0]);
  f64 b_ = sq_ * ((f64x2)v6)[0] + ((f64x2)v16)[0];
  f64 d_ = q8_ * ((f64x2)v17)[0];
  f64 poly_ = d_ + (b_ + a_);

  // The X projection reaches only an integer conversion. Keep the second
  // target load and polynomial beyond the rejection branch.
  v20 = (v128){MEM(U64, x19, 656)};
  x9 = (u32)TRUNC(s, 32, f64, ((f64x2)v20)[0] * 256.0);
  v18 = (v128){MEM(U64, x19, 592)};
  x9 = (u32)x12 + (u32)x9;
  x12 = (u32)x9 - 0x99u;
  f64 hand_ = ((f64x2)v18)[0] * (q_ * poly_);
  x10 = (u32)TRUNC(s, 32, f64, hand_ * 256.0) + (u32)x11;
  // What the game leaves in two registers that nobody reads. The compiler drops it; with it both versions end in the same state.
  f64 s_ = fmul64(q_, q_), t_ = fmul64(s_, s_), e_ = fmul64(t_, t_);
  v21 = (v128)(f64x2){e_};
  v19 = (v128)(f64x2){fmul64(((f64x2)v18)[0], fmul64(q_, fadd64(fmul64(e_, ((f64x2)v17)[0]), fadd64(fadd64(fmul64(s_, ((f64x2)v6)[0]),
    ((f64x2)v16)[0]), fmul64(t_, fadd64(fmul64(s_, ((f64x2)v5)[0]), ((f64x2)v7)[0]))))))};
  if ((i32)x12 > (i32)x10) goto L+3c8;

  x14 = x11 >> 32;
  // The original Y polynomial starts with 0.25 minus this distance.
  v0 = (v128)(f64x2){0.5 - __builtin_fabs(u_ - 0.5)};
  goto phase_y;
}
