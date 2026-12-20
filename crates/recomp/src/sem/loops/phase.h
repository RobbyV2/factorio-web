{
  u32 angle_ = MEM(U32, x19, 584);
  x12 = MEM(U32, x19, 80);
  v7 = (v128){MEM(U64, 0x2053000ull, 1960)};
  x11 = MEM(U64, x19, 80);
  f32 phase_ = (f32)angle_ * 0x1p-32f;
  f64 u_ = phase_;
  // These values remain visible on early X rejection.
  v0 = (v128)(f64x2){u_};
  v1 = (v128)(f32x4){phase_};
  v2 = (v128)(f64x2){-0.5};
  v3 = (v128)(f64x2){0.5};
  v4 = (v128)(f64x2){0.25};
  v5 = (v128){MEM(U64, 0x2053000ull, 1544)};
  v6 = (v128){MEM(U64, 0x2052000ull, 3992)};
  v16 = (v128){MEM(U64, 0x2052000ull, 2296)};
  v17 = (v128){MEM(U64, 0x2053000ull, 1128)};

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
  i32 minimum_ = (i32)x12, current_ = (i32)x10;
  if (!(CAN_ADVANCE)) goto L_1bbe894;

  x14 = x11 >> 32;
  // The original Y polynomial starts with 0.25 minus this distance.
  v0 = (v128)(f64x2){0.5 - __builtin_fabs(u_ - 0.5)};
  goto phase_y;
}
