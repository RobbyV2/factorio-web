// Continue after a broad miss. Only x24, v0 and v1 would be written
// between misses. Keep the last displacement until the first observer.
if (!(((f64x2)v0)[0] < ((f64x2)v12)[0])) do {
  f64 bound_ = ((f64x2)v12)[0];
  u64 end_ = (u64)__builtin_wasm_memory_size(0) << 16;
  u64 lo_ = (u64)(__UINTPTR_TYPE__)c + 304;
  if (!(bound_ >= 0 && bound_ <= 16383) || end_ < lo_ + 112 ||
      x28 - lo_ > end_ - lo_ - 24 || x22 - lo_ > end_ - lo_ - 8 ||
      sp - lo_ > end_ - lo_ - 112) break;

  u32 bound2_ = TRUNC(u, 32, f64, __builtin_ceil(bound_ * 65536.0));
  const v128 unit_ = {0x3f70000000000000ull, 0x3f70000000000000ull};
  u64 span_ = end_ - lo_, item_;
  v128 diff_, scale_, last_;
  int pending_ = 0, resume_ = 0;
  for (;;) {
    BARRIER;
    x28 = MEM(U64, x28, 0);
    if (x28 == x21 || x28 - lo_ > span_ - 24) break;
    item_ = MEM(U64, x28, 16);
    if (item_ - lo_ > span_ - 88) {
      resume_ = 1;
      break;
    }
    v128 a_ = {MEM(U64, x22, 0)}, b_ = {MEM(U64, item_, 80)};
    diff_ = (v128)((u32x4)a_ - (u32x4)b_);
    scale_ = MEM(V128, sp, 96);

    // 32767² > 16383 × 65536, so a saturated axis alone
    // guarantees rejection. Two -32768 lanes give unsigned 2³¹.
    i16x8 clipped_ = __builtin_wasm_narrow_s_i16x8_i32x4((i32x4)diff_, (i32x4)diff_);
    u32 sum_ = (u32)__builtin_wasm_dot_s_i32x4_i16x8(clipped_, clipped_)[0];
    if (__builtin_reduce_or(scale_ != unit_) || !(bound2_ <= sum_)) {
      resume_ = 2;
      break;
    }
    x24 = item_;
    pending_ = 1;
    last_ = diff_;
  }

  if (pending_) {
    f64x2 d_ = __builtin_convertvector(
        __builtin_shufflevector((i32x4)last_, (i32x4)last_, 0, 1), f64x2);
    d_ *= (f64x2)unit_;
    f64x2 sq_ = d_ * d_;
    // a number, which the check of the linked module takes from the test
    f64 sum_ = sq_[0] + sq_[1];
    v0 = (v128)(f64x2){solid64(sum_) ? sum_ : 0};
    v1 = unit_;
  }
  PV(0); PV(1);

  // Rejoin without repeating a guest read.
  if (!resume_) goto L+414;
  x24 = item_;
  if (resume_ == 1) goto steer_position;
  v0 = diff_;
  v1 = scale_;
  goto steer_norm;
} while (0);
