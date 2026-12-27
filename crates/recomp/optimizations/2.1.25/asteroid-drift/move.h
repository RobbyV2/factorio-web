if (x24 - x23 > 64) do {
  f64x2 drift_ = {0.0, MEM(F64, x28, 736)};
  // Leave the last chunk to reload the velocity and set the exit registers.
  while (x23 + 64 != x24) {
    f64x2 pos_ = (f64x2)MEM(V128, x23, 32);
    f64x2 next_ = ((f64x2)MEM(V128, x23, 48) + drift_) + pos_;
    // Truncate before flooring. Saturation can only merge tiles and NaNs fail both comparisons.
    f64x2 scaled_ = next_ * 256.0;
    f64x2 from_ = __builtin_elementwise_trunc(pos_ * 256.0);
    f64x2 into_ = __builtin_elementwise_trunc(scaled_);
    if (__builtin_wasm_any_true_v128((i8x16)(__builtin_elementwise_floor(from_ / 256.0) !=
                                             __builtin_elementwise_floor(into_ / 256.0)))) {
      // Only the cached empty case within the same map chunk can bypass a tile lookup.
      if ((MEM(U8, x23, 28) & 6) != 2 || MEM(U32, sp, 64) != 1) break;
      if (__builtin_wasm_any_true_v128((i8x16)(__builtin_elementwise_floor(from_ / 8192.0) !=
                                               __builtin_elementwise_floor(into_ / 8192.0)))) break;
      if (scaled_[0] < MEM(I32, x28, 876) || scaled_[0] > MEM(I32, x28, 884) ||
          scaled_[1] < MEM(I32, x28, 880) || scaled_[1] > MEM(I32, x28, 888)) break;
    }
    MEM(V128, x23, 32) = (v128)next_;
    x23 += 64;
    x26 = (u32)x26 + 1u;
  }
  goto L+2aa4;
} while (0);
