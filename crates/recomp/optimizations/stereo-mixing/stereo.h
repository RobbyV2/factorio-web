if (x10 == 8 && x9 > 2) do {
  // x11 points at the right channel. The track must end before the mix starts.
  const u64 mix_ = x11 - 4, span_ = x9 * 8, last_ = mix_ + span_ - 1, pages_ = __builtin_wasm_memory_size(0);
  if (x12 >= mix_ || mix_ - x12 < span_ || !(CAN_READ)) break;
  const f32x4 gain_ = __builtin_shufflevector((f32x4)v0, (f32x4)v1, 0, 4, 0, 4);
  // Leave the last frame to set the registers and flags.
  while (x9 > 2) {
    BARRIER;
    const f32x4 source_ = (f32x4)MEM(V128, x12, 0), out_ = (f32x4)MEM(V128, x11 - 4, 0);
    const f32x4 sum_ = out_ + gain_ * source_;
    if (__builtin_wasm_any_true_v128((i8x16)(sum_ != sum_))) break;
    MEM(V128, x11 - 4, 0) = (v128)sum_;
    x11 += 16;
    x12 += 16;
    x9 -= 2;
  }
} while (0);
