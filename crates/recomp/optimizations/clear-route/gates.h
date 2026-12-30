do {
  const f64 limit_ = ((f64x2)v8)[0];
  if (v10[0] || v9[0] != 0x7fefffffffffffffull || !(limit_ >= 0 && limit_ < 254)) break;
  const u64 size_ = (MEM(U64, x20, 32) - x8) >> 5;
  if (size_ > 0xffffffffu || size_ <= x21 + 1) break;
  const u32 left_ = size_ - x21 - 1, want_ = (TRUNC(u, 32, f64, limit_) >> 1) + 1;
  const u32 n_ = want_ < left_ ? want_ : left_;
  const u64 bytes_ = (u64)__builtin_wasm_memory_size(0) << 16;
  const u64 start_ = x8 + x22, extent_ = n_ * 32 + 8, frame_ = sp - 96;
  if (bytes_ < 65536 || sp < 96 || sp > bytes_ || start_ < x8 || start_ > bytes_ - extent_ ||
      x20 > bytes_ - 40 || (x20 + 24 < frame_ + 16 && x20 + 40 > frame_) ||
      (start_ < frame_ + 16 && start_ + extent_ > frame_)) break;
  u64 common_ = 0, last_ = 0, next_ = x23;
  u32 i_ = 0;
  f64 distance_ = 0;
  for (;;) {
    const u64 rail_ = next_;
    if (rail_ > bytes_ - 384 || (rail_ + 368 < frame_ + 16 && rail_ + 384 > frame_)) {
      i_ = 0;
      break;
    }
    if (i_ == n_ || distance_ > limit_) break;
    const v128 row_ = MEM(V128, rail_, 368);
    if (!i_) {
      common_ = row_[0];
      if (common_ > bytes_ - 4 || (common_ < frame_ + 16 && common_ + 4 > frame_) ||
          MEM(U32, common_, 0)) break;
      if (row_[1] == 0x4000000000000000ull && sp <= bytes_ - 384) {
        while (i_ + 5 <= n_) {
          const u64 path_ = start_ + i_ * 32;
          const u64 a_ = MEM(U64, path_, 32), b_ = MEM(U64, path_, 64);
          const u64 c_ = MEM(U64, path_, 96), d_ = MEM(U64, path_, 128);
          // The union bounds each unsigned offset above the saved frame.
          if (((a_ - sp) | (b_ - sp) | (c_ - sp) | (d_ - sp)) > bytes_ - 384 - sp) break;
          const v128 first_ = (MEM(V128, a_, 368) ^ row_) | (MEM(V128, b_, 368) ^ row_);
          const v128 last4_ = (MEM(V128, c_, 368) ^ row_) | (MEM(V128, d_, 368) ^ row_);
          if (__builtin_wasm_any_true_v128((i8x16)(first_ | last4_))) break;
          i_ += 4;
        }
        distance_ = (f64)(i_ * 2);
      }
    }
    if (row_[0] != common_ || row_[1] < 0x4000000000000000ull || row_[1] > 0x4040000000000000ull) break;
    last_ = row_[1];
    distance_ = fadd64(distance_, __builtin_bit_cast(f64, last_));
    ++i_;
    next_ = MEM(U64, start_ + i_ * 32, 0);
  }
  if (!i_) break;
  // The last request saves the frame. Its callbacks can see x8 from the previous empty list.
  c->x[8] = 0;
  x9 = size_;
  x23 = next_;
  x21 += i_;
  x22 += i_ * 32;
  v9 = (v128){0x7fefffffffffffffull};
  v10 = (v128)(f64x2){distance_};
  v0 = (v128){last_};
  PV(0);
} while (0);
