{
  // Stop before either the circular index or its 32-bit sum wraps.
  i64 axis_ = (i64)(i32)x11 + 64, bound_ = (i32)x2;
  if (axis_ <= bound_) {
    u32 raw_ = (u32)x14 + (u32)x21;
    u32 first_ = raw_ < x15 ? raw_ : raw_ - (u32)x15;
    u32 run_ = raw_ < x15 ? (u32)x15 - raw_ : 0u - raw_;
    // Unsigned final offsets handle the full 2^32-slot run.
    u32 stop_ = (u32)x13 - (u32)x21 - 1u;
    if (run_ - 1u < stop_) stop_ = run_ - 1u;
    u64 begin_ = x12 + ((u64)first_ << 5);
    u64 last_ = begin_ + ((u64)stop_ << 5);
    u64 p_ = begin_;
    u32 pos_ = (u32)x11, delta_, next_;
    i32 limit_ = (i32)((u32)x2 - 64u);
#define STEP BARRIER; delta_ = MEM(U32, p_, 0); next_ = pos_ + delta_; if ((i32)next_ > limit_) goto lane_done; x18 = pos_; pos_ = next_; p_ += 32;
    while (last_ - p_ >= 128) {
      STEP STEP STEP STEP
    }
#undef STEP
    for (;;) {
      BARRIER;
      delta_ = MEM(U32, p_, 0);
      next_ = pos_ + delta_;
      if ((i32)next_ > limit_ || p_ == last_) break;
      x18 = pos_;
      pos_ = next_;
      p_ += 32;
    }
  lane_done:
    x8 = pos_ + 64u - (u32)x2;
    x3 = delta_;
    x11 = pos_;
    x16 = first_ + (u32)((p_ - begin_) >> 5);
    x17 = pos_ + 64u;
    x21 = (u32)x21 + (u32)((p_ - begin_) >> 5);
    x22 = next_;
    goto L+1bc;
  }
}
