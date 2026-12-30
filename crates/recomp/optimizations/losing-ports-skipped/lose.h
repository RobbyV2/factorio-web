{
  // canStation looks through a port's slots, so a port that would not win anyway is not asked.
  u64 port_ = MEM(U64, x26, 72), pad_ = MEM(U64, x26, 112), end_ = MEM(U64, x26, 120);
  i32 queue_ = MEM(U32, x26, 104) + MEM(U32, x26, 136) + MEM(U32, x26, 192);
  while (pad_ != end_) {
    queue_ -= !MEM(U64, pad_, 0);
    pad_ += 16;
  }
  u32 px_ = MEM(U32, port_, 80), py_ = MEM(U32, port_, 84), rx_ = MEM(U32, x21, 0), ry_ = MEM(U32, x21, 4), closer_ = 0;
  if ((u32)x19 != 0x7fffffffu) {
    u64 pdx_ = (i32)((u32)x19 - px_), pdy_ = (i32)((u32)x28 - py_), rdx_ = (i32)((u32)x19 - rx_), rdy_ = (i32)((u32)x28 - ry_);
    closer_ = (i64)(pdx_ * pdx_ + pdy_ * pdy_) < (i64)(rdx_ * rdx_ + rdy_ * rdy_);
  }
  f64 dx_ = (i32)(px_ - rx_) / 256.0, dy_ = (i32)(py_ - ry_) / 256.0;
  f64 score_ = __builtin_elementwise_sqrt(dx_ * dx_ + dy_ * dy_) * 0.25 + (queue_ < 0 ? 0 : queue_);
  if (x23 && !(closer_ == (u8)x24 ? score_ < ((f64x2)v9)[0] + (u32)x27 : closer_)) goto L+114;
}
