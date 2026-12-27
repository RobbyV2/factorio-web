{
  u64 times_ = MEM(U64, x9, 472);
  u32 size_ = MEM(U32, times_, 8), last_ = MEM(U32, times_, 12) + (u32)x8 - 1;
  if ((u32)x8 && MEM(U64, MEM(U64, times_, 0) + (u64)(last_ < size_ ? last_ : last_ - size_) * 200, 128) >> 62 == 2) {
    x8 = 0;
    PX(9);
    goto L+1fe4;
  }
}
