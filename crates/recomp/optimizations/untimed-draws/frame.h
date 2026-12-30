{
  u32 size_ = MEM(U32, x19, 8), count_ = MEM(U32, x19, 16), last_ = MEM(U32, x19, 12) + count_ - 1;
  u32 marked_ = MEM(U64, x19, 152) >> 62 == 2;
  if (marked_ || (count_ && MEM(U64, MEM(U64, x19, 0) + (u64)(last_ < size_ ? last_ : last_ - size_) * 200, 128) >> 62 == 2)) {
    if (marked_) {
      MEM(U64, x19, 952) = 0;
    } else {
      MEM(U32, x19, 12) = 0;
      MEM(U32, x19, 16) = 0;
      count_ = 0;
    }
    x8 = count_;
    x9 = MEM(U32, x19, 20);
    goto frame_counted;
  }
}
