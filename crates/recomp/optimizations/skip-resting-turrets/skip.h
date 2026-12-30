{
  u64 first_ = x21 & ~7ull;
  if (x8 && x8 <= 8) goto L+50;
  if (!x8 && x21 != first_) {
    u64 marks_ = MEM(U64, x19, 40);
    u64 length_ = MEM(U64, marks_ + (first_ << 3), 0);
    if (length_ <= 8 && x21 - first_ < length_) goto L+50;
  }
}
