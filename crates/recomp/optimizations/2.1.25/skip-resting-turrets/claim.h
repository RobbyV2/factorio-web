{
  // In large queues the atomic counter counts groups of eight.
  u64 first_ = x20 << 3;
  if (x22 >= 128) {
    if (first_ >= x22) goto L+74;
    x20 = first_;
    x8 = x23 + (x20 << 5);
    goto member;
  }
}
