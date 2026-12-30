{
  u64 next_ = x20 + 1;
  if (x22 >= 128 && next_ < x22 && (next_ & 7)) {
    PX(1);
    // Reproduce the skipped fetch-add's register outputs for this index.
    u64 lse_ = MEM(U8, @__aarch64_have_lse_atomics, 0);
    c->x[16] = lse_ ? lse_ : 1;
    if (!lse_) {
      c->x[15] = 0;
      c->x[17] = next_ + 1;
    }
    x20 = next_;
    x8 = x23 + (x20 << 5);
    goto member;
  }
}
