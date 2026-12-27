{
  // Walk the gap between coupled cars until a rail needs a choice or has more connections.
  u64 end_;
  for (;;) {
    end_ = x10 + (x12 ? 184 : 240);
    u32 slot_ = MEM(U8, end_, 48);
    if (slot_ > 2) break;
    u64 next_ = MEM(U64, end_ + slot_ * 8, 0);
    if (!next_) break;
    u64 extra_ = MEM(U64, next_, 216);
    if (extra_ != MEM(U64, next_, 208)) break;
    int first_ = MEM(U64, next_, 184) == x10;
    int other_ = (MEM(U64, next_, 192) == x10) | (MEM(U64, next_, 200) == x10);
    x12 = !(first_ | other_);
    x13 = first_ ? x13 : other_ ? x10 : extra_;
    v0 = (v128)(f64x2){fadd64(((f64x2)v0)[0], MEM(F64, x10, 376))};
    x11 = x10;
    x10 = next_;
    if (x10 == x9) goto L+32c;
    BARRIER;
  }
}
