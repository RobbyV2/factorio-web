{
  // On the ground and no longer moving: Particle::update would only count these down.
  u64 begin_ = x8, end_ = x9, p_ = x8 + x27 * 56;
  while (p_ != end_) {
    u32 left_ = MEM(U16, p_, 48), wait_ = MEM(U32, p_, 44);
    if (left_ < 2 || (MEM(U64, p_, 24) & 0x7fffffff7fffffffull)) break;
    if ((MEM(U32, p_, 16) & 0x7fffffffu) >= 0x3727c5acu || (MEM(U32, p_, 20) & 0x7fffffffu) >= 0x3727c5acu) break;
    MEM(U16, p_, 48) = left_ - 1;
    MEM(U32, p_, 32) = 0;
    if (wait_) MEM(U32, p_, 44) = wait_ - 1;
    x11 = MEM(U64, p_, 8);
    PX(11);
    c->x[12] = left_ - 1;
    p_ += 56;
    x27 = x27 + 1;
    x8 = begin_;
    x9 = end_;
    x1 = x2 = x3 = 0;
    PX(1), PX(2), PX(3);
    v0 = v1 = v2 = c->v[3] = c->v[4] = (v128){};
    PV(0), PV(1), PV(2);
  }
}
