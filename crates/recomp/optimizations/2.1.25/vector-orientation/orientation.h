{
  u64 x_ = __builtin_bit_cast(u64, ((f64x2)v0)[0]), y_ = __builtin_bit_cast(u64, ((f64x2)v1)[0]);
  u64 ax_ = x_ & 0x7fffffffffffffffull, ay_ = y_ & 0x7fffffffffffffffull;
  int vertical_ = ay_ >= ax_, west_ = x_ >> 63, north_ = y_ >> 63;
  u64 major_ = vertical_ ? ay_ : ax_, minor_ = vertical_ ? ax_ : ay_;
  if (major_ && major_ < 0x7ff0000000000000ull) {
    u32 base_ = vertical_ ? (north_ ? 0 : 0x80000000u) : (west_ ? 0xc0000000u : 0x40000000u);
    u32 angle_ = minor_ ? 0x20000000u : 0;
    if (minor_ && minor_ != major_) {
      // One octant leaves only two branches of Math::atan.
      f64 slope_ = __builtin_bit_cast(f64, minor_) / __builtin_bit_cast(f64, major_);
      int reduce_ = slope_ > 0.66;
      f64 t_ = reduce_ ? (slope_ - 1) / (slope_ + 1) : slope_;
      f64 z_ = t_ * t_;
      f64x2 pq_ = {-16.157537187333652 - z_ * 0.8750608600031904,
                  (z_ + 24.858464901423062) * z_ + 165.02700983169885};
      pq_ = pq_ * z_ + (f64x2){-75.00855792314705, 432.88106049129027};
      pq_ = pq_ * z_ + (f64x2){-122.88666844901361, 485.3903996359137};
      pq_ = pq_ * z_ + (f64x2){-64.85021904942025, 194.5506571482614};
      f64 radians_ = t_ + t_ * ((z_ * pq_[0]) / pq_[1]);
      // Here the low part of pi/4 is below half an ulp of the sum, which exceeds 0.5.
      if (reduce_) radians_ += 0x1.921fb54442d18p-1;
      angle_ = TRUNC(u, 32, f64, (radians_ * 0x1.45f306dc9c883p-3) * 0x1p32);
    }
    x0 = base_ + (vertical_ ^ west_ ^ north_ ? -angle_ : angle_);
    goto orientation_done;
  }
}
