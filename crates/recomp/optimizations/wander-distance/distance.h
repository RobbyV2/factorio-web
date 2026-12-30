{
  f64x2 dx_ = (f64x2)v1 * 0x1p-8, dy_ = (f64x2)v3 * 0x1p-8;
  const f64x2 d_ = dx_ * dx_ + dy_ * dy_;
  if (d_[0] < ((f64x2)v10)[0] || d_[0] < d_[1]) goto L+6b4;
  const f64 old_ = solid64(d_[1]) ? d_[1] : 0;
  x8 = 0;
  v0 = (v128){};
  v1 = (v128)(f64x2){old_, old_};
  PX(8), PX(9), PX(10), PX(11), PX(12), PX(13), PV(0), PV(1), PV(2), PV(3);
  goto L+6cc;
}
