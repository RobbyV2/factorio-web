{
  u64 span_ = x12 - x11;
  if (x11 < x12 && !(span_ & 63u) && x12 <= ((u64)__builtin_wasm_memory_size(0) << 16)) {
    const f64 used_ = ((f64x2)v4)[0];
    const f64 limit_ = ((f64x2)v5)[0];
    while (x12 - x11 > 256u) {
      BARRIER;
      const f64x2 p0_ = (f64x2)MEM(V128, x11, 32);
      const f64x2 p1_ = (f64x2)MEM(V128, x11, 96);
      const f64x2 p2_ = (f64x2)MEM(V128, x11, 160);
      const f64x2 p3_ = (f64x2)MEM(V128, x11, 224);
      const f64 a0_ = p0_[0] - used_, r0_ = a0_ < 0 ? 0 : a0_;
      const f64 b0_ = p0_[1] - r0_, w0_ = b0_ < limit_ ? b0_ : limit_;
      const f64 a1_ = p1_[0] - used_, r1_ = a1_ < 0 ? 0 : a1_;
      const f64 b1_ = p1_[1] - r1_, w1_ = b1_ < limit_ ? b1_ : limit_;
      const f64 a2_ = p2_[0] - used_, r2_ = a2_ < 0 ? 0 : a2_;
      const f64 b2_ = p2_[1] - r2_, w2_ = b2_ < limit_ ? b2_ : limit_;
      const f64 a3_ = p3_[0] - used_, r3_ = a3_ < 0 ? 0 : a3_;
      const f64 b3_ = p3_[1] - r3_, w3_ = b3_ < limit_ ? b3_ : limit_;
      const f64 sum_ = ((f64x2)v3)[0] + w0_ + w1_ + w2_ + w3_;
      if (!(solid64(sum_) && solid64(r0_) && solid64(r1_) && solid64(r2_) && solid64(r3_))) break;
      MEM(F64, x11, 32) = r0_;
      MEM(F64, x11, 96) = r1_;
      MEM(F64, x11, 160) = r2_;
      MEM(F64, x11, 224) = r3_;
      v3 = (v128)(f64x2){sum_};
      x11 += 256u;
    }
  }
}
