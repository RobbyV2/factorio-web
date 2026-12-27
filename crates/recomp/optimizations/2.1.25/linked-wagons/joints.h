{
  // The second joint follows by the distance the first actually covered.
  f64 distance_ = ((f64x2)v0)[0];
  const f64 front_ = MEM(F64, x0, 48), back_ = MEM(F64, x0, 96);
  if (distance_ > 0.0 && (x1 ? distance_ < back_ && distance_ < front_ :
      distance_ < MEM(F64, MEM(U64, x0, 16), 376) - front_ &&
      distance_ < MEM(F64, MEM(U64, x0, 64), 376) - back_)) {
    if (x1) {
      MEM(F64, x0, 96) = fsub64(back_, distance_);
      MEM(F64, x0, 48) = fsub64(front_, distance_);
    } else {
      MEM(F64, x0, 48) = fadd64(front_, distance_);
      MEM(F64, x0, 96) = fadd64(back_, distance_);
      v2 = (v128)(f64x2){back_};
    }
    v0 = (v128)(f64x2){distance_};
    x3 = x27;
    x4 = sp + 28;
    x9 = G0 & ~4095ull;
    x10 = MEM(U64, x0, 0) + 552;
    x11 = 56;
    x12 = 8;
    MEM(U32, sp, 28) = 1;
    PX(3), PX(4), PX(9), PX(10), PX(11), PX(12), PX(13), PX(15), PX(16), PX(17), PV(2), PV(3), PV(4);
    goto joints_moved;
  }
}
