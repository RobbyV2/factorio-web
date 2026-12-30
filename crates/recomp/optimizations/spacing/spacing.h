{
  f64 radius2_ = ((f64x2)v12)[0];
  const v128 step_ = {0x3f70000000000000ull, 0x3f70000000000000ull};
  // Fully covered chunks omit the strict radius test.
  if (x28 != x21 && ((f64x2)v11)[0] > radius2_ && radius2_ > 0 && radius2_ <= 16383 &&
      x22 == x19 - 184 && MEM(U64, MEM(U64, x19, 0), 32) == @_ZThn264_NK4Unit11getPositionEv &&
      !__builtin_reduce_or(MEM(V128, sp, 96) != step_)) {
    const u32 limit_ = TRUNC(u, 32, f64, __builtin_ceil(radius2_ * 65536.0));
    const u64 count_ = x9, force_ = x27, mask_ = x26, head_ = x21;
    f64 sum_x_ = ((f64x2)v8)[0], sum_y_ = ((f64x2)v9)[0];
    v128 last_push_ = {};
    int pushed_ = 0;
    const u64 pos_ = MEM(U64, x22, 0);
    const u32x4 center_ = (u32x4)(v128){pos_, pos_};
    const u64 slots_ = PRIMARY_CACHE(@_ZN8Steering14calcSeparationER7SurfacePK11CommandabledddR15RandomGenerator, 65536);
    u64 row_ = 0;
    u32 kept_ = 0;
    if (slots_ && head_ && (head_ | x28) <= 0xffffffffu) {
      u32 h_ = ((u32)(head_ >> 4) * 2654435769u) >> 25;
      row_ = slots_ + 512 * (u64)h_;
      for (u32 probes_ = 0; probes_ < 3 && MEM(U32, row_, 0) && MEM(U32, row_, 0) != head_; ++probes_) {
        h_ = (h_ + 1) & 127;
        row_ = slots_ + 512 * (u64)h_;
      }
      if (MEM(U32, row_, 0) == head_ && MEM(U32, row_, 8) == x28) kept_ = MEM(U32, row_, 4);
      else {
        MEM(U32, row_, 0) = head_;
        MEM(U32, row_, 4) = 0;
        MEM(U32, row_, 8) = x28;
      }
    }
    u64 j_ = 0;
    for (;;) {
      BARRIER;
      u64 n1_, n2_, n3_, next_;
      u32 hit_ = j_ < kept_;
      const u64 group_ = row_ + 4 * j_;
      if (hit_) {
        // Saved offsets were aligned, readable and below 4 GiB. Wasm memory only grows.
        n1_ = MEM(U32, group_, 16);
        n2_ = MEM(U32, group_, 20);
        n3_ = MEM(U32, group_, 24);
        next_ = MEM(U32, group_, 28);
        const u64 a_ = MEM(U64, x28, 0);
        const u64 b_ = __atomic_load_n((volatile u64 *)M(n1_), __ATOMIC_RELAXED);
        const u64 d_ = __atomic_load_n((volatile u64 *)M(n2_), __ATOMIC_RELAXED);
        const u64 e_ = __atomic_load_n((volatile u64 *)M(n3_), __ATOMIC_RELAXED);
        hit_ = !((a_ ^ n1_) | (b_ ^ n2_) | (d_ ^ n3_) | (e_ ^ next_));
        if (hit_ == 0) {
          kept_ = 0;
          MEM(U32, row_, 4) = j_;
        }
      }
      if (!hit_) {
        n1_ = MEM(U64, x28, 0);
        if (n1_ == head_) break;
        n2_ = MEM(U64, n1_, 0);
        if (n2_ == head_) break;
        n3_ = MEM(U64, n2_, 0);
        if (n3_ == head_) break;
        next_ = MEM(U64, n3_, 0);
        // Leave a last node to restore the ordinary loop's scratch registers.
        if (next_ == head_) break;
        if (row_ && j_ < 124) {
          const u64 tags_ = n1_ | n2_ | n3_;
          if (n1_ && n2_ && n3_ && !((tags_ & 7) | ((tags_ | next_) >> 32))) {
            MEM(U32, group_, 16) = n1_;
            MEM(U32, group_, 20) = n2_;
            MEM(U32, group_, 24) = n3_;
            MEM(U32, group_, 28) = next_;
            MEM(U32, row_, 4) = j_ + 4;
          } else row_ = 0;
        }
      }
      j_ += 4;
      const u64 obj0_ = MEM(U64, x28, 16), obj1_ = MEM(U64, n1_, 16), obj2_ = MEM(U64, n2_, 16), obj3_ = MEM(U64, n3_, 16);
      if (!obj0_ || !obj1_ || !obj2_ || !obj3_) break;
      const u32x4 delta01_ = center_ - (u32x4)(v128){MEM(U64, obj0_, 80), MEM(U64, obj1_, 80)};
      const u32x4 delta23_ = center_ - (u32x4)(v128){MEM(U64, obj2_, 80), MEM(U64, obj3_, 80)};
      // A saturated axis already exceeds the limit. Two -32768 squares give unsigned 2^31.
      const i16x8 xy_ = __builtin_wasm_narrow_s_i16x8_i32x4((i32x4)delta01_, (i32x4)delta23_);
      const u32x4 square_ = (u32x4)__builtin_wasm_dot_s_i32x4_i16x8(xy_, xy_);
      const i32x4 near_ = square_ < limit_;
      if (__builtin_wasm_any_true_v128((i8x16)near_)) {
        const u64 start_ = x28;
        for (u32 k_ = 0; k_ < 4; ++k_) {
          if (near_[k_]) {
            if (slots_) x28 = k_ < 2 ? (k_ ? n1_ : start_) : (k_ == 2 ? n2_ : n3_);
            const u64 obj_ = slots_ ? (k_ < 2 ? (k_ ? obj1_ : obj0_) : (k_ == 2 ? obj2_ : obj3_)) : MEM(U64, x28, 16);
            if (!obj_) goto spacing_done;
            const u64 table_ = MEM(U64, obj_, 0);
            if (MEM(U64, table_, 4536) != @_ZN4Unit6asUnitEv) goto spacing_done;
            if (MEM(U64, table_, 3016) != @_ZN4Unit13asCommandableEv) goto spacing_done;
            if (obj_ + 264 != x19) {
              // Coincident units draw from the shared random stream.
              if (!square_[k_] || MEM(U64, MEM(U64, obj_, 264), 32) != @_ZThn264_NK4Unit11getPositionEv) goto spacing_done;
              const f64 push_ = ((f64x2)v10)[0] / (square_[k_] * 0x1p-16);
              const f64 sx_ = sum_x_ + push_ * (xy_[2 * k_] * 0x1p-8);
              const f64 sy_ = sum_y_ + push_ * (xy_[2 * k_ + 1] * 0x1p-8);
              if (!solid64(push_) || !solid64(sx_) || !solid64(sy_)) goto spacing_done;
              sum_x_ = sx_;
              sum_y_ = sy_;
              last_push_ = (v128)(f64x2){push_};
              pushed_ = 1;
            }
          }
          if (!slots_) x28 = MEM(U64, x28, 0);
        }
      }
      x28 = next_;
    }
  spacing_done:
    x26 = mask_;
    x27 = force_;
    x21 = head_;
    x9 = count_;
    if (pushed_) {
      v8 = (v128)(f64x2){sum_x_};
      v9 = (v128)(f64x2){sum_y_};
      v2 = last_push_;
      PV(2);
      // The ordinary branch publishes the force count before the next call.
      PX(9);
      goto L+414;
    }
  }
}
