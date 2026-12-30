{
  u64 turret_ = x0, table_ = MEM(U64, turret_, 0);
  u64 prototype_, attack_, category_, bonus_, end_ = x20 + 1;
  f32 speed_, factor_ = 1.0f;
  u32 was_, is_;
  if (MEM(U8, turret_, 336)) goto search;
  if (MEM(U8, turret_, 339)) goto search;
  if (MEM(U8, turret_, 209) != 3) goto search;
  if (MEM(U64, turret_, 392)) goto search;
  if (MEM(U64, table_, 4864) != @_ZNK6Turret13hasToBeActiveEv) goto search;
  prototype_ = MEM(U64, turret_, 72);
  attack_ = MEM(U64, prototype_, 1840);
  if (attack_) {
    category_ = MEM(U64, attack_, 216);
    // the game's assertion
    if (category_ == MEM(U64, attack_, 224)) goto search;
    if (!MEM(U64, turret_, 152)) goto search;
    bonus_ = MEM(U64, MEM(U64, turret_, 152), 584);
    factor_ = fcvt32(fadd64(MEM(F64, bonus_ + ((u64)MEM(U8, category_, 0) << 3), 0), 1.0));
  }
  speed_ = __builtin_bit_cast(f32, MEM(U32, prototype_ + (MEM(U8, turret_, 337) == 1 ? 9332 : 9328), 0));
  was_ = MEM(U32, turret_, 380);
  is_ = __builtin_bit_cast(u32, fminnm32(fadd32(__builtin_bit_cast(f32, was_), fmul32(speed_, factor_)), 1.0f));
  if (is_ == 0x3f800000u) is_ = 0;
  if (is_ != was_) goto search;

  if (MEM(U64, table_, 4824) == @_ZNK6Turret16getRangeModifierEv &&
      MEM(U64, table_, 536) == @_ZNK15EntityWithOwner10getForceIDEv) {
    // The same animation step and range. Ammo-dependent ranges take the ordinary search.
    u64 surface_ = MEM(U64, turret_, 112), force_ = MEM(U64, turret_, 152);
    u32 kind_ = MEM(U16, turret_, 144), state_ = MEM(U16, turret_, 336);
    i64 left_ = MEM(I32, turret_, 80), right_ = left_, top_ = MEM(I32, turret_, 84), bottom_ = top_;
    while (end_ < x22 && (end_ & 7)) {
      u64 other_ = MEM(U64, x23 + (end_ << 5), 8);
      if (!other_ || MEM(U64, x21 + (end_ << 3), 0) || MEM(U64, other_, 0) != table_ || MEM(U64, other_, 72) != prototype_ ||
          MEM(U64, other_, 112) != surface_ || MEM(U16, other_, 144) != kind_ || MEM(U64, other_, 152) != force_ ||
          MEM(U8, other_, 209) != 3 || MEM(U16, other_, 336) != state_ || MEM(U8, other_, 339) ||
          MEM(U32, other_, 380) != was_ || MEM(U64, other_, 392)) break;
      i64 x_ = MEM(I32, other_, 80), y_ = MEM(I32, other_, 84);
      if (x_ < right_ - 8192 || x_ > left_ + 8192 || y_ < bottom_ - 8192 || y_ > top_ + 8192) break;
      if (x_ < left_) left_ = x_;
      if (x_ > right_) right_ = x_;
      if (y_ < top_) top_ = y_;
      if (y_ > bottom_) bottom_ = y_;
      end_ += 1;
    }
    u64 map_ = MEM(U64, surface_, 208), forces_ = MEM(U64, map_, 968), id_ = kind_ & 255;
    if (!id_ || id_ > 64 || id_ == 3 || id_ >= (MEM(U64, map_, 976) - forces_) >> 3 ||
        !force_ || MEM(U64, forces_ + (id_ << 3), 0) != force_ || MEM(U8, force_, 32) != id_) goto search;
    u64 hostile_ = MEM(U64, map_, 1008) & ~(MEM(U64, force_, 2208) | MEM(U64, force_, 2216) | (1ull << (id_ - 1)) | 4);
    u64 qualities_ = MEM(U64, @_ZN13PrototypeListI16QualityPrototypeE16indexToPrototypeE, 0);
    f64 range_ = fmul64(MEM(F64, prototype_, 9456), MEM(F64, MEM(U64, qualities_ + ((u64)(kind_ >> 8) << 3), 0), 1016));
    // Keep both the game's 32-bit differences and the sum of their squares in range.
    const i64 limit_ = 1ll << 29;
    if (!(range_ >= 0 && range_ <= 64) || left_ < -limit_ || top_ < -limit_ ||
        right_ > limit_ || bottom_ > limit_) goto search;
    i64 reach_ = TRUNC(s, 32, f64, range_ * 256);
    f64 square_ = fmul64(range_, range_);
    // The distance between boxes bounds every member's distance to that enemy from below.
    u64 columns_ = MEM(U64, surface_, 24);
    i64 first_ = MEM(I32, surface_, 32), last_ = MEM(I32, surface_, 36);
    i64 i_ = (left_ - reach_) >> 13;
    if (i_ < first_) i_ = first_;
    while (columns_ && i_ < last_ && i_ <= (right_ + reach_) >> 13) {
      u64 column_ = columns_ + ((u64)(i_ - first_) << 4), rows_ = MEM(U64, column_, 0);
      i64 from_ = MEM(I32, column_, 8), to_ = MEM(I32, column_, 12);
      i64 j_ = (top_ - reach_) >> 13;
      if (j_ < from_) j_ = from_;
      while (rows_ && j_ < to_ && j_ <= (bottom_ + reach_) >> 13) {
        u64 chunk_ = MEM(U64, rows_ + ((u64)(j_ - from_) << 3), 0);
        u64 lists_ = chunk_ ? MEM(U64, chunk_, 5376) : 0;
        u64 count_ = lists_ ? (MEM(U64, chunk_, 5384) - lists_) >> 4 : 0;
        u64 mask_ = hostile_;
        while (mask_) {
          u64 k_ = clz64(__builtin_bitreverse64(mask_)), head_ = lists_ + (k_ << 4);
          if (k_ >= count_) break;
          u64 node_ = MEM(U64, head_, 0);
          while (node_ != head_) {
            u64 e_ = MEM(U64, node_, 16);
            i64 x0_ = MEM(I32, e_, 88), y0_ = MEM(I32, e_, 92), x1_ = MEM(I32, e_, 96), y1_ = MEM(I32, e_, 100);
            // A spawner can insert an evolution record before the distance test.
            if (MEM(U32, e_, 140) & 0x7fffffffu) {
              u64 methods_ = MEM(U64, e_, 0);
              if (MEM(U64, methods_, 4616) != @_ZNK16EntityWithHealth12getMaxHealthEv ||
                  MEM(U64, methods_, 1832) != @_ZNK15EntityWithOwner10getQualityEv ||
                  MEM(U64, MEM(U64, MEM(U64, e_, 72), 0), 544) != @_ZNK24EntityWithOwnerPrototype10hasQualityEv) goto search;
            }
            if (MEM(U16, e_, 104) || x0_ > x1_ || y0_ > y1_ || x0_ < -limit_ ||
                y0_ < -limit_ || x1_ > limit_ || y1_ > limit_) goto search;
            i64 dx_ = x0_ > right_ ? x0_ - right_ : x1_ < left_ ? left_ - x1_ : 0;
            i64 dy_ = y0_ > bottom_ ? y0_ - bottom_ : y1_ < top_ ? top_ - y1_ : 0;
            if ((f64)(dx_ * dx_ + dy_ * dy_) / 65536.0 <= square_) {
              u64 member_ = x20;
              while (member_ < end_) {
                u64 t_ = MEM(U64, x23 + (member_ << 5), 8);
                i64 x_ = MEM(I32, t_, 80), y_ = MEM(I32, t_, 84);
                i64 a_ = x0_ > x_ ? x0_ - x_ : x1_ < x_ ? x_ - x1_ : 0;
                i64 b_ = y0_ > y_ ? y0_ - y_ : y1_ < y_ ? y_ - y1_ : 0;
                if ((f64)(a_ * a_ + b_ * b_) / 65536.0 <= square_) {
                  if (member_ == x20) goto search;
                  end_ = member_;
                  break;
                }
                member_ += 1;
              }
            }
            node_ = MEM(U64, node_, 0);
          }
          mask_ &= mask_ - 1;
        }
        j_ += 1;
      }
      i_ += 1;
    }
    // Only the claim's first mark can encode a run.
    if (!(x20 & 7)) {
      MEM(U64, x21 + (x20 << 3), 0) = end_ - x20;
    } else {
      u64 mark_ = x20;
      while (mark_ < end_) {
        MEM(U64, x21 + (mark_ << 3), 0) = 1;
        mark_ += 1;
      }
    }
    x20 = end_ - 1;
    x8 = x23 + (x20 << 5);
    PX(8);
    goto L+44;
  }
  goto search;
}
