{
  u32 op_ = x26 & 63;
  if (MEM(U32, x1, 8) == 0x45) {
    u64 table_ = MEM(U64, x1, 0), slot_ = 0, lookup_ = table_;
    u64 key_arg_ = x2, value_arg_ = x3, scratch_ = 0x45;
    u32 type_ = MEM(U32, key_arg_, 8), bucket_ = ~0u;
    u32 mask_ = (1u << (MEM(U8, table_, 19) & 31)) - 1;
    if (type_ == 0x44) {
      scratch_ = MEM(U64, x2, 0);
      bucket_ = MEM(U32, scratch_, 20) & mask_;
    } else if (type_ == 3) {
      f64 n_ = MEM(F64, x2, 0);
      i32 index_ = TRUNC(s, 32, f64, n_);
      if (index_ > 0 && n_ == index_) {
        lookup_ = index_;
        if (index_ > 1024) {
          // Larger indices are hashed using the fraction and exponent from frexp.
          u64 bits_ = MEM(U64, x2, 0);
          f64 fraction_ = __builtin_bit_cast(f64, (bits_ & 0xfffffffffffffull) | 0x3fe0000000000000ull);
          u32 hash_ = (u32)(fraction_ * 2147482623.0) + (u32)(bits_ >> 52) - 1022;
          scratch_ = hash_ / (mask_ | 1);
          bucket_ = hash_ % (mask_ | 1);
        } else if (index_ <= MEM(I32, table_, 64)) {
          slot_ = MEM(U64, table_, 32) + 16 * (index_ - 1);
        }
      }
    }
    if (bucket_ != ~0u) {
      u64 key_ = MEM(U64, x2, 0), node_ = MEM(U64, table_, 40) + 56ull * bucket_;
      if (MEM(U32, node_, 24) == type_ && MEM(U64, node_, 16) == key_) {
        slot_ = node_;
      } else {
        node_ = MEM(U64, node_, 32);
        if (node_ && MEM(U32, node_, 24) == type_ && MEM(U64, node_, 16) == key_) slot_ = node_;
      }
    }
    // Even a read of a nil hash entry changes iteration order.
    if (slot_ && MEM(U32, slot_, 8)) {
      // SETTABUP or SETTABLE
      u32 write_ = op_ == 8 || op_ == 10;
      u64 from_ = write_ ? value_arg_ : slot_, to_ = write_ ? slot_ : value_arg_;
      u32 tag_ = MEM(U32, from_, 8);
      // Leave possible collector barriers to luaV_settable.
      if (!write_ || !(tag_ & 64) || !(MEM(U8, table_, 17) & 4)) {
        MEM(U64, to_, 0) = MEM(U64, from_, 0);
        if (write_) MEM(U8, table_, 18) = 0;
        MEM(U32, to_, 8) = tag_;
        // luaH_get leaves the slot and table or integer index in x0 and x1.
        x0 = slot_;
        x1 = lookup_;
        x2 = key_arg_;
        x3 = value_arg_;
        x10 = scratch_;
        PX(0), PX(1), PX(2), PX(3), PX(10);
        x21 = MEM(U64, x28, 48);
        goto L+174;
      }
    }
  }
}
