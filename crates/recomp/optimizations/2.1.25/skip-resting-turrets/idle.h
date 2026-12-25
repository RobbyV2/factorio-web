{
  // Nobody in range: 1 for a turret whose finishUpdate would leave everything as it is. It is folded, not dying, on the list
  // of its chunk and without a target, and one step of its animation ends where it began.
  u64 turret_ = MEM(U64, x23 + (x20 << 5), 8), prototype_, attack_, category_, bonus_;
  f32 speed_, factor_ = 1.0f;
  u32 was_, is_;
  if (x0) goto L_moves;
  if (MEM(U8, turret_, 336)) goto L_moves;
  if (MEM(U8, turret_, 339)) goto L_moves;
  if (MEM(U8, turret_, 209) != 3) goto L_moves;
  if (MEM(U64, turret_, 392)) goto L_moves;
  if (MEM(U64, MEM(U64, turret_, 0), 4864) != @_ZNK6Turret13hasToBeActiveEv) goto L_moves;
  prototype_ = MEM(U64, turret_, 72);
  attack_ = MEM(U64, prototype_, 1840);
  if (attack_) {
    category_ = MEM(U64, attack_, 216);
    // the game's assertion
    if (category_ == MEM(U64, attack_, 224)) goto L_moves;
    bonus_ = MEM(U64, MEM(U64, turret_, 152), 584);
    factor_ = fcvt32(fadd64(MEM(F64, bonus_ + ((u64)MEM(U8, category_, 0) << 3), 0), 1.0));
  }
  speed_ = __builtin_bit_cast(f32, MEM(U32, prototype_ + (MEM(U8, turret_, 337) == 1 ? 9332 : 9328), 0));
  was_ = MEM(U32, turret_, 380);
  is_ = __builtin_bit_cast(u32, fminnm32(fadd32(__builtin_bit_cast(f32, was_), fmul32(speed_, factor_)), 1.0f));
  if (is_ == 0x3f800000u) is_ = 0;
  if (is_ == was_) {
    MEM(U64, x21 + (x20 << 3), 0) = 1;
    goto L+44;
  }
L_moves:;
}
