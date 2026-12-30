{
  u64 map_ = MEM(U64, x25, 8), surfaces_ = MEM(U64, map_, 672), index_ = MEM(U32, x25, 16);
  const u64 force_ = MEM(U64, MEM(U64, map_, 968) + ((u64)MEM(U8, x25, 208) << 3), 0);
  const u64 surface_ = index_ < (MEM(U64, map_, 680) - surfaces_) >> 3 ? MEM(U64, surfaces_ + (index_ << 3), 0) : 0;
  // the radars' first chunk as before, and registers that the calls left out would leave with any value
  x21 = MEM(U64, x19, 16);
  x1 = x2 = 0;
  PX(1), PX(2);
  const int shared_ = MEM(U8, force_, 74) == 1 && MEM(U64, force_, 2216);
  if (surface_ && !shared_) {
    const u64 tick_ = MEM(U64, MEM(U64, surface_, 208), 400);
    u64 node_ = MEM(U64, x25, 136), end_ = x25 + 120, last_ = 0;
    // part 0 is the queue, 1 the radars' chunks, 2 these again to be written
    u32 part_ = 0, i_ = 0;
    for (;;) {
      if (node_ == end_) {
        if (++part_ == 3) break;
        node_ = x21;
        end_ = x19;
      }
      // Leave the last request to the game's loop so its register results reach the caller.
      if (part_ == 1) last_ = node_;
      if (part_ == 2 && node_ == last_) {
        x21 = node_;
        break;
      }
      u64 at_ = node_ + 32;
      if (!part_) {
        const u32 size_ = MEM(U32, node_, 48), k_ = MEM(U32, node_, 52) + i_;
        at_ = MEM(U64, node_, 40) + ((u64)(k_ < size_ ? k_ : k_ - size_) << 3);
      }
      const i64 x_ = MEM(I32, at_, 0), y_ = MEM(I32, at_, 4);
      u64 grid_ = x25, chart_ = 0, chunk_ = 0;
      for (int side_ = 0; side_ < 2; ++side_) {
        const u64 rows_ = MEM(U64, grid_, 24), row_ = rows_ + ((u64)(x_ - MEM(I32, grid_, 32)) << 4);
        chart_ = chunk_;
        chunk_ = 0;
        if (rows_ && x_ >= MEM(I32, grid_, 32) && x_ < MEM(I32, grid_, 36) && MEM(U64, row_, 0) &&
            y_ >= MEM(I32, row_, 8) && y_ < MEM(I32, row_, 12))
          chunk_ = MEM(U64, MEM(U64, row_, 0) + ((u64)(y_ - MEM(I32, row_, 8)) << 3), 0);
        grid_ = surface_;
      }
      if (!chart_ || !chunk_) break;
      const u64 change_ = MEM(U64, chunk_, 5280);
      // the second test: it stays that way with the new tick, for one that also waits
      if (part_ == 2) MEM(U64, chart_, 0) = tick_;
      else if (change_ >= MEM(U64, chart_, 0) || change_ >= tick_) break;
      if (part_ || ++i_ >= MEM(U32, node_, 56)) {
        i_ = 0;
        u64 next_ = MEM(U64, node_, 24);
        if (next_) {
          while (MEM(U64, next_, 16)) next_ = MEM(U64, next_, 16);
        } else {
          next_ = MEM(U64, node_, 8);
          while (node_ == MEM(U64, next_, 24)) {
            node_ = next_;
            next_ = MEM(U64, next_, 8);
          }
          if (MEM(U64, node_, 24) == next_) next_ = node_;
        }
        node_ = next_;
      }
    }
  }
}
