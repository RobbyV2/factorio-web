do {
  if (MEM(U32, sp, 160) & 1) break;
  const u64 directions_ = @_ZZN5Chunk15updatePollutionERNS_22UpdatePollutionContextEE14neighborCoords;
  if (MEM(U64, directions_, 0) != 1ull << 32 || MEM(U64, directions_, 8) != 0xffffffff00000000ull ||
      MEM(U64, directions_, 16) != 1 || MEM(U64, directions_, 24) != 0xffffffffu) break;
  const u64 rules_ = MEM(U64, MEM(U64, x28, 208), 536);
  u64 on_ = rules_;
  while (on_ && !(MEM(U8, on_, 9) & 1)) on_ = MEM(U64, on_, 0);
  if (!on_ || !(MEM(U8, on_, 8) & 1)) break;
#define SETTING(NAME, OFFSET) \
  u64 NAME = rules_ + OFFSET; \
  while (NAME && !(MEM(U8, NAME, 16) & 1)) NAME = MEM(U64, NAME, 0); \
  if (!NAME) break;
  SETTING(aging_, 64)
  SETTING(minimum_, 40)
  SETTING(spread_, 16)
  SETTING(damage_, 136)
#undef SETTING
  const f64 rate_ = MEM(F64, aging_, 8), least_ = MEM(F64, minimum_, 8);
  const f64 ratio_ = MEM(F64, spread_, 8), hurt_ = MEM(F64, damage_, 8);
  const u64 rows_ = MEM(U64, x28, 24);
  const i64 lo_ = MEM(I32, x28, 32), hi_ = MEM(I32, x28, 36);

  // (x,y) and (x-1,y+1) share (x,y+1) and (x-1,y). No entry lives across a call.
  u64 pairs_[64 * 3], valid_ = 0;
  const u64 base_ = (u64)(__UINTPTR_TYPE__)pairs_;
  f64 aging_sum_ = ((f64x2)v8)[0], taken_sum_ = ((f64x2)v9)[0];
  f64 last_full_ = 0, last_held_ = 0;
  int trees_ = 0;
  u64 node_ = x26, last_ = 0;
  while (node_ != x25) {
    const u64 next_ = MEM(U64, node_, 0);
    const f64 before_ = MEM(F64, node_, 5272);
    if (!(before_ > 0) || MEM(U64, node_, 5168) != x28 || (MEM(U8, node_, 5288) & 1)) break;
    const f64 change_ = (f64)(i64)MEM(U64, node_, 5296) * 0x1p-32;
    const f64 extra_ = (f64)(i64)MEM(U64, node_, 5304) * 0x1p-32;
    const f64 first_ = fadd64(fmul64(change_, rate_), before_);
    const f64 aged_ = first_ < 0 ? 0 : first_;
    const f64 sum_ = fadd64(aged_, extra_);
    const f64 next_sum_ = fsub64(aging_sum_, fsub64(aged_, before_));
    const f64 full_ = sum_ < 0 ? 0 : sum_;
    const f64 rest_ = fsub64(full_, fmul64(MEM(F64, node_, 5280), rate_));
    const f64 held_ = rest_ < 0 ? 0 : rest_;
    f64 left_ = held_;
    if (held_ >= least_) {
      const i64 x_ = MEM(I32, node_, 5176), y_ = MEM(I32, node_, 5180);
      if (!rows_ || x_ <= lo_ || x_ + 1 >= hi_ || x_ < -32767 || x_ >= 32767 || y_ < -32767 || y_ >= 32767) break;
      const u32 index_ = (x_ + 29 * ((x_ + y_) >> 6)) & 63;
      u32 side_ = 0;
      for (; side_ < 2; ++side_) {
        const u32 slot_ = (index_ + side_) & 63;
        const u64 pair_ = base_ + 24 * slot_, bit_ = 1ull << slot_;
        const i64 cx_ = x_ + side_, cy_ = y_ - side_;
        const u64 key_ = ((u64)(u32)cx_ << 32) | (u32)cy_;
        if (!(valid_ & bit_) || MEM(U64, pair_, 0) != key_) {
          const u64 column_ = rows_ + 16 * (cx_ - lo_), previous_ = column_ - 16;
          const i64 start_ = MEM(I32, column_, 8), other_ = MEM(I32, previous_, 8);
          if (cy_ + 1 < start_ || cy_ + 1 >= MEM(I32, column_, 12) ||
              cy_ < other_ || cy_ >= MEM(I32, previous_, 12)) break;
          const u64 a_ = MEM(U64, column_, 0), b_ = MEM(U64, previous_, 0);
          if (!a_ || !b_) break;
          const u64 plus_ = MEM(U64, a_ + 8 * (cy_ + 1 - start_), 0);
          const u64 minus_ = MEM(U64, b_ + 8 * (cy_ - other_), 0);
          // Activation must leave both the active list and the pollution list alone.
#define READY(P) (P && MEM(U8, P, 5156) >= 50 && MEM(U64, P, 16) != P + 16 && \
                  (MEM(U64, P, 5256) == P + 5256 || MEM(U64, P, 0) != P))
          if (!READY(plus_) || !READY(minus_)) break;
#undef READY
          MEM(U64, pair_, 0) = key_;
          MEM(U64, pair_, 8) = plus_;
          MEM(U64, pair_, 16) = minus_;
          valid_ |= bit_;
        }
      }
      if (side_ != 2) break;
      const u64 a_ = base_ + 24 * index_, b_ = base_ + 24 * ((index_ + 1) & 63);
      // Each subtraction affects the next transfer, even when two chunks share the receiver.
#define SPREAD(DEST) { \
        const u64 to_ = DEST; \
        const f64 there_ = MEM(F64, to_, 5288); \
        if (!(left_ <= there_)) { \
          const f64 flow_ = fmul64(fsub64(left_, there_), ratio_); \
          MEM(F64, to_, 5288) = fadd64(there_, flow_); \
          left_ = fsub64(left_, flow_); \
        } \
      }
      SPREAD(MEM(U64, a_, 8))
      SPREAD(MEM(U64, b_, 16))
      SPREAD(MEM(U64, b_, 8))
      x19 = MEM(U64, a_, 16);
      SPREAD(x19)
#undef SPREAD
      x21 = x28;
      x24 = 32;
    }
    MEM(F64, node_, 5272) = left_;
    last_ = node_;
    last_full_ = full_;
    last_held_ = held_;
    aging_sum_ = next_sum_;
    taken_sum_ = fadd64(taken_sum_, fsub64(full_, held_));
    trees_ = MEM(U32, node_, 5332) && left_ > hurt_;
    node_ = next_;
    if (trees_) break;
  }
  x26 = node_;
  if (!last_) break;
  // The next call saves the last completed chunk and its amounts before diffusion.
  x20 = last_;
  x22 = rules_;
  v8 = (v128)(f64x2){aging_sum_};
  v9 = (v128)(f64x2){taken_sum_};
  v12 = (v128)(f64x2){last_full_};
  v13 = (v128)(f64x2){last_held_};
  if (!trees_) goto L+2d14;
  // The tree check reloads v0 and v1 on every path to the next call.
  x8 = rules_ + 136;
  x9 = MEM(U8, rules_, 152);
  x10 = damage_;
  goto L+31f0;
} while (0);
