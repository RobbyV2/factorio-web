// Continue an axis-aligned query after a clear tile. The caller still
// handles the first hit, the next row and every chunk transition.
if (!x9) do {
  u32 axis_ = (u32)x26 ^ 0x80000000u, bound_ = (u32)x25 ^ 0x80000000u;
  if (!(axis_ < bound_ && (axis_ & 31) < 31) || (u32)x19 != x26 || ((u32)x24 ^ 0x80000000u) > axis_) break;

  // No load may trap or observe a delayed spill. Check guest addresses
  // before any narrowing to a Wasm32 pointer.
  u64 end_ = (u64)__builtin_wasm_memory_size(0) << 16;
  u64 ctx_ = (__UINTPTR_TYPE__)c;
  if (end_ < (1u << 21) || ctx_ > end_ - sizeof(Ctx) || c->sp != sp ||
      sp <= 64 || sp > end_ - 176 || !(sp + 176 <= ctx_ || sp - 64 >= ctx_ + sizeof(Ctx))) break;
  u64 page_ = MEM(U64, sp, 32);
#define READABLE(p, n) ((p) && (p) <= end_ - (n) && ((p) + (n) <= sp - 64 || (p) >= sp + 176) && \
                        ((p) + (n) <= ctx_ || (p) >= ctx_ + sizeof(Ctx)))
  if (!READABLE(page_, 3104) || !READABLE(x20, 32) || !READABLE(x22, 1u << 21)) break;
#undef READABLE
  u32 x_ = (u32)x19, y_ = (u32)(x19 >> 32);
  u64 tag_ = (u32)((i32)x_ >> 5) | ((u64)(u32)((i32)y_ >> 5) << 32);
  if (MEM(U64, sp, 40) != tag_ || x0 != page_ + 32 + (x_ & 31) * 96 + (y_ & 31) * 3) break;

  for (;;) {
    BARRIER;
    ++axis_;
    if (!(axis_ < bound_ && (axis_ & 31) < 31)) break;
    u64 next_ = x0 + 96, tile_ = MEM(U16, next_, 0);
    u64 record_ = x22 + (tile_ << 5);
    v128 low_ = MEM(V128, x20, 0), high_ = MEM(V128, x20, 16);
    v128 next2_ = MEM(V128, record_, 0), next3_ = MEM(V128, record_, 16);
    v128 overlap_ = (low_ & next2_) | (high_ & next3_);
    if (overlap_[0] | overlap_[1]) break;
    x0 = next_;
    x28 = tile_;
    v2 = next2_;
    v3 = next3_;
  }

  // The last lookup saves the preceding tile and restores the getter's registers and frame.
  x26 = axis_ ^ 0x80000000u;
  x8 = x19 >> 32;
  x10 = x19 = (x19 & 0xffffffff00000000ull) | x26;
  x11 = x24 | 0x100000000ull;
  v0 = v1 = (v128){};
  PX(10); PX(11); PV(0); PV(1); PV(2); PV(3);
  goto L+20c;
} while (0);
