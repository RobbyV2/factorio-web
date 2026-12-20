// Continue an axis-aligned query after a clear tile. The caller still
// handles the first hit, the next row and every chunk transition.
if (!x9) do {
  u32 axis_ = (u32)x26 ^ 0x80000000u, bound_ = (u32)x25 ^ 0x80000000u;
  if (!(CAN_ADVANCE) || (u32)x19 != x26 || ((u32)x24 ^ 0x80000000u) > axis_) break;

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

  u64 previous_;
  v128 last2_, last3_;
  do {
    BARRIER;
    ++axis_;
    x0 += 96;
    previous_ = x28;
    last2_ = v2;
    last3_ = v3;
    x28 = MEM(U16, x0, 0);
    u64 record_ = x22 + (x28 << 5);
    v128 low_ = MEM(V128, x20, 0), high_ = MEM(V128, x20, 16);
    v2 = MEM(V128, record_, 0);
    v3 = MEM(V128, record_, 16);
    v128 overlap_ = (low_ & v2) | (high_ & v3);
    x9 = overlap_[0] | overlap_[1];
    v0 = (v128){x9};
    v1 = (v128){overlap_[1], overlap_[0]};
  } while (!x9 && (CAN_ADVANCE));

  // Recreate the last getter's frame and the preceding clear iteration's
  // live registers, including on a nonlocal return to the original call.
  x26 = axis_ ^ 0x80000000u;
  x1 = x19 = (x19 & 0xffffffff00000000ull) | x26;
  MEM(V128, sp - 64, 16) = (v128){c->x[29], x30};
  MEM(V128, sp - 64, 32) = (v128){c->x[22], c->x[21]};
  MEM(V128, sp - 64, 48) = (v128){c->x[20], x19};
  c->x[10] = y_ & 31;
  c->x[9] = 3 * c->x[10];
  PX(0); PX(1); PX(19); PX(26);
  c->x[8] = x0 - 32;
  c->x[11] = x24 | 0x100000000ull;
  c->x[28] = previous_;
  c->v[0] = c->v[1] = (v128){};
  c->v[2] = last2_;
  c->v[3] = last3_;
} while (0);
