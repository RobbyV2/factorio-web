// With no ID or owner the helper restores even the unused metadata.
// Its last frame saves the byte count from before the decrement.
do {
  u64 end_ = (u64)__builtin_wasm_memory_size(0) << 16, ctx_ = (__UINTPTR_TYPE__)c;
  if (end_ < sizeof(Ctx) || ctx_ > end_ - sizeof(Ctx) || c->sp != sp ||
      sp <= 64 || sp > end_ - 144 || !(sp + 144 <= ctx_ || sp - 64 >= ctx_ + sizeof(Ctx)) ||
      !x22 || x20 < 24 || x20 > end_ || x22 > end_ - x20 ||
      !(x22 + x20 <= sp - 64 || x22 >= sp + 144) ||
      !(x22 + x20 <= ctx_ || x22 >= ctx_ + sizeof(Ctx))) break;
  u64 p_ = x22, bytes_ = x20;
  while (bytes_ >= 24) {
    u64 id_ = MEM(U16, p_, 4), owner_ = MEM(U64, p_, 8);
    if (!(CAN_ADVANCE)) break;
    p_ += 24;
    bytes_ -= 24;
    BARRIER;
  }
  if (p_ == x22) break;
  x0 = p_ - 24;
  x20 = bytes_;
  x22 = p_;
  x30 = 0x27051c4;
  fa_ = bytes_ + 24;
  fb_ = 24;
  add64(fa_, ~(u64)24, 1, &nzcv);
  MEM(V128, sp - 64, 8) = (v128){};
  MEM(U64, sp - 64, 24) = 0;
  MEM(V128, sp - 64, 32) = (v128){c->x[29], x30};
  MEM(V128, sp - 64, 48) = (v128){fa_, c->x[19]};
  c->x[0] = c->x[9] = c->x[10] = c->x[11] = 0;
  c->x[20] = bytes_ ? fa_ : 0;
  PX(22); PX(30);
  if (!bytes_) goto L_17051e0;
  BARRIER;
} while (0);
