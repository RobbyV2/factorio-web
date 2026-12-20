// Empty payloads make each swap an identity. At handoff the local left cursor
// has advanced one record beyond the value last published to the register bank.
do {
  u64 end_ = (u64)__builtin_wasm_memory_size(0) << 16, ctx_ = (__UINTPTR_TYPE__)c;
  if (end_ < sizeof(Ctx) || ctx_ > end_ - sizeof(Ctx) || c->sp != sp ||
      sp <= 48 || sp > end_ - 144 || !(sp + 144 <= ctx_ || sp - 48 >= ctx_ + sizeof(Ctx)) ||
      !x19 || x19 >= x23 || x23 - x19 < 24 || x23 >= x22 || x22 - x23 < 48 || x22 > end_ ||
      !(x22 <= sp - 48 || x19 >= sp + 144) || !(x22 <= ctx_ || x19 >= ctx_ + sizeof(Ctx))) break;
  u64 left_ = x23, right_ = x22;
  while (right_ - left_ >= 48) {
    u64 pivot_ = MEM(U16, x19, 4);
    u64 lbits_ = MEM(U64, left_, 0), lptr_ = MEM(U64, left_, 8);
    u64 rbits_ = MEM(U64, right_ - 24, 0), rptr_ = MEM(U64, right_ - 24, 8);
    if (!(CAN_ADVANCE)) break;
    left_ += 24;
    right_ -= 24;
    BARRIER;
  }
  if (left_ == x23) break;
  x0 = x23 = x27 = left_ - 24;
  x1 = x22 = right_;
  x8 = x9 = 0;
  x30 = 0x27059d4;
  fa_ = x0;
  fb_ = x1;
  add64(x0, ~x1, 1, &nzcv);
  MEM(V128, sp - 48, 8) = (v128){};
  MEM(U64, sp - 48, 24) = 0;
  MEM(V128, sp - 48, 32) = (v128){c->x[29], x30};
  PX(0); PX(1); PX(9); PX(22); PX(23); PX(27); PX(30);
  c->x[10] = c->x[11] = c->x[12] = c->x[13] = c->x[14] = c->x[15] = 0;
  x23 = left_;
  BARRIER;
} while (0);
