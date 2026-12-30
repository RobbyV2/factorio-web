do {
  // Empty payloads make each swap an identity.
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
    if (pivot_ | lbits_ | lptr_ | rbits_ | rptr_) break;
    left_ += 24;
    right_ -= 24;
    BARRIER;
  }
  if (left_ == x23) break;
  // Let the last swap leave its registers and frame in place.
  x10 = x11 = x12 = x13 = 0;
  PX(10); PX(11); PX(12); PX(13);
  c->x[14] = c->x[15] = 0;
  x23 = left_ - 24;
  x22 = right_ + 24;
  BARRIER;
} while (0);
