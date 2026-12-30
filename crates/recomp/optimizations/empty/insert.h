do {
  // With no ID or owner the helper restores even the unused metadata.
  u64 end_ = (u64)__builtin_wasm_memory_size(0) << 16, ctx_ = (__UINTPTR_TYPE__)c;
  if (end_ < sizeof(Ctx) || ctx_ > end_ - sizeof(Ctx) || c->sp != sp ||
      sp <= 64 || sp > end_ - 144 || !(sp + 144 <= ctx_ || sp - 64 >= ctx_ + sizeof(Ctx)) ||
      !x22 || x20 < 24 || x20 > end_ || x22 > end_ - x20 ||
      !(x22 + x20 <= sp - 64 || x22 >= sp + 144) ||
      !(x22 + x20 <= ctx_ || x22 >= ctx_ + sizeof(Ctx))) break;
  u64 p_ = x22, bytes_ = x20;
  while (bytes_ >= 24) {
    u64 id_ = MEM(U16, p_, 4), owner_ = MEM(U64, p_, 8);
    if (id_ | owner_) break;
    p_ += 24;
    bytes_ -= 24;
    BARRIER;
  }
  if (p_ == x22) break;
  // The last call sets the registers and leaves its own frame on the stack.
  x10 = x11 = 0;
  PX(10); PX(11);
  x20 = bytes_ + 24;
  x22 = p_ - 24;
  BARRIER;
} while (0);
