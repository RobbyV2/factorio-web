{
  // Start fetching the next car's rails during this move. A callback can change the links before the next move.
  u64 link_ = x8 + (x26 ? 552 : 592), next_ = MEM(U64, link_, 0);
  u64 pages_ = __builtin_wasm_memory_size(0), span_ = 407, last_ = next_ + span_;
  if (CAN_READ) {
    u64 near_ = MEM(U8, link_, 24) ? next_ + 400 : next_ + 352;
    u64 rail_ = MEM(U64, near_, 0);
    (void)__atomic_load_n((volatile u8 *)M(next_ + 80), __ATOMIC_RELAXED);
    (void)__atomic_load_n((volatile u8 *)M(next_ + 384), __ATOMIC_RELAXED);
    span_ = 376;
    last_ = rail_ + span_;
    if (CAN_READ) {
      (void)__atomic_load_n((volatile u8 *)M(rail_ + 192), __ATOMIC_RELAXED);
      (void)__atomic_load_n((volatile u8 *)M(rail_ + 248), __ATOMIC_RELAXED);
      (void)__atomic_load_n((volatile u8 *)M(rail_ + 376), __ATOMIC_RELAXED);
    }
  }
}
