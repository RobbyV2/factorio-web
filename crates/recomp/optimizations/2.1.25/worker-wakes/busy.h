{
  u64 busy_ = MEM(U64, x19, 48) - MEM(U64, x19, 40);
  if (busy_) goto others_busy;
}
