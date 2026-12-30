do {
  // The first ID starts 39 bytes before x11. In each 3-byte record the
  // first two bytes select the absorption coefficient. Skip the metadata.
  const u64 pages_ = __builtin_wasm_memory_size(0), span_ = 2974, last_ = x11 + 2935;
  if (!(CAN_READ)) break;
  // Leave the last row to the original code to reconstruct the registers.
  while (x12 > 1) {
    BARRIER;
    u64 first = x11 - 39;
    u16x8 mask = (u16x8){0};
    u16 id = MEM(U16, first, 0);
#pragma clang loop unroll(full)
    for (u32 group = 0; group < 4; ++group) {
      u64 at = first + group * 24;
      u8x16 lo = (u8x16)MEM(V128, at, 0), hi = (u8x16)MEM(V128, at, 7);
      u16x8 ids = (u16x8)__builtin_shufflevector(lo, hi,
          0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 24, 25, 27, 28, 30, 31);
      mask |= ids ^ id;
    }
    if (__builtin_wasm_any_true_v128((i8x16)mask)) break;
    u64 proto = MEM(U64, x9 + ((u64)id << 3), 0);
    u64 table = MEM(U64, proto, 7272);
    f64 value = __builtin_bit_cast(f64, MEM(U64, table + x10, 0));
    // Truncate once, then multiply the integer by 32.
    x8 += ((u64)TRUNC(s, 64, f64, value * 0x1p32)) << 5;
    x11 += 96;
    --x12;
  }
} while (0);
