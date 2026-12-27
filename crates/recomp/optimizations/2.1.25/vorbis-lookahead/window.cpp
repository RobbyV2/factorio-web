#include "rt.h"

extern "C" void wrap_decode_packed_entry_number(Ctx *c, Fn *decode) {
  const u64 book = c->x[0], packet = c->x[1];
  const u32 prefix = MEM(U32, book, 72), longest = MEM(U32, book, 76), shift = MEM(U32, packet, 8);
  const u64 offset = MEM(U64, packet, 0), size = MEM(U64, packet, 32);
  if (shift > 7 || prefix > 32 - shift || longest > 32 - shift || (i64)size < 4 || offset > size - 4)
    return decode(c);

  // Both lookups start at the same bit. Packet tails need the decoder's decreasing-width search.
  const u64 data = MEM(U64, packet, 24);
  const u32 bits = MEM(U32, data, 0) >> shift;
  const u64 first = bits & MEM(U64, @mask + prefix * 8, 0);
  const u32 entry = MEM(U32, MEM(U64, book, 64) + first * 4, 0);
  u64 index;
  if (entry >> 31) {
    const u32 code = __builtin_bitreverse32(bits & MEM(U64, @mask + longest * 8, 0));
    const u64 codes = MEM(U64, book, 40), count = MEM(U64, book, 16);
    index = (entry >> 15) & 0x7fff;
    u64 end = count - (entry & 0x7fff);
    if (end > count || index >= end) return decode(c);
    while (end - index > 1) {
      const u64 half = (end - index) >> 1;
      if (MEM(U32, codes + (index + half) * 4, 0) > code) end -= half;
      else index += half;
    }
  } else {
    if (!entry) return decode(c);
    index = entry - 1;
  }
  const u32 length = MEM(U8, MEM(U64, book, 56) + index, 0);
  if (length > longest) return decode(c);
  const u32 used = shift + length;
  const u64 next = offset + (used >> 3);
  MEM(V128, c->sp - 64, 0) = (v128){c->x[29], c->x[30]};
  MEM(U64, packet, 24) = data + (used >> 3);
  MEM(U64, packet, 0) = next;
  MEM(U32, packet, 8) = used & 7;
  c->x[0] = index;
  c->x[1] = entry >> 31 ? longest : prefix;
  c->x[8] = next;
}
