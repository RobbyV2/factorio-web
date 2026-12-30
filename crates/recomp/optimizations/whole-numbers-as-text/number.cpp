#include "rt.h"

// Lua's text of a number is "%.14g" of it, for a whole number of up to 14 digits its digits.
extern "C" void wrap_trio_sprintf(Ctx *c, Fn *game) {
  const u64 to = c->x[0], format = c->x[1];
  const f64 number = ((f64x2)c->v[0])[0];
  if (MEM(U32, format, 0) != 0x34312e25 || MEM(U16, format, 4) != 'g' || !(number > -1e14 && number < 1e14)) return game(c);
  const i64 whole = (i64)number;
  if ((f64)whole != number || (!whole && c->v[0][0])) return game(c); // -0
  u8 digits[14];
  u32 n = 0, length = 0;
  for (u64 rest = whole < 0 ? -whole : whole; rest || !n; rest /= 10) digits[n++] = '0' + rest % 10;
  if (whole < 0) MEM(U8, to + length++, 0) = '-';
  while (n) MEM(U8, to + length++, 0) = digits[--n];
  MEM(U8, to + length, 0) = 0;
  c->x[0] = length;
}
