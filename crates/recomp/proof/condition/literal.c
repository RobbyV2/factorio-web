// CC_IF for each test it is used with, of any guard, mask, operands and condition
#define LITERAL(test, U) \
  int literal_##test(u32 mask, int fg_, U fa_, U fb_, int k) { return CC_IF(test, mask, (k & 15)); }
LITERAL(csub64, u64) LITERAL(cadd64, u64) LITERAL(cfcmp64, u64)
LITERAL(csub32, u32) LITERAL(cadd32, u32) LITERAL(cfcmp32, u32)
