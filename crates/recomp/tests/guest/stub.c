#include "stub.h"

int stub_counter;
int stub_add3(int a, int b, int c) { return a + b + c; }
long stub_sum10(long a, long b, long c, long d, long e, long f, long g, long h, long i, long j) {
  long v[] = {a, b, c, d, e, f, g, h};
  unsigned long s = (unsigned long)i * 3 + (unsigned long)j * 5;
  for (int k = 0; k < 8; k++) s = s * 31 + (unsigned long)v[k];
  return (long)s;
}
double stub_scale(double x, int k) {
  for (; k > 0; k--) x = x * 1.5 + 0.25;
  return x;
}
int stub_apply(int (*f)(int), int x) { return f(x) + 1; }
void stub_bump(void) { stub_counter += 7; }
