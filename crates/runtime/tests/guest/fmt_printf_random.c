// Random snprintf formats mixing numbered (%2$d, %1$*3$.*4$f) and sequential conversions over one fixed argument
// list, with unknown conversions, conversions glibc reads only by number (%hf), and formats that end inside a
// conversion. Every argument up to the highest one used is used with its own type, the only case glibc defines.
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include "rnd.h"

// Argument types in call order; SMALL ints also serve as widths and precisions.
enum { SMALL, BIG, LONG, DBL, LDBL, STR };
static const int types[] = {SMALL, DBL, STR, LONG, SMALL, LDBL, DBL, BIG, STR, LONG, DBL, SMALL, LDBL};
#define N (int)(sizeof types / sizeof *types)

static char fmt[2000], *f;
static int used[N], next;

static void put(const char *s) { f += sprintf(f, "%s", s); }

static const char *pick(const char *const *s, int n) { return s[rnd(n)]; }

// An argument index for a SMALL int: numbered or, when the next sequential one is SMALL, unnumbered.
static void star(void) {
  put("*");
  if (next < N && types[next] == SMALL && rnd(2)) {
    used[next++] = 1;
    return;
  }
  int k;
  do k = rnd(N); while (types[k] != SMALL);
  used[k] = 1;
  f += sprintf(f, "%d$", k + 1);
}

// Argument k, -1 for the next one in order (taken after any unnumbered * of the conversion, as glibc does), or -2 for
// an unknown conversion.
static void conv(int k) {
  put("%");
  if (k >= 0) f += sprintf(f, "%d$", k + 1);
  for (int i = rnd(4); i > 0; i--) put(pick((const char *[]){"-", "+", " ", "#", "0", "'"}, 6));
  switch (rnd(4)) {
  case 0: break;
  case 1: star(); break;
  default: f += sprintf(f, "%u", rnd(30)); break;
  }
  switch (rnd(4)) {
  case 0: break;
  case 1: put("."); star(); break;
  default: f += sprintf(f, ".%u", rnd(3) ? rnd(20) : rnd(70)); break;
  }
  if (k == -1) k = next < N ? next++ : -2;
  if (k == -2) {
    put(pick((const char *[]){"y", "k", "v", "%", "m", "hhy", "lk"}, 7));
    return;
  }
  used[k] = 1;
  switch (types[k]) {
  case SMALL:
  case BIG:
    put(pick((const char *[]){"", "h", "hh", "w8", "w16", "w32", "wf8"}, 7));
    put(pick((const char *[]){"d", "i", "u", "x", "X", "o", "b", "c"}, 8));
    break;
  case LONG:
    put(pick((const char *[]){"l", "ll", "z", "j", "t", "w64", "wf16", "wf64"}, 8));
    put(pick((const char *[]){"d", "i", "u", "x", "X", "o", "B"}, 7));
    break;
  case DBL:
    put(pick((const char *[]){"", "", "l", "h"}, 4));
    put(pick((const char *[]){"f", "F", "e", "E", "g", "G", "a", "A"}, 8));
    break;
  case LDBL: put(pick((const char *[]){"Lf", "Le", "Lg", "La", "LE", "LG", "LA", "llf"}, 8)); break;
  case STR: put(rnd(4) ? "s" : "hs"); break;
  }
}

static double dbl(void) {
  static const double special[] = {0.0, -0.0, 0.5, 2.5, 1e-5, 9.9999995, 1e300, 5e-324, 1.0 / 0.0, -1.0 / 0.0, 0.1};
  unsigned long bits = seed;
  rnd(1);
  double d;
  memcpy(&d, &bits, 8);
  switch (rnd(3)) {
  case 0: return d;
  case 1: return special[rnd(sizeof special / sizeof *special)];
  default: return (double)rnd(2000000) / (double)(1 + rnd(1024));
  }
}

int main(void) {
  static char out[1000];
  static const unsigned sizes[] = {0, 1, 7, 60, 1000};
  const char *strs[] = {"text", "", "a longer string of words", NULL};
  for (int round = 0; round < 10000; round++) {
    memset(used, 0, sizeof used);
    f = fmt;
    next = 0;
    for (int i = 1 + rnd(6); i > 0; i--) {
      if (rnd(2)) put(pick((const char *[]){"|", " x ", "", "=="}, 4));
      conv(rnd(10) == 0 ? -2 : rnd(2) ? (int)rnd(N) : -1);
    }
    // a filler conversion's own * can use a higher argument still
    for (int k = 0; k < N; k++)
      for (int j = k + 1; !used[k] && j < N; j++)
        if (used[j]) conv(k);
    if (rnd(8) == 0) put(pick((const char *[]){"%", "%5", "%-", "%.", "%l"}, 5));
    int i[4] = {(int)rnd(81) - 40, (int)rnd(81) - 40, (int)(seed >> 3), (int)rnd(81) - 40};
    long l[2] = {(long)seed, (long)rnd(100000) - 50000};
    rnd(1);
    double d[3] = {dbl(), dbl(), dbl()};
    long double q[2] = {dbl(), dbl()};
    q[1] *= dbl();
    const char *s[2] = {strs[rnd(4)], strs[rnd(4)]};
    unsigned size = sizes[rnd(5)];
    errno = 2;
    int n = snprintf(out, size, fmt, i[0], d[0], s[0], l[0], i[1], q[0], d[1], i[2], s[1], l[1], d[2], i[3], q[1]);
    printf("%d [%s] %d %d [", round, fmt, n, n < 0 ? errno : 0);
    fwrite(out, 1, n < 0 || !size ? 0 : (unsigned)n < size ? (unsigned)n : size - 1, stdout);
    printf("]\n");
  }
}
