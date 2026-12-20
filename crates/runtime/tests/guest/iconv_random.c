// Random iconv conversions between the encodings the runtime knows, with //TRANSLIT and //IGNORE, invalid, cut and
// mislabelled input, converted call by call into output buffers of random sizes. Input to a //TRANSLIT conversion
// avoids the characters glibc's locale tables transliterate (é to e, € to EUR, U+FEFF to nothing), which the runtime
// turns into '?' like every other character the target lacks.
#include <errno.h>
#include <iconv.h>
#include <stdio.h>
#include <string.h>
#include "rnd.h"

// glibc converts WCHAR_T, its internal form, in one step instead of two, which ends some conversions differently.
static const char *names[] = {"UTF-8",    "UTF-16",   "UTF-16LE", "UTF-16BE", "UCS-2", "UCS-2BE",
                              "UTF-32",   "UTF-32LE", "UTF-32BE", "UCS-4",    "UCS-4LE", "ASCII"};
#define NAMES (unsigned)(sizeof names / sizeof *names)

// Code points from blocks with no transliteration in glibc's C and C.UTF-8 locales, and from blocks with some.
static unsigned code(int translit) {
  static const unsigned plain[][2] = {{0x20, 0x7f}, {0x4e00, 0xa000}, {0xac00, 0xd7a4}, {0x1f600, 0x1f650}};
  static const unsigned other[][2] = {{0, 0x20}, {0x80, 0x800}, {0xd7f0, 0xe100}, {0xfff0, 0x10010}, {0x1d400, 0x1d800},
                                      {0x10fff0, 0x110000}};
  const unsigned(*r)[2] = translit || rnd(2) ? plain : other;
  unsigned i = rnd(translit || r == plain ? 4 : 6);
  return r[i][0] + rnd(r[i][1] - r[i][0]);
}

static unsigned char in[4096], out[4096];

// Appends c in UTF-8 (fmt 0), UTF-16 (1) or UTF-32 (2), big-endian when be.
static unsigned put(unsigned n, unsigned c, int fmt, int be) {
  unsigned char *p = in + n;
  switch (fmt) {
  case 0:
    if (c < 0x80) return p[0] = c, n + 1;
    if (c < 0x800) return p[0] = 0xc0 | c >> 6, p[1] = 0x80 | (c & 63), n + 2;
    if (c < 0x10000) return p[0] = 0xe0 | c >> 12, p[1] = 0x80 | (c >> 6 & 63), p[2] = 0x80 | (c & 63), n + 3;
    p[0] = 0xf0 | c >> 18, p[1] = 0x80 | (c >> 12 & 63), p[2] = 0x80 | (c >> 6 & 63), p[3] = 0x80 | (c & 63);
    return n + 4;
  case 1:
    if (c >= 0x10000) {
      n = put(n, 0xd800 + ((c - 0x10000) >> 10), 1, be);
      return put(n, 0xdc00 + (c & 0x3ff), 1, be);
    }
    p[!be] = c >> 8, p[be] = c & 0xff;
    return n + 2;
  default:
    for (int i = 0; i < 4; i++) p[be ? i : 3 - i] = c >> (24 - 8 * i);
    return n + 4;
  }
}

static void show(const char *what, size_t r, int e, unsigned used, const unsigned char *o, unsigned made) {
  printf(" %s %ld %d %u [", what, (long)r, r == (size_t)-1 ? e : 0, used);
  for (unsigned i = 0; i < made; i++) printf("%02x", o[i]);
  printf("]");
}

int main(void) {
  static const char *flags[] = {"", "//TRANSLIT", "//IGNORE", "//TRANSLIT//IGNORE"};
  for (int round = 0; round < 10000; round++) {
    const char *from = names[rnd(NAMES)], *to = names[rnd(NAMES)];
    // glibc's transliteration into UTF-16 or UTF-32 with a byte-order mark can report input it wrote out as unread
    const char *flag = flags[!strcmp(to, "UTF-16") || !strcmp(to, "UTF-32") ? 2 * rnd(2) : rnd(4)];
    char target[40];
    snprintf(target, sizeof target, "%s%s", to, flag);
    int translit = strstr(flag, "TRANSLIT") != NULL;
    int fmt = strstr(from, "8") || !strcmp(from, "ASCII") ? 0 : strstr(from, "16") || strstr(from, "2") ? 1 : 2;
    // glibc reads UCS-4 big-endian and the other names without an order little-endian; transliterated input keeps
    // to that, so that no character from the tables turns up
    int be = translit ? strstr(from, "BE") || !strcmp(from, "UCS-4") : strstr(from, "BE") || (!strstr(from, "LE") && rnd(2));
    if (!translit && rnd(8) == 0) fmt = rnd(3), be = rnd(2);
    unsigned n = 0;
    if (fmt && !translit && rnd(4) == 0) n = put(n, 0xfeff, fmt, rnd(2));
    for (int k = rnd(12); k > 0; k--)
      n = put(n, rnd(20) ? code(translit) : translit || rnd(2) ? 0xd800 + rnd(0x800) : seed, fmt, be);
    if (!translit && rnd(6) == 0) in[rnd(n + 1)] = rnd(256), n += n == 0;
    if (rnd(6) == 0 && n) n -= 1 + rnd(n < 3 ? n : 3);
    printf("%d %s -> %s %u", round, from, target, n);
    iconv_t cd = iconv_open(target, from);
    if (cd == (iconv_t)-1) {
      printf(" open %d\n", errno);
      continue;
    }
    char *ip = (char *)in;
    size_t il = n;
    for (int call = 0; call < 6 && il; call++) {
      static const unsigned sizes[] = {0, 1, 2, 3, 5, 8, 4096};
      size_t room = sizes[rnd(7)], ol = room;
      char *op = (char *)out;
      errno = 0;
      size_t was = il, r = iconv(cd, &ip, &il, &op, &ol);
      show("call", r, errno, (unsigned)(was - il), out, (unsigned)(room - ol));
      if (r != (size_t)-1 || errno != E2BIG) break;
    }
    char *op = (char *)out;
    size_t ol = 16, r = iconv(cd, NULL, NULL, &op, &ol);
    show("flush", r, errno, 0, out, (unsigned)(16 - ol));
    iconv(cd, NULL, NULL, NULL, NULL);
    static char ok[] = "ok";
    ip = ok, il = 2, op = (char *)out, ol = sizeof out;
    r = iconv(cd, &ip, &il, &op, &ol);
    show("again", r, errno, (unsigned)(2 - il), out, (unsigned)(sizeof out - ol));
    printf(" close %d\n", iconv_close(cd));
  }
}
