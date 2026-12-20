// Random sequences of stdio calls on files in every open mode and buffer setup, including buffers of the caller's
// under and over 128 bytes; any difference from glibc shows in the transcript.
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include "rnd.h"

static unsigned long sum(const char *b, long n) {
  unsigned long h = 1469598103934665603ul;
  for (long i = 0; i < n; i++) h = (h ^ (unsigned char)b[i]) * 1099511628211ul;
  return h;
}

static char data[12000], buf[12000], ubuf[20000];

// A buffer mode and size, the caller's buffer or none; mode 3 leaves the stream as it is.
static void setup(FILE *f, const char *when) {
  unsigned mode = rnd(4), size = rnd(2) ? 1 + rnd(300) : 4096 + rnd(15000), own = rnd(2);
  if (mode < 3) {
    int r = setvbuf(f, own ? ubuf : NULL, (int[]){_IOFBF, _IOLBF, _IONBF}[mode], size);
    printf("%s setvbuf %u %u %u %d", when, mode, size, own, r);
  }
}

int main(void) {
  const char *modes[] = {"r", "r+", "w", "w+", "a", "a+"};
  for (int i = 0; i < (int)sizeof data; i++) data[i] = (char)(i % 23 == 0 ? '\n' : 'a' + i % 26);
  for (int round = 0; round < 400; round++) {
    int fd = open("f", O_CREAT | O_WRONLY | O_TRUNC, 0644);
    write(fd, data, rnd(9000));
    close(fd);
    const char *mode = modes[rnd(6)];
    int wronly = mode[0] != 'r' && mode[1] != '+';
    FILE *f = fopen("f", mode);
    printf("round %d %s ", round, mode);
    setup(f, "open");
    printf("\n");
    int last = 0;
    for (int op = 0; op < 40; op++) {
      unsigned n = rnd(5) ? rnd(300) : rnd(9000), kind = rnd(wronly ? 11 : 13);
      // C requires a flush or seek between writing and reading in either order.
      int dir = kind <= 1 || kind == 7 || kind == 8 ? 'w' : kind >= 10 && !wronly ? 'r' : kind == 2 || kind == 4;
      if (dir > 1 && last > 1 && dir != last) printf("switch %d\n", dir == 'r' ? fflush(f) : fseek(f, 0, SEEK_CUR));
      if (dir) last = dir;
      long r = 0;
      errno = 0;
      switch (kind) {
      case 0:
        r = (long)fwrite(data + rnd(100), 1, n, f);
        printf("fwrite %u %ld", n, r);
        break;
      case 1:
        r = fputc('A' + rnd(26), f);
        printf("fputc %ld", r);
        break;
      case 2: {
        static const int whence[] = {SEEK_SET, SEEK_CUR, SEEK_END};
        int w = rnd(3);
        long off = w == SEEK_SET ? (long)rnd(10000) : (long)rnd(400) - 200;
        r = fseek(f, off, whence[w]);
        printf("fseek %ld %d %ld", off, w, r);
        break;
      }
      case 3:
        r = ftell(f);
        printf("ftell %ld", r);
        break;
      case 4:
        r = fflush(f);
        printf("fflush %ld", r);
        break;
      case 5:
        printf("feof %d ferror %d", feof(f), ferror(f));
        break;
      case 6:
        clearerr(f);
        printf("clearerr");
        break;
      case 7:
        r = fputs("line\nnext", f);
        printf("fputs %ld", r);
        break;
      case 8:
        r = fprintf(f, "<%u>%.*s%c", n, (int)n, data + rnd(100), "\n-"[n % 2]);
        printf("fprintf %ld", r);
        break;
      case 9:
        setup(f, "now");
        break;
      case 10:
        if (wronly) {
          struct stat st;
          r = fstat(fileno(f), &st);
          printf("flushed %lld", (long long)st.st_size);
          break;
        }
        r = (long)fread(buf, 1, n, f);
        printf("fread %u %ld %lx", n, r, sum(buf, r));
        break;
      case 11:
        r = getc(f);
        printf("getc %ld", r);
        if (r != EOF && rnd(2)) printf(" ungetc %d", ungetc((int)r, f));
        break;
      default: {
        char *s = fgets(buf, (int)n % 200, f);
        r = s ? (long)strlen(s) : -1;
        printf("fgets %u %ld %lx", n % 200, r, s ? sum(s, r) : 0);
        break;
      }
      }
      printf(" errno %d\n", r < 0 ? errno : 0);
    }
    printf("fclose %d\n", fclose(f));
    fd = open("f", O_RDONLY);
    unsigned long h = 0;
    long total = 0, k;
    while ((k = read(fd, buf, sizeof buf)) > 0) {
      h = h * 31 + sum(buf, k);
      total += k;
    }
    close(fd);
    printf("file %ld %lx\n", total, h);
  }
  return 0;
}
