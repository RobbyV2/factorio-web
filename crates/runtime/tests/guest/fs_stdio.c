#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include <wchar.h>

int __isoc23_fscanf(FILE *f, const char *fmt, ...);

static void show(const char *path) {
  char b[64];
  int fd = open(path, O_RDONLY);
  ssize_t n = read(fd, b, sizeof b - 1);
  close(fd);
  b[n < 0 ? 0 : n] = 0;
  printf("%s [%s]\n", path, b);
}

static void put(const char *path, const char *s) {
  FILE *f = fopen(path, "w");
  fputs(s, f);
  fclose(f);
}

// Raw writes to the stream's fd land before whatever the stream still holds.
static void buffering(void) {
  const int modes[] = {_IOFBF, _IOLBF, _IONBF};
  for (int i = 0; i < 3; i++) {
    FILE *f = fopen("modes", "w");
    printf("setvbuf %d\n", setvbuf(f, NULL, modes[i], 0));
    fputs("a\nb", f);
    write(fileno(f), "R", 1);
    fputc('c', f);
    write(fileno(f), "S", 1);
    fclose(f);
    show("modes");
  }
  FILE *f = fopen("modes", "w");
  setbuf(f, NULL);
  putc('x', f);
  write(fileno(f), "R", 1);
  fclose(f);
  show("modes");
  errno = 0;
  int bad = setvbuf(stdin, NULL, 7, 0);
  printf("setvbuf bad %d errno %d\n", bad, errno);

  char big[5000];
  memset(big, 'b', sizeof big);
  f = fopen("big", "w");
  fwrite(big, 1, 100, f);
  write(fileno(f), "R", 1);
  printf("fwrite %zu\n", fwrite(big, 50, 100, f));
  write(fileno(f), "S", 1);
  fclose(f);
  int fd = open("big", O_RDONLY);
  char all[6000];
  ssize_t n = read(fd, all, sizeof all);
  close(fd);
  printf("big %zd R@%td S@%td\n", n, (char *)memchr(all, 'R', n) - all, (char *)memchr(all, 'S', n) - all);

  FILE *a = fopen("one", "w"), *b = fopen("two", "w");
  fputs("1", a);
  fputs("2", b);
  show("one");
  printf("fflush all %d\n", fflush(NULL));
  show("one");
  show("two");
  fclose(a);
  fclose(b);
}

// Size of a file and where the raw write marked R landed among the stream's output
static void marked(const char *path) {
  static char b[20000];
  int fd = open(path, O_RDONLY);
  ssize_t n = read(fd, b, sizeof b);
  close(fd);
  char *r = memchr(b, 'R', n < 0 ? 0 : n);
  printf("%s size %zd R@%td\n", path, n, r ? r - b : -1);
}

// When output reaches the file: buffer changes with output pending, printf's pieces, buffers under 128 bytes and a
// device that refuses writes.
static void flushing(void) {
  FILE *f = fopen("pending", "w");
  fputs("pending", f);
  printf("setvbuf none %d\n", setvbuf(f, NULL, _IONBF, 0));
  show("pending");
  fputs(" more", f);
  setbuf(f, NULL);
  show("pending");
  fclose(f);

  static char x[5001], a[4001], small[128];
  memset(x, 'x', 5000);
  memset(a, 'a', 4000);
  const int modes[] = {_IOFBF, _IOLBF};
  for (int i = 0; i < 2; i++) {
    f = fopen("print", "w");
    setvbuf(f, NULL, modes[i], 0);
    if (modes[i] == _IOFBF) fputs(a, f);
    fprintf(f, "abc\n%s", x);
    write(fileno(f), "R", 1);
    fclose(f);
    marked("print");
  }
  f = fopen("print", "w");
  setvbuf(f, small, _IOFBF, 50);
  fputs("0123456789", f);
  fprintf(f, "%.100s", x);
  write(fileno(f), "R", 1);
  fclose(f);
  marked("print");

  f = fopen("small", "w");
  setvbuf(f, small, _IOLBF, 124);
  fputs("line\nnext", f);
  show("small");
  fclose(f);
  f = fopen("small", "w");
  setvbuf(f, small, _IOFBF, 2);
  fputs("ab", f);
  fseek(f, 0, SEEK_CUR);
  putc('K', f);
  show("small");
  fclose(f);
  show("small");

  f = fopen("/dev/full", "w");
  errno = 0;
  size_t r = fwrite("abc", 1, 3, f);
  printf("fwrite full %zu errno %d error %d\n", r, errno, ferror(f));
  errno = 0;
  r = fwrite(x, 1, 5000, f);
  printf("fwrite full big %zu errno %d\n", r, errno);
  errno = 0;
  printf("fclose full %d errno %d\n", fclose(f), errno);
  f = fopen("/dev/full", "w");
  setvbuf(f, NULL, _IOLBF, 0);
  fputc('a', f);
  errno = 0;
  r = fwrite("b\n", 1, 2, f);
  printf("fwrite line full %zu errno %d\n", r, errno);
  fclose(f);
}

static void positions(void) {
  FILE *f = fopen("pos", "w+");
  fputs("hello world\n", f);
  printf("tell %ld\n", ftell(f));
  fseek(f, 0, SEEK_SET);
  char b[32] = {0};
  printf("fread %zu [%s] tell %ld\n", fread(b, 1, 5, f), b, ftell(f));
  printf("getc %c ungetc %c tell %ld\n", getc(f), ungetc('X', f), ftell(f));
  printf("getc %c\n", getc(f));
  printf("fgets [%s]\n", fgets(b, sizeof b, f));
  printf("getc %d eof %d getc %d\n", getc(f), feof(f), getc(f));
  clearerr(f);
  printf("eof %d ungetc %d\n", feof(f), ungetc(EOF, f));
  printf("seek end %d fgets [%s]\n", fseeko(f, -6, SEEK_END), fgets(b, 4, f));
  printf("tell %lld\n", (long long)ftello(f));
  errno = 0;
  printf("seek -1 %d errno %d tell %ld\n", fseek(f, -1, SEEK_SET), errno, ftell(f));
  printf("seek past %d tell %ld\n", fseek(f, 100, SEEK_SET), ftell(f));
  fseek(f, 6, SEEK_SET);
  fputs("WORLD", f);
  fseek(f, 0, SEEK_CUR);
  printf("tell after write %ld getc %c\n", ftell(f), getc(f));
  fseek(f, 0, SEEK_SET);
  printf("fgets [%s]\n", fgets(b, sizeof b, f));
  printf("fgets 1 [%s] fgets 0 %p\n", fgets(b, 1, f), (void *)fgets(b, 0, f));
  fclose(f);
  truncate("pos", 12);

  f = fopen("pos", "a");
  printf("append tell %ld\n", ftell(f));
  fputs("more", f);
  printf("append tell %ld\n", ftell(f));
  fclose(f);
  f = fopen("pos", "a+");
  printf("a+ tell %ld fgets [%s]\n", ftell(f), fgets(b, sizeof b, f));
  fputs("!", f);
  printf("a+ tell %ld\n", ftell(f));
  fclose(f);
  show("pos");

  f = fopen("pos", "r");
  errno = 0;
  printf("fputs ro %d errno %d error %d\n", fputs("x", f), errno, ferror(f));
  clearerr(f);
  printf("error %d\n", ferror(f));
  fclose(f);
  f = fopen("pos", "w");
  errno = 0;
  printf("fread wo %zu errno %d error %d\n", fread(b, 1, 4, f), errno, ferror(f));
  fclose(f);
}

static void opening(void) {
  errno = 0;
  printf("missing %p errno %d\n", (void *)fopen("missing", "r"), errno);
  errno = 0;
  printf("bad mode %p errno %d\n", (void *)fopen("pos", "z"), errno);
  put("pos", "data");
  errno = 0;
  printf("exclusive %p errno %d\n", (void *)fopen64("pos", "wx"), errno);
  int fd = open("pos", O_RDONLY);
  errno = 0;
  printf("fdopen w on rdonly %p errno %d\n", (void *)fdopen(fd, "w"), errno);
  FILE *f = fdopen(fd, "r");
  printf("fileno same %d getc %c\n", fileno(f) == fd, getc(f));
  fclose(f);
  printf("fd closed %d\n", fcntl(fd, F_GETFD) == -1 && errno == EBADF);
  fd = open("pos", O_WRONLY);
  f = fdopen(fd, "a");
  printf("fdopen a appends %d tell %ld\n", (fcntl(fd, F_GETFL) & O_APPEND) != 0, ftell(f));
  fputs("+", f);
  fclose(f);
  show("pos");
}

static void reading(void) {
  char data[10000], back[10000];
  for (int i = 0; i < 10000; i++) data[i] = (char)(i * 7 + i / 300);
  FILE *f = fopen("data", "wb");
  fwrite(data, 1, sizeof data, f);
  fclose(f);
  f = fopen("data", "rb");
  size_t n = fread(back, 1, 3, f);
  n += fread(back + n, 1, 6000, f);
  n += fread(back + n, 1, 700, f);
  n += fread(back + n, 100, 100, f) * 100;
  printf("read %zu same %d eof %d\n", n, memcmp(data, back, n) == 0, feof(f));
  printf("tail %zu eof %d\n", fread(back, 1, 1000, f), feof(f));
  fseeko64(f, 9990, SEEK_SET);
  printf("partial items %zu eof %d tell %lld\n", fread(back, 4, 5, f), feof(f), (long long)ftello64(f));
  fclose(f);

  // End of file sticks for buffered reads only: a read of a block or more tries the file again.
  f = fopen("data", "r");
  printf("whole %zu", fread(back, 1, sizeof back, f));
  printf(" then %zu eof %d\n", fread(back, 1, 1, f), feof(f));
  int fd = open("data", O_WRONLY | O_APPEND);
  write(fd, data, 8200);
  close(fd);
  printf("block after growth %zu eof %d\n", fread(back, 1, 8192, f), feof(f));
  printf("small after growth %zu eof %d getc %d\n", fread(back, 1, 4, f), feof(f), getc(f));
  clearerr(f);
  printf("getc after clearerr %d\n", getc(f));
  fclose(f);

  // A closed stream hands back its read-ahead; a seek to the current position after ungetc drops the pushback.
  fd = open("data", O_RDONLY);
  int keep = fcntl(fd, F_DUPFD, 0);
  f = fdopen(fd, "r");
  getc(f);
  fclose(f);
  printf("offset after fclose %lld\n", (long long)lseek(keep, 0, SEEK_CUR));
  close(keep);
  f = fopen("data", "r");
  getc(f);
  getc(f);
  ungetc('Z', f);
  printf("tell after ungetc %ld", ftell(f));
  fseek(f, 0, SEEK_CUR);
  printf(" getc after seek %d tell %ld", getc(f), ftell(f));
  fflush(f);
  printf(" offset after fflush %lld\n", (long long)lseek(fileno(f), 0, SEEK_CUR));
  getc(f);
  fflush(NULL);
  printf("offset after fflush all %lld\n", (long long)lseek(fileno(f), 0, SEEK_CUR));
  fclose(f);

  f = fopen("data", "r");
  setvbuf(f, NULL, _IONBF, 0);
  fseek(f, 0, SEEK_END);
  printf("unbuffered getc at end %d", getc(f));
  fd = open("data", O_WRONLY | O_APPEND);
  write(fd, "x", 1);
  close(fd);
  printf(" after growth %d", getc(f));
  clearerr(f);
  printf(" after clearerr %d\n", getc(f));
  fclose(f);

  put("scan", "12 abc 3.5\n 7");
  f = fopen("scan", "r");
  int i = 0, j = 0;
  char s[8];
  double d = 0;
  printf("fscanf %d", __isoc23_fscanf(f, "%d %7s %lf", &i, s, &d));
  printf(" %d %s %g tell %ld\n", i, s, d, ftell(f));
  printf("fscanf %d %d\n", __isoc23_fscanf(f, "%d", &j), j);
  printf("fscanf %d\n", __isoc23_fscanf(f, "%d", &j));
  fclose(f);

  f = fopen("wide", "w+");
  printf("putwc %d %d\n", (int)putwc(L'h', f), (int)putwc(L'i', f));
  fseek(f, 0, SEEK_SET);
  wint_t w = getwc(f);
  printf("getwc %c ungetwc %c getwc %c %c end %d\n", (int)w, (int)ungetwc(L'H', f), (int)getwc(f), (int)getwc(f),
         getwc(f) == WEOF);
  fclose(f);
}

static void standard(void) {
  printf("stdout ");
  write(1, "[raw stdout]\n", 13);
  puts("puts");
  putchar('!');
  putchar('\n');
  fprintf(stderr, "stderr ");
  write(2, "[raw stderr]\n", 13);
  fputs("fputs\n", stderr);
  // reading a line-buffered stream first writes out a line-buffered stdout
  setvbuf(stdout, NULL, _IOLBF, 0);
  printf("prompt ");
  FILE *f = fopen("data", "r");
  setvbuf(f, NULL, _IOLBF, 0);
  getc(f);
  write(1, "[raw stdout]\n", 13);
  fclose(f);
}

int main(void) {
  buffering();
  flushing();
  positions();
  opening();
  reading();
  standard();
  return 0;
}
