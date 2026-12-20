#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

int main(void) {
  size_t n = 1 << 20;
  unsigned char *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  int zero = 1;
  for (size_t i = 0; i < n; i += 4096) zero &= p[i] == 0;
  memset(p, 7, n);
  printf("mapped %d, zero %d, aligned %d, last %d\n", p != MAP_FAILED, zero, ((size_t)p & 4095) == 0, p[n - 1]);
  printf("mprotect %d, madvise %d, munmap %d\n", mprotect(p, n, PROT_READ), madvise(p, n, MADV_DONTNEED) == 0,
         munmap(p, n));
  printf("page %ld %d\n", sysconf(_SC_PAGESIZE), getpagesize());
  FILE *f = fopen("mapped", "w");
  fputs("file contents", f);
  fclose(f);
  int fd = open("mapped", O_RDONLY);
  char *m = mmap(0, 4096, PROT_READ, MAP_PRIVATE, fd, 0);
  printf("file \"%s\", zero to the page end %d\n", m, m[4095] == 0);
  printf("munmap %d\n", munmap(m, 4096));
  close(fd);
  errno = 0;
  printf("closed fd %d, errno %d\n", mmap(0, 4096, PROT_READ, MAP_PRIVATE, fd, 0) == MAP_FAILED, errno);
  return 0;
}
