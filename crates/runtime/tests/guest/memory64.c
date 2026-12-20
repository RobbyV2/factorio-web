#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int compare(const void *a, const void *b) {
  assert((uintptr_t)a > UINT32_MAX && (uintptr_t)b > UINT32_MAX);
  return *(const unsigned char *)a - *(const unsigned char *)b;
}

static void *sort(void *arg) {
  qsort(arg, 2, 1, compare);
  return arg;
}

int main(void) {
  // The two ends have identical low address bits. Leave the intervening pages untouched.
  const size_t gap = (size_t)1 << 32;
  unsigned char *p = malloc(gap + 2);
  assert(p);
  volatile unsigned char *lo = p, *hi = p + gap;
  lo[0] = 3;
  lo[1] = 4;
  hi[0] = 2;
  hi[1] = 1;
  pthread_t thread;
  void *result;
  if (pthread_create(&thread, 0, sort, p + gap) || pthread_join(thread, &result)) abort();
  assert(result == p + gap);
  assert(lo[0] == 3 && lo[1] == 4 && hi[0] == 1 && hi[1] == 2);
  printf("%d %d %d %d\n", lo[0], lo[1], hi[0], hi[1]);
  free(p);
  return 0;
}
