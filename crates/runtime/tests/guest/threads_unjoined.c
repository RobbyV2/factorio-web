// The game's zip writer joins its threads only at the end.
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

static atomic_int running, most;

static void *work(void *arg) {
  long n = (long)arg, sum = 0;
  volatile char *own = malloc(1 << 16);
  for (int i = 0; i < 1 << 16; i++) own[i] = i * n;
  for (int i = 0; i < 1 << 16; i++) sum += own[i];
  free((void *)own);
  running--;
  if (n % 3 == 0) pthread_exit((void *)sum);
  return (void *)sum;
}

int main(void) {
  pthread_t t[200];
  for (long i = 0; i < 200; i++) {
    while (running >= 20) sched_yield();
    running++;
    if (pthread_create(&t[i], 0, work, (void *)i)) abort();
  }
  long sum = 0;
  for (int i = 0; i < 200; i++) {
    void *r;
    if (pthread_join(t[i], &r)) abort();
    sum = sum * 31 + (long)r;
  }
  printf("%lx\n", sum);
}
