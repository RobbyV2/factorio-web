#include <pthread.h>
#include <stdio.h>
#include <stdint.h>

static __thread int counter = 40;
static __thread char zeroed[64];
static pthread_t main_thread, t[8];

// t[k] holds the thread's id before it runs
static void *work(void *arg) {
  intptr_t k = (intptr_t)arg;
  int own = pthread_equal(t[k], pthread_self());
  for (int i = 0; i < 1000; i++) counter++;
  zeroed[k] = (char)k;
  int sum = 0;
  for (int i = 0; i < 64; i++) sum += zeroed[i];
  return (void *)(intptr_t)(counter * 100 + sum + !pthread_equal(pthread_self(), main_thread) + 2 * own);
}

static void *quit(void *arg) {
  pthread_exit((void *)((intptr_t)arg + 1));
  return 0;
}

int main(void) {
  main_thread = pthread_self();
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, 1 << 20);
  for (intptr_t i = 0; i < 8; i++) pthread_create(&t[i], i & 1 ? &attr : 0, work, (void *)i);
  for (int i = 0; i < 8; i++) {
    void *r;
    pthread_join(t[i], &r);
    printf("thread %d: %ld\n", i, (long)(intptr_t)r);
  }
  pthread_t q;
  void *r;
  pthread_create(&q, 0, quit, (void *)0x2900000029);
  pthread_join(q, &r);
  printf("exit value %ld, main counter %d\n", (long)(intptr_t)r, counter);
  return 0;
}
