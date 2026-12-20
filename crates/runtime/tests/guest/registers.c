#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { NORMAL, NESTED, HOLD, QUIT };
static sem_t entered, resume;
static pthread_key_t key;
static __thread pthread_once_t once = PTHREAD_ONCE_INIT;
static __thread double value = 1;
static double destroyed;

// Exercise the Memory64 tick wrapper without requiring a game executable.
__attribute__((noinline)) double tick(int mode, double delta) asm("_ZN3Map13runUpdateTickEP10LuaContext");

static void nested(void) { value = tick(NESTED, 0.5); }

double tick(int mode, double delta) {
  value += delta;
  if (mode == NESTED) return value * 2;
  if (pthread_once(&once, nested)) abort();
  if (mode == HOLD && (sem_post(&entered) || sem_wait(&resume))) abort();
  if (mode == QUIT) {
    if (pthread_setspecific(key, &value)) abort();
    pthread_exit((void *)(uintptr_t)(value * 4));
  }
  return value + delta / 2;
}

static void destroy(void *p) {
  if (p != &value) abort();
  destroyed = value;
}

static void *worker(void *arg) {
  return (void *)(uintptr_t)(tick((int)(uintptr_t)arg, 3.5) * 4);
}

int main(void) {
  pthread_t t;
  void *result;
  if (pthread_key_create(&key, destroy) || sem_init(&entered, 0, 0) || sem_init(&resume, 0, 0)) abort();
  printf("ordinary %.2f\n", tick(NORMAL, 2.5));
  if (pthread_create(&t, 0, worker, (void *)HOLD) || sem_wait(&entered)) abort();
  double concurrent = tick(NORMAL, 6);
  if (sem_post(&resume) || pthread_join(t, &result)) abort();
  printf("overlap %.2f %ld\n", concurrent, (long)result);
  if (pthread_create(&t, 0, worker, (void *)QUIT) || pthread_join(t, &result)) abort();
  printf("exit %ld %.2f\n", (long)result, destroyed);
  printf("after %.2f\n", tick(NORMAL, 1));
  pthread_key_delete(key);
  sem_destroy(&entered);
  sem_destroy(&resume);
  return 0;
}
