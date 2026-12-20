#define _GNU_SOURCE
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

enum { PAIRS = 3, ITEMS = 3000, SLOTS = 8, WAITERS = 5, ROUNDS = 128 };

static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t rec = PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP;
static pthread_mutex_t check = PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP;
static pthread_cond_t not_full = PTHREAD_COND_INITIALIZER, not_empty = PTHREAD_COND_INITIALIZER;
static pthread_cond_t gate = PTHREAD_COND_INITIALIZER, here = PTHREAD_COND_INITIALIZER;
static long ring[SLOTS], head, tail, arrived, open, passed;
static sem_t ping, pong, pool;
static unsigned word = 5;

#define ERRNO(call) ((call) == -1 ? errno : -1000)

static void *produce(void *arg) {
  (void)arg;
  for (long i = 1; i <= ITEMS; i++) {
    pthread_mutex_lock(&m);
    while (tail - head == SLOTS) pthread_cond_wait(&not_full, &m);
    ring[tail++ % SLOTS] = i;
    pthread_cond_signal(&not_empty);
    pthread_mutex_unlock(&m);
  }
  return 0;
}

static void *consume(void *arg) {
  (void)arg;
  long sum = 0;
  for (int i = 0; i < ITEMS; i++) {
    pthread_mutex_lock(&m);
    while (head == tail) pthread_cond_wait(&not_empty, &m);
    sum += ring[head++ % SLOTS];
    pthread_cond_signal(&not_full);
    pthread_mutex_unlock(&m);
  }
  return (void *)sum;
}

static void *wait_gate(void *lock) {
  for (long round = 1; round <= ROUNDS; round++) {
    pthread_mutex_lock(lock);
    if (++arrived == round * WAITERS) pthread_cond_signal(&here);
    while (open < round) pthread_cond_wait(&gate, lock);
    passed++;
    pthread_mutex_unlock(lock);
  }
  return 0;
}

// The last broadcast permits immediate reuse, even before waiters reacquire the lock.
static void gate_round(pthread_mutex_t *lock) {
  pthread_t t[WAITERS];
  unsigned char data[sizeof gate] = {0};
  arrived = open = passed = 0;
  for (int i = 0; i < WAITERS; i++) pthread_create(&t[i], 0, wait_gate, lock);
  for (long round = 1; round <= ROUNDS; round++) {
    pthread_mutex_lock(lock);
    while (arrived < round * WAITERS) pthread_cond_wait(&here, lock);
    open = round;
    if (round == ROUNDS) break;
    pthread_mutex_unlock(lock);
    pthread_cond_broadcast(&gate);
  }
  pthread_cond_broadcast(&gate);
  pthread_cond_destroy(&gate);
  memcpy(&gate, data, sizeof gate);
  pthread_mutex_unlock(lock);
  for (int i = 0; i < WAITERS; i++) pthread_join(t[i], 0);
  printf("gate passed %ld intact %d\n", passed, !memcmp(&gate, data, sizeof gate));
  pthread_cond_init(&gate, 0);
}

static void *ponger(void *arg) {
  (void)arg;
  for (int i = 0; i < 4; i++) {
    sem_wait(&ping);
    printf("pong %d\n", i);
    sem_post(&pong);
  }
  return 0;
}

static void *drain(void *arg) {
  (void)arg;
  for (int i = 0; i < 1000; i++) sem_wait(&pool);
  return 0;
}

static void *futex_waiter(void *arg) {
  (void)arg;
  while (__atomic_load_n(&word, __ATOMIC_ACQUIRE) == 5) syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 5, 0);
  return 0;
}

static struct timespec in_ms(clockid_t clock, long ms) {
  struct timespec t;
  clock_gettime(clock, &t);
  t.tv_nsec += ms * 1000000;
  t.tv_sec += t.tv_nsec / 1000000000;
  t.tv_nsec %= 1000000000;
  return t;
}

static long ms_since(struct timespec s) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (t.tv_sec - s.tv_sec) * 1000 + (t.tv_nsec - s.tv_nsec) / 1000000;
}

int main(void) {
  pthread_t p[PAIRS], c[PAIRS], t;
  for (int i = 0; i < PAIRS; i++) {
    pthread_create(&p[i], 0, produce, 0);
    pthread_create(&c[i], 0, consume, 0);
  }
  long sum = 0;
  for (int i = 0; i < PAIRS; i++) {
    void *r;
    pthread_join(p[i], 0);
    pthread_join(c[i], &r);
    sum += (long)r;
  }
  printf("queue sum %ld\n", sum);
  gate_round(&m);
  gate_round(&rec);

  struct timespec past = {0, 0}, bad = {0, 1000000000}, start = in_ms(CLOCK_MONOTONIC, 0), soon;
  pthread_mutex_lock(&m);
  printf("timedwait past %d\n", pthread_cond_timedwait(&gate, &m, &past));
  soon = in_ms(CLOCK_MONOTONIC, 20);
  printf("clockwait monotonic %d\n", pthread_cond_clockwait(&gate, &m, CLOCK_MONOTONIC, &soon));
  soon = in_ms(CLOCK_REALTIME, 20);
  printf("timedwait realtime %d\n", pthread_cond_timedwait(&gate, &m, &soon));
  printf("waited 40 ms %d\n", ms_since(start) >= 40);
  printf("timedwait bad %d\n", pthread_cond_timedwait(&gate, &m, &bad));
  printf("clockwait cputime %d\n", pthread_cond_clockwait(&gate, &m, CLOCK_PROCESS_CPUTIME_ID, &soon));
  printf("still held %d\n", pthread_mutex_trylock(&m));
  pthread_mutex_unlock(&m);
  printf("wait unowned %d\n", pthread_cond_wait(&gate, &check));
  pthread_cond_t fresh;
  printf("cond init %d\n", pthread_cond_init(&fresh, 0));
  printf("cond signal %d\n", pthread_cond_signal(&fresh));
  printf("cond broadcast %d\n", pthread_cond_broadcast(&fresh));
  printf("cond destroy %d\n", pthread_cond_destroy(&fresh));

  sem_init(&ping, 0, 0);
  sem_init(&pong, 0, 0);
  pthread_create(&t, 0, ponger, 0);
  for (int i = 0; i < 4; i++) {
    printf("ping %d\n", i);
    sem_post(&ping);
    sem_wait(&pong);
  }
  pthread_join(t, 0);
  sem_init(&pool, 0, 0);
  pthread_t d[4];
  for (int i = 0; i < 4; i++) pthread_create(&d[i], 0, drain, 0);
  for (int i = 0; i < 4000; i++) sem_post(&pool);
  for (int i = 0; i < 4; i++) pthread_join(d[i], 0);
  int v = -1;
  sem_getvalue(&pool, &v);
  printf("pool left %d\n", v);
  printf("sem trywait %d\n", ERRNO(sem_trywait(&pool)));
  printf("sem timedwait %d\n", ERRNO(sem_timedwait(&pool, &past)));
  printf("sem init over max %d\n", ERRNO(sem_init(&pool, 0, 0x80000000u)));
  printf("sem init max %d\n", sem_init(&pool, 0, 0x7fffffff));
  printf("sem post over max %d\n", ERRNO(sem_post(&pool)));
  printf("sem timedwait full %d\n", sem_timedwait(&pool, &past));
  printf("sem destroy %d\n", sem_destroy(&pool));

  struct timespec ms = {0, 1000000};
  printf("futex changed %d\n", ERRNO(syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 4, 0)));
  printf("futex timeout %d\n", ERRNO(syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 5, &ms)));
  printf("futex deadline %d\n",
         ERRNO(syscall(SYS_futex, &word, FUTEX_WAIT_BITSET_PRIVATE, 5, &past, 0, FUTEX_BITSET_MATCH_ANY)));
  printf("futex wake none %ld\n", syscall(SYS_futex, &word, FUTEX_WAKE_PRIVATE, 1));
  pthread_create(&t, 0, futex_waiter, 0);
  usleep(10000);
  __atomic_store_n(&word, 6, __ATOMIC_RELEASE);
  syscall(SYS_futex, &word, FUTEX_WAKE_PRIVATE, 1);
  pthread_join(t, 0);
  printf("futex handoff %u\n", word);
  printf("nanosleep bad %d\n", ERRNO(nanosleep(&bad, 0)));
  printf("nanosleep %d\n", nanosleep(&ms, 0));
  printf("usleep %d\n", usleep(1000));
  return 0;
}
