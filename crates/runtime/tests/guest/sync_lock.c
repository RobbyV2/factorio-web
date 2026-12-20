#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>

enum { THREADS = 4, ROUNDS = 20000 };

static pthread_mutex_t locks[] = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP,
                                  PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP, PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP};
static pthread_mutex_t *plain = &locks[0], *rec = &locks[1], *check = &locks[2];
static pthread_mutex_t made;
static pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;
static long counts[5], pair[2];

static void twice(pthread_mutex_t *m, int (*op)(pthread_mutex_t *)) {
  op(m);
  op(m);
}

static void *work(void *arg) {
  long torn = 0;
  for (int i = 0; i < ROUNDS; i++) {
    for (int j = 0; j < 4; j++) {
      pthread_mutex_lock(&locks[j]);
      counts[j]++;
      pthread_mutex_unlock(&locks[j]);
    }
    twice(&made, pthread_mutex_lock);
    twice(rec, pthread_mutex_lock);
    counts[4]++;
    twice(rec, pthread_mutex_unlock);
    twice(&made, pthread_mutex_unlock);
    if ((long)arg < 2) {
      pthread_rwlock_wrlock(&rw);
      pair[0]++;
      pair[1]++;
    } else {
      pthread_rwlock_rdlock(&rw);
      torn += pair[0] != pair[1];
    }
    pthread_rwlock_unlock(&rw);
  }
  return (void *)torn;
}

static void *intruder(void *arg) {
  (void)arg;
  printf("foreign trylock plain %d\n", pthread_mutex_trylock(plain));
  printf("foreign trylock recursive %d\n", pthread_mutex_trylock(rec));
  printf("foreign trylock errorcheck %d\n", pthread_mutex_trylock(check));
  printf("foreign unlock recursive %d\n", pthread_mutex_unlock(rec));
  printf("foreign unlock errorcheck %d\n", pthread_mutex_unlock(check));
  printf("foreign tryrdlock %d\n", pthread_rwlock_tryrdlock(&rw));
  printf("foreign trywrlock %d\n", pthread_rwlock_trywrlock(&rw));
  printf("foreign rwunlock %d\n", pthread_rwlock_unlock(&rw));
  return 0;
}

static void *writer_probe(void *arg) {
  (void)arg;
  printf("written tryrdlock %d\n", pthread_rwlock_tryrdlock(&rw));
  printf("written trywrlock %d\n", pthread_rwlock_trywrlock(&rw));
  return 0;
}

static void run(void *(*f)(void *)) {
  pthread_t t;
  pthread_create(&t, 0, f, 0);
  pthread_join(t, 0);
}

int main(void) {
  pthread_mutexattr_t attr;
  pthread_mutexattr_init(&attr);
  printf("settype bad %d\n", pthread_mutexattr_settype(&attr, 7));
  printf("settype recursive %d\n", pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE));
  printf("init %d\n", pthread_mutex_init(&made, &attr));
  pthread_mutexattr_destroy(&attr);

  pthread_t t[THREADS];
  for (long i = 0; i < THREADS; i++) pthread_create(&t[i], 0, work, (void *)i);
  long torn = 0;
  for (int i = 0; i < THREADS; i++) {
    void *r;
    pthread_join(t[i], &r);
    torn += (long)r;
  }
  printf("counts %ld %ld %ld %ld %ld\n", counts[0], counts[1], counts[2], counts[3], counts[4]);
  printf("rwlock %ld %ld torn %ld\n", pair[0], pair[1], torn);

  for (int j = 0; j < 3; j++) pthread_mutex_lock(&locks[j]);
  printf("recursive trylock %d\n", pthread_mutex_trylock(rec));
  printf("errorcheck relock %d\n", pthread_mutex_lock(check));
  printf("errorcheck trylock %d\n", pthread_mutex_trylock(check));
  printf("destroy held %d\n", pthread_mutex_destroy(plain));
  printf("rdlock %d\n", pthread_rwlock_rdlock(&rw));
  printf("rdlock again %d\n", pthread_rwlock_rdlock(&rw));
  run(intruder);
  printf("unlock plain %d\n", pthread_mutex_unlock(plain));
  printf("unlock recursive %d\n", pthread_mutex_unlock(rec));
  printf("unlock recursive %d\n", pthread_mutex_unlock(rec));
  printf("unlock recursive %d\n", pthread_mutex_unlock(rec));
  printf("unlock errorcheck %d\n", pthread_mutex_unlock(check));
  printf("unlock errorcheck %d\n", pthread_mutex_unlock(check));
  printf("destroy free %d\n", pthread_mutex_destroy(plain));
  printf("rwunlock %d\n", pthread_rwlock_unlock(&rw));
  printf("rwunlock %d\n", pthread_rwlock_unlock(&rw));
  printf("wrlock %d\n", pthread_rwlock_wrlock(&rw));
  printf("wrlock again %d\n", pthread_rwlock_wrlock(&rw));
  printf("rdlock while writing %d\n", pthread_rwlock_rdlock(&rw));
  run(writer_probe);
  printf("rwunlock %d\n", pthread_rwlock_unlock(&rw));

  pthread_rwlock_t fresh;
  printf("rwlock init %d\n", pthread_rwlock_init(&fresh, 0));
  printf("rwlock trywrlock %d\n", pthread_rwlock_trywrlock(&fresh));
  printf("rwlock unlock %d\n", pthread_rwlock_unlock(&fresh));
  printf("rwlock destroy %d\n", pthread_rwlock_destroy(&fresh));
  return 0;
}
