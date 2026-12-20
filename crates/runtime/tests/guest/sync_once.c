#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <unistd.h>

enum { THREADS = 6 };

#define ERRNO(call) ((call) == -1 ? errno : -1000)

extern char __libc_single_threaded;

static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_key_t key;
static int runs, destructed;
static long destroyed_sum;

static void init(void) {
  usleep(10000);
  __atomic_fetch_add(&runs, 1, __ATOMIC_RELAXED);
}

// Stores its value again until it reaches 3, so glibc's destructor rounds call it three times per thread.
static void destroy(void *v) {
  __atomic_fetch_add(&destructed, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&destroyed_sum, (long)v, __ATOMIC_RELAXED);
  if ((long)v < 3) pthread_setspecific(key, (char *)v + 1);
}

static void *racer(void *arg) {
  pthread_once(&once, init);
  if (pthread_getspecific(key) == 0 && pthread_setspecific(key, (void *)1) == 0)
    return pthread_getspecific(key) == (void *)1 ? arg : 0;
  return 0;
}

int main(void) {
  printf("key create %d\n", pthread_key_create(&key, destroy));
  pthread_t t[THREADS];
  for (long i = 0; i < THREADS; i++) pthread_create(&t[i], 0, racer, (void *)(i + 1));
  long ok = 0;
  for (int i = 0; i < THREADS; i++) {
    void *r;
    pthread_join(t[i], &r);
    ok += (long)r;
  }
  printf("once runs %d, value checks %ld\n", runs, ok);
  printf("destructors %d sum %ld\n", destructed, destroyed_sum);
  printf("once again %d\n", pthread_once(&once, init));
  printf("once runs %d\n", runs);
  printf("single threaded %d\n", __libc_single_threaded);

  printf("main value %ld\n", (long)pthread_getspecific(key));
  printf("set %d\n", pthread_setspecific(key, (void *)9));
  printf("delete %d\n", pthread_key_delete(key));
  printf("delete again %d\n", pthread_key_delete(key));
  printf("set deleted %d\n", pthread_setspecific(key, (void *)1));
  pthread_key_t again;
  printf("recreate %d\n", pthread_key_create(&again, 0));
  printf("recreated same %d\n", again == key);
  printf("recreated value %ld\n", (long)pthread_getspecific(again));
  printf("set out of range %d\n", pthread_setspecific(100000, (void *)1));
  printf("get out of range %ld\n", (long)pthread_getspecific(100000));

  struct sched_param sp = {7};
  int policy = 7;
  printf("getschedparam %d\n", pthread_getschedparam(pthread_self(), &policy, &sp));
  printf("policy %d priority %d\n", policy, sp.sched_priority);
  sp.sched_priority = 7;
  printf("getparam %d\n", sched_getparam(0, &sp));
  printf("priority %d\n", sp.sched_priority);
  printf("getscheduler %d\n", sched_getscheduler(0));
  printf("setscheduler other %d\n", sched_setscheduler(0, SCHED_OTHER, &sp));
  sp.sched_priority = 5;
  printf("setscheduler other priority %d\n", ERRNO(sched_setscheduler(0, SCHED_OTHER, &sp)));
  printf("setscheduler unknown %d\n", ERRNO(sched_setscheduler(0, 42, &sp)));
  printf("setpriority %d\n", setpriority(PRIO_PROCESS, 0, 0));
  printf("setpriority unknown %d\n", ERRNO(setpriority(9, 0, 0)));
  printf("yield %d\n", sched_yield());
  printf("equal %d\n", pthread_equal(pthread_self(), pthread_self()));
  printf("setname %d\n", pthread_setname_np(pthread_self(), "worker"));
  printf("setname long %d\n", pthread_setname_np(pthread_self(), "a-name-over-15-chars"));
  int old = 7;
  printf("setcanceltype %d\n", pthread_setcanceltype(PTHREAD_CANCEL_DEFERRED, &old));
  printf("old canceltype %d\n", old);
  printf("setcanceltype bad %d\n", pthread_setcanceltype(9, 0));
  char buf[16] = {0};
  printf("getrandom %ld\n", syscall(SYS_getrandom, buf, sizeof buf, 0));
  printf("gettid positive %d\n", syscall(SYS_gettid) > 0);
  return 0;
}
