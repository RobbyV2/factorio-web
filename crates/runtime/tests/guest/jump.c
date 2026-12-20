#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static jmp_buf env;
static sigjmp_buf senv;

__attribute__((noinline)) static void deep(int n) {
  if (n == 0) longjmp(env, 42);
  deep(n - 1);
  printf("unreachable %d\n", n);
}

__attribute__((noinline)) static int zero(void) { siglongjmp(senv, 0); }

__attribute__((noinline)) static void fail(char *p) {
  if (p[0] == 'x') longjmp(env, 3);
}

// the array moves sp between setjmp and the call that longjmps
__attribute__((noinline)) static int vla(int n) {
  if (setjmp(env)) return 100;
  char buf[n];
  memset(buf, 'x', n);
  fail(buf);
  return buf[n - 1];
}

// leaves the runtime's qsort, which called it, at its one comparison
static int leave(const void *a, const void *b) { longjmp(env, *(const int *)a + *(const int *)b); }

int main(int argc, char **argv) {
  volatile int calls = 0;
  int r = setjmp(env);
  calls++;
  if (r == 0) deep(5);
  printf("setjmp returned %d after %d calls\n", r, calls);
  if (sigsetjmp(senv, 1) == 0) zero();
  else printf("siglongjmp with 0 returns 1\n");
  printf("setjmp before an array returned %d\n", vla(argc * 64));
  int v[] = {20, 22};
  if ((r = setjmp(env)) == 0) qsort(v, 2, sizeof *v, leave);
  printf("qsort left with %d\n", r);
  return 0;
}
