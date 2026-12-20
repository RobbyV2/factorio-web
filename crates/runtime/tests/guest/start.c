#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>

static int order;

static void early(void) { printf("atexit from a constructor\n"); }
__attribute__((constructor(101))) static void first(void) { order = order * 10 + 1; }
__attribute__((constructor(102))) static void second(void) {
  order = order * 10 + 2;
  atexit(early);
}
__attribute__((destructor)) static void last(void) { printf("destructor %d\n", order); }
static void one(void) { printf("atexit %d\n", 1); }
static void two(void) { printf("atexit %d\n", 2); }

int main(int argc, char **argv, char **envp) {
  printf("constructors %d, argc %d, argv[argc] %p\n", order, argc, (void *)argv[argc]);
  // the auxiliary vector after the environment, as getauxval reads it
  while (*envp) envp++;
  int differ = 0;
  for (unsigned long *a = (unsigned long *)(envp + 1); *a; a += 2) differ += getauxval(a[0]) != a[1];
  errno = 0;
  unsigned long absent = getauxval(0x7ff);
  printf("auxv: %d differ, page %lu, random %d, absent %lu errno %d\n", differ, getauxval(AT_PAGESZ),
         getauxval(AT_RANDOM) != 0, absent, errno);
  atexit(one);
  atexit(two);
  order = 7;
  exit(5);
}
