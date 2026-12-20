#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static volatile int got;

static void handler(int sig) { got = sig; }
static void info(int sig, siginfo_t *si, void *uc) { got = sig * 100 + si->si_signo; }
static void on_abort(int sig) { printf("abort handler %d\n", sig); fflush(stdout); }

int main(void) {
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGUSR2);
  printf("member %d %d\n", sigismember(&set, SIGUSR2), sigismember(&set, SIGUSR1));
  signal(SIGUSR1, handler);
  raise(SIGUSR1);
  printf("signal %d\n", got);
  struct sigaction sa, old;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = info;
  sa.sa_flags = SA_SIGINFO;
  sigaction(SIGUSR2, &sa, 0);
  kill(getpid(), SIGUSR2);
  printf("sigaction %d\n", got);
  sigaction(SIGUSR2, 0, &old);
  printf("old is info %d, flags %d\n", old.sa_sigaction == info, old.sa_flags & SA_SIGINFO);
  signal(SIGPIPE, SIG_IGN);
  raise(SIGPIPE);
  printf("ignored\n");
  signal(SIGABRT, on_abort);
  abort();
}
