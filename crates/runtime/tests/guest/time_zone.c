// Local time from 1972 to 2100 in the zone TZ names, around every change of its UTC offset too. Zone names are left
// out: glibc reads abbreviations from tzdata, the browser has only offsets.
#include <errno.h>
#include <stdio.h>
#include <sys/time.h>
#include <time.h>

static void show(time_t t) {
  struct tm tm;
  char b[100];
  errno = 0;
  if (!localtime_r(&t, &tm)) {
    printf("%lld fails %d\n", (long long)t, errno);
    return;
  }
  strftime(b, sizeof b, "%F %T %z %a %j %U %W %V %G %u %s %_10z %-4z", &tm);
  printf("%lld %d %ld %s\n", (long long)t, tm.tm_isdst, tm.tm_gmtoff, b);
}

static long offset(time_t t) {
  struct tm tm;
  return localtime_r(&t, &tm) ? tm.tm_gmtoff : -1;
}

int main(void) {
  const time_t step = 3 * 86400 + 1037;
  for (time_t t = 63072000; t < 4102444800; t += step) {
    show(t);
    time_t lo = t, hi = t + step;
    if (offset(lo) == offset(hi)) continue;
    while (hi - lo > 1) {
      time_t mid = lo + (hi - lo) / 2;
      *(offset(mid) == offset(lo) ? &lo : &hi) = mid;
    }
    show(lo);
    show(hi);
  }
  time_t now = time(NULL);
  struct tm r, *s = localtime(&now);
  localtime_r(&now, &r);
  printf("localtime %d\n", s->tm_sec == r.tm_sec && s->tm_hour == r.tm_hour && s->tm_gmtoff == r.tm_gmtoff);
  time_t far = (time_t)1 << 62;
  show(far);
  struct timeval tv;
  struct timezone tz = {7, 7};
  printf("gettimeofday %d %d %d\n", gettimeofday(&tv, &tz), tz.tz_minuteswest, tz.tz_dsttime);
}
