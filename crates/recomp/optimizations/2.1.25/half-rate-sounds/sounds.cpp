// What is to be heard, and how loud, is worked out for every second frame. The second function settles what the first collects.
#include "rt.h"

static bool skipped;

extern "C" {
void wrap__ZN8GameView13prepareSoundsEv(Ctx *c, Fn *real) {
  static u64 last;
  skipped = !skipped && last == c->x[0];
  last = c->x[0];
  if (!skipped) real(c);
}
void wrap__ZN22EnvironmentSoundPlayer8finalizeEv(Ctx *c, Fn *real) {
  if (!skipped) real(c);
}
}
