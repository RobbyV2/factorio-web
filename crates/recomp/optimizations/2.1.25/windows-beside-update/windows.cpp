// The next update may start before the windows are painted: what it does up to the first surface they show.
#include "rt.h"
extern "C" {
void frame_windows_first(void);
void frame_surface(u64);
void frame_next_update(void) {}
void wrap__ZN18InputActionHandler15actionPerformedERK11InputAction(Ctx *c, Fn *real) {
  frame_windows_first();
  real(c);
}
void wrap__ZN7Surface6updateEv(Ctx *c, Fn *real) {
  frame_surface(c->x[0]);
  real(c);
}
}
