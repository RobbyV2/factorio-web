#include "rt.h"

extern "C" {
void gl_motion(f64, f64, f64, i32, i32, i32, u32);

void wrap__ZN12GameRenderer6renderEv(Ctx *c, Fn *real) {
  // The renderer owns a copy of RenderParameters. No reads from the updating map.
  const u64 p = c->x[0];
  if (MEM(U8, p, 472) == 1 && MEM(U64, p, 256))
    gl_motion(MEM(F64, p, 440), MEM(F64, p, 448), MEM(F64, p, 400),
              MEM(I16, p, 392), MEM(I16, p, 394), MEM(I32, p, 456), MEM(U32, p, 496));
  real(c);
}
}
