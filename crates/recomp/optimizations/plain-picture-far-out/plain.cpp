// Zoomed far out, shadows, smoke, particles and what only decorates the ground are left out.
#include "rt.h"

// A tile has 32 pixels at a scale of 1.
static bool far_out(u64 queue) { return __builtin_bit_cast(f64, MEM(U64, MEM(U64, queue, 0), 400)) < 0.4; }

static void unless_far_out(Ctx *c, Fn *real) {
  if (!far_out(c->x[1])) real(c);
}

extern "C" {
void wrap__ZNK10Decorative12drawInternalER9DrawQueue12TilePositionN11RenderLayer4EnumEh(Ctx *c, Fn *real) { unless_far_out(c, real); }
void wrap__ZNK8Particle12drawAsNormalER9DrawQueue(Ctx *c, Fn *real) { unless_far_out(c, real); }
void wrap__ZNK8Particle10drawAsTreeER9DrawQueue(Ctx *c, Fn *real) { unless_far_out(c, real); }
void wrap__ZZN12TrivialSmoke16drawSmokeOnChunkER9DrawQueueRK5ChunkENK3$_0clEN12CompactDequeIS_E12IteratorBaseIKS_KS7_EESB_(Ctx *c, Fn *real) {
  if (!far_out(MEM(U64, c->x[0], 0))) real(c);
}
void wrap__ZNK16SmokeWithTrigger4drawER9DrawQueue(Ctx *c, Fn *real) { unless_far_out(c, real); }
// The queue of a row of chunks: here its shadows are all in it and nothing has read them.
void wrap__ZN14EntityRenderer10prepareRowEim(Ctx *c, Fn *real) {
  const u64 queue = MEM(U64, MEM(U64, c->x[0], 248) + ((u64)(i64)(i32)c->x[1] << 6), 0);
  real(c);
  if (!far_out(queue)) return;
  for (u32 count = 0x1048; count <= 0x1088; count += 16) MEM(U32, queue + count, 0) = 0;
}
}
