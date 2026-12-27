// Batches behind this one that differ from it in texture and count alone are drawn from the list: bind the texture, draw.
#include "rt.h"
extern "C" {
void imp_glActiveTexture(Ctx *);
void imp_glBindTexture(Ctx *);
void imp_glDrawElements(Ctx *);
// of the copy
void imp_atanf(Ctx *);
void imp_bcmp(Ctx *);
void imp_memcpy(Ctx *);
void imp_sincosf(Ctx *);
void leaf_@_ZNK19SpritePipelineState10setTextureER16PipelineBindingsPK11VideoBitmapPK13VideoBitmap3D12SamplingMode(Ctx *, u64, u64, u64, u64);
}
namespace {
// at: the batch just drawn, drawn: the quads so far, more: of the last batch
void from_list(Ctx *c, u64 sp, u64 last, u64 &at, u64 &drawn, u64 &more) {
  const u64 batch = at, graphics = MEM(U64, MEM(U64, MEM(U64, @global, 0), 88), 8), pipeline = MEM(U64, sp, 112);
  const u64 texture = MEM(U64, batch, 0), slots = MEM(U64, graphics, 408), kept[] = {c->x[0], c->x[1], c->x[2], c->x[3]};
  u64 slot = slots;
  const u64 slots_end = MEM(U64, graphics, 416);
  while (slot != slots_end && MEM(U64, slot, 0) != texture) slot += 32;
  // kinds of batches whose shader takes nothing else from the texture
  if (slot != slots_end && 1 << (MEM(U8, batch, 18) & 31) & 0x13 && MEM(U64, graphics, 16) == pipeline && !MEM(U32, texture, 52) &&
      MEM(U32, texture, 44) - 14 >= 2) {
    for (u64 next = batch + 40; next != last; next += 40) {
      const u64 to = MEM(U64, next, 0);
      const u32 count = MEM(U32, next, 20);
      // bytes 19, 30, 31 and from 33 on are padding
      if (MEM(U64, next, 8) != MEM(U64, batch, 8) || (MEM(U32, next, 16) ^ MEM(U32, batch, 16)) & 0xffffff ||
          MEM(U32, next, 24) != MEM(U32, batch, 24) || MEM(U16, next, 28) != MEM(U16, batch, 28) || MEM(U8, next, 32) != 1 ||
          !count || MEM(U32, to, 52) || MEM(U32, to, 44) - 14 < 2)
        break;
      if (at == batch) {
        c->x[0] = 0x84c0 + (i32)MEM(I8, MEM(U64, pipeline, 144) + (slot - slots) / 32, 0);
        imp_glActiveTexture(c);
      }
      c->x[0] = 0xde1;
      c->x[1] = MEM(U32, to, 56);
      imp_glBindTexture(c);
      c->x[0] = MEM(U32, MEM(U64, graphics, 1176), 108);
      c->x[1] = count * 6;
      c->x[2] = 0x1405;
      c->x[3] = (u64)(u32)drawn * 24;
      imp_glDrawElements(c);
      MEM(U64, graphics, 776) += 1;
      MEM(U64, slot, 0) = to;
      MEM(U32, slot, 16) = MEM(U32, to, 8);
      at = next;
      drawn = (u32)drawn + count;
      more = (u32)more + count;
    }
    if (at != batch) {
      c->x[0] = 0x84bf + MEM(U32, graphics, 1228);
      imp_glActiveTexture(c);
    }
    for (u32 i = 0; i < 4; ++i) c->x[i] = kept[i];
  }
}
}
template <u64 F> void call(Ctx *c) { guest_call(c, F); }
#define PUT MEM
COPIES
extern "C" void wrap__ZN16DrawCommandBatch17flushSpritesBatchEb(Ctx *c, Fn *) { call<@_ZN16DrawCommandBatch17flushSpritesBatchEb>(c); }
