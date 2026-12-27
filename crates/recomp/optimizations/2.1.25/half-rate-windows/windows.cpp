// A view into the world uses a fresh queue even when the window stays open.
#include "rt.h"

namespace {
u32 stale;

void ends(Ctx *c, Fn *real) {
  __atomic_store_n(&stale, 1, __ATOMIC_SEQ_CST);
  real(c);
}
}

extern "C" {
void wrap__ZN11GuiRenderer7prepareEv(Ctx *c, Fn *real) {
  static bool painted;
  const bool in_game = c->x[30] == @_ZN8MainLoop7prepareEv + 0x2f2c && MEM(U64, MEM(U64, @global, 0), 104);
  const bool changed = __atomic_exchange_n(&stale, 0, __ATOMIC_SEQ_CST);
  const bool again = in_game && painted && !changed;
  painted = in_game && !again;
  if (!again) real(c);
}
void wrap__ZN10InputState6updateERK5Event(Ctx *c, Fn *real) {
  const u32 mouse_moved = 5;
  if (MEM(U32, c->x[1], 0) != mouse_moved) return ends(c, real);
  real(c);
}
void wrap__ZN11GuiRenderer17acknowledgeResizeEss(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN4agui6WidgetD2Ev(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN19GameViewWidgetLogic14renderGameViewERN4agui6WidgetERKNS0_10PaintEventERKNS0_5PointER36GarbageCollectableEngineFramebuffers21RendererAndParametersb(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN11WrappedFontD2Ev(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN17VideoBitmapOpenGLD0Ev(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN17VideoBitmapOpenGLD2Ev(Ctx *c, Fn *real) { ends(c, real); }
void wrap__ZN17VideoBitmapOpenGL8swapWithER11VideoBitmap(Ctx *c, Fn *real) { ends(c, real); }
}
