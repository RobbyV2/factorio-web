#include "rt.h"
extern "C" {
void fork_ahead(void);
int fork_fits(void);

void wrap__ZN8Scenario10updateStepEv(Ctx *c, Fn *real) {
  const u64 scenario = c->x[0];
  real(c);
  MEM(U8, scenario, 1900) = fork_fits();
  const u64 map = MEM(U64, scenario, 1856), tick = MEM(U64, map, 392);
  if (MEM(U64, scenario, 1912) || MEM(U64, scenario, 1880) || (MEM(U8, map, 10) & 1)) return;
  const u64 interval = 3600 * (u64)MEM(U32, MEM(U64, MEM(U64, @global, 0), 576), 824);
  if (interval && tick / interval != (tick + 300) / interval) fork_ahead();
}
}
