#include "../../optimizations/2.1.25/belt-queues/belts.cpp"

namespace {
u64 group[40][9], list[40], manager[25], output[24][7];
u32 order[40], used, calls;

void check(bool ok) { if (!ok) __builtin_trap(); }

void prepare(Ctx *c) {
  manager[6] = manager[5] + sizeof(list); // one group added in prepare
  manager[17] = address(output);
  manager[18] = manager[17] + 56 * c->x[2];
  manager[24] = 0;
}

void update(Ctx *c) {
  const u64 m = c->x[0], first = MEM(U64, m, 40);
  check(c->x[1] == 3 && MEM(U64, m, 8) == manager[1]);
  const u64 base = manager[17] + 56 * 8 * calls;
  check(MEM(U64, m, 136) == base);
  check(MEM(U64, m, 144) == base + 56 * (m == address(manager) ? 4 : 8));
  ++calls;
  for (u64 at = first; at < MEM(U64, m, 48); at += 8) {
    const u32 i = MEM(U32, MEM(U64, at, 0), 56);
    check(used < 40 && (at == first || order[used - 1] < i));
    order[used++] = i;
  }
  c->x[0] = c->x[1] = 0;
}

void run(u32 n) {
  used = calls = 0;
  manager[1] = 123;
  manager[5] = address(list);
  manager[6] = manager[5] + sizeof(list) - 8;
  Ctx c{};
  c.x[0] = address(manager);
  c.x[2] = n;
  wrap__ZN20TransportLineManager7prepareE7MapTickj(&c, prepare);
  if (n == 8) {
    u64 other[25]{};
    other[5] = manager[5];
    other[6] = manager[6];
    Ctx scene{};
    scene.x[0] = address(other);
    scene.x[2] = 8;
    wrap__ZN20TransportLineManager7prepareE7MapTickj(&scene, [](Ctx *s) { check(s->x[2] == 8); });
    wrap__ZN20TransportLineManager6finishEv(&scene, [](Ctx *) {});
    check(active == address(manager));
  }
  c.x[1] = 3;
  wrap__ZN20TransportLineManager6updateEj(&c, update);
  c.x[0] = address(manager);
  wrap__ZN20TransportLineManager6finishEv(&c, [](Ctx *) {});
  check(used == 40 && !active);
}
}

extern "C" void test() {
  for (u32 i = 0; i < 40; ++i) {
    list[i] = address(group[i]);
    group[i][7] = i;
    group[i][8] = i == 32 || i == 39 ? 800 : i == 7 || i == 8 ? 40 : 1;
  }
  run(8);
  check(calls == 3 && order[0] == 32 && order[1] == 39 && order[2] == 7 && order[3] == 8);
  for (u32 i = 0, k = 4; i < 40; ++i)
    if (group[i][8] == 1) check(order[k++] == i);
  run(4);
  check(calls == 1 && manager[18] == manager[17] + 4 * 56);
  for (u32 i = 0; i < 40; ++i) check(order[i] == i);
}
