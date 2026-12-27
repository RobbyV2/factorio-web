// The updates of nests and units, once for the helper and once for the tick thread
#ifdef OWNER
#define UPDATE(name) template <> void call<name>(Ctx *c)
#define CALL(name) CALL_RET(call<name>(c);, 0)
#define IMPORT(name) CALL_RET(own_##name(c);, 0)
#define THROUGH(f) CALL_RET(indirect(c, f);, 0)
#define ALONE OUT
#define WILD (void)MEM(U64, 1ull << 40, 0)
#define LOOP if (halted()) { OUT; }
#define CURSOR OWNER.cursor
#define ACTIVE OWNER.at.kept.active
#define POLLUTING OWNER.at.kept.polluting
#else
#define PUT MEM
#define LOOK_MEM MEM
#define READ_MEM MEM
#define UPDATE(name) template <> void real<name>(Ctx *c)
#define CALL(name) real<name>(c)
#define IMPORT(name) imp_##name(c)
#define THROUGH(f) if (f == FOUND) real<FOUND>(c)
#define ALONE
#define WILD (void)0
#define LOOP
#define CURSOR MEM(U64, MAP, 0x80)
#define ACTIVE MEM(U32, MAP, 0x88)
#define POLLUTING MEM(U32, MAP, 0x8c)
#endif
UPDATE(DRAW) {
  const u64 r = MEM(U64, RANDOM, 0) * 6364136223846793005 + 1442695040888963407;
  PUT(U64, RANDOM, 0) = r;
  c->x[0] = r >> 31;
}
UPDATE(UNLINK) {
  const u64 node = c->x[0], next = READ_MEM(U64, node, 0), prev = READ_MEM(U64, node, 8);
  if (CURSOR == node) CURSOR = next;
  PUT(U64, next, 8) = prev;
  PUT(U64, prev, 0) = next;
  PUT(U64, node, 0) = node;
  PUT(U64, node, 8) = node;
}
UPDATE(LINK) {
  const u64 node = c->x[0], head = c->x[1], prev = READ_MEM(U64, head, 8);
  PUT(U64, node, 0) = head;
  PUT(U64, node, 8) = prev;
  PUT(U64, prev, 0) = node;
  PUT(U64, head, 8) = node;
}
// Before the first of a list, as a unit does that is updated every tick from now on
UPDATE(FRONT) {
  const u64 node = c->x[0], next = READ_MEM(U64, c->x[1], 0), prev = READ_MEM(U64, next, 8);
  PUT(U64, node, 0) = next;
  PUT(U64, node, 8) = prev;
  PUT(U64, prev, 0) = node;
  PUT(U64, next, 8) = node;
}
UPDATE(CREATE) {
  const u64 home = c->x[0];
  c->x[0] = SIZE;
  IMPORT(malloc);
  const u64 e = c->x[0], id = READ_MEM(U64, NAMES, 0);
  c->x[1] = 0, c->x[2] = SIZE;
  IMPORT(memset);
  PUT(U64, NAMES, 0) = id + 1;
  PUT(U64, e, ID) = id;
  PUT(U64, e, HOME) = home;
  PUT(U64, e, CALLED) = id % 16 ? FOUND : UNSEEN;
  c->x[0] = e + NODE, c->x[1] = home;
  CALL(LINK);
  ACTIVE += 1;
  POLLUTING += 1;
}
UPDATE(DESTROY) {
  const u64 e = c->x[0];
  c->x[0] = e + NODE;
  CALL(UNLINK);
  if (!MEM(U64, e, ASLEEP)) ACTIVE -= 1;
  POLLUTING -= 1;
  c->x[0] = MEM(U64, e, BUFFER);
  IMPORT(free);
  c->x[0] = e;
  IMPORT(free);
}
UPDATE(SLEEP) {
  const u64 e = c->x[0];
  c->x[0] = e + NODE;
  CALL(UNLINK);
  ACTIVE -= 1;
  PUT(U64, e, ASLEEP) = 1;
  c->x[0] = e + NODE, c->x[1] = SLEEPERS;
  CALL(LINK);
}
UPDATE(WAKE) {
  const u64 node = MEM(U64, SLEEPERS, 0), e = node - NODE;
  if (node == SLEEPERS) return;
  c->x[0] = node;
  CALL(UNLINK);
  ACTIVE += 1;
  PUT(U64, e, ASLEEP) = 0;
  c->x[0] = node, c->x[1] = MEM(U64, e, HOME);
  CALL(LINK);
}
UPDATE(FOUND) {
  const u64 e = c->x[0];
  PUT(U64, e, VALUE) = MEM(U64, e, VALUE) + 0x1234567;
}
// x0 the entity, x1 the head of its list, x2 where the cursor is
UPDATE(ENTITY) {
  const u64 e = c->x[0], head = c->x[1];
  here = head & -sizeof worlds[0];
  pace();
  CALL(DRAW);
  const u64 r = c->x[0], bits = r >> 8;
  u64 value = MEM(U64, e, VALUE) * 31 + r, block = MEM(U64, e, BUFFER);
  if (bits % 4 == 0) {
    c->x[0] = block;
    IMPORT(free);
    const u64 size = 16 + (r >> 12) % 200;
    c->x[0] = size;
    IMPORT(malloc);
    block = c->x[0];
    PUT(U64, e, BUFFER) = block;
    PUT(U64, e, LENGTH) = size;
    c->x[1] = r, c->x[2] = size;
    IMPORT(memset);
  } else if (block) {
    const u64 length = MEM(U64, e, LENGTH);
    value += MEM(U8, block, (r >> 12) % length);
    PUT(U16, block, (r >> 14) % (length - 1)) = (u16)value;
  }
  if (bits % 16 == 1) value ^= LOOK_MEM(U64, WEATHER, (r >> 16) % 4 * 8);
  if (bits % 16 == 12) {
    // a herd whose members the machines replace
    for (u64 at = READ_MEM(U64, HERD, 0); at != HERD; at = READ_MEM(U64, at, 0)) {
      LOOP;
      value += MEM(U64, READ_MEM(U64, at, 8), 0);
    }
  }
  if (bits % 128 == 45) {
    const u64 tide = LOOK_MEM(U64, TIDES, (r >> 16) % 4 * 8);
    PUT(U32, TIDES, (r >> 16) % 8 * 4) = (u32)(tide * 7 + value);
    value += tide;
  }
  if (bits % 256 == 2) PUT(U64, SIGNALS, (r >> 16) % 4 * 8) = value;
  if (bits % 16 == 11) value += READ_MEM(U64, ROADS, (r >> 16) % 8 * 8);
  if (bits % 32 == 21) PUT(U32, ROADS, (r >> 16) % 16 * 4) = (u32)value;
  if (bits % 1024 == 77) WILD;
  if (bits % 1024 == 3) {
    ALONE;
    PUT(U64, SECRET, 0) = MEM(U64, SECRET, 0) + value;
  }
  PUT(U64, e, VALUE) = value;
  const u64 next = READ_MEM(U64, e, NODE), before = READ_MEM(U64, e, NODE + 8);
  if (bits % 32 == 4 && next != head) PUT(U32, next - NODE, VALUE + 4) = (u32)value;
  if (bits % 32 == 5) {
    c->x[0] = e;
    THROUGH(MEM(U64, e, CALLED));
  }
  switch (bits % 64) {
  case 6: c->x[0] = head; CALL(CREATE); break;
  case 7: case 17: c->x[0] = UNITS; CALL(CREATE); break;
  case 8: case 9: c->x[0] = e; CALL(SLEEP); break;
  case 10: case 11: case 12: CALL(WAKE); break;
  case 13: if (next != head) { c->x[0] = next - NODE; CALL(SLEEP); } break;
  case 14: if (before != head) { c->x[0] = before - NODE; CALL(DESTROY); } break;
  case 15: if (next != head) { c->x[0] = next - NODE; CALL(DESTROY); } break;
  case 16: c->x[0] = e; CALL(DESTROY); break;
  case 18: case 19:
    c->x[0] = e + NODE;
    CALL(UNLINK);
    c->x[0] = e + NODE, c->x[1] = head;
    CALL(FRONT);
    break;
  }
}
#undef UPDATE
#undef CALL
#undef IMPORT
#undef THROUGH
#undef ALONE
#undef WILD
#undef LOOP
