#include "rt.h"
extern "C" void f_@_ZNK11SmokeSource11createSmokeER7SurfaceRK11MapPositionRK15RealOrientationj20SmokeCreationOptions(Ctx *);
extern "C" void f_@_ZNK17PumpRailConnector34getFluidWagonPositionVariationDataERK10FluidWagon(Ctx *);
namespace {
constexpr u32 NODE = 0xb8, NONE = ~0u, AHEAD = 32, LEAST = 16;
constexpr u64 ALL = ~0ull; // the share of a boiler that has the water to itself
#define WORD(T, a, k) (*(T *)M((a) + (k)))
#define F(a, k) WORD(F64, a, k)
f32 S(u64 a, u32 k) { return __builtin_bit_cast(f32, WORD(U32, a, k)); }
// Asks for a line before it is used.
void touch(u64 a) { (void)__atomic_load_n((volatile u8 *)M(a), __ATOMIC_RELAXED); }
f64 trunc(f64 x) { return __builtin_elementwise_trunc(x); }
f64 whole(f64 x) { return round64(trunc(x), x); }
f64x2 trunc(f64x2 x) { return __builtin_elementwise_trunc(x); }
f64x2 pick(i64x2 m, f64x2 a, f64x2 b) { return (f64x2)(((i64x2)a & m) | ((i64x2)b & ~m)); }

bool off; // no memory: the game's loops go on alone
template <class T> struct Array {
  T *at;
  u32 n, cap;
  T &operator[](u32 i) { return at[i]; }
  bool room(u32 m) {
    if (m <= cap) return true;
    const u32 more = m + m / 2 + 64;
    T *const p = (T *)__builtin_realloc(at, more * sizeof(T));
    if (!p) return !(off = true);
    at = p, cap = more;
    return true;
  }
  void add(const T &v) { if (room(n + 1)) at[n++] = v; }
};

enum : u8 { STALE, READY, GAME }; // to be read, for the batch, for the game's code
struct Row { u64 entity, energy, from, to; u32 kind; u16 filter; u8 state, rails; bool rest, placed; };

// What entities share. The first KEY bytes tell one from another, next is the next one nobody uses.
struct Group { // generators of one tank and prototype
  static constexpr u32 KEY = 32;
  u64 tank, proto, force, quality;
  u32 users, next, first, end, root;
  bool mixed, rest, order; // a generator of another kind at the tank; nothing to clear; one after the other
  u8 way;
  f64 most, need, power, goal, scale;
  u64 fluid, slot;
};
struct Kettle { // boilers of one inlet
  static constexpr u32 KEY = 56;
  u64 water, proto, force, quality, heat, volume, chosen;
  u32 users, next, tick;
  u16 product;
  u8 way;
  f32 top;
  f64 part, warm, yield, most;
  u64 used, made;
};
struct Drive { // pumps of one prototype, quality and direction
  static constexpr u32 KEY = 24;
  u64 look, proto, quality;
  u32 users, next;
  f64 most, cost, scale;
  f32 limit, speed, count;
  bool gravity;
};
enum : u8 { REST, BATCH, PLAY };
struct Member { u32 energy, entity; }; // addresses, a sixteenth

enum : u32 { BOILER, GENERATOR, PUMP };
constexpr u32 HEAD[] = {0x580, 0x5d8, 0x11e0};
struct List {
  u64 end, map; // the node that ends the game's list
  u32 kind, holes, spare;
  Array<Row> rows; // the first of the list last: the game adds in front
  Array<u32> stale;
  Array<Group> groups;
  Array<Kettle> kettles;
  Array<Drive> drives;
  Array<Member> members; // of the groups, in pairs, by the address of their energy
  Array<u32> place, before, odd, which, turns;
  Array<u64> marks;
  bool regroup;
} lists[64];
u32 list_count, tick;
Ctx *owner; // the thread that updates them
bool strange; // another one changed something
bool scripted; // a script ran during a batch and may have changed anything

template <class T> u64 name(u32 list, const T &k) {
  u64 h = list + 1;
  for (u32 i = 0; i < T::KEY / 8; ++i) h = (h ^ ((const u64 *)&k)[i]) * 0x9e3779b97f4a7c15ull, h ^= h >> 29;
  return h | 1;
}
// Finds an entity's row, a group by its contents, the first group of a tank. Entries stay when these go, so who finds
// one compares what it leads to.
struct Place { u64 key; u32 list, at; } *places;
u32 place_count, place_cap;
Place *find(u64 key) {
  for (u32 i = key * 0x9e3779b97f4a7c15ull >> 40; place_cap; ++i) {
    Place &p = places[i & (place_cap - 1)];
    if (p.key == key) return &p;
    if (!p.key) break;
  }
  return nullptr;
}
void put(const Place &v);
template <class T> void put_all(u32 list, Array<T> &known) {
  for (u32 i = 0; i < known.n; ++i) if (known[i].users) put({name(list, known[i]), list, i});
}
void put(const Place &v) {
  if (2 * place_count >= place_cap) {
    u32 live = 0, cap = 4096;
    for (u32 i = 0; i < list_count; ++i) live += lists[i].rows.n + 2 * (lists[i].groups.n + lists[i].kettles.n + lists[i].drives.n);
    while (cap < 4 * live) cap *= 2;
    Place *const p = (Place *)__builtin_calloc(cap, sizeof(Place));
    if (!p) { off = true; return; }
    __builtin_free(places);
    places = p, place_cap = cap, place_count = 0;
    for (u32 i = 0; i < list_count; ++i) {
      List &l = lists[i];
      for (u32 k = 0; k < l.rows.n; ++k) if (l.rows[k].entity) put({l.rows[k].entity, i, k});
      put_all(i, l.groups), put_all(i, l.kettles), put_all(i, l.drives);
      l.regroup = true; // its tanks
    }
  }
  for (u32 i = v.key * 0x9e3779b97f4a7c15ull >> 40;; ++i) {
    Place &p = places[i & (place_cap - 1)];
    if (p.key && p.key != v.key) continue;
    place_count += !p.key;
    p = v;
    return;
  }
}
u32 number(const List &l) { return &l - lists; }

template <class T> void join(List &l, Array<T> &known, Row &r, const T &k) {
  const u32 list = number(l);
  const u64 key = name(list, k);
  const Place *const p = find(key);
  u32 at = p ? p->at : NONE;
  if (!p || p->list != list || at >= known.n || !known[at].users || __builtin_memcmp(&known[at], &k, T::KEY)) {
    if (l.spare != NONE) at = l.spare, l.spare = known[at].next, known[at] = k;
    else at = known.n, known.add(k);
    if (!off) put({key, list, at});
  }
  if (off) return;
  ++known[at].users;
  r.kind = at;
}
template <class T> void part(List &l, Array<T> &known, Row &r) {
  if (r.kind == NONE) return;
  if (!--known[r.kind].users) known[r.kind].next = l.spare, l.spare = r.kind;
  r.kind = NONE;
}
void part(List &l, Row &r) {
  if (l.kind == GENERATOR) part(l, l.groups, r);
  else if (l.kind == BOILER) part(l, l.kettles, r);
  else part(l, l.drives, r);
}

// Read what an entity looks up in every update and what stays until a function wrapped below changes it. False: a kind
// for the game's code.
u64 tank(u64 segment, u64 own) { return segment ? segment + 24 : own; }
bool read_generator(List &l, Row &r) {
  const u64 g = r.entity, proto = WORD(U64, g, 72), out = WORD(U64, g, 480);
  r.energy = WORD(U64, g, 488), r.from = tank(WORD(U64, g, 384), g + 224), r.to = out ? tank(WORD(U64, out, 168), out + 8) : 0;
  if (out || WORD(U8, proto, 0x1f81) || S(r.energy, 20) != 0 || WORD(U64, WORD(U64, proto, 0), 448) != @_ZNK18GeneratorPrototype18maximumPowerOutputE2IDI16QualityPrototypehE) return false;
  join(l, l.groups, r, Group{r.from, proto, WORD(U64, g, 152), WORD(U8, g, 145)});
  return true;
}
bool read_boiler(List &l, Row &r) {
  const u64 b = r.entity, proto = WORD(U64, b, 72), source = WORD(U64, b, 744), inlet = WORD(U64, b, 384);
  r.energy = source, r.from = tank(inlet, b + 224), r.to = tank(WORD(U64, b, 648), b + 488);
  if (WORD(U64, source, 0) != @_ZTV16HeatEnergySource + 16 || WORD(U32, proto, 13756) != 1 || S(source, 20) != 0 || WORD(U8, source, 17) == 2 || r.from == r.to) return false;
  join(l, l.kettles, r, Kettle{r.from, proto, WORD(U64, b, 152), WORD(U8, b, 145), WORD(U64, WORD(U64, source, 32), 0), inlet ? WORD(U64, b, 240) : ALL, WORD(U16, b, 512)});
  return true;
}
f64 quality(u64 q) { return fcvt64(S(WORD(U64, WORD(U64, @_ZN13PrototypeListI16QualityPrototypeE16indexToPrototypeE, 0) + (q << 3), 0), 880)); }
bool rail(u64 side) {
  for (u64 t = WORD(U64, side, 0); t != WORD(U64, side, 8); t += 32) if (WORD(U64, t, 8)) return true;
  return false;
}
bool read_pump(List &l, Row &r) {
  const u64 p = r.entity, proto = WORD(U64, p, 72);
  r.energy = WORD(U64, p, 504), r.to = tank(WORD(U64, p, 408), p + 248), r.from = r.rails = 0, r.filter = WORD(U16, p, 272);
  bool plain = WORD(U64, r.energy, 0) == @_ZTV20ElectricEnergySource + 16 && S(r.energy, 20) == 0 && WORD(U8, r.energy, 17) != 2 && !(WORD(U16, WORD(U64, p, 240), 110) & 4);
  for (u32 k = 0; k < 2; ++k) {
    const u64 side = p + 528 + 176 * k;
    if (rail(side)) r.rails |= 1 << k;
    else plain &= !WORD(U64, side, 32) && !WORD(U8, side, 65) && !WORD(U64, side, 56);
  }
  for (u64 e = WORD(U64, p, 488); e != WORD(U64, p, 496); e += 16) {
    const u64 box = WORD(U64, e, 0);
    if (!(WORD(U8, e, 10) & 4) || WORD(U8, e, 11) != 1 || !box) continue;
    if (r.from) plain = false;
    r.from = tank(WORD(U64, box, 168), box + 8);
  }
  if (!plain || r.from == r.to) return false;
  u64 look = proto + 7256;
  if (const u64 way = look + (WORD(U8, p, 512) >> 1 & 7) * 40; !(WORD(U8, proto, 7576) & 1) && WORD(U64, way, 0) != WORD(U64, way, 8)) look = way;
  const f64 q = quality(WORD(U8, p, 145));
  Drive d{look, proto, WORD(U8, p, 145)};
  d.most = whole(fmul64(q, (f64)(i64)WORD(U64, proto, 7208))), d.cost = F(proto, 7216), d.scale = q, d.gravity = WORD(U8, proto, 7248) == 1;
  d.limit = S(look, 24), d.speed = S(look, 28), d.count = (f32)WORD(U16, look, 36);
  join(l, l.drives, r, d);
  return true;
}

alignas(16) u8 nobody[640]; // the second of a pair where a group's number is odd: it has energy and asks for none
void place(List &l, u32 i) {
  Row &r = l.rows[i];
  const u32 k = l.groups[r.kind].end++;
  l.members[k] = {(u32)(r.energy >> 4), (u32)(r.entity >> 4)}, l.place[k] = i, r.placed = true;
}
// Lines the generators up again: those that stay in their old order, those just read behind them.
void regroup(List &l) {
  const u32 list = number(l);
  u32 at;
  do { // again if the places had to grow and lost the tanks
    l.regroup = false, at = 0;
    for (u32 g = 0; g < l.groups.n; ++g) {
      Group &q = l.groups[g];
      q.first = q.end = at, at += q.users + 1 & ~1u, q.root = NONE, q.mixed = q.rest = false;
    }
    for (u32 g = 0; g < l.groups.n && !off; ++g) {
      Group &q = l.groups[g];
      if (!q.users) continue;
      const Place *const p = find(q.tank);
      if (p && p->list == list && p->at < g && l.groups[p->at].root == p->at && l.groups[p->at].tank == q.tank) q.root = p->at;
      else q.root = g, put({q.tank, list, g});
    }
  } while (l.regroup && !off);
  const auto last = l.place;
  l.place = l.before, l.before = last, l.place.n = 0;
  if (off || !l.members.room(at) || !l.place.room(at) || !l.which.room(l.rows.n) || !l.marks.room(l.rows.n / 64 + 1)) return;
  l.place.n = at;
  while (l.marks.n <= l.rows.n / 64) l.marks[l.marks.n++] = 0;
  auto stays = [&](u32 i, u8 state) {
    if (i == NONE) return false;
    Row &r = l.rows[i];
    return r.placed = r.entity && r.state == state;
  };
  for (u32 k = 0; k < l.before.n; ++k) if (stays(l.before[k], READY)) place(l, l.before[k]);
  u32 n = 0;
  for (u32 k = 0; k < l.odd.n; ++k) if (stays(l.odd[k], GAME)) l.odd[n++] = l.odd[k];
  l.odd.n = n;
  // By the address of their energy: that is how these lie in memory.
  for (u32 gap = l.stale.n / 2; gap; gap /= 2)
    for (u32 i = gap; i < l.stale.n; ++i) {
      const u32 v = l.stale[i];
      u32 k = i;
      for (; k >= gap && l.rows[l.stale[k - gap]].energy > l.rows[v].energy; k -= gap) l.stale[k] = l.stale[k - gap];
      l.stale[k] = v;
    }
  for (u32 k = 0; k < l.stale.n; ++k) {
    Row &r = l.rows[l.stale[k]];
    if (!r.entity || r.placed) continue;
    if (r.state == READY) place(l, l.stale[k]);
    else l.odd.add(l.stale[k]), r.placed = true;
  }
  F((u64)(__UINTPTR_TYPE__)nobody, 32) = 0x1p1000;
  for (u32 g = 0; g < l.groups.n; ++g) if (const u32 end = l.groups[g].end; end & 1) l.members[end] = {(u32)((u64)(__UINTPTR_TYPE__)nobody >> 4), (u32)((u64)(__UINTPTR_TYPE__)nobody >> 4)}, l.place[end] = NONE;
  for (u32 k = 0; k < 2 * l.odd.n; ++k) {
    const Row &r = l.rows[l.odd[k / 2]];
    const u64 t = k & 1 ? r.from : r.to;
    if (const Place *const p = find(t); p && p->list == list && p->at < l.groups.n && l.groups[p->at].root == p->at && l.groups[p->at].tank == t) l.groups[p->at].mixed = true;
  }
}

// Reads the rows marked since the last time.
void renew(List &l) {
  for (u32 k = 0; k < l.stale.n && !off; ++k) {
    if (k + 8 < l.stale.n)
      if (const u64 e = l.rows[l.stale[k + 8]].entity) touch(e + 72), touch(e + 145), touch(e + 384), touch(e + 488);
    Row &r = l.rows[l.stale[k]];
    if (!r.entity || r.state != STALE) continue;
    part(l, r);
    r.rest = false;
    r.state = (l.kind == GENERATOR ? read_generator(l, r) : l.kind == BOILER ? read_boiler(l, r) : read_pump(l, r)) ? READY : GAME;
    l.regroup = true;
  }
  if (l.kind == GENERATOR && l.regroup && !off) regroup(l);
  l.stale.n = 0;
}
void squeeze(List &l) {
  u32 n = 0;
  if (!l.which.room(l.rows.n)) return;
  for (u32 i = 0; i < l.rows.n; ++i) {
    if (!l.rows[i].entity) { l.which[i] = NONE; continue; }
    l.which[i] = n;
    if (n != i) l.rows[n] = l.rows[i], put({l.rows[n].entity, number(l), n});
    ++n;
  }
  l.rows.n = n, l.holes = 0;
  Array<u32> *const all[] = {&l.place, &l.odd, &l.stale};
  for (Array<u32> *const a : all) {
    u32 m = 0;
    for (u32 k = 0; k < a->n; ++k) if (const u32 i = (*a)[k] == NONE ? NONE : l.which[(*a)[k]]; i != NONE) (*a)[m++] = i;
    a->n = m;
  }
  l.regroup = true;
}

void mark(List &l, u32 i) {
  Row &r = l.rows[i];
  if (r.state != STALE) r.state = STALE, l.stale.add(i);
}
Row *known(u64 entity, List *&l, u32 &i) {
  const Place *const p = entity ? find(entity) : nullptr;
  if (!p) return nullptr;
  l = &lists[p->list], i = p->at;
  return i < l->rows.n && l->rows[i].entity == entity ? &l->rows[i] : nullptr;
}
void changed(u64 entity) {
  List *l;
  u32 i;
  if (known(entity, l, i)) mark(*l, i);
}
// A box has another segment or other links: its own entity and the pumps beside it look things up again.
void changed_box(u64 box) {
  changed(WORD(U64, box, 0));
  for (u64 e = WORD(U64, box, 248); e != WORD(U64, box, 256); e += 16) if (const u64 other = WORD(U64, e, 0)) changed(WORD(U64, other, 0));
}
void add(List &l, u64 entity) {
  put({entity, number(l), l.rows.n});
  l.stale.add(l.rows.n), l.rows.add({entity, 0, 0, 0, NONE});
}
void gone(u64 entity) {
  List *l;
  u32 i;
  Row *const r = known(entity, l, i);
  if (!r) return;
  part(*l, *r);
  r->entity = 0, l->regroup = true, ++l->holes;
}
void attached(u64 entity) {
  gone(entity); // over the border of a chunk it goes to the front without leaving first
  const u64 end = WORD(U64, entity, NODE + 8);
  for (u32 i = 0; i < list_count; ++i) if (lists[i].end == end) add(lists[i], entity);
}

// The loop of EntityOrderList::update that runs, where it keeps the next node, and the updates it did not count
struct Loop {
  Ctx *c;
  u64 lists, cursor;
  u32 more[3];
} *loop;

void forget(List &l) {
  l.rows.n = l.stale.n = l.groups.n = l.kettles.n = l.drives.n = l.place.n = l.odd.n = l.holes = 0;
  l.spare = NONE;
}
// The rows of a list, up to date; none for a short one
List *follow(Ctx *c, u32 kind, u64 end) {
  if (__atomic_exchange_n(&strange, false, __ATOMIC_ACQ_REL) || owner != c) {
    for (u32 i = 0; i < list_count; ++i) lists[i].end = 0, forget(lists[i]);
    owner = c;
  }
  List *l = nullptr;
  for (u32 i = 0; i < list_count && !l; ++i) if (lists[i].end == end) l = &lists[i];
  if (l) {
    u32 first = l->rows.n, last = 0;
    while (first && !l->rows[first - 1].entity) --first;
    while (last < first && !l->rows[last].entity) ++last;
    if (!first || l->rows[first - 1].entity + NODE != WORD(U64, end, 0) || l->rows[last].entity + NODE != WORD(U64, end, 8)) l->end = 0, forget(*l), l = nullptr;
  }
  if (!l) {
    u32 n = 0;
    for (u64 e = WORD(U64, end, 0); e != end && n < LEAST; e = WORD(U64, e, 0)) ++n;
    if (n < LEAST) return nullptr;
    for (u32 i = 0; i < list_count && !l; ++i) if (!lists[i].end || lists[i].holes == lists[i].rows.n) l = &lists[i];
    if (!l) {
      if (list_count == sizeof lists / sizeof *lists) return nullptr;
      l = &lists[list_count++];
    }
    forget(*l);
    l->end = end, l->kind = kind, l->map = WORD(U64, c->x[0], 120);
    for (u64 e = WORD(U64, end, 8); e != end && !off; e = WORD(U64, e, 8)) add(*l, e - NODE);
  }
  if (l->holes > 64 && l->holes > l->rows.n / 8) squeeze(*l);
  if (l->stale.n || l->regroup) renew(*l);
  return off ? nullptr : l;
}

void go_on(List &l, u32 i) {
  while (i && !l.rows[i - 1].entity) --i;
  WORD(U64, loop->cursor, 0) = i ? l.rows[i - 1].entity + NODE : l.end;
}
// The game's update of a row, called as its loop does. False: it threw.
bool play(Ctx *c, Fn *update, List &l, u32 i) {
  const u64 back = c->x[30];
  go_on(l, i);
  c->x[0] = l.rows[i].entity;
  update(c);
  return c->x[30] == back;
}

u64 total(u64 rows, u32 from, u32 id) {
  for (u64 e = WORD(U64, rows, from), z = WORD(U64, rows, from + 8); e != z; e += 16) if (WORD(U16, e, 0) == id) return e + 8;
  return 0;
}
// Totals count in 2^-24. As long as they stay below 2^29 every sum is exact, so the order of additions does not matter.
bool exact(u64 at) {
  const f64 v = F(at, 0) * 0x1p24;
  return v >= 0 && v < 0x1p52 && trunc(v) == v;
}
u64 fluid(u32 id) { return WORD(U64, WORD(U64, @_ZN13PrototypeListI14FluidPrototypeE16indexToPrototypeE, 0) + ((u64)id << 3), 0); }
u64 flows(u64 force, u64 surface) { return WORD(U64, WORD(U64, force, 0x780) + ((u64)WORD(U32, surface, 40) << 5), 8); }

void judge(Group &q, u64 surface) {
  const u64 tank = q.tank, proto = q.proto;
  const u32 id = WORD(U16, tank, 0);
  const f64 t = S(tank, 4);
  q.way = REST, q.most = q.need = 0;
  if ((WORD(U8, tank, 28) & 1) || !id || !(t + 1e-5 >= (f64)S(proto, 0x1fb4) && t + -1e-5 <= (f64)S(proto, 0x1fb8))) return;
  const f64 scale = quality(q.quality);
  q.way = PLAY;
  q.fluid = fluid(id), q.power = fmul64(F(proto, 0x1fc0), scale), q.most = whole(fmul64(scale, (f64)(i64)WORD(U64, proto, 0x1fa8)));
  const f64 warm = fmul64(fmul64(q.most, 0x1p-24), fcvt64(fsub32(S(tank, 4), S(q.fluid, 460))));
  const f64 able = fmul64(fmul64(F(q.fluid, 472), warm), F(proto, 0x1fa0));
  q.goal = able < q.power ? able : q.power, q.scale = WORD(U8, proto, 0x1f82) ? able : q.goal;
  const u64 rows = flows(q.force, surface);
  if (rows && (q.slot = total(rows, 0x418, id)) && exact(q.slot) && q.power > 0 && q.goal == q.goal && q.scale == q.scale && (f64)S(q.fluid, 460) + 1e-4 <= t && q.most >= 1 && q.most < 0x1p36) q.way = BATCH;
}
// Smoke that a generator made, for its turn in the list
struct Puff { f64 before, after; };
Array<Puff> puffs;
void note(List &l, u32 i, const Puff &v) {
  l.marks[i >> 6] |= 1ull << (i & 63), l.which[i] = puffs.n, puffs.at[puffs.n++] = v;
}
void run(List &l, Group &q) {
  const u64 proto = q.proto, first = WORD(U64, proto, 0x1f68), last = WORD(U64, proto, 0x1f70);
  const f64 lo = F(proto, 0x1f88), hi = F(proto, 0x1f90);
  const f32 speed = S(proto, 0x1c44), limit = S(proto, 0x1c40), count = (f32)WORD(U16, proto, 0x1c4c);
  typedef f64 f64x4 __attribute__((vector_size(32)));
  const f64x2 goals = {q.goal, q.goal}, scales = {q.scale, q.scale}, mosts = {q.most, q.most}, powers = {q.power, q.power}, one = {1, 1}, los = {lo, lo}, his = {hi, hi};
  const f32x4 speeds = {speed, speed}, limits = {limit, limit}, counts = {count, count, 1, 1};
  const bool same = q.scale == q.power;
  const u32 end = q.end + 1 & ~1u;
  u64 drawn = 0, flow = 0;
  for (u32 i = q.first; i < end; i += 2) {
    if (!(i - q.first & AHEAD - 1)) for (u32 k = i; k < end && k < i + AHEAD; ++k) {
      const u64 e = (u64)l.members[k].entity << 4;
      touch(((u64)l.members[k].energy << 4) + 32), touch(e + 496), touch(e + 551);
    }
    const u64 a = (u64)l.members[i].energy << 4, b = (u64)l.members[i + 1].energy << 4, e[] = {(u64)l.members[i].entity << 4, (u64)l.members[i + 1].entity << 4};
    const f64x2 x = (f64x2)WORD(V128, a, 32), y = (f64x2)WORD(V128, b, 32), before = {F(e[0], 520), F(e[1], 520)};
    const f64x2 stored = __builtin_shufflevector(x, y, 0, 2), cap = __builtin_shufflevector(x, y, 1, 3);
    f64x2 made = goals - stored;
    const f64x2 part = made / scales, share = same ? part : made / powers, full = made + stored;
    f64x2 used = trunc(part * mosts), after = before + share;
    f32x4 frame = {S(e[0], 512), S(e[1], 512)};
    // A result that is no number leaves both to the game, before anything is written.
    bool odd = broken_f64x2(used + full + after);
    if (__builtin_expect(!odd, 1)) {
      f64x2 pace = pick(share > los, share, los);
      pace = pick(pace < his, pace, his);
      const f32x4 step = __builtin_convertvector((f64x4)__builtin_shufflevector(pace, (f64x2){}, 0, 1, 2, 3), f32x4) * speeds;
      odd = broken_f32x4(step);
      if (__builtin_expect(!odd, 1)) frame += step < limits ? step : limits, odd = broken_f32x4(frame);
    }
    if (__builtin_expect(odd, 0)) {
      for (u32 k = i; k < q.end && k < i + 2; ++k) note(l, l.place[k], {0, -1});
      continue;
    }
    const i64x2 on = made > (f64x2){};
    used = (f64x2)((i64x2)pick(used > one, used, one) & on), made = (f64x2)((i64x2)made & on), after = pick(on, after, before);
    frame = (f32x4)((i32x4)frame & (frame < counts));
    const f64x2 kept = pick(full < cap, full, cap);
    if (on[0]) F(a, 32) = kept[0];
    if (on[1]) F(b, 32) = kept[1];
    for (u32 k = 0; k < 2; ++k) {
      if (on[k]) WORD(U32, e[k], 512) = ((u32x4)frame)[k], F(e[k], 520) = after[k];
      const u64 n = (u64)used[k];
      drawn += n, flow += (u64)(f32)(i64)n;
      WORD(V128, e[k], 496) = (v128)(f64x2){made[k], q.goal}, WORD(V128, e[k], 536) = (v128){n, 0};
    }
    i64x2 smokes = {};
    for (u64 s = first; s != last; s += 96) {
      const f64 rate = S(s, 16), shift = S(s, 20);
      smokes |= trunc((after - shift) * rate) != trunc((before - shift) * rate);
    }
    if (__builtin_expect(__builtin_wasm_any_true_v128((i8x16)smokes), 0))
      for (u32 k = 0; k < 2; ++k) if (smokes[k]) note(l, l.place[i + k], {before[k], after[k]});
  }
  WORD(U64, q.tank, 8) -= drawn;
  F(q.slot, 0) = (f64)(i64)((u64)(F(q.slot, 0) * 0x1p24) + flow) * 0x1p-24;
}
void rest(List &l, Group &q) {
  if (q.rest) return;
  for (u32 i = q.first; i < q.end; ++i) {
    const u64 e = (u64)l.members[i].entity << 4;
    WORD(V128, e, 496) = WORD(V128, e, 536) = (v128){};
  }
  q.rest = true;
}
bool blow(Ctx *c, u64 e, const Puff &v) {
  const u64 proto = WORD(U64, e, 72), back = c->x[30];
  for (u64 s = WORD(U64, proto, 0x1f68); s != WORD(U64, proto, 0x1f70); s += 96) {
    const f64 rate = S(s, 16), shift = S(s, 20);
    const u32 n = (u32)(trunc_s_i64_f64((v.after - shift) * rate) - trunc_s_i64_f64((v.before - shift) * rate));
    for (u32 k = 0; k < n; ++k) {
      const u64 x[] = {s, WORD(U64, e, 112), WORD(U32, e, 80), WORD(U32, e, 84), (u32)WORD(U8, e, 528) << 28, k, 0};
      __builtin_memcpy(c->x, x, sizeof x);
      f_@_ZNK11SmokeSource11createSmokeER7SurfaceRK11MapPositionRK15RealOrientationj20SmokeCreationOptions(c);
      if (c->x[30] != back) return false;
    }
  }
  return true;
}
// Reads ahead what smoke needs: the generators, their chunks, where the next smoke of a chunk goes in its ring.
constexpr u32 PUFFS = 16;
void reach(List &l, u32 from, u32 to) {
  for (u32 k = from; k < to; ++k) if (const u64 e = l.rows[l.turns[k]].entity) touch(e + 72), touch(e + 112), touch(e + 200), touch(e + 528);
  for (u32 k = from; k < to; ++k) if (const u64 e = l.rows[l.turns[k]].entity) touch(WORD(U64, e, 200)), touch(WORD(U64, e, 200) + 5200), touch(WORD(U64, e, 200) + 5216);
  for (u32 k = from; k < to; ++k) if (const u64 e = l.rows[l.turns[k]].entity) {
    const u64 chunk = WORD(U64, e, 200);
    const u32 whole = WORD(U32, chunk, 5208), next = WORD(U32, chunk, 5212) + WORD(U32, chunk, 5216);
    touch(WORD(U64, chunk, 5200) + 32 * (u64)(next < whole ? next : next - whole));
  }
}
u32 generators(Ctx *c, Fn *update, List &l) {
  const u64 surface = WORD(U64, c->x[0], 112);
  puffs.n = 0;
  if (!puffs.room(l.rows.n) || !l.turns.room(l.rows.n)) return 0;
  for (u32 w = 0; w < l.marks.n; ++w) l.marks[w] = 0;
  f64 all = 0;
  for (u32 g = 0; g < l.groups.n; ++g) {
    if (!(g & AHEAD - 1)) for (u32 k = g; k < l.groups.n && k < g + AHEAD; ++k) if (l.groups[k].users) touch(l.groups[k].tank);
    Group &q = l.groups[g], &root = l.groups[q.users ? q.root : g];
    if (!q.users) continue;
    judge(q, surface);
    if (&q == &root) q.order = q.mixed;
    if (root.mixed) q.way = PLAY; // a generator left to the game may fill the tank
    root.order |= q.way == PLAY, root.need = fadd64(root.need, fmul64(q.most, q.users + 1)), all = fadd64(all, fmul64(q.most, q.users));
  }
  // Tanks that may run low are drawn from in the order of the list.
  for (u32 g = 0; g < l.groups.n; ++g) {
    Group &q = l.groups[g];
    if (!q.users) continue;
    const Group &root = l.groups[q.root];
    const u64 held = WORD(U64, q.tank, 8);
    if (q.way == REST) { rest(l, q); continue; }
    q.rest = false;
    if (q.way == BATCH && !root.order && held < 1ull << 52 && (f64)held >= root.need && all < 0x1p52) continue;
    q.way = PLAY;
    for (u32 i = q.first; i < q.end; ++i) note(l, l.place[i], {0, -1});
  }
  for (u32 g = 0; g < l.groups.n; ++g) if (Group &q = l.groups[g]; q.users && q.way == BATCH) run(l, q);
  for (u32 k = 0; k < l.odd.n; ++k) if (l.rows[l.odd[k]].entity) note(l, l.odd[k], {0, -1});
  l.turns.n = 0;
  for (u32 w = l.marks.n; w--;) while (l.marks[w]) {
    const u32 i = w << 6 | 63 - __builtin_clzll(l.marks[w]);
    l.marks[w] &= ~(1ull << (i & 63)), l.turns.at[l.turns.n++] = i;
  }
  for (u32 k = 0; k < l.turns.n; ++k) {
    if (k % PUFFS == 0) reach(l, k, k + PUFFS < l.turns.n ? k + PUFFS : l.turns.n);
    const u32 i = l.turns[k];
    const Puff v = puffs[l.which[i]];
    const u64 e = l.rows[i].entity;
    if (e && !(v.after < v.before ? play(c, update, l, i) : blow(c, e, v))) return l.rows.n - l.holes;
  }
  WORD(U64, loop->cursor, 0) = l.end;
  return l.rows.n - l.holes;
}

void judge(Kettle &k, u64 surface) {
  const u64 water = k.water, proto = k.proto;
  const u32 id = WORD(U16, water, 0);
  const f64 t = S(water, 4);
  k.tick = tick, k.way = REST;
  if ((WORD(U8, water, 28) & 1) || !id || t + 1e-5 < (f64)S(proto, 13764) || t + -1e-5 > (f64)S(proto, 13768)) return;
  k.part = k.volume == ALL ? 1 : fdiv64((f64)(i64)k.volume, (f64)(i64)WORD(U64, water, 16));
  k.way = PLAY, k.used = k.made = 0;
  if (!(k.part > 0 && k.part < 0x1p60)) return;
  k.product = k.chosen ? k.chosen : id;
  const u64 hot = fluid(k.product), cold = fluid(id);
  k.top = S(hot, 464) < S(proto, 13760) ? S(hot, 464) : S(proto, 13760);
  k.warm = fmul64(F(cold, 472), fcvt64(fsub32(k.top, S(water, 4))));
  if (k.warm <= 0) { k.way = REST; return; }
  k.yield = fmul64(k.warm, fdiv64(F(hot, 472), F(cold, 472))), k.most = fmul64(F(proto, 13744), quality(k.quality));
  if (!(k.yield > 0 && k.most > 0)) return;
  if (id != k.product) {
    const u64 rows = flows(k.force, surface);
    if (!rows || !(k.used = total(rows, 0x418, id)) || !(k.made = total(rows, 0x400, k.product))) return;
  }
  k.way = BATCH;
}
// False: a case for the game's code, nothing is written.
bool boil(Row &r, Kettle &k) {
  const u64 steam = r.to, buffer = WORD(U64, r.energy, 32), held = WORD(U64, k.water, 8), filled = WORD(U64, steam, 8), room = WORD(U64, steam, 16) - filled;
  const u32 already = WORD(U16, steam, 0);
  const f64 have = (f64)(i64)held;
  f64 share = trunc(have * 0x1p-24 * k.part * 0x1p24);
  share = share < have ? share : have;
  if (held - 1 >= (1ull << 52) - 1 || filled >= 1ull << 52) return false;
  u64 used = 0, made = 0;
  u16 timer = WORD(U16, r.entity, 784);
  if (!(WORD(U8, steam, 28) & 2) && (!already || already == k.product) && share >= 1 && (i64)room >= 1) {
    const f64 out = trunc(k.yield * (f64)(i64)room), in = trunc(k.warm * share), heat = F(buffer, 96), above = heat - F(k.heat, 176), rate = F(k.heat, 144);
    if (above != above || !(in < 0x1p63 && out < 0x1p63)) return false;
    f64 ask = (out < in ? out : in) * 0x1p-24, got = above > 0 ? above : 0;
    ask = ask < k.most ? ask : k.most;
    got = got < ask ? got : ask, got = got < rate ? got : rate;
    if (got > 0) {
      const f64x2 volume = (f64x2){got, got} / (f64x2){k.warm, k.yield} * 0x1p24;
      const f64 cooler = heat - got;
      if (!fused64(cooler) || !(volume[0] >= 1 && volume[1] >= 1 && volume[0] < 0x1p52 && volume[1] < 0x1p52)) return false;
      used = (u64)volume[0], made = (u64)volume[1];
      if (used >= held || made > room || (already && S(steam, 4) != k.top)) return false;
      if (!already) WORD(U16, steam, 0) = k.product, WORD(U32, steam, 4) = __builtin_bit_cast(u32, k.top), tick += steam != r.entity + 488;
      F(buffer, 96) = cooler;
      if (got > 50) WORD(U16, r.entity, 784) = timer = WORD(U16, k.proto, 13752);
      WORD(U64, k.water, 8) = held - used, WORD(U64, steam, 8) = filled + made;
      if (k.used) F(k.used, 0) = fadd64(F(k.used, 0), (f64)((f32)(i64)used * 0x1p-24f)), F(k.made, 0) = fadd64(F(k.made, 0), (f64)((f32)(i64)made * 0x1p-24f));
    }
  }
  if (r.rest && !used && !timer) return true;
  WORD(V128, r.entity, 792) = (v128){used, made};
  r.rest = !used && !timer;
  if (timer) WORD(U16, r.entity, 784) = timer - 1, ++WORD(U32, r.entity, 788);
  return true;
}
void rest(Row &r) {
  if (r.rest) return;
  const u16 timer = WORD(U16, r.entity, 784);
  WORD(V128, r.entity, 792) = (v128){};
  if (timer) WORD(U16, r.entity, 784) = timer - 1, ++WORD(U32, r.entity, 788);
  r.rest = !timer;
}
// What an update by the game may change of what other boilers judge by: fluid and warmth of its tanks, the rows of the totals
struct Sight {
  u64 from, to, ends[2];
  Sight(const Row &r, u64 surface) {
    const u64 rows = flows(WORD(U64, r.entity, 152), surface);
    from = WORD(U16, r.from, 0) | (u64)WORD(U32, r.from, 4) << 32, to = WORD(U16, r.to, 0) | (u64)WORD(U32, r.to, 4) << 32;
    ends[0] = rows ? WORD(U64, rows, 0x408) : 0, ends[1] = rows ? WORD(U64, rows, 0x420) : 0;
  }
};
u32 boilers(Ctx *c, Fn *update, List &l) {
  const u64 surface = WORD(U64, c->x[0], 112);
  u32 done = 0;
  ++tick;
  for (u32 i = l.rows.n, ahead = i; i--;) {
    if (i < ahead) {
      ahead = i + 1 > AHEAD ? i + 1 - AHEAD : 0;
      for (u32 k = ahead; k <= i; ++k) if (const Row &r = l.rows[k]; r.entity && r.state == READY) {
        touch(r.to + 8), touch(r.energy + 32);
        if (!r.rest) touch(r.entity + 784), touch(r.entity + 807);
      }
      // Heat buffers move: where one is stands with the source.
      for (u32 k = ahead; k <= i; ++k) if (const Row &r = l.rows[k]; r.entity && r.state == READY) touch(WORD(U64, r.energy, 32) + 96);
    }
    Row &r = l.rows[i];
    if (!r.entity) continue;
    ++done;
    if (r.state == READY) {
      Kettle &k = l.kettles[r.kind];
      if (k.tick != tick) judge(k, surface);
      if (k.way == REST) { rest(r); continue; }
      if (k.way == BATCH && boil(r, k)) continue;
    }
    const Row now = r;
    const Sight before(now, surface);
    r.rest = false;
    if (!play(c, update, l, i) || off || scripted) return done;
    const Sight after(now, surface);
    tick += now.state == STALE || __builtin_memcmp(&before, &after, sizeof after);
  }
  WORD(U64, loop->cursor, 0) = l.end;
  return done;
}

// Whether a wagon's valve is where the arm has it. The rails beside the wagon count too.
bool stays(u64 side, u64 wagon) {
  Ctx *const c = loop->c;
  c->x[0] = side, c->x[1] = wagon;
  f_@_ZNK17PumpRailConnector34getFluidWagonPositionVariationDataERK10FluidWagon(c);
  return c->x[0] >> 8 & 1 && WORD(U8, side, 88) == (u8)c->x[0] && WORD(U32, side, 80) == (u32)(c->x[0] >> 32) && WORD(U32, side, 84) == (u32)c->x[1];
}
// A pump while it is being computed. It is written once nothing can hand it to the game's code any more.
struct Fluid { u32 kind, warm; i64 amount, whole; };
struct Pump {
  const Drive *d;
  f64 charge;
  f32 frame;
  u64 moved, from, wagon;
  Fluid to, source, tank; // its own, at the other end of its pipe, on the wagon
  u32 state[2];
  f64 out[2];
};
f32 warmth(const Fluid &v) { return __builtin_bit_cast(f32, v.warm); }
Fluid fluid_at(u64 a) { return {WORD(U16, a, 0), WORD(U32, a, 4), (i64)WORD(U64, a, 8), (i64)WORD(U64, a, 16)}; }
void fluid_to(u64 a, const Fluid &v) { WORD(U16, a, 0) = v.kind, WORD(U32, a, 4) = v.warm, WORD(U64, a, 8) = v.amount; }
bool sound(const Fluid &v) { return (u64)v.amount < 1ull << 52 && (u64)v.whole - 1 < (1ull << 52) - 1 && v.amount <= v.whole; }
bool meet(const Fluid &a, const Fluid &b, u32 filter) { return a.kind && !(b.kind && b.kind != a.kind) && !(filter && filter != a.kind); }
// Takes energy for an amount and turns the picture. False where the game decides; n is what has moved then.
__attribute__((always_inline)) inline bool drive(Pump &p, f64 &n) {
  const f64 ask = n * 0x1p-24 * p.d->cost / p.d->scale, over = p.charge - ask, got = over < 0 ? p.charge : ask, part = got / ask;
  const f32 step = p.d->speed * (f32)(part * (f64)p.d->speed), frame = p.frame + (step < p.d->limit ? step : p.d->limit);
  const f64 gone = part * n;
  if (!(ask > 0 && gone >= 0 && gone <= n) || !fused64(over) || !fused32(step) || !fused32(frame)) return false;
  p.charge = over < 0 ? 0 : over, n = (f64)(i64)gone, p.moved += (u64)(i64)gone;
  if (n >= 1) p.frame = frame >= p.d->count ? 0 : frame;
  return true;
}
// All of n from one to the other. False if they would mix.
__attribute__((always_inline)) inline bool pour(Fluid &from, Fluid &to, f64 n) {
  if (to.kind && !(warmth(to) == warmth(from))) return false;
  if (!to.kind) to.kind = from.kind, to.warm = from.warm;
  to.amount += (i64)n, from.amount -= (i64)n;
  if (from.amount <= 0) from.kind = from.warm = from.amount = 0;
  return true;
}
f64 least(f64 a, f64 b) { return a < b ? a : b; }

// PumpRailConnector: the arms at wagons and what goes through them
__attribute__((noinline)) bool arms(Row &r, Pump &p, bool dry, bool was_dry) {
  const u64 proto = WORD(U64, r.entity, 72);
  for (u32 k = 0; k < 2; ++k) {
    const u64 side = r.entity + 528 + 176 * k, w = WORD(U64, side, 32);
    p.state[k] = WORD(U8, side, 65), p.out[k] = F(side, 56);
    if (!(r.rails >> k & 1)) continue;
    if (!rail(side)) return false;
    f64 by = -1;
    if (w) {
      if (!(p.charge >= 1e-5) || (p.state[k] != 1 && p.state[k] != 2) || !stays(side, w)) return false;
      if (p.state[k] == 2) continue;
      const f64 ask = F(proto, 7200) * 0.1, over = p.charge - ask, got = over < 0 ? p.charge : ask;
      if (!(ask > 0) || !fused64(over)) return false;
      p.charge = over < 0 ? 0 : over, by = got / ask;
    } else {
      if (!dry && was_dry) return false;
      if (!p.state[k]) continue;
      if (p.state[k] != 3) return false;
    }
    const f64 out = p.out[k] + by * F(proto, 7224);
    if (!fused64(out)) return false;
    p.out[k] = out;
    if (p.state[k] == 1 ? out >= 1 : out <= 0) p.out[k] = p.state[k] == 1, p.state[k] = p.state[k] == 1 ? 2 : 0;
  }
  if (dry) return true;
  for (u32 k = 0; k < 2; ++k) {
    const u64 w = WORD(U64, r.entity + 528 + 176 * k, 32);
    if (p.state[k] != 2 || !w) continue;
    Fluid tank = fluid_at(w + 808);
    f64 n = k ? least(p.to.amount, tank.whole - tank.amount) : least(tank.amount, p.to.whole - p.to.amount);
    n = least(n, p.d->most);
    // An empty pump still asks a wagon, and takes nothing.
    if (!(n >= 1) || !(k ? p.to.kind && meet(p.to, tank, tank.kind ? r.filter : 0) : meet(tank, p.to, r.filter))) continue;
    if (p.wagon || !sound(tank) || !sound(p.to)) return false;
    if (k) {
      const f32 step = p.d->speed * p.d->speed, frame = p.frame + (step < p.d->limit ? step : p.d->limit);
      if (!fused32(step) || !fused32(frame) || !pour(p.to, tank, n)) return false;
      p.frame = frame >= p.d->count ? 0 : frame;
    } else if (!drive(p, n) || !(n >= 1) || !pour(tank, p.to, n)) return false;
    p.wagon = w, p.tank = tank;
  }
  return true;
}
// False: a case for the game's code, nothing is written.
bool pump(List &l, Row &r) {
  const u64 e = r.entity;
  if (WORD(U8, e, 880) || WORD(U64, e, 520)) return false;
  Pump p = {&l.drives[r.kind], F(r.energy, 32), S(e, 516)};
  const bool dry = p.charge < 1e-5;
  const bool use_arms = r.rails && ((__UINTPTR_TYPE__)(r.energy - e) < 880 ||
    (WORD(U64, e, 560) | WORD(U64, e, 736) | WORD(U8, e, 593) | WORD(U8, e, 769)));
  if (!use_arms && (r.rails & 3) && ((!dry && (WORD(U8, e, 881) & 1)) || ((r.rails & 1) && !rail(e + 528)) || ((r.rails & 2) && !rail(e + 704)))) return false;
  if (!use_arms && (dry || !r.from || (WORD(U8, r.from, 28) & 1) || !WORD(U16, r.from, 0))) {
    WORD(U8, e, 881) = dry, WORD(U64, e, 920) = 0;
    return true;
  }
  p.to = fluid_at(r.to);
  if (use_arms) { // on a copy, so that all other pumps stay in registers
    Pump at_rail = p;
    if (!arms(r, at_rail, dry, WORD(U8, e, 881) & 1)) return false;
    p = at_rail;
  }
  u64 poured = 0;
  if (!dry && r.from) {
    p.source = fluid_at(r.from);
    const u32 gate = WORD(U16, r.to, 24);
    if (!(WORD(U8, r.from, 28) & 1) && meet(p.source, p.to, r.filter)) {
      if (!sound(p.source) || !sound(p.to) || (gate && gate != p.source.kind)) return false;
      const f64 left = p.source.amount, space = p.to.whole - p.to.amount;
      f64 n = least(least(left, space), p.d->most);
      if (p.d->gravity) { // FluidBuffer::getFlowRate
        const f64 a = p.source.whole, b = p.to.whole;
        const f64x2 level = trunc((f64x2){left, (f64)p.to.amount} / ((f64x2){a, b} * 0x1p-24)) * 0x1p-24;
        const u32 keep = WORD(U16, r.from, 26);
        const f64 above = keep ? left - trunc((f64)((u64)keep << 9) * 0x1p-24 * a) : left;
        const f64 flow = trunc(least(level[0], 1 - level[1]) * trunc(least(a, b) * 0.8));
        n = least(n, least(flow > 0x199999 ? flow : 0x199999, least(above > 0 ? above : 0, space)));
      }
      if (n >= 1) {
        if (!drive(p, n)) return false;
        if (n >= 1 && !pour(p.source, p.to, n)) return false;
        poured = (u64)n;
      }
    }
  }
  F(r.energy, 32) = p.charge;
  WORD(U8, e, 881) = dry, WORD(U64, e, 920) = p.moved;
  if (use_arms)
    for (u32 k = 0; k < 2; ++k) WORD(U8, e, 593 + 176 * k) = p.state[k], F(e, 584 + 176 * k) = p.out[k];
  if (!poured && !p.wagon) return true;
  WORD(U32, e, 516) = __builtin_bit_cast(u32, p.frame);
  fluid_to(r.to, p.to);
  if (poured) fluid_to(r.from, p.source), WORD(U64, r.to, 32) += poured, WORD(U64, r.from, 32) += poured;
  if (p.wagon) {
    fluid_to(p.wagon + 808, p.tank);
    if (const u64 train = WORD(U64, p.wagon, 624)) WORD(U64, train, 352) = WORD(U64, WORD(U64, WORD(U64, train, 168), 0), 400);
  }
  return true;
}
u32 pumps(Ctx *c, Fn *update, List &l) {
  u32 done = 0;
  for (u32 i = l.rows.n, ahead = i; i--;) {
    if (i < ahead) {
      ahead = i + 1 > AHEAD ? i + 1 - AHEAD : 0;
      for (u32 k = ahead; k <= i; ++k) if (const Row &r = l.rows[k]; r.entity && r.state == READY) {
        touch(r.energy + 32), touch(r.to + 8), touch(r.entity + 516), touch(r.entity + 880), touch(r.entity + 920);
        if (r.from) touch(r.from + 8);
      }
    }
    if (!l.rows[i].entity) continue;
    ++done;
    if (l.rows[i].state == READY && pump(l, l.rows[i])) continue;
    const u64 p = l.rows[i].entity;
    if (!play(c, update, l, i) || off || scripted) return done;
    Row &r = l.rows[i];
    if (r.entity == p && r.rails && r.state != STALE) r.state = STALE, l.stale.add(i);
  }
  WORD(U64, loop->cursor, 0) = l.end;
  return done;
}

template <u32 kind> void update(Ctx *c, Fn *real) {
  if (loop && loop->c == c && !off) {
    const u64 end = loop->lists + HEAD[kind], node = c->x[0] + NODE;
    if (WORD(U64, end, 0) == node && WORD(U64, loop->cursor, 0) == WORD(U64, node, 0))
      if (List *const l = (scripted = false, follow(c, kind, end)))
        if (const u32 n = kind == BOILER ? boilers(c, real, *l) : kind == GENERATOR ? generators(c, real, *l) : pumps(c, real, *l)) {
          loop->more[kind] += n - 1;
          return;
        }
  }
  const u64 entity = c->x[0];
  real(c);
  List *l;
  u32 i;
  if (Row *const r = known(entity, l, i)) {
    r->rest = false;
    if (l->kind == GENERATOR && r->kind != NONE) l->groups[r->kind].rest = false;
  }
}
// The function that puts them to sleep serves most classes.
u64 ours(u64 entity) {
  const u64 class_ = WORD(U64, entity, 0) - 16;
  return class_ == @_ZTV6Boiler || class_ == @_ZTV9Generator ? entity : 0;
}
// Whether a change is for the rows. Maps that load on other threads are none of theirs.
bool mine(Ctx *c, u64 entity) {
  if (!entity) return false;
  if (c == owner) return !off;
  for (u32 i = 0; i < list_count; ++i) if (lists[i].end && lists[i].map == WORD(U64, entity, 120)) __atomic_store_n(&strange, true, __ATOMIC_RELEASE);
  return false;
}
}

extern "C" {
void wrap__ZN18EntityOrderHelpers15EntityOrderListIJ13LogisticRobot17ConstructionRobot8Inserter8Roboport6Loader17AssemblingMachine17AgriculturalTower20OldAgriculturalTower7Furnace11MiningDrill10FluidWagon14ArtilleryWagon18InfinityCargoWagon10CargoWagon10Locomotive9Character6Boiler9Generator15BurnerGenerator7Reactor3Lab8LandMine14ArtilleryFlare19ArtilleryProjectile15ArtilleryTurret4Beam3Car13SpiderVehicle18TemporaryContainer15CharacterCorpse11CombatRobot12CaptureRobot6Corpse23ElectricEnergyInterface12EnemySpawner9Explosion21FlameThrowerExplosion11FluidStream11FluidTurret16FlyingTextEntity15FusionGenerator13FusionReactor4Gate13HeatInterface18HighlightBoxEntity17InfinityContainer12InfinityPipe16ItemRequestProxy12OffshorePump14ParticleSource11PowerSwitch10Projectile4Pump5Valve5Radar19ProgrammableSpeaker10RocketSilo16RocketSiloRocket8CargoPod16SmokeWithTrigger12SpeechBubble7Sticker6Turret17AsteroidCollector8Asteroid8Thruster10SpiderUnit4UnitEE6updateERSt5arrayINS_19ActiveEntitiesEntryELm68EEbRN27IntrusiveListImplementationI15UpdatableEntityvLb0ELb0EE8IteratorE(Ctx *c, Fn *real) {
  struct Now : Loop { ~Now() { loop = nullptr; } } now{{c, c->x[0], c->x[2]}};
  loop = &now;
  real(c);
  for (u32 i = 0; i < 3; ++i) WORD(U32, now.lists, HEAD[i] + 0x50) += now.more[i];
}
void wrap__ZN6Boiler6updateEv(Ctx *c, Fn *real) { update<BOILER>(c, real); }
void wrap__ZN9Generator6updateEv(Ctx *c, Fn *real) { update<GENERATOR>(c, real); }
void wrap__ZN4Pump6updateEv(Ctx *c, Fn *real) { update<PUMP>(c, real); }

void wrap__ZN13LuaGameScript16pushEventHandlerE12LuaEventType(Ctx *c, Fn *real) { // every event passes here before its scripts
  if (loop && loop->c == c) scripted = true;
  real(c);
}

#define AFTER(wrap, entity, what) void wrap(Ctx *c, Fn *real) { const u64 x0 = c->x[0], x1 = c->x[1]; real(c); if ((void)x0, (void)x1, mine(c, entity)) what; }
#define BEFORE(wrap, entity, what) void wrap(Ctx *c, Fn *real) { const u64 x0 = c->x[0], x1 = c->x[1]; if ((void)x0, (void)x1, mine(c, entity)) what; real(c); }
AFTER(wrap__ZN6Boiler10makeActiveEv, x0, attached(x0))
AFTER(wrap__ZThn176_N6Boiler10makeActiveEv, x0 - 176, attached(x0 - 176))
AFTER(wrap__ZN9Generator10makeActiveEv, x0, attached(x0))
AFTER(wrap__ZThn176_N9Generator10makeActiveEv, x0 - 176, attached(x0 - 176))
AFTER(wrap__ZN4Pump10makeActiveEv, x0, attached(x0))
AFTER(wrap__ZThn176_N4Pump10makeActiveEv, x0 - 176, attached(x0 - 176))
BEFORE(wrap__ZN15UpdatableEntity12onDeactivateEv, ours(x0 - 176), gone(x0 - 176))
BEFORE(wrap__ZThn176_N4Pump12onDeactivateEv, x0 - 176, gone(x0 - 176))
BEFORE(wrap__ZN6BoilerD2Ev, x0, gone(x0))
BEFORE(wrap__ZN9GeneratorD2Ev, x0, gone(x0))
BEFORE(wrap__ZN4PumpD2Ev, x0, gone(x0))
BEFORE(wrap__ZN6Entity14setEntityForceERS_R7ForceIDS1_, x0, changed(x0))
AFTER(wrap__ZN9Generator23setElectricEnergySourceEP20ElectricEnergySource, x0, changed(x0))
AFTER(wrap__ZN4Pump23setElectricEnergySourceEP20ElectricEnergySource, x0, changed(x0))
AFTER(wrap__ZN4Pump32onPossibleRailInteractionChangesEv, x0, changed(x0))
AFTER(wrap__ZN12FluidSegment15emplaceFluidBoxEP8FluidBox, WORD(U64, x1, 0), changed_box(x1))
AFTER(wrap__ZN12FluidSegment14removeFluidBoxEP8FluidBox, WORD(U64, x1, 0), changed_box(x1))
AFTER(wrap__ZN8FluidBox7connectEtNS_19ConnectionCandidateE, WORD(U64, x0, 0), changed_box(x0))
BEFORE(wrap__ZN18FluidBoxConnection34disconnectWithoutFluidSegmentSplitEP8FluidBox, WORD(U64, x1, 0), (changed_box(x1), WORD(U64, x0, 0) ? changed_box(WORD(U64, x0, 0)) : void()))
AFTER(wrap__ZN8FluidBox9setFrozenEb, WORD(U64, x0, 0), changed_box(x0))
AFTER(wrap__ZN8FluidBox9setFilterE2IDI14FluidPrototypetE, WORD(U64, x0, 0), changed_box(x0))
AFTER(wrap__ZN8FluidBox5setupERK9SetupData, WORD(U64, x0, 0), changed_box(x0))
BEFORE(wrap__ZN8FluidBox9onDestroyE9NamedBoolI14ClearFrozenTagE, WORD(U64, x0, 0), changed_box(x0))
AFTER(wrap__ZN8FluidBox25updateVolumeFromPrototypeEPK15MapDeserialiser, WORD(U64, x0, 0), changed_box(x0))
void wrap__ZN7Surface28reInitEntityEmissionsPerTickEv(Ctx *c, Fn *real) { // of all its entities
  real(c);
  __atomic_store_n(&strange, true, __ATOMIC_RELEASE);
}
}
