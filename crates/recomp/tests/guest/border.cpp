#include "rt.h"
struct Own { Ctx c; bool left; u64 stores, looks; } own;
#define OWNER (*(Own *)c)
void leave(Ctx *c) { OWNER.left = true; }
template <class... A> u64 far(Ctx *c, A...) { leave(c); return 0; }
template <class T> struct Place {
  Ctx *c;
  u64 a;
  void operator=(T v) { *(T *)M(a) = v, ++OWNER.stores; }
};
template <u64 address> void call(Ctx *);
void indirect(Ctx *c, u64 f);
#undef CALL_RET
#undef MEM
#define HERE (void)0
#define LEFT if (OWNER.left) return
#define OUT leave(c); return
#define CALL_RET(run, cond) run LEFT;
#define PUT(T, a, k) Place<T>{c, (a) + (k)}
#define OWN(T, a, k) (*(T *)(M(a) + (k)))
#define LOAD(T, a, k) (*(const T *)(M(a) + (k)))
#define MEM LOAD
#define LOOKED(T, a, k) (++OWNER.looks, LOAD(T, a, k))
#define LOOK_MEM LOOKED
#define guest_call indirect
COPIES
Fn *copy_of(u64 f) {
  switch (f) {
CASES
  default: return leave;
  }
}
void indirect(Ctx *c, u64 f) { copy_of(f)(c); }
u64 crossed, stored;
extern "C" {
void border_crossed(void) { ++crossed; }
// takes back a store, which the load then sees
int border_written(u64 a, u32 n) { return *(u64 *)M(a) = n, 1; }
void border_store(u64 a, u32 n, v128 v) { __builtin_memcpy(M(a), &v, n), ++stored; }
void wrap_outer(Ctx *c, Fn *f) {
  own.c = *c, own.c.sp -= 4096, own.left = false, own.stores = own.looks = 0;
  call<@outer>(&own.c);
  own.c.x[1] = own.c.sp;
  call<@look>(&own.c);
  border_on = 1;
  for (u32 &run : border_pages[0]) run = 1;
  f(c);
  c->x[0] += stored << 40 | own.stores << 32 | own.looks << 20 | own.left << 16 | crossed << 12;
}
}
