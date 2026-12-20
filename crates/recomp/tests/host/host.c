#include "rt.h"

#define IMPORT(n) __attribute__((import_module("env"), import_name(#n)))
IMPORT(host_write) void host_write(u32 fd, u32 p, u32 n);
IMPORT(host_exit) _Noreturn void host_exit(u32 code);
IMPORT(host_trap) _Noreturn void host_trap(u64 addr);
IMPORT(host_trace) void host_trace(Ctx *c, u64 pc);
IMPORT(host_clock) u64 host_clock(void);

static Ctx ctx;

// the 128-bit integer libcalls of compiler-rt, which this -nostdlib link leaves out
u128 __multi3(u128 a, u128 b) {
  u64 al = (u64)a, bl = (u64)b;
  return (u128)(mulhu(al, bl) + al * (u64)(b >> 64) + (u64)(a >> 64) * bl) << 64 | al * bl;
}
u128 __ashlti3(u128 a, int s) {
  u64 lo = (u64)a, hi = (u64)(a >> 64);
  if (s & 64) hi = lo << (s & 63), lo = 0;
  else if (s) hi = hi << s | lo >> (64 - s), lo <<= s;
  return (u128)hi << 64 | lo;
}
u128 __lshrti3(u128 a, int s) {
  u64 lo = (u64)a, hi = (u64)(a >> 64);
  if (s & 64) lo = hi >> (s & 63), hi = 0;
  else if (s) lo = lo >> s | hi << (64 - s), hi >>= s;
  return (u128)hi << 64 | lo;
}
static u8 stack[1 << 20] __attribute__((aligned(16)));

_Noreturn void guest_trap(Ctx *c, u64 a) { host_trap(a); }
_Noreturn void guest_missing(Ctx *c, const char *name) {
  host_write(2, (u32)(__UINTPTR_TYPE__)name, (u32)__builtin_strlen(name));
  host_trap(0);
}
void guest_trace(Ctx *c, u64 pc) { host_trace(c, pc); }

int clock_gettime(int id, struct timespec *t) {
  struct { i64 s; long ns; } *p = (void *)t;
  u64 ns = host_clock();
  p->s = (i64)(ns / 1000000000), p->ns = (long)(ns % 1000000000);
  return 0;
}

void guest_svc(Ctx *c) {
  switch (c->x[8]) {
  case 64: host_write((u32)c->x[0], (u32)c->x[1], (u32)c->x[2]); c->x[0] = c->x[2]; break;
  case 93: case 94: host_exit((u32)c->x[0]);
  default: c->x[0] = (u64)-38;
  }
}

__attribute__((export_name("image"))) u32 image(void) { return (u32)guest_image.base; }

void __wasm_call_ctors(void);

__attribute__((export_name("run"))) void run(void) {
  __wasm_call_ctors();
  const u64 pc = guest_image.entry;
  u64 entry = guest_find(pc);
  if (!entry || guest_find(0) || guest_find(pc + 1) || guest_find(pc | (1ull << 32)) ||
      guest_find(0xffffffff00000000ull)) __builtin_trap();
  Target target = resolve_target(entry);
  u64 callback = 0xffffffff00000000ull | (__UINTPTR_TYPE__)target.f;
  if (guest_find(callback) != callback || resolve_target(callback).f != target.f)
    __builtin_trap();
  for (const DataImport *d = guest_image.data; d->name; d++) MEM(U64, d->slot, 0) = (u64)(__UINTPTR_TYPE__)d->addr + d->addend;
  ctx.sp = (u64)(__UINTPTR_TYPE__)(stack + sizeof stack - 64);
  guest_call(&ctx, guest_image.entry);
  host_trap(0);
}

int imp_stub_counter;

void imp_stub_add3(Ctx *c) { c->x[0] = (u32)((i32)c->x[0] + (i32)c->x[1] + (i32)c->x[2]); }

void imp_stub_sum10(Ctx *c) {
  u64 s = MEM(U64, c->sp, 0) * 3 + MEM(U64, c->sp, 8) * 5;
  for (int i = 0; i < 8; i++) s = s * 31 + c->x[i];
  c->x[0] = s;
}

void imp_stub_scale(Ctx *c) {
  f64 x = ((f64x2)c->v[0])[0];
  for (i32 k = (i32)c->x[0]; k > 0; k--) x = x * 1.5 + 0.25;
  c->v[0] = (v128)(f64x2){x};
}

void imp_stub_apply(Ctx *c) {
  u64 f = c->x[0], lr = c->x[30];
  c->x[0] = c->x[1];
  guest_call(c, f);
  c->x[0] = (u32)((i32)c->x[0] + 1);
  c->x[30] = lr;
}

void imp_stub_bump(Ctx *c) { imp_stub_counter += 7; }

void hook_hooked(Ctx *c) { c->x[0] += 100; }

// the original's result in the high byte, the guest's twice() of the same argument, reached by name, in the low one
u64 sym_twice;
void wrap_wrapped(Ctx *c, Fn *real) {
  u64 x = c->x[0], lr = c->x[30];
  real(c);
  u64 r = c->x[0];
  c->x[0] = x;
  guest_call(c, sym_twice);
  c->x[0] |= r << 8;
  c->x[30] = lr;
}
