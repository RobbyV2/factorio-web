#include "sys.h"

typedef u64 (*Method)(u64);

u64 body(u64 x) { return x * 11; }
u64 shared(u64 x) { return x ^ 37; }
u64 overlap(u64 x) { return x + 29; }
u64 adjust(u64), left(u64), right(u64), other(u64), direct(u64);

// Each tail call hides its argument adjustment from a sampling profiler.
__asm__(".type adjust, %function\nadjust:\n add x0, x0, #5\n b body\n.size adjust, .-adjust\n"
        ".type left, %function\nleft:\n add x0, x0, #7\n b shared\n.size left, .-left\n"
        ".type right, %function\nright:\n sub x0, x0, #7\n b shared\n.size right, .-right\n"
        ".type other, %function\nother:\n cbz x0, 1f\n sub x0, x0, #13\n ret\n1: b body\n.size other, .-other\n"
        ".type direct, %function\ndirect:\n add x0, x0, #11\n b overlap\n.size direct, .-direct\n");

// Itanium vtables have two header words before the first method.
const Method _ZTV1A[] = {0, 0, left, adjust, direct};
const Method _ZTV1B[] = {0, 0, right, other, direct};

__attribute__((noinline)) static u64 twice(const Method *a, const Method *b, u64 x) {
  return a[1](x) * 3 + b[1](x);
}

int main(void) {
  for (u64 i = 0; i < 4; i++) {
    const Method *vptr = ((OPAQUE(i) & 1) ? _ZTV1A : _ZTV1B) + 2;
    hex("unique", vptr[1](i));
    hex("ambiguous", vptr[0](i));
    hex("direct", direct(i) + vptr[2](i));
    hex("twice", twice(vptr, ((OPAQUE(i) & 1) ? _ZTV1B : _ZTV1A) + 2, i));
  }
  return 0;
}
