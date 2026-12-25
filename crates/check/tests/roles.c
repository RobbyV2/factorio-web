// Runs single instructions on given registers and compares what they read and write with a table's claims.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef unsigned __int128 u128;
typedef struct {
  uint64_t x[31], sp, nzcv, pad;
  u128 v[32];
} State;
typedef struct {
  uint32_t word, bases, indexes, by;
  int32_t low, high;
  uint32_t made;
  int32_t offset;
  uint32_t first, second, pad[2];
  u128 reads, writes;
} Record;

void run(const State *in, State *out);
extern uint32_t slot[];
__asm__(
    ".text\n.balign 4096\n.globl run\nrun:\n"
    " stp x29, x30, [sp, #-160]!\n stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n stp x23, x24, [sp, #48]\n"
    " stp x25, x26, [sp, #64]\n stp x27, x28, [sp, #80]\n stp d8, d9, [sp, #96]\n stp d10, d11, [sp, #112]\n"
    " stp d12, d13, [sp, #128]\n stp d14, d15, [sp, #144]\n"
    " adrp x9, saved\n add x9, x9, :lo12:saved\n mov x10, sp\n mrs x11, tpidr_el0\n stp x1, x10, [x9]\n str x11, [x9, #16]\n"
    " add x9, x0, #264\n"
    ".irp n,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30\n .set m, \\n + 1\n ldr q\\n, [x0, #(272 + 16 * \\n)]\n .endr\n"
    ".irp n,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31\n ldr q\\n, [x0, #(272 + 16 * \\n)]\n .endr\n"
    " ldp x1, x2, [x0, #248]\n mov sp, x1\n msr nzcv, x2\n"
    ".irp n,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30\n ldr x\\n, [x0, #(8 * \\n)]\n .endr\n"
    " ldp x0, x1, [x0]\n"
    ".globl slot\nslot: nop\n"
    " msr tpidr_el0, x0\n adrp x0, saved\n ldr x0, [x0, :lo12:saved]\n"
    ".irp n,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30\n str x\\n, [x0, #(8 * \\n)]\n .endr\n"
    " mrs x1, tpidr_el0\n str x1, [x0]\n mov x1, sp\n mrs x2, nzcv\n stp x1, x2, [x0, #248]\n"
    ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
    " str q\\n, [x0, #(272 + 16 * \\n)]\n .endr\n"
    " adrp x9, saved\n add x9, x9, :lo12:saved\n ldp x10, x11, [x9, #8]\n mov sp, x10\n msr tpidr_el0, x11\n"
    " ldp x19, x20, [sp, #16]\n ldp x21, x22, [sp, #32]\n ldp x23, x24, [sp, #48]\n ldp x25, x26, [sp, #64]\n"
    " ldp x27, x28, [sp, #80]\n ldp d8, d9, [sp, #96]\n ldp d10, d11, [sp, #112]\n ldp d12, d13, [sp, #128]\n"
    " ldp d14, d15, [sp, #144]\n ldp x29, x30, [sp], #160\n ret\n"
    ".bss\n.balign 16\nsaved: .skip 32\n.text\n");

enum { SIZE = 160 << 10, MIDDLE = 48 << 10 };
static uint8_t memory[SIZE] __attribute__((aligned(4096))), filled[SIZE], first[SIZE];

static uint64_t seed = 88172645463325252ull;
static uint64_t next(void) {
  seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
  return seed * 0x2545f4914f6cdd1dull;
}

static uint64_t word(void) {
  uint64_t r = next();
  switch (next() % 4) {
  case 0: return r & 0xff;
  case 1: return r & 0x7fffffff;
  default: return r;
  }
}

// vector registers often hold numbers near one, for comparisons and conversions
static uint64_t half(void) {
  uint64_t r = next();
  switch (next() % 3) {
  case 0: return 0x3ff0000000000000ull | r >> 14;
  case 1: return (0x3f800000ull | (r & 0x3ffff)) << 32 | 0x3f800000ull | (r >> 40 & 0x3ffff);
  default: return r;
  }
}

// registers in the row masks' order, a vector register as two halves
static uint64_t get(const State *s, int k) {
  if (k < 31) return s->x[k];
  if (k == 31) return s->sp;
  if (k == 96) return s->nzcv;
  return (uint64_t)(s->v[(k - 32) % 32] >> (k < 64 ? 0 : 64));
}

// whether an instruction stores only from low to high from register `by`, sets register `made` to a constant from it, and
// moves the registers named whole; without such a register its table row makes no claim
static int reaches(const Record *r, const State *a, const State *o, const uint8_t *after) {
  if (r->by == 32) return 1;
  uint64_t base = get(a, r->by);
  if (r->made < 32 && get(o, r->made) != base + (int64_t)r->offset) return 0;
  uint64_t at = base - (uint64_t)memory;
  int only = r->bases >> r->by & 1;
  for (int k = 0; only && k < SIZE; k++)
    if (after[k] != filled[k] && !((int64_t)(k - at) >= r->low && (int64_t)(k - at) < r->high)) return 0;
  uint32_t moved[] = {r->first, r->second};
  for (int k = 0; k < 2; k++) {
    if (moved[k] >= 64) continue;
    const uint8_t *cell = (r->low < r->high ? after : filled) + at + r->low + 8 * k;
    uint64_t value = get(r->low < r->high ? a : o, moved[k]);
    if (memcmp(cell, &value, 8)) return 0;
  }
  return 1;
}

static void fill(State *s, const Record *r, u128 keep) {
  for (int k = 0; k < 31; k++) {
    if (keep >> k & 1) continue;
    s->x[k] = r->bases >> k & 1 ? (uint64_t)memory + MIDDLE + (next() & 0x3f0) : r->indexes >> k & 1 ? next() & 0x3f0 : word();
  }
  // the stack pointer has to stay one
  if (!(keep >> 31 & 1)) s->sp = (uint64_t)memory + MIDDLE + (next() & 0x3f0);
  if (!(keep >> 96 & 1)) s->nzcv = next() & 0xf0000000;
  for (int k = 0; k < 32; k++) {
    uint64_t lo = keep >> (32 + k) & 1 ? (uint64_t)s->v[k] : half(), hi = keep >> (64 + k) & 1 ? (uint64_t)(s->v[k] >> 64) : half();
    s->v[k] = (u128)hi << 64 | lo;
  }
}

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb");
  mprotect((void *)((uintptr_t)slot & ~4095ull), 8192, PROT_READ | PROT_WRITE | PROT_EXEC);
  for (int k = 0; k < SIZE; k++) filled[k] = next() >> 56;
  memcpy(memory, filled, SIZE);
  Record r;
  int count = 0, wrong = 0;
  while (fread(&r, sizeof r, 1, f) == 1) {
    slot[0] = r.word;
    __builtin___clear_cache((char *)slot, (char *)slot + 4);
    count++;
    u128 changed = 0, bad = 0, leaked = 0;
    int stored = 0, strayed = 0;
    printf("%08x", r.word);
    fflush(stdout);
    for (int round = 0; round < 16; round++) {
      State a = {0}, b, oa, ob;
      fill(&a, &r, 0);
      b = a;
      // everything the table does not list as read is different in the second run
      fill(&b, &r, r.reads);
      run(&a, &oa);
      memcpy(first, memory, SIZE);
      strayed |= !reaches(&r, &a, &oa, first);
      memcpy(memory, filled, SIZE);
      run(&b, &ob);
      stored |= memcmp(first, memory, SIZE);
      memcpy(memory, filled, SIZE);
      for (int k = 0; k < 97; k++) {
        u128 bit = (u128)1 << k;
        uint64_t x = get(&oa, k), y = get(&ob, k);
        if (x != get(&a, k)) changed |= bit;
        if (r.writes & bit) {
          if (x != y) leaked |= bit;
        } else if (x != get(&a, k) || y != get(&b, k)) {
          bad |= bit;
        }
      }
    }
    if (bad || leaked || stored || strayed) {
      wrong++;
      printf(" wrong: writes unlisted %08x%016llx%016llx, result depends on unlisted %08x%016llx%016llx%s%s\n", (uint32_t)(bad >> 96),
             (unsigned long long)(bad >> 64 & 0xffffffff), (unsigned long long)bad, (uint32_t)(leaked >> 96),
             (unsigned long long)(leaked >> 64 & 0xffffffff), (unsigned long long)leaked, stored ? ", memory too" : "", strayed ? ", not where it says" : "");
    } else {
      u128 idle = r.writes & ~changed;
      printf(idle ? " idle %x %016llx %016llx\n" : " ok\n", (uint32_t)(idle >> 96), (unsigned long long)(idle >> 64), (unsigned long long)idle);
    }
  }
  printf("%d instructions, %d wrong\n", count, wrong);
  return wrong != 0;
}
