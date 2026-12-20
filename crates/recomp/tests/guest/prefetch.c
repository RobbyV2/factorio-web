#include "sys.h"

// The real update observes only the current object. Both speculative links
// can point outside linear memory, wrap, or lack the alignment of a word.
u64 walk(u64 base);
__asm__(".type _ZN6Boiler6updateEv, %function\n_ZN6Boiler6updateEv:\n"
        " ldrb w0, [x0]\n ret\n.size _ZN6Boiler6updateEv, .-_ZN6Boiler6updateEv\n"
        ".type walk, %function\nwalk:\n"
        " stp x29, x30, [sp, #-16]!\n add x8, x0, #64\n b 2f\n"
        "1: sub x0, x8, #64\n bl _ZN6Boiler6updateEv\n ldp x29, x30, [sp], #16\n ret\n"
        "2: prfum pldl1keep, [x8, #-64]\n"
        ".irp offset,0,64,128,192,256,320,384,448,512,576,640,704\n"
        " prfm pldl1keep, [x8, #\\offset]\n.endr\n b 1b\n.size walk, .-walk\n");

int main(void) {
  u64 node[98] = {0x3412}, child[5];
  u64 targets[] = {0, 1, (u64)node, (u64)node + 1, (64ul << 20) - 32, 1ul << 32, ~7ul};
  u64 hash = 0;
  for (unsigned i = 0; i < sizeof(targets) / sizeof(*targets); ++i) {
    node[93] = targets[i];
    hash = hash * 31 + walk((u64)node);
    node[93] = (u64)child;
    child[4] = targets[i];
    hash = hash * 31 + walk((u64)node);
    hash = hash * 31 + walk((u64)node + 1);
  }
  hex("walk", hash);
  return 0;
}
