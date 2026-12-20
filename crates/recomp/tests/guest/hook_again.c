// A file-local function sharing the name of hook.c's hooked
__attribute__((noinline)) static unsigned long hooked(unsigned long x) { return x * 3; }
unsigned long (*volatile again)(unsigned long) = hooked;
