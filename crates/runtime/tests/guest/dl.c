#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdint.h>

static int found;

static int each(struct dl_phdr_info *info, size_t size, void *data) {
  uintptr_t pc = (uintptr_t)data;
  for (int i = 0; i < info->dlpi_phnum; i++) {
    const ElfW(Phdr) *ph = &info->dlpi_phdr[i];
    uintptr_t start = info->dlpi_addr + ph->p_vaddr;
    if (ph->p_type == PT_LOAD && start <= pc && pc < start + ph->p_memsz) {
      found = 1;
      printf("main program: %d headers, name \"%s\", size ok %d\n", info->dlpi_phnum, info->dlpi_name, size >= 56);
      for (int j = 0; j < info->dlpi_phnum; j++)
        if (info->dlpi_phdr[j].p_type == PT_GNU_EH_FRAME) printf("eh_frame_hdr found\n");
    }
  }
  return 0;
}

int main(void) {
  void *h = dlopen("libnothing.so.7", RTLD_NOW);
  printf("dlopen %p: %s\n", h, dlerror());
  printf("dlerror again %p\n", (void *)dlerror());
  dl_iterate_phdr(each, (void *)(uintptr_t)main);
  printf("found %d\n", found);
  struct dl_find_object fo;
  printf("_dl_find_object %d\n", _dl_find_object((void *)main, &fo));
  printf("contains main %d, eh_frame %d\n", fo.dlfo_map_start <= (void *)main && (void *)main < fo.dlfo_map_end,
         fo.dlfo_eh_frame != 0);
  Dl_info di;
  printf("dladdr %d, base %d\n", dladdr((void *)main, &di), di.dli_fbase != 0 && di.dli_fbase <= (void *)main);
  return 0;
}
