#include <cassert>
#include <cstdint>

struct ApplicationVersion {
  uint16_t major, minor, patch;
  uint32_t build;
  static ApplicationVersion currentVersion;
};
ApplicationVersion ApplicationVersion::currentVersion{2, 1, 25, 88022};

enum Source { Memory, Disk, Worker, Advanced };
struct PackagePath { uint8_t value; Source source; };
struct View { uint8_t *base, *at, *end; };
struct Stream { void *reserved[7]; View *view; };

struct SDLIOStreamToPackagePathAdapter final {
  virtual ~SDLIOStreamToPackagePathAdapter() {
    delete io->view;
    delete io;
    delete[] data;
  }
  uint8_t *data;
  uint64_t size, position[2];
  void *disk;
  uint64_t state[18];
  void *worker;
  uint8_t ring[(128 << 10) + 48];
  Stream *io;
};

struct SampleSDL final {
  virtual ~SampleSDL() { delete input; }
  uint8_t names[64];
  SDLIOStreamToPackagePathAdapter *input;
  uint64_t state[2];
};

struct Sample {
  SampleSDL *ptr;
  ~Sample() { delete ptr; }
};

struct SoundInterfaceSDL {
  __attribute__((noinline)) Sample createSample(const PackagePath &p) {
    auto *a = new SDLIOStreamToPackagePathAdapter{};
    a->data = new uint8_t[2]{p.value, 42};
    a->size = 2;
    a->io = new Stream{{}, new View{a->data, a->data + (p.source == Advanced), a->data + a->size}};
    if (p.source == Disk) a->disk = a->io;
    if (p.source == Worker) a->worker = a->io;
    if (p.source != Memory) a->ring[64] = p.value;
    auto *s = new SampleSDL{};
    s->input = a;
    return {s};
  }
};

int main() {
  static_assert(sizeof(SDLIOStreamToPackagePathAdapter) == (128 << 10) + 256);
  SoundInterfaceSDL device;
  auto kept = device.createSample({99, Memory});
  for (uint8_t i = 1; i <= 64; i++) {
    Source source = Source(i % 4);
    auto sample = device.createSample({i, source});
    auto *a = sample.ptr->input;
    assert(*a->data == i && a->io->view->end[-1] == 42);
    assert(a->io->view->at == a->data + (source == Advanced));
    if (source != Memory) assert(a->ring[64] == i);
    assert(*kept.ptr->input->io->view->at == 99);
  }
}
