#pragma once
#include <cstdint>
#include <cstring>

namespace groups {
inline bool mapped(uint64_t p, uint64_t bytes) {
#ifdef __wasm__
  const uint64_t end = uint64_t(__builtin_wasm_memory_size(0)) << 16;
#else
  const uint64_t end = UINTPTR_MAX;
#endif
  return p && p <= end && bytes <= end - p;
}

inline uint64_t load(uint64_t p) {
  uint64_t value;
  std::memcpy(&value, reinterpret_cast<const void*>(p), sizeof(value));
  return value;
}

inline uint64_t arg(const Ctx* c, unsigned index) {
  return load(reinterpret_cast<uintptr_t>(c) + index * sizeof(uint64_t));
}

// A guest exception unwinds these frames, so what points into them is put back by a destructor.
template <class T>
struct Reset {
  T& slot;
  T old;
  ~Reset() { slot = old; }
};

#ifdef intercept_factory
// Bind the path to the package and its exact level stream. A nested factory
// shadows the outer one even when it receives an existing deserialiser.
struct Archive {
  Ctx* owner;
  uint64_t path, package = 0, stream = 0;
  char name[4096];
};
inline thread_local Archive* archive;

// The first two words of a guest filesystem path are its string pointer and size.
inline const char* path_bytes(uint64_t path, uint64_t& size) {
  if (!mapped(path, 16)) return nullptr;
  const auto data = load(path);
  size = load(path + 8);
  if (size >= sizeof(Archive::name) || !mapped(data, size + 1)) return nullptr;
  const auto* p = reinterpret_cast<const char*>(data);
  return p[size] || std::memchr(p, 0, size) ? nullptr : p;
}

extern "C" void delegate_factory(Ctx*);
extern "C" void delegate_package(Ctx*);
extern "C" void delegate_chunked(Ctx*);

extern "C" void intercept_factory(Ctx* c) {
  Archive frame;
  frame.owner = c;
  frame.path = arg(c, 1);
  Reset<Archive*> outer{archive, archive};
  archive = nullptr;
  uint64_t size;
  const char* p = arg(c, 5) ? nullptr : path_bytes(frame.path, size);
  if (p && size > 4 && p[size - 4] == '.' && (p[size - 3] | 32) == 'z' &&
      (p[size - 2] | 32) == 'i' && (p[size - 1] | 32) == 'p') {
    std::memcpy(frame.name, p, size + 1);
    archive = &frame;
  }
  delegate_factory(c);
}

extern "C" void intercept_package(Ctx* c) {
  auto* a = archive;
  const auto lr = arg(c, 30);
  const bool match = a && a->owner == c && a->path == arg(c, 0);
  delegate_package(c);
  if (match) {
    a->stream = 0;
    a->package = arg(c, 30) == lr ? arg(c, 0) : 0;
  }
}

extern "C" void intercept_chunked(Ctx* c) {
  auto* a = archive;
  if (!a || a->owner != c || !a->package || arg(c, 0) != a->package) return delegate_chunked(c);
  uint64_t size;
  const char* path = path_bytes(arg(c, 1), size);
  if (!path || size != 9 || std::memcmp(path, "level.dat", size)) return delegate_chunked(c);
  const auto lr = arg(c, 30), out = arg(c, 8);
  delegate_chunked(c);
  a->stream = arg(c, 30) == lr && mapped(out, 8) ? load(out) : 0;
}

// At Map::load entry x2 points to a MapDeserialiser whose first word is its stream.
inline const char* current_archive(Ctx* c) {
  auto* a = archive;
  if (!a || a->owner != c || !a->stream) return nullptr;
  const auto map = arg(c, 2);
  if (!mapped(map, 8) || load(map) != a->stream) return nullptr;
  a->stream = 0;
  return a->name;
}
#endif
} // namespace groups
