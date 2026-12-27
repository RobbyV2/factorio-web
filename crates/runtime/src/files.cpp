// The game's data and home directory in OPFS, through files.js
#include <emscripten/html5.h>
#include <fcntl.h>
#include <sched.h>
#include <sys/stat.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iterator>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "backend.h"
#include "memory_backend.h"
#include "thread_utils.h"
#include "wasmfs.h"

// They answer through the last argument, errors as a negative errno.
extern "C" {
void _data_list(em_proxying_ctx* ctx, char** list, int* out);
void _data_open(em_proxying_ctx* ctx, uint32_t pack, int* out);
ssize_t _data_read(uint8_t* buf, size_t len, uint32_t pack, uint32_t offset);
void _data_sample(em_proxying_ctx* ctx, const uint8_t* source, uint32_t length, uint8_t* dest, uint32_t size, int* out);
void _home_list(em_proxying_ctx* ctx, char** list, int* out);
void _home_insert(em_proxying_ctx* ctx, uint32_t parent, const char* name, bool dir, int* out);
void _home_remove(em_proxying_ctx* ctx, uint32_t parent, const char* name, int* out);
void _home_move(em_proxying_ctx* ctx, uint32_t id, uint32_t parent, const char* name, int* out);
void _home_open(em_proxying_ctx* ctx, uint32_t id, bool write, int* out);
int _home_close(uint32_t id);
void _home_read(em_proxying_ctx* ctx, uint32_t id, uint8_t* buf, size_t len, double offset, int* out);
ssize_t _home_write(uint32_t id, const uint8_t* buf, size_t len, double offset);
int _home_truncate(uint32_t id, double size);
int _home_flush(uint32_t id);
int wasmfs_create_directory(const char* path, mode_t mode, wasmfs::backend_t backend);
bool in_memory(void);
}

namespace wasmfs {
namespace {

using emscripten::ProxyWorker;

int ask(ProxyWorker& proxy, auto call, auto... args) {
  int out;
  proxy([&](auto ctx) { call(ctx.ctx, args..., &out); });
  return out;
}

// WASMFS does not check the directory's write permission.
struct Dir : MemoryDirectory {
  using MemoryDirectory::insertChild;
  using MemoryDirectory::MemoryDirectory;
  std::shared_ptr<DataFile> insertDataFile(const std::string&, mode_t) override { return nullptr; }
  std::shared_ptr<Symlink> insertSymlink(const std::string&, const std::string&) override { return nullptr; }
};

// The game's caches and save list go by its time.
class ListedFile : public DataFile {
protected:
  off_t size;
  ProxyWorker& proxy;

  off_t getSize() override { return size; }

public:
  uint32_t id;

  ListedFile(mode_t mode, backend_t backend, uint32_t id, off_t size, double time, ProxyWorker& proxy)
    : DataFile(mode, backend), size(size), proxy(proxy), id(id) {
    atime = mtime = ctime = time;
  }
};

// lines: "path/", parents first, or "position size mtime path"
template <class D> class Tree : public Backend {
protected:
  ProxyWorker proxy;
  std::shared_ptr<D> root;

  int load(void (*list)(em_proxying_ctx*, char**, int*), auto dir, auto file) {
    char* text = nullptr;
    if (int err = ask(proxy, list, &text)) {
      return err;
    }
    std::unique_ptr<char, decltype(&free)> owner(text, free);
    std::unordered_map<std::string_view, std::shared_ptr<D>> dirs{{"", root}};
    uint32_t number = 0;
    for (char *line = text, *end; *line; line = end + (*end == '\n')) {
      end = line + strcspn(line, "\n");
      number++;
      std::string_view path(line, end - line);
      uint64_t position = 0;
      long long size = 0, mtime = 0;
      int n = 0;
      bool isDir = path.ends_with('/');
      bool ok = isDir || (sscanf(line, "%16" SCNx64 " %lld %lld%n", &position, &size, &mtime, &n) == 3 && line + n < end &&
                          line[n] == ' ');
      if (ok) {
        path = isDir ? path.substr(0, path.size() - 1) : path.substr(n + 1);
      }
      auto slash = path.rfind('/');
      auto parent = dirs.find(path.substr(0, slash == path.npos ? 0 : slash));
      if (!ok || parent == dirs.end()) {
        fprintf(stderr, "Left out line %" PRIu32 " of a file list, malformed or in a missing directory: %.*s\n", number,
                int(end - line), line);
        continue;
      }
      std::string name(path.substr(slash + 1));
      if (isDir) {
        auto child = dir(*parent->second, name, number);
        parent->second->insertChild(name, child);
        dirs.emplace(path, child);
      } else {
        parent->second->insertChild(name, file(number, position, size, double(mtime)));
      }
    }
    return 0;
  }

public:
  std::shared_ptr<DataFile> createFile(mode_t) override { return nullptr; }
  std::shared_ptr<Directory> createDirectory(mode_t) override { return root; }
  std::shared_ptr<Symlink> createSymlink(std::string) override { return nullptr; }
};

struct {
  std::atomic<uint8_t*> bytes;
  std::atomic<int> readers;
} heldPacks[64];
std::atomic<uint32_t> packReached;

class GameFile : public ListedFile {
  uint32_t start;

  int open(oflags_t) override { return 0; }
  int close() override { return 0; }
  ssize_t read(uint8_t* buf, size_t len, off_t offset) override {
    if (!len || offset >= size) {
      return 0;
    }
    len = std::min<off_t>(len, size - offset);
    if (id < std::size(heldPacks)) {
      packReached = std::max<uint32_t>(packReached, id);
      auto& [bytes, readers] = heldPacks[id];
      readers++;
      const uint8_t* from = bytes;
      if (from) {
        memcpy(buf, from + start + offset, len);
      }
      readers--;
      if (from) {
        return len;
      }
    }
    ssize_t n;
    auto read = [&] { n = _data_read(buf, len, id, start + offset); };
    proxy(read);
    if (n == -EAGAIN) {
      if (int err = ask(proxy, _data_open, id)) {
        return err;
      }
      proxy(read);
    }
    return n;
  }
  ssize_t write(const uint8_t*, size_t, off_t) override { return -EROFS; }
  int setSize(off_t) override { return -EROFS; }
  int flush() override { return 0; }

public:
  GameFile(backend_t backend, uint64_t position, off_t size, double time, ProxyWorker& proxy)
    : ListedFile(S_IRUGO, backend, position >> 32, size, time, proxy), start(uint32_t(position)) {}
};

static ProxyWorker* dataWorker;

class Data : public Tree<Dir> {
public:
  int load() {
    dataWorker = &proxy;
    root = std::make_shared<Dir>(S_IRUGO | S_IXUGO, this);
    return Tree::load(
      _data_list, [&](Dir&, const std::string&, uint32_t) { return std::make_shared<Dir>(S_IRUGO | S_IXUGO, this); },
      [&](uint32_t, uint64_t position, off_t size, double mtime) {
        return std::make_shared<GameFile>(this, position, size, mtime, proxy);
      });
  }
};

constexpr const char* scratch[] = {".factorio", "temp"};

// A snapshot costs no commit in Firefox. Large files go through a read-only handle.
class HomeFile : public ListedFile {
  int opens = 0;

  int open(oflags_t flags) override {
    bool write = flags != O_RDONLY;
    int err = 0;
    if (!opens || (write && !writable)) {
      err = ask(proxy, _home_open, id, write);
      writable |= write && !err;
    }
    opens += !err;
    return err;
  }
  int close() override {
    int err = 0;
    if (!--opens) {
      proxy([&] { err = _home_close(id); });
      writable = false;
    }
    return err;
  }
  ssize_t read(uint8_t* buf, size_t len, off_t offset) override {
    return ask(proxy, _home_read, id, buf, len, double(offset));
  }
  ssize_t write(const uint8_t* buf, size_t len, off_t offset) override {
    ssize_t n;
    proxy([&] { n = _home_write(id, buf, len, offset); });
    size = n > 0 ? std::max<off_t>(size, offset + n) : size;
    return n;
  }
  // truncate() reaches closed files.
  int setSize(off_t to) override {
    if (int err = open(O_RDWR)) {
      return err;
    }
    int err;
    proxy([&] { err = _home_truncate(id, to); });
    size = err ? size : to;
    int closed = close();
    return err ? err : closed;
  }
  int flush() override {
    int err = 0;
    if (writable) {
      proxy([&] { err = _home_flush(id); });
    }
    return err;
  }

public:
  bool writable = false; // OPFS neither moves nor removes a file with an open handle

  HomeFile(backend_t backend, uint32_t id, off_t size, double time, ProxyWorker& proxy)
    : ListedFile(S_IRUGO | S_IWUGO, backend, id, size, time, proxy) {}
};

// A newline would split a line of the listing.
struct HomeDir : Dir {
  uint32_t id;
  int depth; // leading names of the scratch path, or -1
  ProxyWorker& proxy;

  struct Steps {
    std::vector<std::function<int()>> undo, finish;
  };

  HomeDir(backend_t backend, uint32_t id, int depth, ProxyWorker& proxy)
    : Dir(S_IRWXUGO, backend), id(id), depth(depth), proxy(proxy) {}

  int below(const std::string& name) const {
    return depth >= 0 && depth < int(std::size(scratch)) && name == scratch[depth] ? depth + 1 : -1;
  }
  static uint32_t idOf(const std::shared_ptr<File>& file) {
    return file->is<DataFile>() ? file->cast<HomeFile>()->id : file->cast<HomeDir>()->id;
  }
  // Checked entries stay locked until the move ends.
  int movable(const std::shared_ptr<File>& file, std::vector<File::Handle>& held) {
    if (file->getBackend() != getBackend()) {
      return -EXDEV;
    }
    held.push_back(file->locked());
    if (file->is<DataFile>()) {
      return file->cast<HomeFile>()->writable ? -EBUSY : 0;
    }
    auto dir = file->cast<HomeDir>();
    auto entries = dir->getEntries();
    for (auto& entry : *entries) {
      if (int err = movable(dir->getChild(entry.name), held)) {
        return err;
      }
    }
    return 0;
  }
  int insert(uint32_t parent, const std::string& name, bool dir) {
    return name.find('\n') == name.npos ? ask(proxy, _home_insert, parent, name.c_str(), dir) : -EINVAL;
  }
  // OPFS moves files only. A crash leaves each under its old or its new path.
  int moveDir(HomeDir& dir, uint32_t from, const std::string& old, int to, Steps& steps) {
    if (to < 0) {
      return to;
    }
    auto entries = dir.getEntries();
    for (auto& entry : *entries) {
      auto child = dir.getChild(entry.name);
      int err;
      if (child->is<DataFile>()) {
        uint32_t file = idOf(child);
        err = ask(proxy, _home_move, file, uint32_t(to), entry.name.c_str());
        if (!err) {
          steps.undo.push_back(
            [=, &dir, this] { return ask(proxy, _home_move, file, dir.id, entry.name.c_str()); });
        }
      } else {
        int made = insert(to, entry.name, true);
        if (made >= 0) {
          steps.undo.push_back([=, this] { return ask(proxy, _home_remove, uint32_t(to), entry.name.c_str()); });
        }
        err = moveDir(*child->cast<HomeDir>(), dir.id, entry.name, made, steps);
      }
      if (err) {
        return err;
      }
    }
    steps.finish.push_back([=, &dir, this] {
      dir.id = to;
      return ask(proxy, _home_remove, from, old.c_str());
    });
    return 0;
  }

  std::shared_ptr<DataFile> insertDataFile(const std::string& name, mode_t) override {
    int child = insert(id, name, false);
    if (child < 0) {
      return nullptr;
    }
    auto made = std::make_shared<HomeFile>(getBackend(), child, 0, emscripten_date_now(), proxy);
    insertChild(name, made);
    return made;
  }
  std::shared_ptr<Directory> insertDirectory(const std::string& name, mode_t mode) override {
    std::shared_ptr<Directory> made;
    if (in_memory() && depth == int(std::size(scratch))) {
      static backend_t memory = createMemoryBackend();
      made = memory->createDirectory(mode);
    } else if (int child = insert(id, name, true); child >= 0) {
      made = std::make_shared<HomeDir>(getBackend(), child, below(name), proxy);
    }
    if (made) {
      insertChild(name, made);
    }
    return made;
  }
  int removeChild(const std::string& name) override {
    auto child = getChild(name);
    int err = child && child->getBackend() == getBackend() ? ask(proxy, _home_remove, id, name.c_str()) : 0;
    return err ? err : MemoryDirectory::removeChild(name);
  }
  // WASMFS has checked that a replaced directory is empty.
  int move(const std::string& name, const std::shared_ptr<File>& file, const std::shared_ptr<File>& replaced) {
    std::vector<File::Handle> held;
    int err = name.find('\n') == name.npos ? movable(file, held) : -EINVAL;
    if (err || (replaced && (err = movable(replaced, held)))) {
      return err;
    }
    if (file->is<DataFile>()) {
      return ask(proxy, _home_move, idOf(file), id, name.c_str());
    }
    Steps steps;
    int to = replaced ? int(idOf(replaced)) : insert(id, name, true);
    if (to >= 0 && !replaced) {
      steps.undo.push_back([&] { return ask(proxy, _home_remove, id, name.c_str()); });
    }
    auto from = file->locked().getParent()->cast<HomeDir>();
    err = moveDir(*file->cast<HomeDir>(), from->id, from->getName(file), to, steps);
    auto run = [](auto step, auto end, const char* failure) {
      for (; step != end; step++) {
        if (int failed = (*step)()) {
          fprintf(stderr, "%s (%s)\n", failure, strerror(-failed));
        }
      }
    };
    if (err) {
      run(steps.undo.rbegin(), steps.undo.rend(), "Undoing a failed directory move failed");
    } else {
      run(steps.finish.begin(), steps.finish.end(), "Moving a directory left an emptied one in OPFS");
    }
    return err;
  }
  int insertMove(const std::string& name, std::shared_ptr<File> file) override {
    bool memory = depth == int(std::size(scratch)) && file->getBackend() != getBackend();
    if (int err = memory ? 0 : move(name, file, getChild(name))) {
      return err;
    }
    MemoryDirectory::removeChild(name);
    return MemoryDirectory::insertMove(name, file);
  }
};

class Home : public Tree<HomeDir> {
public:
  int load() {
    root = std::make_shared<HomeDir>(this, 0, 0, proxy);
    return Tree::load(
      _home_list,
      [&](HomeDir& parent, const std::string& name, uint32_t line) {
        return std::make_shared<HomeDir>(this, line, parent.below(name), proxy);
      },
      [&](uint32_t line, uint64_t, off_t size, double mtime) {
        return std::make_shared<HomeFile>(this, line, size, mtime, proxy);
      });
  }
};

template <class T> int mount(const char* path, mode_t mode) {
  auto tree = std::make_unique<T>();
  if (int err = tree->load()) {
    return err;
  }
  for (auto at = strchr(path + 1, '/'); at; at = strchr(at + 1, '/')) {
    if (mkdir(std::string(path, at).c_str(), 0755) && errno != EEXIST) {
      return -errno;
    }
  }
  return wasmfs_create_directory(path, mode, wasmFS.addBackend(std::move(tree)));
}

}
}

extern "C" uint32_t web_sample(const uint8_t* source, uint32_t length, uint8_t* dest, uint32_t size) {
  return std::max(wasmfs::ask(*wasmfs::dataWorker, _data_sample, source, length, dest, size), 0);
}

extern "C" uint32_t data_reached(void) { return wasmfs::packReached; }

extern "C" void data_hold(uint32_t pack, uint8_t* bytes) {
  auto& held = wasmfs::heldPacks[pack];
  uint8_t* old = held.bytes.exchange(bytes);
  while (held.readers) {
    sched_yield();
  }
  free(old);
}

extern "C" int data_spare(void) {
  wasmfs::packReached = -1; // stops the reader ahead
  int any = 0;
  for (uint32_t pack = 0; pack < std::size(wasmfs::heldPacks); pack++) {
    if (wasmfs::heldPacks[pack].bytes) {
      data_hold(pack, nullptr);
      any = 1;
    }
  }
  return any;
}

// not for the browser's main thread
extern "C" int web_mount(void) {
  int err = wasmfs::mount<wasmfs::Data>("/usr/share/factorio", 0555);
  return err ? err : wasmfs::mount<wasmfs::Home>("/home/web_user", 0777);
}
