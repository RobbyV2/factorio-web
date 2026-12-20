// The browser's file system for the game: its read-only data at /usr/share/factorio (the Linux install location,
// so the game finds it without a config file) and its home directory, /home/web_user (Emscripten's HOME), both in
// OPFS. files.js lists each tree once, at mount, with file sizes and modification times, and serves each backend's
// calls on the backend's proxy thread: lookups, stat and listings never wait for the network or OPFS.
//
// data.txt names the pack and byte offset for every file. Installed packs are
// ready at mount. During installation, only a read of a missing pack waits.
//
// The home is the OPFS directory web_user. Its times survive a reload, which the game's Continue button and save list
// sort by. A file's contents go through a sync access handle while the game has it open for writing. Every change
// reaches OPFS before its call returns and a closed file is flushed to disk, so a reload or crash keeps what the game
// finished writing. Directories made in the game's scratch directory, .factorio/temp, live in memory instead: a new
// game, a load and each of the main menu's background scenes write and delete up to 300 files and directories in
// them, and Firefox commits each OPFS entry change and each sync access handle's open and close to disk (25-70 ms).
// Moves between them and OPFS fail with EXDEV. Files directly in .factorio/temp, such as a multiplayer map download,
// stay in OPFS, out of wasm memory.
#include <emscripten/html5.h>
#include <fcntl.h>
#include <sys/stat.h>

#include <algorithm>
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

// Calls taking a proxying context answer through their last argument: 0 or a result, or a negative errno.
extern "C" {
void _data_list(em_proxying_ctx* ctx, char** list, int* out);
void _data_open(em_proxying_ctx* ctx, uint32_t pack, int* out);
ssize_t _data_read(uint8_t* buf, size_t len, uint32_t pack, uint32_t offset);
uint32_t _data_sample(const uint8_t* source, uint32_t length, uint8_t* dest, uint32_t size);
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
}

namespace wasmfs {
namespace {

using emscripten::ProxyWorker;

int ask(ProxyWorker& proxy, auto call, auto... args) {
  int out;
  proxy([&](auto ctx) { call(ctx.ctx, args..., &out); });
  return out;
}

// WASMFS creates files and symlinks without checking the directory's write permission.
struct Dir : MemoryDirectory {
  using MemoryDirectory::insertChild;
  using MemoryDirectory::MemoryDirectory;
  std::shared_ptr<DataFile> insertDataFile(const std::string&, mode_t) override { return nullptr; }
  std::shared_ptr<Symlink> insertSymlink(const std::string&, const std::string&) override { return nullptr; }
};

// A file of a listed tree. Its time stays the same on every launch, for caches the game keys on the data's times and
// for the save list, which sorts by the home's.
class ListedFile : public DataFile {
protected:
  off_t size;
  ProxyWorker& proxy;

  off_t getSize() override { return size; }

public:
  uint32_t id; // what files.js knows the file by

  ListedFile(mode_t mode, backend_t backend, uint32_t id, off_t size, double time, ProxyWorker& proxy)
    : DataFile(mode, backend), size(size), proxy(proxy), id(id) {
    atime = mtime = ctime = time;
  }
};

// A backend whose tree files.js lists once, at mount, a line per entry: "path/" for a directory, parents first, and
// "position size mtime path" for a file, mtime in milliseconds. A malformed line, or one in a missing directory, is left
// out with a message.
template <class D> class Tree : public Backend {
protected:
  ProxyWorker proxy;
  std::shared_ptr<D> root;

  // `dir` and `file` make the entry of a line, counted from 1.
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
  // Called once, by the mount: the directory it creates is the listed tree.
  std::shared_ptr<Directory> createDirectory(mode_t) override { return root; }
  std::shared_ptr<Symlink> createSymlink(std::string) override { return nullptr; }
};

class GameFile : public ListedFile {
  uint32_t start;

  int open(oflags_t) override { return 0; }
  int close() override { return 0; }
  ssize_t read(uint8_t* buf, size_t len, off_t offset) override {
    if (!len || offset >= size) {
      return 0;
    }
    ssize_t n;
    auto read = [&] { n = _data_read(buf, std::min<off_t>(len, size - offset), id, start + offset); };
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

// Its id, as a home directory's, is its line of the listing, or its place among later creations. Reads of a file
// opened only for reading come from a snapshot of it, which costs no commit in Firefox.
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
  // truncate() reaches a closed file, which needs a handle for the call.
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
  bool writable = false; // with a sync access handle open, under which OPFS neither moves nor removes the file

  HomeFile(backend_t backend, uint32_t id, off_t size, double time, ProxyWorker& proxy)
    : ListedFile(S_IRUGO | S_IWUGO, backend, id, size, time, proxy) {}
};

// The listing is line based, so names with a newline are refused: creating one fails with EIO (WASMFS's errno for
// any failed creation), moving onto one with EINVAL.
struct HomeDir : Dir {
  uint32_t id;
  int depth; // how many leading names of the scratch path lead here, or -1
  ProxyWorker& proxy;

  // A directory move's OPFS calls to undo, should it fail, or to finish it.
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
  // 0, or why OPFS cannot move the entry: it, or an entry under it, is in another backend or open for writing. Every
  // entry checked stays locked in `held`, so none opens or closes before the move ends.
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
  // OPFS moves files only (Chromium has no directory move, and Firefox's leaves the handles of the files inside at
  // the old path), so a directory, entry `old` of OPFS directory `from`, moves as the directory `to` filled file by
  // file, and the emptied old directories go once every file has moved: a crash leaves each file under the old or the
  // new path.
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
    if (depth == int(std::size(scratch))) {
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
  // A replaced directory is empty (WASMFS checks) and becomes the moved one's new directory.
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
  // A memory directory in .factorio/temp moves only in memory.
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

// Lists a tree, then mounts it at `path`, making the directories above it.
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

} // namespace
} // namespace wasmfs

// The same worker owns the read-only handles for both halves of a cache hit.
extern "C" uint32_t web_sample(const uint8_t* source, uint32_t length, uint8_t* dest, uint32_t size) {
  uint32_t bytes = 0;
  (*wasmfs::dataWorker)([&] { bytes = _data_sample(source, length, dest, size); });
  return bytes;
}

// Runs on a thread other than the browser's main thread, before the game starts. Returns 0 or a negative errno.
extern "C" int web_mount(void) {
  int err = wasmfs::mount<wasmfs::Data>("/usr/share/factorio", 0555);
  return err ? err : wasmfs::mount<wasmfs::Home>("/home/web_user", 0777);
}
