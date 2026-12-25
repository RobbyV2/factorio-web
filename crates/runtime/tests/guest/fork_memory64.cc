// The game's background save in small, under the names the runtime knows
#include <algorithm>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <functional>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <string>
#include <sys/stat.h>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <vector>

static std::atomic<int> ended;
static std::vector<unsigned> world(1 << 20);

struct ChildProcessAgent {
  enum class ProcessStatus { Ok };
  int fork(std::function<void(int)> run, std::function<void(int, ProcessStatus)> done);
};
struct Scenario;
struct InfoBoxManager;
enum class SaveType { Normal };
namespace Filesystem {
struct Path {
  std::string name;
};
}
struct AsyncScenarioSaver {
  static void save(std::function<void()>, Scenario*, Filesystem::Path const&, std::string const&, bool, InfoBoxManager*,
                   SaveType, std::function<void()>);
};

static int reading;

__attribute__((noinline)) int ChildProcessAgent::fork(std::function<void(int)> run,
                                                      std::function<void(int, ProcessStatus)>) {
  int fds[2];
  if (pipe(fds)) abort();
  int pid = ::fork();
  if (pid < 0) throw std::string("fork refused");
  if (pid) {
    close(fds[1]);
    reading = fds[0];
    return pid;
  }
  close(fds[0]);
  run(fds[1]);
  _exit(0);
}

static bool fails;

static void write_world(int progress, const char* name) {
  if (fails) _exit(3);
  std::vector<std::vector<unsigned>> blocks;
  for (size_t i = 0; i < 20000; i++) blocks.emplace_back(250 + i % 9 * 50, unsigned(i));
  std::vector<unsigned long> sums(64);
  for (size_t i = 0; i < sums.size(); i += 8) {
    std::vector<std::thread> threads;
    for (size_t j = i; j < i + 8; j++)
      threads.emplace_back([&, j] {
        std::vector<unsigned> own(world.begin() + (j << 14), world.begin() + ((j + 1) << 14));
        for (unsigned v : own) sums[j] = sums[j] * 31 + v;
      });
    for (auto& t : threads) t.join();
    unsigned length = 5;
    if (write(progress, &length, 4) != 4) abort();
    usleep(2000);
    if (write(progress, "tick!", 5) != 5) abort();
  }
  std::string part = std::string(name) + ".tmp";
  FILE* f = fopen(part.c_str(), "wb");
  for (auto s : sums) fprintf(f, "%lx\n", s);
  fwrite(world.data(), sizeof(world[0]), world.size(), f);
  if (fclose(f)) abort();
  struct stat st;
  if (stat(part.c_str(), &st) || st.st_size < 4 << 20 || chmod(part.c_str(), 0644)) abort();
  if (rename(part.c_str(), name) || !access(part.c_str(), F_OK)) abort();
  int found = 0;
  DIR* d = opendir(".");
  while (dirent* e = readdir(d)) found += !strcmp(e->d_name, name);
  closedir(d);
  if (found != 1) abort();
}

__attribute__((noinline)) void AsyncScenarioSaver::save(std::function<void()> before, Scenario*,
                                                        Filesystem::Path const& path, std::string const&, bool,
                                                        InfoBoxManager*, SaveType, std::function<void()>) {
  before();
  static ChildProcessAgent agent;
  int pid = agent.fork([&](int progress) { write_world(progress, path.name.c_str()); }, nullptr);
  printf("child %d\n", pid > 0);
}

static int save(const char* name) {
  AsyncScenarioSaver::save([] {}, nullptr, {name}, name, false, nullptr, SaveType::Normal, nullptr);
  for (auto& v : world) v = ~v;
  int status = -1, bytes = 0;
  auto reports = [&] {
    pollfd p{reading, POLLIN, 0};
    unsigned length;
    char buf[64];
    while (poll(&p, 1, 0) > 0 && read(reading, &length, 4) == 4) {
      if (length > sizeof buf || read(reading, buf, length) != int(length)) abort();
      bytes += length;
    }
  };
  while (!ended) reports();
  ended = 0;
  reports();
  close(reading);
  int pid = waitpid(-1, &status, WNOHANG);
  printf("%s: waited %d, status %x, then %d\n", name, pid > 0, status, waitpid(-1, &status, WNOHANG));
  return bytes;
}

static void check(const char* name) {
  FILE* f = fopen(name, "rb");
  unsigned long sum = 0, n = 0;
  unsigned char buf[4096];
  for (size_t r; (r = fread(buf, 1, sizeof buf, f)) > 0; n += r)
    for (size_t i = 0; i < r; i++) sum = sum * 31 + buf[i];
  fclose(f);
  printf("%s: %lu bytes, sum %lx\n", name, n, sum);
}

// A child that took a block's content for a free list's link would write into the world.
static std::atomic<bool> quiet;
static std::atomic<unsigned**> blocks[1 << 14];
static void churn(unsigned seed, unsigned steps) {
  for (unsigned step = 0; step != steps && !quiet; step++) {
    seed = seed * 1664525 + 1013904223;
    auto& slot = blocks[seed >> 18];
    unsigned** block = nullptr;
    if (step >> 13 & 1) {
      block = slot.exchange(nullptr);
    } else {
      size_t size = 125 + (seed >> 8) % 9 * 25;
      block = new unsigned*[size];
      std::fill_n(block, size, &world[seed % world.size() & ~63]);
      block = slot.exchange(block);
    }
    delete[] block;
  }
}

int main() {
  struct sigaction sa {};
  sa.sa_handler = [](int) { ended = 1; };
  sigaction(SIGCHLD, &sa, nullptr);
  unsigned x = 1;
  for (auto& v : world) v = x = x * 1664525 + 1013904223;
  std::vector<std::thread> threads;
  // qemu cannot fork beside other threads.
  if (getenv("FORK_BESIDE_THREADS")) {
    for (unsigned i = 1; i <= 8; i++) std::thread(churn, i, 12000).join();
    for (unsigned i = 1; i <= 4; i++) threads.emplace_back(churn, i, ~0u);
  }
  printf("%d bytes of progress\n", save("first"));
  check("first");
  // Too soon for another child: saved in place, without progress.
  save("second");
  check("second");
  check("first");
  usleep(6000000);
  printf("%d bytes of progress\n", save("third"));
  check("third");
  fails = true;
  usleep(6000000);
  save("fourth");
  printf("%d\n", access("fourth", F_OK));
  // After a failed child the page saves in place.
  fails = false;
  usleep(6000000);
  save("fifth");
  check("fifth");
  quiet = true;
  for (auto& t : threads) t.join();
}
