#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/sendfile.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/uio.h>
#include <termios.h>
#include <unistd.h>

static void say(const char *what, long r) {
  if (r < 0)
    printf("%s: -1 errno %d\n", what, errno);
  else
    printf("%s: %ld\n", what, r);
}

static void st(const char *path, int follow) {
  struct stat s;
  if ((follow ? stat(path, &s) : lstat(path, &s)) != 0) {
    printf("stat %s: errno %d\n", path, errno);
    return;
  }
  printf("stat %s: type %o perm %o size %lld nlink %lu\n", path, s.st_mode & S_IFMT, s.st_mode & 07777,
         (long long)s.st_size, S_ISDIR(s.st_mode) ? 0ul : (unsigned long)s.st_nlink);
}

static void show(const char *path) {
  char b[64];
  int fd = open(path, O_RDONLY);
  ssize_t n = read(fd, b, sizeof b - 1);
  close(fd);
  b[n < 0 ? 0 : n] = 0;
  printf("%s [%s]\n", path, b);
}

static void files(void) {
  int fd = open("a", O_CREAT | O_EXCL | O_WRONLY, 0644);
  say("write", write(fd, "hello", 5));
  struct iovec v[] = {{"ab", 2}, {"", 0}, {"cd", 2}};
  say("writev", writev(fd, v, 3));
  say("lseek cur", lseek(fd, 0, SEEK_CUR));
  say("lseek set", lseek(fd, 2, SEEK_SET));
  say("write", write(fd, "X", 1));
  say("lseek end", lseek(fd, 1, SEEK_END));
  say("lseek bad", lseek(fd, -100, SEEK_SET));
  say("read wronly", read(fd, v, 1));
  say("close", close(fd));
  say("close again", close(fd));
  show("a");
  st("a", 1);
  say("open excl", open("a", O_CREAT | O_EXCL | O_WRONLY, 0644));
  say("open missing", open("missing", O_RDONLY));
  say("open file as dir", open("a", O_RDONLY | O_DIRECTORY));
  say("mkdir", mkdir("d", 0755));
  say("mkdir again", mkdir("d", 0755));
  st("d", 1);
  fd = open("d", O_RDONLY | O_DIRECTORY);
  say("dir has O_DIRECTORY", (fcntl(fd, F_GETFL) & O_DIRECTORY) != 0);
  close(fd);
  say("open dir for writing", open("d", O_WRONLY));
  say("openat", fd = openat(AT_FDCWD, "a", O_RDONLY | O_CLOEXEC));
  close(fd);

  say("symlink", symlink("a", "l"));
  char b[64] = {0};
  say("readlink", readlink("l", b, sizeof b));
  printf("link target [%s]\n", b);
  say("readlink file", readlink("a", b, sizeof b));
  say("open nofollow", open("l", O_RDONLY | O_NOFOLLOW));
  st("l", 0);
  st("l", 1);
  say("link", link("a", "h"));
  st("a", 1);

  fd = open("a", O_RDWR);
  say("getfl", fcntl(fd, F_GETFL) & (O_ACCMODE | O_APPEND | O_NONBLOCK));
  say("setfl", fcntl(fd, F_SETFL, O_APPEND | O_NONBLOCK));
  say("getfl", fcntl(fd, F_GETFL) & (O_ACCMODE | O_APPEND | O_NONBLOCK));
  say("setfd", fcntl(fd, F_SETFD, FD_CLOEXEC));
  say("dupfd at least 10", fcntl(fd, F_DUPFD, 10) >= 10);
  say("dup2", dup2(fd, 20));
  say("write dup", write(20, "!", 1));
  close(20);
  say("flock", flock(fd, LOCK_EX | LOCK_NB));
  say("flock shared", flock(fd, LOCK_SH));
  say("unlock", flock(fd, LOCK_UN));
  say("flock bad fd", flock(-1, LOCK_EX));
  say("flock bad op", flock(fd, LOCK_SH | LOCK_EX));
  say("ftruncate", ftruncate(fd, 3));
  st("a", 1);
  say("truncate", truncate("a", 20));
  st("a", 1);
  say("fallocate", posix_fallocate(fd, 0, 100));
  st("a", 1);
  say("fdatasync", fdatasync(fd));
  say("fchmod", fchmod(fd, 0640));
  st("a", 1);
  say("tcgetattr file", tcgetattr(fd, &(struct termios){0}));
  say("tcsetattr file", tcsetattr(fd, TCSANOW, &(struct termios){0}));
  say("ioctl winsize file", ioctl(fd, TIOCGWINSZ, &(struct winsize){0}));
  close(fd);
  say("chmod", chmod("a", 0600));
  st("a", 1);
  say("fchmodat", fchmodat(AT_FDCWD, "a", 0604, 0));
  st("a", 1);
  say("chown", chown("a", -1, -1));
  say("access r", access("a", R_OK));
  say("access x", access("a", X_OK));
  say("access missing", access("missing", F_OK));
  struct timespec t[2] = {{1000000000, 0}, {1234567890, 0}};
  say("utimensat", utimensat(AT_FDCWD, "a", t, 0));
  struct stat s;
  stat("a", &s);
  printf("times %lld %lld\n", (long long)s.st_atim.tv_sec, (long long)s.st_mtim.tv_sec);
  struct timespec omit[2] = {{0, UTIME_OMIT}, {7, 0}};
  utimensat(AT_FDCWD, "a", omit, 0);
  stat("a", &s);
  printf("times %lld %lld\n", (long long)s.st_atim.tv_sec, (long long)s.st_mtim.tv_sec);
  fd = open("a", O_RDONLY);
  fstat(fd, &s);
  printf("fstat size %lld\n", (long long)s.st_size);
  close(fd);
  say("fstat bad", fstat(-1, &s));
  struct statvfs vfs;
  say("statvfs", statvfs(".", &vfs) == 0 && vfs.f_bsize > 0 && vfs.f_namemax > 0);
  say("statvfs missing", statvfs("missing", &vfs));
}

static void copying(void) {
  char data[10000], back[20000];
  for (int i = 0; i < 10000; i++) data[i] = (char)(i * 13 + i / 256);
  int fd = open("src", O_CREAT | O_WRONLY, 0644);
  write(fd, data, sizeof data);
  close(fd);
  int in = open("src", O_RDONLY), out = open("dst", O_CREAT | O_WRONLY | O_TRUNC, 0644);
  off_t off = 100;
  say("sendfile at", sendfile(out, in, &off, 5000));
  printf("offset %lld fd at %lld\n", (long long)off, (long long)lseek(in, 0, SEEK_CUR));
  say("sendfile", sendfile(out, in, NULL, 20000));
  say("fd at", lseek(in, 0, SEEK_CUR));
  say("sendfile at end", sendfile(out, in, NULL, 10));
  say("sendfile bad", sendfile(out, -1, NULL, 10));
  close(in);
  close(out);
  fd = open("dst", O_RDONLY);
  ssize_t n = read(fd, back, sizeof back);
  close(fd);
  printf("dst %zd same %d\n", n, n == 15000 && !memcmp(back, data + 100, 5000) && !memcmp(back + 5000, data, 10000));

  int p[2];
  say("pipe", pipe(p));
  say("write pipe", write(p[1], "pipe", 4));
  char b[8] = {0};
  say("read pipe", read(p[0], b, sizeof b));
  printf("pipe [%s]\n", b);
  say("lseek pipe", lseek(p[0], 0, SEEK_CUR));
  close(p[0]);
  close(p[1]);
  say("pipe2", pipe2(p, O_CLOEXEC | O_NONBLOCK));
  say("pipe2 nonblock", (fcntl(p[0], F_GETFL) & O_NONBLOCK) != 0);
  say("read empty", read(p[0], b, 1));
  close(p[0]);
  close(p[1]);

  char name[] = "tmpXXXXXX";
  fd = mkostemp(name, O_CLOEXEC);
  say("mkostemp", fd >= 0 && strncmp(name, "tmp", 3) == 0 && strcmp(name, "tmpXXXXXX") != 0);
  close(fd);
  rename(name, "tmp");
  st("tmp", 1);
  say("unlink", unlink("tmp"));
  say("unlink again", unlink(name));
}

static void renaming(void) {
  int fd = open("b", O_CREAT | O_WRONLY | O_TRUNC, 0644);
  write(fd, "old", 3);
  close(fd);
  say("rename over", rename("a", "b"));
  st("a", 1);
  show("b");
  say("rename missing", rename("a", "c"));
  say("rename onto dir", rename("b", "d"));
  mkdir("d/sub", 0755);
  say("unlink dir", unlink("d"));
  say("rmdir full", unlinkat(AT_FDCWD, "d", AT_REMOVEDIR));
  say("unlinkat", unlinkat(AT_FDCWD, "h", 0));
  say("remove file", remove("l"));
  say("remove dir", remove("d/sub"));
  say("remove missing", remove("missing"));
}

static int cmp(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

static int visible(const struct dirent *e) { return e->d_name[0] != '.'; }

static int none(const struct dirent *e) {
  errno = EIO;
  return e == NULL;
}

static jmp_buf out;
static int calls;

static int leave_second(const struct dirent *e) {
  if (++calls == 2) longjmp(out, 1);
  return e != NULL;
}

static int leave_first(const struct dirent **a, const struct dirent **b) {
  calls++;
  longjmp(out, a != b);
}

static void directories(void) {
  close(open("d/x", O_CREAT | O_WRONLY, 0644));
  close(open("d/y", O_CREAT | O_WRONLY, 0644));
  mkdir("d/sub", 0755);
  symlink("x", "d/link");
  DIR *dir = opendir("d");
  say("dirfd", dirfd(dir) >= 0);
  char *names[16];
  int n = 0;
  struct dirent *e;
  errno = 0;
  while ((e = readdir(dir)) && n < 16) {
    char *s = malloc(300);
    snprintf(s, 300, "%s type %d", e->d_name, e->d_type);
    names[n++] = s;
  }
  printf("end errno %d\n", errno);
  closedir(dir);
  qsort(names, n, sizeof *names, cmp);
  for (int i = 0; i < n; i++) {
    printf("entry %s\n", names[i]);
    free(names[i]);
  }
  dir = fdopendir(open("d", O_RDONLY | O_DIRECTORY));
  n = 0;
  while (readdir(dir)) n++;
  printf("fdopendir entries %d\n", n);
  closedir(dir);
  errno = 0;
  printf("opendir missing %p errno %d\n", (void *)opendir("missing"), errno);
  errno = 0;
  printf("opendir file %p errno %d\n", (void *)opendir("b"), errno);
  struct dirent **list;
  n = scandir("d", &list, visible, alphasort);
  printf("scandir %d", n);
  for (int i = 0; i < n; i++) {
    printf(" %s", list[i]->d_name);
    free(list[i]);
  }
  printf("\n");
  free(list);
  say("scandir missing", scandir("missing", &list, NULL, NULL));
  list = (struct dirent **)&n;
  errno = EPERM;
  n = scandir("d", &list, none, alphasort);
  printf("scandir none %d list %p errno %d\n", n, (void *)list, errno);
  // a filter or comparison leaving by longjmp ends scandir there
  if (setjmp(out) == 0) scandir("d", &list, leave_second, alphasort);
  printf("filter left after %d calls\n", calls);
  calls = 0;
  if (setjmp(out) == 0) scandir("d", &list, NULL, leave_first);
  printf("comparison left after %d calls\n", calls);
}

static void paths(const char *exe) {
  char cwd[4096], b[4096];
  say("getcwd", getcwd(cwd, sizeof cwd) == cwd);
  char *dyn = getcwd(NULL, 0);
  say("getcwd alloc", strcmp(dyn, cwd) == 0);
  free(dyn);
  errno = 0;
  printf("getcwd small %p errno %d\n", (void *)getcwd(b, 2), errno);
  errno = 0;
  printf("getcwd zero %p errno %d\n", (void *)getcwd(b, 0), errno);
  size_t len = strlen(cwd);
  char *r = realpath("d/../d/x", NULL);
  printf("realpath [%s]\n", r && !strncmp(r, cwd, len) ? r + len : "?");
  free(r);
  printf("realpath buf [%s]\n", realpath("./d/link", b) == b && !strncmp(b, cwd, len) ? b + len : "?");
  errno = 0;
  printf("realpath missing %p errno %d\n", (void *)realpath("missing/x", b), errno);
  say("chdir", chdir("d"));
  getcwd(b, sizeof b);
  printf("cwd [%s]\n", !strncmp(b, cwd, len) ? b + len : "?");
  show("x");
  // resolved when the program started, as Linux resolves it at exec
  ssize_t n = readlink("/proc/self/exe", b, sizeof b - 1);
  b[n < 0 ? 0 : n] = 0;
  say("chdir back", chdir(".."));
  r = realpath(exe, NULL);
  printf("exe absolute %d same %d\n", b[0] == '/', r && !strcmp(b, r));
  free(r);
  say("exe truncated", readlink("/proc/self/exe", b, 4));
  say("exe none", readlink("/proc/self/exe", b, 0));
  say("chdir missing", chdir("missing"));
}

int main(int argc, char **argv) {
  files();
  copying();
  renaming();
  directories();
  paths(argc > 0 ? argv[0] : "");
  return 0;
}
