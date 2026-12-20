#include <arpa/inet.h>
#include <arpa/nameser.h>
#include <errno.h>
#include <fcntl.h>
#include <net/if.h>
#include <netdb.h>
#include <poll.h>
#include <pthread.h>
#include <resolv.h>
#include <stdio.h>
#include <string.h>
#include <sys/select.h>
#include <sys/sendfile.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <unistd.h>

static void pton(int af, const char *s) {
  unsigned char b[16];
  char t[INET6_ADDRSTRLEN];
  int r = inet_pton(af, s, b);
  printf("pton %d %s: %d %s\n", af, s, r, r == 1 ? inet_ntop(af, b, t, sizeof t) : "");
}

static void gai(const char *node, const char *serv, int family, int socktype, int flags) {
  struct addrinfo h = {.ai_flags = flags, .ai_family = family, .ai_socktype = socktype}, *res;
  int r = getaddrinfo(node, serv, &h, &res);
  printf("gai %s %s %d %d %d: %d", node ? node : "-", serv ? serv : "-", family, socktype, flags, r);
  if (r) {
    printf(" %s\n", gai_strerror(r));
    return;
  }
  for (struct addrinfo *p = res; p; p = p->ai_next) {
    char host[NI_MAXHOST], port[NI_MAXSERV];
    int e = getnameinfo(p->ai_addr, p->ai_addrlen, host, sizeof host, port, sizeof port, NI_NUMERICHOST | NI_NUMERICSERV);
    printf(" [%d %d %d %u %d %s %s %s]", p->ai_family, p->ai_socktype, p->ai_protocol, p->ai_addrlen, e, host, port,
           p->ai_canonname ? p->ai_canonname : "-");
  }
  printf("\n");
  freeaddrinfo(res);
}

static void result(const char *what, long r) { printf("%s %ld %d\n", what, r, r < 0 ? errno : 0); }

// SRV answer with compressed owner and target names. Parse it without a DNS server.
static void srv(void) {
  const unsigned char msg[] = {
      0, 1, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0,
      9, '_','f','a','c','t','o','r','i','o', 4, '_','u','d','p', 4, 't','e','s','t', 0, 0, 33, 0, 1,
      0xc0, 12, 0, 33, 0, 1, 0, 0, 0, 60, 0, 13, 0, 1, 0, 2, 0x85, 0x95, 4, 'p','l','a','y', 0xc0, 27,
  };
  ns_msg h;
  ns_rr r;
  memset(&r, 0xff, sizeof r);
  result("truncated", ns_initparse(msg, sizeof msg - 1, &h));
  result("parse", ns_initparse(msg, sizeof msg, &h));
  printf("header %d %d %ld\n", ns_msg_id(h), ns_msg_count(h, ns_s_an), (long)ns_msg_size(h));
  result("answer", ns_parserr(&h, ns_s_an, -1, &r));
  const unsigned char *data = ns_rr_rdata(r);
  char name[NS_MAXDNAME];
  result("target", dn_expand(ns_msg_base(h), ns_msg_end(h), data + 6, name, sizeof name));
  printf("%s %d %d %u %d %u %u %u %s\n", ns_rr_name(r), ns_rr_type(r), ns_rr_class(r), ns_rr_ttl(r),
         ns_rr_rdlen(r), ns_get16(data), ns_get16(data + 2), ns_get16(data + 4), name);
  result("end", ns_parserr(&h, ns_s_an, -1, &r));
}

static void revents(const char *what, int fd) {
  struct pollfd p = {fd, POLLIN | POLLOUT, 0};
  int r = poll(&p, 1, 0);
  printf("%s poll %d revents %x\n", what, r, p.revents);
}

static int closing[2];

static void *closer(void *arg) {
  usleep(50000);
  close(closing[0]);
  return arg;
}

// socketpair ends shut down or closed on one side, and the fd calls that reach a socket
static void pairs(void) {
  int sv[2];
  socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
  result("shutdown wr", shutdown(sv[0], SHUT_WR));
  revents("peer of shut_wr", sv[1]);
  revents("shut_wr", sv[0]);
  result("send to shut_wr end", send(sv[1], "x", 1, MSG_NOSIGNAL));
  close(sv[0]);
  revents("peer of closed", sv[1]);
  result("send to closed", send(sv[1], "x", 1, MSG_NOSIGNAL));
  char b[16] = {0};
  result("recv from closed", recv(sv[1], b, sizeof b, 0));
  result("recv from closed", recv(sv[1], b, sizeof b, 0));
  close(sv[1]);

  socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
  result("shutdown rd", shutdown(sv[0], SHUT_RD));
  result("send to shut_rd end", send(sv[1], "x", 1, MSG_NOSIGNAL));
  revents("peer of shut_rd", sv[1]);
  revents("shut_rd", sv[0]);
  close(sv[0]);
  close(sv[1]);

  socketpair(AF_UNIX, SOCK_STREAM, 0, closing);
  pthread_t t;
  pthread_create(&t, 0, closer, 0);
  result("recv while the peer closes", recv(closing[1], b, sizeof b, 0));
  pthread_join(t, 0);
  fd_set r, w;
  FD_ZERO(&r);
  FD_ZERO(&w);
  FD_SET(closing[1], &r);
  FD_SET(closing[1], &w);
  struct timeval tv = {0, 0};
  result("select", select(closing[1] + 1, &r, &w, NULL, &tv));
  printf("r %d w %d\n", FD_ISSET(closing[1], &r), FD_ISSET(closing[1], &w));
  // glibc folds whole seconds of tv_usec into tv_sec; Linux reads no further than its fd table
  FD_SET(closing[1], &r);
  struct timeval over = {0, 1500000};
  result("select over a second", select(closing[1] + 1, &r, NULL, NULL, &over));
  result("select 2000", select(2000, NULL, NULL, NULL, &tv));
  close(closing[1]);
  struct pollfd ps[2] = {{-1, POLLIN, 0}, {99, POLLIN, 0}};
  result("poll none and closed", poll(ps, 2, 0));
  printf("revents %x %x\n", ps[0].revents, ps[1].revents);

  socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
  struct iovec v[2] = {{"ab", 2}, {"cd", 2}};
  result("writev", writev(sv[0], v, 2));
  result("recv", recv(sv[1], b, sizeof b - 1, MSG_DONTWAIT));
  printf("got [%s]\n", b);
  result("lseek", lseek(sv[0], 0, SEEK_CUR));
  struct stat st;
  result("fstat", fstat(sv[0], &st));
  printf("mode %o size %lld\n", st.st_mode, (long long)st.st_size);
  int f = open("file", O_CREAT | O_RDWR | O_TRUNC, 0644);
  write(f, "hello world", 11);
  lseek(f, 0, SEEK_SET);
  result("sendfile", sendfile(sv[0], f, NULL, 64));
  memset(b, 0, sizeof b);
  result("recv", recv(sv[1], b, sizeof b - 1, MSG_DONTWAIT));
  printf("got [%s] offset %lld\n", b, (long long)lseek(f, 0, SEEK_CUR));
  int d = dup2(f, sv[0]);
  result("dup2 onto a socket", d < 0 ? d : d == sv[0]);
  revents("peer of replaced", sv[1]);
  result("write replaced", write(sv[0], "!", 1));
  result("send replaced", send(sv[0], "!", 1, MSG_NOSIGNAL));
  close(sv[0]);
  close(sv[1]);
  close(f);

  socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
  close(sv[0]);
  f = open("file", O_RDWR);
  printf("number reused %d\n", f == sv[0]);
  result("write file", write(f, "HELLO", 5));
  close(f);
  close(sv[1]);
  f = open("file", O_RDONLY);
  memset(b, 0, sizeof b);
  result("read file", read(f, b, sizeof b - 1));
  printf("file [%s]\n", b);
  close(f);
}

int main(void) {
  srv();
  const char *v4[] = {"127.0.0.1", "0.0.0.0", "255.255.255.255", "1.2.3", "01.2.3.4", "256.1.1.1", "1.2.3.4.5", "1..2.3", ""};
  const char *v6[] = {"::", "::1", "1::", "2001:db8::8:800:200c:417a", "::ffff:192.0.2.1", "::192.0.2.1",
                      "1:2:3:4:5:6:7:8", "1:0:0:2:0:0:0:3", "1:0:0:0:2:0:0:3", "fe80::1:2:3:4:5:6", "1:2:3:4:5:6:7::",
                      "::2:3:4:5:6:7:8", "1::2::3", ":::", "12345::", "1:2:3:4:5:6:7:8:9", "::ffff:1.2.3", "1:2:3:4:5:6:1.2.3.4",
                      "ABCD::EF", ":1::", "1::2:"};
  for (unsigned i = 0; i < sizeof v4 / sizeof *v4; i++) pton(AF_INET, v4[i]);
  for (unsigned i = 0; i < sizeof v6 / sizeof *v6; i++) pton(AF_INET6, v6[i]);
  unsigned char b4[4] = {10, 0, 0, 1};
  char small[8];
  errno = 0;
  printf("ntop small %p %d\n", (void *)inet_ntop(AF_INET, b4, small, sizeof small), errno);
  printf("htons %x ntohs %x\n", htons(0x1234), ntohs(0xabcd));

  gai("127.0.0.1", "34197", AF_INET, SOCK_DGRAM, 0);
  gai("127.0.0.1", "80", AF_UNSPEC, 0, 0);
  gai("::1", "443", AF_INET6, SOCK_STREAM, AI_CANONNAME);
  gai("10.1.2.3", NULL, AF_INET, SOCK_STREAM, AI_CANONNAME);
  gai(NULL, "34197", AF_INET, SOCK_DGRAM, AI_PASSIVE);
  gai(NULL, "34197", AF_INET6, SOCK_DGRAM, AI_PASSIVE);
  gai(NULL, "1", AF_INET, SOCK_STREAM, 0);
  gai(NULL, "65536", AF_INET, SOCK_STREAM, AI_NUMERICSERV);
  gai("1.2.3.4", "x", AF_INET, SOCK_STREAM, AI_NUMERICSERV);
  gai("not a host", NULL, AF_INET, 0, AI_NUMERICHOST);
  gai("127.1", "80", AF_INET, SOCK_STREAM, AI_NUMERICHOST);
  gai("0x7f.1", "80", AF_UNSPEC, SOCK_STREAM, 0);
  gai(NULL, NULL, AF_INET, 0, 0);
  gai("::1", "1", AF_INET, 0, 0);
  gai("1.2.3.4", "1", AF_INET, 7, 0);
  for (int e = -12; e < 0; e++) printf("gai_strerror %d %s\n", e, gai_strerror(e));

  errno = 0;
  printf("if_nametoindex %u %d\n", if_nametoindex("nosuchif0"), errno);

  int sv[2];
  result("socketpair", socketpair(AF_UNIX, SOCK_STREAM, 0, sv));
  struct pollfd p[2] = {{sv[0], POLLIN | POLLOUT, 0}, {sv[1], POLLIN, 0}};
  result("poll", poll(p, 2, 0));
  printf("revents %x %x\n", p[0].revents, p[1].revents);
  result("send", send(sv[0], "hello", 5, 0));
  result("poll", poll(p, 2, 1000));
  printf("revents %x %x\n", p[0].revents, p[1].revents);
  char buf[16] = {0};
  result("peek", recv(sv[1], buf, 3, MSG_PEEK));
  result("recv", recv(sv[1], buf, sizeof buf - 1, 0));
  printf("data %s\n", buf);
  result("nonblock", fcntl(sv[1], F_SETFL, fcntl(sv[1], F_GETFL) | O_NONBLOCK));
  result("recv", recv(sv[1], buf, sizeof buf, 0));
  fd_set r;
  FD_ZERO(&r);
  FD_SET(sv[1], &r);
  struct timeval tv = {0, 1000};
  result("select", select(sv[1] + 1, &r, NULL, NULL, &tv));
  printf("isset %d\n", FD_ISSET(sv[1], &r));
  result("send", send(sv[0], "xy", 2, MSG_DONTWAIT));
  FD_SET(sv[1], &r);
  result("select", select(sv[1] + 1, &r, NULL, NULL, NULL));
  printf("isset %d\n", FD_ISSET(sv[1], &r));
  result("recv", recv(sv[1], buf, 1, 0));
  result("shutdown", shutdown(sv[0], SHUT_WR));
  result("recv", recv(sv[1], buf, sizeof buf, 0));
  result("recv", recv(sv[1], buf, sizeof buf, 0));
  result("send", send(sv[0], "z", 1, MSG_NOSIGNAL));

  int u = socket(AF_INET, SOCK_DGRAM, 0);
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(39871), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  result("bind", bind(u, (struct sockaddr *)&a, sizeof a));
  result("bind again", bind(u, (struct sockaddr *)&a, sizeof a));
  socklen_t n = sizeof a;
  memset(&a, 0, sizeof a);
  result("getsockname", getsockname(u, (struct sockaddr *)&a, &n));
  char text[INET_ADDRSTRLEN];
  printf("name %u %d %s %u\n", n, a.sin_family, inet_ntop(AF_INET, &a.sin_addr, text, sizeof text), ntohs(a.sin_port));
  int one = 1, v = -1;
  n = sizeof v;
  result("setsockopt", setsockopt(u, SOL_SOCKET, SO_BROADCAST, &one, sizeof one));
  result("getsockopt", getsockopt(u, SOL_SOCKET, SO_BROADCAST, &v, &n));
  printf("broadcast %d %u\n", v, n);
  result("getsockopt", getsockopt(u, SOL_SOCKET, SO_TYPE, &v, &n));
  printf("type %d\n", v);
  result("getsockopt", getsockopt(u, SOL_SOCKET, SO_ERROR, &v, &n));
  printf("error %d\n", v);
  result("send", send(u, "x", 1, 0));
  result("recv", recv(u, buf, sizeof buf, MSG_DONTWAIT));
  struct timeval to = {0, 20000};
  result("setsockopt", setsockopt(u, SOL_SOCKET, SO_RCVTIMEO, &to, sizeof to));
  result("recv", recv(u, buf, sizeof buf, 0));
  struct timeval neg = {-1, 0};
  result("setsockopt negative", setsockopt(u, SOL_SOCKET, SO_RCVTIMEO, &neg, sizeof neg));
  result("recv", recv(u, buf, sizeof buf, 0));
  struct pollfd pu = {u, POLLIN | POLLOUT, 0};
  result("poll", poll(&pu, 1, 0));
  printf("revents %x\n", pu.revents);

  int t = socket(AF_INET6, SOCK_STREAM | SOCK_NONBLOCK, 0);
  struct pollfd pt = {t, POLLIN | POLLOUT, 0};
  result("poll", poll(&pt, 1, 0));
  printf("revents %x\n", pt.revents);
  result("recv", recv(t, buf, sizeof buf, 0));
  result("send", send(t, "x", 1, MSG_NOSIGNAL));
  printf("nonblocking %d\n", (fcntl(t, F_GETFL) & O_NONBLOCK) != 0);

  // shutting down reading ends a UDP receive with 0, connected or not
  int c = socket(AF_INET, SOCK_DGRAM, 0);
  a.sin_port = htons(39873);
  result("connect", connect(c, (struct sockaddr *)&a, sizeof a));
  result("shutdown rd", shutdown(c, SHUT_RD));
  result("recv", recv(c, buf, sizeof buf, 0));
  close(c);
  c = socket(AF_INET, SOCK_DGRAM, 0);
  result("shutdown unconnected", shutdown(c, SHUT_RD));
  result("recv", recv(c, buf, sizeof buf, 0));
  close(c);
  pairs();
  return 0;
}
