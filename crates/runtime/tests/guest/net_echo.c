// Needs UDP and TCP echo servers on localhost port ECHO_PORT, nothing on ECHO_PORT + 1, UDP port HOST_PORT free, and,
// translated, a relay at WISP_URL that reaches the servers and leases HOST_PORT.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static void result(const char *what, long r) { printf("%s %ld %d\n", what, r, r < 0 ? errno : 0); }

static struct addrinfo *resolve(const char *port, int socktype) {
  struct addrinfo h = {.ai_family = AF_INET, .ai_socktype = socktype}, *res;
  int r = getaddrinfo("localhost", port, &h, &res);
  printf("getaddrinfo %d\n", r);
  return r ? NULL : res;
}

static unsigned sum(const unsigned char *b, size_t n) {
  unsigned s = 0;
  for (size_t i = 0; i < n; i++) s = s * 31 + b[i];
  return s;
}

// 8 MiB in 64 KiB sends outruns the relay's buffer of 128 DATA packets, so its CONTINUE packets pace the sender
static unsigned char out[1 << 23], in[1 << 23];

static void udp(const char *port) {
  struct addrinfo *a = resolve(port, SOCK_DGRAM);
  int u = socket(AF_INET, SOCK_DGRAM, 0);
  size_t sizes[] = {1, 1200, 60000};
  for (int i = 0; i < 3; i++) {
    for (size_t k = 0; k < sizes[i]; k++) out[k] = (unsigned char)(k * 7 + i);
    result("sendto", sendto(u, out, sizes[i], 0, a->ai_addr, a->ai_addrlen));
    struct pollfd p = {u, POLLIN, 0};
    result("poll", poll(&p, 1, 5000));
    struct sockaddr_storage from;
    socklen_t n = sizeof from;
    long r = recvfrom(u, in, sizeof in, 0, (struct sockaddr *)&from, &n);
    result("recvfrom", r);
    printf("same data %d, same source %d\n", r >= 0 && memcmp(in, out, (size_t)r) == 0,
           n == a->ai_addrlen && memcmp(&from, a->ai_addr, n) == 0);
  }
  result("connect", connect(u, a->ai_addr, a->ai_addrlen));
  result("send", send(u, "ping", 4, 0));
  result("recv trunc", recv(u, in, 2, MSG_TRUNC));
  freeaddrinfo(a);
  close(u);
}

// Two peers send first to the same socket.
static void host(int port) {
  int server = socket(AF_INET, SOCK_DGRAM, 0);
  struct sockaddr_in dest = {.sin_family = AF_INET, .sin_port = htons(port)};
  result("host", bind(server, (void *)&dest, sizeof dest));
  int peer[2] = {socket(AF_INET, SOCK_DGRAM, 0), socket(AF_INET, SOCK_DGRAM, 0)};
  result("busy", bind(peer[0], (void *)&dest, sizeof dest));
  dest.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  for (int i = 0; i < 2; i++) {
    struct sockaddr_in from;
    socklen_t n = sizeof from;
    char value = (char)('A' + i);
    result("join", sendto(peer[i], &value, 1, 0, (void *)&dest, sizeof dest));
    struct pollfd p = {server, POLLIN, 0};
    if (poll(&p, 1, 5000) != 1) break;
    result("incoming", recvfrom(server, &value, 1, 0, (void *)&from, &n));
    result("reply", sendto(server, &value, 1, 0, (void *)&from, n));
    p.fd = peer[i];
    if (poll(&p, 1, 5000) != 1) break;
    result("answered", recvfrom(peer[i], &value, 1, 0, (void *)&from, &n));
    printf("peer %c saw port %d\n", value, ntohs(from.sin_port));
  }
  close(peer[0]);
  close(peer[1]);
  close(server);
}

static void tcp(const char *port, const char *closed) {
  struct addrinfo *a = resolve(port, SOCK_STREAM);
  int t = socket(AF_INET, SOCK_STREAM, 0);
  result("connect", connect(t, a->ai_addr, a->ai_addrlen));
  for (size_t k = 0; k < sizeof out; k++) out[k] = (unsigned char)(k * 13 >> 3);
  size_t got = 0;
  for (size_t at = 0; at < sizeof out; at += 65536) {
    long w = send(t, out + at, 65536, 0);
    for (long r = 0; got < at + (size_t)w && (r = recv(t, in + got, sizeof in - got, 0)) > 0;) got += (size_t)r;
  }
  printf("echoed %zu, same %d\n", got, got == sizeof out && sum(in, got) == sum(out, got));
  result("shutdown", shutdown(t, SHUT_RDWR));
  result("recv", recv(t, in, 1, 0));
  close(t);

  t = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0);
  int r = connect(t, a->ai_addr, a->ai_addrlen);
  printf("nonblocking connect %d\n", r == 0 || errno == EINPROGRESS);
  struct pollfd p = {t, POLLOUT, 0};
  result("poll", poll(&p, 1, 5000));
  int e = -1;
  socklen_t n = sizeof e;
  getsockopt(t, SOL_SOCKET, SO_ERROR, &e, &n);
  printf("so_error %d\n", e);
  result("send", send(t, "abc", 3, 0));
  p.events = POLLIN;
  result("poll", poll(&p, 1, 5000));
  result("recv", recv(t, in, sizeof in, 0));
  close(t);
  freeaddrinfo(a);

  a = resolve(closed, SOCK_STREAM);
  t = socket(AF_INET, SOCK_STREAM, 0);
  e = connect(t, a->ai_addr, a->ai_addrlen) ? errno : recv(t, in, 1, 0) < 0 ? errno : 0;
  printf("closed port %d\n", e);
  close(t);
  freeaddrinfo(a);
}

int main(void) {
  const char *port = getenv("ECHO_PORT");
  const char *lease = getenv("HOST_PORT");
  if (!port || !lease) {
    puts("ECHO_PORT or HOST_PORT is not set");
    return 1;
  }
  char closed[8];
  snprintf(closed, sizeof closed, "%d", atoi(port) + 1);
  host(atoi(lease));
  udp(port);
  tcp(port, closed);
  return 0;
}
