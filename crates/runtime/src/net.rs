// Sockets over one wisp v2 WebSocket to a relay, first the one the Emscripten environment variable WISP_URL names,
// then the one the player sets in the game's relay settings (ui.rs), which try other relays on a WebSocket of their own.
// Only a thread that returns to its event loop receives WebSocket messages, so a runtime thread that does nothing else
// owns the WebSockets (on WebGPU the main thread draws for wink and holds sends for up to 270 ms): guest threads queue
// packets for it and sleep on GEN, which every message from the relay bumps.
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::ToString;
use alloc::vec::Vec;
use core::ffi::{CStr, c_void};
use core::mem::take;
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::fs::sys::{close, fcntl, open};
use crate::fs::{F_GETFL, O_RDWR};
use crate::sync::{futex, nanos, relative, span};
use crate::{
    EACCES, EAGAIN, EBADF, EINVAL, EOPNOTSUPP, ETIMEDOUT, Lock, addr, clock, code, cstr, fatal,
    free, imports, malloc, or, put_str, rd, set_errno, slice, slice_mut, status, wr,
};

const ENODEV: i32 = 19;
const ENOSPC: i32 = 28;
const EPIPE: i32 = 32;
const EDOM: i32 = 33;
const ENOTSOCK: i32 = 88;
const EDESTADDRREQ: i32 = 89;
const EMSGSIZE: i32 = 90;
const EPROTONOSUPPORT: i32 = 93;
const EAFNOSUPPORT: i32 = 97;
const EADDRINUSE: i32 = 98;
const ENETUNREACH: i32 = 101;
const ECONNRESET: i32 = 104;
const EALREADY: i32 = 114;
const EISCONN: i32 = 106;
const ENOTCONN: i32 = 107;
const ECONNREFUSED: i32 = 111;
const EINPROGRESS: i32 = 115;

const EAI_NONAME: i32 = -2;
const EAI_FAMILY: i32 = -6;
const EAI_SOCKTYPE: i32 = -7;
const EAI_SERVICE: i32 = -8;
const EAI_ADDRFAMILY: i32 = -9;
const EAI_MEMORY: i32 = -10;
const EAI_OVERFLOW: i32 = -12;
const HOST_NOT_FOUND: i32 = 1;

const AF_UNIX: i32 = 1;
const AF_INET: u16 = 2;
const AF_INET6: u16 = 10;
const SOCK_STREAM: i32 = 1;
const SOCK_DGRAM: i32 = 2;
const SOCK_NONBLOCK: i32 = 0o4000;
const MSG_PEEK: i32 = 2;
const MSG_TRUNC: i32 = 0x20;
const MSG_DONTWAIT: i32 = 0x40;
const SOL_SOCKET: i32 = 1;
const SO_TYPE: i32 = 3;
const SO_ERROR: i32 = 4;
const SO_RCVTIMEO: i32 = 20;
const SO_SNDTIMEO: i32 = 21;
const AI_PASSIVE: i32 = 1;
const AI_CANONNAME: i32 = 2;
const AI_NUMERICHOST: i32 = 4;
const AI_NUMERICSERV: i32 = 0x400;
const NI_NUMERICHOST: i32 = 1;
const NI_NAMEREQD: i32 = 8;

const POLLIN: i16 = 1;
const POLLPRI: i16 = 2;
const POLLOUT: i16 = 4;
const POLLERR: i16 = 8;
const POLLHUP: i16 = 0x10;
const POLLNVAL: i16 = 0x20;
const POLLRDNORM: i16 = 0x40;
const POLLWRNORM: i16 = 0x100;

// Emscripten's value, the same as Linux's
const O_NONBLOCK: i32 = 0o4000;

const CONNECT: u8 = 1;
const DATA: u8 = 2;
const CONTINUE: u8 = 3;
const CLOSE: u8 = 4;
const INFO: u8 = 5;
const UDP_EXTENSION: u8 = 1;
const PASSWORD_EXTENSION: u8 = 2;
const MOTD_EXTENSION: u8 = 4;
// Optional relay services. A DNS request has one response; a leased socket carries addresses with its datagrams.
const SERVICES: u8 = 0xf2;
const SRV: u8 = 0xf2;
const LEASE: u8 = 0xf3;
const VOLUNTARY: u8 = 2;
// relays cap WebSocket messages (epoxy-server: 64 KiB by default)
const CHUNK: usize = 32 << 10;
const UDP_MAX: usize = 65507;
const RCV: usize = 0;
const SND: usize = 1;

mod host {
    use super::PollFd;
    use core::ffi::{c_char, c_void};

    unsafe extern "C" {
        pub fn net_open(id: usize, url: *const c_char) -> i32;
        pub fn net_close(id: usize);
        pub fn net_relay(url: *const c_char) -> bool;
        pub fn net_send(id: usize, p: *const u8, n: usize);
        pub fn poll(fds: *mut PollFd, n: u32, ms: i32) -> i32;
        pub fn inet_pton(af: i32, src: *const c_char, dst: *mut c_void) -> i32;
        pub fn inet_aton(src: *const c_char, dst: *mut c_void) -> i32;
        pub fn inet_ntop(af: i32, src: *const c_void, dst: *mut c_char, size: u32)
        -> *const c_char;
        pub fn getenv(name: *const c_char) -> *const c_char;
        pub fn __h_errno_location() -> *mut i32;
        pub fn ns_initparse(msg: *const u8, len: i32, handle: *mut super::DnsMessage<usize>)
        -> i32;
        pub fn ns_parserr(
            handle: *mut super::DnsMessage<usize>,
            section: i32,
            index: i32,
            record: *mut u8,
        ) -> i32;
        pub fn dn_expand(
            base: *const u8,
            end: *const u8,
            src: *const u8,
            dst: *mut u8,
            size: i32,
        ) -> i32;
        pub fn emscripten_exit_with_live_runtime() -> !;
        pub fn em_proxying_queue_create() -> usize;
        pub fn emscripten_proxy_async(
            q: usize,
            t: usize,
            f: extern "C" fn(*mut c_void),
            arg: *mut c_void,
        ) -> bool;
    }
}

#[unsafe(export_name = "imp_in6addr_any")]
pub static IN6ADDR_ANY: [u8; 16] = [0; 16];

// IPv4 addresses are kept IPv4-mapped, so one type serves both families.
#[derive(Clone, Copy, PartialEq)]
struct Addr {
    ip: [u8; 16],
    port: u16,
}

const NOWHERE: Addr = Addr {
    ip: [0; 16],
    port: 0,
};

const MAPPED: [u8; 12] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff];
const LOOPBACK6: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
// Hostnames resolve to addresses in 240.0.0.0/4, reserved and never routed, that map back to the name: the relay
// resolves names itself.
const PLACEHOLDER: u32 = 0xf000_0001;

fn v4(a: [u8; 4]) -> [u8; 16] {
    let mut ip = [0; 16];
    ip[..12].copy_from_slice(&MAPPED);
    ip[12..].copy_from_slice(&a);
    ip
}

fn as_v4(ip: [u8; 16]) -> Option<[u8; 4]> {
    let [m @ .., a, b, c, d] = ip;
    (m == MAPPED).then_some([a, b, c, d])
}

fn any(v6: bool) -> [u8; 16] {
    match v6 {
        true => [0; 16],
        false => v4([0; 4]),
    }
}

fn loopback(v6: bool) -> [u8; 16] {
    match v6 {
        true => LOOPBACK6,
        false => v4([127, 0, 0, 1]),
    }
}

fn sockaddr(a: u64, len: u32) -> Result<Addr, i32> {
    match (rd::<u16>(a), len) {
        (AF_INET, 16..) => Ok(Addr {
            ip: v4(rd(a + 4)),
            port: u16::from_be(rd(a + 2)),
        }),
        (AF_INET6, 28..) => Ok(Addr {
            ip: rd(a + 8),
            port: u16::from_be(rd(a + 2)),
        }),
        (AF_INET | AF_INET6, _) => Err(EINVAL),
        _ => Err(EAFNOSUPPORT),
    }
}

fn sockaddr_bytes(a: Addr, v6: bool) -> ([u8; 28], usize) {
    let mut b = [0; 28];
    b[2..4].copy_from_slice(&a.port.to_be_bytes());
    match (v6, as_v4(a.ip)) {
        (false, Some(ip)) => {
            b[..2].copy_from_slice(&AF_INET.to_le_bytes());
            b[4..8].copy_from_slice(&ip);
            (b, 16)
        }
        _ => {
            b[..2].copy_from_slice(&AF_INET6.to_le_bytes());
            b[8..24].copy_from_slice(&a.ip);
            (b, 28)
        }
    }
}

fn put_sockaddr(sa: u64, lenp: u64, a: Addr, v6: bool) {
    let (b, n) = sockaddr_bytes(a, v6);
    let k = n.min(rd::<u32>(lenp) as usize);
    slice_mut(sa, k).copy_from_slice(&b[..k]);
    wr(lenp, n as u32);
}

// An address as glibc's inet_ntop writes it: as musl's does, but for an IPv4-compatible address, which glibc writes
// as ::a.b.c.d.
fn ntop(ip: [u8; 16], v6: bool) -> Vec<u8> {
    let text = |af: u16, src: &[u8]| {
        let mut out = [0u8; 46];
        let n = out.len() as u32;
        unsafe { host::inet_ntop(af.into(), src.as_ptr().cast(), out.as_mut_ptr().cast(), n) };
        cstr(addr(out.as_ptr())).to_vec()
    };
    match (v6, ip) {
        (false, _) => text(AF_INET, &ip[12..]),
        (true, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a, b, ..]) if a | b != 0 => {
            [&b"::"[..], &text(AF_INET, &ip[12..])].concat()
        }
        (true, _) => text(AF_INET6, &ip),
    }
}

// A numeric host as glibc's resolver reads one: inet_aton's forms for IPv4 ("127.1", "0x7f000001"), inet_pton's
// for IPv6
fn number(s: u64) -> Option<[u8; 16]> {
    let (mut a, mut b) = ([0u8; 4], [0u8; 16]);
    let src = s as usize as *const _;
    match unsafe { host::inet_aton(src, a.as_mut_ptr().cast()) } {
        1 => Some(v4(a)),
        _ => (unsafe { host::inet_pton(AF_INET6.into(), src, b.as_mut_ptr().cast()) } == 1)
            .then_some(b),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Tcp,
    Udp,
    Pair,
}

struct Sock {
    kind: Kind,
    v6: bool,
    local: Option<Addr>,
    peer: Option<Addr>,
    stream: Option<u32>,
    pair: Option<i32>,
    // datagrams, or stream data in arrival order with `head` bytes of the first already read
    rx: VecDeque<(Addr, Vec<u8>)>,
    head: usize,
    // reported once, by the next call or SO_ERROR
    err: i32,
    eof: bool,
    // DATA packets the relay can still accept on this TCP stream
    credit: u32,
    rd_shut: bool,
    wr_shut: bool,
    timeo: [Option<i64>; 2],
    opts: Vec<(i32, i32, Vec<u8>)>,
}

impl Sock {
    fn new(kind: Kind, v6: bool) -> Sock {
        Sock {
            kind,
            v6,
            local: None,
            peer: None,
            stream: None,
            pair: None,
            rx: VecDeque::new(),
            head: 0,
            err: 0,
            eof: false,
            credit: 0,
            rd_shut: false,
            wr_shut: false,
            timeo: [None; 2],
            opts: Vec::new(),
        }
    }

    fn events(&self) -> i16 {
        // as on Linux, a TCP socket is writable unless it is connecting or out of buffer, and hung up unless
        // connected; any socket is hung up once shut down both ways
        let tcp = self.kind == Kind::Tcp;
        let readable = !self.rx.is_empty() || self.eof || self.rd_shut;
        let writable = !tcp || self.stream.is_none() || self.credit > 0;
        let hup = self.eof || self.rd_shut && self.wr_shut || tcp && self.peer.is_none();
        [
            (readable, POLLIN | POLLRDNORM),
            (writable, POLLOUT | POLLWRNORM),
            (self.err != 0, POLLERR),
            (hup, POLLHUP),
        ]
        .iter()
        .filter(|(on, _)| *on)
        .fold(0, |e, (_, bit)| e | bit)
    }

    // Like Linux, a stream failure reaches a datagram socket only when it is connected to that peer: a destination
    // the relay refuses or cannot reach stays silent to an unconnected socket, as do the game's NAT-punch servers.
    fn closed(&mut self, e: i32, to: Addr) {
        match self.kind {
            Kind::Tcp => {
                self.stream = None;
                self.eof = true;
                self.err = e;
            }
            _ if self.peer == Some(to) => self.err = e,
            _ => {}
        }
    }

    // One attempt: (bytes copied, datagram size, source), or None while nothing has arrived.
    fn recv(&mut self, dst: &mut [u8], peek: bool) -> Option<Result<(usize, usize, Addr), i32>> {
        // as on Linux, a stream's error comes after the data that arrived before it
        if self.err != 0 && (self.kind == Kind::Udp || self.rx.is_empty()) {
            return Some(Err(take(&mut self.err)));
        }
        let peer = self.peer.unwrap_or(NOWHERE);
        match self.kind {
            // as on Linux, shutting down reading ends any wait with 0, connected or not
            _ if self.rx.is_empty() && self.rd_shut => Some(Ok((0, 0, peer))),
            Kind::Tcp if self.peer.is_none() => Some(Err(ENOTCONN)),
            Kind::Udp => {
                let (from, d) = self.rx.front()?;
                let n = d.len().min(dst.len());
                dst[..n].copy_from_slice(&d[..n]);
                let r = (n, d.len(), *from);
                if !peek {
                    self.rx.pop_front();
                }
                Some(Ok(r))
            }
            _ if self.rx.is_empty() => self.eof.then_some(Ok((0, 0, peer))),
            _ => {
                let (mut n, mut head, mut used) = (0, self.head, 0);
                while n < dst.len()
                    && let Some((_, d)) = self.rx.get(used)
                {
                    let k = (d.len() - head).min(dst.len() - n);
                    dst[n..n + k].copy_from_slice(&d[head..head + k]);
                    (n, head) = (n + k, head + k);
                    if head == d.len() {
                        (used, head) = (used + 1, 0);
                    }
                }
                if !peek {
                    self.rx.drain(..used);
                    self.head = head;
                }
                Some(Ok((n, n, peer)))
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Link {
    Down,
    Opening,
    // the relay's buffer size per TCP stream, 0 until its first CONTINUE, which ends the handshake
    Ready(u32),
}

// Where a session with a relay stands, as the relay settings and the menus show it.
#[derive(Clone, Copy, PartialEq)]
pub enum Status {
    Connecting,
    // with the handshake's last round trip in ms
    Connected(u32),
    NeedsPassword,
    WrongPassword,
    // not a WebSocket address
    Invalid,
    // refused by the browser: ws:// from an HTTPS page
    Blocked,
    Unreachable,
}

// A relay as its URL gives it: the URL without user info, and the name and password that user info holds.
#[derive(Clone, PartialEq)]
pub struct Relay {
    pub address: Vec<u8>,
    pub name: Vec<u8>,
    pub password: Vec<u8>,
}

impl Relay {
    pub fn parse(url: &[u8]) -> Relay {
        let start = authority(url);
        let host = &url[start..];
        let end = host
            .iter()
            .position(|c| b"/?#".contains(c))
            .unwrap_or(host.len());
        let (info, address) = match host[..end].iter().rposition(|&c| c == b'@') {
            Some(at) => (&host[..at], [&url[..start], &host[at + 1..]].concat()),
            None => (&[][..], url.to_vec()),
        };
        let (name, password) = match info.iter().position(|&c| c == b':') {
            Some(colon) => (&info[..colon], &info[colon + 1..]),
            None => (info, &[][..]),
        };
        let [name, password] = [name, password].map(unescape);
        Relay {
            address,
            name,
            password,
        }
    }
}

// Where a URL's authority starts, after its scheme.
fn authority(url: &[u8]) -> usize {
    url.windows(3)
        .position(|w| w == b"://")
        .map_or(0, |i| i + 3)
}

// Percent-encoded bytes decoded, as in a URL's user info
fn unescape(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while let Some(&c) = s.get(i) {
        let digit = |k| s.get(i + k).and_then(|&d| char::from(d).to_digit(16));
        match (c, digit(1), digit(2)) {
            (b'%', Some(high), Some(low)) => {
                out.push((high << 4 | low) as u8);
                i += 3;
            }
            _ => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

// The WebSockets: the game's sockets use MAIN, and the relay settings try a relay on CHECK.
const MAIN: usize = 0;
const CHECK: usize = 1;
// An unreachable relay is tried again after this many ns while the menus show its status.
const RETRY: i64 = 5_000_000_000;

struct Session {
    relay: Relay,
    link: Link,
    sent_login: bool,
    srv: bool,
    lease: Option<(u16, u8)>,
    // when the exchange the relay's first CONTINUE answers began: the client's INFO, or the opening for a v1 relay
    hello: i64,
    status: Status,
    // what the relay says it reaches: its message of the day
    scope: Vec<u8>,
}

impl Session {
    const fn new() -> Session {
        Session {
            relay: Relay {
                address: Vec::new(),
                name: Vec::new(),
                password: Vec::new(),
            },
            link: Link::Down,
            sent_login: false,
            srv: false,
            lease: None,
            hello: 0,
            status: Status::Connecting,
            scope: Vec::new(),
        }
    }

    // The relay's address for the page, NUL-terminated, as the session starts opening.
    fn open(&mut self) -> Vec<u8> {
        (self.link, self.status, self.hello) = (Link::Opening, Status::Connecting, now());
        self.sent_login = false;
        self.srv = false;
        self.lease = None;
        self.scope.clear();
        [&self.relay.address[..], b"\0"].concat()
    }

    // Stream 0's packets, the handshake and the end of the session: the client's INFO in reply to the relay's. A relay
    // that asks for a password gets the one the player supplied.
    fn control(&mut self, ty: u8, body: &[u8]) -> Option<Vec<u8>> {
        match ty {
            INFO => {
                let exts = body.get(2..)?;
                let mut reply = Vec::from([2, 0, UDP_EXTENSION, 0, 0, 0, 0]);
                if let Some([1, caps, ports @ ..]) = extension(exts, SERVICES) {
                    self.srv = caps & 1 != 0;
                    if let [a, b, c, d] = ports
                        && caps & 2 != 0
                        && (a, b) == (c, d)
                    {
                        self.lease = Some((u16::from_le_bytes([*a, *b]), *caps));
                    }
                    reply.extend([SERVICES, 2, 0, 0, 0, 1, caps & 3]);
                }
                let Relay { name, password, .. } = &self.relay;
                match extension(exts, PASSWORD_EXTENSION) {
                    Some(_) if (1..256).contains(&name.len()) => {
                        self.sent_login = true;
                        let ext = [&[name.len() as u8][..], name, password].concat();
                        reply.push(PASSWORD_EXTENSION);
                        reply.extend((ext.len() as u32).to_le_bytes());
                        reply.extend(ext);
                    }
                    Some([1, ..]) => self.status = Status::NeedsPassword,
                    _ => {}
                }
                self.scope = extension(exts, MOTD_EXTENSION).unwrap_or_default().to_vec();
                (self.link, self.hello) = (Link::Ready(0), now());
                Some(packet(INFO, 0, &reply))
            }
            CONTINUE => {
                self.link = Link::Ready(u32::from_le_bytes(body.try_into().ok()?));
                if self.status == Status::Connecting {
                    let ms = (now() - self.hello + 999_999) / 1_000_000;
                    self.status = Status::Connected(ms as u32);
                }
                None
            }
            // epoxy-server refuses a wrong password with 0xc0, a missing one with 0x04 (a required extension left
            // out); a close after a CONTINUE ends a session that was up
            CLOSE => {
                self.status = match (body.first(), self.status) {
                    (Some(0xc0), _) => Status::WrongPassword,
                    (Some(0x04 | 0xc2), _) => Status::NeedsPassword,
                    (_, Status::NeedsPassword) => Status::NeedsPassword,
                    _ => Status::Unreachable,
                };
                None
            }
            _ => None,
        }
    }

    // The WebSocket closed or failed to open: a session the relay did not refuse could not reach it or lost it.
    fn closed(&mut self) {
        self.link = Link::Down;
        if matches!(self.status, Status::Connecting | Status::Connected(_)) {
            self.status = Status::Unreachable;
        }
    }

    // The game binds IPv4 and IPv6 separately. A relay bound to one address can only expose that family.
    fn lease_family(&self, s: &Sock, port: u16) -> Option<&'static [u8]> {
        let (advertised, caps) = self.lease?;
        if port != advertised || !self.sent_login || !matches!(self.status, Status::Connected(_)) {
            return None;
        }
        if !s.v6 {
            return (caps & 8 == 0).then_some(b"4");
        }
        // Linux IPPROTO_IPV6 / IPV6_V6ONLY
        if s.opts.iter().any(|(level, name, value)| {
            (*level, *name) == (41, 26) && value.first().is_some_and(|&v| v != 0)
        }) {
            return (caps & 4 == 0).then_some(b"6");
        }
        Some(b"46")
    }
}

enum Stream {
    Peer(i32, Addr),
    Lease(i32),
    Srv(Vec<u8>),
}

struct Net {
    socks: BTreeMap<i32, Sock>,
    streams: BTreeMap<u32, Stream>,
    names: Vec<Vec<u8>>,
    out: Vec<Vec<u8>>,
    sessions: [Session; 2],
    // whether the game's relay is set: WISP_URL's until the player sets one
    configured: bool,
    save_login: bool,
    pumping: bool,
    // open the game's session even with nothing to send; end the current one, which goes to a replaced relay; start
    // the check of another relay
    want: bool,
    replace: bool,
    check: bool,
    // when the game's session last started opening
    opened: i64,
    last_stream: u32,
    last_port: u16,
}

static NET: Lock<Net> = Lock::new(Net {
    socks: BTreeMap::new(),
    streams: BTreeMap::new(),
    names: Vec::new(),
    out: Vec::new(),
    sessions: [Session::new(), Session::new()],
    configured: false,
    save_login: false,
    pumping: false,
    want: false,
    replace: false,
    check: false,
    opened: i64::MIN,
    last_stream: 0,
    last_port: 0,
});
static GEN: AtomicU32 = AtomicU32::new(0);
// The network thread and a queue of its own (Emscripten runs its system queue inside waits, where NET may be held),
// started by the first send; creating a thread waits for the main thread, so not while NET is held.
static THREAD: Lock<Option<(usize, usize)>> = Lock::new(None);

fn sock(socks: &mut BTreeMap<i32, Sock>, fd: i32) -> Result<&mut Sock, i32> {
    socks.get_mut(&fd).ok_or(ENOTSOCK)
}

fn packet(ty: u8, id: u32, body: &[u8]) -> Vec<u8> {
    [&[ty][..], &id.to_le_bytes(), body].concat()
}

// The payload of extension `id` among a relay's INFO extensions (id, payload length, payload).
fn extension(mut exts: &[u8], id: u8) -> Option<&[u8]> {
    while let [ext, a, b, c, d, rest @ ..] = exts {
        let (payload, next) =
            rest.split_at_checked(u32::from_le_bytes([*a, *b, *c, *d]) as usize)?;
        if *ext == id {
            return Some(payload);
        }
        exts = next;
    }
    None
}

impl Net {
    // The game's session.
    fn main(&mut self) -> &mut Session {
        if !self.configured {
            self.configured = true;
            let url = unsafe { host::getenv(c"WISP_URL".as_ptr()) };
            if !url.is_null() {
                self.sessions[MAIN].relay = Relay::parse(cstr(addr(url)));
            }
        }
        &mut self.sessions[MAIN]
    }

    fn placeholder(&mut self, name: &[u8]) -> [u8; 16] {
        let i = match self.names.iter().position(|n| n == name) {
            Some(i) => i,
            None => {
                self.names.push(name.to_vec());
                self.names.len() - 1
            }
        };
        v4((PLACEHOLDER + i as u32).to_be_bytes())
    }

    fn name(&self, ip: [u8; 16]) -> Option<&[u8]> {
        let i = u32::from_be_bytes(as_v4(ip)?).checked_sub(PLACEHOLDER)?;
        self.names.get(i as usize).map(Vec::as_slice)
    }

    fn host(&self, ip: [u8; 16]) -> Vec<u8> {
        match self.name(ip) {
            Some(n) => n.to_vec(),
            None => ntop(ip, as_v4(ip).is_none()),
        }
    }

    fn ephemeral(&mut self) -> u16 {
        self.last_port = match self.last_port {
            32768..60999 => self.last_port + 1,
            _ => 32768,
        };
        self.last_port
    }

    fn autobind(&mut self, fd: i32) -> Result<(), i32> {
        if sock(&mut self.socks, fd)?.local.is_none() {
            let port = self.ephemeral();
            let s = sock(&mut self.socks, fd)?;
            s.local = Some(Addr {
                ip: any(s.v6),
                port,
            });
        }
        Ok(())
    }

    fn start(&mut self, stream: Stream, ty: u8, port: u16, host: &[u8]) -> u32 {
        let id = loop {
            self.last_stream = self.last_stream.wrapping_add(1);
            if self.last_stream != 0 && !self.streams.contains_key(&self.last_stream) {
                break self.last_stream;
            }
        };
        let body = [&[ty][..], &port.to_le_bytes(), host].concat();
        self.out.push(packet(CONNECT, id, &body));
        self.streams.insert(id, stream);
        id
    }

    fn open(&mut self, fd: i32, tcp: bool, to: Addr) -> u32 {
        self.start(
            Stream::Peer(fd, to),
            2 - u8::from(tcp),
            to.port,
            &self.host(to.ip),
        )
    }

    // One attempt: the bytes queued, or None while a TCP stream has no relay buffer left.
    fn send(&mut self, fd: i32, data: &[u8], to: Option<Addr>) -> Option<Result<usize, i32>> {
        // as on Linux, a socketpair end reports its shutdown before a pending error, TCP the error first
        let s = match sock(&mut self.socks, fd) {
            Ok(s) if s.wr_shut && s.kind == Kind::Pair => return Some(Err(EPIPE)),
            Ok(s) if s.err != 0 => return Some(Err(take(&mut s.err))),
            Ok(s) if s.wr_shut => return Some(Err(EPIPE)),
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        match (s.kind, s.stream, s.pair) {
            (Kind::Udp, ..) => Some(self.datagram(fd, data, to)),
            (Kind::Tcp, None, _) => Some(Err(EPIPE)),
            (Kind::Tcp | Kind::Pair, ..) if data.is_empty() => Some(Ok(0)),
            (Kind::Tcp, Some(_), _) if s.credit == 0 => None,
            (Kind::Tcp, Some(id), _) => {
                let mut n = 0;
                while s.credit > 0 && n < data.len() {
                    let k = (data.len() - n).min(CHUNK);
                    self.out.push(packet(DATA, id, &data[n..n + k]));
                    s.credit -= 1;
                    n += k;
                }
                Some(Ok(n))
            }
            (Kind::Pair, _, None) => Some(Err(EPIPE)),
            (Kind::Pair, _, Some(p)) => {
                if let Some(p) = self.socks.get_mut(&p) {
                    p.rx.push_back((NOWHERE, data.to_vec()));
                }
                notify();
                Some(Ok(data.len()))
            }
        }
    }

    // Ordinary UDP opens one stream per peer. A hosted game replies from the same public socket to every peer.
    fn datagram(&mut self, fd: i32, data: &[u8], to: Option<Addr>) -> Result<usize, i32> {
        let s = sock(&mut self.socks, fd)?;
        let to = to.or(s.peer).ok_or(EDESTADDRREQ)?;
        if data.len() > UDP_MAX {
            return Err(EMSGSIZE);
        }
        if let Some(id) = s.stream {
            let mut m = packet(DATA, id, &[]);
            if let Some(name) = self.name(to.ip) {
                m.extend([0, u8::try_from(name.len()).map_err(|_| EINVAL)?]);
                m.extend(name);
            } else if let Some(ip) = as_v4(to.ip) {
                m.push(4);
                m.extend(ip);
            } else {
                m.push(6);
                m.extend(to.ip);
            }
            m.extend(to.port.to_le_bytes());
            if m.len() + data.len() > 65536 {
                return Err(EMSGSIZE);
            }
            m.extend(data);
            self.out.push(m);
            return Ok(data.len());
        }
        self.autobind(fd)?;
        let id = match self
            .streams
            .iter()
            .find(|(_, s)| matches!(s, Stream::Peer(f, a) if *f == fd && *a == to))
        {
            Some((&id, _)) => id,
            None => self.open(fd, false, to),
        };
        self.out.push(packet(DATA, id, data));
        Ok(data.len())
    }

    fn end_stream(&mut self, id: u32) {
        self.streams.remove(&id);
        self.out.push(packet(CLOSE, id, &[VOLUNTARY]));
    }

    // Ends the streams of fd except the one to `keep`.
    fn end_streams(&mut self, fd: i32, keep: Option<Addr>) {
        let ids: Vec<u32> = self
            .streams
            .iter()
            .filter(|(_, s)| match s {
                Stream::Peer(f, to) => *f == fd && keep != Some(*to),
                Stream::Lease(f) => *f == fd && keep.is_none(),
                Stream::Srv(_) => false,
            })
            .map(|(&id, _)| id)
            .collect();
        for id in ids {
            self.end_stream(id);
        }
    }

    fn release(&mut self, fd: i32) -> bool {
        let Some(s) = self.socks.remove(&fd) else {
            return false;
        };
        self.end_streams(fd, None);
        if let Some(p) = s.pair.and_then(|p| self.socks.get_mut(&p)) {
            // as on Linux, closing with data unread resets the peer
            if !s.rx.is_empty() {
                p.err = ECONNRESET;
            }
            (p.rd_shut, p.wr_shut, p.pair) = (true, true, None);
        }
        true
    }

    // The game's session ended: its streams fail.
    fn down(&mut self) {
        let e = match self.sessions[MAIN].link {
            Link::Ready(_) => ECONNRESET,
            _ => ENETUNREACH,
        };
        self.sessions[MAIN].closed();
        self.out.clear();
        for stream in take(&mut self.streams).into_values() {
            self.closed(stream, e);
        }
    }

    fn closed(&mut self, stream: Stream, e: i32) {
        match stream {
            Stream::Peer(fd, to) => {
                if let Some(s) = self.socks.get_mut(&fd) {
                    s.closed(e, to);
                }
            }
            Stream::Lease(fd) => {
                if let Some(s) = self.socks.get_mut(&fd) {
                    s.stream = None;
                    s.err = if e == 0 { ECONNRESET } else { e };
                    if s.local.is_some() {
                        s.rd_shut = true;
                        s.wr_shut = true;
                    }
                }
            }
            Stream::Srv(_) => {}
        }
    }

    fn incoming(&mut self, fd: i32, body: &[u8]) -> Option<()> {
        if let [0, a, b] = body {
            let port = u16::from_le_bytes([*a, *b]);
            let s = self.socks.get_mut(&fd)?;
            if self.sessions[MAIN].lease.is_some_and(|(p, _)| port == p) {
                s.local = Some(Addr {
                    ip: any(s.v6),
                    port,
                });
            }
            return None;
        }
        let (ip, rest) = match body {
            [4, a, b, c, d, rest @ ..] => (v4([*a, *b, *c, *d]), rest),
            [6, rest @ ..] => {
                let (ip, rest) = rest.split_at_checked(16)?;
                (ip.try_into().ok()?, rest)
            }
            [0, len, rest @ ..] => {
                let (name, rest) = rest.split_at_checked(*len as usize)?;
                let i = self.names.iter().position(|n| n == name)?;
                (v4((PLACEHOLDER + i as u32).to_be_bytes()), rest)
            }
            _ => return None,
        };
        let [a, b, data @ ..] = rest else {
            return None;
        };
        let from = Addr {
            ip,
            port: u16::from_le_bytes([*a, *b]),
        };
        let s = self.socks.get_mut(&fd)?;
        if s.local.is_some()
            && !s.rd_shut
            && s.peer.is_none_or(|a| a == from)
            && (s.v6 || as_v4(ip).is_some())
            && s.rx.len() < 256
            && data.len() <= UDP_MAX
        {
            s.rx.push_back((from, data.to_vec()));
        }
        Some(())
    }

    // One message on a session: the reply to send first, if any.
    fn input(&mut self, session: usize, m: &[u8]) -> Option<Vec<u8>> {
        let [ty, a, b, c, d, body @ ..] = m else {
            return None;
        };
        let id = u32::from_le_bytes([*a, *b, *c, *d]);
        let count = |b: &[u8]| <[u8; 4]>::try_from(b).ok().map(u32::from_le_bytes);
        if id == 0 {
            let reply = self.sessions[session].control(*ty, body);
            if let (MAIN, CONTINUE, Link::Ready(n)) = (session, *ty, self.sessions[MAIN].link) {
                for s in self
                    .socks
                    .values_mut()
                    .filter(|s| s.kind == Kind::Tcp && s.stream.is_some())
                {
                    s.credit = n;
                }
            }
            return reply;
        }
        if session != MAIN {
            return None;
        }
        match *ty {
            DATA => match self.streams.get_mut(&id)? {
                Stream::Peer(fd, from) => {
                    self.socks.get_mut(fd)?.rx.push_back((*from, body.to_vec()))
                }
                &mut Stream::Lease(fd) => {
                    self.incoming(fd, body);
                }
                Stream::Srv(reply) if reply.is_empty() && (12..=4096).contains(&body.len()) => {
                    reply.extend(body)
                }
                _ => {}
            },
            CONTINUE => {
                let n = count(body)?;
                if let Stream::Peer(fd, _) = self.streams.get(&id)? {
                    self.socks.get_mut(fd)?.credit = n;
                }
            }
            CLOSE => {
                let reason = *body.first()?;
                // A query's DATA and CLOSE can both arrive before the calling thread wakes.
                if matches!(self.streams.get(&id), Some(Stream::Srv(reply)) if !reply.is_empty()) {
                    return None;
                }
                let stream = self.streams.remove(&id)?;
                let e = match reason {
                    VOLUNTARY => 0,
                    0x41 => EINVAL,
                    0x44 if matches!(stream, Stream::Lease(_)) => EADDRINUSE,
                    // epoxy-server reports every failed connect as unreachable
                    0x42 | 0x44 | 0x49 => ECONNREFUSED,
                    0x43 | 0x47 => ETIMEDOUT,
                    0x48 => EACCES,
                    _ => ECONNRESET,
                };
                self.closed(stream, e);
            }
            _ => {}
        }
        None
    }
}

fn notify() {
    GEN.fetch_add(1, Ordering::Release);
    futex::wake(&GEN, u32::MAX);
}

pub(crate) fn now() -> i64 {
    clock(1).unwrap_or_default()
}

fn after(ns: i64) -> Option<i64> {
    Some(now().saturating_add(ns))
}

// Runs f on the shared state, then has the network thread act on what f asked for.
fn net<R>(f: impl FnOnce(&mut Net) -> R) -> R {
    let (r, wake) = NET.with(|n| {
        let r = f(n);
        let opening = n.sessions[MAIN].link == Link::Opening;
        let wake =
            !n.pumping && (n.replace || n.check || !opening && (n.want || !n.out.is_empty()));
        n.pumping |= wake;
        (r, wake)
    });
    if wake {
        let (queue, thread) = THREAD.with(|t| *t.get_or_insert_with(spawn));
        if !unsafe { host::emscripten_proxy_async(queue, thread, pump, null_mut()) } {
            fatal(format_args!("net: cannot reach the network thread"));
        }
    }
    r
}

fn spawn() -> (usize, usize) {
    extern "C" fn idle(_: *mut c_void) -> *mut c_void {
        unsafe { host::emscripten_exit_with_live_runtime() }
    }
    let mut thread = 0;
    match unsafe { crate::start::pthread_create(&mut thread, null(), idle, null_mut()) } {
        0 => (unsafe { host::em_proxying_queue_create() }, thread),
        e => fatal(format_args!("net: no network thread (error {e})")),
    }
}

// On the network thread: ends the game's session with a replaced relay, which only this thread can do before that
// relay's next message arrives, opens it when packets wait (or a status check does) and none is open, or sends them
// once it is ready; starts a check of another relay.
extern "C" fn pump(_: *mut c_void) {
    let (replace, open, send) = NET.with(|n| {
        n.pumping = false;
        let replace = take(&mut n.replace);
        if replace {
            n.down();
        }
        let down = n.main().link == Link::Down;
        let main = match down && (n.want || !n.out.is_empty()) {
            true => {
                (n.want, n.opened) = (false, now());
                Some(n.sessions[MAIN].open())
            }
            false => None,
        };
        let check = take(&mut n.check).then(|| n.sessions[CHECK].open());
        let send = match n.sessions[MAIN].link {
            Link::Ready(_) => take(&mut n.out),
            _ => Vec::new(),
        };
        (replace, [main, check], send)
    });
    if replace {
        unsafe { host::net_close(MAIN) };
    }
    for (id, url) in open.iter().enumerate() {
        let opened = url
            .as_ref()
            .map(|url| unsafe { host::net_open(id, url.as_ptr().cast()) });
        let refused = match opened {
            Some(1) => Status::Invalid,
            Some(2) => Status::Blocked,
            _ => continue,
        };
        NET.with(|n| {
            if id == MAIN {
                n.down();
            }
            let s = &mut n.sessions[id];
            (s.link, s.status) = (Link::Down, refused);
        });
        notify();
    }
    for m in send {
        unsafe { host::net_send(MAIN, m.as_ptr(), m.len()) };
    }
}

// From a session's WebSocket: one message, which this frees, or null when the WebSocket closed. A check ends once the
// relay answers it.
#[unsafe(no_mangle)]
pub extern "C" fn net_input(session: usize, p: *mut u8, n: usize) {
    let mut login = None;
    let (send, close) = NET.with(|net| {
        // The old socket can still ask for a password until pump closes it.
        if (session == MAIN && net.replace) || (session == CHECK && net.check) {
            return (Vec::new(), false);
        }
        let reply = match p.is_null() {
            true if session == MAIN => {
                net.down();
                None
            }
            true => {
                net.sessions[session].closed();
                None
            }
            false => net.input(session, slice(addr(p), n)),
        };
        if session != MAIN {
            let s = &mut net.sessions[session];
            let done = s.link != Link::Down && s.status != Status::Connecting;
            if done {
                s.link = Link::Down;
            }
            return (reply.into_iter().collect(), done);
        }
        if let Some(reply) = reply {
            net.out.insert(0, reply);
        }
        let main = &net.sessions[MAIN];
        if net.save_login && matches!(main.status, Status::Connected(_)) {
            net.save_login = false;
            login = main.sent_login.then(|| main.relay.clone());
        }
        match main.link {
            Link::Ready(_) => (take(&mut net.out), false),
            _ => (Vec::new(), false),
        }
    });
    free(addr(p));
    notify();
    for m in send {
        unsafe { host::net_send(session, m.as_ptr(), m.len()) };
    }
    if close {
        unsafe { host::net_close(session) };
    }
    if let Some(r) = login {
        crate::ui::store_login(&r.address, &r.name, &r.password);
    }
}

// Retries f until it yields, sleeping on GEN in between; None once the deadline passes. `tick` bounds each sleep
// for what GEN does not signal.
fn block<T>(
    deadline: Option<i64>,
    tick: Option<i64>,
    mut f: impl FnMut() -> Option<T>,
) -> Option<T> {
    loop {
        let seen = GEN.load(Ordering::Acquire);
        if let Some(r) = f() {
            return Some(r);
        }
        let left = deadline.map(|d| d - now());
        if left.is_some_and(|l| l <= 0) {
            return None;
        }
        let sleep = match (left, tick) {
            (Some(l), Some(t)) => Some(l.min(t)),
            (l, t) => l.or(t),
        };
        let _ = futex::wait(&GEN, seen, sleep);
    }
}

// A nonblocking socket or MSG_DONTWAIT tries once; otherwise SO_RCVTIMEO or SO_SNDTIMEO bound the wait.
fn deadline(fd: i32, flags: i32, dir: usize) -> Result<Option<i64>, i32> {
    let timeo = NET.with(|n| sock(&mut n.socks, fd).map(|s| s.timeo[dir]))?;
    let nonblock = unsafe { fcntl(fd, F_GETFL) }.max(0) & O_NONBLOCK != 0;
    Ok(match flags & MSG_DONTWAIT != 0 || nonblock {
        true => Some(now()),
        false => timeo.and_then(after),
    })
}

// A socket is an Emscripten fd on /dev/null: its number never collides with a file's, and its O_NONBLOCK is the
// one fcntl sets.
fn reserve(ty: i32) -> Result<i32, i32> {
    match unsafe { open(c"/dev/null".as_ptr(), O_RDWR | ty & SOCK_NONBLOCK) } {
        fd @ 0.. => Ok(fd),
        _ => Err(crate::fs::errno()),
    }
}

fn socket(domain: i32, ty: i32, proto: i32) -> Result<i32, i32> {
    let v6 = match u16::try_from(domain) {
        Ok(AF_INET) => false,
        Ok(AF_INET6) => true,
        _ => return Err(EAFNOSUPPORT),
    };
    let kind = match (ty & 0xf, proto) {
        (SOCK_STREAM, 0 | 6) => Kind::Tcp,
        (SOCK_DGRAM, 0 | 17) => Kind::Udp,
        _ => return Err(EPROTONOSUPPORT),
    };
    let fd = reserve(ty)?;
    NET.with(|n| n.socks.insert(fd, Sock::new(kind, v6)));
    Ok(fd)
}

fn socketpair(domain: i32, ty: i32, sv: u64) -> Result<(), i32> {
    match (domain, ty & 0xf) {
        (AF_UNIX, SOCK_STREAM) => {}
        (AF_UNIX, _) => return Err(EOPNOTSUPP),
        _ => return Err(EAFNOSUPPORT),
    }
    let a = reserve(ty)?;
    let b = reserve(ty).inspect_err(|_| unsafe {
        close(a);
    })?;
    NET.with(|n| {
        n.socks.insert(
            a,
            Sock {
                pair: Some(b),
                ..Sock::new(Kind::Pair, false)
            },
        );
        n.socks.insert(
            b,
            Sock {
                pair: Some(a),
                ..Sock::new(Kind::Pair, false)
            },
        );
    });
    wr(sv, [a, b]);
    Ok(())
}

// Unlike outbound UDP, optional services must wait for the authenticated handshake before sending CONNECT.
fn services() {
    let wait = net(|n| {
        let s = n.main();
        if s.relay.address.is_empty()
            || matches!(s.status, Status::NeedsPassword | Status::WrongPassword)
        {
            return false;
        }
        if s.link == Link::Down {
            n.want = true;
        }
        true
    });
    if wait {
        block(after(RETRY), None, || {
            NET.with(|n| {
                (!n.want && !n.replace && n.sessions[MAIN].status != Status::Connecting)
                    .then_some(())
            })
        });
    }
}

fn bind(fd: i32, sa: u64, len: u32) -> Result<(), i32> {
    let a = sockaddr(sa, len)?;
    let public = NET.with(|n| {
        let s = sock(&mut n.socks, fd)?;
        if s.kind == Kind::Pair || s.local.is_some() || s.stream.is_some() {
            return Err(EINVAL);
        }
        Ok(s.kind == Kind::Udp && a.port != 0 && a.ip == any(s.v6))
    })?;
    if public {
        services();
    }
    let lease = net(|n| {
        let port = match a.port {
            0 => n.ephemeral(),
            p => p,
        };
        let main = &n.sessions[MAIN];
        let s = sock(&mut n.socks, fd)?;
        if s.local.is_some() || s.stream.is_some() {
            return Err(EINVAL);
        }
        let family = main.lease_family(s, port);
        let Some(family) = family.filter(|_| public && !n.replace) else {
            s.local = Some(Addr { port, ..a });
            return Ok(None);
        };
        let id = n.start(Stream::Lease(fd), LEASE, port, family);
        sock(&mut n.socks, fd)?.stream = Some(id);
        Ok(Some(id))
    })?;
    let Some(id) = lease else {
        return Ok(());
    };
    let ready = block(after(RETRY), None, || {
        NET.with(|n| match sock(&mut n.socks, fd) {
            Ok(s) if s.err != 0 => Some(Err(take(&mut s.err))),
            Ok(s) if s.stream != Some(id) => Some(Err(ECONNRESET)),
            Ok(s) => s.local.map(|_| Ok(())),
            Err(e) => Some(Err(e)),
        })
    });
    ready.unwrap_or_else(|| {
        net(|n| {
            let s = sock(&mut n.socks, fd)?;
            if s.stream == Some(id) {
                s.local = None;
                s.stream = None;
                n.end_stream(id);
            }
            Err(ETIMEDOUT)
        })
    })
}

// wisp acknowledges no connection: a TCP connect completes once the relay session grants the stream its buffer,
// and a refused destination shows up at the first send or receive, when the relay has closed the stream.
fn connect(fd: i32, sa: u64, len: u32) -> Result<(), i32> {
    let to = match len >= 2 && rd::<u16>(sa) == 0 {
        true => None,
        false => Some(sockaddr(sa, len)?),
    };
    let kind = net(|n| {
        let buffer = match n.sessions[MAIN].link {
            Link::Ready(b) => b,
            _ => 0,
        };
        let s = sock(&mut n.socks, fd)?;
        let kind = s.kind;
        match (kind, to) {
            // as on Linux, a connected datagram socket hears only its peer
            (Kind::Udp, Some(to)) => {
                s.peer = Some(to);
                n.end_streams(fd, Some(to));
            }
            (Kind::Udp, None) => s.peer = None,
            (Kind::Tcp, Some(to)) if s.peer.is_none() => {
                s.peer = Some(to);
                s.credit = buffer;
                let id = n.open(fd, true, to);
                sock(&mut n.socks, fd)?.stream = Some(id);
            }
            (Kind::Tcp, Some(_)) if s.stream.is_some() && s.credit == 0 && s.err == 0 => {
                return Err(EALREADY);
            }
            (Kind::Tcp, Some(_)) | (Kind::Pair, _) => return Err(EISCONN),
            (Kind::Tcp, None) => return Err(EINVAL),
        }
        n.autobind(fd)?;
        Ok(kind)
    })?;
    if kind != Kind::Tcp {
        return Ok(());
    }
    let d = deadline(fd, 0, SND)?;
    let r = block(d, None, || {
        NET.with(|n| match sock(&mut n.socks, fd) {
            Ok(s) if s.err != 0 => Some(Err(take(&mut s.err))),
            Ok(s) if s.credit > 0 || s.eof => Some(Ok(())),
            Ok(_) => None,
            Err(e) => Some(Err(e)),
        })
    });
    r.unwrap_or(Err(EINPROGRESS))
}

fn sendto(fd: i32, buf: u64, len: usize, flags: i32, sa: u64, salen: u32) -> Result<i64, i32> {
    let to = match sa {
        0 => None,
        a => Some(sockaddr(a, salen)?),
    };
    let data = slice::<u8>(buf, len);
    let d = deadline(fd, flags, SND)?;
    let mut done = 0;
    let r = block(d, None, || match net(|n| n.send(fd, &data[done..], to))? {
        Ok(k) => {
            done += k;
            (done == data.len()).then_some(Ok(done))
        }
        Err(_) if done > 0 => Some(Ok(done)),
        Err(e) => Some(Err(e)),
    });
    match (r, done) {
        (Some(r), _) => r.map(|k| k as i64),
        (None, 0) => Err(EAGAIN),
        (None, k) => Ok(k as i64),
    }
}

fn recvfrom(fd: i32, buf: u64, len: usize, flags: i32, sa: u64, lenp: u64) -> Result<i64, i32> {
    let dst = slice_mut::<u8>(buf, len);
    let d = deadline(fd, flags, RCV)?;
    let r = block(d, None, || {
        NET.with(|n| match sock(&mut n.socks, fd) {
            Ok(s) => {
                let r = s.recv(dst, flags & MSG_PEEK != 0)?;
                Some(r.map(|(k, size, from)| (k, size, from, s.v6, s.kind == Kind::Udp)))
            }
            Err(e) => Some(Err(e)),
        })
    });
    let (k, size, from, v6, dgram) = r.unwrap_or(Err(EAGAIN))?;
    if dgram && sa != 0 && lenp != 0 {
        put_sockaddr(sa, lenp, from, v6);
    }
    Ok(match flags & MSG_TRUNC != 0 && dgram {
        true => size,
        false => k,
    } as i64)
}

fn shutdown(fd: i32, how: i32) -> Result<(), i32> {
    let r = net(|n| {
        let s = sock(&mut n.socks, fd)?;
        if !(0..3).contains(&how) {
            return Err(EINVAL);
        }
        // Linux shuts an unconnected socket down too, which wakes its waits, and still reports ENOTCONN
        let r = match (s.kind, s.peer) {
            (Kind::Tcp | Kind::Udp, None) => Err(ENOTCONN),
            _ => Ok(()),
        };
        s.rd_shut |= how != 1;
        s.wr_shut |= how != 0;
        match (s.stream, s.pair, s.rd_shut && s.wr_shut) {
            (Some(id), _, true) => {
                s.stream = None;
                s.eof = true;
                n.end_stream(id);
            }
            // as on Linux, the peer stops reading what this end no longer writes, and writing what it no longer reads
            (_, Some(p), _) => {
                if let Some(p) = n.socks.get_mut(&p) {
                    p.rd_shut |= how != 0;
                    p.wr_shut |= how != 1;
                }
            }
            _ => {}
        }
        r
    });
    notify();
    r
}

fn setsockopt(fd: i32, level: i32, name: i32, val: u64, len: u32) -> Result<(), i32> {
    let v = slice::<u8>(val, len as usize).to_vec();
    NET.with(|n| {
        let s = sock(&mut n.socks, fd)?;
        if let (SOL_SOCKET, SO_RCVTIMEO | SO_SNDTIMEO) = (level, name) {
            let t = match len {
                16.. => span(val, 1000).map_err(|_| EDOM)?,
                _ => return Err(EINVAL),
            };
            // Linux: 0 waits forever, a negative time not at all
            s.timeo[(name - SO_RCVTIMEO) as usize] = match t {
                0 => None,
                t => Some(t.max(0)),
            };
        }
        match s.opts.iter_mut().find(|o| (o.0, o.1) == (level, name)) {
            Some(o) => o.2 = v,
            None => s.opts.push((level, name, v)),
        }
        Ok(())
    })
}

// Options read back as set; one never set reads as int 0.
fn getsockopt(fd: i32, level: i32, name: i32, val: u64, lenp: u64) -> Result<(), i32> {
    let v = NET.with(|n| {
        let s = sock(&mut n.socks, fd)?;
        Ok::<_, i32>(match (level, name) {
            (SOL_SOCKET, SO_ERROR) => take(&mut s.err).to_le_bytes().to_vec(),
            (SOL_SOCKET, SO_TYPE) => match s.kind {
                Kind::Udp => SOCK_DGRAM,
                _ => SOCK_STREAM,
            }
            .to_le_bytes()
            .to_vec(),
            _ => s
                .opts
                .iter()
                .find(|o| (o.0, o.1) == (level, name))
                .map_or(Vec::from([0; 4]), |o| o.2.clone()),
        })
    })?;
    let k = v.len().min(rd::<u32>(lenp) as usize);
    slice_mut(val, k).copy_from_slice(&v[..k]);
    wr(lenp, k as u32);
    Ok(())
}

fn getsockname(fd: i32, sa: u64, lenp: u64) -> Result<(), i32> {
    let (a, v6) = NET.with(|n| {
        sock(&mut n.socks, fd).map(|s| {
            (
                s.local.unwrap_or(Addr {
                    ip: any(s.v6),
                    port: 0,
                }),
                s.v6,
            )
        })
    })?;
    put_sockaddr(sa, lenp, a, v6);
    Ok(())
}

#[repr(C)]
#[derive(Clone, Copy)]
struct PollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

// Sockets from the table, other fds from Emscripten's poll, which cannot also wait on GEN: while other fds are in
// the set, each wait wakes after 10 ms to look at them again. `always` adds to every fd's requested events.
fn wait_fds(fds: &mut [PollFd], deadline: Option<i64>, always: i16) -> usize {
    let files: Vec<usize> = NET.with(|n| {
        (0..fds.len())
            .filter(|&i| fds[i].fd >= 0 && !n.socks.contains_key(&fds[i].fd))
            .collect()
    });
    let tick = (!files.is_empty()).then_some(10_000_000);
    block(deadline, tick, || {
        let mut ready = NET.with(|n| {
            fds.iter_mut()
                .map(|p| {
                    p.revents = n
                        .socks
                        .get(&p.fd)
                        .map_or(0, |s| s.events() & (p.events | always));
                    usize::from(p.revents != 0)
                })
                .sum::<usize>()
        });
        if !files.is_empty() {
            let mut f: Vec<PollFd> = files.iter().map(|&i| fds[i]).collect();
            unsafe { host::poll(f.as_mut_ptr(), f.len() as u32, 0) };
            for (&i, p) in files.iter().zip(&f) {
                fds[i].revents = p.revents & (p.events | always);
                ready += usize::from(fds[i].revents != 0);
            }
        }
        (ready > 0).then_some(ready)
    })
    .unwrap_or(0)
}

// select readiness as Linux has it: read on input, hangup or error, write on output or error, except on priority.
fn select(n: i32, sets: [u64; 3], tv: u64) -> Result<i64, i32> {
    const READY: [i16; 3] = [POLLIN | POLLHUP | POLLERR, POLLOUT | POLLERR, POLLPRI];
    // Linux reads no further than its fd table, glibc's fd_set holds 1024
    let n = usize::try_from(n).map_err(|_| EINVAL)?.min(1024);
    let bit = |set: u64, fd: usize| (set + fd as u64 / 8, 1u8 << (fd % 8));
    let has = |k: usize, fd: usize| {
        let (at, mask) = bit(sets[k], fd);
        sets[k] != 0 && rd::<u8>(at) & mask != 0
    };
    let mut fds: Vec<PollFd> = (0..n)
        .filter_map(|fd| {
            let events = (0..3).filter(|&k| has(k, fd)).fold(0, |e, k| e | READY[k]);
            (events != 0).then_some(PollFd {
                fd: fd as i32,
                events,
                revents: 0,
            })
        })
        .collect();
    // glibc folds whole seconds of tv_usec into tv_sec, which it reads as 32 bits
    let d = match tv {
        0 => None,
        t => match rd::<[i64; 2]>(t) {
            [s, us] if s >= 0 && us as i32 >= 0 => after(nanos(s, i64::from(us as i32) * 1000)),
            _ => return Err(EINVAL),
        },
    };
    wait_fds(&mut fds, d, POLLNVAL);
    if fds.iter().any(|p| p.revents & POLLNVAL != 0) {
        return Err(EBADF);
    }
    let hits: Vec<(usize, usize)> = fds
        .iter()
        .flat_map(|p| {
            (0..3)
                .filter(|&k| has(k, p.fd as usize) && p.revents & READY[k] != 0)
                .map(|k| (k, p.fd as usize))
        })
        .collect();
    for &set in sets.iter().filter(|&&s| s != 0) {
        slice_mut::<u8>(set, n.div_ceil(8)).fill(0);
    }
    for &(k, fd) in &hits {
        let (at, mask) = bit(sets[k], fd);
        wr(at, rd::<u8>(at) | mask);
    }
    if let Some(d) = d {
        let left = (d - now()).max(0);
        wr(tv, [left / 1_000_000_000, left % 1_000_000_000 / 1000]);
    }
    Ok(hits.len() as i64)
}

// A numeric address as is, localhost as loopback, any other name as its placeholder.
fn resolve(name: u64, numeric: bool, v6: bool) -> Result<[u8; 16], i32> {
    let text = cstr(name);
    match number(name) {
        Some(a) => Ok(a),
        None if numeric || text.is_empty() => Err(EAI_NONAME),
        None if text.eq_ignore_ascii_case(b"localhost") => Ok(loopback(v6)),
        None => Ok(NET.with(|n| n.placeholder(text))),
    }
}

fn getaddrinfo(node: u64, service: u64, hints: u64, res: u64) -> Result<(), i32> {
    let [flags, family, socktype, protocol] = match hints {
        0 => [0; 4],
        h => rd::<[i32; 4]>(h),
    };
    let port = match (service, flags & AI_NUMERICSERV) {
        (0, _) => 0,
        // glibc keeps the low 16 bits of a larger number
        (s, numeric) => {
            let s = cstr(s);
            match (
                (1..=9).contains(&s.len()) && s.iter().all(u8::is_ascii_digit),
                numeric,
            ) {
                (true, _) => s.iter().fold(0u32, |n, d| n * 10 + u32::from(d - b'0')) as u16,
                (false, 0) => return Err(EAI_SERVICE),
                (false, _) => return Err(EAI_NONAME),
            }
        }
    };
    let want6 = family == i32::from(AF_INET6);
    let ip = match (node, flags & AI_PASSIVE) {
        (0, _) if service == 0 => return Err(EAI_NONAME),
        (0, 0) => loopback(want6),
        (0, _) => any(want6),
        (n, _) => resolve(n, flags & AI_NUMERICHOST != 0, want6)?,
    };
    let v6 = match (u16::try_from(family), as_v4(ip)) {
        (Ok(0), mapped) => mapped.is_none(),
        (Ok(AF_INET), Some(_)) => false,
        (Ok(AF_INET), None) => return Err(EAI_ADDRFAMILY),
        (Ok(AF_INET6), _) => true,
        _ => return Err(EAI_FAMILY),
    };
    let kinds: Vec<(i32, i32)> = [(SOCK_STREAM, 6), (SOCK_DGRAM, 17), (3, 0)]
        .into_iter()
        .filter(|&(t, p)| (socktype == 0 || socktype == t) && (protocol == 0 || protocol == p))
        .collect();
    if kinds.is_empty() {
        return Err(EAI_SOCKTYPE);
    }
    let canon = (flags & AI_CANONNAME != 0 && node != 0).then(|| cstr(node));
    let (sa, salen) = sockaddr_bytes(Addr { ip, port }, v6);
    let mut next = 0;
    for (i, &(t, p)) in kinds.iter().enumerate().rev() {
        let name = canon.filter(|_| i == 0);
        let a = malloc(48 + 28 + name.map_or(0, |c| c.len() + 1));
        if a == 0 {
            free_addrinfo(next);
            return Err(EAI_MEMORY);
        }
        wr(
            a,
            [
                flags,
                i32::from(if v6 { AF_INET6 } else { AF_INET }),
                t,
                p,
                salen as i32,
                0,
            ],
        );
        wr(a + 24, [a + 48, name.map_or(0, |_| a + 76), next]);
        wr(a + 48, sa);
        if let Some(c) = name {
            put_str(a + 76, c);
        }
        next = a;
    }
    wr(res, next);
    Ok(())
}

fn free_addrinfo(mut p: u64) {
    while p != 0 {
        let next = rd(p + 40);
        free(p);
        p = next;
    }
}

fn put_text(dst: u64, cap: u32, s: &[u8]) -> Result<(), i32> {
    match (dst, s.len() < cap as usize) {
        (0, _) => {}
        (_, true) => put_str(dst, s),
        (_, false) => return Err(EAI_OVERFLOW),
    }
    Ok(())
}

fn getnameinfo(
    sa: u64,
    salen: u32,
    host: u64,
    hostlen: u32,
    serv: u64,
    servlen: u32,
    flags: i32,
) -> Result<(), i32> {
    let a = sockaddr(sa, salen).map_err(|_| EAI_FAMILY)?;
    let v6 = rd::<u16>(sa) == AF_INET6;
    let name = match flags & NI_NUMERICHOST {
        0 => NET.with(|n| n.name(a.ip).map(<[u8]>::to_vec)),
        _ => None,
    };
    let text = match (
        name,
        flags & NI_NAMEREQD != 0 && flags & NI_NUMERICHOST == 0,
    ) {
        (Some(n), _) => n,
        (None, true) => return Err(EAI_NONAME),
        (None, false) => ntop(a.ip, v6),
    };
    put_text(host, hostlen, &text)?;
    put_text(serv, servlen, a.port.to_string().as_bytes())
}

static HOSTENT: Lock<[u64; 40]> = Lock::new([0; 40]);

// glibc's static result: the hostent, its empty alias list, its one-address list, the address and the name.
fn gethostbyname(name: u64) -> u64 {
    let ip = match resolve(name, false, false).ok().and_then(as_v4) {
        Some(ip) if cstr(name).len() < 256 => ip,
        _ => {
            unsafe { *host::__h_errno_location() = HOST_NOT_FOUND };
            return 0;
        }
    };
    HOSTENT.with(|h| {
        let b = addr(h.as_ptr());
        wr(b, [b + 64, b + 32]);
        wr(b + 16, [i32::from(AF_INET), 4]);
        wr(b + 24, [b + 40, 0, b + 56, 0]);
        wr(b + 56, ip);
        put_str(b + 64, cstr(name));
        b
    })
}

fn srv_query(name: &[u8], answer: u64, size: i32) -> Option<i32> {
    const PREFIX: &[u8] = b"_factorio._udp.";
    let (prefix, host) = name.split_at_checked(PREFIX.len())?;
    if !prefix.eq_ignore_ascii_case(PREFIX) || host.is_empty() || name.len() > 254 || size < 12 {
        return None;
    }
    services();
    let id = net(|n| {
        let s = &n.sessions[MAIN];
        (s.srv && matches!(s.status, Status::Connected(_)) && !n.replace)
            .then(|| n.start(Stream::Srv(Vec::new()), SRV, 0, host))
    })?;
    let result = block(after(RETRY), None, || {
        NET.with(|n| match n.streams.get_mut(&id) {
            Some(Stream::Srv(reply)) if reply.is_empty() => None,
            Some(Stream::Srv(reply)) => Some(Some(take(reply))),
            _ => Some(None),
        })
    });
    net(|n| {
        if result.is_none() {
            n.end_stream(id);
        } else {
            n.streams.remove(&id);
        }
    });
    let reply = result??;
    if reply.len() > size as usize
        || reply[2] & 0x82 != 0x80
        || reply[3] & 15 != 0
        || reply[6..8] == [0, 0]
    {
        return None;
    }
    slice_mut(answer, reply.len()).copy_from_slice(&reply);
    Some(reply.len() as i32)
}

// The two libcs share ns_msg's layout except for pointer width.
#[repr(C)]
#[derive(Clone, Copy, Default)]
struct DnsMessage<P> {
    base: P,
    end: P,
    header: [u16; 6],
    sections: [P; 4],
    section: i32,
    index: i32,
    next: P,
}

impl<P> DnsMessage<P> {
    fn map<T>(self, f: impl Fn(P) -> T) -> DnsMessage<T> {
        DnsMessage {
            base: f(self.base),
            end: f(self.end),
            header: self.header,
            sections: self.sections.map(&f),
            section: self.section,
            index: self.index,
            next: f(self.next),
        }
    }
}

// The game's relay: the one the player set, or WISP_URL's.
pub fn relay() -> Relay {
    NET.with(|n| n.main().relay.clone())
}

// Only the address goes to site storage. Offer the password manager the login once this connection authenticates.
pub fn set_relay(relay: Relay) {
    let url = [&relay.address[..], b"\0"].concat();
    if unsafe { host::net_relay(url.as_ptr().cast()) } {
        net(|n| {
            n.save_login = !relay.password.is_empty();
            n.main().relay = relay;
            (n.replace, n.want) = (true, true);
        });
    }
}

// How the game's session stands, which the menus show: opened when down, and tried again every RETRY while the relay
// was unreachable.
pub fn relay_status() -> Status {
    net(|n| {
        let due = n.opened.saturating_add(RETRY) <= now();
        let s = n.main();
        let retry =
            s.link == Link::Down && matches!(s.status, Status::Connecting | Status::Unreachable);
        n.want |= due && retry;
        n.sessions[MAIN].status
    })
}

// Tries `relay` on a WebSocket of its own; check_status() tells how that went and what the relay says it reaches.
pub fn check(relay: Relay) {
    net(|n| {
        let s = &mut n.sessions[CHECK];
        (s.relay, s.status, n.check) = (relay, Status::Connecting, true);
    });
}

pub fn check_status() -> (Status, Vec<u8>) {
    NET.with(|n| {
        let s = &n.sessions[CHECK];
        (s.status, s.scope.clone())
    })
}

// For the fd calls in fs.rs: sockets share the Emscripten fd numbering.
pub fn is_socket(fd: i32) -> bool {
    NET.with(|n| n.socks.contains_key(&fd))
}

pub fn release(fd: i32) {
    if net(|n| n.release(fd)) {
        notify();
    }
}

pub fn read(fd: i32, buf: u64, n: usize) -> Option<Result<i64, i32>> {
    is_socket(fd).then(|| recvfrom(fd, buf, n, 0, 0, 0))
}

pub fn write(fd: i32, buf: u64, n: usize) -> Option<Result<i64, i32>> {
    is_socket(fd).then(|| sendto(fd, buf, n, 0, 0, 0))
}

imports! {
    fn imp_socket[c](domain: i32, ty: i32, proto: i32) -> i32 {
        or(c, socket(domain, ty, proto), -1)
    }

    fn imp_socketpair[c](domain: i32, ty: i32, _proto: i32, sv: u64) -> i32 {
        status(c, socketpair(domain, ty, sv))
    }

    fn imp_bind[c](fd: i32, sa: u64, len: u32) -> i32 {
        status(c, bind(fd, sa, len))
    }

    fn imp_connect[c](fd: i32, sa: u64, len: u32) -> i32 {
        status(c, connect(fd, sa, len))
    }

    // wisp has no listening streams
    fn imp_listen[c](fd: i32) -> i32 {
        status(c, NET.with(|n| sock(&mut n.socks, fd).and(Err(EOPNOTSUPP))))
    }

    fn imp_accept[c](fd: i32) -> i32 {
        status(c, NET.with(|n| sock(&mut n.socks, fd).and(Err(EINVAL))))
    }

    fn imp_shutdown[c](fd: i32, how: i32) -> i32 {
        status(c, shutdown(fd, how))
    }

    fn imp_send[c](fd: i32, buf: u64, n: usize, flags: i32) -> i64 {
        or(c, sendto(fd, buf, n, flags, 0, 0), -1)
    }

    fn imp_sendto[c](fd: i32, buf: u64, n: usize, flags: i32, sa: u64, len: u32) -> i64 {
        or(c, sendto(fd, buf, n, flags, sa, len), -1)
    }

    fn imp_recv[c](fd: i32, buf: u64, n: usize, flags: i32) -> i64 {
        or(c, recvfrom(fd, buf, n, flags, 0, 0), -1)
    }

    fn imp_recvfrom[c](fd: i32, buf: u64, n: usize, flags: i32, sa: u64, lenp: u64) -> i64 {
        or(c, recvfrom(fd, buf, n, flags, sa, lenp), -1)
    }

    fn imp_setsockopt[c](fd: i32, level: i32, name: i32, val: u64, len: u32) -> i32 {
        status(c, setsockopt(fd, level, name, val, len))
    }

    fn imp_getsockopt[c](fd: i32, level: i32, name: i32, val: u64, lenp: u64) -> i32 {
        status(c, getsockopt(fd, level, name, val, lenp))
    }

    fn imp_getsockname[c](fd: i32, sa: u64, lenp: u64) -> i32 {
        status(c, getsockname(fd, sa, lenp))
    }

    fn imp_poll(fds: u64, n: usize, ms: i32) -> i64 {
        let d = (ms >= 0).then(|| i64::from(ms) * 1_000_000).and_then(after);
        wait_fds(slice_mut(fds, n), d, POLLERR | POLLHUP | POLLNVAL) as i64
    }

    // no signals reach guest threads, so the mask changes nothing
    fn imp_ppoll[c](fds: u64, n: usize, ts: u64) -> i64 {
        let d = match ts {
            0 => Ok(None),
            t => relative(t).map(after),
        };
        or(c, d.map(|d| wait_fds(slice_mut(fds, n), d, POLLERR | POLLHUP | POLLNVAL) as i64), -1)
    }

    fn imp_select[c](n: i32, r: u64, w: u64, e: u64, tv: u64) -> i64 {
        or(c, select(n, [r, w, e], tv), -1)
    }

    fn imp_htons | imp_ntohs(x: u32) -> u32 {
        u32::from((x as u16).swap_bytes())
    }

    fn imp_inet_ntop[c](af: i32, src: u64, dst: u64, size: u32) -> u64 {
        let text = match u16::try_from(af) {
            Ok(AF_INET) => Ok(ntop(v4(rd(src)), false)),
            Ok(AF_INET6) => Ok(ntop(rd(src), true)),
            _ => Err(EAFNOSUPPORT),
        };
        or(c, text.and_then(|t| put_text(dst, size, &t).map_err(|_| ENOSPC)).map(|()| dst), 0)
    }

    fn imp_inet_pton[c](af: i32, src: u64, dst: u64) -> i32 {
        match unsafe { host::inet_pton(af, src as usize as *const _, dst as usize as *mut _) } {
            -1 => or(c, Err(crate::fs::errno()), -1),
            r => r,
        }
    }

    // a page sees no network interfaces
    fn imp_if_nametoindex[c]() -> u32 {
        set_errno(c, ENODEV);
        0
    }

    fn imp_getifaddrs(ifap: u64) -> i32 {
        wr(ifap, 0u64);
        0
    }

    fn imp_freeifaddrs() {}

    fn imp_getaddrinfo(node: u64, service: u64, hints: u64, res: u64) -> i32 {
        code(getaddrinfo(node, service, hints, res))
    }

    fn imp_freeaddrinfo(p: u64) {
        free_addrinfo(p)
    }

    fn imp_gai_strerror(e: i32) -> u64 {
        addr(gai_message(e).as_ptr())
    }

    fn imp_getnameinfo(sa: u64, salen: u32, host: u64, hostlen: u32, serv: u64, servlen: u32, flags: i32) -> i32 {
        code(getnameinfo(sa, salen, host, hostlen, serv, servlen, flags))
    }

    fn imp_gethostbyname(name: u64) -> u64 {
        gethostbyname(name)
    }

    // no services database
    fn imp_getservbyname() -> u64 {
        0
    }

    fn imp___h_errno_location() -> u64 {
        addr(unsafe { host::__h_errno_location() })
    }

    fn imp___res_ninit() -> i32 {
        0
    }

    fn imp___res_nclose() {}

    fn imp_res_nquery(_state: u64, name: u64, class: i32, ty: i32, answer: u64, size: i32) -> i32 {
        if (class, ty) == (1, 33) && let Some(n) = srv_query(cstr(name), answer, size) {
            return n;
        }
        unsafe { *host::__h_errno_location() = HOST_NOT_FOUND };
        -1
    }

    fn imp_ns_initparse[c](msg: u64, len: i32, handle: u64) -> i32 {
        let mut h = DnsMessage::default();
        if unsafe { host::ns_initparse(msg as usize as *const u8, len, &mut h) } < 0 {
            return or(c, Err(crate::fs::errno()), -1);
        }
        wr(handle, h.map(|p| p as u64));
        0
    }

    fn imp_ns_parserr[c](handle: u64, section: i32, index: i32, record: u64) -> i32 {
        let mut h = rd::<DnsMessage<u64>>(handle).map(|p| p as usize);
        if !(0..4).contains(&section) {
            return or(c, Err(ENODEV), -1);
        }
        if unsafe { host::ns_parserr(&mut h, section, index, record as usize as *mut u8) } < 0 {
            return or(c, Err(crate::fs::errno()), -1);
        }
        // ns_rr ends in the rdata pointer at byte 1040 on both ABIs.
        wr(record + 1040, rd::<usize>(record + 1040) as u64);
        wr(handle, h.map(|p| p as u64));
        0
    }

    fn imp_ns_get16(p: u64) -> u32 {
        u16::from_be(rd(p)).into()
    }

    fn imp_dn_expand[c](base: u64, end: u64, src: u64, dst: u64, size: i32) -> i32 {
        if !(base..end).contains(&src) {
            return or(c, Err(EMSGSIZE), -1);
        }
        let n = unsafe { host::dn_expand(base as _, end as _, src as _, dst as _, size) };
        if n < 0 {
            set_errno(c, EMSGSIZE);
        }
        n
    }
}

fn gai_message(e: i32) -> &'static CStr {
    match e {
        -1 => c"Bad value for ai_flags",
        -2 => c"Name or service not known",
        -3 => c"Temporary failure in name resolution",
        -4 => c"Non-recoverable failure in name resolution",
        -5 => c"No address associated with hostname",
        -6 => c"ai_family not supported",
        -7 => c"ai_socktype not supported",
        -8 => c"Servname not supported for ai_socktype",
        -9 => c"Address family for hostname not supported",
        -10 => c"Memory allocation failure",
        -11 => c"System error",
        -12 => c"Result too large for supplied buffer",
        _ => c"Unknown error",
    }
}
