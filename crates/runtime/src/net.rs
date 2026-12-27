// Only a thread that returns to its event loop gets WebSocket messages, so one does nothing else.
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::vec::Vec;
use core::ffi::c_void;
use core::mem::take;
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::fs::sys::{close, fcntl, open};
use crate::fs::{F_GETFL, O_RDWR};
use crate::sync::{futex, nanos, relative, span};
use crate::{
    EACCES, EAGAIN, EBADF, EINVAL, EOPNOTSUPP, ETIMEDOUT, Lock, addr, clock, cstr, fatal, free,
    imports, or, rd, slice, slice_mut, status, variable, wr,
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

const POLLIN: i16 = 1;
const POLLPRI: i16 = 2;
const POLLOUT: i16 = 4;
const POLLERR: i16 = 8;
const POLLHUP: i16 = 0x10;
const POLLNVAL: i16 = 0x20;
const POLLRDNORM: i16 = 0x40;
const POLLWRNORM: i16 = 0x100;

pub(crate) const O_NONBLOCK: i32 = 0o4000;

// epoxy-server takes WebSocket messages up to 64 KiB.
const CHUNK: usize = 32 << 10;
const UDP_MAX: usize = 65507;
const RCV: usize = 0;
const SND: usize = 1;

mod names;
mod session;

pub use session::{Relay, Status};

use names::put_text;
use session::*;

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

// IPv4 is kept IPv4-mapped.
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
// 240.0.0.0/4 is never routed: these addresses stand for names.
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

// glibc writes an IPv4-compatible address as ::a.b.c.d, musl does not.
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

// "127.1" and "0x7f000001" are IPv4 too.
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

struct Received {
    from: Addr,
    frame: Box<[u8]>,
    start: usize,
}

struct Sock {
    kind: Kind,
    v6: bool,
    local: Option<Addr>,
    peer: Option<Addr>,
    stream: Option<u32>,
    pair: Option<i32>,
    rx: VecDeque<Received>,
    err: i32,
    eof: bool,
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
        // As on Linux, a connecting socket is not writable and an unconnected one is hung up.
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

    // As on Linux, an unconnected datagram socket hears of no failure.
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

    // Only the first queued frame makes the socket readable.
    fn enqueue(&mut self, from: Addr, frame: Box<[u8]>, start: usize) -> Option<()> {
        self.rx.push_back(Received { from, frame, start });
        (self.rx.len() == 1).then_some(())
    }

    fn recv(&mut self, dst: &mut [u8], peek: bool) -> Option<Result<(usize, usize, Addr), i32>> {
        // as on Linux, after the data that arrived before it
        if self.err != 0 && (self.kind == Kind::Udp || self.rx.is_empty()) {
            return Some(Err(take(&mut self.err)));
        }
        let peer = self.peer.unwrap_or(NOWHERE);
        match self.kind {
            // as on Linux, connected or not
            _ if self.rx.is_empty() && self.rd_shut => Some(Ok((0, 0, peer))),
            Kind::Tcp if self.peer.is_none() => Some(Err(ENOTCONN)),
            Kind::Udp => {
                let front = self.rx.front()?;
                let d = &front.frame[front.start..];
                let n = d.len().min(dst.len());
                dst[..n].copy_from_slice(&d[..n]);
                let r = (n, d.len(), front.from);
                if !peek {
                    self.rx.pop_front();
                }
                Some(Ok(r))
            }
            _ if self.rx.is_empty() => self.eof.then_some(Ok((0, 0, peer))),
            _ => {
                let (mut n, mut used) = (0, 0);
                while n < dst.len()
                    && let Some(part) = self.rx.get_mut(used)
                {
                    let d = &part.frame[part.start..];
                    let k = d.len().min(dst.len() - n);
                    dst[n..n + k].copy_from_slice(&d[..k]);
                    n += k;
                    if k < d.len() {
                        if !peek {
                            part.start += k;
                        }
                        break;
                    }
                    used += 1;
                }
                if !peek {
                    self.rx.drain(..used);
                }
                Some(Ok((n, n, peer)))
            }
        }
    }
}

const MAIN: usize = 0;
const CHECK: usize = 1;
const RETRY: i64 = 5_000_000_000;
// Without a leased port nobody could join, and no error would say so.
const PATIENCE: i64 = 15_000_000_000;

enum Stream {
    Peer(i32, Addr),
    Lease(i32),
    Srv(Vec<u8>),
}

pub(crate) struct Net {
    socks: BTreeMap<i32, Sock>,
    streams: BTreeMap<u32, Stream>,
    names: Vec<Vec<u8>>,
    out: Vec<Vec<u8>>,
    sessions: [Session; 2],
    configured: bool,
    save_login: bool,
    pumping: bool,
    want: bool,
    replace: bool,
    check: bool,
    opened_at: i64,
    last_stream: u32,
    last_port: u16,
}

pub(crate) static NET: Lock<Net> = Lock::new(Net {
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
    opened_at: i64::MIN,
    last_stream: 0,
    last_port: 0,
});
static GEN: AtomicU32 = AtomicU32::new(0);
// A queue of its own, and never started while NET is held: either would deadlock.
static THREAD: Lock<Option<(usize, usize)>> = Lock::new(None);

fn sock(socks: &mut BTreeMap<i32, Sock>, fd: i32) -> Result<&mut Sock, i32> {
    socks.get_mut(&fd).ok_or(ENOTSOCK)
}

impl Net {
    fn main(&mut self) -> &mut Session {
        if !self.configured {
            self.configured = true;
            if let Some(url) = variable(c"WISP_URL") {
                self.sessions[MAIN].relay = Relay::parse(url);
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
        let head = header(CONNECT, id);
        self.out
            .push([&head[..], &[ty], &port.to_le_bytes(), host].concat());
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

    fn send(&mut self, fd: i32, data: &[u8], to: Option<Addr>) -> Option<Result<usize, i32>> {
        // As on Linux, a socketpair reports its shutdown before an error, TCP after it.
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
                if let Some(p) = self.socks.get_mut(&p)
                    && p.enqueue(NOWHERE, data.into(), 0).is_some()
                {
                    notify();
                }
                Some(Ok(data.len()))
            }
        }
    }

    // A hosted game answers every peer from its public socket.
    fn datagram(&mut self, fd: i32, data: &[u8], to: Option<Addr>) -> Result<usize, i32> {
        let s = sock(&mut self.socks, fd)?;
        let to = to.or(s.peer).ok_or(EDESTADDRREQ)?;
        if data.len() > UDP_MAX {
            return Err(EMSGSIZE);
        }
        if let Some(id) = s.stream {
            let prefix;
            let (tag, host): (&[u8], &[u8]) = match self.name(to.ip) {
                Some(name) => {
                    prefix = [0, u8::try_from(name.len()).map_err(|_| EINVAL)?];
                    (&prefix, name)
                }
                None if as_v4(to.ip).is_some() => (&[4], &to.ip[12..]),
                None => (&[6], &to.ip),
            };
            if HEADER + tag.len() + host.len() + 2 + data.len() > 65536 {
                return Err(EMSGSIZE);
            }
            let head = header(DATA, id);
            self.out
                .push([&head[..], tag, host, &to.port.to_le_bytes(), data].concat());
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

    fn incoming(&mut self, fd: i32, frame: Box<[u8]>) -> Option<()> {
        let body = &frame[HEADER..];
        if let [0, a, b] = body {
            let port = u16::from_le_bytes([*a, *b]);
            let s = self.socks.get_mut(&fd)?;
            if self.sessions[MAIN].lease.is_some_and(|(p, _)| port == p) {
                s.local = Some(Addr {
                    ip: any(s.v6),
                    port,
                });
                return Some(());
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
            let start = frame.len() - data.len();
            return s.enqueue(from, frame, start);
        }
        None
    }

    // Some(()) when a blocked call may now make progress.
    fn input(&mut self, session: usize, m: Box<[u8]>, reply: &mut Option<Vec<u8>>) -> Option<()> {
        let [ty, a, b, c, d, body @ ..] = &*m else {
            return None;
        };
        let id = u32::from_le_bytes([*a, *b, *c, *d]);
        let count = |b: &[u8]| <[u8; 4]>::try_from(b).ok().map(u32::from_le_bytes);
        if id == 0 {
            *reply = self.sessions[session].control(*ty, body);
            if let (MAIN, CONTINUE, Link::Ready(n)) = (session, *ty, self.sessions[MAIN].link) {
                for s in self
                    .socks
                    .values_mut()
                    .filter(|s| s.kind == Kind::Tcp && s.stream.is_some())
                {
                    s.credit = n;
                }
            }
            return Some(());
        }
        if session != MAIN {
            return None;
        }
        match *ty {
            DATA => match self.streams.get_mut(&id)? {
                Stream::Peer(fd, from) => return self.socks.get_mut(fd)?.enqueue(*from, m, HEADER),
                &mut Stream::Lease(fd) => return self.incoming(fd, m),
                Stream::Srv(reply) if reply.is_empty() && (12..=4096).contains(&body.len()) => {
                    reply.extend(body)
                }
                _ => return None,
            },
            CONTINUE => {
                let n = count(body)?;
                if let Stream::Peer(fd, _) = self.streams.get(&id)? {
                    self.socks.get_mut(fd)?.credit = n;
                }
            }
            CLOSE => {
                let reason = *body.first()?;
                // DATA and CLOSE can both arrive before the caller wakes.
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
            _ => return None,
        }
        Some(())
    }
}

fn notify() {
    // The low bit arms one broadcast for all sleepers of this generation.
    let previous = GEN.update(Ordering::Release, Ordering::Relaxed, |g| {
        (g | 1).wrapping_add(1)
    });
    if previous & 1 != 0 {
        futex::wake(&GEN, u32::MAX);
    }
}

pub(crate) fn now() -> i64 {
    clock(1).unwrap_or_default()
}

fn after(ns: i64) -> Option<i64> {
    Some(now().saturating_add(ns))
}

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

// Only this thread can end a session before its next message arrives.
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
                (n.want, n.opened_at) = (false, now());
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
        notify();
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

#[unsafe(no_mangle)]
pub extern "C" fn net_buffer(n: usize) -> *mut u8 {
    Box::into_raw(Box::<[u8]>::new_uninit_slice(n)).cast()
}

#[unsafe(no_mangle)]
pub extern "C" fn net_input(session: usize, p: *mut u8, n: usize) {
    // net.js fills all n bytes of net_buffer and returns ownership exactly once.
    let frame =
        (!p.is_null()).then(|| unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(p, n)) });
    let mut login = None;
    let mut wake = false;
    let (send, close) = NET.with(|net| {
        // A replaced relay can still ask for a password.
        if (session == MAIN && net.replace) || (session == CHECK && net.check) {
            return (Vec::new(), false);
        }
        let mut reply = None;
        wake = match frame {
            Some(m) => net.input(session, m, &mut reply).is_some(),
            None if session == MAIN => {
                net.down();
                true
            }
            None => {
                net.sessions[session].closed();
                true
            }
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
    if wake {
        notify();
    }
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

// `tick` bounds each sleep, for what GEN does not signal.
fn block<T>(
    deadline: Option<i64>,
    tick: Option<i64>,
    mut f: impl FnMut() -> Option<T>,
) -> Option<T> {
    if deadline == Some(0) {
        return f();
    }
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
        // A racing notification either changes the generation or wakes us.
        if seen & 1 != 0
            || GEN
                .compare_exchange(seen, seen | 1, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        {
            let _ = futex::wait(&GEN, seen | 1, sleep);
        }
    }
}

fn deadline(fd: i32, flags: i32, dir: usize) -> Result<Option<i64>, i32> {
    if flags & MSG_DONTWAIT != 0 {
        return Ok(Some(0));
    }
    let (kind, timeo) = NET.with(|n| sock(&mut n.socks, fd).map(|s| (s.kind, s.timeo[dir])))?;
    // Only TCP sends can run out of credit.
    if dir == SND && kind != Kind::Tcp || unsafe { fcntl(fd, F_GETFL) }.max(0) & O_NONBLOCK != 0 {
        return Ok(Some(0));
    }
    Ok(timeo.and_then(after))
}

// A socket is an fd on /dev/null, so no file gets its number.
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

// Unlike UDP, services need the handshake before CONNECT.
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
        block(after(PATIENCE), None, || {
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
    let ready = block(after(PATIENCE), None, || {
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

// wisp acknowledges no connect: a refusal shows at the first send or receive.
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
        // Linux shuts an unconnected socket down and still reports ENOTCONN.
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

// Emscripten's poll cannot wait on GEN, so other fds are looked at every 10 ms.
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

fn select(n: i32, sets: [u64; 3], tv: u64) -> Result<i64, i32> {
    const READY: [i16; 3] = [POLLIN | POLLHUP | POLLERR, POLLOUT | POLLERR, POLLPRI];
    // Linux stops at its fd table, glibc's fd_set at 1024.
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
    // glibc folds whole seconds of tv_usec into a 32-bit tv_sec.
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

pub fn relay() -> Relay {
    NET.with(|n| n.main().relay.clone())
}

// Only the address is stored. The login goes to the password manager.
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

pub fn relay_status() -> Status {
    net(|n| {
        let due = n.opened_at.saturating_add(RETRY) <= now();
        let s = n.main();
        let retry =
            s.link == Link::Down && matches!(s.status, Status::Connecting | Status::Unreachable);
        n.want |= due && retry;
        n.sessions[MAIN].status
    })
}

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

    fn imp_if_nametoindex[c]() -> u32 {
        or(c, Err(ENODEV), 0)
    }

    fn imp_getifaddrs(ifap: u64) -> i32 {
        wr(ifap, 0u64);
        0
    }

    fn imp_freeifaddrs() {}

}
