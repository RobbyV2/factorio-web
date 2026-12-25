// The relay resolves names, so each gets a placeholder address.
use super::*;
use crate::{code, malloc, put_str, set_errno};
use alloc::string::ToString;
use core::ffi::CStr;

const EAI_NONAME: i32 = -2;
const EAI_FAMILY: i32 = -6;
const EAI_SOCKTYPE: i32 = -7;
const EAI_SERVICE: i32 = -8;
const EAI_ADDRFAMILY: i32 = -9;
const EAI_MEMORY: i32 = -10;
const EAI_OVERFLOW: i32 = -12;
const HOST_NOT_FOUND: i32 = 1;
const AI_PASSIVE: i32 = 1;
const AI_CANONNAME: i32 = 2;
const AI_NUMERICHOST: i32 = 4;
const AI_NUMERICSERV: i32 = 0x400;
const NI_NUMERICHOST: i32 = 1;
const NI_NAMEREQD: i32 = 8;

unsafe extern "C" {
    fn __h_errno_location() -> *mut i32;
    fn ns_initparse(msg: *const u8, len: i32, handle: *mut DnsMessage<usize>) -> i32;
    fn ns_parserr(handle: *mut DnsMessage<usize>, section: i32, index: i32, record: *mut u8)
    -> i32;
    fn dn_expand(base: *const u8, end: *const u8, src: *const u8, dst: *mut u8, size: i32) -> i32;
}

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

pub(super) fn put_text(dst: u64, cap: u32, s: &[u8]) -> Result<(), i32> {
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

fn gethostbyname(name: u64) -> u64 {
    let ip = match resolve(name, false, false).ok().and_then(as_v4) {
        Some(ip) if cstr(name).len() < 256 => ip,
        _ => {
            unsafe { *__h_errno_location() = HOST_NOT_FOUND };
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

// the same in both libcs but for pointer width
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

imports! {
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

    fn imp_getservbyname() -> u64 {
        0
    }

    fn imp___h_errno_location() -> u64 {
        addr(unsafe { __h_errno_location() })
    }

    fn imp___res_ninit() -> i32 {
        0
    }

    fn imp___res_nclose() {}

    fn imp_res_nquery(_state: u64, name: u64, class: i32, ty: i32, answer: u64, size: i32) -> i32 {
        if (class, ty) == (1, 33) && let Some(n) = srv_query(cstr(name), answer, size) {
            return n;
        }
        unsafe { *__h_errno_location() = HOST_NOT_FOUND };
        -1
    }

    fn imp_ns_initparse[c](msg: u64, len: i32, handle: u64) -> i32 {
        let mut h = DnsMessage::default();
        if unsafe { ns_initparse(msg as usize as *const u8, len, &mut h) } < 0 {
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
        if unsafe { ns_parserr(&mut h, section, index, record as usize as *mut u8) } < 0 {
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
        let n = unsafe { dn_expand(base as _, end as _, src as _, dst as _, size) };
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
