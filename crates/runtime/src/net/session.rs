// A wisp v2 session with a relay
use super::*;

pub(super) const CONNECT: u8 = 1;
pub(super) const DATA: u8 = 2;
pub(super) const CONTINUE: u8 = 3;
pub(super) const CLOSE: u8 = 4;
const INFO: u8 = 5;
pub(super) const VOLUNTARY: u8 = 2;
const UDP_EXTENSION: u8 = 1;
const PASSWORD_EXTENSION: u8 = 2;
const MOTD_EXTENSION: u8 = 4;
// extensions of the bundled relay
const SERVICES: u8 = 0xf2;
pub(super) const SRV: u8 = 0xf2;
pub(super) const LEASE: u8 = 0xf3;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Link {
    Down,
    Opening,
    // the relay's buffer per TCP stream, 0 until its first CONTINUE
    Ready(u32),
}

#[derive(Clone, Copy, PartialEq)]
pub enum Status {
    Connecting,
    // round trip in ms
    Connected(u32),
    NeedsPassword,
    WrongPassword,
    Invalid,
    // ws:// from an HTTPS page
    Blocked,
    Unreachable,
}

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

fn authority(url: &[u8]) -> usize {
    url.windows(3)
        .position(|w| w == b"://")
        .map_or(0, |i| i + 3)
}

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

pub(super) struct Session {
    pub(super) relay: Relay,
    pub(super) link: Link,
    pub(super) sent_login: bool,
    pub(super) srv: bool,
    pub(super) lease: Option<(u16, u8)>,
    pub(super) asked_at: i64,
    pub(super) status: Status,
    pub(super) scope: Vec<u8>,
}

impl Session {
    pub(super) const fn new() -> Session {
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
            asked_at: 0,
            status: Status::Connecting,
            scope: Vec::new(),
        }
    }

    pub(super) fn open(&mut self) -> Vec<u8> {
        (self.link, self.status, self.asked_at) = (Link::Opening, Status::Connecting, now());
        self.sent_login = false;
        self.srv = false;
        self.lease = None;
        self.scope.clear();
        [&self.relay.address[..], b"\0"].concat()
    }

    pub(super) fn control(&mut self, ty: u8, body: &[u8]) -> Option<Vec<u8>> {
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
                (self.link, self.asked_at) = (Link::Ready(0), now());
                Some(packet(INFO, 0, &reply))
            }
            CONTINUE => {
                self.link = Link::Ready(u32::from_le_bytes(body.try_into().ok()?));
                if self.status == Status::Connecting {
                    let ms = (now() - self.asked_at + 999_999) / 1_000_000;
                    self.status = Status::Connected(ms as u32);
                }
                None
            }
            // epoxy-server: 0xc0 for a wrong password, 0x04 for a missing one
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

    pub(super) fn closed(&mut self) {
        self.link = Link::Down;
        if matches!(self.status, Status::Connecting | Status::Connected(_)) {
            self.status = Status::Unreachable;
        }
    }

    // A relay bound to one address exposes only that family.
    pub(super) fn lease_family(&self, s: &Sock, port: u16) -> Option<&'static [u8]> {
        let (advertised, caps) = self.lease?;
        if port != advertised || !self.sent_login || !matches!(self.status, Status::Connected(_)) {
            return None;
        }
        if !s.v6 {
            return (caps & 8 == 0).then_some(b"4");
        }
        // IPPROTO_IPV6, IPV6_V6ONLY
        if s.opts.iter().any(|(level, name, value)| {
            (*level, *name) == (41, 26) && value.first().is_some_and(|&v| v != 0)
        }) {
            return (caps & 4 == 0).then_some(b"6");
        }
        Some(b"46")
    }
}

pub(super) const HEADER: usize = 5;

pub(super) fn header(ty: u8, id: u32) -> [u8; HEADER] {
    let [a, b, c, d] = id.to_le_bytes();
    [ty, a, b, c, d]
}

pub(super) fn packet(ty: u8, id: u32, body: &[u8]) -> Vec<u8> {
    [&header(ty, id)[..], body].concat()
}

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
