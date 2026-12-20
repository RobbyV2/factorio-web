use crate::string::offsets;
use crate::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ffi::CStr;

const UPPER: u16 = 0x100;
const LOWER: u16 = 0x200;
const ALPHA: u16 = 0x400;
const DIGIT: u16 = 0x800;
const XDIGIT: u16 = 0x1000;
const SPACE: u16 = 0x2000;
const PRINT: u16 = 0x4000;
const GRAPH: u16 = 0x8000;
const BLANK: u16 = 0x1;
const CNTRL: u16 = 0x2;
const PUNCT: u16 = 0x4;
const ALNUM: u16 = 0x8;

const fn bit(b: bool, m: u16) -> u16 {
    if b { m } else { 0 }
}

const fn class(c: u8) -> u16 {
    bit(c.is_ascii_uppercase(), UPPER | ALPHA | ALNUM)
        | bit(c.is_ascii_lowercase(), LOWER | ALPHA | ALNUM)
        | bit(c.is_ascii_digit(), DIGIT | ALNUM)
        | bit(c.is_ascii_hexdigit(), XDIGIT)
        | bit(c == b' ' || (c >= 9 && c <= 13), SPACE)
        | bit(c >= 0x20 && c < 0x7f, PRINT)
        | bit(c.is_ascii_graphic(), GRAPH)
        | bit(c == b' ' || c == b'\t', BLANK)
        | bit(c < 0x20 || c == 0x7f, CNTRL)
        | bit(c.is_ascii_punctuation(), PUNCT)
}

// glibc tables are indexed from -128 so signed chars and EOF work directly.
const fn tables() -> ([u16; 384], [i32; 384], [i32; 384]) {
    let (mut b, mut lo, mut up) = ([0; 384], [0; 384], [0; 384]);
    let mut i = 0;
    while i < 384 {
        let c = i as i32 - 128;
        b[i] = class(c as u8);
        (lo[i], up[i]) = match c {
            -1 => (-1, -1),
            ..0 => (c + 256, c + 256),
            _ => (
                (c as u8).to_ascii_lowercase() as i32,
                (c as u8).to_ascii_uppercase() as i32,
            ),
        };
        i += 1;
    }
    (b, lo, up)
}
static CTYPE: ([u16; 384], [i32; 384], [i32; 384]) = tables();
static CTYPE_B: GPtr<u16> = GPtr::new(CTYPE.0.as_ptr().wrapping_add(128));
static CTYPE_LOWER: GPtr<i32> = GPtr::new(CTYPE.1.as_ptr().wrapping_add(128));

pub fn is(c: u32, m: u16) -> bool {
    c < 128 && CTYPE.0[c as usize + 128] & m != 0
}

pub fn is_space(c: u8) -> bool {
    is(c as u32, SPACE)
}

fn table(t: &[i32; 384], c: i32) -> i32 {
    match c {
        -128..256 => t[(c + 128) as usize],
        _ => c,
    }
}

fn wcase(c: u32, t: &[i32; 384]) -> u32 {
    match c {
        0..128 => t[c as usize + 128] as u32,
        _ => c,
    }
}

const NAME: &CStr = c"C.UTF-8";

#[repr(C)]
struct Locale {
    data: [GPtr<u8>; 13],
    b: GPtr<u16>,
    lower: GPtr<i32>,
    upper: GPtr<i32>,
    names: [GPtr<u8>; 13],
}
static C_LOCALE: Locale = Locale {
    data: [const { GPtr::new(core::ptr::null()) }; 13],
    b: GPtr::new(CTYPE.0.as_ptr().wrapping_add(128)),
    lower: GPtr::new(CTYPE.1.as_ptr().wrapping_add(128)),
    upper: GPtr::new(CTYPE.2.as_ptr().wrapping_add(128)),
    names: [const { GPtr::new(NAME.as_ptr().cast()) }; 13],
};
const GLOBAL_LOCALE: u64 = u64::MAX;

#[repr(C)]
struct Lconv {
    strings: [GPtr<u8>; 10],
    chars: [u8; 14],
}
static LCONV: Lconv = Lconv {
    strings: [
        GPtr::new(c".".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
        GPtr::new(c"".as_ptr().cast()),
    ],
    chars: [u8::MAX; 14],
};

const TIME: &[u8] = b"Sun\0Mon\0Tue\0Wed\0Thu\0Fri\0Sat\0\
Sunday\0Monday\0Tuesday\0Wednesday\0Thursday\0Friday\0Saturday\0\
Jan\0Feb\0Mar\0Apr\0May\0Jun\0Jul\0Aug\0Sep\0Oct\0Nov\0Dec\0\
January\0February\0March\0April\0May\0June\0July\0August\0September\0October\0November\0December\0\
AM\0PM\0%a %b %e %H:%M:%S %Y\0%m/%d/%y\0%H:%M:%S\0%I:%M:%S %p\0\0%a %b %e %H:%M:%S %Z %Y\0";
static TIME_AT: [u16; 46] = offsets(TIME);
static TIME_W: [u32; TIME.len()] = widen(TIME);
static RATE: [i32; 2] = [1, 1];

const fn widen<const N: usize>(s: &[u8]) -> [u32; N] {
    let mut w = [0; N];
    let mut i = 0;
    while i < N {
        w[i] = s[i] as u32;
        i += 1;
    }
    w
}

pub const ABDAY: usize = 0;
pub const DAY: usize = 7;
pub const ABMON: usize = 14;
pub const MON: usize = 26;
pub const AM: usize = 38;
pub const D_T_FMT: usize = 40;
pub const D_FMT: usize = 41;
pub const T_FMT: usize = 42;
pub const T_FMT_AMPM: usize = 43;

pub fn time_str(i: usize) -> &'static [u8] {
    cstr(addr(&TIME[TIME_AT[i] as usize]))
}

fn langinfo(item: u32) -> u64 {
    let s = |b: &'static CStr| addr(b.as_ptr());
    let t = |i: usize| addr(&TIME[TIME_AT[i] as usize]);
    let w = |i: usize| addr(&TIME_W[TIME_AT[i] as usize]);
    let i = (item & 0xffff) as usize;
    match (item >> 16, i) {
        (0, 14) | (1, 5) | (2, 110) | (3, 18) | (4, 45) | (5, 4) => s(c"UTF-8"),
        (1, 4) | (2, 50) | (4, 43 | 44) => 0,
        (1, 0) => s(c"."),
        (1, 3) => b'.' as u64,
        (2, 0..44) => t(i),
        (2, 52..96) => w(i - 52),
        (2, 96..101) => w(44),
        (2, 101) => s(c"\x07"),
        (2, 102) => 19971130,
        (2, 103) => s(c"\x04"),
        (2, 104 | 106) => s(c"\x01"),
        (2, 105) => s(c"\x02"),
        (2, 108) => t(45),
        (2, 109) => w(45),
        (2, 111..123) => t(i - 111 + MON),
        (2, 123..135) => w(i - 123 + MON),
        (2, 135..147) => t(i - 135 + ABMON),
        (2, 147..159) => w(i - 147 + ABMON),
        (4, 7..15 | 16..22 | 24..38) => s(c"\xff"),
        (4, 15) => s(c"-"),
        (4, 38 | 40) => 10101,
        (4, 39 | 41) => 99991231,
        (4, 42) => addr(&RATE),
        (5, 0) => s(c"^[yY]"),
        (5, 1) => s(c"^[nN]"),
        _ => s(c""),
    }
}

#[derive(Debug, PartialEq)]
pub enum Bad {
    Invalid,
    Incomplete,
}

// glibc's UTF-8 accepts the original 31-bit form (up to six bytes) but no overlongs or surrogates.
pub fn utf8_decode(get: impl Fn(usize) -> Option<u8>) -> Result<(u32, usize), Bad> {
    let lead = get(0).ok_or(Bad::Incomplete)?;
    let (n, min) = match lead {
        0..0x80 => return Ok((lead as u32, 1)),
        0xc2..0xe0 => (2, 0x80),
        0xe0..0xf0 => (3, 0x800),
        0xf0..0xf8 => (4, 0x10000),
        0xf8..0xfc => (5, 0x200000),
        0xfc..0xfe => (6, 0x4000000),
        _ => return Err(Bad::Invalid),
    };
    let mut v = (lead & (0x7f >> n)) as u32;
    for i in 1..n {
        let b = get(i).ok_or(Bad::Incomplete)?;
        if b & 0xc0 != 0x80 {
            return Err(Bad::Invalid);
        }
        v = v << 6 | (b & 0x3f) as u32;
    }
    match v < min || (0xd800..0xe000).contains(&v) {
        true => Err(Bad::Invalid),
        false => Ok((v, n)),
    }
}

// UTF-8 as wide characters, a byte that starts no character standing for itself
pub fn utf8_chars(s: &[u8]) -> impl Iterator<Item = u32> + '_ {
    let mut k = 0;
    core::iter::from_fn(move || {
        let (c, n) = utf8_decode(|j| s.get(k + j).copied()).unwrap_or((*s.get(k)? as u32, 1));
        k += n;
        Some(c)
    })
}

pub fn utf8_encode(c: u32, out: &mut [u8; 6]) -> Option<usize> {
    let n = match c {
        0..0x80 => {
            out[0] = c as u8;
            return Some(1);
        }
        0xd800..0xe000 | 0x8000_0000.. => return None,
        0x80..0x800 => 2,
        0x800..0x10000 => 3,
        0x10000..0x200000 => 4,
        0x200000..0x4000000 => 5,
        _ => 6,
    };
    for i in (1..n).rev() {
        out[i] = 0x80 | (c >> (6 * (n - 1 - i)) & 0x3f) as u8;
    }
    out[0] = ((0xff00u32 >> n) as u8) | (c >> (6 * (n - 1))) as u8;
    Some(n)
}

// mbstate_t holds the bytes of an unfinished sequence: [count, bytes...].
static MB_STATE: Lock<[u8; 8]> = Lock::new([0; 8]);

fn with_state<R>(ps: u64, f: impl FnOnce(&mut [u8; 8]) -> R) -> R {
    match ps {
        0 => MB_STATE.with(f),
        p => f(unsafe { &mut *(p as usize as *mut [u8; 8]) }),
    }
}

enum Mb {
    Char(u32, usize),
    Bad,
    Partial,
}

fn mb_step(st: &mut [u8; 8], s: u64, avail: usize) -> Mb {
    let pend = (st[0] as usize).min(5);
    let get = |i: usize| match i < pend {
        true => Some(st[1 + i]),
        false => (i - pend < avail).then(|| rd::<u8>(s + (i - pend) as u64)),
    };
    match utf8_decode(get) {
        Ok((c, n)) => {
            *st = [0; 8];
            Mb::Char(c, n - pend)
        }
        Err(Bad::Invalid) => Mb::Bad,
        Err(Bad::Incomplete) => {
            for i in 0..avail {
                st[1 + pend + i] = rd(s + i as u64);
            }
            st[0] = (pend + avail) as u8;
            Mb::Partial
        }
    }
}

fn mbrtowc(c: &Ctx, pwc: u64, s: u64, n: usize, ps: u64) -> u64 {
    let (s, n) = match s {
        0 => (addr(c"".as_ptr()), 1),
        s => (s, n),
    };
    with_state(ps, |st| match mb_step(st, s, n) {
        Mb::Char(w, k) => {
            if pwc != 0 {
                wr(pwc, w);
            }
            if w == 0 { 0 } else { k as u64 }
        }
        Mb::Bad => {
            set_errno(c, EILSEQ);
            u64::MAX
        }
        Mb::Partial => u64::MAX - 1,
    })
}

fn mbsnrtowcs(c: &Ctx, dst: u64, srcp: u64, mut nms: usize, len: usize, ps: u64) -> u64 {
    let mut s = rd::<u64>(srcp);
    let mut n = 0u64;
    let r = with_state(ps, |st| {
        while (dst == 0 || n < len as u64) && nms > 0 {
            match mb_step(st, s, nms.min(6)) {
                Mb::Char(w, k) => {
                    if dst != 0 {
                        wr(dst + 4 * n, w);
                    }
                    if w == 0 {
                        s = 0;
                        break;
                    }
                    s += k as u64;
                    nms -= k;
                    n += 1;
                }
                Mb::Bad => {
                    set_errno(c, EILSEQ);
                    return u64::MAX;
                }
                Mb::Partial => {
                    s += nms as u64;
                    break;
                }
            }
        }
        n
    });
    if dst != 0 {
        wr(srcp, s);
    }
    r
}

fn wcsnrtombs(c: &Ctx, dst: u64, srcp: u64, nwc: usize, len: usize) -> u64 {
    let mut s = rd::<u64>(srcp);
    let mut n = 0u64;
    let mut buf = [0u8; 6];
    for _ in 0..nwc {
        let w = rd::<u32>(s);
        let Some(k) = utf8_encode(w, &mut buf) else {
            set_errno(c, EILSEQ);
            if dst != 0 {
                wr(srcp, s);
            }
            return u64::MAX;
        };
        if dst != 0 && n + k as u64 > len as u64 {
            break;
        }
        if dst != 0 {
            slice_mut(dst + n, k).copy_from_slice(&buf[..k]);
        }
        if w == 0 {
            s = 0;
            break;
        }
        n += k as u64;
        s += 4;
    }
    if dst != 0 {
        wr(srcp, s);
    }
    n
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Enc {
    Utf8,
    Ascii,
    // be: None means byte order from a BOM, little-endian without one and when writing, like glibc on LE hosts.
    U16 { be: Option<bool>, ucs2: bool },
    // ucs4: UCS-4 and WCHAR_T carry any 31-bit value, surrogates included; UTF-32 stops at U+10FFFF.
    U32 { be: Option<bool>, ucs4: bool },
}

const UCS2BE: Enc = Enc::U16 {
    be: Some(true),
    ucs2: true,
};

struct Conv {
    from: Enc,
    to: Enc,
    // glibc reads a byte-order mark only first after opening or a reset, and only a big-endian one changes its order
    from_be: bool,
    mark: bool,
    bom_done: bool,
    translit: bool,
    ignore: bool,
}

fn encoding(name: &[u8]) -> Option<(Enc, bool, bool)> {
    let mut parts = name.split(|&b| b == b'/').filter(|p| !p.is_empty());
    let base: Vec<u8> = parts
        .next()
        .unwrap_or(b"UTF-8")
        .iter()
        .filter(|&&b| b != b'-' && b != b'_')
        .map(u8::to_ascii_uppercase)
        .collect();
    let flags: Vec<u8> = parts.flatten().map(u8::to_ascii_uppercase).collect();
    let has = |f: &[u8]| flags.windows(f.len()).any(|w| w == f);
    let enc = match &base[..] {
        b"UTF8" => Enc::Utf8,
        b"ASCII" | b"USASCII" | b"ANSIX3.41968" | b"646" | b"ISO646US" => Enc::Ascii,
        b"UTF16" => Enc::U16 {
            be: None,
            ucs2: false,
        },
        b"UTF16LE" => Enc::U16 {
            be: Some(false),
            ucs2: false,
        },
        b"UTF16BE" => Enc::U16 {
            be: Some(true),
            ucs2: false,
        },
        b"UCS2" | b"UCS2LE" => Enc::U16 {
            be: Some(false),
            ucs2: true,
        },
        b"UCS2BE" => UCS2BE,
        b"UTF32" => Enc::U32 {
            be: None,
            ucs4: false,
        },
        b"UTF32LE" => Enc::U32 {
            be: Some(false),
            ucs4: false,
        },
        b"UCS4LE" | b"WCHART" => Enc::U32 {
            be: Some(false),
            ucs4: true,
        },
        b"UTF32BE" => Enc::U32 {
            be: Some(true),
            ucs4: false,
        },
        b"UCS4" | b"UCS4BE" => Enc::U32 {
            be: Some(true),
            ucs4: true,
        },
        _ => return None,
    };
    Some((enc, has(b"TRANSLIT"), has(b"IGNORE")))
}

fn unit(b: &[u8], be: bool) -> u32 {
    let f = |a: u32, &x: &u8| a << 8 | x as u32;
    match be {
        true => b.iter().fold(0, f),
        false => b.iter().rev().fold(0, f),
    }
}

impl Conv {
    fn unit_len(&self) -> usize {
        Self::width(self.from)
    }

    fn min_out(&self) -> usize {
        Self::width(self.to)
    }

    fn width(e: Enc) -> usize {
        match e {
            Enc::U16 { .. } => 2,
            Enc::U32 { .. } => 4,
            _ => 1,
        }
    }

    // Ok(None) is a consumed byte-order mark.
    fn decode(&mut self, s: &[u8]) -> Result<(Option<u32>, usize), Bad> {
        let (w, bom) = match self.from {
            Enc::Utf8 => return utf8_decode(|i| s.get(i).copied()).map(|(c, n)| (Some(c), n)),
            Enc::Ascii => {
                return match s[0] {
                    b @ 0..0x80 => Ok((Some(b as u32), 1)),
                    _ => Err(Bad::Invalid),
                };
            }
            Enc::U16 { be, .. } => (2, be),
            Enc::U32 { be, .. } => (4, be),
        };
        let get = |k: usize, be: bool| s.get(k..k + w).map(|b| unit(b, be)).ok_or(Bad::Incomplete);
        if bom.is_none() && self.mark {
            let first = get(0, true)?;
            self.mark = false;
            self.from_be |= first == 0xfeff;
            if first == 0xfeff || first == if w == 2 { 0xfffe } else { 0xfffe_0000 } {
                return Ok((None, w));
            }
        }
        let be = bom.unwrap_or(self.from_be);
        let c = get(0, be)?;
        match (self.from, c) {
            (Enc::U16 { ucs2: false, .. }, 0xd800..0xdc00) => match get(2, be)? {
                lo @ 0xdc00..0xe000 => {
                    Ok((Some(0x10000 + ((c - 0xd800) << 10) + (lo - 0xdc00)), 4))
                }
                _ => Err(Bad::Invalid),
            },
            (Enc::U32 { ucs4: true, .. }, ..0x8000_0000) => Ok((Some(c), w)),
            (_, 0xd800..0xe000 | 0x110000..) => Err(Bad::Invalid),
            _ => Ok((Some(c), w)),
        }
    }

    fn encode(&self, c: u32, out: &mut Vec<u8>) -> bool {
        let push = |out: &mut Vec<u8>, v: u32, w: usize, be: bool| match be {
            true => out.extend_from_slice(&v.to_be_bytes()[4 - w..]),
            false => out.extend_from_slice(&v.to_le_bytes()[..w]),
        };
        match self.to {
            Enc::Utf8 => {
                let mut b = [0; 6];
                utf8_encode(c, &mut b)
                    .map(|n| out.extend_from_slice(&b[..n]))
                    .is_some()
            }
            Enc::Ascii => match c {
                0..0x80 => {
                    out.push(c as u8);
                    true
                }
                _ => false,
            },
            Enc::U16 { be, ucs2 } => {
                let be = be.unwrap_or(false);
                match c {
                    0xd800..0xe000 => return false,
                    0..0x10000 => push(out, c, 2, be),
                    _ if ucs2 || c > 0x10ffff => return false,
                    _ => {
                        push(out, 0xd800 + ((c - 0x10000) >> 10), 2, be);
                        push(out, 0xdc00 + (c & 0x3ff), 2, be);
                    }
                }
                true
            }
            Enc::U32 { ucs4: false, .. } if c > 0x10ffff || (0xd800..0xe000).contains(&c) => false,
            Enc::U32 { be, .. } => {
                push(out, c, 4, be.unwrap_or(false));
                true
            }
        }
    }

    fn bom(&self) -> &'static [u8] {
        match (self.bom_done, self.to) {
            (false, Enc::U16 { be: None, .. }) => b"\xff\xfe",
            (false, Enc::U32 { be: None, .. }) => b"\xff\xfe\0\0",
            _ => b"",
        }
    }
}

// glibc converts in two steps through UCS-4: decoding skips or stops at bad input, encoding at characters the target
// lacks or a full buffer. Input the encoding step never saw stays unread when it stops, and it needs room for the
// target's shortest character before each one. Its last skip fails the call; a transliteration after it reruns the
// decoding step on what is left, which forgets earlier skips. A successful call counts the encoding step's skipped and
// transliterated characters.
fn iconv(cv: &mut Conv, inp: u64, inleft: u64, outp: u64, outleft: u64) -> Result<usize, i32> {
    if inp == 0 || rd::<u64>(inp) == 0 {
        cv.mark = true;
        cv.bom_done = false;
        return Ok(0);
    }
    // size_t is 64-bit in the guest, where SIZE_MAX room is common
    let (start, have, first, room) = (
        rd::<u64>(inp),
        rd::<u64>(inleft),
        rd::<u64>(outp),
        rd::<u64>(outleft),
    );
    let (mut i, end, mut o) = (start, start + have, first);
    let mut ol = usize::try_from(room).unwrap_or(usize::MAX);
    let (mut decoded, mut skipped, mut encoded, mut done) = (Ok(()), false, None, i);
    let (marked, mut passed) = (cv.mark, false);
    let mut irreversible = 0;
    let mut out = Vec::new();
    let stop = loop {
        let left = (end - i) as usize;
        if left == 0 {
            break None;
        }
        let (c, k) = match cv.decode(slice(i, left)) {
            Ok((Some(c), k)) => (c, k as u64),
            Ok((None, k)) => {
                (i, done) = (i + k as u64, i + k as u64);
                continue;
            }
            // glibc's UCS-2BE and UCS-4 skip bad input without reporting it
            Err(Bad::Invalid) if cv.ignore => {
                i += cv.unit_len().min(left) as u64;
                skipped |= !matches!(cv.from, UCS2BE | Enc::U32 { ucs4: true, .. });
                continue;
            }
            Err(e) => {
                decoded = Err(if e == Bad::Invalid { EILSEQ } else { EINVAL });
                break None;
            }
        };
        let bom = cv.bom();
        if bom.len() > ol {
            break Some(E2BIG);
        }
        slice_mut(o, bom.len()).copy_from_slice(bom);
        (o, ol, cv.bom_done) = (o + bom.len() as u64, ol - bom.len(), true);
        if ol < cv.min_out() {
            break Some(E2BIG);
        }
        out.clear();
        if !cv.encode(c, &mut out) {
            // glibc drops Unicode tag characters the target lacks, transliterates surrogates only into UTF-8 and
            // ASCII, and its UCS-2BE skips them without reporting
            let tag = (0xe0000..0xe0080).contains(&c);
            let surrogate =
                (0xd800..0xe000).contains(&c) && !matches!(cv.to, Enc::Utf8 | Enc::Ascii);
            match (tag, cv.translit && !surrogate, cv.ignore) {
                (true, ..) => {}
                (false, true, _) => {
                    cv.encode(b'?' as u32, &mut out);
                    (irreversible, encoded) = (irreversible + 1, Some(Ok(())));
                }
                (false, false, true) => {
                    if !surrogate || cv.to != UCS2BE {
                        encoded = Some(Err(EILSEQ));
                    }
                    irreversible += 1;
                }
                (false, false, false) => break Some(EILSEQ),
            }
        }
        if out.len() > ol {
            break Some(E2BIG);
        }
        slice_mut(o, out.len()).copy_from_slice(&out);
        (o, ol, i, done, passed) = (o + out.len() as u64, ol - out.len(), i + k, i + k, true);
    };
    // A call that passes no character to the encoding step leaves glibc to look for a byte-order mark again.
    if stop.is_some() && !passed {
        cv.mark |= marked;
    }
    let (read, status) = match stop {
        Some(e) => (done, Err(e)),
        None => (
            i,
            match encoded {
                Some(Err(e)) => Err(e),
                Some(Ok(())) => decoded,
                None => decoded.and(if skipped { Err(EILSEQ) } else { Ok(()) }),
            },
        ),
    };
    wr(inp, read);
    wr(inleft, end - read);
    wr(outp, o);
    wr(outleft, room - (o - first));
    status.map(|()| irreversible)
}

const WCLASSES: [(&[u8], u16); 12] = [
    (b"alnum", ALNUM),
    (b"alpha", ALPHA),
    (b"blank", BLANK),
    (b"cntrl", CNTRL),
    (b"digit", DIGIT),
    (b"graph", GRAPH),
    (b"lower", LOWER),
    (b"print", PRINT),
    (b"punct", PUNCT),
    (b"space", SPACE),
    (b"upper", UPPER),
    (b"xdigit", XDIGIT),
];

imports! {
    fn imp___ctype_b_loc() -> u64 {
        addr(&CTYPE_B)
    }

    fn imp___ctype_tolower_loc() -> u64 {
        addr(&CTYPE_LOWER)
    }

    fn imp___ctype_get_mb_cur_max() -> usize {
        6
    }

    fn imp_isalnum(c: i32) -> i32 {
        is(c as u32, ALNUM) as i32
    }

    fn imp_isalpha(c: i32) -> i32 {
        is(c as u32, ALPHA) as i32
    }

    fn imp_iscntrl(c: i32) -> i32 {
        is(c as u32, CNTRL) as i32
    }

    fn imp_isgraph(c: i32) -> i32 {
        is(c as u32, GRAPH) as i32
    }

    fn imp_islower(c: i32) -> i32 {
        is(c as u32, LOWER) as i32
    }

    fn imp_ispunct(c: i32) -> i32 {
        is(c as u32, PUNCT) as i32
    }

    fn imp_isspace(c: i32) -> i32 {
        is(c as u32, SPACE) as i32
    }

    fn imp_isupper(c: i32) -> i32 {
        is(c as u32, UPPER) as i32
    }

    fn imp_isxdigit(c: i32) -> i32 {
        is(c as u32, XDIGIT) as i32
    }

    fn imp_tolower(c: i32) -> i32 {
        table(&CTYPE.1, c)
    }

    fn imp_toupper(c: i32) -> i32 {
        table(&CTYPE.2, c)
    }

    fn imp___towlower_l(c: u32, _l: u64) -> u32 {
        wcase(c, &CTYPE.1)
    }

    fn imp___towupper_l(c: u32, _l: u64) -> u32 {
        wcase(c, &CTYPE.2)
    }

    fn imp___wctype_l(name: u64, _l: u64) -> u64 {
        WCLASSES.iter().find(|(n, _)| *n == cstr(name)).map_or(0, |&(_, m)| m as u64)
    }

    fn imp___iswctype_l(c: u32, desc: u64, _l: u64) -> i32 {
        is(c, desc as u16) as i32
    }

    fn imp_btowc(c: i32) -> u32 {
        match c {
            0..0x80 => c as u32,
            _ => u32::MAX,
        }
    }

    fn imp_wctob(c: u32) -> i32 {
        match c {
            0..0x80 => c as i32,
            _ => -1,
        }
    }

    fn imp_mblen[c](s: u64, n: usize) -> i32 {
        if s == 0 {
            return 0;
        }
        let mut st = [0; 8];
        match mb_step(&mut st, s, n) {
            Mb::Char(0, _) => 0,
            Mb::Char(_, k) => k as i32,
            Mb::Bad | Mb::Partial => {
                set_errno(c, EILSEQ);
                -1
            }
        }
    }

    fn imp_mbrtowc[c](pwc: u64, s: u64, n: usize, ps: u64) -> u64 {
        mbrtowc(c, pwc, s, n, ps)
    }

    fn imp_mbsrtowcs[c](dst: u64, src: u64, len: usize, ps: u64) -> u64 {
        mbsnrtowcs(c, dst, src, usize::MAX, len, ps)
    }

    fn imp_mbsnrtowcs[c](dst: u64, src: u64, nms: usize, len: usize, ps: u64) -> u64 {
        mbsnrtowcs(c, dst, src, nms, len, ps)
    }

    fn imp_mbstowcs[c](dst: u64, src: u64, len: usize) -> u64 {
        let (mut s, mut st) = (src, [0u8; 8]);
        mbsnrtowcs(c, dst, addr(&raw mut s), usize::MAX, len, addr(&raw mut st))
    }

    fn imp_wcrtomb[c](s: u64, w: u32, _ps: u64) -> u64 {
        let mut b = [0; 6];
        match (s, utf8_encode(w, &mut b)) {
            (0, _) => 1,
            (_, Some(n)) => {
                slice_mut(s, n).copy_from_slice(&b[..n]);
                n as u64
            }
            (_, None) => {
                set_errno(c, EILSEQ);
                u64::MAX
            }
        }
    }

    fn imp_wcsnrtombs[c](dst: u64, src: u64, nwc: usize, len: usize, _ps: u64) -> u64 {
        wcsnrtombs(c, dst, src, nwc, len)
    }

    fn imp_iconv_open[c](to: u64, from: u64) -> u64 {
        match (encoding(cstr(to)), encoding(cstr(from))) {
            (Some((to, translit, ignore)), Some((from, ..))) => {
                let cv = Conv { from, to, from_be: false, mark: true, bom_done: false, translit, ignore };
                addr(Box::into_raw(Box::new(cv)))
            }
            _ => {
                set_errno(c, EINVAL);
                u64::MAX
            }
        }
    }

    fn imp_iconv[c](cd: u64, inp: u64, inleft: u64, outp: u64, outleft: u64) -> u64 {
        // a failed iconv_open's (iconv_t)-1 is no descriptor
        let r = match cd {
            u64::MAX => Err(EBADF),
            cd => iconv(unsafe { &mut *(cd as usize as *mut Conv) }, inp, inleft, outp, outleft),
        };
        or(c, r.map(|n| n as u64), u64::MAX)
    }

    fn imp_iconv_close[c](cd: u64) -> i32 {
        match cd {
            u64::MAX => status(c, Err(EBADF)),
            cd => {
                drop(unsafe { Box::from_raw(cd as usize as *mut Conv) });
                0
            }
        }
    }

    fn imp_setlocale[c](cat: i32, _name: u64) -> u64 {
        match cat {
            0..13 => addr(NAME.as_ptr()),
            _ => {
                set_errno(c, EINVAL);
                0
            }
        }
    }

    fn imp___newlocale[c](_mask: i32, name: u64, base: u64) -> u64 {
        match (name, base) {
            (0, _) => {
                set_errno(c, EINVAL);
                0
            }
            (_, 0) => addr(&C_LOCALE),
            (_, b) => b,
        }
    }

    fn imp___duplocale(l: u64) -> u64 {
        match l {
            GLOBAL_LOCALE => addr(&C_LOCALE),
            l => l,
        }
    }

    fn imp___freelocale(_l: u64) {}

    fn imp___uselocale[c](l: u64) -> u64 {
        let t = unsafe { &mut (*thread(c)).locale };
        let old = match *t {
            0 => GLOBAL_LOCALE,
            o => o,
        };
        match l {
            0 => {}
            GLOBAL_LOCALE => *t = 0,
            l => *t = l,
        }
        old
    }

    fn imp_localeconv() -> u64 {
        addr(&LCONV)
    }

    fn imp_nl_langinfo(item: u32) -> u64 {
        langinfo(item)
    }

    fn imp___nl_langinfo_l(item: u32, _l: u64) -> u64 {
        langinfo(item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::vec::Vec;

    unsafe extern "C" {
        fn __ctype_b_loc() -> *const *const u16;
        fn __ctype_tolower_loc() -> *const *const i32;
        fn newlocale(mask: i32, name: *const u8, base: u64) -> u64;
        fn uselocale(l: u64) -> u64;
        fn nl_langinfo_l(item: u32, l: u64) -> u64;
        fn mbrtowc(pwc: *mut u32, s: *const u8, n: usize, ps: *mut u64) -> usize;
        fn wcrtomb(s: *mut u8, wc: u32, ps: *mut u64) -> usize;
        fn iconv_open(to: *const u8, from: *const u8) -> u64;
        fn iconv(cd: u64, i: *mut u64, il: *mut usize, o: *mut u64, ol: *mut usize) -> usize;
        fn iconv_close(cd: u64) -> i32;
        fn __errno_location() -> *mut i32;
    }

    fn host_utf8() {
        unsafe { uselocale(newlocale(0x1fbf, c"C.UTF-8".as_ptr().cast(), 0)) };
    }

    #[test]
    fn tables_like_glibc() {
        let mut t = T::new();
        let (b, lo) = unsafe {
            (
                (*__ctype_b_loc()).sub(128),
                (*__ctype_tolower_loc()).sub(128),
            )
        };
        let ours_b = rd::<u64>(t.x(imp___ctype_b_loc, &[])) - 256;
        let ours_lo = rd::<u64>(t.x(imp___ctype_tolower_loc, &[])) - 512;
        for i in 0..384 {
            assert_eq!(
                rd::<u16>(ours_b + 2 * i as u64),
                unsafe { *b.add(i) },
                "class {i}"
            );
            assert_eq!(
                rd::<i32>(ours_lo + 4 * i as u64),
                unsafe { *lo.add(i) },
                "tolower {i}"
            );
        }
        let l = t.x(imp___newlocale, &[0x1fbf, p(&cs("C")), 0]);
        assert_eq!(rd::<u64>(l + 104), ours_b + 256);
        assert_eq!(rd::<i32>(rd::<u64>(l + 120) + 4 * b'q' as u64), b'Q' as i32);
        assert_eq!(t.x(imp_toupper, &[-1i64 as u64]) as i32, -1);
        assert_eq!(t.x(imp_isxdigit, &[b'F' as u64]), 1);
        let alpha = t.x(imp___wctype_l, &[p(&cs("alpha")), l]);
        assert_eq!(t.x(imp___iswctype_l, &[b'z' as u64, alpha, l]), 1);
        assert_eq!(t.x(imp___iswctype_l, &[0xe9, alpha, l]), 0);
    }

    #[test]
    fn utf8_like_glibc() {
        host_utf8();
        let (mut t, mut r) = (T::new(), Rng(3));
        let pick = b"\x00A\x7f\x80\x84\x88\x8f\x90\x9f\xa0\xbf\xc0\xc1\xc2\xdf\xe0\xed\xef\xf0\xf4\xf5\xf7\xf8\xfb\xfc\xfd\xfe\xff";
        for _ in 0..20000 {
            let s: Vec<u8> = (0..1 + r.next() % 7)
                .map(|_| pick[(r.next() % pick.len() as u64) as usize])
                .collect();
            let n = 1 + (r.next() % s.len() as u64) as usize;
            let (mut w1, mut w2, mut st1, st2) = (0u32, 0u32, 0u64, std::boxed::Box::new(0u64));
            let host = unsafe { mbrtowc(&mut w1, s.as_ptr(), n, &mut st1) };
            let ours = t.x(
                imp_mbrtowc,
                &[ptr(&w2), addr(s.as_ptr()), n as u64, ptr(&*st2)],
            ) as usize;
            w2 = rd(ptr(&w2));
            assert_eq!(
                (ours, w2),
                (host, if host < 7 { w1 } else { 0 }),
                "{s:x?} n={n}"
            );
        }
        for _ in 0..20000 {
            let w = match r.next() % 4 {
                0 => r.next() as u32 % 0x800,
                1 => r.next() as u32 % 0x11000,
                2 => r.next() as u32 % 0x8000000,
                _ => r.next() as u32,
            };
            let (mut a, b, mut st) = ([0u8; 8], [0u8; 8], 0u64);
            let host = unsafe { wcrtomb(a.as_mut_ptr(), w, &mut st) };
            let ours = t.x(imp_wcrtomb, &[addr(b.as_ptr()), w as u64, 0]) as usize;
            assert_eq!(ours, host, "{w:x}");
            if host < 7 {
                assert_eq!(slice::<u8>(addr(b.as_ptr()), 8)[..host], a[..host]);
            }
        }
    }

    #[test]
    fn multibyte_strings() {
        let mut t = T::new();
        let s = cs("aé€😀");
        let src = std::boxed::Box::new(p(&s));
        let mut out = [0u32; 8];
        let n = t.x(imp_mbsrtowcs, &[addr(out.as_mut_ptr()), ptr(&*src), 8, 0]);
        assert_eq!((n, rd::<u64>(ptr(&*src))), (4, 0));
        assert_eq!(
            rd::<[u32; 5]>(addr(out.as_ptr())),
            [0x61, 0xe9, 0x20ac, 0x1f600, 0]
        );
        let ws = std::boxed::Box::new(addr(out.as_ptr()));
        let mut bytes = [0u8; 16];
        assert_eq!(
            t.x(
                imp_wcsnrtombs,
                &[addr(bytes.as_mut_ptr()), ptr(&*ws), 8, 5, 0]
            ),
            3
        );
        assert_eq!(rd::<u64>(ptr(&*ws)), addr(out.as_ptr()) + 8);
        let st = std::boxed::Box::new(0u64);
        let src = std::boxed::Box::new(p(&s) + 3);
        assert_eq!(
            t.x(
                imp_mbsnrtowcs,
                &[addr(out.as_mut_ptr()), ptr(&*src), 2, 8, ptr(&*st)]
            ),
            0
        );
        assert_eq!(
            t.x(
                imp_mbrtowc,
                &[addr(out.as_mut_ptr()), p(&s) + 5, 1, ptr(&*st)]
            ),
            1
        );
        assert_eq!(rd::<u32>(addr(out.as_ptr())), 0x20ac);
        assert_eq!(t.x(imp_mblen, &[p(&s) + 1, 2]), 2);
    }

    fn convert(
        to: &str,
        from: &str,
        input: &[u8],
        room: usize,
        ours: bool,
        t: &mut T,
    ) -> (usize, i32, Vec<u8>, usize) {
        let mut out = std::vec![0u8; room];
        let (mut i, mut il, mut o, mut ol) = (
            addr(input.as_ptr()),
            input.len(),
            addr(out.as_mut_ptr()),
            room,
        );
        let (to, from) = (cs(to), cs(from));
        let r = match ours {
            true => {
                let cd = t.x(imp_iconv_open, &[p(&to), p(&from)]);
                let r = t.x(imp_iconv, &[cd, ptr(&i), ptr(&il), ptr(&o), ptr(&ol)]) as usize;
                (i, il, ol) = (rd(ptr(&i)), rd(ptr(&il)), rd(ptr(&ol)));
                t.x(imp_iconv_close, &[cd]);
                (r, if r == usize::MAX { t.errno() } else { 0 })
            }
            false => unsafe {
                let cd = iconv_open(to.as_ptr().cast(), from.as_ptr().cast());
                let r = iconv(cd, &mut i, &mut il, &mut o, &mut ol);
                let e = if r == usize::MAX {
                    *__errno_location()
                } else {
                    0
                };
                iconv_close(cd);
                (r, e)
            },
        };
        let _ = i;
        out.truncate(room - ol);
        (r.0, r.1, out, il)
    }

    #[test]
    fn iconv_like_glibc() {
        let mut t = T::new();
        let encs = [
            "UTF-8", "UTF-16", "UTF-16LE", "UTF-16BE", "UCS-2", "UCS-2BE", "UTF-32", "UTF-32BE",
            "UCS-4", "UCS-4LE", "WCHAR_T", "ASCII",
        ];
        let text = "Aé€😀z";
        for from in encs {
            for to in encs
                .into_iter()
                .filter(|&to| (from, to) != ("WCHAR_T", "WCHAR_T"))
            {
                let (_, _, src, _) = convert(from, "UTF-8", text.as_bytes(), 64, false, &mut t);
                let n = src.len();
                let single_step = from == "WCHAR_T" && matches!(to, "UTF-16" | "UTF-32");
                for (room, cut) in [(64, n), (64, n - 1), (64, 1), (3, n), (0, n)]
                    .into_iter()
                    .filter(|&(_, c)| c == n || !single_step)
                {
                    let host = convert(to, from, &src[..cut], room, false, &mut t);
                    let ours = convert(to, from, &src[..cut], room, true, &mut t);
                    assert_eq!(ours, host, "{from} -> {to} room {room} cut {cut}");
                }
            }
        }
        for (to, from, input) in [
            ("UTF-16LE", "UTF-8", &b"\xf4\x90\x80\x80"[..]),
            ("UTF-32LE", "UTF-8", b"\xf4\x90\x80\x80"),
            ("UCS-4", "UTF-8", b"\xf4\x90\x80\x80"),
            ("WCHAR_T", "UTF-8", b"x\xf8\x88\x80\x80\x80"),
            ("UTF-8", "UCS-4", b"\0\x11\0\0"),
            ("UTF-16BE", "UCS-4", b"\0\x11\0\0"),
        ] {
            let host = convert(to, from, input, 64, false, &mut t);
            assert_eq!(
                convert(to, from, input, 64, true, &mut t),
                host,
                "{from} -> {to} {input:x?}"
            );
        }
        for bad in [&b"a\xffb"[..], b"\xed\xa0\x80", b"\xc3"] {
            assert_eq!(
                convert("UTF-16LE", "UTF-8", bad, 64, true, &mut t),
                convert("UTF-16LE", "UTF-8", bad, 64, false, &mut t)
            );
        }
        assert_eq!(
            convert("ASCII//IGNORE", "UTF-8", "aéb".as_bytes(), 64, true, &mut t),
            convert(
                "ASCII//IGNORE",
                "UTF-8",
                "aéb".as_bytes(),
                64,
                false,
                &mut t
            )
        );
        assert_eq!(
            convert(
                "ASCII//TRANSLIT",
                "UTF-8",
                "a😀".as_bytes(),
                64,
                true,
                &mut t
            )
            .2,
            b"a?"
        );
    }

    #[test]
    fn langinfo_like_glibc() {
        let mut t = T::new();
        let c = unsafe { newlocale(0x1fbf, c"C".as_ptr().cast(), 0) };
        let wide = |i: u32| matches!(i, 52..101 | 109 | 123..135 | 147..159);
        for (cat, n) in [(1u32, 6u32), (2, 159), (4, 46), (5, 5)] {
            for i in 0..n {
                let item = cat << 16 | i;
                let host = unsafe { nl_langinfo_l(item, c) };
                let ours = t.x(imp_nl_langinfo, &[item as u64]);
                match (host, cat, i) {
                    (_, 1, 5) | (_, 2, 110) | (_, 4, 45) | (_, 5, 4) => {
                        assert_eq!(cstr(ours), b"UTF-8")
                    }
                    (_, 2, 102) | (_, 4, 39 | 41) | (0..0x100000, _, _) => {
                        assert_eq!(ours, host, "word {cat}.{i}")
                    }
                    (_, 4, 42) => assert_eq!(rd::<[i32; 2]>(ours), rd::<[i32; 2]>(host)),
                    _ if cat == 2 && wide(i) => {
                        assert_eq!(wstr(ours), wstr(host), "wide {cat}.{i}")
                    }
                    _ => assert_eq!(cstr(ours), cstr(host), "string {cat}.{i}"),
                }
            }
        }
        assert_eq!(cstr(t.x(imp_nl_langinfo, &[14])), b"UTF-8");
        let lc = t.x(imp_localeconv, &[]);
        assert_eq!(cstr(rd(lc)), b".");
        assert_eq!(rd::<u8>(lc + 80), 255);
    }
}
