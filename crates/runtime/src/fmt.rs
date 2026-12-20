use crate::locale::{is_space, utf8_chars, utf8_encode};
use crate::num::{Float, Kind, decimal, parse_float, parse_int, split};
use crate::string::{errname, strerror_c};
use crate::*;
use alloc::vec::Vec;
use core::iter::repeat_n;
use core::mem::replace;

// printf's ll (and w64) is both l and L: a wide character or string, a long double
#[derive(Clone, Copy, PartialEq)]
enum Len {
    Char,
    Short,
    Int,
    Long,
    LongLong,
    Quad,
}

#[derive(Clone, Copy, Default)]
struct Spec {
    left: bool,
    plus: bool,
    space: bool,
    alt: bool,
    zero: bool,
    group: bool,
    i18n: bool,
    width: usize,
    prec: Option<usize>,
}

impl Spec {
    fn pad(&self, out: &mut Vec<u8>, prefix: &[u8], body: &[u8], zero: bool) {
        let fill = self.width.saturating_sub(prefix.len() + body.len());
        match (self.left, zero) {
            (true, _) => {
                out.extend_from_slice(prefix);
                out.extend_from_slice(body);
                out.extend(repeat_n(if zero { b'0' } else { b' ' }, fill));
            }
            (false, true) => {
                out.extend_from_slice(prefix);
                out.extend(repeat_n(b'0', fill));
                out.extend_from_slice(body);
            }
            (false, false) => {
                out.extend(repeat_n(b' ', fill));
                out.extend_from_slice(prefix);
                out.extend_from_slice(body);
            }
        }
    }

    fn sign(&self, neg: bool) -> &'static [u8] {
        match (neg, self.plus, self.space) {
            (true, ..) => b"-",
            (_, true, _) => b"+",
            (_, _, true) => b" ",
            _ => b"",
        }
    }
}

fn to_base(mut v: u64, base: u64, upper: bool) -> Vec<u8> {
    let set = if upper {
        b"0123456789ABCDEF"
    } else {
        b"0123456789abcdef"
    };
    let mut d = Vec::new();
    while v > 0 {
        d.push(set[(v % base) as usize]);
        v /= base;
    }
    d.reverse();
    d
}

// Rounds the exact digits to `keep` digits, half to even; p is the decimal point position.
fn round(d: &[u8], p: i32, keep: i32) -> (Vec<u8>, i32) {
    let k = match keep {
        ..0 => return (Vec::new(), p),
        k if k as usize >= d.len() => return (d.to_vec(), p),
        k => k as usize,
    };
    let up = match d[k] {
        b'6'.. => true,
        b'5' => d[k + 1..].iter().any(|&c| c != b'0') || (k > 0 && (d[k - 1] - b'0') % 2 == 1),
        _ => false,
    };
    let mut r = d[..k].to_vec();
    if !up {
        return (r, p);
    }
    match r.iter().rposition(|&c| c != b'9') {
        Some(i) => {
            r[i] += 1;
            r.truncate(i + 1);
            (r, p)
        }
        None => (Vec::from(*b"1"), p + 1),
    }
}

fn digit_at(d: &[u8], i: i32) -> u8 {
    match i {
        ..0 => b'0',
        i => d.get(i as usize).copied().unwrap_or(b'0'),
    }
}

fn fixed(d: &[u8], p: i32, prec: usize, alt: bool) -> Vec<u8> {
    let (d, p) = round(d, p, p + prec as i32);
    let mut s: Vec<u8> = match p {
        ..=0 => Vec::from(*b"0"),
        p => (0..p).map(|i| digit_at(&d, i)).collect(),
    };
    if prec > 0 || alt {
        s.push(b'.');
    }
    s.extend((p..p + prec as i32).map(|i| digit_at(&d, i)));
    s
}

fn sci(d: &[u8], p: i32, prec: usize, alt: bool, mark: u8) -> Vec<u8> {
    let (d, x) = match d.is_empty() {
        true => (Vec::new(), 0),
        false => {
            let (d, p) = round(d, p, prec as i32 + 1);
            (d, p - 1)
        }
    };
    let mut s = Vec::from([digit_at(&d, 0)]);
    if prec > 0 || alt {
        s.push(b'.');
    }
    s.extend((1..=prec as i32).map(|i| digit_at(&d, i)));
    s.push(mark);
    s.push(if x < 0 { b'-' } else { b'+' });
    s.extend(repeat_n(
        b'0',
        2usize.saturating_sub(to_base(x.unsigned_abs() as u64, 10, false).len()),
    ));
    s.extend(to_base(x.unsigned_abs() as u64, 10, false));
    s
}

fn strip_zeros(s: &mut Vec<u8>) {
    let end = s
        .iter()
        .position(|&c| c == b'e' || c == b'E')
        .unwrap_or(s.len());
    if !s[..end].contains(&b'.') {
        return;
    }
    let mut cut = end;
    while s[cut - 1] == b'0' {
        cut -= 1;
    }
    if s[cut - 1] == b'.' {
        cut -= 1;
    }
    s.drain(cut..end);
}

fn hex_float(m: u128, e: i32, f: Float, prec: Option<usize>, alt: bool, upper: bool) -> Vec<u8> {
    let (mant, emin) = match f {
        Float::F128 => (112, -16382),
        _ => (52, -1022),
    };
    let nd = mant / 4;
    let (mut lead, mut frac, x) = match m {
        0 => (0, 0, 0),
        m if m >> mant == 0 => (0, m, emin),
        m => (1, m & ((1 << mant) - 1), e + mant as i32),
    };
    let shown = prec.unwrap_or(nd);
    if shown < nd {
        let drop = 4 * (nd - shown) as u32;
        let (q, rem, half) = (frac >> drop, frac & ((1 << drop) - 1), 1u128 << (drop - 1));
        let odd = if shown == 0 {
            lead & 1 == 1
        } else {
            q & 1 == 1
        };
        frac = q + (rem > half || (rem == half && odd)) as u128;
        if frac >> (4 * shown) != 0 {
            (lead, frac) = (lead + 1, frac & ((1 << (4 * shown)) - 1));
        }
    }
    let set = if upper {
        b"0123456789ABCDEF"
    } else {
        b"0123456789abcdef"
    };
    let kept = shown.min(nd);
    let mut digits: Vec<u8> = (0..kept)
        .rev()
        .map(|i| set[(frac >> (4 * i) & 0xf) as usize])
        .collect();
    match prec {
        Some(p) => digits.resize(p, b'0'),
        None => {
            while digits.last() == Some(&b'0') {
                digits.pop();
            }
        }
    }
    let mut s = Vec::from([set[lead as usize]]);
    if !digits.is_empty() || alt {
        s.push(b'.');
    }
    s.extend(digits);
    s.push(if upper { b'P' } else { b'p' });
    s.push(if x < 0 { b'-' } else { b'+' });
    s.extend(match x {
        0 => Vec::from(*b"0"),
        x => to_base(x.unsigned_abs() as u64, 10, false),
    });
    s
}

fn float(out: &mut Vec<u8>, sp: &Spec, bits: u128, f: Float, conv: u8) {
    let (neg, kind) = split(bits, f);
    let upper = conv.is_ascii_uppercase();
    let sign = sp.sign(neg);
    let (m, e) = match kind {
        Kind::Nan | Kind::Inf => {
            let body: &[u8] = match (matches!(kind, Kind::Nan), upper) {
                (true, false) => b"nan",
                (true, true) => b"NAN",
                (false, false) => b"inf",
                (false, true) => b"INF",
            };
            return sp.pad(out, sign, body, false);
        }
        Kind::Num(m, e) => (m, e),
    };
    // Only the numbered pass left-justifies with '0' still set (from a negative width argument): glibc then pads %f, %e
    // and %g with zeros on the right and %a not at all.
    if conv | 0x20 == b'a' {
        let prefix: &[u8] = match (neg, sp.plus, sp.space, upper) {
            (true, .., false) => b"-0x",
            (true, .., true) => b"-0X",
            (_, true, _, false) => b"+0x",
            (_, true, _, true) => b"+0X",
            (_, _, true, false) => b" 0x",
            (_, _, true, true) => b" 0X",
            (.., false) => b"0x",
            (.., true) => b"0X",
        };
        let width = if sp.left && sp.zero { 0 } else { sp.width };
        return Spec { width, ..*sp }.pad(
            out,
            prefix,
            &hex_float(m, e, f, sp.prec, sp.alt, upper),
            sp.zero,
        );
    }
    let (d, p) = match m {
        0 => (Vec::new(), 1),
        m => decimal(m, e),
    };
    let prec = sp.prec.unwrap_or(6);
    let mark = if upper { b'E' } else { b'e' };
    let body = match conv | 0x20 {
        b'f' => fixed(&d, p, prec, sp.alt),
        b'e' => sci(&d, p, prec, sp.alt, mark),
        _ => {
            let prec = prec.max(1);
            let x = match d.is_empty() {
                true => 0,
                false => round(&d, p, prec as i32).1 - 1,
            };
            // glibc keeps the zero fraction width of the fixed form when rounding carries into an extra digit.
            let mut s = match (
                x < prec as i32 && x >= -4,
                x == prec as i32 && p - 1 == x - 1,
            ) {
                (true, _) => fixed(&d, p, (prec as i32 - 1 - x) as usize, sp.alt),
                (false, true) => sci(&d, p, 0, sp.alt, mark),
                (false, false) => sci(&d, p, prec - 1, sp.alt, mark),
            };
            if !sp.alt {
                strip_zeros(&mut s);
            }
            s
        }
    };
    sp.pad(out, sign, &body, sp.zero);
}

fn wide_utf8(out: &mut Vec<u8>, w: u32) -> Result<(), i32> {
    let mut b = [0; 6];
    let n = utf8_encode(w, &mut b).ok_or(EILSEQ)?;
    out.extend_from_slice(&b[..n]);
    Ok(())
}

// How a va_list argument is read
#[derive(Clone, Copy)]
enum Class {
    Int,
    F64,
    F128,
}

// A conversion as glibc's __parse_one_specmb reads it, with the indexes of the arguments it uses.
struct Conv {
    start: usize,
    end: usize,
    sp: Spec,
    width: Option<usize>,
    prec: Option<usize>,
    data: Option<(usize, Class)>,
    len: Len,
    // the modifier was a single 'h'
    half: bool,
    conv: Option<u8>,
    numbered: bool,
    // a number above INT_MAX before any `N$`, which the sequential pass rejects
    overflow: bool,
    // a %w width other than 8, 16, 32 or 64
    bad: bool,
}

// glibc's read_int: None above INT_MAX
fn number(f: &[u8], i: &mut usize) -> Option<usize> {
    let mut n = Some(0usize);
    while let Some(d @ b'0'..=b'9') = f.get(*i) {
        n = n.and_then(|n| n.checked_mul(10)?.checked_add((d - b'0') as usize));
        n = n.filter(|&n| n <= i32::MAX as usize);
        *i += 1;
    }
    n
}

// `N$` names argument N; a number too large for one drops its `$`.
fn dollar(f: &[u8], i: &mut usize, refs: &mut usize) -> (Option<usize>, bool) {
    let at = *i;
    match (number(f, i), f.get(*i)) {
        (Some(n @ 1..), Some(b'$')) => {
            *i += 1;
            *refs = (*refs).max(n);
            (Some(n - 1), false)
        }
        (None, Some(b'$')) => {
            *i += 1;
            (None, true)
        }
        (n, _) => {
            let overflow = n.is_none();
            *i = at;
            (None, overflow)
        }
    }
}

// Unnumbered arguments are taken in order: a `*` width, a `.*` precision, then the value.
fn parse(f: &[u8], start: usize, next: &mut usize, refs: &mut usize) -> Conv {
    let mut i = start + 1;
    let (data, mut overflow) = dollar(f, &mut i, refs);
    let mut sp = Spec::default();
    loop {
        match f.get(i) {
            Some(b'-') => sp.left = true,
            Some(b'+') => sp.plus = true,
            Some(b' ') => sp.space = true,
            Some(b'#') => sp.alt = true,
            Some(b'0') => sp.zero = true,
            Some(b'\'') => sp.group = true,
            Some(b'I') => sp.i18n = true,
            _ => break,
        }
        i += 1;
    }
    sp.zero &= !sp.left;
    let mut numbered = data.is_some();
    let mut count = |n: Option<usize>, numbered: bool| {
        overflow |= n.is_none() && !numbered;
        n
    };
    let mut take = |i: &mut usize, next: &mut usize, numbered: &mut bool| {
        *i += 1;
        let (k, _) = dollar(f, i, refs);
        *numbered |= k.is_some();
        k.unwrap_or_else(|| replace(next, *next + 1))
    };
    let width = match f.get(i) {
        Some(b'*') => Some(take(&mut i, next, &mut numbered)),
        _ => {
            sp.width = count(number(f, &mut i), numbered).unwrap_or(0);
            None
        }
    };
    let prec = match (f.get(i), f.get(i + 1)) {
        (Some(b'.'), Some(b'*')) => {
            i += 1;
            Some(take(&mut i, next, &mut numbered))
        }
        (Some(b'.'), _) => {
            i += 1;
            sp.prec = count(number(f, &mut i), numbered);
            None
        }
        _ => None,
    };
    let (half, mut bad) = (
        f.get(i) == Some(&b'h') && f.get(i + 1) != Some(&b'h'),
        false,
    );
    let (len, n) = match (f.get(i), f.get(i + 1)) {
        (Some(b'h'), Some(b'h')) => (Len::Char, 2),
        (Some(b'h'), _) => (Len::Short, 1),
        (Some(b'l'), Some(b'l')) => (Len::LongLong, 2),
        (Some(b'l' | b'j' | b'z' | b'Z' | b't'), _) => (Len::Long, 1),
        (Some(b'L' | b'q'), _) => (Len::Quad, 1),
        // C23 exact and fast widths; the fast types wider than a byte are 64-bit on AArch64
        (Some(b'w'), fast) => {
            let mut k = i + 1 + (fast == Some(&b'f')) as usize;
            let bits = match f.get(k) {
                Some(b'0'..=b'9') => number(f, &mut k),
                _ => Some(0),
            };
            let len = match (fast == Some(&b'f'), bits) {
                (_, Some(8)) => Len::Char,
                (false, Some(16)) => Len::Short,
                (false, Some(32)) => Len::Int,
                (_, Some(16 | 32 | 64)) => Len::LongLong,
                _ => {
                    bad = true;
                    Len::Int
                }
            };
            (len, k - i)
        }
        _ => (Len::Int, 0),
    };
    let conv = f.get(i + n).copied();
    let class = match (conv, len) {
        (Some(c), Len::LongLong | Len::Quad) if b"fFeEgGaA".contains(&c) => Some(Class::F128),
        (Some(c), _) if b"fFeEgGaA".contains(&c) => Some(Class::F64),
        (Some(c), _) if b"diouxXbBcCsSpn".contains(&c) => Some(Class::Int),
        _ => None,
    };
    Conv {
        start,
        end: i + n + conv.is_some() as usize,
        sp,
        width,
        prec,
        data: class.map(|cl| (data.unwrap_or_else(|| replace(next, *next + 1)), cl)),
        len,
        half,
        conv,
        numbered,
        overflow,
        bad,
    }
}

// glibc prints an unknown conversion back in a canonical form.
fn unknown(out: &mut Vec<u8>, sp: &Spec, conv: Option<u8>) {
    out.push(b'%');
    let flags = [
        (sp.alt, b'#'),
        (sp.group, b'\''),
        (sp.plus, b'+'),
        (sp.space && !sp.plus, b' '),
        (sp.left, b'-'),
        (sp.zero, b'0'),
        (sp.i18n, b'I'),
    ];
    out.extend(flags.iter().filter(|f| f.0).map(|f| f.1));
    if sp.width != 0 {
        out.extend(alloc::format!("{}", sp.width).bytes());
    }
    if let Some(p) = sp.prec {
        out.extend(alloc::format!(".{p}").bytes());
    }
    out.extend(conv);
}

fn read(ap: &mut VaList, cl: Class) -> u128 {
    match cl {
        Class::Int => ap.int().into(),
        Class::F64 => ap.f64().to_bits().into(),
        Class::F128 => ap.f128(),
    }
}

// The numbered pass reads every argument once, in order, by the type its last use gives it.
fn numbered(convs: &[Conv], mut ap: VaList, n: usize) -> Result<Vec<u128>, i32> {
    let mut classes = Vec::new();
    classes.try_reserve_exact(n).map_err(|_| ENOMEM)?;
    classes.resize(n, Class::Int);
    for cv in convs {
        for k in [cv.width, cv.prec].into_iter().flatten() {
            classes[k] = Class::Int;
        }
        if let Some((k, cl)) = cv.data {
            classes[k] = cl;
        }
    }
    let mut args = Vec::new();
    args.try_reserve_exact(n).map_err(|_| ENOMEM)?;
    args.extend(classes.into_iter().map(|cl| read(&mut ap, cl)));
    Ok(args)
}

#[cfg(target_family = "wasm")]
pub fn format(c: &Ctx, fmt: u64, ap: &mut VaList) -> Result<Vec<u8>, i32> {
    let mut out = Vec::new();
    format_into(c, fmt, ap, &mut out).map(|()| out)
}

// glibc reads arguments in order, each by its conversion's type, until a conversion numbers one or is one this
// sequential pass does not handle. Its numbered pass then rereads the whole format and every argument from the start
// and prints from that conversion on, where a format ending inside a conversion is printed back instead of failing
// with EINVAL and a negative width argument keeps the '0' flag. The output up to an error stays in out, as glibc's
// buffers keep it.
fn format_into(c: &Ctx, fmt: u64, ap: &mut VaList, out: &mut Vec<u8>) -> Result<(), i32> {
    let f = cstr(fmt);
    let (mut next, mut refs, mut i) = (0, 0, 0);
    let mut convs = Vec::new();
    while let Some(k) = f[i..].iter().position(|&b| b == b'%') {
        let cv = parse(f, i + k, &mut next, &mut refs);
        i = cv.end;
        convs.push(cv);
    }
    let (first, mut args) = (*ap, None);
    let mut at = 0;
    for (n, cv) in convs.iter().enumerate() {
        out.extend_from_slice(&f[at..cv.start]);
        at = cv.end;
        // after a single 'h' the sequential pass handles only the integer conversions
        let handled = match (cv.conv, cv.half) {
            (None, _) => true,
            (Some(c), true) => b"diouxXnbB%".contains(&c),
            (Some(c), false) => cv.data.is_some() || matches!(c, b'%' | b'm'),
        };
        if args.is_none() {
            if cv.overflow {
                return Err(EOVERFLOW);
            }
            if cv.numbered || !handled {
                if convs[n..].iter().any(|cv| cv.bad) {
                    return Err(EINVAL);
                }
                args = Some(numbered(&convs, first, next.max(refs))?);
            }
        }
        if cv.bad {
            return Err(EINVAL);
        }
        let positional = args.is_some();
        let mut get = |k: usize, cl: Class| match &args {
            Some(a) => a[k],
            None => read(ap, cl),
        };
        let mut sp = cv.sp;
        if let Some(k) = cv.width {
            let w = get(k, Class::Int) as i32;
            if w == i32::MIN {
                return Err(EOVERFLOW);
            }
            sp.left |= w < 0;
            sp.zero &= positional || w >= 0;
            sp.width = w.unsigned_abs() as usize;
        }
        if let Some(k) = cv.prec {
            sp.prec = usize::try_from(get(k, Class::Int) as i32).ok();
        }
        let v = cv.data.map_or(0, |(k, cl)| get(k, cl));
        // l, ll and the size modifiers make c and s wide, and the sequential pass's L and q do too
        let wide = match cv.len {
            Len::Long | Len::LongLong => true,
            Len::Quad => !positional,
            _ => false,
        };
        match cv.conv {
            Some(b'd' | b'i') => {
                let v = match cv.len {
                    Len::Char => v as i8 as i64,
                    Len::Short => v as i16 as i64,
                    Len::Int => v as i32 as i64,
                    Len::Long | Len::LongLong | Len::Quad => v as i64,
                };
                integer(out, &sp, v.unsigned_abs(), v < 0, 10, b"", false);
            }
            Some(conv @ (b'u' | b'o' | b'x' | b'X' | b'b' | b'B')) => {
                let v = match cv.len {
                    Len::Char => v as u8 as u64,
                    Len::Short => v as u16 as u64,
                    Len::Int => v as u32 as u64,
                    Len::Long | Len::LongLong | Len::Quad => v as u64,
                };
                let (base, prefix): (u64, &[u8]) = match conv {
                    b'o' => (8, b""),
                    b'x' => (16, b"0x"),
                    b'X' => (16, b"0X"),
                    b'b' => (2, b"0b"),
                    b'B' => (2, b"0B"),
                    _ => (10, b""),
                };
                let prefix = if sp.alt && v != 0 { prefix } else { b"" };
                let sp = Spec {
                    plus: false,
                    space: false,
                    ..sp
                };
                integer(out, &sp, v, false, base, prefix, conv == b'X');
            }
            Some(b'p') => match v as u64 {
                0 => sp.pad(out, b"", b"(nil)", false),
                v => integer(out, &Spec { alt: false, ..sp }, v, false, 16, b"0x", false),
            },
            Some(conv @ (b'c' | b'C')) => {
                let mut body = Vec::new();
                match wide || conv == b'C' {
                    true => wide_utf8(&mut body, v as u32)?,
                    false => body.push(v as u8),
                }
                sp.pad(out, b"", &body, false);
            }
            Some(conv @ (b's' | b'S')) => string(out, &sp, v as u64, wide || conv == b'S')?,
            // %#m names the error, or prints its number where it has no name
            Some(b'm') => {
                let e = unsafe { (*thread(c)).errno };
                match (sp.alt, errname(e)) {
                    (true, Some(a)) => string(out, &sp, a, false)?,
                    (true, None) => {
                        integer(out, &sp, e.unsigned_abs().into(), e < 0, 10, b"", false)
                    }
                    (false, _) => string(out, &sp, strerror_c(c, e), false)?,
                }
            }
            Some(b'n') => {
                let a = v as u64;
                match cv.len {
                    Len::Char => wr(a, out.len() as u8),
                    Len::Short => wr(a, out.len() as u16),
                    Len::Int => wr(a, out.len() as u32),
                    Len::Long | Len::LongLong | Len::Quad => wr(a, out.len() as u64),
                }
            }
            Some(conv @ (b'f' | b'F' | b'e' | b'E' | b'g' | b'G' | b'a' | b'A')) => match cv.data {
                Some((_, Class::F128)) => float(out, &sp, v, Float::F128, conv),
                _ => float(out, &sp, (v as u64).into(), Float::F64, conv),
            },
            Some(b'%') => out.push(b'%'),
            Some(_) => unknown(out, &sp, cv.conv),
            None if positional => unknown(out, &sp, None),
            None => return Err(EINVAL),
        }
    }
    out.extend_from_slice(&f[at..]);
    match out.len() > i32::MAX as usize {
        true => Err(EOVERFLOW),
        false => Ok(()),
    }
}

fn string(out: &mut Vec<u8>, sp: &Spec, a: u64, wide: bool) -> Result<(), i32> {
    let limit = sp.prec.unwrap_or(usize::MAX);
    let body = match (a, wide) {
        (0, _) if limit >= 6 => Vec::from(&b"(null)"[..]),
        (0, _) => Vec::new(),
        (a, false) => slice::<u8>(a, nlen::<u8>(a, limit)).to_vec(),
        // a precision stops the reading too, so the string needs no end past it
        (a, true) => {
            let (mut s, mut k) = (Vec::new(), a);
            while s.len() < limit {
                let mut b = Vec::new();
                match rd::<u32>(k) {
                    0 => break,
                    w => wide_utf8(&mut b, w)?,
                }
                if s.len() + b.len() > limit {
                    break;
                }
                s.extend(b);
                k += 4;
            }
            s
        }
    };
    sp.pad(out, b"", &body, false);
    Ok(())
}

fn integer(out: &mut Vec<u8>, sp: &Spec, v: u64, neg: bool, base: u64, prefix: &[u8], upper: bool) {
    let mut body = match (v, sp.prec) {
        (0, Some(0)) => Vec::new(),
        (v, _) => to_base(v, base, upper),
    };
    if body.is_empty() && v == 0 && sp.prec != Some(0) {
        body.push(b'0');
    }
    let prec = sp.prec.unwrap_or(0);
    if body.len() < prec {
        body.splice(0..0, repeat_n(b'0', prec - body.len()));
    }
    if base == 8 && sp.alt && body.first() != Some(&b'0') {
        body.insert(0, b'0');
    }
    let mut pre = Vec::from(sp.sign(neg));
    pre.extend_from_slice(prefix);
    sp.pad(out, &pre, &body, sp.zero && !sp.left && sp.prec.is_none());
}

// sscanf over a byte string; returns assignments, or -1 on input failure before the first one, and the bytes consumed.
pub fn scan(input: &[u8], fmt: u64, ap: &mut VaList, c23: bool) -> (i32, usize) {
    let f = cstr(fmt);
    let (mut i, mut pos, mut count) = (0, 0, 0);
    let fail = |count: i32| if count == 0 { -1 } else { count };
    let skip = |pos: &mut usize| {
        while *pos < input.len() && is_space(input[*pos]) {
            *pos += 1;
        }
    };
    while i < f.len() {
        let ch = f[i];
        i += 1;
        if is_space(ch) {
            skip(&mut pos);
            continue;
        }
        if ch != b'%' || f.get(i) == Some(&b'%') {
            if ch == b'%' {
                i += 1;
                skip(&mut pos);
            }
            match input.get(pos) {
                None => return (fail(count), pos),
                Some(&b) if b == ch => pos += 1,
                Some(_) => return (count, pos),
            }
            continue;
        }
        let store = f.get(i) != Some(&b'*');
        if !store {
            i += 1;
        }
        let mut width = 0usize;
        while let Some(d @ b'0'..=b'9') = f.get(i) {
            width = width.saturating_mul(10).saturating_add((d - b'0') as usize);
            i += 1;
        }
        let mut len = Len::Int;
        loop {
            len = match (f.get(i), len) {
                (Some(b'h'), Len::Short) => Len::Char,
                (Some(b'h'), _) => Len::Short,
                (Some(b'l'), Len::Long) => Len::Quad,
                (Some(b'l' | b'j' | b'z' | b't'), _) => Len::Long,
                (Some(b'L' | b'q'), _) => Len::Quad,
                _ => break,
            };
            i += 1;
        }
        let Some(&conv) = f.get(i) else {
            return (fail(count), pos);
        };
        i += 1;
        if conv == b'n' {
            if store {
                put_int(ap.int(), len, pos as u64);
            }
            continue;
        }
        if !matches!(conv, b'c' | b'[') {
            skip(&mut pos);
        }
        if pos >= input.len() {
            return (fail(count), pos);
        }
        let limit = if width == 0 { usize::MAX } else { width };
        let at = |k: usize| {
            if k < limit {
                input.get(pos + k).copied().unwrap_or(0) as u32
            } else {
                0
            }
        };
        match conv {
            b'd' | b'i' | b'u' | b'o' | b'x' | b'X' | b'p' | b'b' => {
                let base = match conv {
                    b'd' | b'u' => 10,
                    b'i' => 0,
                    b'o' => 8,
                    b'b' => 2,
                    _ => 16,
                };
                let Ok(p) = parse_int(at, base, c23) else {
                    return (count, pos);
                };
                if p.len == 0 {
                    return (count, pos);
                }
                pos += p.len;
                if store {
                    let v = match conv {
                        b'd' | b'i' => p.signed().unwrap_or_else(|v| v) as u64,
                        _ => p.unsigned().unwrap_or_else(|v| v),
                    };
                    put_int(ap.int(), if conv == b'p' { Len::Long } else { len }, v);
                }
            }
            b'f' | b'F' | b'e' | b'E' | b'g' | b'G' | b'a' | b'A' => {
                let fl = match len {
                    Len::Long => Float::F64,
                    Len::Quad => Float::F128,
                    _ => Float::F32,
                };
                let (bits, n, _) = parse_float(at, fl);
                if n == 0 {
                    return (count, pos);
                }
                pos += n;
                if store {
                    match fl {
                        Float::F32 => wr(ap.int(), bits as u32),
                        Float::F64 => wr(ap.int(), bits as u64),
                        Float::F128 => wr(ap.int(), bits),
                    }
                }
            }
            b's' | b'c' | b'[' => {
                let set = match conv {
                    b'[' => {
                        let negate = f.get(i) == Some(&b'^');
                        i += negate as usize;
                        let mut set = [negate; 256];
                        let begin = i;
                        while let Some(&b) = f.get(i) {
                            if b == b']' && i > begin {
                                break;
                            }
                            match (f.get(i + 1), f.get(i + 2)) {
                                (Some(b'-'), Some(&hi)) if hi != b']' => {
                                    (b..=hi).for_each(|x| set[x as usize] = !negate);
                                    i += 2;
                                }
                                _ => set[b as usize] = !negate,
                            }
                            i += 1;
                        }
                        i += 1;
                        set
                    }
                    b's' => core::array::from_fn(|b| !is_space(b as u8)),
                    _ => [true; 256],
                };
                let limit = if conv == b'c' && width == 0 { 1 } else { limit };
                let n = input[pos..]
                    .iter()
                    .take(limit)
                    .take_while(|&&b| set[b as usize])
                    .count();
                if n == 0 || (conv == b'c' && n < limit) {
                    return (if conv == b'c' { fail(count) } else { count }, pos);
                }
                let text = &input[pos..pos + n];
                pos += n;
                if store {
                    let dst = ap.int();
                    let nul = conv != b'c';
                    match len {
                        Len::Long => {
                            let w: Vec<u32> = utf8_chars(text).chain(nul.then_some(0)).collect();
                            slice_mut(dst, w.len()).copy_from_slice(&w);
                        }
                        _ => {
                            slice_mut(dst, n).copy_from_slice(text);
                            if nul {
                                wr(dst + n as u64, 0u8);
                            }
                        }
                    }
                }
            }
            _ => return (count, pos),
        }
        count += store as i32;
    }
    (count, pos)
}

fn put_int(a: u64, len: Len, v: u64) {
    match len {
        Len::Char => wr(a, v as u8),
        Len::Short => wr(a, v as u16),
        Len::Int => wr(a, v as u32),
        Len::Long | Len::LongLong | Len::Quad => wr(a, v),
    }
}

fn print(c: &Ctx, fmt: u64, mut ap: VaList, sink: impl FnOnce(&[u8]) -> Result<(), i32>) -> i32 {
    let mut out = Vec::new();
    let r = format_into(c, fmt, &mut ap, &mut out);
    or(c, sink(&out).and(r).map(|()| out.len() as i32), -1)
}

fn to_buf(buf: u64, n: usize) -> impl FnOnce(&[u8]) -> Result<(), i32> {
    move |s| {
        if n > 0 {
            let k = s.len().min(n - 1);
            put_str(buf, &s[..k]);
        }
        Ok(())
    }
}

imports! {
    fn imp_printf[c](fmt: u64) -> i32 {
        print(c, fmt, VaList::new(c, 1, 0), |s| fs::print(fs::stdout(), s))
    }

    fn imp_fprintf[c](f: u64, fmt: u64) -> i32 {
        print(c, fmt, VaList::new(c, 2, 0), |s| fs::print(f, s))
    }

    fn imp_vfprintf[c](f: u64, fmt: u64, ap: u64) -> i32 {
        print(c, fmt, rd(ap), |s| fs::print(f, s))
    }

    fn imp_sprintf[c](buf: u64, fmt: u64) -> i32 {
        print(c, fmt, VaList::new(c, 2, 0), to_buf(buf, usize::MAX))
    }

    fn imp_snprintf[c](buf: u64, n: usize, fmt: u64) -> i32 {
        print(c, fmt, VaList::new(c, 3, 0), to_buf(buf, n))
    }

    fn imp_vsnprintf[c](buf: u64, n: usize, fmt: u64, ap: u64) -> i32 {
        print(c, fmt, rd(ap), to_buf(buf, n))
    }

    fn imp___isoc99_sscanf[c](s: u64, fmt: u64) -> i32 {
        scan(cstr(s), fmt, &mut VaList::new(c, 2, 0), false).0
    }

    fn imp___isoc23_sscanf[c](s: u64, fmt: u64) -> i32 {
        scan(cstr(s), fmt, &mut VaList::new(c, 2, 0), true).0
    }

    fn imp___isoc23_vsscanf(s: u64, fmt: u64, ap: u64) -> i32 {
        scan(cstr(s), fmt, &mut rd(ap), true).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::string::String;
    use std::vec;

    unsafe extern "C" {
        fn snprintf(buf: *mut u8, n: usize, fmt: *const u8, ...) -> i32;
        fn sscanf(s: *const u8, fmt: *const u8, ...) -> i32;
        fn strfromf128();
        fn __errno_location() -> *mut i32;
    }

    fn ours(t: &mut T, fmt: &str, ints: &[u64], fps: &[u128]) -> (i32, String) {
        let f = cs(fmt);
        let mut buf = vec![0u8; 600];
        let mut x = vec![addr(buf.as_mut_ptr()), 600, p(&f)];
        x.extend_from_slice(ints);
        let stack: std::vec::Vec<u64> = x.split_off(x.len().min(8));
        let n = t.run(imp_snprintf, &x, fps, &stack).x[0] as i32;
        (
            n,
            String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned(),
        )
    }

    fn host1<A>(fmt: &str, a: A) -> (i32, String) {
        let (f, mut buf) = (cs(fmt), vec![0u8; 600]);
        let n = unsafe { snprintf(buf.as_mut_ptr(), 600, f.as_ptr().cast(), a) };
        (
            n,
            String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned(),
        )
    }

    fn spec(r: &mut Rng, convs: &[&str], lens: &[&str]) -> String {
        let pick = |r: &mut Rng, s: &[&str]| String::from(s[(r.next() % s.len() as u64) as usize]);
        let flags: String = (0..r.next() % 4)
            .map(|_| pick(r, &["-", "+", " ", "#", "0"]))
            .collect();
        let width = pick(r, &["", "1", "5", "12", "25"]);
        let prec = pick(
            r,
            &["", ".", ".0", ".1", ".3", ".6", ".12", ".17", ".25", ".60"],
        );
        std::format!("[%{flags}{width}{prec}{}{}]", pick(r, lens), pick(r, convs))
    }

    #[test]
    fn integers_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(31));
        for _ in 0..30000 {
            let f = spec(
                &mut r,
                &["d", "i", "u", "o", "x", "X"],
                &["hh", "h", "", "l", "ll", "z", "j", "t"],
            );
            let v = match r.next() % 3 {
                0 => r.next(),
                1 => r.next() % 300,
                _ => (r.next() % 3).wrapping_sub(1),
            };
            assert_eq!(ours(&mut t, &f, &[v], &[]), host1(&f, v), "{f} {v:#x}");
        }
        for v in [0u64, 1, 255] {
            assert_eq!(
                ours(&mut t, "%p|%-8p|%c", &[v, v, 65], &[]).1,
                std::format!("{}|{}|A", host1("%p", v).1, host1("%-8p", v).1)
            );
        }
    }

    #[test]
    fn floats_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(37));
        let specials = [
            0.0,
            -0.0,
            0.5,
            1.5,
            2.5,
            0.125,
            1e-5,
            9.9999995,
            999999.5,
            1e300,
            5e-324,
            2.2250738585072014e-308,
            f64::MAX,
            f64::INFINITY,
            f64::NAN,
            -f64::NAN,
            0.1,
            123456789.0,
        ];
        for i in 0..40000 {
            let f = spec(&mut r, &["f", "F", "e", "E", "g", "G", "a", "A"], &[""]);
            let v = match i % 3 {
                0 => f64::from_bits(r.next()),
                1 => specials[(r.next() % specials.len() as u64) as usize],
                _ => {
                    (r.next() % 2_000_000) as f64
                        / [1.0, 8.0, 100.0, 1024.0][(r.next() % 4) as usize]
                }
            };
            assert_eq!(
                ours(&mut t, &f, &[], &[v.to_bits() as u128]),
                host1(&f, v),
                "{f} {v:e}"
            );
        }
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn long_double_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(41));
        for i in 0..20000 {
            let q = match i % 2 {
                0 => (r.next() as u128) << 64 | r.next() as u128,
                _ => ((16383 + r.next() % 200 - 100) as u128) << 112 | (r.next() as u128) << 48,
            };
            let conv = ["f", "e", "g", "a", "E", "G", "A"][(r.next() % 7) as usize];
            let prec = (r.next() % 40) as usize;
            let mut buf = vec![0u8; 6000];
            let hf = cs(&std::format!("%.{prec}{conv}"));
            let n: i32;
            unsafe {
                core::arch::asm!("call {f}", f = in(reg) strfromf128 as *const () as usize, in("rdi") buf.as_mut_ptr(), in("rsi") 6000usize,
                    in("rdx") hf.as_ptr(), in("xmm0") core::mem::transmute::<u128, core::arch::x86_64::__m128>(q), lateout("eax") n, clobber_abi("C"));
            }
            let host = (
                n,
                String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned(),
            );
            let f = cs(&std::format!("%.{prec}L{conv}"));
            let mut ob = vec![0u8; 6000];
            let got = t
                .run(
                    imp_snprintf,
                    &[addr(ob.as_mut_ptr()), 6000, p(&f)],
                    &[q],
                    &[],
                )
                .x[0] as i32;
            assert_eq!(
                (
                    got,
                    String::from_utf8_lossy(cstr(addr(ob.as_ptr()))).into_owned()
                ),
                host,
                "%.{prec}L{conv} {q:032x}"
            );
        }
    }

    #[test]
    fn strings_and_varargs() {
        let mut t = T::new();
        let (s, w) = (cs("hello"), [0x68u32, 0xe9, 0x20ac, 0]);
        assert_eq!(
            ours(
                &mut t,
                "%s|%.3s|%-7s|%7.2s|%%|%s|%.3s",
                &[p(&s), p(&s), p(&s), p(&s), 0, 0],
                &[]
            )
            .1,
            "hello|hel|hello  |     he|%|(null)|"
        );
        assert_eq!(
            ours(
                &mut t,
                "%ls|%.3ls|%lc",
                &[addr(w.as_ptr()), addr(w.as_ptr()), 0x20ac],
                &[]
            )
            .1,
            "hé€|hé|€"
        );
        // a precision stops reading, ll is wide, and L is wide only before the numbered pass
        let cut = [0x61u32, 0xd800];
        for (f, want) in [
            ("%.1ls|%lls|%Ls", "a|hé€|hé€"),
            ("%y %Ls", "%y a"),
            ("%.2ls", ""),
        ] {
            let r = ours(
                &mut t,
                f,
                &[addr(cut.as_ptr()), addr(w.as_ptr()), addr(w.as_ptr())],
                &[],
            );
            assert_eq!(r.1, want, "{f}");
        }
        assert_eq!(
            ours(
                &mut t,
                "%*.*f|%-*d|%y",
                &[8, 2, -5i64 as u64, 42],
                &[1.25f64.to_bits() as u128]
            )
            .1,
            "    1.25|42   |%y"
        );
        let ten: std::vec::Vec<u64> = (1..=10).collect();
        assert_eq!(
            ours(&mut t, "%d %d %d %d %d %d %d %d %d %d", &ten, &[]).1,
            "1 2 3 4 5 6 7 8 9 10"
        );
        let fps: std::vec::Vec<u128> = (1..=10).map(|i| (i as f64).to_bits() as u128).collect();
        t.c.v[..8].copy_from_slice(&fps[..8]);
        let f = cs("%g %g %g %g %g %g %g %g %g %g %d");
        let mut buf = [0u8; 64];
        t.run(
            imp_snprintf,
            &[addr(buf.as_mut_ptr()), 64, p(&f), 77],
            &fps[..8],
            &[9f64.to_bits(), 10f64.to_bits()],
        );
        assert_eq!(cstr(addr(buf.as_ptr())), b"1 2 3 4 5 6 7 8 9 10 77");
        for e in -2..137 {
            let (f, mut buf) = ("[%m|%#m|%#5m|%#-8.3m|%+#m|%#lm]", vec![0u8; 600]);
            unsafe { *__errno_location() = e };
            let n = unsafe { snprintf(buf.as_mut_ptr(), 600, cs(f).as_ptr().cast()) };
            unsafe { (*thread(&t.c)).errno = e };
            let host = (
                n,
                String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned(),
            );
            assert_eq!(ours(&mut t, f, &[], &[]), host);
        }
        let n = std::boxed::Box::new(0i32);
        ours(&mut t, "abc%n", &[ptr(&*n)], &[]);
        assert_eq!(rd::<i32>(ptr(&*n)), 3);
        let mut small = [0u8; 4];
        let r = t
            .run(
                imp_snprintf,
                &[addr(small.as_mut_ptr()), 4, p(&cs("%d")), 123456],
                &[],
                &[],
            )
            .x[0];
        assert_eq!((r, &small), (6, b"123\0"));
        let (mut r, w) = std::io::pipe().unwrap();
        let fd = std::os::fd::IntoRawFd::into_raw_fd(w);
        let f = t.x(crate::fs::imp_fdopen, &[fd as u64, p(&cs("w"))]);
        t.run(imp_fprintf, &[f, p(&cs("x=%d\n")), 5], &[], &[]);
        assert_eq!(t.x(crate::fs::imp_fclose, &[f]), 0);
        let mut out = vec![];
        std::io::Read::read_to_end(&mut r, &mut out).unwrap();
        assert_eq!(out, b"x=5\n");
    }

    #[test]
    fn positional_like_glibc() {
        let mut t = T::new();
        for f in [
            "%1$d %2$d",
            "%2$d %1$d",
            "%d %2$d",
            "%2$d %d",
            "%3$d",
            "%01$d",
            "%1$-5d",
            "%1$*2$d",
            "%2$*1$d",
            "%1$.*2$f",
            "%*1$d",
            "%1$*d",
            "%1$d %y",
            "%1$d %m",
            "%1$d %%",
            "%1$5%",
            "%5%",
            "%1$d %",
            "%1$d %-0*y",
            "%1$d %.*y",
            "%2$hhd %4$-+ #05.3y",
            "%y %5",
            "%1$",
            "%0*y",
            "%'Iy",
            "%-+ #05.3y",
            "%-5.3hhy",
            "%*y",
            "%hhhd",
            "%lhd",
            "abc%*",
            "abc%",
            "%3$0*1$f",
            "%3$0*1$a",
            "%3$+0*1$.0e",
            "%3$0*1$g",
            "%0*f",
            "%2$0*1$c",
            "%2$0*1$x",
            "%0*3$f",
            "%d %1$f",
            "%f %1$d",
            "%2147483648d",
            "%y %2147483648d|",
            "%99999999999$d",
            "%y %99999999999$d",
            "%.2147483648d",
            "%y %.2147483648d",
            "%w32d",
            "%w8d %w16x",
            "%w7d",
            "%1$w32d %y %w9d",
            "a%w16d%%%2$y",
        ] {
            let (cf, mut buf) = (cs(f), vec![0u8; 600]);
            let host =
                unsafe { snprintf(buf.as_mut_ptr(), 600, cf.as_ptr().cast(), -12, 7, 1.5f64, 9) };
            let e = unsafe { *__errno_location() };
            let host = (
                host,
                String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned(),
            );
            assert_eq!(
                ours(
                    &mut t,
                    f,
                    &[-12i64 as u64, 7, 9],
                    &[1.5f64.to_bits() as u128]
                ),
                host,
                "{f}"
            );
            if host.0 < 0 {
                assert_eq!(t.errno(), e, "{f}");
            }
        }
    }

    #[test]
    fn vsnprintf_reads_guest_va_list() {
        let mut t = T::new();
        let ok = cs("ok");
        let gr = [7u64, p(&ok), 0, 0, 0, 0, 0, 0];
        let vr = [2.5f64.to_bits() as u128, 0, 0, 0, 0, 0, 0, 0];
        let stack = [9u64];
        let va = VaList {
            stack: addr(stack.as_ptr()),
            gr_top: addr(gr.as_ptr()) + 64,
            vr_top: addr(vr.as_ptr()) + 128,
            gr_offs: -64,
            vr_offs: -128,
        };
        let mut buf = [0u8; 64];
        let fmt = cs("%d %s %d %d %d %d %d %d %d %.1f");
        t.x(
            imp_vsnprintf,
            &[addr(buf.as_mut_ptr()), 64, p(&fmt), ptr(&va)],
        );
        assert_eq!(cstr(addr(buf.as_ptr())), b"7 ok 0 0 0 0 0 0 9 2.5");
    }

    #[test]
    fn scanf_like_glibc() {
        let mut t = T::new();
        let cases: [(&str, &str); 12] = [
            ("  42 abc", "%d %s"),
            ("-0x1fz", "%x%c"),
            ("077 9", "%i %i"),
            ("1.5e3 x", "%lf %c"),
            ("abc", "%d"),
            ("", "%d"),
            ("12:34", "%d:%d"),
            ("hello world", "%5s%s"),
            ("abc]def", "%[a-c]%[^e]"),
            ("3.25", "%f"),
            ("  x", " %c"),
            ("7 % 8", "%d %% %d"),
        ];
        for (input, fmt) in cases {
            let (s, f) = (cs(input), cs(fmt));
            let (a1, a2) = ([0u64; 8], [0u64; 8]);
            let (b1, b2) = (
                std::boxed::Box::new([0u64; 8]),
                std::boxed::Box::new([0u64; 8]),
            );
            let mut a1 = a1;
            let mut b1v = *b1;
            let host = unsafe {
                sscanf(
                    s.as_ptr().cast(),
                    f.as_ptr().cast(),
                    a1.as_mut_ptr(),
                    b1v.as_mut_ptr(),
                )
            };
            let ours = t.x(imp___isoc99_sscanf, &[p(&s), p(&f), ptr(&a2), ptr(&*b2)]) as i32;
            assert_eq!(
                (ours, rd::<[u64; 8]>(ptr(&a2)), rd::<[u64; 8]>(ptr(&*b2))),
                (host, a1, b1v),
                "{input:?} {fmt:?}"
            );
        }
        let (v, w) = (std::boxed::Box::new(0u64), std::boxed::Box::new([0u32; 4]));
        assert_eq!(
            t.x(
                imp___isoc23_sscanf,
                &[p(&cs("0b101 é")), p(&cs("%i %ls")), ptr(&*v), ptr(&*w)]
            ),
            2
        );
        assert_eq!(
            (rd::<u64>(ptr(&*v)) as u32, rd::<[u32; 2]>(ptr(&*w))),
            (5, [0xe9, 0])
        );
    }
}
