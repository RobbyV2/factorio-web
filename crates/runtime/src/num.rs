use crate::locale::is_space;
use crate::*;
use alloc::vec;
use alloc::vec::Vec;

pub struct Int {
    pub mag: u64,
    pub neg: bool,
    pub len: usize,
    pub overflow: bool,
}

fn digit(c: u32) -> u32 {
    match c {
        0x30..0x3a => c - 0x30,
        0x41..0x5b => c - 0x41 + 10,
        0x61..0x7b => c - 0x61 + 10,
        _ => 99,
    }
}

fn skip_space(at: &impl Fn(usize) -> u32) -> usize {
    (0..)
        .find(|&i| !(at(i) < 128 && is_space(at(i) as u8)))
        .unwrap_or(0)
}

fn sign(at: &impl Fn(usize) -> u32, i: &mut usize) -> bool {
    match at(*i) {
        0x2b => *i += 1,
        0x2d => {
            *i += 1;
            return true;
        }
        _ => {}
    }
    false
}

pub fn parse_int(at: impl Fn(usize) -> u32, base: u32, c23: bool) -> Result<Int, i32> {
    if base == 1 || base > 36 {
        return Err(EINVAL);
    }
    let mut i = skip_space(&at);
    let neg = sign(&at, &mut i);
    let prefixed = |b: u32, l: u32| at(i) == 0x30 && at(i + 1) | 0x20 == l && digit(at(i + 2)) < b;
    let (hex, bin) = (prefixed(16, 0x78), c23 && prefixed(2, 0x62));
    let base = match base {
        0 | 16 if hex => {
            i += 2;
            16
        }
        0 | 2 if bin => {
            i += 2;
            2
        }
        0 if at(i) == 0x30 => 8,
        0 => 10,
        b => b,
    };
    let (mut mag, mut overflow, start) = (0u64, false, i);
    while digit(at(i)) < base {
        match mag
            .checked_mul(base as u64)
            .and_then(|m| m.checked_add(digit(at(i)) as u64))
        {
            Some(m) => mag = m,
            None => overflow = true,
        }
        i += 1;
    }
    Ok(Int {
        mag,
        neg,
        len: if i == start { 0 } else { i },
        overflow,
    })
}

impl Int {
    pub fn signed(&self) -> Result<i64, i64> {
        match (
            self.neg,
            self.overflow || self.mag > i64::MAX as u64 + self.neg as u64,
        ) {
            (false, true) => Err(i64::MAX),
            (true, true) => Err(i64::MIN),
            (neg, false) => Ok(if neg {
                (self.mag as i64).wrapping_neg()
            } else {
                self.mag as i64
            }),
        }
    }

    pub fn unsigned(&self) -> Result<u64, u64> {
        match self.overflow {
            true => Err(u64::MAX),
            false => Ok(if self.neg {
                self.mag.wrapping_neg()
            } else {
                self.mag
            }),
        }
    }
}

#[derive(Clone, Copy)]
pub enum Float {
    F32,
    F64,
    F128,
}

impl Float {
    fn mant(self) -> u32 {
        match self {
            Float::F32 => 23,
            Float::F64 => 52,
            Float::F128 => 112,
        }
    }

    fn ebits(self) -> u32 {
        match self {
            Float::F32 => 8,
            Float::F64 => 11,
            Float::F128 => 15,
        }
    }

    fn bias(self) -> i32 {
        (1 << (self.ebits() - 1)) - 1
    }

    fn inf(self, neg: bool) -> u128 {
        ((1u128 << self.ebits()) - 1) << self.mant() | (neg as u128) << (self.mant() + self.ebits())
    }
}

pub enum Kind {
    Nan,
    Inf,
    Num(u128, i32),
}

pub fn split(bits: u128, f: Float) -> (bool, Kind) {
    let (m, eb) = (f.mant(), f.ebits());
    let neg = bits >> (m + eb) & 1 == 1;
    let exp = (bits >> m) as i32 & ((1 << eb) - 1);
    let frac = bits & ((1 << m) - 1);
    (
        neg,
        match exp {
            e if e == (1 << eb) - 1 => match frac {
                0 => Kind::Inf,
                _ => Kind::Nan,
            },
            0 => Kind::Num(frac, 1 - f.bias() - m as i32),
            e => Kind::Num(frac | 1 << m, e - f.bias() - m as i32),
        },
    )
}

// Rounds (m + sticky) * 2^e to nearest-even; the flag reports a tiny inexact or overflowing result.
pub fn pack(m: u128, e: i32, sticky: bool, neg: bool, f: Float) -> (u128, bool) {
    let sign = (neg as u128) << (f.mant() + f.ebits());
    if m == 0 {
        return (sign, sticky);
    }
    let width = 128 - m.leading_zeros() as i32;
    let top = width - 1 + e;
    if top > f.bias() {
        return (f.inf(neg), true);
    }
    let emin = 1 - f.bias();
    let shift = width - (f.mant() as i32 + 1 - (emin - top).max(0));
    let (q, inexact) = match shift {
        ..=0 => (m << -shift, sticky),
        129.. => (0, true),
        s => {
            let q = m.checked_shr(s as u32).unwrap_or(0);
            let rem = m & (u128::MAX >> (128 - s));
            let half = 1u128 << (s - 1);
            let up = rem > half || (rem == half && (sticky || q & 1 == 1));
            (q + up as u128, rem != 0 || sticky)
        }
    };
    let bits = match top < emin {
        true => q,
        false => (((top + f.bias() - 1) as u128) << f.mant()) + q,
    };
    (
        bits | sign,
        (inexact && bits >> f.mant() == 0) || bits >= f.inf(false),
    )
}

#[derive(Clone)]
struct Big(Vec<u32>);

impl Big {
    fn from(v: u128) -> Big {
        let mut b = Big((0..4).map(|i| (v >> (32 * i)) as u32).collect());
        b.trim();
        b
    }

    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn mul(&mut self, m: u32) {
        let mut carry = 0u64;
        for d in &mut self.0 {
            let t = *d as u64 * m as u64 + carry;
            (*d, carry) = (t as u32, t >> 32);
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn add(&mut self, a: u32) {
        let mut carry = a as u64;
        for d in &mut self.0 {
            let t = *d as u64 + carry;
            (*d, carry) = (t as u32, t >> 32);
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn mul_pow(&mut self, base: u32, mut k: u32) {
        let step = if base == 5 { 13 } else { 9 };
        while k > 0 {
            let s = k.min(step);
            self.mul(base.pow(s));
            k -= s;
        }
    }

    fn shl(&mut self, n: u32) {
        let (limbs, bits) = ((n / 32) as usize, n % 32);
        if bits != 0 {
            let mut carry = 0;
            for d in &mut self.0 {
                (*d, carry) = (*d << bits | carry, *d >> (32 - bits));
            }
            if carry != 0 {
                self.0.push(carry);
            }
        }
        self.0.splice(0..0, core::iter::repeat_n(0, limbs));
    }

    fn shr1(&mut self) {
        for i in 0..self.0.len() {
            self.0[i] = self.0[i] >> 1 | self.0.get(i + 1).map_or(0, |n| n << 31);
        }
        self.trim();
    }

    fn bits(&self) -> u32 {
        self.0
            .last()
            .map_or(0, |t| 32 * self.0.len() as u32 - t.leading_zeros())
    }

    fn ge(&self, o: &Big) -> bool {
        self.0
            .len()
            .cmp(&o.0.len())
            .then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
            .is_ge()
    }

    fn sub(&mut self, o: &Big) {
        let mut borrow = 0i64;
        for (i, d) in self.0.iter_mut().enumerate() {
            let t = *d as i64 - o.0.get(i).copied().unwrap_or(0) as i64 - borrow;
            (*d, borrow) = (t as u32, (t < 0) as i64);
        }
        self.trim();
    }

    fn divmod(&mut self, d: u32) -> u32 {
        let mut rem = 0u64;
        for x in self.0.iter_mut().rev() {
            let t = rem << 32 | *x as u64;
            (*x, rem) = ((t / d as u64) as u32, t % d as u64);
        }
        self.trim();
        rem as u32
    }

    // The top 126 bits, the exponent of their last bit, and whether anything below was nonzero.
    fn top(&self) -> (u128, i32, bool) {
        let shift = self.bits().saturating_sub(126);
        let (limbs, bits) = ((shift / 32) as usize, shift % 32);
        let word = |j: usize| self.0.get(j).copied().unwrap_or(0) as u128;
        let sticky =
            self.0[..limbs].iter().any(|&d| d != 0) || word(limbs) & ((1 << bits) - 1) != 0;
        let m = (1..5u32).fold(word(limbs) >> bits, |a, k| {
            a | word(limbs + k as usize)
                .checked_shl(32 * k - bits)
                .unwrap_or(0)
        });
        (m, shift as i32, sticky)
    }

    fn decimal(mut self) -> Vec<u8> {
        let mut chunks = Vec::new();
        while !self.0.is_empty() {
            chunks.push(self.divmod(1_000_000_000));
        }
        let mut s = Vec::with_capacity(9 * chunks.len());
        for &c in chunks.iter().rev() {
            s.extend((0..9).rev().map(|k| b'0' + (c / 10u32.pow(k) % 10) as u8));
        }
        let z = s.iter().position(|&d| d != b'0').unwrap_or(s.len());
        s.split_off(z)
    }
}

// Exact decimal digits (ASCII, no trailing zeros) and point position p: value = 0.digits * 10^p.
pub fn decimal(m: u128, e: i32) -> (Vec<u8>, i32) {
    let mut n = Big::from(m);
    let shift = match e {
        0.. => {
            n.shl(e as u32);
            0
        }
        _ => {
            n.mul_pow(5, -e as u32);
            e
        }
    };
    let mut d = n.decimal();
    let p = d.len() as i32 + shift;
    while d.last() == Some(&b'0') {
        d.pop();
    }
    (d, p)
}

fn decimal_to_bits(digits: &[u8], dexp: i64, neg: bool, f: Float) -> (u128, bool) {
    let digits = match digits.iter().position(|&d| d != b'0') {
        None => return (pack(0, 0, false, neg, f).0, false),
        Some(i) => &digits[i..],
    };
    let mag = dexp + digits.len() as i64;
    if mag > 5000 {
        return (f.inf(neg), true);
    }
    if mag < -5000 {
        return pack(0, 0, true, neg, f);
    }
    let mut n = Big(vec![]);
    for &d in digits {
        n.mul(10);
        n.add((d - b'0') as u32);
    }
    let (m, e, sticky) = match dexp {
        0.. => {
            n.mul_pow(10, dexp as u32);
            n.top()
        }
        _ => {
            let k = -dexp as u32;
            let mut d = Big::from(1);
            d.mul_pow(5, k);
            let s = 127 + d.bits() as i32 - n.bits() as i32;
            match s {
                0.. => n.shl(s as u32),
                _ => d.shl(-s as u32),
            }
            d.shl(127);
            let mut q = 0u128;
            for _ in 0..128 {
                q <<= 1;
                if n.ge(&d) {
                    n.sub(&d);
                    q |= 1;
                }
                d.shr1();
            }
            (q, -s - k as i32, !n.0.is_empty())
        }
    };
    pack(m, e, sticky, neg, f)
}

fn lower(at: &impl Fn(usize) -> u32, i: usize, word: &[u8]) -> bool {
    word.iter()
        .enumerate()
        .all(|(k, &w)| at(i + k) | 0x20 == w as u32)
}

// Parses a C floating literal prefix; returns bits, consumed length (0 if none) and a range error.
pub fn parse_float(at: impl Fn(usize) -> u32, f: Float) -> (u128, usize, bool) {
    let mut i = skip_space(&at);
    let neg = sign(&at, &mut i);
    if lower(&at, i, b"inf") {
        let n = if lower(&at, i, b"infinity") { 8 } else { 3 };
        return (f.inf(neg), i + n, false);
    }
    if lower(&at, i, b"nan") {
        i += 3;
        let mut payload = 0;
        if at(i) == 0x28 {
            let close = (i + 1..)
                .find(|&k| !(digit(at(k)) < 36 || at(k) == 0x5f))
                .unwrap_or(i);
            if at(close) == 0x29 {
                if let Ok(p) = parse_int(
                    |k| if i + 1 + k < close { at(i + 1 + k) } else { 0 },
                    0,
                    false,
                ) && p.len == close - i - 1
                {
                    payload = p.mag as u128;
                }
                i = close + 1;
            }
        }
        let quiet = 1u128 << (f.mant() - 1);
        return (f.inf(neg) | quiet | (payload & (quiet - 1)), i, false);
    }
    let hex = at(i) == 0x30 && at(i + 1) | 0x20 == 0x78;
    let base = if hex { 16 } else { 10 };
    let start = if hex { i + 2 } else { i };
    let mut k = start;
    let (mut digits, mut frac, mut seen_point) = (0, 0, false);
    loop {
        match at(k) {
            0x2e if !seen_point => seen_point = true,
            c if digit(c) < base => {
                digits += 1;
                frac += seen_point as i64;
            }
            _ => break,
        }
        k += 1;
    }
    if digits == 0 {
        return match hex {
            true => (pack(0, 0, false, neg, f).0, i + 1, false),
            false => (0, 0, false),
        };
    }
    let mant_end = k;
    let mut exp = 0i64;
    let mark = if hex { 0x70 } else { 0x65 };
    if at(k) | 0x20 == mark {
        let mut j = k + 1;
        let eneg = sign(&at, &mut j);
        if digit(at(j)) < 10 {
            while digit(at(j)) < 10 {
                exp = (exp * 10 + digit(at(j)) as i64).min(1 << 40);
                j += 1;
            }
            exp = if eneg { -exp } else { exp };
            k = j;
        }
    }
    let ds: Vec<u8> = (start..mant_end)
        .map(&at)
        .filter(|&c| c != 0x2e)
        .map(|c| c as u8)
        .collect();
    let (bits, range) = match (hex, f) {
        (true, _) => {
            let (mut m, mut e, mut sticky) = (0u128, exp - 4 * frac, false);
            for &d in &ds {
                match m >> 124 {
                    0 => m = m << 4 | digit(d as u32) as u128,
                    _ => (e, sticky) = (e + 4, sticky || d != b'0'),
                }
            }
            pack(m, e.clamp(-100_000, 100_000) as i32, sticky, neg, f)
        }
        (false, Float::F128) => decimal_to_bits(&ds, exp - frac, neg, f),
        (false, _) => {
            let text: Vec<u8> = (i..k).map(|j| at(j) as u8).collect();
            let text = core::str::from_utf8(&text).unwrap_or("0");
            let (bits, nonzero) = match f {
                Float::F32 => text
                    .parse::<f32>()
                    .map_or((0, false), |v| (v.to_bits() as u128, v != 0.0)),
                _ => text
                    .parse::<f64>()
                    .map_or((0, false), |v| (v.to_bits() as u128, v != 0.0)),
            };
            let tiny = bits >> f.mant() == 0 && ds.iter().any(|&d| d != b'0');
            (
                (neg as u128) << (f.mant() + f.ebits()) | bits,
                tiny || (nonzero && bits >= f.inf(false)),
            )
        }
    };
    (bits, k, range)
}

// glibc's TYPE_3 additive feedback generator, state seeded as by srand(1).
struct Rand {
    s: [i32; 31],
    f: usize,
    r: usize,
}

impl Rand {
    const fn seeded(seed: u32) -> Rand {
        let mut s = [0i32; 31];
        let mut word = if seed == 0 { 1 } else { seed } as i32;
        s[0] = word;
        let mut i = 1;
        while i < 31 {
            let (hi, lo) = (word as i64 / 127773, word as i64 % 127773);
            word = (16807 * lo - 2836 * hi) as i32;
            if word < 0 {
                word += 2147483647;
            }
            s[i] = word;
            i += 1;
        }
        let mut g = Rand { s, f: 3, r: 0 };
        let mut k = 0;
        while k < 310 {
            g.next();
            k += 1;
        }
        g
    }

    const fn next(&mut self) -> i32 {
        self.s[self.f] = self.s[self.f].wrapping_add(self.s[self.r]);
        let v = (self.s[self.f] as u32 >> 1) as i32;
        self.f = (self.f + 1) % 31;
        self.r = (self.r + 1) % 31;
        v
    }
}

// Stable like glibc's msort; unlike slice::sort_by it tolerates comparators that are not total orders.
fn merge_sort(v: &mut [usize], tmp: &mut [usize], greater: &mut impl FnMut(usize, usize) -> bool) {
    let n = v.len();
    if n < 2 {
        return;
    }
    let mid = n / 2;
    merge_sort(&mut v[..mid], tmp, greater);
    merge_sort(&mut v[mid..], tmp, greater);
    tmp[..n].copy_from_slice(v);
    let (mut i, mut j) = (0, mid);
    for slot in v.iter_mut() {
        let right = j < n && (i == mid || greater(tmp[i], tmp[j]));
        (*slot, i, j) = match right {
            true => (tmp[j], i, j + 1),
            false => (tmp[i], i + 1, j),
        };
    }
}

static RAND: Lock<Rand> = Lock::new(Rand::seeded(1));

fn strto_int(c: &Ctx, s: u64, end: u64, base: i32, c23: bool, unsigned: bool, wide: bool) -> u64 {
    let w = if wide { 4 } else { 1 };
    let at = |i: usize| match wide {
        true => rd::<u32>(s + 4 * i as u64),
        false => rd::<u8>(s + i as u64) as u32,
    };
    let (v, len) = match parse_int(at, base as u32, c23) {
        Err(e) => {
            set_errno(c, e);
            return 0;
        }
        Ok(p) => {
            let r = match unsigned {
                true => p.unsigned(),
                false => p.signed().map(|v| v as u64).map_err(|v| v as u64),
            };
            (
                r.unwrap_or_else(|v| {
                    set_errno(c, ERANGE);
                    v
                }),
                p.len,
            )
        }
    };
    if end != 0 {
        wr(end, s + (w * len) as u64);
    }
    v
}

fn strto_float(c: &Ctx, s: u64, end: u64, f: Float) -> u128 {
    let (bits, n, range) = parse_float(|i| rd::<u8>(s + i as u64) as u32, f);
    if range {
        set_errno(c, ERANGE);
    }
    if end != 0 {
        wr(end, s + n as u64);
    }
    bits
}

pub fn entropy_u32() -> u32 {
    let mut b = [0; 4];
    entropy(&mut b);
    u32::from_le_bytes(b)
}

imports! {
    fn imp_strtol[c](s: u64, end: u64, base: i32) -> u64 {
        strto_int(c, s, end, base, false, false, false)
    }

    fn imp_strtoul[c](s: u64, end: u64, base: i32) -> u64 {
        strto_int(c, s, end, base, false, true, false)
    }

    fn imp___isoc23_strtol | imp___isoc23_strtoll[c](s: u64, end: u64, base: i32) -> u64 {
        strto_int(c, s, end, base, true, false, false)
    }

    fn imp___isoc23_strtoul | imp___isoc23_strtoull[c](s: u64, end: u64, base: i32) -> u64 {
        strto_int(c, s, end, base, true, true, false)
    }

    fn imp___isoc23_wcstol[c](s: u64, end: u64, base: i32) -> u64 {
        strto_int(c, s, end, base, true, false, true)
    }

    fn imp_atoi[c](s: u64) -> i32 {
        strto_int(c, s, 0, 10, false, false, false) as i32
    }

    fn imp_strtod[c](s: u64, end: u64) -> f64 {
        f64::from_bits(strto_float(c, s, end, Float::F64) as u64)
    }

    fn imp___strtod_l[c](s: u64, end: u64, _l: u64) -> f64 {
        f64::from_bits(strto_float(c, s, end, Float::F64) as u64)
    }

    fn imp_strtof[c](s: u64, end: u64) -> f32 {
        f32::from_bits(strto_float(c, s, end, Float::F32) as u32)
    }

    fn imp___strtof_l[c](s: u64, end: u64, _l: u64) -> f32 {
        f32::from_bits(strto_float(c, s, end, Float::F32) as u32)
    }

    fn imp_strtold_l[c](s: u64, end: u64, _l: u64) -> F128 {
        F128(strto_float(c, s, end, Float::F128))
    }

    // A transfer leaving the comparison ends the sort, the array left as it was.
    fn imp_qsort[c](base: u64, n: usize, size: usize, cmp: u64) {
        let at = |i: usize| base + (i * size) as u64;
        let left = {
            let mut idx: Vec<usize> = (0..n).collect();
            let mut left = false;
            merge_sort(&mut idx, &mut vec![0; n], &mut |a, b| match left {
                true => false,
                false => match catch_call(c, cmp, &[at(a), at(b)]) {
                    Some(r) => r as i32 > 0,
                    None => {
                        left = true;
                        false
                    }
                },
            });
            if !left {
                let sorted: Vec<u8> = idx
                    .iter()
                    .flat_map(|&i| slice::<u8>(at(i), size).iter().copied())
                    .collect();
                slice_mut(base, n * size).copy_from_slice(&sorted);
            }
            left
        };
        if left {
            rethrow();
        }
    }

    fn imp_rand() -> i32 {
        RAND.with(Rand::next)
    }

    fn imp_srand(seed: u32) {
        RAND.with(|r| *r = Rand::seeded(seed))
    }

    fn imp_arc4random() -> u32 {
        entropy_u32()
    }

    fn imp_getentropy[c](buf: u64, n: usize) -> i32 {
        match n {
            0..=256 => {
                entropy(slice_mut(buf, n));
                0
            }
            _ => {
                set_errno(c, 5);
                -1
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::string::String;

    unsafe extern "C" {
        fn strtol(s: *const u8, end: *mut u64, base: i32) -> i64;
        fn strtoul(s: *const u8, end: *mut u64, base: i32) -> u64;
        fn __isoc23_strtol(s: *const u8, end: *mut u64, base: i32) -> i64;
        fn __isoc23_strtoull(s: *const u8, end: *mut u64, base: i32) -> u64;
        fn strtod(s: *const u8, end: *mut u64) -> f64;
        fn strtof(s: *const u8, end: *mut u64) -> f32;
        fn strtof128();
        fn rand() -> i32;
        fn srand(s: u32);
        fn __errno_location() -> *mut i32;
    }

    fn host_errno() -> i32 {
        unsafe { *__errno_location() }
    }

    fn reset_host_errno() {
        unsafe { *__errno_location() = 0 }
    }

    fn pieces(r: &mut Rng, parts: &[&str]) -> String {
        (0..1 + r.next() % 5)
            .map(|_| parts[(r.next() % parts.len() as u64) as usize])
            .collect()
    }

    #[test]
    fn integers_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(11));
        let parts = [
            " ",
            "\t",
            "-",
            "+",
            "0",
            "0x",
            "0X",
            "0b",
            "1",
            "7",
            "9",
            "f",
            "Z",
            "z",
            "g",
            "99999999999999999999",
            "18446744073709551615",
            "9223372036854775808",
        ];
        type Host = unsafe extern "C" fn(*const u8, *mut u64, i32) -> i64;
        let hosts: [(Imp, Host); 4] = unsafe {
            [
                (imp_strtol, strtol),
                (
                    imp_strtoul,
                    core::mem::transmute::<
                        unsafe extern "C" fn(*const u8, *mut u64, i32) -> u64,
                        Host,
                    >(strtoul),
                ),
                (imp___isoc23_strtol, __isoc23_strtol),
                (
                    imp___isoc23_strtoull,
                    core::mem::transmute::<
                        unsafe extern "C" fn(*const u8, *mut u64, i32) -> u64,
                        Host,
                    >(__isoc23_strtoull),
                ),
            ]
        };
        for _ in 0..20000 {
            let s = cs(&pieces(&mut r, &parts));
            let base = [0, 2, 8, 10, 16, 36, 1, 37][(r.next() % 8) as usize];
            for (ours, host) in hosts {
                let (mut e1, e2) = (0u64, std::boxed::Box::new(0u64));
                reset_host_errno();
                let h = unsafe { host(s.as_ptr().cast(), &mut e1, base) };
                let he = host_errno();
                t.run(ours, &[p(&s), ptr(&*e2), base as u64], &[], &[]);
                assert_eq!(
                    (t.c.x[0] as i64, rd::<u64>(ptr(&*e2)), t.errno()),
                    (h, e1, he),
                    "{s:?} base {base}"
                );
                unsafe { (*thread(&t.c)).errno = 0 };
            }
        }
        assert_eq!(t.x(imp_atoi, &[p(&cs(" -42x"))]) as i32, -42);
        let w: std::vec::Vec<u32> = " 0b101".chars().map(|c| c as u32).chain([0]).collect();
        assert_eq!(t.x(imp___isoc23_wcstol, &[addr(w.as_ptr()), 0, 0]), 5);
    }

    #[test]
    fn floats_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(5));
        let parts = [
            " ",
            "-",
            "+",
            "0",
            "1",
            "5",
            "9",
            ".",
            "e",
            "E-",
            "e+",
            "308",
            "309",
            "-324",
            "330",
            "x",
            "0x",
            "p",
            "P-",
            "1074",
            "1075",
            "f",
            "A",
            "inf",
            "INFINITY",
            "nan",
            "nan(0x7)",
            "nan(",
            ")",
            "123456789012345678901234567890",
            "7.006492321624085354618647916449580656401309709382578858785341419448955413429303e-46",
            "2.4703282292062327208828439643411068618252990130716238221279284125033775364e-324",
        ];
        for i in 0..60000 {
            let s = match i % 3 {
                0 => pieces(&mut r, &parts),
                1 => std::format!("{:e}", f64::from_bits(r.next())),
                _ => std::format!(
                    "{}e{}",
                    r.next() % 10u64.pow((r.next() % 19) as u32 + 1),
                    r.next() as i64 % 400
                ),
            };
            let s = cs(&s);
            let (mut e1, e2) = (0u64, std::boxed::Box::new(0u64));
            reset_host_errno();
            let h = unsafe { strtod(s.as_ptr().cast(), &mut e1) };
            let he = host_errno();
            unsafe { (*thread(&t.c)).errno = 0 };
            t.run(imp_strtod, &[p(&s), ptr(&*e2)], &[], &[]);
            assert_eq!(
                (t.c.v[0] as u64, rd::<u64>(ptr(&*e2)), t.errno()),
                (h.to_bits(), e1, he),
                "strtod {s:?}"
            );
            reset_host_errno();
            let h = unsafe { strtof(s.as_ptr().cast(), &mut e1) };
            let he = host_errno();
            unsafe { (*thread(&t.c)).errno = 0 };
            t.run(imp_strtof, &[p(&s), ptr(&*e2)], &[], &[]);
            assert_eq!(
                (t.c.v[0] as u32, rd::<u64>(ptr(&*e2)), t.errno()),
                (h.to_bits(), e1, he),
                "strtof {s:?}"
            );
            unsafe { (*thread(&t.c)).errno = 0 };
            #[cfg(target_arch = "x86_64")]
            {
                let mut e1 = 0u64;
                let h: core::arch::x86_64::__m128;
                unsafe {
                    core::arch::asm!("call {f}", f = in(reg) strtof128 as *const () as usize, in("rdi") s.as_ptr(), in("rsi") &mut e1, out("xmm0") h, clobber_abi("C"));
                }
                t.run(imp_strtold_l, &[p(&s), ptr(&*e2), 0], &[], &[]);
                assert_eq!(
                    (t.c.v[0], rd::<u64>(ptr(&*e2))),
                    (
                        unsafe { core::mem::transmute::<core::arch::x86_64::__m128, u128>(h) },
                        e1
                    ),
                    "strtold {s:?}"
                );
            }
        }
    }

    #[test]
    fn rand_like_glibc() {
        let mut t = T::new();
        for seed in [0, 1, 42, 0x8000_0000, u32::MAX] {
            unsafe { srand(seed) };
            t.x(imp_srand, &[seed as u64]);
            for _ in 0..1000 {
                assert_eq!(t.x(imp_rand, &[]) as i32, unsafe { rand() });
            }
        }
    }

    extern "C" fn by_value(c: &mut Ctx) {
        c.x[0] = (rd::<i32>(c.x[0]) - rd::<i32>(c.x[1])) as i64 as u64;
    }

    extern "C" fn inconsistent(c: &mut Ctx) {
        c.x[0] = (c.x[0] ^ c.x[1]) & 2;
    }

    #[test]
    fn qsort_with_guest_comparator() {
        let mut t = T::new();
        let mut v: std::vec::Vec<i32> = (0..500).map(|i| (i * 7919) % 503 - 250).collect();
        t.x(
            imp_qsort,
            &[
                addr(v.as_mut_ptr()),
                v.len() as u64,
                4,
                by_value as *const () as u64,
            ],
        );
        let got = slice::<i32>(addr(v.as_ptr()), v.len()).to_vec();
        v.sort();
        assert_eq!(got, v);
        t.x(
            imp_qsort,
            &[
                addr(v.as_mut_ptr()),
                v.len() as u64,
                4,
                inconsistent as *const () as u64,
            ],
        );
        v.sort();
        assert_eq!(v, got);
    }
}
