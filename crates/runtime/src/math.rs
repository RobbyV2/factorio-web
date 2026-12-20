use crate::num::{Float, pack};
use crate::*;

// glibc 2.41+ rounds these correctly (CORE-MATH). The double result rounds correctly except at the
// inputs listed, found by comparing every binary32 input against glibc (test `cr_exhaustive`).
const ACOSF: &[(u32, u32)] = &[(0x328885a3, 0x3fc90fdb), (0x39826222, 0x3fc907b5)];
const ASINF: &[(u32, u32)] = &[];
const ATANF: &[(u32, u32)] = &[(0x3d8d6b23, 0x3d8d31c3), (0xbd8d6b23, 0xbd8d31c3)];
const LOG10F: &[(u32, u32)] = &[(0x0efeee7a, 0xc1e99d23)];
const TANF: &[(u32, u32)] = &[];

fn cr(x: f32, f: fn(f64) -> f64, exceptions: &[(u32, u32)]) -> f32 {
    match exceptions.binary_search_by_key(&x.to_bits(), |e| e.0) {
        Ok(i) => f32::from_bits(exceptions[i].1),
        Err(_) => f(x as f64) as f32,
    }
}

// value = m * 2^(e - 127) with the top bit of m set: a 128-bit significand for atan2f's hard cases.
#[derive(Clone, Copy)]
struct Wide {
    m: u128,
    e: i32,
}

const PI_2: Wide = Wide {
    m: 0xc90fdaa22168c234c4c6628b80dc1cd1,
    e: 0,
};
const PI: Wide = Wide { m: PI_2.m, e: 1 };

fn mul_hi(a: u128, b: u128) -> u128 {
    let (a1, a0, b1, b0) = (a >> 64, a as u64 as u128, b >> 64, b as u64 as u128);
    let (mid1, mid2) = (a1 * b0, a0 * b1);
    let carry = (((a0 * b0) >> 64) + (mid1 as u64 as u128) + (mid2 as u64 as u128)) >> 64;
    a1 * b1 + (mid1 >> 64) + (mid2 >> 64) + carry
}

impl Wide {
    fn new(x: f32) -> Wide {
        let (m, e) = match x.to_bits() & 0x7fff_ffff {
            b @ 0..0x80_0000 => (b, -149),
            b => (b & 0x7f_ffff | 0x80_0000, (b >> 23) as i32 - 150),
        };
        let z = (m as u128).leading_zeros();
        Wide {
            m: (m as u128) << z,
            e: e + 127 - z as i32,
        }
    }

    fn int(n: u32) -> Wide {
        let z = (n as u128).leading_zeros();
        Wide {
            m: (n as u128) << z,
            e: 127 - z as i32,
        }
    }

    fn mul(self, o: Wide) -> Wide {
        match mul_hi(self.m, o.m) {
            p if p >> 127 == 1 => Wide {
                m: p,
                e: self.e + o.e + 1,
            },
            p => Wide {
                m: p << 1,
                e: self.e + o.e,
            },
        }
    }

    fn div(self, o: Wide) -> Wide {
        let (mut r, mut e, mut carry, mut q) = (self.m, self.e - o.e, false, 0u128);
        if r < o.m {
            (carry, r, e) = (true, r << 1, e - 1);
        }
        for _ in 0..128 {
            let ge = carry || r >= o.m;
            if ge {
                r = r.wrapping_sub(o.m);
            }
            q = q << 1 | ge as u128;
            (carry, r) = (r >> 127 == 1, r << 1);
        }
        Wide { m: q, e }
    }

    fn add(self, o: Wide) -> Wide {
        let (a, b) = if self.e >= o.e { (self, o) } else { (o, self) };
        let bm = b.m.checked_shr((a.e - b.e) as u32).unwrap_or(0);
        match a.m.overflowing_add(bm) {
            (s, false) => Wide { m: s, e: a.e },
            (s, true) => Wide {
                m: s >> 1 | 1 << 127,
                e: a.e + 1,
            },
        }
    }

    fn sub(self, o: Wide) -> Wide {
        let d = self.m - o.m.checked_shr((self.e - o.e) as u32).unwrap_or(0);
        let z = d.leading_zeros();
        Wide {
            m: d << z,
            e: self.e - z as i32,
        }
    }
}

// atan(a/b) = ab/(a^2+b^2) * sum (2n)!!/(2n+1)!! w^n with w = a^2/(a^2+b^2) <= 1/2.
fn atan2f_hard(y: f32, x: f32) -> f32 {
    let swap = y.abs() > x.abs();
    let (a, b) = match swap {
        true => (Wide::new(x), Wide::new(y)),
        false => (Wide::new(y), Wide::new(x)),
    };
    let (a2, den) = (a.mul(a), a.mul(a).add(b.mul(b)));
    let w = a2.div(den);
    let (mut s, mut t) = (Wide::int(1), Wide::int(1));
    for n in 1..200 {
        t = t.mul(w).mul(Wide::int(2 * n)).div(Wide::int(2 * n + 1));
        s = s.add(t);
        if t.e < s.e - 130 {
            break;
        }
    }
    let mut r = a.mul(b).div(den).mul(s);
    if swap {
        r = PI_2.sub(r);
    }
    if x.is_sign_negative() {
        r = PI.sub(r);
    }
    // atan(z) < z, so landing exactly on a midpoint only means z^3/3 fell below the 128-bit precision.
    f32::from_bits(pack(r.m - 1, r.e - 127, false, y.is_sign_negative(), Float::F32).0 as u32)
}

// The double result is within 2^-50 relative of atan2, so it rounds correctly unless that interval straddles a boundary.
fn atan2f(y: f32, x: f32) -> f32 {
    let r = libm::atan2(y as f64, x as f64);
    let (lo, hi) = (
        r * (1.0 - 4.0 * f64::EPSILON),
        r * (1.0 + 4.0 * f64::EPSILON),
    );
    match lo as f32 == hi as f32 || x == 0.0 || y == 0.0 || !x.is_finite() || !y.is_finite() {
        true => r as f32,
        false => atan2f_hard(y, x),
    }
}

fn hypotf(x: f32, y: f32) -> f32 {
    match (
        x.is_infinite() || y.is_infinite(),
        x.is_finite() && y.is_finite(),
    ) {
        (true, _) => f32::INFINITY,
        (_, false) => x + y,
        _ => libm::sqrt(x as f64 * x as f64 + y as f64 * y as f64) as f32,
    }
}

const SIGN: u128 = 1 << 127;
const FRAC: u128 = (1 << 112) - 1;
const INF: u128 = 0x7fff << 112;

fn floorl(x: u128) -> u128 {
    let k = ((x >> 112) & 0x7fff) as i32 - 16383;
    match k {
        ..0 if x & !SIGN == 0 || x & SIGN == 0 => x & SIGN,
        ..0 => SIGN | 16383 << 112,
        112.. => x,
        k => {
            let mask = FRAC >> k;
            match (x & mask, x & SIGN) {
                (0, _) => x,
                (_, 0) => x & !mask,
                _ => (x + mask + 1) & !mask,
            }
        }
    }
}

fn norm(a: u128) -> (u128, i32) {
    match (a >> 112) as i32 {
        0 => {
            let z = a.leading_zeros() as i32 - 15;
            (a << z, 1 - z)
        }
        e => (a & FRAC | 1 << 112, e),
    }
}

fn fmodl(x: u128, y: u128) -> u128 {
    let (sign, ax, ay) = (x & SIGN, x & !SIGN, y & !SIGN);
    if ay == 0 || ax >= INF || ay > INF {
        return INF | 1 << 111;
    }
    if ax < ay {
        return x;
    }
    let ((mut mx, ex), (my, ey)) = (norm(ax), norm(ay));
    for _ in ey..ex {
        if mx >= my {
            mx -= my;
        }
        mx <<= 1;
    }
    if mx >= my {
        mx -= my;
    }
    if mx == 0 {
        return sign;
    }
    let z = mx.leading_zeros() as i32 - 15;
    let (m, e) = (mx << z, ey - z);
    sign | match e {
        1.. => (e as u128) << 112 | m & FRAC,
        _ => m >> (1 - e),
    }
}

imports! {
    fn imp_acos(x: f64) -> f64 { libm::acos(x) }
    fn imp_asin(x: f64) -> f64 { libm::asin(x) }
    fn imp_atan(x: f64) -> f64 { libm::atan(x) }
    fn imp_atan2(y: f64, x: f64) -> f64 { libm::atan2(y, x) }
    fn imp_cos(x: f64) -> f64 { libm::cos(x) }
    fn imp_sin(x: f64) -> f64 { libm::sin(x) }
    fn imp_tan(x: f64) -> f64 { libm::tan(x) }
    fn imp_exp(x: f64) -> f64 { libm::exp(x) }
    fn imp_log(x: f64) -> f64 { libm::log(x) }
    fn imp_log10(x: f64) -> f64 { libm::log10(x) }
    fn imp_pow(x: f64, y: f64) -> f64 { libm::pow(x, y) }
    fn imp_hypot(x: f64, y: f64) -> f64 { libm::hypot(x, y) }
    fn imp_fmod(x: f64, y: f64) -> f64 { libm::fmod(x, y) }
    fn imp_nextafter(x: f64, y: f64) -> f64 { libm::nextafter(x, y) }
    fn imp_ldexp | imp_scalbn(x: f64, n: i32) -> f64 { libm::scalbn(x, n) }
    fn imp_acosf(x: f32) -> f32 { cr(x, libm::acos, ACOSF) }
    fn imp_asinf(x: f32) -> f32 { cr(x, libm::asin, ASINF) }
    fn imp_atanf(x: f32) -> f32 { cr(x, libm::atan, ATANF) }
    fn imp_log10f(x: f32) -> f32 { cr(x, libm::log10, LOG10F) }
    fn imp_tanf(x: f32) -> f32 { cr(x, libm::tan, TANF) }
    fn imp_atan2f(y: f32, x: f32) -> f32 { atan2f(y, x) }
    fn imp_hypotf(x: f32, y: f32) -> f32 { hypotf(x, y) }
    fn imp_cosf(x: f32) -> f32 { libm::cos(x as f64) as f32 }
    fn imp_sinf(x: f32) -> f32 { libm::sin(x as f64) as f32 }
    fn imp_expf(x: f32) -> f32 { libm::exp(x as f64) as f32 }
    fn imp_logf(x: f32) -> f32 { libm::log(x as f64) as f32 }
    fn imp_powf(x: f32, y: f32) -> f32 { libm::pow(x as f64, y as f64) as f32 }
    fn imp_fmodf(x: f32, y: f32) -> f32 { libm::fmodf(x, y) }
    fn imp_ldexpf | imp_scalbnf(x: f32, n: i32) -> f32 { libm::scalbnf(x, n) }
    fn imp_floorl(x: F128) -> F128 { F128(floorl(x.0)) }
    fn imp_fmodl(x: F128, y: F128) -> F128 { F128(fmodl(x.0, y.0)) }

    fn imp_frexp(x: f64, e: u64) -> f64 {
        let (m, n) = libm::frexp(x);
        wr(e, n);
        m
    }

    fn imp_modf(x: f64, ip: u64) -> f64 {
        let (f, i) = libm::modf(x);
        wr(ip, i);
        f
    }

    fn imp_modff(x: f32, ip: u64) -> f32 {
        let (f, i) = libm::modff(x);
        wr(ip, i);
        f
    }

    fn imp_sincos(x: f64, s: u64, c: u64) {
        let (sv, cv) = libm::sincos(x);
        wr(s, sv);
        wr(c, cv);
    }

    fn imp_sincosf(x: f32, s: u64, c: u64) {
        let (sv, cv) = libm::sincos(x as f64);
        wr(s, sv as f32);
        wr(c, cv as f32);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::vec::Vec;

    #[link(name = "m")]
    unsafe extern "C" {
        fn acosf(x: f32) -> f32;
        fn asinf(x: f32) -> f32;
        fn atanf(x: f32) -> f32;
        fn log10f(x: f32) -> f32;
        fn tanf(x: f32) -> f32;
        fn atan2f(y: f32, x: f32) -> f32;
        fn hypotf(x: f32, y: f32) -> f32;
        fn floorf128();
        fn fmodf128();
        fn fmod(x: f64, y: f64) -> f64;
        fn fmodf(x: f32, y: f32) -> f32;
        fn frexp(x: f64, e: *mut i32) -> f64;
        fn ldexp(x: f64, e: i32) -> f64;
        fn modf(x: f64, i: *mut f64) -> f64;
        fn nextafter(x: f64, y: f64) -> f64;
        fn sin(x: f64) -> f64;
        fn cos(x: f64) -> f64;
        fn tan(x: f64) -> f64;
        fn exp(x: f64) -> f64;
        fn log(x: f64) -> f64;
        fn log10(x: f64) -> f64;
        fn atan(x: f64) -> f64;
        fn asin(x: f64) -> f64;
        fn acos(x: f64) -> f64;
        fn pow(x: f64, y: f64) -> f64;
        fn atan2(y: f64, x: f64) -> f64;
        fn hypot(x: f64, y: f64) -> f64;
        fn sinf(x: f32) -> f32;
        fn cosf(x: f32) -> f32;
        fn expf(x: f32) -> f32;
        fn logf(x: f32) -> f32;
        fn powf(x: f32, y: f32) -> f32;
    }

    fn f128(r: &mut Rng) -> u128 {
        let bits = (r.next() as u128) << 64 | r.next() as u128;
        match r.next() % 4 {
            0 => bits,
            1 => bits & !(0x7fff << 112) | ((16383 + r.next() % 240 - 120) as u128) << 112,
            2 => bits & !(0x7fff << 112) | ((16383 + r.next() % 8) as u128) << 112,
            _ => bits & !(0x7fff << 112),
        }
    }

    #[cfg(target_arch = "x86_64")]
    fn host_q(f: unsafe extern "C" fn(), a: u128, b: u128) -> u128 {
        use core::arch::x86_64::__m128;
        let r: __m128;
        unsafe {
            let (a, b) = (
                core::mem::transmute::<u128, __m128>(a),
                core::mem::transmute::<u128, __m128>(b),
            );
            core::arch::asm!("call {f}", f = in(reg) f as usize, inout("xmm0") a => r, in("xmm1") b, clobber_abi("C"));
            core::mem::transmute::<__m128, u128>(r)
        }
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn binary128_like_glibc() {
        let (mut r, nan) = (Rng(21), |q: u128| q & !SIGN > INF);
        for _ in 0..200_000 {
            let (x, y) = (f128(&mut r), f128(&mut r));
            assert_eq!(floorl(x), host_q(floorf128, x, 0), "floorl {x:032x}");
            let (ours, host) = (fmodl(x, y), host_q(fmodf128, x, y));
            assert!(
                ours == host || (nan(ours) && nan(host)),
                "fmodl {x:032x} {y:032x}"
            );
        }
    }

    #[test]
    fn exact_functions_like_glibc() {
        let mut r = Rng(23);
        let mut t = T::new();
        for _ in 0..200_000 {
            let (x, y) = (f64::from_bits(r.next()), f64::from_bits(r.next()));
            let same64 = |a: f64, b: f64| a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan());
            assert!(same64(t.d(imp_fmod, &[x, y]), unsafe { fmod(x, y) }));
            assert!(same64(t.d(imp_nextafter, &[x, y]), unsafe {
                nextafter(x, y)
            }));
            let (xf, yf) = (x as f32, y as f32);
            assert!(same(t.f(imp_fmodf, &[xf, yf]), unsafe { fmodf(xf, yf) }));
            let n = (r.next() % 4200) as i32 - 2100;
            t.run(imp_ldexp, &[n as u64], &[x.to_bits() as u128], &[]);
            assert!(same64(f64::from_bits(t.c.v[0] as u64), unsafe {
                ldexp(x, n)
            }));
            let (e, i) = (std::boxed::Box::new(0i32), std::boxed::Box::new(0f64));
            let (mut he, mut hi) = (0i32, 0f64);
            t.run(imp_frexp, &[ptr(&*e)], &[x.to_bits() as u128], &[]);
            assert!(same64(f64::from_bits(t.c.v[0] as u64), unsafe {
                frexp(x, &mut he)
            }));
            assert_eq!(rd::<i32>(ptr(&*e)), he);
            t.run(imp_modf, &[ptr(&*i)], &[x.to_bits() as u128], &[]);
            assert!(same64(f64::from_bits(t.c.v[0] as u64), unsafe {
                modf(x, &mut hi)
            }));
            assert!(same64(rd(ptr(&*i)), hi));
        }
    }

    #[test]
    #[ignore = "prints how often the remaining functions agree with glibc"]
    fn agreement_rates() {
        type D = unsafe extern "C" fn(f64) -> f64;
        type F = unsafe extern "C" fn(f32) -> f32;
        let mut r = Rng(29);
        let ds: [(&str, Imp, D, f64); 9] = [
            ("sin", imp_sin, sin, 100.0),
            ("cos", imp_cos, cos, 100.0),
            ("tan", imp_tan, tan, 100.0),
            ("exp", imp_exp, exp, 700.0),
            ("log", imp_log, log, 1e6),
            ("log10", imp_log10, log10, 1e6),
            ("atan", imp_atan, atan, 100.0),
            ("asin", imp_asin, asin, 1.0),
            ("acos", imp_acos, acos, 1.0),
        ];
        let mut t = T::new();
        for (name, ours, host, scale) in ds {
            let n = 1_000_000;
            let hits = (0..n).filter(|_| {
                let x = (r.next() as f64 / u64::MAX as f64 * 2.0 - 1.0) * scale;
                t.d(ours, &[x]).to_bits() == unsafe { host(x) }.to_bits()
            });
            std::println!("{name}: {:.4}%", 100.0 * hits.count() as f64 / n as f64);
        }
        let fs: [(&str, Imp, F, f32); 4] = [
            ("sinf", imp_sinf, sinf, 100.0),
            ("cosf", imp_cosf, cosf, 100.0),
            ("expf", imp_expf, expf, 80.0),
            ("logf", imp_logf, logf, 1e6),
        ];
        for (name, ours, host, scale) in fs {
            let n = 1_000_000;
            let hits = (0..n).filter(|_| {
                let x = (r.next() as f32 / u64::MAX as f32 * 2.0 - 1.0) * scale;
                t.f(ours, &[x]).to_bits() == unsafe { host(x) }.to_bits()
            });
            std::println!("{name}: {:.4}%", 100.0 * hits.count() as f64 / n as f64);
        }
        let n = 1_000_000;
        let (mut p, mut pf, mut a2, mut h) = (0, 0, 0, 0);
        for _ in 0..n {
            let (x, y) = (
                r.next() as f64 / u64::MAX as f64 * 10.0,
                (r.next() as f64 / u64::MAX as f64 - 0.5) * 40.0,
            );
            p += (t.d(imp_pow, &[x, y]).to_bits() == unsafe { pow(x, y) }.to_bits()) as u32;
            pf += (t.f(imp_powf, &[x as f32, y as f32]).to_bits()
                == unsafe { powf(x as f32, y as f32) }.to_bits()) as u32;
            a2 += (t.d(imp_atan2, &[y, x - 5.0]).to_bits()
                == unsafe { atan2(y, x - 5.0) }.to_bits()) as u32;
            h += (t.d(imp_hypot, &[y, x]).to_bits() == unsafe { hypot(y, x) }.to_bits()) as u32;
        }
        std::println!(
            "pow {:.4}% powf {:.4}% atan2 {:.4}% hypot {:.4}%",
            100.0 * p as f64 / n as f64,
            100.0 * pf as f64 / n as f64,
            100.0 * a2 as f64 / n as f64,
            100.0 * h as f64 / n as f64
        );
    }

    fn same(a: f32, b: f32) -> bool {
        a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
    }

    type Unary = (
        &'static str,
        fn(f64) -> f64,
        &'static [(u32, u32)],
        unsafe extern "C" fn(f32) -> f32,
    );
    const CR: [Unary; 5] = [
        ("ACOSF", libm::acos, ACOSF, acosf),
        ("ASINF", libm::asin, ASINF, asinf),
        ("ATANF", libm::atan, ATANF, atanf),
        ("LOG10F", libm::log10, LOG10F, log10f),
        ("TANF", libm::tan, TANF, tanf),
    ];

    #[test]
    #[ignore = "checks all 2^32 inputs per function"]
    fn cr_exhaustive() {
        let mut ok = true;
        for (name, f, table, host) in CR {
            let found: Vec<(u32, u32)> = std::thread::scope(|s| {
                let parts: Vec<_> = (0..64u64)
                    .map(|k| {
                        s.spawn(move || {
                            (k << 26..(k + 1) << 26)
                                .map(|b| f32::from_bits(b as u32))
                                .filter_map(|x| {
                                    let h = unsafe { host(x) };
                                    (!same(f(x as f64) as f32, h))
                                        .then_some((x.to_bits(), h.to_bits()))
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
            });
            std::println!("const {name}: &[(u32, u32)] = &{found:x?};");
            ok &= found == table;
        }
        assert!(ok);
    }

    #[test]
    fn cr_sampled() {
        let mut r = Rng(9);
        for (name, f, table, host) in CR {
            for _ in 0..200_000 {
                let x = f32::from_bits(r.next() as u32);
                assert!(same(cr(x, f, table), unsafe { host(x) }), "{name} {x:e}");
            }
            for &(x, _) in table {
                let x = f32::from_bits(x);
                assert!(same(cr(x, f, table), unsafe { host(x) }), "{name} {x:e}");
            }
        }
    }

    fn pair(r: &mut Rng, i: u64) -> (f32, f32) {
        match i % 2 {
            0 => (
                f32::from_bits(r.next() as u32),
                f32::from_bits(r.next() as u32),
            ),
            _ => (
                (r.next() % 2000) as f32 - 1000.0,
                (r.next() % 2000) as f32 - 1000.5,
            ),
        }
    }

    fn near_boundary(y: f32, x: f32) -> bool {
        let r = libm::atan2(y as f64, x as f64);
        let finite = x.is_finite() && y.is_finite() && x != 0.0 && y != 0.0;
        finite && (r * (1.0 - 4.0 * f64::EPSILON)) as f32 != (r * (1.0 + 4.0 * f64::EPSILON)) as f32
    }

    #[test]
    fn atan2f_and_hypotf_like_glibc() {
        let mut r = Rng(13);
        for i in 0..2_000_000 {
            let (y, x) = pair(&mut r, i);
            assert!(
                same(super::atan2f(y, x), unsafe { atan2f(y, x) }),
                "atan2f({y:e}, {x:e})"
            );
            assert!(
                same(super::hypotf(y, x), unsafe { hypotf(y, x) }),
                "hypotf({y:e}, {x:e})"
            );
            if i % 8 == 0 && x.is_finite() && y.is_finite() && x != 0.0 && y != 0.0 {
                assert!(
                    same(atan2f_hard(y, x), unsafe { atan2f(y, x) }),
                    "hard atan2f({y:e}, {x:e})"
                );
            }
        }
    }

    #[test]
    #[ignore = "searches 2^32 random pairs for atan2f inputs near a rounding boundary"]
    fn atan2f_boundary_search() {
        let hard: usize = std::thread::scope(|s| {
            let parts: Vec<_> = (0..64u64)
                .map(|k| {
                    s.spawn(move || {
                        let mut r = Rng(k + 1);
                        (0..1u64 << 26)
                            .map(|i| pair(&mut r, i))
                            .filter(|&(y, x)| near_boundary(y, x))
                            .inspect(|&(y, x)| {
                                assert!(
                                    same(super::atan2f(y, x), unsafe { atan2f(y, x) }),
                                    "atan2f({y:e}, {x:e})"
                                )
                            })
                            .count()
                    })
                })
                .collect();
            parts.into_iter().map(|p| p.join().unwrap()).sum()
        });
        std::println!("{hard} inputs took the exact path");
        assert!(hard > 0);
    }
}
