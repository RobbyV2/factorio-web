use crate::locale::{
    ABDAY, ABMON, AM, D_FMT, D_T_FMT, DAY, MON, T_FMT, T_FMT_AMPM, time_str, utf8_chars,
    utf8_encode,
};
use crate::*;
use alloc::vec::Vec;
use core::iter::repeat_n;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Tm {
    sec: i32,
    min: i32,
    hour: i32,
    mday: i32,
    mon: i32,
    year: i32,
    wday: i32,
    yday: i32,
    isdst: i32,
    gmtoff: i64,
    zone: u64,
}

// Emscripten's struct tm, the same fields with a C long tm_gmtoff and a pointer tm_zone.
#[repr(C)]
struct HostTm {
    f: [i32; 9],
    gmtoff: isize,
    zone: *const u8,
}

impl From<&Tm> for HostTm {
    fn from(tm: &Tm) -> Self {
        HostTm {
            f: [
                tm.sec, tm.min, tm.hour, tm.mday, tm.mon, tm.year, tm.wday, tm.yday, tm.isdst,
            ],
            gmtoff: tm.gmtoff as isize,
            zone: tm.zone as usize as *const u8,
        }
    }
}

impl From<HostTm> for Tm {
    fn from(h: HostTm) -> Self {
        let [sec, min, hour, mday, mon, year, wday, yday, isdst] = h.f;
        Tm {
            sec,
            min,
            hour,
            mday,
            mon,
            year,
            wday,
            yday,
            isdst,
            gmtoff: h.gmtoff as i64,
            zone: addr(h.zone),
        }
    }
}

// Emscripten takes the local zone from JS Date: the browser's, or TZ under node. Its zone names are offsets such as
// "UTC+0100" where glibc reads abbreviations from tzdata.
unsafe extern "C" {
    fn localtime_r(t: *const i64, tm: *mut HostTm) -> *mut HostTm;
    fn mktime(tm: *mut HostTm) -> i64;
    fn tzset();
    static mut tzname: [*const u8; 2];
}

fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = y - (m <= 2) as i64;
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468
}

fn breakdown(t: i64) -> Option<Tm> {
    let (days, secs) = (t.div_euclid(86400), t.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let mon = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + (mon <= 2) as i64;
    Some(Tm {
        sec: (secs % 60) as i32,
        min: (secs / 60 % 60) as i32,
        hour: (secs / 3600) as i32,
        mday: (doy - (153 * mp + 2) / 5 + 1) as i32,
        mon: (mon - 1) as i32,
        year: i32::try_from(year - 1900).ok()?,
        wday: (days + 4).rem_euclid(7) as i32,
        yday: (days - days_from_civil(year, 1, 1)) as i32,
        isdst: 0,
        gmtoff: 0,
        zone: addr(c"GMT".as_ptr()),
    })
}

// None outside JS Date's range of 8.64e12 s either side of 1970, where glibc still converts.
fn local(t: i64) -> Option<Tm> {
    let mut h = HostTm::from(&Tm::default());
    (!unsafe { localtime_r(&t, &mut h) }.is_null()).then(|| h.into())
}

fn to_tm(c: &Ctx, out: u64, tm: Option<Tm>) -> u64 {
    match tm {
        Some(tm) => {
            wr(out, tm);
            out
        }
        None => {
            set_errno(c, EOVERFLOW);
            0
        }
    }
}

fn leap(y: i64) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

fn iso_week_days(yday: i64, wday: i64) -> i64 {
    yday - (yday - wday + 4 + 378) % 7 + 3
}

#[derive(Clone, Copy)]
struct Flags {
    pad: u8,
    upper: bool,
    swap: bool,
    width: Option<usize>,
}

impl Flags {
    fn text(&self, out: &mut Vec<u8>, s: &[u8], lower_on_swap: bool) {
        let w = self.width.unwrap_or(0);
        out.extend(repeat_n(
            if self.pad == b'0' { b'0' } else { b' ' },
            w.saturating_sub(s.len()),
        ));
        out.extend(s.iter().map(|&b| {
            match (self.swap && lower_on_swap, self.upper || self.swap) {
                (true, _) => b.to_ascii_lowercase(),
                (false, true) => b.to_ascii_uppercase(),
                (false, false) => b,
            }
        }));
    }

    fn number(&self, out: &mut Vec<u8>, v: i64, digits: usize, default_pad: u8) {
        let pad = if self.pad == 0 { default_pad } else { self.pad };
        // glibc's '-' drops the default width but still space-pads to an explicit one.
        let width = match (pad, self.width) {
            (b'-', w) => w.unwrap_or(0),
            (_, w) => w.map_or(digits, |w| w.max(digits)),
        };
        let body = alloc::format!("{}", v.unsigned_abs()).into_bytes();
        let fill = width.saturating_sub((v < 0) as usize + body.len());
        if pad != b'0' {
            out.extend(repeat_n(b' ', fill));
        }
        if v < 0 {
            out.push(b'-');
        }
        if pad == b'0' {
            out.extend(repeat_n(b'0', fill));
        }
        out.extend(body);
    }
}

// glibc's names of a field out of range are "?"
fn name(base: usize, v: i32, n: i32) -> &'static [u8] {
    match (0..n).contains(&v) {
        true => time_str(base + v as usize),
        false => b"?",
    }
}

// Widths stop at max, the room that every longer output overflows.
fn ftime(fmt: &[u8], tm: &Tm, out: &mut Vec<u8>, max: usize) {
    let year = tm.year as i64 + 1900;
    let hour12 = match tm.hour {
        h @ 13.. => h - 12,
        0 => 12,
        h => h,
    } as i64;
    let mut i = 0;
    while i < fmt.len() {
        if fmt[i] != b'%' {
            out.push(fmt[i]);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let mut fl = Flags {
            pad: 0,
            upper: false,
            swap: false,
            width: None,
        };
        loop {
            match fmt.get(i) {
                Some(&p @ (b'_' | b'-' | b'0')) => fl.pad = p,
                Some(b'^') => fl.upper = true,
                Some(b'#') => fl.swap = true,
                _ => break,
            }
            i += 1;
        }
        while let Some(d @ b'0'..=b'9') = fmt.get(i) {
            let w = fl.width.unwrap_or(0).saturating_mul(10);
            fl.width = Some(w.saturating_add((d - b'0') as usize).min(max));
            i += 1;
        }
        let modifier = fmt.get(i).copied().filter(|m| matches!(m, b'E' | b'O'));
        i += modifier.is_some() as usize;
        // glibc prints back, padded, a conversion it does not know, one with a modifier it rejects, or the end of
        // the format inside one: from the last '%', which for a rejected %O% is the conversion itself. Its %b and %h
        // apply '#' before rejecting E.
        let bad = |out: &mut Vec<u8>, end: usize, upper: bool| {
            let from = fmt[..end].iter().rposition(|&b| b == b'%').unwrap_or(start);
            let fl = Flags {
                swap: false,
                upper,
                ..fl
            };
            fl.text(out, &fmt[from..end], false)
        };
        let conv = match (modifier, fmt.get(i)) {
            (_, None) => {
                bad(out, fmt.len(), fl.upper);
                break;
            }
            (Some(_), Some(c)) if b"%aADF".contains(c) => None,
            (Some(b'E'), Some(c)) if b"bh".contains(c) => {
                bad(out, i + 1, fl.upper || fl.swap);
                i += 1;
                continue;
            }
            (Some(b'E'), Some(c)) if b"BdeHIkljMmSUVgGWw".contains(c) => None,
            (Some(b'O'), Some(c)) if b"cxXY".contains(c) => None,
            (_, c) => c.copied(),
        };
        i += 1;
        let sub = |f: &[u8], out: &mut Vec<u8>| {
            let mut s = Vec::new();
            ftime(f, tm, &mut s, max);
            Flags { swap: false, ..fl }.text(out, &s, false);
        };
        let iso = || {
            let days = iso_week_days(tm.yday as i64, tm.wday as i64);
            match days {
                ..0 => (
                    -1,
                    iso_week_days(tm.yday as i64 + 365 + leap(year - 1) as i64, tm.wday as i64),
                ),
                _ => {
                    match iso_week_days(tm.yday as i64 - 365 - leap(year) as i64, tm.wday as i64) {
                        d @ 0.. => (1, d),
                        _ => (0, days),
                    }
                }
            }
        };
        let Some(conv) = conv else {
            bad(out, i, fl.upper);
            continue;
        };
        match conv {
            b'a' => fl.text(out, name(ABDAY, tm.wday, 7), false),
            b'A' => fl.text(out, name(DAY, tm.wday, 7), false),
            b'b' | b'h' => fl.text(out, name(ABMON, tm.mon, 12), false),
            b'B' => fl.text(out, name(MON, tm.mon, 12), false),
            b'p' => fl.text(out, time_str(AM + (tm.hour >= 12) as usize), true),
            // glibc lowers %P whatever the flags
            b'P' => Flags {
                upper: false,
                swap: false,
                ..fl
            }
            .text(
                out,
                &time_str(AM + (tm.hour >= 12) as usize).to_ascii_lowercase(),
                false,
            ),
            // An unnamed zone is the local one, as though strftime called tzset.
            b'Z' => {
                let zone = match (tm.zone, tm.isdst) {
                    (z @ 1.., _) if rd::<u8>(z) != 0 => cstr(z),
                    (_, d @ (0 | 1)) => {
                        unsafe { tzset() };
                        cstr(addr(unsafe { tzname[d as usize] }))
                    }
                    (_, 2..) => b"?",
                    _ => b"",
                };
                fl.text(out, zone, true)
            }
            b'c' => sub(time_str(D_T_FMT), out),
            b'D' | b'x' => sub(time_str(D_FMT), out),
            b'T' | b'X' => sub(time_str(T_FMT), out),
            b'r' => sub(time_str(T_FMT_AMPM), out),
            b'R' => sub(b"%H:%M", out),
            b'F' => sub(b"%Y-%m-%d", out),
            b'C' => fl.number(out, year.div_euclid(100), 1, b'0'),
            b'y' => fl.number(out, year.rem_euclid(100), 2, b'0'),
            b'Y' => fl.number(out, year, 1, b'0'),
            b'g' => fl.number(out, (year + iso().0).rem_euclid(100), 2, b'0'),
            b'G' => fl.number(out, year + iso().0, 1, b'0'),
            b'V' => fl.number(out, iso().1 / 7 + 1, 2, b'0'),
            b'd' => fl.number(out, tm.mday as i64, 2, b'0'),
            b'e' => fl.number(out, tm.mday as i64, 2, b'_'),
            b'H' => fl.number(out, tm.hour as i64, 2, b'0'),
            b'k' => fl.number(out, tm.hour as i64, 2, b'_'),
            b'I' => fl.number(out, hour12, 2, b'0'),
            b'l' => fl.number(out, hour12, 2, b'_'),
            b'j' => fl.number(out, tm.yday as i64 + 1, 3, b'0'),
            b'm' => fl.number(out, tm.mon as i64 + 1, 2, b'0'),
            b'M' => fl.number(out, tm.min as i64, 2, b'0'),
            b'S' => fl.number(out, tm.sec as i64, 2, b'0'),
            b'u' => fl.number(out, (tm.wday as i64 + 6) % 7 + 1, 1, b'0'),
            b'w' => fl.number(out, tm.wday as i64, 1, b'0'),
            b'U' => fl.number(out, (tm.yday as i64 - tm.wday as i64 + 7) / 7, 2, b'0'),
            b'W' => fl.number(
                out,
                (tm.yday as i64 - (tm.wday as i64 + 6) % 7 + 7) / 7,
                2,
                b'0',
            ),
            // glibc reads the fields as local time, whichever zone they came from, and pads only to the width
            b's' => {
                let t = unsafe { mktime(&mut tm.into()) };
                fl.text(out, alloc::format!("{t}").as_bytes(), false)
            }
            b'z' if tm.isdst < 0 => {}
            // glibc pads the sign to the full width, then the number again, from tm_gmtoff cut to an int
            b'z' => {
                let off = tm.gmtoff as i32;
                fl.text(out, if off < 0 { b"-" } else { b"+" }, false);
                let m = if off < 0 { off.wrapping_neg() } else { off } / 60;
                fl.number(out, (m / 60 * 100 + m % 60).into(), 4, b'0');
            }
            b'n' => fl.text(out, b"\n", false),
            b't' => fl.text(out, b"\t", false),
            b'%' => fl.text(out, b"%", false),
            _ => bad(out, i, fl.upper),
        }
    }
}

fn strftime(s: u64, max: usize, fmt: u64, tm: u64) -> usize {
    let mut out = Vec::new();
    ftime(cstr(fmt), &rd(tm), &mut out, max);
    match out.len() < max {
        true => {
            put_str(s, &out);
            out.len()
        }
        false => 0,
    }
}

fn wcsftime(s: u64, max: usize, fmt: u64, tm: u64) -> usize {
    let mut f = Vec::new();
    let mut b = [0; 6];
    for &w in wstr(fmt) {
        let n = utf8_encode(w, &mut b).unwrap_or(0);
        f.extend_from_slice(&b[..n]);
    }
    let mut out = Vec::new();
    ftime(&f, &rd(tm), &mut out, max);
    let mut w: Vec<u32> = utf8_chars(&out).collect();
    match w.len() < max {
        true => {
            w.push(0);
            slice_mut(s, w.len()).copy_from_slice(&w);
            w.len() - 1
        }
        false => 0,
    }
}

static LOCALTIME: Lock<Tm> = Lock::new(Tm {
    sec: 0,
    min: 0,
    hour: 0,
    mday: 0,
    mon: 0,
    year: 0,
    wday: 0,
    yday: 0,
    isdst: 0,
    gmtoff: 0,
    zone: 0,
});

fn now(c: &Ctx, id: i32) -> Option<i64> {
    clock(id).inspect_err(|&e| set_errno(c, e)).ok()
}

imports! {
    fn imp_time[c](t: u64) -> i64 {
        let s = now(c, 0).map_or(-1, |n| n.div_euclid(1_000_000_000));
        if t != 0 {
            wr(t, s);
        }
        s
    }

    fn imp_clock[c]() -> i64 {
        now(c, 2).map_or(-1, |n| n / 1000)
    }

    fn imp_clock_gettime[c](id: i32, ts: u64) -> i32 {
        match now(c, id) {
            Some(n) => {
                wr(ts, [n.div_euclid(1_000_000_000), n.rem_euclid(1_000_000_000)]);
                0
            }
            None => -1,
        }
    }

    fn imp_gettimeofday[c](tv: u64, tz: u64) -> i32 {
        let Some(n) = now(c, 0) else { return -1 };
        if tv != 0 {
            wr(tv, [n.div_euclid(1_000_000_000), n.rem_euclid(1_000_000_000) / 1000]);
        }
        if tz != 0 {
            wr(tz, [0i32; 2]);
        }
        0
    }

    fn imp_gmtime_r[c](t: u64, out: u64) -> u64 {
        to_tm(c, out, breakdown(rd(t)))
    }

    fn imp_localtime_r[c](t: u64, out: u64) -> u64 {
        to_tm(c, out, local(rd(t)))
    }

    fn imp_localtime[c](t: u64) -> u64 {
        LOCALTIME.with(|tm| to_tm(c, addr(tm), local(rd(t))))
    }

    fn imp_strftime(s: u64, max: usize, fmt: u64, tm: u64) -> usize {
        strftime(s, max, fmt, tm)
    }

    fn imp___strftime_l(s: u64, max: usize, fmt: u64, tm: u64, _l: u64) -> usize {
        strftime(s, max, fmt, tm)
    }

    fn imp___wcsftime_l(s: u64, max: usize, fmt: u64, tm: u64, _l: u64) -> usize {
        wcsftime(s, max, fmt, tm)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::string::String;

    unsafe extern "C" {
        fn gmtime_r(t: *const i64, tm: *mut Tm) -> *mut Tm;
        fn strftime(s: *mut u8, max: usize, fmt: *const u8, tm: *const Tm) -> usize;
    }

    fn field(tm: &Tm) -> [i64; 10] {
        [
            tm.sec,
            tm.min,
            tm.hour,
            tm.mday,
            tm.mon,
            tm.year,
            tm.wday,
            tm.yday,
            tm.isdst,
            tm.gmtoff as i32,
        ]
        .map(|v| v as i64)
    }

    #[test]
    fn calendar_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(43));
        for i in 0..200_000 {
            let secs = match i % 3 {
                0 => (r.next() as i64) >> 22,
                1 => (r.next() as i64) >> 30,
                _ => (r.next() % 4_000_000_000) as i64,
            };
            let (out, mut host) = (std::boxed::Box::new(Tm::default()), Tm::default());
            unsafe { gmtime_r(&secs, &mut host) };
            assert_eq!(t.x(imp_gmtime_r, &[ptr(&secs), ptr(&*out)]), ptr(&*out));
            let ours: Tm = rd(ptr(&*out));
            assert_eq!(field(&ours), field(&host), "{secs}");
            assert_eq!(cstr(ours.zone), cstr(host.zone));
            assert_eq!(t.x(imp_localtime_r, &[ptr(&secs), ptr(&*out)]), ptr(&*out));
            let local: Tm = rd(ptr(&*out));
            let shifted = breakdown(secs + local.gmtoff).unwrap();
            assert_eq!(field(&local)[..8], field(&shifted)[..8], "{secs}");
            let mut buf = [0u8; 32];
            assert_eq!(
                t.x(
                    imp_strftime,
                    &[addr(buf.as_mut_ptr()), 32, p(&cs("%s")), ptr(&*out)]
                ) as usize,
                std::format!("{secs}").len()
            );
            assert_eq!(cstr(addr(buf.as_ptr())), std::format!("{secs}").as_bytes());
        }
        let big = i64::MAX / 2;
        assert_eq!(t.x(imp_localtime_r, &[ptr(&big), ptr(&Tm::default())]), 0);
        assert_eq!(t.errno(), EOVERFLOW);
        let now = t.x(imp_time, &[0]) as i64;
        assert!(now > 1_700_000_000);
        let ts = std::boxed::Box::new([0i64; 2]);
        assert_eq!(t.x(imp_clock_gettime, &[1, ptr(&*ts)]), 0);
        let [secs, nsecs] = rd::<[i64; 2]>(ptr(&*ts));
        assert!(secs > 0 && (0..1_000_000_000).contains(&nsecs));
        assert_eq!(t.x(imp_clock_gettime, &[99, ptr(&*ts)]) as i32, -1);
    }

    #[test]
    fn strftime_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(47));
        let convs = b"aAbBcCdDeFgGhHIjklmMnpPqrRsStTuUVwWxXyYzZ%";
        for _ in 0..100_000 {
            let secs = ((r.next() as i64) >> 26) - (1 << 36);
            let mut tm = Tm::default();
            unsafe { gmtime_r(&secs, &mut tm) };
            tm.gmtoff = (r.next() % 100_000) as i64 - 50_000;
            // glibc names an unnamed zone from tzname, which its localtime_r in other tests rewrites
            tm.isdst = (r.next() % 5) as i32 - 1;
            if !matches!(tm.isdst, 0 | 1) {
                tm.zone = [tm.zone, 0, addr(c"".as_ptr())][(r.next() % 3) as usize];
            }
            if r.next() % 4 == 0 {
                tm.wday = (r.next() % 12) as i32 - 2;
                tm.mon = (r.next() % 17) as i32 - 2;
                tm.hour = (r.next() % 33) as i32 - 2;
            }
            let mut f = String::new();
            for _ in 0..3 {
                f.push('%');
                let conv = convs[(r.next() % convs.len() as u64) as usize] as char;
                let yearish = matches!(conv, 'C' | 'Y' | 'G' | 'F' | 'c');
                f.push_str(
                    ["", "_", "0", "^", "#", "-", "^#"]
                        [(r.next() % if yearish { 5 } else { 7 }) as usize],
                );
                if !yearish || r.next() % 2 == 0 {
                    f.push_str(["", "1", "3", "12", "300"][(r.next() % 5) as usize]);
                }
                f.push_str(["", "", "", "", "E", "O"][(r.next() % 6) as usize]);
                f.push(conv);
                f.push(' ');
            }
            f.push_str(["", "", "%", "%5", "%E"][(r.next() % 5) as usize]);
            let (fs, mut hb, mut ob) = (cs(&f), [0u8; 256], [0u8; 256]);
            let n = unsafe { strftime(hb.as_mut_ptr(), 256, fs.as_ptr().cast(), &tm) };
            let m = t.x(
                imp_strftime,
                &[addr(ob.as_mut_ptr()), 256, p(&fs), ptr(&tm)],
            ) as usize;
            assert_eq!(
                String::from_utf8_lossy(&ob[..m]),
                String::from_utf8_lossy(&hb[..n]),
                "{f:?} {secs}"
            );
        }
        let mut wb = [0u32; 16];
        let wf: std::vec::Vec<u32> = "%Y-%m é".chars().map(|c| c as u32).chain([0]).collect();
        let tm = breakdown(0).unwrap();
        assert_eq!(
            t.x(
                imp___wcsftime_l,
                &[addr(wb.as_mut_ptr()), 16, addr(wf.as_ptr()), ptr(&tm), 0]
            ),
            9
        );
        assert_eq!(
            &wb[..10],
            "1970-01 é\0"
                .chars()
                .map(|c| c as u32)
                .collect::<std::vec::Vec<_>>()
                .as_slice()
        );
    }
}
