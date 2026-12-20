use crate::*;
use core::ptr;

pub const fn offsets<const N: usize>(s: &[u8]) -> [u16; N] {
    let mut o = [0u16; N];
    let (mut i, mut k) = (0, 1);
    while k < N {
        if s[i] == 0 {
            o[k] = (i + 1) as u16;
            k += 1;
        }
        i += 1;
    }
    o
}

fn diff(a: u64, b: u64, n: usize, fold: fn(u8) -> u8) -> i32 {
    for i in 0..n as u64 {
        let (x, y) = (fold(rd(a + i)), fold(rd(b + i)));
        if x != y || x == 0 {
            return x as i32 - y as i32;
        }
    }
    0
}

fn wdiff(a: u64, b: u64, n: usize, stop_at_nul: bool) -> i32 {
    for i in 0..n as u64 {
        let (x, y) = (rd::<u32>(a + 4 * i), rd::<u32>(b + 4 * i));
        if x != y || (stop_at_nul && x == 0) {
            return x.cmp(&y) as i32;
        }
    }
    0
}

fn memdiff(a: &[u8], b: &[u8]) -> i32 {
    a.iter()
        .zip(b)
        .find(|(x, y)| x != y)
        .map_or(0, |(x, y)| *x as i32 - *y as i32)
}

fn find<T: PartialEq>(h: &[T], n: &[T]) -> Option<usize> {
    match n.len() {
        0 => Some(0),
        k => h.windows(k).position(|w| w == n),
    }
}

fn at<T>(base: u64, i: Option<usize>) -> u64 {
    i.map_or(0, |i| base + (i * size_of::<T>()) as u64)
}

fn back(s: &[u8], l: usize) -> usize {
    s[..l].iter().rposition(|&b| b != b'/').map_or(0, |i| i + 1)
}

fn id(b: u8) -> u8 {
    b
}

fn lower(b: u8) -> u8 {
    b.to_ascii_lowercase()
}

fn copy(d: u64, s: u64, n: usize) {
    unsafe { ptr::copy(s as usize as *const u8, d as usize as *mut u8, n) }
}

fn dup(s: &[u8]) -> u64 {
    match malloc(s.len()) {
        0 => 0,
        p => {
            slice_mut(p, s.len()).copy_from_slice(s);
            p
        }
    }
}

fn set(s: u64) -> [bool; 256] {
    let mut t = [false; 256];
    cstr(s).iter().for_each(|&b| t[b as usize] = true);
    t
}

fn span(s: u64, set: &[bool; 256], inside: bool) -> usize {
    let t = cstr(s);
    t.iter()
        .position(|&b| set[b as usize] != inside)
        .unwrap_or(t.len())
}

static ERRORS: &[u8] = b"\
Success\0Operation not permitted\0No such file or directory\0No such process\0\
Interrupted system call\0Input/output error\0No such device or address\0\
Argument list too long\0Exec format error\0Bad file descriptor\0No child processes\0\
Resource temporarily unavailable\0Cannot allocate memory\0Permission denied\0Bad address\0\
Block device required\0Device or resource busy\0File exists\0Invalid cross-device link\0\
No such device\0Not a directory\0Is a directory\0Invalid argument\0\
Too many open files in system\0Too many open files\0Inappropriate ioctl for device\0\
Text file busy\0File too large\0No space left on device\0Illegal seek\0\
Read-only file system\0Too many links\0Broken pipe\0Numerical argument out of domain\0\
Numerical result out of range\0Resource deadlock avoided\0File name too long\0\
No locks available\0Function not implemented\0Directory not empty\0\
Too many levels of symbolic links\0Unknown error 41\0No message of desired type\0\
Identifier removed\0Channel number out of range\0Level 2 not synchronized\0Level 3 halted\0\
Level 3 reset\0Link number out of range\0Protocol driver not attached\0\
No CSI structure available\0Level 2 halted\0Invalid exchange\0Invalid request descriptor\0\
Exchange full\0No anode\0Invalid request code\0Invalid slot\0Unknown error 58\0\
Bad font file format\0Device not a stream\0No data available\0Timer expired\0\
Out of streams resources\0Machine is not on the network\0Package not installed\0\
Object is remote\0Link has been severed\0Advertise error\0Srmount error\0\
Communication error on send\0Protocol error\0Multihop attempted\0RFS specific error\0\
Bad message\0Value too large for defined data type\0Name not unique on network\0\
File descriptor in bad state\0Remote address changed\0\
Can not access a needed shared library\0Accessing a corrupted shared library\0\
.lib section in a.out corrupted\0Attempting to link in too many shared libraries\0\
Cannot exec a shared library directly\0Invalid or incomplete multibyte or wide character\0\
Interrupted system call should be restarted\0Streams pipe error\0Too many users\0\
Socket operation on non-socket\0Destination address required\0Message too long\0\
Protocol wrong type for socket\0Protocol not available\0Protocol not supported\0\
Socket type not supported\0Operation not supported\0Protocol family not supported\0\
Address family not supported by protocol\0Address already in use\0\
Cannot assign requested address\0Network is down\0Network is unreachable\0\
Network dropped connection on reset\0Software caused connection abort\0\
Connection reset by peer\0No buffer space available\0\
Transport endpoint is already connected\0Transport endpoint is not connected\0\
Cannot send after transport endpoint shutdown\0Too many references: cannot splice\0\
Connection timed out\0Connection refused\0Host is down\0No route to host\0\
Operation already in progress\0Operation now in progress\0Stale file handle\0\
Structure needs cleaning\0Not a XENIX named type file\0No XENIX semaphores available\0\
Is a named type file\0Remote I/O error\0Disk quota exceeded\0No medium found\0\
Wrong medium type\0Operation canceled\0Required key not available\0Key has expired\0\
Key has been revoked\0Key was rejected by service\0Owner died\0State not recoverable\0\
Operation not possible due to RF-kill\0Memory page has hardware error\0";
static ERROR_AT: [u16; 134] = offsets(ERRORS);

pub fn strerror(e: i32) -> Option<u64> {
    ERROR_AT.get(e as usize).map(|&o| addr(&ERRORS[o as usize]))
}

static NAMES: &[u8] = b"\
0\0EPERM\0ENOENT\0ESRCH\0EINTR\0EIO\0ENXIO\0E2BIG\0ENOEXEC\0EBADF\0ECHILD\0EAGAIN\0ENOMEM\0EACCES\0EFAULT\0\
ENOTBLK\0EBUSY\0EEXIST\0EXDEV\0ENODEV\0ENOTDIR\0EISDIR\0EINVAL\0ENFILE\0EMFILE\0ENOTTY\0ETXTBSY\0EFBIG\0ENOSPC\0\
ESPIPE\0EROFS\0EMLINK\0EPIPE\0EDOM\0ERANGE\0EDEADLK\0ENAMETOOLONG\0ENOLCK\0ENOSYS\0ENOTEMPTY\0ELOOP\0\0ENOMSG\0\
EIDRM\0ECHRNG\0EL2NSYNC\0EL3HLT\0EL3RST\0ELNRNG\0EUNATCH\0ENOCSI\0EL2HLT\0EBADE\0EBADR\0EXFULL\0ENOANO\0\
EBADRQC\0EBADSLT\0\0EBFONT\0ENOSTR\0ENODATA\0ETIME\0ENOSR\0ENONET\0ENOPKG\0EREMOTE\0ENOLINK\0EADV\0ESRMNT\0\
ECOMM\0EPROTO\0EMULTIHOP\0EDOTDOT\0EBADMSG\0EOVERFLOW\0ENOTUNIQ\0EBADFD\0EREMCHG\0ELIBACC\0ELIBBAD\0ELIBSCN\0\
ELIBMAX\0ELIBEXEC\0EILSEQ\0ERESTART\0ESTRPIPE\0EUSERS\0ENOTSOCK\0EDESTADDRREQ\0EMSGSIZE\0EPROTOTYPE\0\
ENOPROTOOPT\0EPROTONOSUPPORT\0ESOCKTNOSUPPORT\0EOPNOTSUPP\0EPFNOSUPPORT\0EAFNOSUPPORT\0EADDRINUSE\0\
EADDRNOTAVAIL\0ENETDOWN\0ENETUNREACH\0ENETRESET\0ECONNABORTED\0ECONNRESET\0ENOBUFS\0EISCONN\0ENOTCONN\0\
ESHUTDOWN\0ETOOMANYREFS\0ETIMEDOUT\0ECONNREFUSED\0EHOSTDOWN\0EHOSTUNREACH\0EALREADY\0EINPROGRESS\0ESTALE\0\
EUCLEAN\0ENOTNAM\0ENAVAIL\0EISNAM\0EREMOTEIO\0EDQUOT\0ENOMEDIUM\0EMEDIUMTYPE\0ECANCELED\0ENOKEY\0EKEYEXPIRED\0\
EKEYREVOKED\0EKEYREJECTED\0EOWNERDEAD\0ENOTRECOVERABLE\0ERFKILL\0EHWPOISON\0";
static NAME_AT: [u16; 134] = offsets(NAMES);

// strerrorname_np, which printf's %#m prints; None where Linux has no such error
pub fn errname(e: i32) -> Option<u64> {
    let a = addr(&NAMES[*NAME_AT.get(e as usize)? as usize]);
    (rd::<u8>(a) != 0).then_some(a)
}

fn unknown(e: i32, buf: u64, n: usize) -> u64 {
    let mut s = alloc::format!("Unknown error {e}").into_bytes();
    s.truncate(n.saturating_sub(1));
    if n > 0 {
        put_str(buf, &s);
    }
    buf
}

pub fn strerror_c(c: &Ctx, e: i32) -> u64 {
    strerror(e).unwrap_or_else(|| unknown(e, addr(unsafe { &(*thread(c)).buf }), 32))
}

static DOT: &core::ffi::CStr = c".";

imports! {
    fn imp_memcpy(d: u64, s: u64, n: usize) -> u64 {
        unsafe { ptr::copy_nonoverlapping(s as usize as *const u8, d as usize as *mut u8, n) };
        d
    }

    fn imp_memmove(d: u64, s: u64, n: usize) -> u64 {
        copy(d, s, n);
        d
    }

    fn imp_memset(d: u64, v: i32, n: usize) -> u64 {
        unsafe { ptr::write_bytes(d as usize as *mut u8, v as u8, n) };
        d
    }

    fn imp_memcmp | imp_bcmp(a: u64, b: u64, n: usize) -> i32 {
        memdiff(slice(a, n), slice(b, n))
    }

    fn imp_memchr(s: u64, v: i32, n: usize) -> u64 {
        at::<u8>(s, slice::<u8>(s, n).iter().position(|&b| b == v as u8))
    }

    fn imp_strlen(s: u64) -> usize {
        len::<u8>(s)
    }

    fn imp_strnlen(s: u64, n: usize) -> usize {
        nlen::<u8>(s, n)
    }

    // the C locale collates by byte
    fn imp_strcmp | imp_strcoll | imp___strcoll_l(a: u64, b: u64) -> i32 {
        diff(a, b, usize::MAX, id)
    }

    fn imp_strncmp(a: u64, b: u64, n: usize) -> i32 {
        diff(a, b, n, id)
    }

    fn imp_strcasecmp(a: u64, b: u64) -> i32 {
        diff(a, b, usize::MAX, lower)
    }

    fn imp_strncasecmp(a: u64, b: u64, n: usize) -> i32 {
        diff(a, b, n, lower)
    }

    fn imp___strxfrm_l(d: u64, s: u64, n: usize, _l: u64) -> usize {
        let s = cstr(s);
        if s.len() < n {
            put_str(d, s);
        }
        s.len()
    }

    fn imp_strcpy(d: u64, s: u64) -> u64 {
        copy(d, s, len::<u8>(s) + 1);
        d
    }

    fn imp_stpcpy(d: u64, s: u64) -> u64 {
        let n = len::<u8>(s);
        copy(d, s, n + 1);
        d + n as u64
    }

    fn imp_strncpy(d: u64, s: u64, n: usize) -> u64 {
        let k = nlen::<u8>(s, n);
        copy(d, s, k);
        slice_mut::<u8>(d + k as u64, n - k).fill(0);
        d
    }

    fn imp_strcat(d: u64, s: u64) -> u64 {
        copy(d + len::<u8>(d) as u64, s, len::<u8>(s) + 1);
        d
    }

    fn imp_strchr(s: u64, v: i32) -> u64 {
        let t = cstr(s);
        at::<u8>(s, match v as u8 {
            0 => Some(t.len()),
            v => t.iter().position(|&b| b == v),
        })
    }

    fn imp_strrchr(s: u64, v: i32) -> u64 {
        let t = cstr(s);
        at::<u8>(s, match v as u8 {
            0 => Some(t.len()),
            v => t.iter().rposition(|&b| b == v),
        })
    }

    fn imp_strstr(h: u64, n: u64) -> u64 {
        at::<u8>(h, find(cstr(h), cstr(n)))
    }

    fn imp_strspn(s: u64, a: u64) -> usize {
        span(s, &set(a), true)
    }

    fn imp_strcspn(s: u64, r: u64) -> usize {
        span(s, &set(r), false)
    }

    fn imp_strpbrk(s: u64, a: u64) -> u64 {
        let i = span(s, &set(a), false);
        match rd::<u8>(s + i as u64) {
            0 => 0,
            _ => s + i as u64,
        }
    }

    fn imp_strdup(s: u64) -> u64 {
        dup(slice(s, len::<u8>(s) + 1))
    }

    fn imp_strtok_r(s: u64, delim: u64, save: u64) -> u64 {
        let d = set(delim);
        let s = match s {
            0 => rd::<u64>(save),
            s => s,
        };
        let start = s + span(s, &d, true) as u64;
        if rd::<u8>(start) == 0 {
            wr(save, start);
            return 0;
        }
        let end = start + span(start, &d, false) as u64;
        match rd::<u8>(end) {
            0 => wr(save, end),
            _ => {
                wr(end, 0u8);
                wr(save, end + 1);
            }
        }
        start
    }

    fn imp_strerror[c](e: i32) -> u64 {
        strerror_c(c, e)
    }

    fn imp_strerror_r(e: i32, buf: u64, n: usize) -> u64 {
        strerror(e).unwrap_or_else(|| unknown(e, buf, n))
    }

    fn imp___xpg_strerror_r(e: i32, buf: u64, n: usize) -> i32 {
        match strerror(e) {
            None => {
                unknown(e, buf, n);
                EINVAL
            }
            Some(m) => {
                let m = cstr(m);
                let k = m.len().min(n.saturating_sub(1));
                if n > 0 {
                    put_str(buf, &m[..k]);
                }
                if k < m.len() { ERANGE } else { 0 }
            }
        }
    }

    fn imp_dirname(p: u64) -> u64 {
        let s = match p {
            0 => return addr(DOT.as_ptr()),
            p => cstr(p),
        };
        let mut last = s.iter().rposition(|&b| b == b'/');
        if let Some(l) = last.filter(|&l| l != 0 && l + 1 == s.len())
            && back(s, l) != 0
        {
            last = s[..back(s, l)].iter().rposition(|&b| b == b'/');
        }
        match last {
            None => addr(DOT.as_ptr()),
            Some(l) => {
                let end = match back(s, l) {
                    0 if l == 1 => 2,
                    0 => 1,
                    r => r,
                };
                wr(p + end as u64, 0u8);
                p
            }
        }
    }

    fn imp___xpg_basename(p: u64) -> u64 {
        let s = match p {
            0 => return addr(DOT.as_ptr()),
            p => cstr(p),
        };
        match s.iter().rposition(|&b| b == b'/') {
            _ if s.is_empty() => addr(DOT.as_ptr()),
            None => p,
            Some(l) if l + 1 < s.len() => p + l as u64 + 1,
            Some(l) => match back(s, l) {
                0 => p + s.len() as u64 - 1,
                e => {
                    wr(p + e as u64, 0u8);
                    p + s[..e].iter().rposition(|&b| b == b'/').map_or(0, |i| i + 1) as u64
                }
            },
        }
    }

    fn imp_gettext(msg: u64) -> u64 {
        msg
    }

    fn imp_dgettext(_domain: u64, msg: u64) -> u64 {
        msg
    }

    fn imp_bindtextdomain(_domain: u64, dir: u64) -> u64 {
        match dir {
            0 => addr(c"/usr/share/locale".as_ptr()),
            d => d,
        }
    }

    fn imp_bind_textdomain_codeset(_domain: u64, codeset: u64) -> u64 {
        codeset
    }

    fn imp_wcslen(s: u64) -> usize {
        len::<u32>(s)
    }

    fn imp_wcsnlen(s: u64, n: usize) -> usize {
        nlen::<u32>(s, n)
    }

    fn imp_wcscmp(a: u64, b: u64) -> i32 {
        wdiff(a, b, usize::MAX, true)
    }

    fn imp_wcsncmp(a: u64, b: u64, n: usize) -> i32 {
        wdiff(a, b, n, true)
    }

    fn imp_wmemcmp(a: u64, b: u64, n: usize) -> i32 {
        wdiff(a, b, n, false)
    }

    fn imp___wcscoll_l(a: u64, b: u64, _l: u64) -> i32 {
        wdiff(a, b, usize::MAX, true)
    }

    fn imp___wcsxfrm_l(d: u64, s: u64, n: usize, _l: u64) -> usize {
        let k = len::<u32>(s);
        if k < n {
            copy(d, s, 4 * (k + 1));
        }
        k
    }

    fn imp_wcsncpy(d: u64, s: u64, n: usize) -> u64 {
        let k = nlen::<u32>(s, n);
        copy(d, s, 4 * k);
        slice_mut::<u32>(d + 4 * k as u64, n - k).fill(0);
        d
    }

    fn imp_wcsdup(s: u64) -> u64 {
        dup(slice(s, 4 * (len::<u32>(s) + 1)))
    }

    fn imp_wcsstr(h: u64, n: u64) -> u64 {
        at::<u32>(h, find(wstr(h), wstr(n)))
    }

    fn imp_wmemchr(s: u64, v: u32, n: usize) -> u64 {
        at::<u32>(s, slice::<u32>(s, n).iter().position(|&w| w == v))
    }

    fn imp_wmemcpy(d: u64, s: u64, n: usize) -> u64 {
        unsafe { ptr::copy_nonoverlapping(s as usize as *const u32, d as usize as *mut u32, n) };
        d
    }

    fn imp_wmemmove(d: u64, s: u64, n: usize) -> u64 {
        copy(d, s, 4 * n);
        d
    }

    fn imp_wmemset(d: u64, v: u32, n: usize) -> u64 {
        slice_mut::<u32>(d, n).fill(v);
        d
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::vec::Vec;

    unsafe extern "C" {
        fn strcmp(a: *const u8, b: *const u8) -> i32;
        fn strncasecmp(a: *const u8, b: *const u8, n: usize) -> i32;
        fn strerror(e: i32) -> *const u8;
        fn dirname(p: *mut u8) -> *const u8;
        fn __xpg_basename(p: *mut u8) -> *const u8;
    }

    fn bytes(r: &mut Rng) -> Vec<u8> {
        let n = r.next() % 6;
        (0..n)
            .map(|_| b"aAbB\xff\x80z"[(r.next() % 7) as usize])
            .chain([0])
            .collect()
    }

    #[test]
    fn compare_like_glibc() {
        let (mut t, mut r) = (T::new(), Rng(7));
        for _ in 0..2000 {
            let (a, b) = (bytes(&mut r), bytes(&mut r));
            let (pa, pb) = (addr(a.as_ptr()), addr(b.as_ptr()));
            let n = (r.next() % 7) as usize;
            let m = n.min(a.len()).min(b.len());
            assert_eq!(t.x(imp_strcmp, &[pa, pb]) as i32, unsafe {
                strcmp(a.as_ptr(), b.as_ptr())
            });
            assert_eq!(t.x(imp_strncasecmp, &[pa, pb, n as u64]) as i32, unsafe {
                strncasecmp(a.as_ptr(), b.as_ptr(), n)
            });
            assert_eq!(
                (t.x(imp_memcmp, &[pa, pb, m as u64]) as i32).signum(),
                a[..m].cmp(&b[..m]) as i32
            );
        }
    }

    #[test]
    fn search_and_copy() {
        let mut t = T::new();
        let s = cs("hello, world");
        let ps = p(&s);
        assert_eq!(t.x(imp_strchr, &[ps, b'o' as u64]), ps + 4);
        assert_eq!(t.x(imp_strrchr, &[ps, b'o' as u64]), ps + 8);
        assert_eq!(t.x(imp_strchr, &[ps, 0]), ps + 12);
        assert_eq!(t.x(imp_strstr, &[ps, p(&cs("wor"))]), ps + 7);
        assert_eq!(t.x(imp_strstr, &[ps, p(&cs("xyz"))]), 0);
        assert_eq!(t.x(imp_strspn, &[ps, p(&cs("leh"))]), 4);
        assert_eq!(t.x(imp_strcspn, &[ps, p(&cs(" ,"))]), 5);
        assert_eq!(t.x(imp_strpbrk, &[ps, p(&cs("wd"))]), ps + 7);
        assert_eq!(t.x(imp_memchr, &[ps, b'w' as u64, 12]), ps + 7);
        let mut buf = [b'x'; 16];
        let pb = addr(buf.as_mut_ptr());
        assert_eq!(t.x(imp_stpcpy, &[pb, p(&cs("ab"))]), pb + 2);
        t.x(imp_strcat, &[pb, p(&cs("cd"))]);
        assert_eq!(&buf[..5], b"abcd\0");
        t.x(imp_strncpy, &[pb, p(&cs("z")), 4]);
        assert_eq!(&buf[..6], b"z\0\0\0\0x");
        let d = t.x(imp_strdup, &[ps]);
        assert_eq!(cstr(d), b"hello, world");
        let mut tok = *b"a,,b, c\0";
        let (save, mut out) = (std::boxed::Box::new(0u64), Vec::new());
        let mut s = addr(tok.as_mut_ptr());
        while let w @ 1.. = t.x(imp_strtok_r, &[s, p(&cs(", ")), ptr(&*save)]) {
            out.push(cstr(w).to_vec());
            s = 0;
        }
        assert_eq!(out, [b"a".to_vec(), b"b".to_vec(), b"c".to_vec()]);
    }

    #[test]
    fn errors_like_glibc() {
        let mut t = T::new();
        for e in -3..140 {
            let ours = t.x(imp_strerror, &[e as u64]);
            assert_eq!(cstr(ours), cstr(addr(unsafe { strerror(e) })), "errno {e}");
        }
        let mut buf = [0u8; 8];
        assert_eq!(
            t.x(imp___xpg_strerror_r, &[2, addr(buf.as_mut_ptr()), 8]) as i32,
            ERANGE
        );
        assert_eq!(&buf, b"No such\0");
    }

    #[test]
    fn path_parts_like_glibc() {
        let mut t = T::new();
        for path in [
            "",
            "/",
            "//",
            "///",
            "a",
            "a/",
            "/a",
            "//a",
            "a/b",
            "a//b//",
            "/usr/lib/",
            "//x/y",
            "x///",
        ] {
            let (mut ours, mut host) = (
                cs(path).into_bytes_with_nul(),
                cs(path).into_bytes_with_nul(),
            );
            let r = t.x(imp_dirname, &[addr(ours.as_mut_ptr())]);
            assert_eq!(
                cstr(r),
                cstr(addr(unsafe { dirname(host.as_mut_ptr()) })),
                "dirname {path}"
            );
            let (mut ours, mut host) = (
                cs(path).into_bytes_with_nul(),
                cs(path).into_bytes_with_nul(),
            );
            let r = t.x(imp___xpg_basename, &[addr(ours.as_mut_ptr())]);
            assert_eq!(
                cstr(r),
                cstr(addr(unsafe { __xpg_basename(host.as_mut_ptr()) })),
                "basename {path}"
            );
        }
    }

    #[test]
    fn wide_strings() {
        let mut t = T::new();
        let a: Vec<u32> = "héllo\0".chars().map(|c| c as u32).collect();
        let b: Vec<u32> = "hélp\0".chars().map(|c| c as u32).collect();
        let (pa, pb) = (addr(a.as_ptr()), addr(b.as_ptr()));
        assert_eq!(t.x(imp_wcslen, &[pa]), 5);
        assert_eq!(t.x(imp_wcscmp, &[pa, pb]) as i32, -1);
        assert_eq!(t.x(imp_wcsncmp, &[pa, pb, 3]), 0);
        assert_eq!(
            t.x(imp_wcsstr, &[pa, addr([0x6cu32, 0x6f, 0].as_ptr())]),
            pa + 12
        );
        assert_eq!(t.x(imp_wmemchr, &[pa, 0xe9, 5]), pa + 4);
        let d = t.x(imp_wcsdup, &[pa]);
        assert_eq!(wstr(d), &a[..5]);
    }
}
