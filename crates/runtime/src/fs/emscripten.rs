use super::*;
use crate::libc::Timespec;
use crate::net::is_socket;
use alloc::vec;
use core::sync::atomic::{AtomicU64, Ordering};

const S_IFSOCK: u32 = 0o140000;

#[repr(C)]
struct IoVec {
    base: *const u8,
    len: usize,
}

#[repr(C)]
pub(crate) struct HostStat {
    dev: u32,
    mode: u32,
    nlink: usize,
    uid: u32,
    gid: u32,
    rdev: u32,
    size: i64,
    blksize: i32,
    blocks: i32,
    times: [Timespec; 3],
    ino: u64,
}

#[repr(C)]
struct Stat {
    dev: u64,
    ino: u64,
    mode: u32,
    nlink: u32,
    uid: u32,
    gid: u32,
    rdev: u64,
    pad: u64,
    size: i64,
    blksize: i32,
    pad2: i32,
    blocks: i64,
    times: [[i64; 2]; 3],
    unused: [i32; 2],
}

#[repr(C)]
struct HostStatvfs {
    bsize: usize,
    frsize: usize,
    blocks: u64,
    bfree: u64,
    bavail: u64,
    files: u64,
    ffree: u64,
    favail: u64,
    fsid: usize,
    #[cfg(target_pointer_width = "32")]
    unused: u32,
    flag: usize,
    namemax: usize,
    spare: [i32; 6],
}

#[repr(C)]
struct Statvfs {
    bsize: u64,
    frsize: u64,
    blocks: u64,
    bfree: u64,
    bavail: u64,
    files: u64,
    ffree: u64,
    favail: u64,
    fsid: u64,
    flag: u64,
    namemax: u64,
    spare: [i32; 6],
}

const _: () = assert!(
    size_of::<HostStat>() == if usize::BITS == 32 { 96 } else { 104 }
        && size_of::<Stat>() == 128
        && size_of::<HostStatvfs>() == if usize::BITS == 32 { 96 } else { 112 }
        && size_of::<Statvfs>() == 112
);

unsafe extern "C" {
    fn stat(path: *const c_char, st: *mut HostStat) -> i32;
    fn lstat(path: *const c_char, st: *mut HostStat) -> i32;
    fn fstat(fd: i32, st: *mut HostStat) -> i32;
    fn statvfs(path: *const c_char, st: *mut HostStatvfs) -> i32;
    fn writev(fd: i32, iov: *const IoVec, n: i32) -> isize;
    fn dup2(fd: i32, to: i32) -> i32;
    fn readlink(path: *const c_char, buf: *mut c_char, n: usize) -> isize;
}

// Linux fixes it at exec.
static EXE_PATH: AtomicU64 = AtomicU64::new(0);

pub fn locate_exe(argv0: u64) {
    let resolved = unsafe { sys::realpath(argv0 as usize as *const c_char, core::ptr::null_mut()) };
    let path = match addr(resolved) {
        0 => argv0,
        p => p,
    };
    EXE_PATH.store(path, Ordering::Relaxed);
}

// Emscripten fails a read of an empty pipe, Linux waits.
fn read_pipe(fd: i32, buf: *mut c_void, n: usize) -> isize {
    const FIFO: u32 = 0o010000;
    loop {
        let r = unsafe { sys::read(fd, buf, n) };
        if r >= 0 || errno() != EAGAIN {
            return r;
        }
        let mut st = core::mem::MaybeUninit::<HostStat>::uninit();
        unsafe {
            let e = *sys::__errno_location();
            let waits = fstat(fd, st.as_mut_ptr()) == 0
                && st.assume_init_ref().mode & 0o170000 == FIFO
                && sys::fcntl(fd, F_GETFL) & crate::net::O_NONBLOCK == 0;
            if !waits {
                *sys::__errno_location() = e;
                return r;
            }
        }
        let _ = crate::sync::sleep(100_000);
    }
}

// As on Linux, an error after progress reports the progress.
fn sendfile(out: i32, inp: i32, off: u64, n: usize) -> Result<usize, i32> {
    if is_socket(inp) {
        return Err(EINVAL);
    }
    let mut buf = vec![0u8; n.min(1 << 16)];
    let mut done = 0;
    while done < n {
        let want = (n - done).min(buf.len());
        let at = (off != 0).then(|| rd::<i64>(off));
        let k = match read(inp, &mut buf[..want], at) {
            Ok(0) => break,
            Ok(k) => k,
            Err(e) if done == 0 => return Err(e),
            Err(_) => break,
        };
        let sent = match crate::net::write(out, addr(buf.as_ptr()), k) {
            Some(r) => r.map(|s| s as usize),
            None => write(out, &buf[..k]).map(|()| k),
        };
        let took = sent.unwrap_or(0);
        match at {
            Some(at) => wr(off, at + took as i64),
            None if took < k => {
                let _ = lseek(inp, took as i64 - k as i64, SEEK_CUR);
            }
            None => {}
        }
        done += took;
        match sent {
            Ok(s) if s == k => {}
            Err(e) if done == 0 => return Err(e),
            _ => break,
        }
    }
    Ok(done)
}

fn put_stat(c: &Ctx, out: u64, f: impl FnOnce(&mut HostStat) -> i32) -> i32 {
    let mut h: HostStat = unsafe { core::mem::zeroed() };
    let r = ok(c, f(&mut h));
    if r == 0 {
        let time = |t: &Timespec| [t.sec, t.nsec as i64];
        wr(
            out,
            Stat {
                dev: h.dev.into(),
                ino: h.ino,
                mode: h.mode,
                nlink: h.nlink as u32,
                uid: h.uid,
                gid: h.gid,
                rdev: h.rdev.into(),
                pad: 0,
                size: h.size,
                blksize: h.blksize,
                pad2: 0,
                blocks: h.blocks.into(),
                times: h.times.each_ref().map(time),
                unused: [0; 2],
            },
        );
    }
    r
}

imports! {
    fn imp_stat[c](path: *mut c_char, out: u64) -> i32 {
        put_stat(c, out, |h| unsafe { stat(path, h) })
    }

    fn imp_lstat[c](path: *mut c_char, out: u64) -> i32 {
        put_stat(c, out, |h| unsafe { lstat(path, h) })
    }

    // A socket is /dev/null underneath.
    fn imp_fstat[c](fd: i32, out: u64) -> i32 {
        put_stat(c, out, |h| {
            let r = unsafe { fstat(fd, h) };
            if is_socket(fd) {
                (h.mode, h.rdev) = (S_IFSOCK | 0o777, 0);
            }
            r
        })
    }

    fn imp_statvfs[c](path: *mut c_char, out: u64) -> i32 {
        let mut h: HostStatvfs = unsafe { core::mem::zeroed() };
        let r = ok(c, unsafe { statvfs(path, &mut h) });
        if r == 0 {
            wr(
                out,
                Statvfs {
                    bsize: h.bsize as u64,
                    frsize: h.frsize as u64,
                    blocks: h.blocks,
                    bfree: h.bfree,
                    bavail: h.bavail,
                    files: h.files,
                    ffree: h.ffree,
                    favail: h.favail,
                    fsid: h.fsid as u64,
                    flag: h.flag as u64,
                    namemax: h.namemax as u64,
                    spare: [0; 6],
                },
            );
        }
        r
    }

    fn imp_close[c](fd: i32) -> i32 {
        crate::net::release(fd);
        ok(c, unsafe { sys::close(fd) })
    }

    fn imp_read[c](fd: i32, buf: u64, n: usize) -> i64 {
        match crate::net::read(fd, buf, n) {
            Some(r) => or(c, r, -1),
            None => ok(c, read_pipe(fd, buf as usize as *mut c_void, n)) as i64,
        }
    }

    fn imp_write[c](fd: i32, buf: u64, n: usize) -> i64 {
        match crate::net::write(fd, buf, n) {
            Some(r) => or(c, r, -1),
            None => ok(c, unsafe { crate::libc::write(fd, buf as usize as *const c_void, n) }) as i64,
        }
    }

    // one message, as with Linux's sendmsg
    fn imp_writev[c](fd: i32, iov: u64, n: i32) -> i64 {
        let field = |a: u64| usize::try_from(rd::<u64>(a)).unwrap_or(usize::MAX);
        let v: Vec<IoVec> = (0..n.max(0) as u64)
            .map(|i| IoVec { base: field(iov + 16 * i) as *const u8, len: field(iov + 16 * i + 8) })
            .collect();
        match is_socket(fd) {
            true => {
                let data: Vec<u8> = v.iter().flat_map(|v| slice::<u8>(addr(v.base), v.len)).copied().collect();
                let r = crate::net::write(fd, addr(data.as_ptr()), data.len());
                or(c, r.unwrap_or(Err(EBADF)), -1)
            }
            false => ok(c, unsafe { writev(fd, v.as_ptr(), n) }) as i64,
        }
    }

    fn imp_lseek[c](fd: i32, off: i64, whence: i32) -> i64 {
        match is_socket(fd) {
            true => or(c, Err(ESPIPE), -1),
            false => ok(c, unsafe { sys::lseek(fd, off, whence) }),
        }
    }

    fn imp_sendfile[c](out: i32, inp: i32, off: u64, n: usize) -> i64 {
        or(c, sendfile(out, inp, off, n).map(|k| k as i64), -1)
    }

    // A socket has one fd: dup2 may replace it but not copy it.
    fn imp_dup2[c](fd: i32, to: i32) -> i32 {
        if fd != to && is_socket(fd) {
            return or(c, Err(EOPNOTSUPP), -1);
        }
        let r = ok(c, unsafe { dup2(fd, to) });
        if r >= 0 && fd != to {
            crate::net::release(to);
        }
        r
    }

    fn imp_readlink[c](path: *mut c_char, buf: *mut c_char, n: usize) -> i64 {
        match cstr(addr(path)) {
            b"/proc/self/exe" if n == 0 => or(c, Err(EINVAL), -1),
            b"/proc/self/exe" => {
                let exe = cstr(EXE_PATH.load(Ordering::Relaxed));
                let n = exe.len().min(n);
                slice_mut(addr(buf), n).copy_from_slice(&exe[..n]);
                n as i64
            }
            _ => ok(c, unsafe { readlink(path, buf, n) }) as i64,
        }
    }

    fn imp_fcntl[c](fd: i32, cmd: i32, arg: u64) -> i32 {
        let r = match cmd {
            F_GETFL => match unsafe { sys::fcntl(fd, F_GETFL) } {
                -1 => -1,
                f => oflags(f, false),
            },
            F_SETFL => unsafe { sys::fcntl(fd, F_SETFL, oflags(arg as i32, true)) },
            // F_DUPFD, F_DUPFD_CLOEXEC
            0 | 1030 if is_socket(fd) => return or(c, Err(EOPNOTSUPP), -1),
            // F_GETLK, F_SETLK, F_SETLKW: Emscripten uses the 64-bit numbers on wasm32.
            #[cfg(target_pointer_width = "32")]
            5..=7 => unsafe { sys::fcntl(fd, cmd + 7, arg as usize) },
            _ => unsafe { sys::fcntl(fd, cmd, arg as usize) },
        };
        ok(c, r)
    }
}
