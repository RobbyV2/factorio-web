use crate::fmt::scan;
use crate::locale::{Bad, utf8_decode, utf8_encode};
use crate::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ffi::{c_char, c_void};

const ESPIPE: i32 = 29;
pub(crate) const O_WRONLY: i32 = 1;
pub(crate) const O_RDWR: i32 = 2;
pub(crate) const O_CREAT: i32 = 0o100;
pub(crate) const O_EXCL: i32 = 0o200;
pub(crate) const O_TRUNC: i32 = 0o1000;
const O_APPEND: i32 = 0o2000;
const O_CLOEXEC: i32 = 0o2000000;
const F_DUPFD: i32 = 0;
const F_GETFD: i32 = 1;
pub(crate) const F_GETFL: i32 = 3;
const F_SETFL: i32 = 4;
const SEEK_CUR: i32 = 1;
const SEEK_END: i32 = 2;
const PATH_MAX: usize = 4096;
const WEOF: u32 = u32::MAX;
const DIRENT_NAME: u64 = 19;
// glibc sizes a stream buffer by st_blksize: 4096 on Linux file systems and pipes and on Emscripten's file systems.
const BLOCK: usize = 4096;
const BUFSIZ: usize = 8192;

// glibc bypasses buffers smaller than 128 bytes. Most larger buffers have a power-of-two size.
fn direct_bytes(n: usize, cap: usize) -> usize {
    match cap {
        ..128 => n,
        _ if cap.is_power_of_two() => blocks::direct(n as u64, (cap - 1) as u64) as usize,
        _ => n - n % cap,
    }
}

#[test]
fn buffered_tail_matches_glibc_block_rule() {
    for cap in (1..=BUFSIZ).chain((13..usize::BITS).map(|k| 1usize << k)) {
        for n in [0, 1, cap - 1, cap, cap + 1, usize::MAX - cap, usize::MAX] {
            let want = if cap < 128 { n } else { n / cap * cap };
            assert_eq!(direct_bytes(n, cap), want);
        }
    }
}

pub(crate) mod sys {
    use core::ffi::{c_char, c_void};
    #[cfg(target_family = "wasm")]
    pub type IoctlRequest = i32;
    #[cfg(not(target_family = "wasm"))]
    pub type IoctlRequest = core::ffi::c_ulong;

    unsafe extern "C" {
        pub fn __errno_location() -> *mut i32;
        pub fn open(path: *const c_char, flags: i32, ...) -> i32;
        pub fn openat(dir: i32, path: *const c_char, flags: i32, ...) -> i32;
        pub fn close(fd: i32) -> i32;
        pub fn read(fd: i32, buf: *mut c_void, n: usize) -> isize;
        pub fn pread(fd: i32, buf: *mut c_void, n: usize, at: i64) -> isize;
        pub fn lseek(fd: i32, off: i64, whence: i32) -> i64;
        pub fn isatty(fd: i32) -> i32;
        pub fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        pub fn ioctl(fd: i32, req: IoctlRequest, ...) -> i32;
        pub fn tcgetattr(fd: i32, t: *mut c_void) -> i32;
        pub fn tcsetattr(fd: i32, act: i32, t: *const c_void) -> i32;
        pub fn pipe(fds: *mut i32) -> i32;
        pub fn pipe2(fds: *mut i32, flags: i32) -> i32;
        pub fn fdatasync(fd: i32) -> i32;
        pub fn ftruncate(fd: i32, len: i64) -> i32;
        pub fn truncate(path: *const c_char, len: i64) -> i32;
        pub fn posix_fallocate(fd: i32, off: i64, len: i64) -> i32;
        pub fn access(path: *const c_char, mode: i32) -> i32;
        pub fn chdir(path: *const c_char) -> i32;
        pub fn getcwd(buf: *mut c_char, n: usize) -> *mut c_char;
        pub fn realpath(path: *const c_char, out: *mut c_char) -> *mut c_char;
        pub fn chmod(path: *const c_char, mode: u32) -> i32;
        pub fn fchmod(fd: i32, mode: u32) -> i32;
        pub fn fchmodat(dir: i32, path: *const c_char, mode: u32, flags: i32) -> i32;
        pub fn chown(path: *const c_char, uid: u32, gid: u32) -> i32;
        pub fn mkdir(path: *const c_char, mode: u32) -> i32;
        pub fn mkostemp(template: *mut c_char, flags: i32) -> i32;
        pub fn link(from: *const c_char, to: *const c_char) -> i32;
        pub fn symlink(target: *const c_char, path: *const c_char) -> i32;
        pub fn rename(from: *const c_char, to: *const c_char) -> i32;
        pub fn remove(path: *const c_char) -> i32;
        pub fn unlink(path: *const c_char) -> i32;
        pub fn unlinkat(dir: i32, path: *const c_char, flags: i32) -> i32;
        pub fn utimensat(dir: i32, path: *const c_char, times: *const c_void, flags: i32) -> i32;
        pub fn opendir(path: *const c_char) -> *mut c_void;
        pub fn fdopendir(fd: i32) -> *mut c_void;
        pub fn readdir(d: *mut c_void) -> *mut c_void;
        pub fn closedir(d: *mut c_void) -> i32;
        pub fn dirfd(d: *mut c_void) -> i32;
    }
}

// The host's errno as a Linux error number.
pub fn errno() -> i32 {
    host_errno(unsafe { *sys::__errno_location() })
}

#[cfg(target_family = "wasm")]
fn host_errno(e: i32) -> i32 {
    errno_to_guest(e)
}

#[cfg(not(target_family = "wasm"))]
fn host_errno(e: i32) -> i32 {
    e
}

// AArch64 puts O_DIRECTORY, O_NOFOLLOW, O_DIRECT and O_LARGEFILE (the kernel's) on other bits than
// Emscripten and x86 do; every other open flag agrees.
const OFLAGS: [(i32, i32); 4] = [
    (0o40000, 0o200000),
    (0o100000, 0o400000),
    (0o200000, 0o40000),
    (0o400000, 0o100000),
];

fn oflags(f: i32, to_host: bool) -> i32 {
    OFLAGS.iter().fold(f & !0o740000, |acc, &(guest, host)| {
        let (from, to) = if to_host {
            (guest, host)
        } else {
            (host, guest)
        };
        match f & from {
            0 => acc,
            _ => acc | to,
        }
    })
}

fn ok<T: Copy + Default + PartialOrd>(c: &Ctx, r: T) -> T {
    if r < T::default() {
        set_errno(c, errno());
    }
    r
}

fn nonnull<T>(c: &Ctx, p: *mut T) -> u64 {
    if p.is_null() {
        set_errno(c, errno());
    }
    addr(p)
}

pub fn read(fd: i32, b: &mut [u8], at: Option<i64>) -> Result<usize, i32> {
    let n = unsafe {
        match at {
            None => sys::read(fd, b.as_mut_ptr().cast(), b.len()),
            Some(at) => sys::pread(fd, b.as_mut_ptr().cast(), b.len(), at),
        }
    };
    usize::try_from(n).map_err(|_| errno())
}

#[cfg(any(test, target_family = "wasm"))]
pub(crate) fn load(file: &[u8]) -> Result<Vec<u8>, i32> {
    let path = [file, b"\0"].concat();
    let fd = match unsafe { sys::open(path.as_ptr().cast(), 0, 0) } {
        ..0 => return Err(errno()),
        fd => fd,
    };
    let mut data = Vec::new();
    let mut chunk = alloc::vec![0u8; 1 << 20];
    let r = loop {
        match read(fd, &mut chunk, None) {
            Ok(0) => break Ok(data),
            Ok(n) => data.extend_from_slice(&chunk[..n]),
            Err(e) => break Err(e),
        }
    };
    unsafe { sys::close(fd) };
    r
}

#[cfg(any(test, target_family = "wasm"))]
pub(crate) fn save(file: &[u8], data: &[u8], fresh: bool) -> Result<(), i32> {
    save_with(file, fresh, |fd| write(fd, data))
}

// The file appears, or replaces the previous one, once complete. files.js removes one a closed tab cut short.
#[cfg(any(test, target_family = "wasm"))]
pub(crate) fn save_with(
    file: &[u8],
    fresh: bool,
    fill: impl FnOnce(i32) -> Result<(), i32>,
) -> Result<(), i32> {
    let path = [file, b"\0"].concat();
    if fresh && unsafe { sys::access(path.as_ptr().cast(), 0) } == 0 {
        return Err(EEXIST);
    }
    let temp = [file, b".factorio-web-new\0"].concat();
    let target = temp.as_ptr().cast();
    let fd = unsafe { sys::open(target, O_WRONLY | O_CREAT | O_TRUNC, 0o644) };
    if fd < 0 {
        return Err(errno());
    }
    let mut result = fill(fd);
    if unsafe { sys::close(fd) } != 0 {
        result = result.and(Err(errno()));
    }
    if result.is_ok() && unsafe { sys::rename(target, path.as_ptr().cast()) } != 0 {
        result = Err(errno());
    }
    if result.is_err() {
        unsafe { sys::unlink(target) };
    }
    result
}

#[test]
fn failed_import_discards_partial_file() {
    let dir = std::env::temp_dir().join(std::format!("runtime-import-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("item.zip");
    let file = path.as_os_str().as_encoded_bytes();
    let interrupted = |fd| {
        write(fd, b"partial")?;
        Err(EIO)
    };
    assert_eq!(save_with(file, true, interrupted), Err(EIO));
    assert!(!path.exists());
    let unseen = |fd| {
        assert!(!path.exists());
        write(fd, b"original")
    };
    save_with(file, true, unseen).unwrap();
    assert_eq!(save_with(file, false, interrupted), Err(EIO));
    assert!(!path.with_extension("zip.factorio-web-new").exists());
    assert_eq!(load(file).unwrap(), b"original");
    std::fs::remove_dir_all(dir).unwrap();
}

fn lseek(fd: i32, off: i64, whence: i32) -> Result<i64, i32> {
    match unsafe { sys::lseek(fd, off, whence) } {
        -1 => Err(errno()),
        n => Ok(n),
    }
}

fn dup(s: &[u8], min: usize) -> Result<u64, i32> {
    match malloc(min.max(s.len() + 1)) {
        0 => Err(ENOMEM),
        p => {
            put_str(p, s);
            Ok(p)
        }
    }
}

// Runs another import on this context, for functions glibc builds from its own.
fn via(c: &mut Ctx, f: extern "C" fn(*mut Ctx), args: &[u64]) -> u64 {
    c.x[..args.len()].copy_from_slice(args);
    f(c);
    c.x[0]
}

#[derive(Clone, Copy, PartialEq)]
enum Buffering {
    Auto,
    Full(usize),
    Line(usize),
    Unbuffered,
}

#[derive(Clone, Copy, PartialEq)]
enum Dir {
    Idle,
    Read,
    Write,
}

// glibc's FILE behavior where a program can see it: buffer modes and sizes, flush points, positions, sticky EOF.
// Reading: buf[pos..] is unread input ahead of the fd. Writing: buf is output not yet written.
struct Stream {
    fd: i32,
    flags: i32,
    mode: Buffering,
    dir: Dir,
    buf: Vec<u8>,
    pos: usize,
    // glibc's write_end: how far writing fills the buffer before overflow. Set when writing starts and whenever
    // the buffer is written out (the buffer's end when fully buffered, else 0); setvbuf can leave it stale.
    end: usize,
    eof: bool,
    err: bool,
}

pub struct File(Lock<Stream>);

impl File {
    const fn new(fd: i32, flags: i32, mode: Buffering) -> File {
        File(Lock::new(Stream {
            fd,
            flags,
            mode,
            dir: Dir::Idle,
            buf: Vec::new(),
            pos: 0,
            end: 0,
            eof: false,
            err: false,
        }))
    }
}

impl Stream {
    fn cap(&mut self) -> usize {
        if self.mode == Buffering::Auto {
            self.mode = match unsafe { sys::isatty(self.fd) } {
                1 => Buffering::Line(BLOCK),
                _ => Buffering::Full(BLOCK),
            };
        }
        match self.mode {
            Buffering::Full(n) | Buffering::Line(n) => n,
            _ => 1,
        }
    }

    fn failed<T>(&mut self, r: Result<T, i32>) -> Result<T, i32> {
        self.err |= r.is_err();
        r
    }

    fn drain(&mut self) -> Result<(), i32> {
        if self.buf.is_empty() {
            return Ok(());
        }
        let r = write(self.fd, &self.buf);
        self.buf.clear();
        self.restart(r)
    }

    // After any write, glibc's new_do_write starts the buffer over.
    fn restart(&mut self, r: Result<(), i32>) -> Result<(), i32> {
        self.end = self.reach();
        self.failed(r)
    }

    fn reach(&mut self) -> usize {
        let cap = self.cap();
        match self.mode {
            Buffering::Full(_) => cap,
            _ => 0,
        }
    }

    // fflush: pending output written, unread input handed back so the fd sits at the stream's position.
    // A writing stream stays in write mode, as in glibc.
    fn sync(&mut self) -> Result<(), i32> {
        match (self.dir, self.buf.len() - self.pos) {
            (Dir::Write, _) => return self.drain(),
            (Dir::Read, 0) | (Dir::Idle, _) => {}
            (Dir::Read, n) => match lseek(self.fd, -(n as i64), SEEK_CUR) {
                Ok(_) => {}
                // glibc keeps the input of an unseekable fd.
                Err(ESPIPE) => return Ok(()),
                Err(e) => return Err(e),
            },
        }
        self.buf.clear();
        self.pos = 0;
        self.dir = Dir::Idle;
        Ok(())
    }

    fn turn(&mut self, to: Dir) -> Result<(), i32> {
        let allowed = match to {
            Dir::Read => self.flags & 3 != O_WRONLY,
            _ => self.flags & 3 != 0,
        };
        if !allowed {
            self.err = true;
            return Err(EBADF);
        }
        if self.dir != to {
            self.sync()?;
            self.buf.clear();
            self.pos = 0;
            self.end = self.reach();
            self.dir = to;
        }
        Ok(())
    }

    // What the buffer takes before overflow, up to write_end
    fn room(&self) -> usize {
        match self.dir {
            Dir::Write => self.end.saturating_sub(self.buf.len()),
            _ => 0,
        }
    }

    // glibc's putc
    fn putc(&mut self, ch: u8) -> Result<(), i32> {
        match self.room() {
            0 => self.overflow(Some(ch)),
            _ => {
                self.buf.push(ch);
                Ok(())
            }
        }
    }

    // glibc's overflow, which putc calls when the buffer has no room: switches to writing and, given no byte, writes
    // out the buffer. A byte is stored once a full buffer is written, and written at once when unbuffered or a
    // newline in line mode.
    fn overflow(&mut self, ch: Option<u8>) -> Result<(), i32> {
        self.turn(Dir::Write)?;
        if ch.is_none() || self.buf.len() >= self.cap() {
            self.drain()?;
        }
        match (ch, self.mode) {
            (None, _) => Ok(()),
            (Some(ch), mode) => {
                self.buf.push(ch);
                match (mode, ch) {
                    (Buffering::Unbuffered, _) | (Buffering::Line(_), b'\n') => self.drain(),
                    _ => Ok(()),
                }
            }
        }
    }

    // glibc's xsputn, returning the bytes taken: copies what the buffer has room for (a line-buffered stream, when
    // all of b fits, through its last newline, then writes the buffer out); after overflow the rest goes out as
    // whole blocks, or entirely when the buffer is under 128 bytes, and what remains through the buffer.
    fn put(&mut self, b: &[u8]) -> (usize, Result<(), i32>) {
        let (count, flush) = match (self.dir, self.mode) {
            (Dir::Write, Buffering::Line(n)) => {
                let room = n.saturating_sub(self.buf.len());
                match b.iter().rposition(|&x| x == b'\n') {
                    Some(i) if room >= b.len() => (i + 1, true),
                    _ => (room.min(b.len()), false),
                }
            }
            _ => (self.room().min(b.len()), false),
        };
        self.buf.extend_from_slice(&b[..count]);
        let rest = &b[count..];
        if rest.is_empty() && !flush {
            return (b.len(), Ok(()));
        }
        // glibc 2.44's fwrite counts none of a request that fit the buffer when writing the buffer then fails
        if let Err(e) = self.overflow(None) {
            return (if rest.is_empty() { 0 } else { count }, Err(e));
        }
        let direct = direct_bytes(rest.len(), self.cap());
        if direct > 0 {
            let r = write(self.fd, &rest[..direct]);
            if let Err(e) = self.restart(r) {
                return (count, Err(e));
            }
        }
        let (k, r) = self.spill(&rest[direct..]);
        (count + direct + k, r)
    }

    // glibc's default xsputn: copies while the buffer has room and hands each byte beyond it to overflow.
    fn spill(&mut self, b: &[u8]) -> (usize, Result<(), i32>) {
        let mut n = 0;
        while n < b.len() {
            let k = self.room().min(b.len() - n);
            self.buf.extend_from_slice(&b[n..n + k]);
            n += k;
            if n == b.len() {
                break;
            }
            if let Err(e) = self.overflow(Some(b[n])) {
                return (n, Err(e));
            }
            n += 1;
        }
        (n, Ok(()))
    }

    // glibc's printf output: straight into a fully buffered writing stream's free space, then, once printf has filled
    // the buffer, each next byte through overflow; otherwise through xsputn in 128-byte pieces.
    fn print(&mut self, mut b: &[u8]) -> Result<(), i32> {
        let mut filled = false;
        while !b.is_empty() {
            let k = match (filled, self.room()) {
                (true, _) => {
                    self.overflow(Some(b[0]))?;
                    filled = false;
                    1
                }
                (false, 0) => {
                    let k = b.len().min(128);
                    self.put(&b[..k]).1?;
                    k
                }
                (false, room) => {
                    let k = room.min(b.len());
                    self.buf.extend_from_slice(&b[..k]);
                    filled = k == room;
                    k
                }
            };
            b = &b[k..];
        }
        Ok(())
    }

    // glibc's setvbuf: a mode alone keeps the buffer size in use (BLOCK before the first allocation, 1 once
    // unbuffered); a buffer of the caller's, or none, first writes out pending output and drops unread input.
    fn setvbuf(&mut self, user: bool, mode: i32, size: usize) -> Result<(), i32> {
        let have = match self.mode {
            Buffering::Auto => BLOCK,
            Buffering::Unbuffered => 1,
            Buffering::Full(n) | Buffering::Line(n) => n,
        };
        let (mode, reset) = match (mode, user, size) {
            (0, false, _) => (Buffering::Full(have), false),
            (1, false, _) => (Buffering::Line(have), false),
            (0, true, 1..) => (Buffering::Full(size), true),
            (1, true, 1..) => (Buffering::Line(size), true),
            _ => (Buffering::Unbuffered, true),
        };
        self.mode = mode;
        if reset {
            self.sync()?;
            self.buf.clear();
            self.pos = 0;
            self.end = 0;
        }
        Ok(())
    }

    // One read into `out` or, without it, appended to the buffer. Ok(0) is end of file, which glibc since 2.28
    // keeps sticky for buffered reads; a direct read tries the fd again.
    fn input(&mut self, out: Option<&mut [u8]>) -> Result<usize, i32> {
        let r = match out {
            Some(out) => read(self.fd, out, None),
            None if self.eof => return Ok(0),
            None => {
                let (have, cap) = (self.buf.len(), self.cap());
                // glibc's underflow on a line-buffered or unbuffered stream first writes out a line-buffered
                // stdout; a failure there marks stdout's error flag.
                if let Buffering::Line(_) | Buffering::Unbuffered = self.mode {
                    with(stdout(), |s| {
                        if let Buffering::Line(_) = s.mode {
                            let _ = s.drain();
                        }
                    });
                }
                self.buf.resize(have + cap, 0);
                let r = read(self.fd, &mut self.buf[have..], None);
                self.buf.truncate(have + r.unwrap_or(0));
                r
            }
        };
        self.eof |= r == Ok(0);
        self.failed(r)
    }

    // glibc's getc: through the buffer, which underflow refills, so end of file sticks even when unbuffered
    fn getc(&mut self) -> Result<Option<u8>, i32> {
        self.turn(Dir::Read)?;
        if self.pos == self.buf.len() {
            self.buf.clear();
            self.pos = 0;
            self.input(None)?;
        }
        match self.buf.get(self.pos) {
            Some(&b) => {
                self.pos += 1;
                Ok(Some(b))
            }
            None => Ok(None),
        }
    }

    // glibc's xsgetn: requests of a block or more read whole blocks directly, the rest through the buffer.
    fn get(&mut self, out: &mut [u8]) -> (usize, Result<(), i32>) {
        let mut n = 0;
        let r = self.turn(Dir::Read).and_then(|()| {
            while n < out.len() {
                if self.pos < self.buf.len() {
                    let k = (self.buf.len() - self.pos).min(out.len() - n);
                    out[n..n + k].copy_from_slice(&self.buf[self.pos..self.pos + k]);
                    self.pos += k;
                    n += k;
                    continue;
                }
                self.buf.clear();
                self.pos = 0;
                let (want, cap) = (out.len() - n, self.cap());
                let k = match want >= cap {
                    false => self.input(None)?,
                    true => self.input(Some(&mut out[n..n + direct_bytes(want, cap)]))?,
                };
                if k == 0 {
                    break;
                }
                if want >= cap {
                    n += k;
                }
            }
            Ok(())
        });
        (n, r)
    }

    fn line(&mut self, max: usize, out: &mut Vec<u8>) -> Result<(), i32> {
        self.turn(Dir::Read)?;
        while out.len() < max && out.last() != Some(&b'\n') {
            if self.pos == self.buf.len() {
                self.buf.clear();
                self.pos = 0;
                if self.input(None)? == 0 {
                    break;
                }
            }
            let end = self.buf.len().min(self.pos + max - out.len());
            let avail = &self.buf[self.pos..end];
            let k = avail
                .iter()
                .position(|&b| b == b'\n')
                .map_or(avail.len(), |i| i + 1);
            out.extend_from_slice(&avail[..k]);
            self.pos += k;
        }
        Ok(())
    }

    fn unget(&mut self, b: &[u8]) -> Result<(), i32> {
        self.turn(Dir::Read)?;
        self.buf.splice(self.pos..self.pos, b.iter().copied());
        self.eof = false;
        Ok(())
    }

    fn get_wide(&mut self) -> Result<Option<u32>, i32> {
        self.turn(Dir::Read)?;
        loop {
            let avail = &self.buf[self.pos..];
            match utf8_decode(|i| avail.get(i).copied()) {
                Ok((w, n)) => {
                    self.pos += n;
                    return Ok(Some(w));
                }
                Err(Bad::Incomplete) => {
                    let empty = avail.is_empty();
                    match (self.input(None)?, empty) {
                        (0, true) => return Ok(None),
                        (0, false) => return self.failed(Err(EILSEQ)),
                        _ => {}
                    }
                }
                Err(Bad::Invalid) => return self.failed(Err(EILSEQ)),
            }
        }
    }

    fn scanf(&mut self, fmt: u64, ap: VaList) -> Result<i32, i32> {
        self.turn(Dir::Read)?;
        loop {
            let avail = &self.buf[self.pos..];
            let (n, used) = scan(avail, fmt, &mut { ap }, true);
            // A conversion that reached the end of the buffered input may go on in data not read yet.
            if used < avail.len() || self.input(None)? == 0 {
                self.pos += used;
                return Ok(n);
            }
        }
    }

    // glibc's ftell: unflushed appends count from the end of the file.
    fn tell(&mut self) -> Result<i64, i32> {
        let pending = match self.dir {
            Dir::Write => self.buf.len() as i64,
            Dir::Read => -((self.buf.len() - self.pos) as i64),
            Dir::Idle => 0,
        };
        let whence = match self.flags & O_APPEND != 0 && pending > 0 {
            true => SEEK_END,
            false => SEEK_CUR,
        };
        match lseek(self.fd, 0, whence)? + pending {
            ..0 => Err(EINVAL),
            at => Ok(at),
        }
    }

    fn seek(&mut self, off: i64, whence: i32) -> Result<(), i32> {
        self.sync()?;
        lseek(self.fd, off, whence)?;
        self.buf.clear();
        self.pos = 0;
        self.dir = Dir::Idle;
        self.eof = false;
        Ok(())
    }

    fn close(&mut self) -> Result<(), i32> {
        let r = self.sync();
        match unsafe { sys::close(self.fd) } {
            0 => r,
            _ => r.and(Err(errno())),
        }
    }
}

static STDIN: File = File::new(0, 0, Buffering::Auto);
static STDOUT: File = File::new(1, O_WRONLY, Buffering::Auto);
static STDERR: File = File::new(2, O_WRONLY, Buffering::Unbuffered);
static OPEN: Lock<Vec<u64>> = Lock::new(Vec::new());

#[unsafe(export_name = "imp_stdin")]
pub static STDIN_SLOT: GPtr<File> = GPtr::new(&STDIN);
#[unsafe(export_name = "imp_stdout")]
pub static STDOUT_SLOT: GPtr<File> = GPtr::new(&STDOUT);
#[unsafe(export_name = "imp_stderr")]
pub static STDERR_SLOT: GPtr<File> = GPtr::new(&STDERR);

fn std_streams() -> [u64; 3] {
    [addr(&STDIN), addr(&STDOUT), addr(&STDERR)]
}

fn with<R>(f: u64, op: impl FnOnce(&mut Stream) -> R) -> R {
    unsafe { &*(f as usize as *const File) }.0.with(op)
}

pub fn stdout() -> u64 {
    addr(&STDOUT)
}

pub fn print(f: u64, b: &[u8]) -> Result<(), i32> {
    with(f, |s| s.print(b))
}

// What exit does before the process ends: write out the pending output of every stream.
pub fn flush_all() -> Result<(), i32> {
    OPEN.with(|open| {
        std_streams()
            .iter()
            .chain(open.iter())
            .map(|&f| with(f, Stream::sync))
            .fold(Ok(()), Result::and)
    })
}

fn mode_flags(mode: u64) -> Result<i32, i32> {
    let m = cstr(mode);
    let base = match m.first() {
        Some(b'r') => 0,
        Some(b'w') => O_WRONLY | O_CREAT | O_TRUNC,
        Some(b'a') => O_WRONLY | O_CREAT | O_APPEND,
        _ => return Err(EINVAL),
    };
    Ok(m[1..]
        .iter()
        .take_while(|&&b| b != b',')
        .fold(base, |f, &b| match b {
            b'+' => f & !3 | O_RDWR,
            b'x' => f | O_EXCL,
            b'e' => f | O_CLOEXEC,
            _ => f,
        }))
}

// A write-only append stream starts at the end of the file, so ftell reports its size as in glibc.
fn adopt(fd: i32, flags: i32, to_end: bool) -> Result<u64, i32> {
    if to_end {
        match lseek(fd, 0, SEEK_END) {
            Ok(_) | Err(ESPIPE) => {}
            Err(e) => return Err(e),
        }
    }
    let f = addr(Box::into_raw(Box::new(File::new(
        fd,
        flags,
        Buffering::Auto,
    ))));
    OPEN.with(|open| open.push(f));
    Ok(f)
}

// A tip can unlock more tips in the same tick. Keep one extra descriptor
// until the update returns so OPFS flushes the log once. Individual
// streams still issue every write in order, including on guest close.
#[cfg(target_family = "wasm")]
#[unsafe(export_name = "wrap__ZN3Map14updateEntitiesEb")]
extern "C" fn update_entities(c: &mut Ctx, real: Real) {
    let t = thread(c);
    if unsafe { (*t).log_batch } != 0 {
        return real(c);
    }
    unsafe { (*t).log_batch = -1 };
    let ok = catch_call(c, guest_fn(real), &[]).is_some();
    let held = unsafe { core::mem::take(&mut (*t).log_batch) };
    if held > 0 && unsafe { sys::close(held) } < 0 {
        let _ = crate::write(2, b"Failed to flush the game log\n");
    }
    if !ok {
        rethrow();
    }
}

fn append_only(flags: i32) -> bool {
    flags & (O_APPEND | 3) == (O_APPEND | O_WRONLY)
}

fn log_append(path: &[u8], flags: i32) -> bool {
    append_only(flags) && path == b"/home/web_user/.factorio/tips-and-tricks.log"
}

#[test]
fn only_tip_log_appends_can_share_a_close() {
    let flags = O_WRONLY | O_CREAT | O_APPEND;
    let log = b"/home/web_user/.factorio/tips-and-tricks.log";
    assert!(log_append(log, flags));
    assert!(!log_append(log, O_WRONLY));
    assert!(!log_append(log, O_RDWR | O_APPEND));
    for other in [
        &b"/home/web_user/.factorio/player-data.json"[..],
        b"/home/web_user/.factorio/saves/test.zip",
        b"/home/web_user/.factorio/script-output/test.log",
        b"/home/web_user/.factorio/factorio-current.log",
        b"/home/web_user/user.log",
    ] {
        assert!(!log_append(other, flags));
    }
}

fn fopen(c: &Ctx, path: u64, mode: u64) -> Result<u64, i32> {
    let flags = mode_flags(mode)?;
    let fd = match unsafe { sys::open(path as usize as *const c_char, flags, 0o666u32) } {
        -1 => return Err(errno()),
        fd => fd,
    };
    let f = adopt(fd, flags, append_only(flags)).inspect_err(|_| unsafe {
        sys::close(fd);
    })?;
    if c.tpidr != 0 && unsafe { (*thread(c)).log_batch == -1 } && log_append(cstr(path), flags) {
        let held = unsafe { sys::fcntl(fd, F_DUPFD, 3i32) };
        if held >= 0 {
            unsafe { (*thread(c)).log_batch = held };
        }
    }
    Ok(f)
}

fn fdopen(fd: i32, mode: u64) -> Result<u64, i32> {
    // a stream would read and write the /dev/null fd beneath a socket
    #[cfg(target_family = "wasm")]
    if crate::net::is_socket(fd) {
        return Err(EOPNOTSUPP);
    }
    let flags = mode_flags(mode)?;
    let have = match unsafe { sys::fcntl(fd, F_GETFL) } {
        -1 => return Err(errno()),
        f => f,
    };
    // The stream may not read or write where the fd cannot.
    if (have & 3 == 0 && flags & 3 != 0) || (have & 3 == O_WRONLY && flags & 3 != O_WRONLY) {
        return Err(EINVAL);
    }
    let add = flags & O_APPEND != 0 && have & O_APPEND == 0;
    if add && unsafe { sys::fcntl(fd, F_SETFL, have | O_APPEND) } == -1 {
        return Err(errno());
    }
    adopt(fd, flags, add && flags & 3 == O_WRONLY)
}

fn fclose(f: u64) -> Result<(), i32> {
    OPEN.with(|open| open.retain(|&o| o != f));
    let r = with(f, Stream::close);
    if !std_streams().contains(&f) {
        drop(unsafe { Box::from_raw(f as usize as *mut File) });
    }
    r
}

// fread and fwrite: the whole items op moved of size * n bytes
fn items(
    c: &Ctx,
    size: usize,
    n: usize,
    op: impl FnOnce(usize) -> (usize, Result<(), i32>),
) -> usize {
    match size.checked_mul(n).ok_or(EOVERFLOW) {
        Ok(0) => 0,
        Ok(total) => {
            let (k, r) = op(total);
            or(c, r, ());
            k / size
        }
        Err(e) => or(c, Err(e), 0),
    }
}

fn putc(c: &Ctx, ch: i32, f: u64) -> i32 {
    or(
        c,
        with(f, |s| s.putc(ch as u8)).map(|()| ch as u8 as i32),
        -1,
    )
}

fn fseek(c: &Ctx, f: u64, off: i64, whence: i32) -> i32 {
    or(c, with(f, |s| s.seek(off, whence)).map(|()| 0), -1)
}

fn ftell(c: &Ctx, f: u64) -> i64 {
    or(c, with(f, Stream::tell), -1)
}

// Ok(0) at the end of the directory, which leaves errno alone.
fn readdir(d: *mut c_void) -> Result<u64, i32> {
    unsafe { *sys::__errno_location() = 0 };
    match addr(unsafe { sys::readdir(d) }) {
        0 if unsafe { *sys::__errno_location() } != 0 => Err(errno()),
        e => Ok(e),
    }
}

// A transfer leaving the filter or the comparison ends the call at once, the directory closed and the entries freed
// as glibc's cleanup handler does; the result then goes nowhere. Success restores the caller's errno, as in glibc.
fn scandir(
    c: &mut Ctx,
    path: *mut c_char,
    list: u64,
    filter: u64,
    compar: u64,
) -> Result<i32, i32> {
    let d = unsafe { sys::opendir(path) };
    if d.is_null() {
        return Err(errno());
    }
    let errno = unsafe { (*thread(c)).errno };
    let mut v = Vec::new();
    let mut unwound = false;
    let r = loop {
        let e = match readdir(d) {
            Ok(0) => break Ok(()),
            Ok(e) => e,
            Err(e) => break Err(e),
        };
        let keep = match filter {
            0 => Some(1),
            f => catch_call(c, f, &[e]),
        };
        let n = (DIRENT_NAME + 1) as usize + cstr(e + DIRENT_NAME).len();
        match keep.map(|k| k as i32 != 0) {
            None => {
                unwound = true;
                break Ok(());
            }
            Some(false) => {}
            Some(true) => match malloc(n) {
                0 => break Err(ENOMEM),
                p => {
                    slice_mut::<u8>(p, n).copy_from_slice(slice(e, n));
                    v.push(p);
                }
            },
        }
    };
    unsafe { sys::closedir(d) };
    let a = match r.and_then(|()| match v.len() {
        0 => Ok(0),
        n => match malloc(n * 8) {
            0 => Err(ENOMEM),
            a => Ok(a),
        },
    }) {
        Ok(a) => a,
        Err(e) => {
            v.into_iter().for_each(free);
            return Err(e);
        }
    };
    slice_mut(a, v.len()).copy_from_slice(&v);
    if compar != 0 && !unwound {
        unwound = catch_call(
            c,
            guest_fn(crate::num::imp_qsort),
            &[a, v.len() as u64, 8, compar],
        )
        .is_none();
    }
    match !unwound {
        true => {
            wr(list, a);
            set_errno(c, errno);
            Ok(v.len() as i32)
        }
        false => {
            v.into_iter().chain([a]).for_each(free);
            rethrow();
            Ok(0)
        }
    }
}

imports! {
    fn imp_fopen | imp_fopen64[c](path: u64, mode: u64) -> u64 {
        or(c, fopen(c, path, mode), 0)
    }

    fn imp_fdopen[c](fd: i32, mode: u64) -> u64 {
        or(c, fdopen(fd, mode), 0)
    }

    fn imp_fclose[c](f: u64) -> i32 {
        or(c, fclose(f).map(|()| 0), -1)
    }

    fn imp_fflush[c](f: u64) -> i32 {
        let r = match f {
            0 => flush_all(),
            f => with(f, Stream::sync),
        };
        or(c, r.map(|()| 0), -1)
    }

    fn imp_fread[c](p: u64, size: usize, n: usize, f: u64) -> usize {
        items(c, size, n, |total| with(f, |s| s.get(slice_mut(p, total))))
    }

    fn imp_fwrite[c](p: u64, size: usize, n: usize, f: u64) -> usize {
        items(c, size, n, |total| with(f, |s| s.put(slice(p, total))))
    }

    fn imp_fgets[c](s: u64, n: i32, f: u64) -> u64 {
        if n <= 0 {
            return 0;
        }
        let mut line = Vec::new();
        match with(f, |st| st.line(n as usize - 1, &mut line)) {
            Err(e) => {
                set_errno(c, e);
                0
            }
            Ok(()) if line.is_empty() && n > 1 => 0,
            Ok(()) => {
                put_str(s, &line);
                s
            }
        }
    }

    fn imp_fputs[c](s: u64, f: u64) -> i32 {
        or(c, with(f, |st| st.put(cstr(s))).1.map(|()| 1), -1)
    }

    fn imp_puts[c](s: u64) -> i32 {
        let s = cstr(s);
        let r = with(stdout(), |st| st.put(s).1.and_then(|()| st.putc(b'\n')));
        or(c, r.map(|()| (s.len() + 1).min(i32::MAX as usize) as i32), -1)
    }

    fn imp_fputc | imp_putc[c](ch: i32, f: u64) -> i32 {
        putc(c, ch, f)
    }

    fn imp_putchar[c](ch: i32) -> i32 {
        putc(c, ch, stdout())
    }

    fn imp_getc[c](f: u64) -> i32 {
        match with(f, Stream::getc) {
            Ok(Some(b)) => b.into(),
            r => or(c, r.map(|_| -1), -1),
        }
    }

    fn imp_ungetc(ch: i32, f: u64) -> i32 {
        match ch != -1 && with(f, |s| s.unget(&[ch as u8])).is_ok() {
            true => ch as u8 as i32,
            false => -1,
        }
    }

    fn imp_getwc[c](f: u64) -> u32 {
        match with(f, Stream::get_wide) {
            Ok(Some(w)) => w,
            Ok(None) => WEOF,
            Err(e) => {
                set_errno(c, e);
                WEOF
            }
        }
    }

    fn imp_putwc[c](w: u32, f: u64) -> u32 {
        let mut b = [0; 6];
        let r = match utf8_encode(w, &mut b) {
            Some(n) => with(f, |s| s.put(&b[..n]).1),
            None => with(f, |s| s.failed(Err(EILSEQ))),
        };
        or(c, r.map(|()| w), WEOF)
    }

    fn imp_ungetwc(w: u32, f: u64) -> u32 {
        let mut b = [0; 6];
        match utf8_encode(w, &mut b) {
            Some(n) if with(f, |s| s.unget(&b[..n])).is_ok() => w,
            _ => WEOF,
        }
    }

    fn imp_fseek | imp_fseeko | imp_fseeko64[c](f: u64, off: i64, whence: i32) -> i32 {
        fseek(c, f, off, whence)
    }

    fn imp_ftell | imp_ftello | imp_ftello64[c](f: u64) -> i64 {
        ftell(c, f)
    }

    fn imp_feof(f: u64) -> i32 {
        with(f, |s| s.eof.into())
    }

    fn imp_ferror(f: u64) -> i32 {
        with(f, |s| s.err.into())
    }

    fn imp_clearerr(f: u64) {
        with(f, |s| (s.eof, s.err) = (false, false))
    }

    fn imp_fileno(f: u64) -> i32 {
        with(f, |s| s.fd)
    }

    // glibc refuses an unknown mode without setting errno
    fn imp_setvbuf[c](f: u64, buf: u64, mode: i32, size: usize) -> i32 {
        match mode {
            0..=2 => status(c, with(f, |s| s.setvbuf(buf != 0, mode, size))),
            _ => -1,
        }
    }

    fn imp_setbuf[c](f: u64, buf: u64) {
        let mode = match buf {
            0 => 2,
            _ => 0,
        };
        or(c, with(f, |s| s.setvbuf(buf != 0, mode, BUFSIZ)), ())
    }

    fn imp___isoc23_fscanf[c](f: u64, fmt: u64) -> i32 {
        let ap = VaList::new(c, 2, 0);
        or(c, with(f, |s| s.scanf(fmt, ap)), -1)
    }

    fn imp_open[c](path: *mut c_char, flags: i32, mode: u32) -> i32 {
        ok(c, unsafe { sys::open(path, oflags(flags, true), mode) })
    }

    fn imp_openat[c](dir: i32, path: *mut c_char, flags: i32, mode: u32) -> i32 {
        ok(c, unsafe { sys::openat(dir, path, oflags(flags, true), mode) })
    }

    fn imp_pipe[c](fds: *mut i32) -> i32 {
        ok(c, unsafe { sys::pipe(fds) })
    }

    fn imp_pipe2[c](fds: *mut i32, flags: i32) -> i32 {
        ok(c, unsafe { sys::pipe2(fds, oflags(flags, true)) })
    }

    fn imp_ioctl[c](fd: i32, req: u64, arg: u64) -> i32 {
        ok(c, unsafe { sys::ioctl(fd, req as sys::IoctlRequest, arg as usize) })
    }

    fn imp_tcgetattr[c](fd: i32, t: *mut c_void) -> i32 {
        ok(c, unsafe { sys::tcgetattr(fd, t) })
    }

    fn imp_tcsetattr[c](fd: i32, act: i32, t: *mut c_void) -> i32 {
        ok(c, unsafe { sys::tcsetattr(fd, act, t) })
    }

    // Locks only exclude other processes, and nothing else runs in this one's file system: a valid request is granted.
    fn imp_flock[c](fd: i32, op: i32) -> i32 {
        match (unsafe { sys::fcntl(fd, F_GETFD) }, op & !4) {
            (-1, _) => ok(c, -1),
            (_, 1 | 2 | 8) => 0,
            _ => status(c, Err(EINVAL)),
        }
    }

    fn imp_fdatasync[c](fd: i32) -> i32 {
        ok(c, unsafe { sys::fdatasync(fd) })
    }

    fn imp_ftruncate[c](fd: i32, len: i64) -> i32 {
        ok(c, unsafe { sys::ftruncate(fd, len) })
    }

    fn imp_truncate[c](path: *mut c_char, len: i64) -> i32 {
        ok(c, unsafe { sys::truncate(path, len) })
    }

    fn imp_posix_fallocate(fd: i32, off: i64, len: i64) -> i32 {
        match unsafe { sys::posix_fallocate(fd, off, len) } {
            0 => 0,
            e => host_errno(e),
        }
    }

    fn imp_access[c](path: *mut c_char, mode: i32) -> i32 {
        ok(c, unsafe { sys::access(path, mode) })
    }

    fn imp_chdir[c](path: *mut c_char) -> i32 {
        ok(c, unsafe { sys::chdir(path) })
    }

    fn imp_getcwd[c](buf: u64, size: usize) -> u64 {
        let mut b = [0u8; PATH_MAX];
        if unsafe { sys::getcwd(b.as_mut_ptr().cast(), PATH_MAX) }.is_null() {
            set_errno(c, errno());
            return 0;
        }
        let s = cstr(addr(b.as_ptr()));
        let r = match (buf, size) {
            (0, _) => dup(s, size),
            (_, 0) => Err(EINVAL),
            (_, n) if n <= s.len() => Err(ERANGE),
            _ => {
                put_str(buf, s);
                Ok(buf)
            }
        };
        or(c, r, 0)
    }

    fn imp_realpath[c](path: *mut c_char, out: u64) -> u64 {
        let mut b = [0u8; PATH_MAX];
        if unsafe { sys::realpath(path, b.as_mut_ptr().cast()) }.is_null() {
            set_errno(c, errno());
            return 0;
        }
        let s = cstr(addr(b.as_ptr()));
        let r = match out {
            0 => dup(s, 0),
            o => {
                put_str(o, s);
                Ok(o)
            }
        };
        or(c, r, 0)
    }

    fn imp_chmod[c](path: *mut c_char, mode: u32) -> i32 {
        ok(c, unsafe { sys::chmod(path, mode) })
    }

    fn imp_fchmod[c](fd: i32, mode: u32) -> i32 {
        ok(c, unsafe { sys::fchmod(fd, mode) })
    }

    fn imp_fchmodat[c](dir: i32, path: *mut c_char, mode: u32, flags: i32) -> i32 {
        ok(c, unsafe { sys::fchmodat(dir, path, mode, flags) })
    }

    fn imp_chown[c](path: *mut c_char, uid: u32, gid: u32) -> i32 {
        ok(c, unsafe { sys::chown(path, uid, gid) })
    }

    fn imp_mkdir[c](path: *mut c_char, mode: u32) -> i32 {
        ok(c, unsafe { sys::mkdir(path, mode) })
    }

    fn imp_mkostemp[c](template: *mut c_char, flags: i32) -> i32 {
        ok(c, unsafe { sys::mkostemp(template, oflags(flags, true)) })
    }

    fn imp_link[c](from: *mut c_char, to: *mut c_char) -> i32 {
        ok(c, unsafe { sys::link(from, to) })
    }

    fn imp_symlink[c](target: *mut c_char, path: *mut c_char) -> i32 {
        ok(c, unsafe { sys::symlink(target, path) })
    }

    fn imp_rename[c](from: *mut c_char, to: *mut c_char) -> i32 {
        ok(c, unsafe { sys::rename(from, to) })
    }

    fn imp_remove[c](path: *mut c_char) -> i32 {
        ok(c, unsafe { sys::remove(path) })
    }

    fn imp_unlink[c](path: *mut c_char) -> i32 {
        ok(c, unsafe { sys::unlink(path) })
    }

    fn imp_unlinkat[c](dir: i32, path: *mut c_char, flags: i32) -> i32 {
        ok(c, unsafe { sys::unlinkat(dir, path, flags) })
    }

    // Emscripten's timespec has tv_nsec at the same offset on both pointer widths.
    fn imp_utimensat[c](dir: i32, path: *mut c_char, times: *mut c_void, flags: i32) -> i32 {
        ok(c, unsafe { sys::utimensat(dir, path, times, flags) })
    }

    // Emscripten has no anonymous memory files or change notification. Without them SDL's Wayland
    // buffers fall back to mkostemp and the game's DirectoryChangeWatcher thread ends.
    fn imp_memfd_create | imp_inotify_init | imp_inotify_init1 | imp_inotify_add_watch[c]() -> i32 {
        status(c, Err(ENOSYS))
    }

    // Emscripten's DIR serves the guest as it is: its struct dirent has AArch64 glibc's layout.
    fn imp_opendir[c](path: *mut c_char) -> u64 {
        nonnull(c, unsafe { sys::opendir(path) })
    }

    fn imp_fdopendir[c](fd: i32) -> u64 {
        nonnull(c, unsafe { sys::fdopendir(fd) })
    }

    fn imp_readdir[c](d: *mut c_void) -> u64 {
        or(c, readdir(d), 0)
    }

    fn imp_closedir[c](d: *mut c_void) -> i32 {
        ok(c, unsafe { sys::closedir(d) })
    }

    fn imp_dirfd[c](d: *mut c_void) -> i32 {
        ok(c, unsafe { sys::dirfd(d) })
    }

    fn imp_scandir[c](path: *mut c_char, list: u64, filter: u64, compar: u64) -> i32 {
        let r = scandir(c, path, list, filter, compar);
        or(c, r, -1)
    }

    fn imp_alphasort[c](a: u64, b: u64) -> i32 {
        let name = |e: u64| rd::<u64>(e) + DIRENT_NAME;
        via(c, crate::string::imp_strcoll, &[name(a), name(b)]) as i32
    }
}

#[cfg(target_family = "wasm")]
pub use emscripten::locate_exe;

// Imports tied to the browser build: Emscripten's structures and command numbers, which glibc under host tests
// does not share, sockets, which net.rs keeps in Emscripten's fd numbering, and the executable's path.
#[cfg(target_family = "wasm")]
mod emscripten {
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
    struct HostStat {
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

    // /proc/self/exe: the executable's absolute path, fixed at startup as Linux fixes it at exec. The browser's
    // executable has no file behind it and is named by an absolute path already.
    static EXE_PATH: AtomicU64 = AtomicU64::new(0);

    pub fn locate_exe(argv0: u64) {
        let resolved =
            unsafe { sys::realpath(argv0 as usize as *const c_char, core::ptr::null_mut()) };
        let path = match addr(resolved) {
            0 => argv0,
            p => p,
        };
        EXE_PATH.store(path, Ordering::Relaxed);
    }

    // Copies through a buffer, Emscripten having no sendfile. As on Linux, an error after progress reports the
    // progress, and the input moves on only by what the output took.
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
                // an unseekable input loses what the output refused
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

        // A socket is a /dev/null fd underneath, reported as Linux reports a socket.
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
                None => ok(c, unsafe { sys::read(fd, buf as usize as *mut c_void, n) }) as i64,
            }
        }

        fn imp_write[c](fd: i32, buf: u64, n: usize) -> i64 {
            match crate::net::write(fd, buf, n) {
                Some(r) => or(c, r, -1),
                None => ok(c, unsafe { crate::libc::write(fd, buf as usize as *const c_void, n) }) as i64,
            }
        }

        // A socket takes the vectors as one message, as Linux's sendmsg does.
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

        // A socket lives in net.rs's table under one fd: dup2 may replace a socket but not copy one.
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
                // F_DUPFD and F_DUPFD_CLOEXEC: see dup2
                0 | 1030 if is_socket(fd) => return or(c, Err(EOPNOTSUPP), -1),
                // On wasm32 only, Emscripten uses the 64-bit variants for F_GETLK, F_SETLK and F_SETLKW.
                #[cfg(target_pointer_width = "32")]
                5..=7 => unsafe { sys::fcntl(fd, cmd + 7, arg as usize) },
                _ => unsafe { sys::fcntl(fd, cmd, arg as usize) },
            };
            ok(c, r)
        }
    }
}
