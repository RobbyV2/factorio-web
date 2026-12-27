// The game's forking save: fork.js starts one new thread in the game's memory and in a copy of it.

use crate::fs::OPEN;
use crate::net::NET;
use crate::start::MAPS;
use crate::sync::futex;
use crate::*;
use alloc::vec::Vec;
use core::ffi::{c_char, c_void};
use core::sync::atomic::{AtomicU32, Ordering::*};

type Thread = extern "C" fn(*mut c_void) -> *mut c_void;

unsafe extern "C" {
    fn fork_prepare(pass: *const Spans, ahead: *const AtomicU32, helpers: i32);
    fn fork_next(entry: Thread, job: *const Job, pass: *const Spans, helpers: i32);
    fn fork_end();
    fn fork_room() -> i32;
    fn fork_child() -> i32;
    fn fork_copy(out: i32, there: usize, here: usize, len: usize);
    fn fork_ask(state: usize, last: i32);
    fn dup(fd: i32) -> i32;
    #[cfg(target_arch = "wasm64")]
    fn fork_spans(free: *mut u64, words: usize);
    #[cfg(target_arch = "wasm64")]
    fn fork_disown();
    fn getpid() -> i32;
}

// fork.js writes these numbers.
const DONE: u32 = 1;
const FAILED: u32 = 2;
const IDLE: u32 = 0;

const CHUNK: usize = 64 << 10;

#[repr(C)]
struct Call {
    number: u32,
    args: [i64; 5],
    result: i64,
}

#[repr(C, align(16))]
struct Job {
    copied: AtomicU32,
    state: AtomicU32,
    // A dying child's threads may still write the state.
    died: AtomicU32,
    call: UnsafeCell<Call>,
    data: UnsafeCell<[u8; CHUNK]>,
}
unsafe impl Sync for Job {}

static JOB: Job = Job {
    copied: AtomicU32::new(0),
    state: AtomicU32::new(IDLE),
    died: AtomicU32::new(0),
    call: UnsafeCell::new(Call {
        number: 0,
        args: [0; 5],
        result: 0,
    }),
    data: UnsafeCell::new([0; CHUNK]),
};

// Two 32 KiB mimalloc slices per Wasm page, up to 16 GiB.
const SLICES: usize = 1 << 19;
#[repr(C, align(8))]
struct Spans {
    taken: AtomicU32,
    count: AtomicU32,
    free: UnsafeCell<[u64; SLICES / 64]>,
}
unsafe impl Sync for Spans {}

impl Spans {
    const fn new() -> Self {
        Self {
            taken: AtomicU32::new(0),
            count: AtomicU32::new(0),
            free: UnsafeCell::new([0; SLICES / 64]),
        }
    }

    fn choose(&self) {
        #[cfg(target_arch = "wasm64")]
        {
            let pages = memory_pages();
            let count = if room_for_copy(pages) {
                unsafe { fork_spans(self.free.get().cast(), SLICES / 64) };
                (pages * 2) as u32
            } else {
                u32::MAX
            };
            self.count.store(count, Release);
            futex::wake(&self.count, u32::MAX);
        }
    }
}

static EARLY: Spans = Spans::new();
static LAST: Spans = Spans::new();
static AHEAD: AtomicU32 = AtomicU32::new(0);

static REFUSED: AtomicBool = AtomicBool::new(false);

// Chromium frees a child's memory 2.5 s after its end.
static GONE: AtomicU64 = AtomicU64::new(0);

fn now() -> u64 {
    clock(1).unwrap_or(0) as u64
}

crate::switches! { BACKGROUND = "background-save" }

fn room_for_copy(pages: usize) -> bool {
    static ROOM: AtomicU32 = AtomicU32::new(0);
    if ROOM.load(Relaxed) == 0 {
        ROOM.store(unsafe { fork_room() } as u32, Relaxed);
    }
    let room = match crate::ui::ui_memory_limit() {
        0 => ROOM.load(Relaxed),
        limit => limit,
    };
    pages <= SLICES / 2 && pages.div_ceil(8) <= room as usize
}

fn discard_copy() {
    unsafe { fork_end() };
    GONE.store(now() + 5_000_000_000, Relaxed);
    AHEAD.store(0, Relaxed);
}

// wasm32's allocator has one lock, which the copy may find taken.
#[unsafe(no_mangle)]
extern "C" fn fork_fits() -> i32 {
    let fits = cfg!(target_arch = "wasm64")
        && BACKGROUND.on()
        && !REFUSED.load(Relaxed)
        && now() >= GONE.load(Relaxed)
        && room_for_copy(memory_pages());
    if !fits && STATUS.load(Acquire) == NONE && AHEAD.load(Relaxed) != 0 {
        discard_copy();
    }
    fits.into()
}

#[unsafe(no_mangle)]
extern "C" fn fork_ahead() {
    if STATUS.load(Relaxed) == NONE && fork_fits() != 0 && AHEAD.swap(1, Relaxed) == 0 {
        EARLY.taken.store(0, Relaxed);
        EARLY.choose();
        unsafe { fork_prepare(&EARLY, &AHEAD, helpers()) };
    }
}

fn helpers() -> i32 {
    (start::logical_cores() / 2).clamp(1, 8)
}

// The crash handler forks too, which stays refused.
struct Begun {
    saving: bool,
    call: Option<(Ctx, Real)>,
    pipe: [i32; 2],
}
static BEGUN: Lock<Begun> = Lock::new(Begun {
    saving: false,
    call: None,
    pipe: [-1; 2],
});

static CHILD: AtomicBool = AtomicBool::new(false);

pub(crate) fn child() -> bool {
    CHILD.load(Relaxed)
}

const NONE: u32 = u32::MAX;
const RUNNING: u32 = u32::MAX - 1;
const KILLED: u32 = 9;
static STATUS: AtomicU32 = AtomicU32::new(NONE);

#[unsafe(export_name = "wrap__ZN18AsyncScenarioSaver4saveESt8functionIFvvEEP8ScenarioRKN10Filesystem4PathERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEbP14InfoBoxManager8SaveTypeS2_")]
extern "C" fn save(c: &mut Ctx, real: Real) {
    BEGUN.with(|b| b.saving = true);
    let ok = catch_call(c, guest_fn(real), &[]).is_some();
    BEGUN.with(|b| (b.saving, b.call) = (false, None));
    if !ok {
        rethrow();
    }
}

#[unsafe(export_name = "wrap__ZN17ChildProcessAgent4forkESt8functionIFviEES0_IFviNS_13ProcessStatusEEE")]
extern "C" fn agent_fork(c: &mut Ctx, real: Real) {
    let begun = unsafe { core::ptr::read(c) };
    BEGUN.with(|b| {
        if b.saving {
            b.call = Some((begun, real));
        }
    });
    real(c)
}

// A megabase's save reports its progress 100,000 times.
#[unsafe(export_name = "wrap__ZZZN18AsyncScenarioSaver6doSaveESt8functionIFvvEEENK3$_0clEiEN8Observer16onProgressUpdateEf")]
extern "C" fn progress(c: &mut Ctx, real: Real) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let now = now();
    if now >= NEXT.load(Relaxed) {
        NEXT.store(now + 100_000_000, Relaxed);
        real(c)
    }
}

// The child's writing end has to outlive the parent closing its own.
pub(crate) unsafe fn pipe(fds: *mut i32) -> i32 {
    BEGUN.with(|b| {
        let forking = b.call.is_some();
        if forking && child() {
            unsafe { *fds.cast() = b.pipe };
            return 0;
        }
        let r = unsafe { crate::fs::sys::pipe(fds) };
        if forking && r == 0 {
            b.pipe = [-1, unsafe { dup(*fds.add(1)) }];
        }
        r
    })
}

fn child_pid() -> i32 {
    unsafe { getpid() + 1 }
}

pub(crate) fn pid() -> i32 {
    match child() {
        true => child_pid(),
        false => unsafe { getpid() },
    }
}

pub(crate) fn fork(c: &mut Ctx) -> Result<i32, i32> {
    if child() {
        return Ok(0);
    }
    let Some(run) = BEGUN.with(|b| b.call.as_ref().map(|(c, _)| c.x[1])) else {
        return Err(ENOSYS);
    };
    if STATUS.load(Acquire) != NONE {
        return Err(EAGAIN);
    }
    // before the child can end
    STATUS.store(RUNNING, Relaxed);
    if copy().is_err() {
        discard_copy();
        unsafe { real::close(BEGUN.with(|b| b.pipe[1])) };
        in_place(c, run);
    }
    Ok(child_pid())
}

fn in_place(c: &mut Ctx, run: u64) {
    let registers = unsafe { core::ptr::read(c) };
    let progress = unsafe { crate::fs::sys::open(c"/dev/null".as_ptr(), 1) };
    let saved = catch_call(c, rd(run + 0x18), &[run, addr(&progress)]).is_some();
    unsafe { crate::fs::sys::close(progress) };
    if !saved {
        STATUS.store(NONE, Relaxed);
        rethrow();
        return;
    }
    STATUS.store(0, Release);
    let _ = start::raise(c, start::SIGCHLD);
    *c = registers;
}

fn copy() -> Result<(), i32> {
    if fork_fits() == 0 {
        return Err(ENOMEM);
    }
    JOB.copied.store(0, Relaxed);
    JOB.state.store(IDLE, Relaxed);
    LAST.taken.store(0, Relaxed);
    LAST.count.store(0, Relaxed);
    EARLY.taken.store(SLICES as u32, Relaxed);
    // No other thread may be inside these while the memory is copied.
    OPEN.with(|_| {
        NET.with(|_| {
            MAPS.with(|_| {
                unsafe { fork_next(both, &JOB, &LAST, helpers()) };
                start::spawn_detached(both, (&raw mut *start::context()).cast())?;
                // The new thread's own memory has to be in the copy.
                LAST.choose();
                while JOB.copied.load(Acquire) == 0 {
                    let _ = futex::wait(&JOB.copied, 0, None);
                }
                match JOB.copied.load(Acquire) {
                    FAILED => {
                        REFUSED.store(true, Relaxed);
                        Err(ENOMEM)
                    }
                    _ => Ok(()),
                }
            })
        })
    })
}

extern "C" fn both(forking: *mut c_void) -> *mut c_void {
    if unsafe { fork_child() } != 0 {
        run(forking)
    }
    if JOB.copied.load(Acquire) == DONE {
        serve();
    }
    core::ptr::null_mut()
}

fn run(forking: *mut c_void) -> ! {
    #[cfg(target_arch = "wasm64")]
    unsafe {
        fork_disown()
    };
    CHILD.store(true, Relaxed);
    OPEN.release();
    NET.release();
    MAPS.release();
    start::adopt_context(forking);
    let c = start::context();
    if let Some((begun, real)) = BEGUN.with(|b| {
        b.call
            .as_ref()
            .map(|(c, r)| (unsafe { core::ptr::read(c) }, *r))
    }) {
        *c = begun;
        real(c);
    }
    exit(1)
}

pub(crate) fn exit(status: i32) -> ! {
    ask(EXIT, &[Pass::Value(i64::from(status))]);
    static NEVER: AtomicU32 = AtomicU32::new(0);
    loop {
        let _ = futex::wait(&NEVER, 0, None);
    }
}

// A silent child hangs, for example on a lock whose owner stayed behind.
fn serve() {
    let mut open = Vec::new();
    let status = loop {
        if JOB.died.load(Acquire) != 0 {
            break KILLED;
        }
        match JOB.state.load(Acquire) {
            IDLE => {
                if futex::wait(&JOB.state, IDLE, Some(120_000_000_000)) == Err(ETIMEDOUT) {
                    break KILLED;
                }
            }
            _ => {
                let call = unsafe { &mut *JOB.call.get() };
                if call.number == EXIT {
                    break (call.args[0] as u32 & 0xff) << 8;
                }
                call.result = make(call.number, call.args);
                match (call.number, call.result) {
                    (OPENAT, fd @ 0..) => open.push(fd as i32),
                    (CLOSE, 0) => open.retain(|&fd| i64::from(fd) != call.args[0]),
                    _ => {}
                }
                JOB.state.store(IDLE, Release);
                futex::wake(&JOB.state, u32::MAX);
            }
        }
    };
    if status != 0 {
        REFUSED.store(true, Relaxed);
    }
    discard_copy();
    open.push(BEGUN.with(|b| b.pipe[1]));
    for fd in open {
        unsafe { real::close(fd) };
    }
    STATUS.store(status, Release);
    futex::wake(&STATUS, 1);
    let _ = start::raise(start::context(), start::SIGCHLD);
}

pub(crate) fn wait(pid: i32, status: u64, options: i32) -> Result<i32, i32> {
    const WNOHANG: i32 = 1;
    loop {
        match STATUS.load(Acquire) {
            NONE => return Err(ECHILD),
            _ if pid > 0 && pid != child_pid() => return Err(ECHILD),
            RUNNING if options & WNOHANG != 0 => return Ok(0),
            RUNNING => drop(futex::wait(&STATUS, RUNNING, None)),
            s => {
                STATUS.store(NONE, Release);
                if status != 0 {
                    wr(status, s);
                }
                return Ok(child_pid());
            }
        }
    }
}

enum Pass {
    Value(i64),
    In(usize, usize),
    Out(usize, usize),
}

fn text(path: *const c_char) -> Pass {
    Pass::In(path as usize, cstr(addr(path)).len() + 1)
}

fn ask(number: u32, args: &[Pass]) -> i64 {
    static TURN: AtomicU32 = AtomicU32::new(0);
    while TURN.swap(1, Acquire) != 0 {
        let _ = futex::wait(&TURN, 1, None);
    }
    let mut call = Call {
        number,
        args: [0; 5],
        result: 0,
    };
    let mut free = JOB.data.get() as usize;
    for (slot, arg) in call.args.iter_mut().zip(args) {
        *slot = match *arg {
            Pass::Value(v) => v,
            Pass::In(at, len) | Pass::Out(at, len) => {
                let there = free;
                free += len.next_multiple_of(16);
                assert!(free <= JOB.data.get() as usize + CHUNK);
                if let Pass::In(..) = arg {
                    unsafe { fork_copy(1, there, at, len) };
                }
                there as i64
            }
        };
    }
    let whole = (
        JOB.call.get() as usize,
        (&raw mut call) as usize,
        size_of::<Call>(),
    );
    unsafe {
        fork_copy(1, whole.0, whole.1, whole.2);
        fork_ask(JOB.state.as_ptr() as usize, (number == EXIT).into());
        fork_copy(0, whole.0, whole.1, whole.2);
    }
    for (&there, arg) in call.args.iter().zip(args) {
        if let Pass::Out(at, len) = *arg {
            unsafe { fork_copy(0, there as usize, at, len) };
        }
    }
    TURN.store(0, Release);
    futex::wake(&TURN, 1);
    call.result
}

const EXIT: u32 = 0;
const OPENAT: u32 = 1;
const CLOSE: u32 = 2;
const READ: u32 = 3;
const WRITE: u32 = 4;
const SEEK: u32 = 5;

macro_rules! calls {
    ($($number:literal $name:literal $f:ident($($a:ident: $t:ty = $pass:expr),*);)*) => {
        mod real {
            use super::*;
            unsafe extern "C" {
                $(#[link_name = concat!("__real_", $name)]
                pub fn $f($($a: $t),*) -> i32;)*
                #[link_name = "__real___wasi_fd_close"]
                pub fn close(fd: i32) -> i32;
                #[link_name = "__real___wasi_fd_read"]
                pub fn read(fd: i32, parts: *const [usize; 2], count: usize, done: *mut usize) -> i32;
                #[link_name = "__real___wasi_fd_write"]
                pub fn write(fd: i32, parts: *const [usize; 2], count: usize, done: *mut usize) -> i32;
                #[link_name = "__real___wasi_fd_seek"]
                pub fn seek(fd: i32, offset: i64, whence: i32, at: *mut i64) -> i32;
            }
        }
        $(#[unsafe(export_name = concat!("__wrap_", $name))]
        unsafe extern "C" fn $f($($a: $t),*) -> i32 {
            match child() {
                false => unsafe { real::$f($($a),*) },
                true => ask($number, &[$($pass),*]) as i32,
            }
        })*
        fn make(number: u32, a: [i64; 5]) -> i64 {
            let mut n = 0;
            let mut done = 0;
            let mut arg = || { n += 1; a[n - 1] };
            match number {
                CLOSE => -i64::from(unsafe { real::close(a[0] as i32) }),
                READ | WRITE => {
                    let call = if number == READ { real::read } else { real::write };
                    match unsafe { call(a[0] as i32, &[a[1] as usize, a[2] as usize], 1, &mut done) } {
                        0 => done as i64,
                        e => -i64::from(e),
                    }
                }
                SEEK => {
                    let mut at = 0;
                    match unsafe { real::seek(a[0] as i32, a[1], a[2] as i32, &mut at) } {
                        0 => at,
                        e => -i64::from(e),
                    }
                }
                $($number => {
                    $(let $a = <$t as Wire>::from(arg());)*
                    i64::from(unsafe { real::$f($($a),*) })
                })*
                _ => fatal(format_args!("the background save made an unknown call, {number}")),
            }
        }
    };
}

trait Wire {
    fn from(v: i64) -> Self;
}
macro_rules! wire {
    ($($t:ty),*) => { $(impl Wire for $t { fn from(v: i64) -> Self { v as usize as $t } })* };
}
wire!(i32, u32, usize, *const c_char, *mut c_void, *const c_void);

fn value(v: impl Into<i64>) -> Pass {
    Pass::Value(v.into())
}

const STAT: usize = size_of::<crate::fs::emscripten::HostStat>();
const FDSTAT: usize = 24;
const REST: usize = size_of::<i32>();

calls! {
    1 "__syscall_openat" openat(dir: i32 = value(dir), path: *const c_char = text(path), flags: i32 = value(flags), mode: *const c_void = Pass::In(mode as usize, REST));
    6 "__syscall_stat64" stat(path: *const c_char = text(path), to: *mut c_void = Pass::Out(to as usize, STAT));
    7 "__syscall_lstat64" lstat(path: *const c_char = text(path), to: *mut c_void = Pass::Out(to as usize, STAT));
    8 "__syscall_fstat64" fstat(fd: i32 = value(fd), to: *mut c_void = Pass::Out(to as usize, STAT));
    9 "__syscall_newfstatat" fstatat(dir: i32 = value(dir), path: *const c_char = text(path), to: *mut c_void = Pass::Out(to as usize, STAT), flags: i32 = value(flags));
    10 "__syscall_getdents64" getdents(fd: i32 = value(fd), to: *mut c_void = Pass::Out(to as usize, len), len: usize = value(len as i64));
    11 "__syscall_fcntl64" fcntl(fd: i32 = value(fd), command: i32 = value(command), arg: *const c_void = Pass::In(arg as usize, REST));
    12 "__syscall_faccessat" access(dir: i32 = value(dir), path: *const c_char = text(path), mode: i32 = value(mode), flags: i32 = value(flags));
    13 "__syscall_chmod" chmod(path: *const c_char = text(path), mode: u32 = value(mode));
    14 "__syscall_fchmodat2" chmodat(dir: i32 = value(dir), path: *const c_char = text(path), mode: u32 = value(mode), flags: i32 = value(flags));
    15 "__syscall_fchownat" chown(dir: i32 = value(dir), path: *const c_char = text(path), user: u32 = value(user), group: u32 = value(group), flags: i32 = value(flags));
    16 "__syscall_mkdirat" mkdir(dir: i32 = value(dir), path: *const c_char = text(path), mode: u32 = value(mode));
    17 "__syscall_renameat" rename(from: i32 = value(from), old: *const c_char = text(old), to: i32 = value(to), new: *const c_char = text(new));
    18 "__syscall_unlinkat" unlink(dir: i32 = value(dir), path: *const c_char = text(path), flags: i32 = value(flags));
    19 "__wasi_fd_fdstat_get" describe(fd: i32 = value(fd), to: *mut c_void = Pass::Out(to as usize, FDSTAT));
}

#[unsafe(export_name = "__wrap___wasi_fd_close")]
unsafe extern "C" fn close(fd: i32) -> i32 {
    match child() {
        false => unsafe { real::close(fd) },
        true => -ask(CLOSE, &[value(fd)]) as i32,
    }
}

#[unsafe(export_name = "__wrap___wasi_fd_read")]
unsafe extern "C" fn read(
    fd: i32,
    parts: *const [usize; 2],
    count: usize,
    done: *mut usize,
) -> i32 {
    match child() {
        false => unsafe { real::read(fd, parts, count, done) },
        true => unsafe { parts_of(READ, fd, parts, count, done) },
    }
}

#[unsafe(export_name = "__wrap___wasi_fd_write")]
unsafe extern "C" fn write(
    fd: i32,
    parts: *const [usize; 2],
    count: usize,
    done: *mut usize,
) -> i32 {
    match child() {
        false => unsafe { real::write(fd, parts, count, done) },
        true => unsafe { parts_of(WRITE, fd, parts, count, done) },
    }
}

unsafe fn parts_of(
    number: u32,
    fd: i32,
    parts: *const [usize; 2],
    count: usize,
    done: *mut usize,
) -> i32 {
    unsafe { *done = 0 };
    for &[at, len] in unsafe { core::slice::from_raw_parts(parts, count) } {
        for from in (0..len).step_by(CHUNK) {
            let n = CHUNK.min(len - from);
            let part = match number {
                READ => Pass::Out(at + from, n),
                _ => Pass::In(at + from, n),
            };
            match ask(number, &[value(fd), part, value(n as i64)]) {
                e @ ..0 => return if unsafe { *done } == 0 { -e as i32 } else { 0 },
                r => {
                    unsafe { *done += r as usize };
                    if (r as usize) < n {
                        return 0;
                    }
                }
            }
        }
    }
    0
}

#[unsafe(export_name = "__wrap___wasi_fd_seek")]
unsafe extern "C" fn seek(fd: i32, offset: i64, whence: i32, at: *mut i64) -> i32 {
    if !child() {
        return unsafe { real::seek(fd, offset, whence, at) };
    }
    match ask(SEEK, &[value(fd), value(offset), value(whence)]) {
        e @ ..0 => -e as i32,
        r => {
            unsafe { *at = r };
            0
        }
    }
}
