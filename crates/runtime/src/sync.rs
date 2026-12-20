use crate::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ffi::c_void;
use core::sync::atomic::{AtomicI32, AtomicU32, AtomicU64, Ordering::*};

unsafe extern "C" {
    fn gettid() -> i32;
    fn sched_yield() -> i32;
}

// Emscripten's futex busy-waits on the browser main thread, where Atomics.wait is forbidden.
#[cfg(target_family = "wasm")]
pub(crate) mod futex {
    use super::*;

    unsafe extern "C" {
        fn emscripten_futex_wait(a: *const AtomicU32, v: u32, ms: f64) -> i32;
        fn emscripten_futex_wake(a: *const AtomicU32, n: i32) -> i32;
    }

    pub fn wait(a: &AtomicU32, v: u32, ns: Option<i64>) -> Result<(), i32> {
        match unsafe { emscripten_futex_wait(a, v, ns.map_or(f64::INFINITY, |n| n as f64 / 1e6)) } {
            0 => Ok(()),
            e => Err(errno_to_guest(-e)),
        }
    }

    pub fn wake(a: &AtomicU32, n: u32) -> u32 {
        unsafe { emscripten_futex_wake(a, n.min(i32::MAX as u32) as i32) as u32 }
    }
}

#[cfg(not(target_family = "wasm"))]
pub(crate) mod futex {
    use super::*;

    const SYS_FUTEX: i64 = if cfg!(target_arch = "x86_64") {
        202
    } else {
        98
    };

    unsafe extern "C" {
        fn syscall(n: i64, ...) -> i64;
    }

    pub fn wait(a: &AtomicU32, v: u32, ns: Option<i64>) -> Result<(), i32> {
        let ts = ns.map(|n| libc::Timespec {
            sec: n / 1_000_000_000,
            nsec: (n % 1_000_000_000) as isize,
        });
        let tp = ts
            .as_ref()
            .map_or(core::ptr::null(), |t| t as *const libc::Timespec);
        match unsafe { syscall(SYS_FUTEX, a.as_ptr(), 128, v, tp) } {
            0 => Ok(()),
            _ => Err(std::io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(EINVAL)),
        }
    }

    pub fn wake(a: &AtomicU32, n: u32) -> u32 {
        unsafe { syscall(SYS_FUTEX, a.as_ptr(), 129, n.min(i32::MAX as u32)) as u32 }
    }
}

// Guest objects keep their glibc layout and are used in place, so glibc's static initializers work unchanged.
fn obj<'a, T>(a: u64) -> &'a T {
    unsafe { &*(a as usize as *const T) }
}

// glibc's owner field holds the kernel thread id.
fn tid() -> i32 {
    unsafe { gettid() }
}

fn park(w: &AtomicU32, v: u32) {
    let _ = futex::wait(w, v, None);
}

pub(crate) fn nanos(s: i64, ns: i64) -> i64 {
    s.saturating_mul(1_000_000_000).saturating_add(ns)
}

// Nanoseconds in a guest timespec (`unit` 1) or timeval (1000), saturating; EINVAL for a fraction outside a second.
pub(crate) fn span(t: u64, unit: i64) -> Result<i64, i32> {
    match rd::<[i64; 2]>(t) {
        [s, f] if (0..1_000_000_000 / unit).contains(&f) => Ok(nanos(s, f * unit)),
        _ => Err(EINVAL),
    }
}

// A timespec timeout, which may not be negative
pub(crate) fn relative(t: u64) -> Result<i64, i32> {
    match span(t, 1)? {
        n @ 0.. => Ok(n),
        _ => Err(EINVAL),
    }
}

#[derive(Clone, Copy)]
struct Deadline {
    clock: i32,
    at: i64,
}

impl Deadline {
    fn new(clock: i32, ts: u64) -> Result<Self, i32> {
        match clock {
            0 | 1 => Ok(Deadline {
                clock,
                at: span(ts, 1)?,
            }),
            _ => Err(EINVAL),
        }
    }

    fn left(self) -> Result<i64, i32> {
        Ok(self.at.saturating_sub(clock(self.clock)?).max(0))
    }
}

// One futex wait bounded by the deadline; a wake, a changed word and a spurious return all count as Ok.
fn wait_until(w: &AtomicU32, v: u32, d: Option<Deadline>) -> Result<(), i32> {
    match futex::wait(w, v, d.map(Deadline::left).transpose()?) {
        Err(ETIMEDOUT) => Err(ETIMEDOUT),
        _ => Ok(()),
    }
}

#[repr(C)]
struct Mutex {
    lock: AtomicU32,
    count: AtomicU32,
    owner: AtomicI32,
    _users: u32,
    kind: AtomicI32,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Normal,
    Recursive,
    Check,
}

// Lock word as in glibc: 0 free, 1 held, 2 held with sleepers.
impl Mutex {
    fn kind(&self) -> Result<Kind, i32> {
        match self.kind.load(Relaxed) & 127 {
            0 | 3 => Ok(Kind::Normal),
            1 => Ok(Kind::Recursive),
            2 => Ok(Kind::Check),
            _ => Err(EINVAL),
        }
    }

    fn lock(&self, me: i32, block: bool) -> Result<(), i32> {
        let kind = self.kind()?;
        if kind != Kind::Normal && self.owner.load(Relaxed) == me {
            return match (kind, block) {
                (Kind::Recursive, _) => match self.count.load(Relaxed) {
                    u32::MAX => Err(EAGAIN),
                    n => {
                        self.count.store(n + 1, Relaxed);
                        Ok(())
                    }
                },
                (_, true) => Err(EDEADLK),
                (_, false) => Err(EBUSY),
            };
        }
        if self.lock.compare_exchange(0, 1, Acquire, Relaxed).is_err() {
            if !block {
                return Err(EBUSY);
            }
            while self.lock.swap(2, Acquire) != 0 {
                park(&self.lock, 2);
            }
        }
        self.owner.store(me, Relaxed);
        self.count.store(1, Relaxed);
        Ok(())
    }

    fn unlock(&self, me: i32) -> Result<(), i32> {
        let kind = self.kind()?;
        if kind != Kind::Normal && self.owner.load(Relaxed) != me {
            return Err(EPERM);
        }
        if kind == Kind::Recursive {
            let n = self.count.load(Relaxed) - 1;
            if n > 0 {
                self.count.store(n, Relaxed);
                return Ok(());
            }
        }
        self.owner.store(0, Relaxed);
        if self.lock.swap(0, Release) == 2 {
            futex::wake(&self.lock, 1);
        }
        Ok(())
    }
}

// Two words of glibc's 48-byte condition. Keep the full 32-bit futex sequence.
#[repr(C)]
struct Condition {
    seq: AtomicU32,
    waiters: AtomicU32,
}

fn cond_wait(cv: u64, m: u64, d: Option<Deadline>) -> Result<(), i32> {
    let (cv, m, me) = (obj::<Condition>(cv), obj::<Mutex>(m), tid());
    // Either the waker sees the registration or the waiter sees the new
    // sequence, even for a signal sent without locking the associated mutex.
    cv.waiters.fetch_add(1, SeqCst);
    let s = cv.seq.load(SeqCst);
    let unlocked = m.unlock(me);
    let r = unlocked.and_then(|()| wait_until(&cv.seq, s, d));
    cv.waiters.fetch_sub(1, SeqCst);
    unlocked?;
    m.lock(me, true).and(r)
}

fn cond_wake(cv: u64, n: u32) -> i32 {
    let cv = obj::<Condition>(cv);
    cv.seq.fetch_add(1, SeqCst);
    if cv.waiters.load(SeqCst) != 0 {
        futex::wake(&cv.seq, n);
    }
    0
}

#[repr(C)]
struct RwLock {
    state: AtomicU32,
    _pad: [u32; 5],
    writer: AtomicI32,
}

const WRITER: u32 = 1 << 30;
const PARKED: u32 = 1 << 31;
const READERS: u32 = WRITER - 1;

// glibc's default kind prefers readers: a reader enters whenever no writer holds the lock.
impl RwLock {
    fn lock(&self, write: bool, block: bool) -> Result<(), i32> {
        let me = tid();
        if block && self.writer.load(Relaxed) == me {
            return Err(EDEADLK);
        }
        loop {
            let s = self.state.load(Relaxed);
            let next = match (write, s & !PARKED) {
                (true, 0) => Some(s | WRITER),
                (false, READERS) => return Err(EAGAIN),
                (false, r) if r & WRITER == 0 => Some(s + 1),
                _ => None,
            };
            match next {
                Some(n) => {
                    if self
                        .state
                        .compare_exchange_weak(s, n, Acquire, Relaxed)
                        .is_ok()
                    {
                        if write {
                            self.writer.store(me, Relaxed);
                        }
                        return Ok(());
                    }
                }
                None if !block => return Err(EBUSY),
                None => {
                    let p = s | PARKED;
                    if s == p
                        || self
                            .state
                            .compare_exchange_weak(s, p, Relaxed, Relaxed)
                            .is_ok()
                    {
                        park(&self.state, p);
                    }
                }
            }
        }
    }

    fn unlock(&self) -> Result<(), i32> {
        loop {
            let s = self.state.load(Relaxed);
            let n = match s & !PARKED {
                0 => return Err(EPERM),
                WRITER => {
                    self.writer.store(0, Relaxed);
                    0
                }
                1 => 0,
                _ => s - 1,
            };
            if self
                .state
                .compare_exchange_weak(s, n, Release, Relaxed)
                .is_ok()
            {
                if s & PARKED != 0 && n == 0 {
                    futex::wake(&self.state, u32::MAX);
                }
                return Ok(());
            }
        }
    }
}

const SEM_VALUE_MAX: u32 = i32::MAX as u32;

fn sem_wait(s: u64, block: bool, d: Option<Deadline>) -> Result<(), i32> {
    let v = obj::<AtomicU32>(s);
    loop {
        match v.load(Relaxed) {
            0 if !block => return Err(EAGAIN),
            0 => wait_until(v, 0, d)?,
            n => {
                if v.compare_exchange_weak(n, n - 1, Acquire, Relaxed).is_ok() {
                    return Ok(());
                }
            }
        }
    }
}

const KEYS_MAX: usize = 1024;

// seq is odd while the key is allocated; a value counts only if stored under the key's current seq.
struct Key {
    seq: AtomicU32,
    dtor: AtomicU64,
}

impl Key {
    fn flip(&self, from: u32) -> bool {
        self.seq
            .try_update(AcqRel, Relaxed, |s| (s % 2 == from).then_some(s + 1))
            .is_ok()
    }
}

static KEYS: [Key; KEYS_MAX] = [const {
    Key {
        seq: AtomicU32::new(0),
        dtor: AtomicU64::new(0),
    }
}; KEYS_MAX];

type Values = Vec<(u32, u64)>;

unsafe extern "C" fn drop_values(p: *mut c_void) {
    drop(unsafe { Box::from_raw(p.cast::<Values>()) })
}

// A guest thread is a host thread, so its key values hang off one host key that frees them at thread exit.
fn values<'a>() -> &'a mut Values {
    static HOST: AtomicU32 = AtomicU32::new(0);
    let key = match HOST.load(Acquire) {
        0 => {
            let mut k = 0;
            assert_eq!(unsafe { libc::pthread_key_create(&mut k, drop_values) }, 0);
            match HOST.compare_exchange(0, k + 1, AcqRel, Acquire) {
                Ok(_) => k,
                Err(won) => {
                    unsafe { libc::pthread_key_delete(k) };
                    won - 1
                }
            }
        }
        k => k - 1,
    };
    let p = unsafe { libc::pthread_getspecific(key) }.cast::<Values>();
    match p.is_null() {
        false => unsafe { &mut *p },
        true => {
            let p = Box::into_raw(Box::new(Values::new()));
            assert_eq!(unsafe { libc::pthread_setspecific(key, p.cast()) }, 0);
            unsafe { &mut *p }
        }
    }
}

// Run by the thread start code when a guest thread ends: glibc's four destructor rounds while values remain.
pub fn thread_exit(c: &mut Ctx) {
    for _ in 0..4 {
        let mut ran = false;
        let mut k = 0;
        while let Some(&(seq, v)) = values().get(k) {
            let key = &KEYS[k];
            if v != 0 && seq == key.seq.load(Acquire) {
                values()[k].1 = 0;
                let d = key.dtor.load(Acquire);
                if d != 0 {
                    call(c, d, &[v]);
                    ran = true;
                }
            }
            k += 1;
        }
        if !ran {
            break;
        }
    }
}

fn sleep(ns: i64) -> Result<(), i32> {
    let ts = libc::Timespec {
        sec: ns / 1_000_000_000,
        nsec: (ns % 1_000_000_000) as isize,
    };
    match unsafe { libc::nanosleep(&ts, core::ptr::null_mut()) } {
        0 => Ok(()),
        _ => Err(EINTR),
    }
}

// The futex operations libstdc++ issues: WAIT with a relative timeout, WAIT_BITSET with an absolute one, WAKE.
fn sys_futex(a: u64, op: i32, v: u32, ts: u64, bits: u32) -> Result<i64, i32> {
    let w = obj::<AtomicU32>(a);
    let ns = match (op & 127, ts) {
        (1, _) => return Ok(futex::wake(w, v).into()),
        (9, _) if bits == 0 => return Err(EINVAL),
        (0 | 9, 0) => None,
        (0, ts) => Some(relative(ts)?),
        (9, ts) => Some(Deadline::new(if op & 256 == 0 { 1 } else { 0 }, ts)?.left()?),
        _ => return Err(ENOSYS),
    };
    futex::wait(w, v, ns).map(|()| 0)
}

// glibc clears this when a second thread starts; starting at 0 keeps libstdc++ on its atomic paths throughout.
#[unsafe(export_name = "imp___libc_single_threaded")]
pub static SINGLE_THREADED: u8 = 0;

imports! {
    fn imp_pthread_mutexattr_init(a: u64) -> i32 {
        wr(a, 0i32);
        0
    }

    fn imp_pthread_mutexattr_destroy(_a: u64) -> i32 {
        0
    }

    fn imp_pthread_mutexattr_settype(a: u64, kind: i32) -> i32 {
        match kind {
            0..=3 => {
                wr(a, kind);
                0
            }
            _ => EINVAL,
        }
    }

    fn imp_pthread_mutex_init(m: u64, a: u64) -> i32 {
        wr(m, [0u64; 6]);
        obj::<Mutex>(m).kind.store(match a { 0 => 0, a => rd(a) }, Relaxed);
        0
    }

    fn imp_pthread_mutex_destroy(m: u64) -> i32 {
        match obj::<Mutex>(m).lock.load(Relaxed) {
            0 => 0,
            _ => EBUSY,
        }
    }

    fn imp_pthread_mutex_lock(m: u64) -> i32 {
        code(obj::<Mutex>(m).lock(tid(), true))
    }

    fn imp_pthread_mutex_trylock(m: u64) -> i32 {
        code(obj::<Mutex>(m).lock(tid(), false))
    }

    fn imp_pthread_mutex_unlock(m: u64) -> i32 {
        code(obj::<Mutex>(m).unlock(tid()))
    }

    fn imp_pthread_cond_init(cv: u64, _a: u64) -> i32 {
        wr(cv, [0u64; 6]);
        0
    }

    fn imp_pthread_cond_destroy(cv: u64) -> i32 {
        // Broadcast permits immediate destruction. Waiters drop their last
        // reference before relocking the mutex the destroyer may still hold.
        while obj::<Condition>(cv).waiters.load(SeqCst) != 0 {
            unsafe { sched_yield(); }
        }
        0
    }

    fn imp_pthread_cond_wait(cv: u64, m: u64) -> i32 {
        code(cond_wait(cv, m, None))
    }

    fn imp_pthread_cond_timedwait(cv: u64, m: u64, ts: u64) -> i32 {
        code(Deadline::new(0, ts).and_then(|d| cond_wait(cv, m, Some(d))))
    }

    fn imp_pthread_cond_clockwait(cv: u64, m: u64, clock: i32, ts: u64) -> i32 {
        code(Deadline::new(clock, ts).and_then(|d| cond_wait(cv, m, Some(d))))
    }

    fn imp_pthread_cond_signal(cv: u64) -> i32 {
        cond_wake(cv, 1)
    }

    fn imp_pthread_cond_broadcast(cv: u64) -> i32 {
        cond_wake(cv, u32::MAX)
    }

    fn imp_pthread_rwlock_init(rw: u64, _a: u64) -> i32 {
        wr(rw, [0u64; 7]);
        0
    }

    fn imp_pthread_rwlock_destroy(_rw: u64) -> i32 {
        0
    }

    fn imp_pthread_rwlock_rdlock(rw: u64) -> i32 {
        code(obj::<RwLock>(rw).lock(false, true))
    }

    fn imp_pthread_rwlock_tryrdlock(rw: u64) -> i32 {
        code(obj::<RwLock>(rw).lock(false, false))
    }

    fn imp_pthread_rwlock_wrlock(rw: u64) -> i32 {
        code(obj::<RwLock>(rw).lock(true, true))
    }

    fn imp_pthread_rwlock_trywrlock(rw: u64) -> i32 {
        code(obj::<RwLock>(rw).lock(true, false))
    }

    fn imp_pthread_rwlock_unlock(rw: u64) -> i32 {
        code(obj::<RwLock>(rw).unlock())
    }

    fn imp_pthread_key_create(out: u64, dtor: u64) -> i32 {
        match KEYS.iter().position(|k| k.flip(0)) {
            Some(i) => {
                KEYS[i].dtor.store(dtor, Release);
                wr(out, i as u32);
                0
            }
            None => EAGAIN,
        }
    }

    fn imp_pthread_key_delete(key: u32) -> i32 {
        match KEYS.get(key as usize).is_some_and(|k| k.flip(1)) {
            true => 0,
            false => EINVAL,
        }
    }

    fn imp_pthread_getspecific(key: u32) -> u64 {
        match (KEYS.get(key as usize), values().get(key as usize)) {
            (Some(k), Some(&(seq, v))) if seq == k.seq.load(Relaxed) => v,
            _ => 0,
        }
    }

    fn imp_pthread_setspecific(key: u32, v: u64) -> i32 {
        let i = key as usize;
        match KEYS.get(i).map(|k| k.seq.load(Relaxed)) {
            Some(seq) if seq % 2 == 1 => {
                let vals = values();
                if vals.len() <= i {
                    vals.resize(i + 1, (0, 0));
                }
                vals[i] = (seq, v);
                0
            }
            _ => EINVAL,
        }
    }

    // A transfer leaving the init routine resets the control, so the next call runs it again: glibc's cleanup on
    // cancellation, and what std::call_once promises for an exception (glibc on AArch64 aborts instead).
    fn imp_pthread_once[c](o: u64, init: u64) -> i32 {
        let st = obj::<AtomicU32>(o);
        loop {
            match st.compare_exchange(0, 1, Acquire, Acquire) {
                Ok(_) => {
                    let done = catch_call(c, init, &[]).is_some();
                    st.store(if done { 2 } else { 0 }, Release);
                    futex::wake(st, u32::MAX);
                    if !done {
                        rethrow();
                    }
                    return 0;
                }
                Err(2) => return 0,
                Err(s) => park(st, s),
            }
        }
    }

    fn imp_sem_init[c](s: u64, _shared: i32, v: u32) -> i32 {
        status(c, match v {
            0..=SEM_VALUE_MAX => {
                wr(s, [u64::from(v), 0, 0, 0]);
                Ok(())
            }
            _ => Err(EINVAL),
        })
    }

    fn imp_sem_destroy(_s: u64) -> i32 {
        0
    }

    fn imp_sem_wait[c](s: u64) -> i32 {
        status(c, sem_wait(s, true, None))
    }

    fn imp_sem_trywait[c](s: u64) -> i32 {
        status(c, sem_wait(s, false, None))
    }

    fn imp_sem_timedwait[c](s: u64, ts: u64) -> i32 {
        status(c, Deadline::new(0, ts).and_then(|d| sem_wait(s, true, Some(d))))
    }

    fn imp_sem_post[c](s: u64) -> i32 {
        let v = obj::<AtomicU32>(s);
        status(c, match v.try_update(Release, Relaxed, |n| (n < SEM_VALUE_MAX).then_some(n + 1)) {
            Ok(_) => {
                futex::wake(v, 1);
                Ok(())
            }
            Err(_) => Err(EOVERFLOW),
        })
    }

    fn imp_sem_getvalue(s: u64, out: u64) -> i32 {
        wr(out, obj::<AtomicU32>(s).load(Relaxed));
        0
    }

    fn imp_sched_yield() -> i32 {
        unsafe { sched_yield() }
    }

    // The browser schedules every thread alike: SCHED_OTHER at priority 0 is the only policy there is.
    fn imp_sched_getscheduler(_pid: i32) -> i32 {
        0
    }

    fn imp_sched_getparam(_pid: i32, p: u64) -> i32 {
        wr(p, 0i32);
        0
    }

    fn imp_pthread_getschedparam(_t: u64, policy: u64, p: u64) -> i32 {
        wr(policy, 0i32);
        wr(p, 0i32);
        0
    }

    fn imp_sched_setscheduler[c](_pid: i32, policy: i32, p: u64) -> i32 {
        status(c, match (policy & !0x4000_0000, rd::<i32>(p)) {
            (0, 0) => Ok(()),
            (3 | 5, 0) | (1 | 2, 1..=99) => Err(EPERM),
            _ => Err(EINVAL),
        })
    }

    // Raising the nice value is always permitted on Linux and has nothing to act on here; lowering it needs privilege.
    fn imp_setpriority[c](which: i32, _who: u32, prio: i32) -> i32 {
        status(c, match (which, prio) {
            (0..=2, 0..) => Ok(()),
            (0..=2, _) => Err(EACCES),
            _ => Err(EINVAL),
        })
    }

    fn imp_pthread_equal(a: u64, b: u64) -> i32 {
        (a == b) as i32
    }

    fn imp_pthread_setname_np(_t: u64, name: u64) -> i32 {
        match nlen::<u8>(name, 16) {
            16 => ERANGE,
            _ => 0,
        }
    }

    // Nothing cancels guest threads, so the type is never consulted.
    fn imp_pthread_setcanceltype(ty: i32, old: u64) -> i32 {
        match ty {
            0 | 1 => {
                if old != 0 {
                    wr(old, 0i32);
                }
                0
            }
            _ => EINVAL,
        }
    }

    fn imp_nanosleep[c](req: u64, _rem: u64) -> i32 {
        status(c, relative(req).and_then(sleep))
    }

    fn imp_usleep[c](us: u32) -> i32 {
        status(c, sleep(i64::from(us) * 1000))
    }

    // The game issues futex (98), gettid (178), getrandom (278) and mlock2 (284); wasm memory is never paged out.
    fn imp_syscall[c](nr: i64, a: u64, b: u64, d: u64, e: u64, _f: u64, g: u64) -> i64 {
        let r = match nr {
            98 => sys_futex(a, b as i32, d as u32, e, g as u32),
            178 => Ok(tid().into()),
            278 => {
                entropy(slice_mut(a, b as usize));
                Ok(b as i64)
            }
            284 => Ok(0),
            _ => Err(ENOSYS),
        };
        or(c, r, -1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::*;
    use std::thread;
    use std::time::{Duration, Instant};

    fn mem<const N: usize>() -> u64 {
        addr(Box::leak(Box::new([0u64; N])).as_ptr())
    }

    // A mutex as glibc's static initializers leave it: zero but for the kind.
    fn mutex(kind: u32) -> u64 {
        let m = mem::<6>();
        wr(m + 16, kind);
        m
    }

    fn ts(s: i64, ns: i64) -> u64 {
        addr(Box::leak(Box::new([s, ns])).as_ptr())
    }

    fn soon(clock: i32, ms: i64) -> u64 {
        let n = crate::clock(clock).unwrap() + ms * 1_000_000;
        ts(n / 1_000_000_000, n % 1_000_000_000)
    }

    fn threads(n: u64, f: impl Fn(&mut T, u64) + Sync) {
        thread::scope(|s| {
            for i in 0..n {
                let f = &f;
                s.spawn(move || f(&mut T::new(), i));
            }
        });
    }

    fn bump(a: u64) {
        wr(a, rd::<u64>(a) + 1);
    }

    #[test]
    fn locks_exclude() {
        let mutexes = [0, 1, 2, 3].map(mutex);
        let (rw, cv, sem, ready, counts) =
            (mem::<7>(), mem::<6>(), mem::<4>(), mem::<1>(), mem::<6>());
        threads(4, |t, i| {
            for _ in 0..5000 {
                for (j, &m) in mutexes.iter().enumerate() {
                    let depth = if j == 1 { 2 } else { 1 };
                    (0..depth).for_each(|_| assert_eq!(t.x(imp_pthread_mutex_lock, &[m]), 0));
                    bump(counts + 8 * j as u64);
                    (0..depth).for_each(|_| assert_eq!(t.x(imp_pthread_mutex_unlock, &[m]), 0));
                }
                match i {
                    0 | 1 => {
                        assert_eq!(t.x(imp_pthread_rwlock_wrlock, &[rw]), 0);
                        bump(counts + 32);
                        bump(counts + 40);
                    }
                    _ => {
                        assert_eq!(t.x(imp_pthread_rwlock_rdlock, &[rw]), 0);
                        assert_eq!(rd::<u64>(counts + 32), rd::<u64>(counts + 40));
                    }
                }
                assert_eq!(t.x(imp_pthread_rwlock_unlock, &[rw]), 0);
            }
        });
        assert_eq!(
            rd::<[u64; 6]>(counts),
            [20000, 20000, 20000, 20000, 10000, 10000]
        );

        let m = mutexes[1];
        threads(5, |t, i| {
            match i {
                0 => (0..4000).for_each(|_| assert_eq!(t.x(imp_sem_post, &[sem]), 0)),
                _ => (0..1000).for_each(|_| assert_eq!(t.x(imp_sem_wait, &[sem]), 0)),
            }
            assert_eq!(t.x(imp_pthread_mutex_lock, &[m]), 0);
            match i {
                0 => {
                    wr(ready, 1u64);
                    assert_eq!(t.x(imp_pthread_cond_broadcast, &[cv]), 0);
                }
                _ => {
                    while rd::<u64>(ready) == 0 {
                        assert_eq!(t.x(imp_pthread_cond_wait, &[cv, m]), 0);
                    }
                }
            }
            assert_eq!(t.x(imp_pthread_mutex_unlock, &[m]), 0);
        });
        let v = mem::<1>();
        assert_eq!(T::new().x(imp_sem_getvalue, &[sem, v]), 0);
        assert_eq!(rd::<u64>(v), 0);
    }

    #[test]
    fn lock_errors() {
        let mut t = T::new();
        let [plain, rec, check] = [0, 1, 2].map(mutex);
        let (attr, made) = (mem::<1>(), mutex(9));
        assert_eq!(
            t.x(imp_pthread_mutexattr_settype, &[attr, 4]) as i32,
            EINVAL
        );
        assert_eq!(t.x(imp_pthread_mutexattr_settype, &[attr, 2]), 0);
        assert_eq!(t.x(imp_pthread_mutex_init, &[made, attr]), 0);
        assert_eq!(rd::<[u32; 6]>(made), [0, 0, 0, 0, 2, 0]);
        for m in [plain, rec, check, made] {
            assert_eq!(t.x(imp_pthread_mutex_lock, &[m]), 0);
        }
        assert_eq!(t.x(imp_pthread_mutex_destroy, &[plain]) as i32, EBUSY);
        assert_eq!(t.x(imp_pthread_mutex_trylock, &[rec]), 0);
        assert_eq!(t.x(imp_pthread_mutex_lock, &[check]) as i32, EDEADLK);
        assert_eq!(t.x(imp_pthread_mutex_trylock, &[check]) as i32, EBUSY);
        threads(1, |u, _| {
            for m in [plain, rec, check] {
                assert_eq!(u.x(imp_pthread_mutex_trylock, &[m]) as i32, EBUSY);
            }
            for m in [rec, check] {
                assert_eq!(u.x(imp_pthread_mutex_unlock, &[m]) as i32, EPERM);
            }
        });
        for m in [plain, rec, rec, check, made] {
            assert_eq!(t.x(imp_pthread_mutex_unlock, &[m]), 0);
        }
        assert_eq!(t.x(imp_pthread_mutex_unlock, &[rec]) as i32, EPERM);
        assert_eq!(t.x(imp_pthread_mutex_lock, &[mutex(5)]) as i32, EINVAL);

        let rw = mem::<7>();
        assert_eq!(t.x(imp_pthread_rwlock_unlock, &[rw]) as i32, EPERM);
        assert_eq!(t.x(imp_pthread_rwlock_rdlock, &[rw]), 0);
        assert_eq!(t.x(imp_pthread_rwlock_tryrdlock, &[rw]), 0);
        assert_eq!(t.x(imp_pthread_rwlock_trywrlock, &[rw]) as i32, EBUSY);
        (0..2).for_each(|_| assert_eq!(t.x(imp_pthread_rwlock_unlock, &[rw]), 0));
        assert_eq!(t.x(imp_pthread_rwlock_wrlock, &[rw]), 0);
        assert_eq!(t.x(imp_pthread_rwlock_wrlock, &[rw]) as i32, EDEADLK);
        assert_eq!(t.x(imp_pthread_rwlock_rdlock, &[rw]) as i32, EDEADLK);
        assert_eq!(t.x(imp_pthread_rwlock_tryrdlock, &[rw]) as i32, EBUSY);
        assert_eq!(t.x(imp_pthread_rwlock_unlock, &[rw]), 0);
        assert_eq!(rd::<[u32; 7]>(rw), [0; 7]);
    }

    #[test]
    fn idle_notifications() {
        let (cv, m) = (mem::<6>(), mutex(2));
        let mut t = T::new();
        let c = obj::<Condition>(cv);
        c.seq.store(u32::MAX - 1, Relaxed);
        assert_eq!(t.x(imp_pthread_cond_wait, &[cv, m]) as i32, EPERM);
        assert_eq!(c.waiters.load(Relaxed), 0);
        for _ in 0..1024 {
            assert_eq!(t.x(imp_pthread_cond_signal, &[cv]), 0);
            assert_eq!(t.x(imp_pthread_cond_broadcast, &[cv]), 0);
        }
        assert_eq!(c.seq.load(Relaxed), 2046);
    }

    #[test]
    fn waits_time_out() {
        let mut t = T::new();
        let (m, cv, sem, word) = (mutex(0), mem::<6>(), mem::<4>(), mem::<1>());
        assert_eq!(t.x(imp_pthread_mutex_lock, &[m]), 0);
        assert_eq!(
            t.x(imp_pthread_cond_timedwait, &[cv, m, ts(0, 0)]) as i32,
            ETIMEDOUT
        );
        assert_eq!(
            t.x(imp_pthread_cond_timedwait, &[cv, m, ts(-1, 0)]) as i32,
            ETIMEDOUT
        );
        assert_eq!(
            t.x(imp_pthread_cond_timedwait, &[cv, m, ts(0, -1)]) as i32,
            EINVAL
        );
        assert_eq!(
            t.x(imp_pthread_cond_clockwait, &[cv, m, 2, soon(1, 1)]) as i32,
            EINVAL
        );
        let start = Instant::now();
        assert_eq!(
            t.x(imp_pthread_cond_clockwait, &[cv, m, 1, soon(1, 20)]) as i32,
            ETIMEDOUT
        );
        assert_eq!(
            t.x(imp_pthread_cond_timedwait, &[cv, m, soon(0, 20)]) as i32,
            ETIMEDOUT
        );
        assert!(start.elapsed() >= Duration::from_millis(40));
        assert_eq!(obj::<Condition>(cv).waiters.load(Relaxed), 0);
        assert_eq!(t.x(imp_pthread_mutex_trylock, &[m]) as i32, EBUSY);
        assert_eq!(t.x(imp_pthread_mutex_unlock, &[m]), 0);

        let fails = |t: &mut T, f: Imp, x: &[u64], e: i32| {
            assert_eq!(t.x(f, x) as i64, -1);
            assert_eq!(t.errno(), e);
        };
        fails(&mut t, imp_sem_trywait, &[sem], EAGAIN);
        fails(&mut t, imp_sem_timedwait, &[sem, soon(0, 5)], ETIMEDOUT);
        fails(&mut t, imp_sem_init, &[sem, 0, 1 << 31], EINVAL);
        assert_eq!(t.x(imp_sem_init, &[sem, 0, SEM_VALUE_MAX.into()]), 0);
        fails(&mut t, imp_sem_post, &[sem], EOVERFLOW);
        assert_eq!(t.x(imp_sem_timedwait, &[sem, ts(0, 0)]), 0);

        wr(word, 5u32);
        let fx = |op: u64, v: u64, ts: u64| [98, word, op, v, ts, 0, !0];
        fails(&mut t, imp_syscall, &fx(128, 4, 0), EAGAIN);
        fails(
            &mut t,
            imp_syscall,
            &fx(128, 5, ts(0, 1_000_000)),
            ETIMEDOUT,
        );
        fails(&mut t, imp_syscall, &fx(9, 5, soon(1, 1)), ETIMEDOUT);
        fails(&mut t, imp_syscall, &fx(9 | 256, 5, soon(0, 1)), ETIMEDOUT);
        fails(&mut t, imp_syscall, &fx(3, 0, 0), ENOSYS);
        assert_eq!(t.x(imp_syscall, &fx(129, 1, 0)), 0);
        fails(&mut t, imp_nanosleep, &[ts(0, 1_000_000_000), 0], EINVAL);
        fails(&mut t, imp_nanosleep, &[ts(-1, 0), 0], EINVAL);
        assert_eq!(t.x(imp_nanosleep, &[ts(0, 1_000_000), 0]), 0);
        assert_eq!(t.x(imp_usleep, &[1000]), 0);
    }

    static RUNS: AtomicU32 = AtomicU32::new(0);
    static KEY: AtomicU32 = AtomicU32::new(0);

    extern "C" fn init(_: &mut Ctx) {
        thread::sleep(Duration::from_millis(10));
        RUNS.fetch_add(1, SeqCst);
    }

    // Stores its value again until it reaches 3, so glibc's rounds call it three times per thread.
    extern "C" fn dtor(c: &mut Ctx) {
        RUNS.fetch_add(1, SeqCst);
        if c.x[0] < 3 {
            c.x[1] = c.x[0] + 1;
            c.x[0] = KEY.load(SeqCst).into();
            imp_pthread_setspecific(c);
        }
    }

    #[test]
    fn once_and_keys() {
        let once = mem::<1>();
        threads(6, |t, _| {
            assert_eq!(t.x(imp_pthread_once, &[once, addr(init as *const ())]), 0)
        });
        assert_eq!((RUNS.swap(0, SeqCst), rd::<u32>(once)), (1, 2));

        let (mut t, k) = (T::new(), mem::<1>());
        assert_eq!(
            t.x(imp_pthread_key_create, &[k, addr(dtor as *const ())]),
            0
        );
        let key = rd::<u32>(k);
        KEY.store(key, SeqCst);
        let key = u64::from(key);
        threads(4, |t, _| {
            assert_eq!(t.x(imp_pthread_getspecific, &[key]), 0);
            assert_eq!(t.x(imp_pthread_setspecific, &[key, 1]), 0);
            assert_eq!(t.x(imp_pthread_getspecific, &[key]), 1);
            thread_exit(&mut t.c);
            assert_eq!(t.x(imp_pthread_getspecific, &[key]), 0);
        });
        assert_eq!(RUNS.load(SeqCst), 12);
        assert_eq!(t.x(imp_pthread_setspecific, &[key, 9]), 0);
        assert_eq!(t.x(imp_pthread_key_delete, &[key]), 0);
        assert_eq!(t.x(imp_pthread_key_delete, &[key]) as i32, EINVAL);
        assert_eq!(t.x(imp_pthread_getspecific, &[key]), 0);
        assert_eq!(t.x(imp_pthread_setspecific, &[key, 1]) as i32, EINVAL);
        assert_eq!(t.x(imp_pthread_key_create, &[k, 0]), 0);
        assert_eq!(u64::from(rd::<u32>(k)), key);
        assert_eq!(t.x(imp_pthread_getspecific, &[key]), 0);
        assert_eq!(
            t.x(imp_pthread_setspecific, &[KEYS_MAX as u64, 1]) as i32,
            EINVAL
        );
    }

    #[test]
    fn scheduling() {
        let mut t = T::new();
        let (policy, prio) = (mem::<1>(), mem::<1>());
        assert_eq!(t.x(imp_pthread_getschedparam, &[0, policy, prio]), 0);
        assert_eq!((rd::<u64>(policy), rd::<u64>(prio)), (0, 0));
        assert_eq!(t.x(imp_sched_setscheduler, &[0, 0, prio]), 0);
        assert_eq!(t.x(imp_sched_setscheduler, &[0, 1, prio]) as i32, -1);
        assert_eq!(t.errno(), EINVAL);
        wr(prio, 10i32);
        assert_eq!(
            t.x(imp_sched_setscheduler, &[0, 2 | 0x4000_0000, prio]) as i32,
            -1
        );
        assert_eq!(t.errno(), EPERM);
        assert_eq!(t.x(imp_setpriority, &[0, 0, 19]), 0);
        assert_eq!(t.x(imp_setpriority, &[0, 0, -5i64 as u64]) as i32, -1);
        assert_eq!(t.errno(), EACCES);
        assert_eq!(
            t.x(imp_pthread_setname_np, &[0, p(&cs("fifteen-chars!!"))]),
            0
        );
        assert_eq!(
            t.x(imp_pthread_setname_np, &[0, p(&cs("sixteen-chars!!!"))]) as i32,
            ERANGE
        );
        assert_eq!(t.x(imp_pthread_setcanceltype, &[2, 0]) as i32, EINVAL);
        assert_eq!(t.x(imp_pthread_equal, &[3, 3]), 1);
        assert_eq!(t.x(imp_syscall, &[178]) as i32, tid());
        let b = mem::<8>();
        assert_eq!(t.x(imp_syscall, &[278, b, 64, 0]), 64);
        assert_ne!(rd::<[u64; 8]>(b), [0; 8]);
    }
}
