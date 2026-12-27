#![no_std]
#![cfg_attr(target_arch = "wasm64", feature(simd_wasm64))]
extern crate alloc;
#[cfg(not(target_family = "wasm"))]
extern crate std;

#[cfg(target_family = "wasm")]
mod bitmaps;
#[cfg(any(test, target_family = "wasm"))]
mod config;
mod fmt;
#[cfg(target_family = "wasm")]
mod fork;
mod fs;
#[cfg(target_family = "wasm")]
mod game;
#[cfg(any(test, target_family = "wasm"))]
mod geometry;
#[cfg(target_family = "wasm")]
mod gl;
mod locale;
mod math;
#[cfg(target_family = "wasm")]
mod net;
mod num;
#[cfg(target_family = "wasm")]
mod pcm;
mod proof;
#[cfg(any(test, target_arch = "wasm64"))]
mod references;
#[cfg(any(test, target_family = "wasm"))]
mod samples;
#[cfg(target_family = "wasm")]
mod sdl;
#[cfg(target_family = "wasm")]
mod start;
mod string;
pub mod sync;
mod time;
#[cfg(target_family = "wasm")]
mod ui;

use proof::blocks;
#[cfg(any(test, target_family = "wasm"))]
use proof::slots;
#[cfg(target_family = "wasm")]
use proof::sound;

use core::alloc::{GlobalAlloc, Layout};
#[cfg(target_arch = "wasm32")]
use core::arch::wasm32 as wasm;
#[cfg(target_arch = "wasm64")]
use core::arch::wasm64 as wasm;
use core::cell::UnsafeCell;
use core::mem::{offset_of, size_of};
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

#[cfg(target_family = "wasm")]
pub(crate) fn memory_pages() -> usize {
    wasm::memory_size(0)
}

// The dispatcher borrows the low byte of the address.
#[repr(C, align(256))]
pub struct Ctx {
    pub x: [u64; 31],
    pub sp: u64,
    pub nzcv: u64,
    pub tpidr: u64,
    pub v: [u128; 32],
    pub fpcr: u32,
    pub fpsr: u32,
}
const _: () = {
    assert!(offset_of!(Ctx, v) == 272);
    assert!(align_of::<Ctx>() == 256 && size_of::<Ctx>() == 1024);
};

// right below the guest's thread pointer, as glibc's struct pthread
#[repr(C)]
pub struct Thread {
    pub errno: i32,
    pub log_batch: i32,
    pub locale: u64,
    pub buf: [u8; 32],
    pub dtors: u64,
}

pub fn thread(c: &Ctx) -> *mut Thread {
    (c.tpidr - size_of::<Thread>() as u64) as usize as *mut Thread
}

pub static EXE: AtomicU64 = AtomicU64::new(0);

pub fn exe() -> u64 {
    EXE.load(Ordering::Relaxed)
}

pub fn set_errno(c: &Ctx, e: i32) {
    unsafe { (*thread(c)).errno = e }
}

pub fn or<T>(c: &Ctx, r: Result<T, i32>, fail: T) -> T {
    r.unwrap_or_else(|e| {
        set_errno(c, e);
        fail
    })
}

pub fn status(c: &Ctx, r: Result<(), i32>) -> i32 {
    or(c, r.map(|()| 0), -1)
}

fn allocated(c: &Ctx, p: u64) -> u64 {
    or(c, if p == 0 { Err(ENOMEM) } else { Ok(p) }, 0)
}

pub fn code(r: Result<(), i32>) -> i32 {
    r.err().unwrap_or(0)
}

pub const EPERM: i32 = 1;
pub const ENOENT: i32 = 2;
pub const ESRCH: i32 = 3;
pub const EINTR: i32 = 4;
pub const EIO: i32 = 5;
pub const E2BIG: i32 = 7;
pub const EBADF: i32 = 9;
pub const ECHILD: i32 = 10;
pub const EAGAIN: i32 = 11;
pub const ENOMEM: i32 = 12;
pub const EACCES: i32 = 13;
pub const EBUSY: i32 = 16;
pub const EEXIST: i32 = 17;
pub const EINVAL: i32 = 22;
pub const ERANGE: i32 = 34;
pub const EDEADLK: i32 = 35;
pub const ENOSYS: i32 = 38;
pub const EOVERFLOW: i32 = 75;
pub const EILSEQ: i32 = 84;
pub const EOPNOTSUPP: i32 = 95;
pub const ETIMEDOUT: i32 = 110;

// Emscripten's errno for each Linux one, 0 where it has none
const HOST_ERRNO: [u8; 134] = [
    0, 63, 44, 71, 27, 29, 60, 1, 45, 8, 12, 6, 48, 2, 21, 105, 10, 20, 75, 43, 54, 31, 28, 41, 33,
    59, 74, 22, 51, 70, 69, 34, 64, 18, 68, 16, 37, 46, 52, 55, 32, 0, 49, 24, 106, 156, 107, 108,
    109, 110, 111, 112, 113, 114, 115, 104, 103, 102, 0, 101, 100, 116, 117, 118, 119, 120, 121,
    47, 122, 123, 124, 65, 36, 125, 9, 61, 126, 127, 128, 129, 130, 131, 132, 133, 25, 134, 135,
    136, 57, 17, 35, 67, 50, 66, 137, 138, 139, 5, 3, 4, 38, 40, 39, 13, 15, 42, 30, 53, 140, 141,
    73, 14, 142, 23, 7, 26, 72, 143, 144, 145, 146, 147, 19, 148, 149, 11, 150, 151, 152, 153, 62,
    56, 154, 155,
];
const HOST_ENOTSUP: i32 = 58;

// Linux has one value for ENOTSUP and EOPNOTSUPP, Emscripten two
pub fn errno_to_guest(e: i32) -> i32 {
    match e {
        0 => 0,
        HOST_ENOTSUP => 95,
        _ => HOST_ERRNO
            .iter()
            .position(|&h| i32::from(h) == e)
            .map_or(EIO, |g| g as i32),
    }
}

pub fn rd<T: Copy>(a: u64) -> T {
    unsafe { (a as usize as *const T).read_unaligned() }
}

pub fn wr<T>(a: u64, v: T) {
    unsafe { (a as usize as *mut T).write_unaligned(v) }
}

pub fn slice<'a, T>(a: u64, n: usize) -> &'a [T] {
    match n {
        0 => &[],
        _ => unsafe { core::slice::from_raw_parts(a as usize as *const T, n) },
    }
}

pub fn slice_mut<'a, T>(a: u64, n: usize) -> &'a mut [T] {
    match n {
        0 => &mut [],
        _ => unsafe { core::slice::from_raw_parts_mut(a as usize as *mut T, n) },
    }
}

pub fn addr<T>(p: *const T) -> u64 {
    p as usize as u64
}

pub fn nlen<T: Copy + Default + PartialEq>(a: u64, max: usize) -> usize {
    (0..max)
        .find(|&i| rd::<T>(a + (i * size_of::<T>()) as u64) == T::default())
        .unwrap_or(max)
}

pub fn len<T: Copy + Default + PartialEq>(a: u64) -> usize {
    nlen::<T>(a, usize::MAX)
}

pub fn cstr<'a>(a: u64) -> &'a [u8] {
    slice(a, len::<u8>(a))
}

pub fn wstr<'a>(a: u64) -> &'a [u32] {
    slice(a, len::<u32>(a))
}

pub fn put_str(a: u64, s: &[u8]) {
    slice_mut(a, s.len()).copy_from_slice(s);
    wr(a + s.len() as u64, 0u8);
}

#[repr(C, align(8))]
pub struct GPtr<T> {
    p: *const T,
    #[cfg(target_pointer_width = "32")]
    hi: u32,
}
unsafe impl<T> Sync for GPtr<T> {}

impl<T> GPtr<T> {
    pub const fn new(p: *const T) -> Self {
        GPtr {
            p,
            #[cfg(target_pointer_width = "32")]
            hi: 0,
        }
    }
}

pub struct Lock<T> {
    busy: AtomicBool,
    v: UnsafeCell<T>,
}
unsafe impl<T: Send> Sync for Lock<T> {}

impl<T> Lock<T> {
    pub const fn new(v: T) -> Self {
        Lock {
            busy: AtomicBool::new(false),
            v: UnsafeCell::new(v),
        }
    }

    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        while self
            .busy
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        let r = f(unsafe { &mut *self.v.get() });
        self.release();
        r
    }

    // Also opens a forked child's copy of a lock held during the fork.
    pub(crate) fn release(&self) {
        self.busy.store(false, Ordering::Release);
    }
}

#[derive(Clone, Copy)]
pub struct F128(pub u128);

#[derive(Default)]
pub struct Pos {
    g: usize,
    v: usize,
    s: u64,
}

// AAPCS64: eight registers per class, then stack slots of 8 bytes, 16 for a 128-bit value
impl Pos {
    fn int(&mut self, c: &Ctx) -> u64 {
        self.g += 1;
        match self.g {
            ..=8 => c.x[self.g - 1],
            _ => rd(self.stack(c, 8)),
        }
    }

    fn vec(&mut self, c: &Ctx, size: u64) -> u128 {
        self.v += 1;
        match (self.v, size) {
            (..=8, _) => c.v[self.v - 1],
            (_, 4) => rd::<u32>(self.stack(c, 8)).into(),
            (_, 8) => rd::<u64>(self.stack(c, 8)).into(),
            _ => rd(self.stack(c, 16)),
        }
    }

    fn stack(&mut self, c: &Ctx, size: u64) -> u64 {
        self.s = self.s.next_multiple_of(size) + size;
        c.sp + self.s - size
    }
}

pub trait Arg {
    fn get(c: &Ctx, p: &mut Pos) -> Self;
}

pub trait Ret {
    fn put(self, c: &mut Ctx);
}

macro_rules! int_abi {
    ($($t:ty),*) => {$(
        impl Arg for $t {
            fn get(c: &Ctx, p: &mut Pos) -> Self {
                p.int(c) as $t
            }
        }
        impl Ret for $t {
            fn put(self, c: &mut Ctx) {
                c.x[0] = self as i64 as u64;
            }
        }
    )*};
}
int_abi!(u64, i64, u32, i32, u16, i16, u8);

impl Arg for bool {
    fn get(c: &Ctx, p: &mut Pos) -> Self {
        u8::get(c, p) != 0
    }
}

impl Ret for bool {
    fn put(self, c: &mut Ctx) {
        c.x[0] = self.into();
    }
}

// Saturates, so that an oversized request fails instead of wrapping on wasm32.
impl Arg for usize {
    fn get(c: &Ctx, p: &mut Pos) -> Self {
        usize::try_from(p.int(c)).unwrap_or(usize::MAX)
    }
}

impl Ret for usize {
    fn put(self, c: &mut Ctx) {
        c.x[0] = self as u64;
    }
}

impl Arg for isize {
    fn get(c: &Ctx, p: &mut Pos) -> Self {
        isize::try_from(p.int(c) as i64).unwrap_or(isize::MAX)
    }
}

impl<T> Arg for *mut T {
    fn get(c: &Ctx, p: &mut Pos) -> Self {
        p.int(c) as usize as *mut T
    }
}

impl<T> Ret for *mut T {
    fn put(self, c: &mut Ctx) {
        c.x[0] = addr(self);
    }
}

macro_rules! fp_abi {
    ($($t:ty: $bits:ty),*) => {$(
        impl Arg for $t {
            fn get(c: &Ctx, p: &mut Pos) -> Self {
                <$t>::from_bits(p.vec(c, size_of::<$t>() as u64) as $bits)
            }
        }
        impl Ret for $t {
            fn put(self, c: &mut Ctx) {
                c.v[0] = self.to_bits() as u128;
            }
        }
    )*};
}
fp_abi!(f32: u32, f64: u64);

impl Arg for F128 {
    fn get(c: &Ctx, p: &mut Pos) -> Self {
        F128(p.vec(c, 16))
    }
}

impl Ret for F128 {
    fn put(self, c: &mut Ctx) {
        c.v[0] = self.0;
    }
}

impl Ret for () {
    fn put(self, _: &mut Ctx) {}
}

// A body without `[c]` gets no Ctx, because callbacks it reaches use the same one.
macro_rules! imports {
    ($($(#[export_name = $export:expr])? fn $name:ident $(| $alias:ident)* $([$c:ident])? ($($a:ident: $t:ty),* $(,)?) $(-> $r:ty)? $body:block)*) => {$(
        #[unsafe(export_name = $crate::first!($($export,)? stringify!($name)))]
        #[allow(non_snake_case, clippy::not_unsafe_ptr_arg_deref)]
        pub extern "C" fn $name(ctx: *mut $crate::Ctx) {
            #[allow(clippy::too_many_arguments)]
            fn body($($c: &mut $crate::Ctx,)? $($a: $t),*) $(-> $r)? $body
            let (ret, $($a,)*) = {
                let c = unsafe { &*ctx };
                let _p = &mut $crate::Pos::default();
                (c.x[30], $(<$t as $crate::Arg>::get(c, _p),)*)
            };
            let r = body($($crate::first!(unsafe { &mut *ctx }, $c),)? $($a),*);
            // x30 changed: guest code left by longjmp or exception, and x0 is its.
            if unsafe { (*ctx).x[30] } == ret {
                $crate::Ret::put(r, unsafe { &mut *ctx });
            }
        }
        $(
            #[unsafe(no_mangle)]
            #[allow(non_snake_case)]
            pub extern "C" fn $alias(ctx: *mut $crate::Ctx) {
                $name(ctx)
            }
        )*
    )*};
}

macro_rules! first {
    ($e:expr $(, $_:expr)?) => {
        $e
    };
}
pub(crate) use first;
pub(crate) use imports;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct VaList {
    stack: u64,
    gr_top: u64,
    vr_top: u64,
    gr_offs: i32,
    vr_offs: i32,
}

impl VaList {
    pub fn new(c: &Ctx, g: usize, v: usize) -> Self {
        VaList {
            stack: c.sp,
            gr_top: addr(&c.x[8]),
            vr_top: addr(&c.v[8]),
            gr_offs: (g as i32 - 8) * 8,
            vr_offs: (v as i32 - 8) * 16,
        }
    }

    fn stack(&mut self, size: u64) -> u64 {
        let a = (self.stack + size - 1) & !(size - 1);
        self.stack = a + size;
        a
    }

    pub fn int(&mut self) -> u64 {
        match self.gr_offs {
            ..0 => {
                self.gr_offs += 8;
                rd(self.gr_top.wrapping_add_signed(self.gr_offs as i64 - 8))
            }
            _ => rd(self.stack(8)),
        }
    }

    pub fn f64(&mut self) -> f64 {
        f64::from_bits(match self.vr_offs {
            ..0 => self.vr(),
            _ => rd(self.stack(8)),
        } as u64)
    }

    pub fn f128(&mut self) -> u128 {
        match self.vr_offs {
            ..0 => self.vr(),
            _ => rd(self.stack(16)),
        }
    }

    fn vr(&mut self) -> u128 {
        self.vr_offs += 16;
        rd(self.vr_top.wrapping_add_signed(self.vr_offs as i64 - 16))
    }
}

mod libc {
    #[cfg(target_family = "wasm")]
    use core::ffi::c_char;
    use core::ffi::c_void;

    #[repr(C)]
    pub struct Timespec {
        pub sec: i64,
        pub nsec: isize,
    }

    unsafe extern "C" {
        pub fn write(fd: i32, buf: *const c_void, len: usize) -> isize;
        pub fn clock_gettime(id: i32, ts: *mut Timespec) -> i32;
        #[cfg(target_family = "wasm")]
        pub fn emscripten_date_now() -> f64;
        pub fn nanosleep(req: *const Timespec, rem: *mut Timespec) -> i32;
        pub fn getentropy(buf: *mut c_void, len: usize) -> i32;
        #[cfg(target_family = "wasm")]
        pub fn getenv(name: *const c_char) -> *const c_char;
        pub fn posix_memalign(out: *mut *mut c_void, align: usize, n: usize) -> i32;
        pub fn malloc_usable_size(p: *mut c_void) -> usize;
        #[cfg(target_family = "wasm")]
        #[cfg_attr(target_arch = "wasm64", link_name = "mi_expand")]
        pub fn realloc_in_place(p: *mut c_void, n: usize) -> *mut c_void;
        pub fn free(p: *mut c_void);
        #[cfg(target_arch = "wasm64")]
        pub fn mi_collect(force: bool);
        #[cfg(not(target_arch = "wasm64"))]
        pub fn malloc_trim(pad: usize) -> i32;
        pub fn pthread_key_create(k: *mut u32, dtor: unsafe extern "C" fn(*mut c_void)) -> i32;
        pub fn pthread_key_delete(k: u32) -> i32;
        pub fn pthread_getspecific(k: u32) -> *mut c_void;
        pub fn pthread_setspecific(k: u32, v: *const c_void) -> i32;
    }
}

unsafe extern "C" {
    fn guest_call(c: &mut Ctx, pc: u64);
    fn guest_unwind();
    fn guest_try_call(c: &mut Ctx, pc: u64) -> i32;
    #[cfg(target_family = "wasm")]
    fn page_stop(message: *const u8, len: usize);
    #[cfg(target_family = "wasm")]
    fn data_spare() -> i32;
}

pub fn write(fd: i32, mut b: &[u8]) -> Result<(), i32> {
    while !b.is_empty() {
        match unsafe { libc::write(fd, b.as_ptr().cast(), b.len()) } {
            n @ 1.. => b = &b[n as usize..],
            0 => return Err(EIO),
            _ => return Err(fs::errno()),
        }
    }
    Ok(())
}

pub fn clock(id: i32) -> Result<i64, i32> {
    let id = match id {
        5 => 0,
        4 | 6 | 7 => 1,
        id => id,
    };
    // without clock_gettime's BigInt: the game reads this clock around each entity type
    #[cfg(target_family = "wasm")]
    if id == 0 && CLOCK.on() {
        return Ok((unsafe { libc::emscripten_date_now() } * 1e6) as i64);
    }
    let mut ts = libc::Timespec { sec: 0, nsec: 0 };
    match unsafe { libc::clock_gettime(id, &mut ts) } {
        0 => Ok(ts.sec * 1_000_000_000 + ts.nsec as i64),
        _ => Err(EINVAL),
    }
}

pub fn entropy(b: &mut [u8]) {
    for c in b.chunks_mut(256) {
        assert_eq!(
            unsafe { libc::getentropy(c.as_mut_ptr().cast(), c.len()) },
            0
        );
    }
}

// guest_find reserves the top 4 GiB for wasm table indices.
const CALLBACK_TAG: u64 = 0xffff_ffff_0000_0000;

pub fn is_guest_fn(address: u64) -> bool {
    address & CALLBACK_TAG == CALLBACK_TAG
}

pub fn guest_fn(f: extern "C" fn(*mut Ctx)) -> u64 {
    CALLBACK_TAG | f as usize as u64
}

pub type Real = extern "C" fn(*mut Ctx);

// set by the translator's dispatch.c before main
#[repr(C)]
pub struct Sym(AtomicU64, &'static str);

impl Sym {
    pub const fn new(name: &'static str) -> Self {
        Sym(AtomicU64::new(0), name)
    }

    pub fn get(&self) -> u64 {
        self.find()
            .unwrap_or_else(|| fatal(format_args!("the game has no symbol {}", self.1)))
    }

    pub fn find(&self) -> Option<u64> {
        match self.0.load(Ordering::Relaxed) {
            0 => None,
            a => Some(a),
        }
    }

    pub fn name(&self) -> &'static str {
        self.1
    }
}

// Whether the translation leaves out an optimization of this name: dispatch.c sets it before any other constructor.
#[repr(transparent)]
pub struct Switch(pub AtomicU32);

impl Switch {
    pub fn on(&self) -> bool {
        self.0.load(Ordering::Relaxed) == 0
    }
}

macro_rules! switches {
    ($($vis:vis $name:ident = $optimization:literal),* $(,)?) => {$(
        #[unsafe(export_name = concat!("off_", $optimization))]
        $vis static $name: $crate::Switch = $crate::Switch($crate::AtomicU32::new(0));
    )*};
}
pub(crate) use switches;

#[cfg(target_family = "wasm")]
switches! {
    CLOCK = "clock-read-directly",
    IN_PLACE = "blocks-grown-in-place",
}

#[cfg(target_family = "wasm")]
macro_rules! syms {
    ($($vis:vis $name:ident = $symbol:literal),* $(,)?) => {$(
        #[unsafe(export_name = concat!("sym_", $symbol))]
        $vis static $name: $crate::Sym = $crate::Sym::new($symbol);
    )*};
}
#[cfg(target_family = "wasm")]
pub(crate) use syms;

#[cfg(target_family = "wasm")]
syms! { pub GLOBAL_CONTEXT = "global" }

// None after a longjmp or exception: return at once, or use catch_call and rethrow for cleanup.
pub fn try_call(c: &mut Ctx, pc: u64, args: &[u64]) -> Option<u64> {
    let ret = c.x[30];
    let r = call(c, pc, args);
    (c.x[30] == ret).then_some(r)
}

pub fn catch_call(c: &mut Ctx, pc: u64, args: &[u64]) -> Option<u64> {
    c.x[..args.len()].copy_from_slice(args);
    (unsafe { guest_try_call(c, pc) } != 0).then(|| c.x[0])
}

pub fn rethrow() {
    unsafe { guest_unwind() }
}

pub fn call(c: &mut Ctx, pc: u64, args: &[u64]) -> u64 {
    c.x[..args.len()].copy_from_slice(args);
    unsafe { guest_call(c, pc) };
    c.x[0]
}

// glibc on AArch64 aligns to 16, Emscripten to 8.
const ALIGN: usize = 16;

fn memalign(align: usize, n: usize) -> *mut u8 {
    let mut p = core::ptr::null_mut();
    match unsafe { libc::posix_memalign(&mut p, align, n) } {
        0 => p.cast(),
        #[cfg(target_family = "wasm")]
        _ if unsafe { data_spare() } != 0 => memalign(align, n),
        _ => {
            #[cfg(target_family = "wasm")]
            start::short(n);
            core::ptr::null_mut()
        }
    }
}

pub fn malloc(n: usize) -> u64 {
    addr(memalign(ALIGN, n))
}

pub fn free(p: u64) {
    unsafe { libc::free(p as usize as *mut _) }
}

pub fn realloc(p: u64, n: usize) -> u64 {
    if p == 0 {
        return malloc(n);
    }
    if n == 0 {
        free(p);
        return 0;
    }
    let old = p as usize as *mut _;
    // realloc could free the block and return a misaligned one.
    #[cfg(target_family = "wasm")]
    if IN_PLACE.on()
        && p.is_multiple_of(ALIGN as u64)
        && !unsafe { libc::realloc_in_place(old, n) }.is_null()
    {
        return p;
    }
    let usable = unsafe { libc::malloc_usable_size(old) };
    #[cfg(not(target_family = "wasm"))]
    if p.is_multiple_of(ALIGN as u64) && n <= usable {
        return p;
    }
    let q = malloc(n);
    if q != 0 {
        unsafe {
            core::ptr::copy_nonoverlapping(old.cast::<u8>(), q as usize as *mut u8, usable.min(n))
        };
        free(p);
    }
    q
}

#[cfg(target_family = "wasm")]
fn variable(name: &core::ffi::CStr) -> Option<&'static [u8]> {
    let v = unsafe { libc::getenv(name.as_ptr()) };
    (!v.is_null()).then(|| cstr(addr(v)))
}

struct Heap;

unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        memalign(l.align().max(8), l.size())
    }

    unsafe fn dealloc(&self, p: *mut u8, _: Layout) {
        unsafe { libc::free(p.cast()) }
    }
}

#[global_allocator]
static GLOBAL: Heap = Heap;

#[unsafe(export_name = "imp_environ")]
pub static ENVIRON: AtomicU64 = AtomicU64::new(0);
static ENV_OWNED: Lock<u64> = Lock::new(0);

fn env_entries<'a>() -> &'a [u64] {
    match ENVIRON.load(Ordering::Acquire) {
        0 => &[],
        env => slice(env, len::<u64>(env)),
    }
}

fn env_find(name: &[u8]) -> Option<(usize, u64)> {
    env_entries().iter().copied().enumerate().find(|&(_, e)| {
        let s = cstr(e);
        s.len() > name.len() && s.starts_with(name) && s[name.len()] == b'='
    })
}

fn getenv(name: u64) -> u64 {
    let name = cstr(name);
    env_find(name).map_or(0, |(_, e)| e + name.len() as u64 + 1)
}

fn env_valid(name: &[u8]) -> Result<(), i32> {
    match name.is_empty() || name.contains(&b'=') {
        true => Err(EINVAL),
        false => Ok(()),
    }
}

// glibc never frees entry strings either.
fn env_set(name: &[u8], entry: Option<u64>) -> Result<(), i32> {
    ENV_OWNED.with(|owned| {
        let mut v = env_entries().to_vec();
        match (env_find(name), entry) {
            (Some((i, _)), Some(e)) => v[i] = e,
            (Some((i, _)), None) => {
                v.remove(i);
            }
            (None, Some(e)) => v.push(e),
            (None, None) => return Ok(()),
        }
        v.push(0);
        let new = malloc(v.len() * 8);
        if new == 0 {
            return Err(ENOMEM);
        }
        slice_mut(new, v.len()).copy_from_slice(&v);
        ENVIRON.store(new, Ordering::Release);
        free(core::mem::replace(owned, new));
        Ok(())
    })
}

#[cfg(target_family = "wasm")]
unsafe extern "C" {
    static border_on: u32;
    fn border_freed(p: u64) -> i32;
}

imports! {
    fn imp_malloc[c](n: usize) -> u64 {
        allocated(c, malloc(n))
    }

    fn imp_calloc[c](n: usize, size: usize) -> u64 {
        let t = n.saturating_mul(size);
        let p = allocated(c, malloc(t));
        if p != 0 {
            slice_mut::<u8>(p, t).fill(0);
        }
        p
    }

    fn imp_realloc[c](p: u64, n: usize) -> u64 {
        match realloc(p, n) {
            0 if p != 0 && n == 0 => 0,
            q => allocated(c, q),
        }
    }

    fn imp_free(p: u64) {
        #[cfg(target_family = "wasm")]
        // what a helper beside the tick thread may still read is freed later (crates/recomp/src/beside.h)
        if unsafe { (&raw const border_on).read_volatile() != 0 && border_freed(p) != 0 } {
            return;
        }
        #[cfg(any(test, target_family = "wasm"))]
        if samples::release(p) {
            return;
        }
        #[cfg(target_family = "wasm")]
        bitmaps::freed(p);
        free(p)
    }

    fn imp_posix_memalign(out: u64, align: usize, n: usize) -> i32 {
        if !align.is_power_of_two() || !align.is_multiple_of(8) {
            return EINVAL;
        }
        match addr(memalign(align.max(ALIGN), n)) {
            0 => ENOMEM,
            p => {
                wr(out, p);
                0
            }
        }
    }

    fn imp_malloc_trim(pad: usize) -> i32 {
        #[cfg(target_arch = "wasm64")]
        {
            // Wasm memory cannot shrink.
            unsafe { libc::mi_collect(pad == 0) };
            0
        }
        #[cfg(not(target_arch = "wasm64"))]
        unsafe { libc::malloc_trim(pad) }
    }

    fn imp___errno_location[c]() -> u64 {
        addr(thread(c))
    }

    fn imp_getenv | imp_secure_getenv(name: u64) -> u64 {
        getenv(name)
    }

    fn imp_setenv[c](name: u64, value: u64, overwrite: i32) -> i32 {
        let n = cstr(name);
        let r = env_valid(n).and_then(|()| match (overwrite, env_find(n)) {
            (0, Some(_)) => Ok(()),
            _ => {
                let v = cstr(value);
                match malloc(n.len() + v.len() + 2) {
                    0 => Err(ENOMEM),
                    e => {
                        slice_mut(e, n.len()).copy_from_slice(n);
                        wr(e + n.len() as u64, b'=');
                        put_str(e + n.len() as u64 + 1, v);
                        env_set(n, Some(e))
                    }
                }
            }
        });
        status(c, r)
    }

    fn imp_unsetenv[c](name: u64) -> i32 {
        let n = cstr(name);
        status(c, env_valid(n).and_then(|()| env_set(n, None)))
    }
}

pub fn fatal(args: core::fmt::Arguments) -> ! {
    // on the stack: memory may have run out
    struct Message([u8; 256], usize);
    impl core::fmt::Write for Message {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            let rest = &mut self.0[self.1..];
            let n = s.len().min(rest.len());
            rest[..n].copy_from_slice(&s.as_bytes()[..n]);
            self.1 += n;
            write(2, s.as_bytes()).map_err(|_| core::fmt::Error)
        }
    }
    let mut message = Message([0; 256], 0);
    let _ = core::fmt::Write::write_fmt(&mut message, args);
    let _ = write(2, b"\n");
    #[cfg(target_family = "wasm")]
    {
        if fork::child() {
            fork::exit(134);
        }
        // A trap in a worker leaves the page standing without a word.
        unsafe { page_stop(message.0.as_ptr(), message.1) };
        wasm::unreachable();
    }
    #[cfg(not(target_family = "wasm"))]
    std::process::abort()
}

#[unsafe(no_mangle)]
pub extern "C" fn guest_trap(c: Option<&Ctx>, a: u64) -> ! {
    match c {
        Some(c) => fatal(format_args!("trap at {a:#x}, x30 {:#x}", c.x[30])),
        None => fatal(format_args!("trap at {a:#x}")),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn guest_missing(_: &Ctx, name: *const u8) -> ! {
    fatal(format_args!(
        "missing import {}",
        core::str::from_utf8(cstr(addr(name))).unwrap_or("?")
    ))
}

#[cfg(all(target_family = "wasm", not(test)))]
#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    fatal(format_args!("{info}"))
}

#[cfg(test)]
mod test;

#[test]
fn realloc_preserves_alignment_and_failure_keeps_the_original() {
    let mut t = test::T::new();
    let p = t.x(imp_realloc, &[0, 73]);
    assert_ne!(p, 0);
    assert_eq!(p % 16, 0);
    slice_mut::<u8>(p, 73).fill(0xa5);
    assert_eq!(t.x(imp_realloc, &[p, u64::MAX]), 0);
    assert_eq!(t.errno(), ENOMEM);
    assert_eq!(slice::<u8>(p, 73), &[0xa5; 73]);
    let q = t.x(imp_realloc, &[p, 65537]);
    assert_ne!(q, 0);
    assert_eq!(q % 16, 0);
    assert_eq!(slice::<u8>(q, 73), &[0xa5; 73]);
    assert_eq!(t.x(imp_realloc, &[q, 1]), q);
    set_errno(&t.c, 0);
    assert_eq!(t.x(imp_realloc, &[q, 0]), 0);
    assert_eq!(t.errno(), 0);
}

#[test]
fn high_guest_pointers_are_not_callbacks() {
    let callback = guest_fn(imp_malloc);
    assert!(is_guest_fn(callback));
    let index = callback & u64::from(u32::MAX);
    assert_eq!(index, u64::from(imp_malloc as *const () as usize as u32));
    for page in 0..=16u64 {
        assert!(!is_guest_fn(page << 32 | index));
    }
}
