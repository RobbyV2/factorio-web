use crate::*;
use std::boxed::Box;
use std::ffi::CString;
use std::string::String;
use std::vec::Vec;

// Guest functions are host functions here.
#[unsafe(no_mangle)]
extern "C" fn guest_call(c: &mut Ctx, pc: u64) {
    let f: extern "C" fn(&mut Ctx) = unsafe { core::mem::transmute(pc as usize) };
    f(c)
}

#[unsafe(no_mangle)]
extern "C" fn guest_unwind() {}

#[unsafe(no_mangle)]
extern "C" fn guest_try_call(c: &mut Ctx, pc: u64) -> i32 {
    let ret = c.x[30];
    guest_call(c, pc);
    i32::from(c.x[30] == ret)
}

pub type Imp = extern "C" fn(*mut Ctx);

pub struct T {
    pub c: Box<Ctx>,
    _thread: Box<[u64; 8]>,
    _stack: Vec<u64>,
}

impl T {
    pub fn new() -> T {
        let mut c: Box<Ctx> = Box::new(unsafe { core::mem::zeroed() });
        let thread = Box::new([0u64; 8]);
        let stack = std::vec![0u64; 8192];
        c.tpidr = addr(thread.as_ptr()) + size_of::<Thread>() as u64;
        c.sp = addr(stack.as_ptr()) + 8 * 4096;
        T {
            c,
            _thread: thread,
            _stack: stack,
        }
    }

    pub fn errno(&self) -> i32 {
        unsafe { (*thread(&self.c)).errno }
    }

    pub fn run(&mut self, f: Imp, x: &[u64], v: &[u128], stack: &[u64]) -> &Ctx {
        self.c.x[..x.len()].copy_from_slice(x);
        self.c.v[..v.len()].copy_from_slice(v);
        slice_mut(self.c.sp, stack.len()).copy_from_slice(stack);
        f(&mut *self.c);
        &self.c
    }

    pub fn x(&mut self, f: Imp, x: &[u64]) -> u64 {
        self.run(f, x, &[], &[]).x[0]
    }

    pub fn d(&mut self, f: Imp, v: &[f64]) -> f64 {
        let v: Vec<u128> = v.iter().map(|d| d.to_bits() as u128).collect();
        f64::from_bits(self.run(f, &[], &v, &[]).v[0] as u64)
    }

    pub fn f(&mut self, f: Imp, v: &[f32]) -> f32 {
        let v: Vec<u128> = v.iter().map(|d| d.to_bits() as u128).collect();
        f32::from_bits(self.run(f, &[], &v, &[]).v[0] as u32)
    }
}

pub fn cs(s: &str) -> CString {
    CString::new(s).unwrap()
}

pub fn p<T>(s: &T) -> u64
where
    T: core::ops::Deref<Target = core::ffi::CStr>,
{
    addr(s.as_ptr())
}

pub fn text(buf: &[u8]) -> String {
    String::from_utf8_lossy(cstr(addr(buf.as_ptr()))).into_owned()
}

pub fn ptr<T>(v: &T) -> u64 {
    addr(v as *const T)
}

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

imports! {
    fn imp_test_stack_args(
        a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: i32, j: u8,
        d0: f64, d1: f64, d2: f64, d3: f64, d4: f64, d5: f64, d6: f64, d7: f64, s8: f32, k: isize,
    ) -> u64 {
        let regs = a + b + c + d + e + f + g + h + (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7) as u64;
        regs * 1_000_000 + i as u64 * 10_000 + j as u64 * 100 + s8 as u64 * 10 + k as u64
    }
}

#[test]
fn stack_arguments() {
    let mut t = T::new();
    let v: Vec<u128> = (0..8).map(|_| 1f64.to_bits() as u128).collect();
    let stack = [7, 0x105, 2f32.to_bits() as u64, 3];
    let r = t.run(imp_test_stack_args, &[1; 8], &v, &stack).x[0];
    assert_eq!(r, 16 * 1_000_000 + 7 * 10_000 + 5 * 100 + 2 * 10 + 3);
}

#[test]
fn heap_keeps_glibc_alignment() {
    let mut t = T::new();
    let mut r = Rng(53);
    let mut live: Vec<(u64, usize)> = Vec::new();
    for i in 0..20000 {
        let n = (r.next() % 300) as usize;
        match r.next() % 3 {
            0 if !live.is_empty() => {
                let (p, k) = live.swap_remove((r.next() % live.len() as u64) as usize);
                assert!(slice::<u8>(p, k).iter().all(|&b| b == k as u8));
                t.x(imp_free, &[p]);
            }
            1 if !live.is_empty() => {
                let j = (r.next() % live.len() as u64) as usize;
                let (p, k) = live[j];
                let q = t.x(imp_realloc, &[p, n as u64]);
                assert_eq!(q % 16, 0);
                assert!(slice::<u8>(q, k.min(n)).iter().all(|&b| b == k as u8));
                slice_mut::<u8>(q, n).fill(n as u8);
                live[j] = (q, n);
            }
            _ => {
                let p = match i % 2 {
                    0 => t.x(imp_malloc, &[n as u64]),
                    _ => t.x(imp_calloc, &[1, n as u64]),
                };
                assert_eq!(p % 16, 0);
                if i % 2 == 1 {
                    assert!(slice::<u8>(p, n).iter().all(|&b| b == 0));
                }
                slice_mut::<u8>(p, n).fill(n as u8);
                live.push((p, n));
            }
        }
    }
    let out = Box::new(0u64);
    assert_eq!(t.x(imp_posix_memalign, &[ptr(&*out), 4096, 10]), 0);
    assert_eq!(rd::<u64>(ptr(&*out)) % 4096, 0);
    assert_eq!(
        t.x(imp_posix_memalign, &[ptr(&*out), 24, 10]) as i32,
        EINVAL
    );
    assert_eq!(t.x(imp_calloc, &[u64::MAX, 2]), 0);
    assert_eq!(t.errno(), ENOMEM);
    assert_eq!(t.x(imp___errno_location, &[]), addr(thread(&t.c)));
}

#[test]
fn environment() {
    let mut t = T::new();
    let (a, b, c) = (cs("FW_A"), cs("FW_B"), cs("one"));
    assert_eq!(t.x(imp_getenv, &[p(&a)]), 0);
    assert_eq!(t.x(imp_setenv, &[p(&a), p(&c), 0]), 0);
    assert_eq!(t.x(imp_setenv, &[p(&b), p(&cs("two")), 1]), 0);
    assert_eq!(t.x(imp_setenv, &[p(&a), p(&cs("ignored")), 0]), 0);
    assert_eq!(cstr(t.x(imp_getenv, &[p(&a)])), b"one");
    assert_eq!(t.x(imp_setenv, &[p(&a), p(&cs("three")), 1]), 0);
    assert_eq!(cstr(t.x(imp_secure_getenv, &[p(&a)])), b"three");
    assert_eq!(t.x(imp_unsetenv, &[p(&a)]), 0);
    assert_eq!(t.x(imp_getenv, &[p(&a)]), 0);
    assert_eq!(cstr(t.x(imp_getenv, &[p(&b)])), b"two");
    assert_eq!(t.x(imp_setenv, &[p(&cs("X=Y")), p(&c), 1]) as i32, -1);
    assert_eq!(t.errno(), EINVAL);
}
