use crate::*;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64};

#[repr(C)]
struct DataImport {
    slot: u64,
    addend: u64,
    name: *const u8,
    addr: *const u8,
}

// The translator's guest_image (rt.h): guest addresses, 0 where absent, ranges [start, end).
#[repr(C)]
struct Image {
    base: u64,
    end: u64,
    entry: u64,
    phdr: u64,
    phnum: u64,
    eh_frame_hdr: u64,
    init: u64,
    fini: u64,
    preinit_array: [u64; 2],
    init_array: [u64; 2],
    fini_array: [u64; 2],
    tls: u64,
    tls_filesz: u64,
    tls_memsz: u64,
    tls_align: u64,
    data: *const DataImport,
}

unsafe extern "C" {
    static guest_image: Image;
    static __global_base: u8;
    fn image_load(at: u32, len: u32) -> i32;
    fn web_mount() -> i32;
    static environ: *const usize;
    fn emscripten_force_exit(status: i32) -> !;
    fn game_restart(argv: *const usize) -> i32;
    fn emscripten_num_logical_cores() -> i32;
    fn attempt(f: extern "C" fn(*mut c_void), of: *mut c_void) -> i32;
    fn getpid() -> i32;
    fn getuid() -> u32;
    fn getgid() -> u32;
    fn gethostname(name: *mut u8, len: usize) -> i32;
    pub(crate) fn pthread_create(
        t: *mut usize,
        attr: *const HostAttr,
        f: extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> i32;
    fn pthread_attr_init(a: *mut HostAttr) -> i32;
    fn pthread_attr_setstacksize(a: *mut HostAttr, n: usize) -> i32;
    fn pthread_attr_setdetachstate(a: *mut HostAttr, d: i32) -> i32;
    fn pthread_attr_destroy(a: *mut HostAttr) -> i32;
    fn pthread_join(t: usize, r: *mut *mut c_void) -> i32;
    fn pthread_detach(t: usize) -> i32;
    fn pthread_self() -> usize;
    fn pthread_exit(r: *mut c_void) -> !;
}

// Emscripten's pthread_attr_t has ten longs and a canvas-list pointer.
#[repr(C)]
pub(crate) struct HostAttr([usize; 11]);

fn image() -> &'static Image {
    unsafe { &guest_image }
}

// glibc's main-thread stack limit, and the default it gives new threads
const STACK: usize = 8 << 20;
// For a thread when there is no memory for the stack it asks for. A save whose helper thread does not start can wait for
// another one forever. The threads that load and save maps use 70 KiB.
const SMALL_STACK: usize = 1 << 20;
// Set aside for threads that find no memory even for that, a few at a time.
const SPARE_SIZE: usize = 8 << 20;
static SPARE: AtomicU64 = AtomicU64::new(0);
// The host stack holds only what C and Rust frames spill: the guest stack is separate.
const HOST_STACK: usize = 1 << 20;
const PAGE: u64 = 4096;
const AT_PAGESZ: u64 = 6;
const AT_HWCAP: u64 = 16;
const AT_RANDOM: u64 = 25;
const AT_HWCAP2: u64 = 26;
// FP, ASIMD, AES, PMULL, SHA1, SHA2, CRC32, ATOMICS, SHA3, SHA512: what the translator implements. ID-register reads
// (CPUID), SVE and SME stay off.
const HWCAP: u64 = 0x22_01fb;
// AT_RANDOM's 16 bytes, made at startup
static RANDOM: AtomicU64 = AtomicU64::new(0);

// the auxiliary vector, on the entry stack and from getauxval
fn auxv() -> [(u64, u64); 4] {
    let random = RANDOM.load(Ordering::Relaxed);
    [
        (AT_PAGESZ, PAGE),
        (AT_HWCAP, HWCAP),
        (AT_HWCAP2, 0),
        (AT_RANDOM, random),
    ]
}

// the stack protector's canary, from AT_RANDOM with a zero low byte as glibc makes it
#[unsafe(export_name = "imp___stack_chk_guard")]
static STACK_GUARD: AtomicU64 = AtomicU64::new(0);

// A guest thread: its registers, stack, and the thread record, control block and TLS block around tpidr.
#[repr(C)]
struct Guest {
    ctx: Ctx,
    stack: u64,
    tls: u64,
    start: u64,
}

// AArch64 TLS variant 1: tpidr points at a 16-byte control block and the TLS block follows at its alignment, so
// at tpidr plus that alignment once it is 16 or more
fn tls_align() -> u64 {
    image().tls_align.max(16)
}

impl Guest {
    fn new(stack: usize) -> Option<Box<Guest>> {
        let im = image();
        let align = tls_align();
        let size = size_of::<Thread>() as u64 + 2 * align + im.tls_memsz;
        let tls = match addr(memalign(align as usize, size as usize)) {
            0 => return None,
            t => t,
        };
        let stack_base = malloc(stack);
        if stack_base == 0 {
            free(tls);
            return None;
        }
        slice_mut::<u8>(tls, size as usize).fill(0);
        let tp = (tls + size_of::<Thread>() as u64).next_multiple_of(align);
        slice_mut::<u8>(tp + align, im.tls_filesz as usize)
            .copy_from_slice(slice(im.tls, im.tls_filesz as usize));
        let mut g: Box<Guest> = Box::new(unsafe { core::mem::zeroed() });
        g.ctx.tpidr = tp;
        g.ctx.sp = (stack_base + stack as u64) & !15;
        g.stack = stack_base;
        g.tls = tls;
        Some(g)
    }
}

impl Drop for Guest {
    fn drop(&mut self) {
        free(self.stack);
        free(self.tls);
    }
}

static WEBGPU: AtomicBool = AtomicBool::new(false);
static CPU_LIMIT: AtomicI32 = AtomicI32::new(i32::MAX);

#[unsafe(no_mangle)]
pub(crate) extern "C" fn logical_cores() -> i32 {
    let host = unsafe { emscripten_num_logical_cores() };
    host.min(CPU_LIMIT.load(Ordering::Relaxed))
}

/// Whether `f` came to its end, for crates/recomp/src/beside.h
#[unsafe(no_mangle)]
pub(crate) extern "C" fn attempted(f: extern "C" fn(*mut c_void), of: *mut c_void) -> i32 {
    unsafe { attempt(f, of) }
}

// The graphics backend the page chose: WebGPU, or WebGL2 where the browser has no WebGPU adapter.
pub fn webgpu() -> bool {
    WEBGPU.load(Ordering::Relaxed)
}

// C's main(argc, argv) under its wasm name. The host's argv[1..] is the guest's command line, argv[1] naming the
// guest executable, after the graphics backend when the page started the module.
#[unsafe(export_name = "__main_argc_argv")]
extern "C" fn main(argc: i32, argv: *const usize) -> i32 {
    match unsafe { web_mount() } {
        0 => {}
        e => fatal(format_args!(
            "mounting the browser file system failed with errno {}",
            -e
        )),
    }
    let im = image();
    if im.end > addr(&raw const __global_base) {
        fatal(format_args!(
            "image ends at {:#x}, above static data at {:#x}: link with -sGLOBAL_BASE at or above the end",
            im.end,
            addr(&raw const __global_base)
        ));
    }
    if unsafe { image_load(im.base as u32, (im.end - im.base) as u32) } != 0 {
        fatal(format_args!("image.bin is not the image of this module"));
    }
    let mut d = im.data;
    while let Some(i) = unsafe { d.as_ref() }.filter(|i| !i.name.is_null()) {
        if i.addr.is_null() {
            fatal(format_args!(
                "missing data import {}",
                core::str::from_utf8(cstr(addr(i.name))).unwrap_or("?")
            ));
        }
        wr(i.slot, addr(i.addr).wrapping_add(i.addend));
        d = d.wrapping_add(1);
    }
    let words = |p: *const usize| (0..).map(move |i| unsafe { *p.add(i) } as u64);
    let mut args: Vec<u64> = words(argv).take(argc as usize).skip(1).collect();
    let backend = args.first().and_then(|&a| match cstr(a) {
        b"webgpu" => Some(true),
        b"webgl2" => Some(false),
        _ => None,
    });
    if let Some(webgpu) = backend {
        WEBGPU.store(webgpu, Ordering::Relaxed);
        // Fix pool sizing for this launch. A 2 GiB cap leaves room for one sprite loader
        // (cores - 1), with another ~200 MiB loader per 256 MiB of additional headroom.
        let limit = crate::ui::load_memory_limit();
        if limit != 0 {
            CPU_LIMIT.store((limit as i32 - 1536) / 256, Ordering::Relaxed);
        }
        args.remove(0);
        let settings = crate::game::data_dir(b"config")
            .and_then(|dir| crate::config::install(&[&dir[..], b"config.ini"].concat()));
        if crate::ui::report(b"Could not prepare config.ini", settings).is_none() {
            quit(1);
        }
    }
    if args.is_empty() {
        fatal(format_args!(
            "usage: <module> <guest executable> [arguments]"
        ));
    }
    EXE.store(args[0], Ordering::Relaxed);
    crate::fs::locate_exe(args[0]);
    let env: Vec<u64> = match unsafe { environ } {
        e if e.is_null() => Vec::new(),
        e => words(e).take_while(|&e| e != 0).collect(),
    };
    let mut key = 0;
    if unsafe { libc::pthread_key_create(&mut key, context_end) } != 0 {
        fatal(format_args!("no thread key for guest contexts"));
    }
    CONTEXT.store(key, Ordering::Relaxed);
    let mut asking = 0;
    if unsafe { libc::pthread_key_create(&mut asking, asking_end) } != 0 {
        fatal(format_args!("no thread key for how memory is asked for"));
    }
    ASKING.store(asking + 1, Ordering::Relaxed);
    let mut g =
        Guest::new(STACK).unwrap_or_else(|| fatal(format_args!("no memory for the main thread")));
    unsafe { libc::pthread_setspecific(key, (&raw const *g).cast()) };
    // the Linux process entry stack: argc, argv, envp and the auxiliary vector, each list ending in 0
    let random = malloc(16);
    entropy(slice_mut(random, 16));
    RANDOM.store(random, Ordering::Relaxed);
    STACK_GUARD.store(rd::<u64>(random) & !0xff, Ordering::Relaxed);
    let mut frame = Vec::from([args.len() as u64]);
    frame.extend(args.iter().chain(&[0]).chain(&env).chain(&[0]));
    frame.extend(auxv().iter().flat_map(|&(k, v)| [k, v]).chain([0, 0]));
    let c = &mut g.ctx;
    if backend.is_none() && cstr(args[0]) == b"--decode-sounds" {
        crate::pcm::decode_all(c, &args[1..]);
        quit(0);
    }
    c.sp = (c.sp - 8 * frame.len() as u64) & !15;
    slice_mut(c.sp, frame.len()).copy_from_slice(&frame);
    call(c, im.entry, &[0]);
    fatal(format_args!("the guest entry returned"))
}

// `fw translate --trace` output: the ELF address of each instruction run, one per line, as qemu-aarch64
// -one-insn-per-tb -d exec,nochain logs the guest pc less its load base
#[unsafe(no_mangle)]
pub extern "C" fn guest_trace(_: &Ctx, pc: u64) {
    if let Err(e) = write(2, alloc::format!("{:016x}\n", pc - image().base).as_bytes()) {
        fatal(format_args!("writing the trace failed with errno {e}"))
    }
}

// the functions of a constructor or destructor array, skipping the 0 and -1 some linkers leave
fn run_array(c: &mut Ctx, slots: impl Iterator<Item = u64>, args: &[u64]) {
    for a in slots {
        match rd::<u64>(a) {
            0 | u64::MAX => {}
            f => {
                call(c, f, args);
            }
        }
    }
}

fn fini(c: &mut Ctx) {
    let [start, end] = image().fini_array;
    run_array(c, (0..(end - start) / 8).rev().map(|i| start + 8 * i), &[]);
    if image().fini != 0 {
        call(c, image().fini, &[]);
    }
}

#[derive(Clone, Copy)]
enum AtExit {
    Call { f: u64, arg: u64, dso: u64 },
    Fini,
}

static AT_EXIT: Lock<Vec<AtExit>> = Lock::new(Vec::new());

fn run_at_exit(c: &mut Ctx, dso: Option<u64>) {
    let take = |v: &mut Vec<AtExit>| {
        let i = v.iter().rposition(|e| match (e, dso) {
            (AtExit::Call { dso: d, .. }, Some(dso)) => *d == dso,
            _ => dso.is_none(),
        })?;
        Some(v.remove(i))
    };
    while let Some(e) = AT_EXIT.with(take) {
        match e {
            AtExit::Call { f, arg, .. } => {
                call(c, f, &[arg]);
            }
            AtExit::Fini => fini(c),
        }
    }
}

// thread_local destructors, newest first; each may register more
fn thread_dtors(c: &mut Ctx) {
    loop {
        let t = thread(c);
        let node = unsafe { (*t).dtors };
        if node == 0 {
            return;
        }
        unsafe { (*t).dtors = rd(node + 16) };
        let (f, obj) = (rd::<u64>(node), rd::<u64>(node + 8));
        free(node);
        call(c, f, &[obj]);
    }
}

// Emscripten's _exit and exit end only the calling thread where the runtime is kept alive, as in the page. This ends
// every thread and runs only Emscripten's own handlers.
fn quit(status: i32) -> ! {
    if crate::fork::child() {
        crate::fork::exit(status)
    }
    unsafe { emscripten_force_exit(status) }
}

fn exit_process(c: &mut Ctx, status: i32) -> ! {
    thread_dtors(c);
    run_at_exit(c, None);
    // glibc's exit drops flush errors too: the status is the program's
    let _ = crate::fs::flush_all();
    quit(status)
}

fn thread_exit(c: &mut Ctx, r: u64) -> ! {
    let key = CONTEXT.load(Ordering::Relaxed);
    assert_eq!(
        unsafe { libc::pthread_setspecific(key, core::ptr::null()) },
        0
    );
    context_end((c as *mut Ctx).cast());
    // The host's result is a pointer, on wasm32 too small for the guest's. Most are 0, also a detached thread's, which
    // nobody frees.
    let r = match r {
        0 => null_mut(),
        r => Box::into_raw(Box::new(r)),
    };
    unsafe { pthread_exit(r.cast()) }
}

// The thread key holding each host thread's Guest
static CONTEXT: AtomicU32 = AtomicU32::new(0);

// Loads and saves of a map under way. The game updates no map meanwhile.
static MAP_WORK: AtomicU32 = AtomicU32::new(0);
// One more than the thread key that holds whether a thread can do without what it asks for, or runs a script that would
// catch the failure.
static ASKING: AtomicU32 = AtomicU32::new(0);
const OPTIONAL: usize = 1;
const SCRIPT: usize = 2;

fn asking() -> usize {
    match ASKING.load(Ordering::Relaxed) {
        0 => 0,
        key => unsafe { libc::pthread_getspecific(key - 1) as usize },
    }
}

fn set_asking(how: usize) {
    unsafe { libc::pthread_setspecific(ASKING.load(Ordering::Relaxed) - 1, how as *const _) };
}

extern "C" fn asking_end(_: *mut c_void) {}

// Memory may run out on one multiplayer client only. The game then throws, and a script that catches it plays on in
// another state. So running out ends the program, unless a map is loaded or saved: that fails as a whole, and the game
// tells the player. A size above PTRDIFF_MAX fails everywhere, as in glibc.
pub fn short(n: usize) {
    let may_fail = match asking() {
        OPTIONAL => true,
        SCRIPT => false,
        _ => MAP_WORK.load(Ordering::Relaxed) != 0,
    };
    if n as u64 <= i64::MAX as u64 && !may_fail {
        fatal(format_args!("out of memory: {n} bytes"));
    }
}

// These two are the whole of a thread.
#[unsafe(export_name = "wrap__ZN22ParallelScenarioLoader6doLoadE12MapInterfacePS_P15MapDeserialiser9InputTypeP11InputSourceP22MultiplayerManagerBase9NamedBoolI15EnableReplayTagE")]
extern "C" fn load_map(c: &mut Ctx, real: Real) {
    MAP_WORK.fetch_add(1, Ordering::Relaxed);
    real(c);
    MAP_WORK.fetch_sub(1, Ordering::Relaxed);
}

#[unsafe(export_name = "wrap__ZN21ParallelScenarioSaver6doSaveEPS_")]
extern "C" fn save_map(c: &mut Ctx, real: Real) {
    load_map(c, real)
}

// Starts the thread above, whose stack may be what does not fit.
#[unsafe(export_name = "wrap__ZN21ParallelScenarioSaver4saveESt8functionIFvvEEP8ScenarioRKN10Filesystem4PathERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEb8SaveType")]
extern "C" fn start_save(c: &mut Ctx, real: Real) {
    load_map(c, real)
}

#[unsafe(export_name = "wrap__ZL10luaB_pcallP9lua_State")]
extern "C" fn pcall(c: &mut Ctx, real: Real) {
    if MAP_WORK.load(Ordering::Relaxed) == 0 {
        return real(c);
    }
    let before = asking();
    set_asking(SCRIPT);
    let ok = catch_call(c, guest_fn(real), &[]).is_some();
    set_asking(before);
    if !ok {
        rethrow();
    }
}

#[unsafe(export_name = "wrap__ZL11luaB_xpcallP9lua_State")]
extern "C" fn xpcall(c: &mut Ctx, real: Real) {
    pcall(c, real)
}

// std::stable_sort and its like ask for a buffer, and sort the same without one.
#[unsafe(export_name = "wrap__ZnwmRKSt9nothrow_t")]
extern "C" fn new_or_null(c: &mut Ctx, real: Real) {
    let before = asking();
    set_asking(OPTIONAL);
    real(c);
    set_asking(before);
}

// The calling thread's guest context: a guest thread's own, or on a thread the guest did not start, such as SDL's,
// one made on first use and ended with the thread as a guest thread ends.
pub fn context() -> &'static mut Ctx {
    let key = CONTEXT.load(Ordering::Relaxed);
    let c = match unsafe { libc::pthread_getspecific(key) }.cast::<Ctx>() {
        g if g.is_null() => {
            let g = Box::into_raw(
                Guest::new(STACK)
                    .unwrap_or_else(|| fatal(format_args!("no memory for a guest context"))),
            );
            unsafe { libc::pthread_setspecific(key, g.cast()) };
            g.cast()
        }
        g => g,
    };
    unsafe { &mut *c }
}

// Makes `c`, a guest context of a thread that is not running, the calling thread's.
pub(crate) fn adopt_context(c: *mut c_void) {
    let key = CONTEXT.load(Ordering::Relaxed);
    assert_eq!(unsafe { libc::pthread_setspecific(key, c) }, 0);
}

pub(crate) fn spawn_detached(
    f: extern "C" fn(*mut c_void) -> *mut c_void,
    arg: *mut c_void,
) -> Result<(), i32> {
    spawn(&mut 0, f, arg, 1)
}

fn spawn(
    out: *mut usize,
    f: extern "C" fn(*mut c_void) -> *mut c_void,
    arg: *mut c_void,
    detach: i32,
) -> Result<(), i32> {
    let mut a = HostAttr([0; 11]);
    let e = unsafe {
        pthread_attr_init(&mut a);
        pthread_attr_setstacksize(&mut a, HOST_STACK);
        pthread_attr_setdetachstate(&mut a, detach);
        let e = pthread_create(out, &a, f, arg);
        pthread_attr_destroy(&mut a);
        e
    };
    match e {
        0 => Ok(()),
        e => Err(errno_to_guest(e)),
    }
}

extern "C" fn context_end(g: *mut c_void) {
    let g = registers::restore(g.cast()).cast::<c_void>();
    let mut g = unsafe { Box::from_raw(g.cast::<Guest>()) };
    thread_dtors(&mut g.ctx);
    crate::sync::thread_exit(&mut g.ctx);
}

switches! {
    FOLDERS = "folders-in-memory",
    HELD = "packs-held-ahead",
    HANDLES = "large-files-by-handle",
    REUSED = "workers-back-at-thread-end",
    ENDED = "idle-workers-ended",
    GROWTH = "slower-arena-growth",
    WALKS = "rare-page-walks",
}

macro_rules! answers {
    ($($name:ident: $switch:ident),*) => {$(
        #[unsafe(no_mangle)]
        extern "C" fn $name() -> bool {
            $switch.on()
        }
    )*};
}
// for the runtime's JavaScript and C++
answers! {
    in_memory: FOLDERS, holds_packs: HELD, by_handle: HANDLES, reuses_workers: REUSED, ends_workers: ENDED,
    slower_growth: GROWTH, rare_walks: WALKS
}

// A constant address lets the browser prove bounds on accesses to the
// register bank and keeps one register free on Wasm32. Only one thread
// borrows this slot at a time; concurrent callers keep their own context.
mod registers {
    use super::*;
    use core::{mem::MaybeUninit, ptr, sync::atomic::AtomicPtr};

    static OWNER: AtomicPtr<Ctx> = AtomicPtr::new(ptr::null_mut());
    #[unsafe(no_mangle)]
    static mut guest_registers: MaybeUninit<Ctx> = MaybeUninit::uninit();

    fn slot() -> *mut Ctx {
        (&raw mut guest_registers).cast()
    }

    // pthread_exit and TLS teardown can bypass the normal return path.
    pub(super) fn restore(c: *mut Ctx) -> *mut Ctx {
        if c != slot() {
            return c;
        }
        let home = OWNER.load(Ordering::Relaxed);
        unsafe { ptr::copy_nonoverlapping(c, home, 1) };
        OWNER.store(ptr::null_mut(), Ordering::Release);
        home
    }

    fn borrow(c: *mut Ctx, real: Real) {
        let key = CONTEXT.load(Ordering::Relaxed);
        let home = unsafe { libc::pthread_getspecific(key) };
        if home.is_null()
            || home != c.cast()
            || OWNER
                .compare_exchange(
                    ptr::null_mut(),
                    home.cast(),
                    Ordering::Acquire,
                    Ordering::Relaxed,
                )
                .is_err()
        {
            return real(c);
        }
        unsafe { ptr::copy_nonoverlapping(c, slot(), 1) };
        if unsafe { libc::pthread_setspecific(key, slot().cast()) } != 0 {
            OWNER.store(ptr::null_mut(), Ordering::Release);
            return real(c);
        }
        let ok = catch_call(unsafe { &mut *slot() }, guest_fn(real), &[]).is_some();
        assert_eq!(unsafe { libc::pthread_setspecific(key, home) }, 0);
        restore(slot());
        if !ok {
            rethrow();
        }
    }

    #[unsafe(export_name = "wrap__ZN3Map13runUpdateTickEP10LuaContext")]
    extern "C" fn update(c: *mut Ctx, real: Real) {
        borrow(c, real)
    }

    #[unsafe(export_name = "wrap__ZN8MainLoop7prepareEv")]
    extern "C" fn prepare(c: *mut Ctx, real: Real) {
        borrow(c, real)
    }
}

fn start_thread(out: u64, stack: usize, detach: i32, start: u64, arg: u64) -> i32 {
    let Some(mut g) = Guest::new(stack) else {
        return EAGAIN;
    };
    g.start = start;
    g.ctx.x[0] = arg;
    let g = Box::into_raw(g);
    // pthread_create writes a host pointer into a 64-bit guest slot before starting the thread.
    wr(out, 0u64);
    match spawn(out as usize as *mut usize, thread_main, g.cast(), detach) {
        Ok(()) => 0,
        Err(e) => {
            drop(unsafe { Box::from_raw(g) });
            e
        }
    }
}

extern "C" fn thread_main(g: *mut c_void) -> *mut c_void {
    let g = unsafe { &mut *g.cast::<Guest>() };
    unsafe { libc::pthread_setspecific(CONTEXT.load(Ordering::Relaxed), (&raw const *g).cast()) };
    let (f, arg) = (g.start, g.ctx.x[0]);
    let r = call(&mut g.ctx, f, &[arg]);
    thread_exit(&mut g.ctx, r)
}

// guest pthread_attr_t, which only this runtime reads: stack size, then detach state
const ATTR_STACK: u64 = 0;
const ATTR_DETACH: u64 = 8;

const SIGABRT: i32 = 6;
pub(crate) const SIGCHLD: i32 = 17;
const NSIG: usize = 65;
const SIG_IGN: u64 = 1;
// SIGCHLD, SIGCONT, SIGURG, SIGWINCH: what a default disposition ignores
const DEFAULT_IGNORED: [i32; 4] = [17, 18, 23, 28];
const SA_SIGINFO: u32 = 4;
const SA_RESETHAND: u32 = 0x8000_0000;

// Handlers run only when the guest raises a signal itself: nothing else delivers one.
static SIGNALS: Lock<[(u64, u32); NSIG]> = Lock::new([(0, 0); NSIG]);

fn signal(sig: i32) -> Result<usize, i32> {
    usize::try_from(sig)
        .ok()
        .filter(|s| (1..NSIG).contains(s))
        .ok_or(EINVAL)
}

pub(crate) fn raise(c: &mut Ctx, sig: i32) -> Result<(), i32> {
    let s = signal(sig)?;
    let (handler, flags) = SIGNALS.with(|t| {
        let h = t[s];
        if h.1 & SA_RESETHAND != 0 {
            t[s] = (0, 0);
        }
        h
    });
    match handler {
        0 if DEFAULT_IGNORED.contains(&sig) => Ok(()),
        0 => quit(128 + sig),
        SIG_IGN => Ok(()),
        h => {
            // siginfo_t, then a ucontext_t, zeroed apart from the signal number
            let info = malloc(128 + 4560);
            match info {
                0 => return Err(ENOMEM),
                i => slice_mut::<u8>(i, 128 + 4560).fill(0),
            }
            wr(info, sig);
            let args: &[u64] = match flags & SA_SIGINFO {
                0 => &[sig as u64],
                _ => &[sig as u64, info, info + 128],
            };
            call(c, h, args);
            free(info);
            Ok(())
        }
    }
}

const ENAMETOOLONG: i32 = 36;

fn fail<T: From<i8>>(c: &Ctx, e: i32) -> T {
    set_errno(c, e);
    T::from(-1)
}

// Mappings are heap blocks: anonymous ones zeroed, file ones read in, protections ignored.
pub(crate) static MAPS: Lock<BTreeMap<u64, u64>> = Lock::new(BTreeMap::new());
const MAP_FIXED: i32 = 0x10;
const MAP_ANONYMOUS: i32 = 0x20;
const MAP_FAILED: u64 = u64::MAX;

fn mmap(a: u64, len: usize, flags: i32, fd: i32, off: i64) -> Result<u64, i32> {
    let fixed = flags & MAP_FIXED != 0;
    let a = match fixed {
        false => match addr(memalign(1 << 16, len)) {
            0 => return Err(ENOMEM),
            p => p,
        },
        true => match MAPS.with(|m| {
            let (&s, &n) = m.range(..=a).next_back()?;
            a.checked_add(len as u64).map(|e| e <= s + n)
        }) {
            Some(true) => a,
            _ => return Err(EINVAL),
        },
    };
    let buf = slice_mut::<u8>(a, len);
    buf.fill(0);
    let mut done = 0;
    while flags & MAP_ANONYMOUS == 0 && done < len {
        match crate::fs::read(fd, &mut buf[done..], Some(off + done as i64)) {
            Ok(0) => break,
            Ok(n) => done += n,
            Err(e) => {
                if !fixed {
                    free(a);
                }
                return Err(e);
            }
        }
    }
    if !fixed {
        MAPS.with(|m| m.insert(a, len as u64));
    }
    Ok(a)
}

fn put_strs(buf: u64, len: usize, strs: &[&[u8]]) -> Option<Vec<u64>> {
    let mut at = buf;
    let mut out = Vec::new();
    for s in strs {
        if at + s.len() as u64 + 1 > buf + len as u64 {
            return None;
        }
        put_str(at, s);
        out.push(at);
        at += s.len() as u64 + 1;
    }
    Some(out)
}

// struct passwd for the one user there is, its strings in buf
fn passwd(uid: u32, pw: u64, buf: u64, len: usize) -> Result<(), i32> {
    let home = match crate::getenv(addr(c"HOME".as_ptr())) {
        0 => b"/" as &[u8],
        h => cstr(h),
    };
    let s = put_strs(buf, len, &[b"web_user", b"x", b"", home, b"/bin/sh"]).ok_or(ERANGE)?;
    wr(pw, s[0]);
    wr(pw + 8, s[1]);
    wr(pw + 16, uid);
    wr(pw + 20, unsafe { getgid() });
    wr(pw + 24, s[2]);
    wr(pw + 32, s[3]);
    wr(pw + 40, s[4]);
    Ok(())
}

// The latest dl failure's message, and the one dlerror last returned, which stays valid until its next call
static DLERROR: Lock<(u64, u64)> = Lock::new((0, 0));

fn dl_fail(msg: &[&[u8]]) -> u64 {
    let n: usize = msg.iter().map(|m| m.len()).sum();
    let s = malloc(n + 1);
    if s != 0 {
        put_str(s, &msg.concat());
    }
    free(DLERROR.with(|(latest, _)| core::mem::replace(latest, s)));
    0
}

imports! {
    fn imp___libc_start_main[c](main: u64, argc: u64, argv: u64, init: u64) {
        let envp = argv + 8 * (argc + 1);
        ENVIRON.store(envp, Ordering::Release);
        let args = [argc, argv, envp];
        // the program's destructors take the place of the dynamic linker's, which glibc registers before any
        // constructor runs, so they run after every handler registered later
        AT_EXIT.with(|v| v.push(AtExit::Fini));
        // binaries linked before glibc 2.34 pass their own constructor runner
        match init {
            0 => {
                let im = image();
                let [pre, pre_end] = im.preinit_array;
                run_array(c, (pre..pre_end).step_by(8), &args);
                if im.init != 0 {
                    call(c, im.init, &args);
                }
                let [start, end] = im.init_array;
                run_array(c, (start..end).step_by(8), &args);
            }
            f => {
                call(c, f, &args);
            }
        }
        let status = call(c, main, &args) as i32;
        exit_process(c, status)
    }

    fn imp_exit[c](status: i32) {
        exit_process(c, status)
    }

    fn imp__exit | imp__Exit | imp_quick_exit(status: i32) {
        quit(status)
    }

    fn imp___stack_chk_fail() {
        fatal(format_args!("*** stack smashing detected ***: terminated"))
    }

    // a SIGABRT handler that longjmps away keeps the process, as with glibc
    fn imp_abort[c]() {
        let ret = c.x[30];
        if let Err(e) = raise(c, SIGABRT) {
            fatal(format_args!("abort: raising SIGABRT failed with errno {e}"));
        }
        if c.x[30] == ret {
            quit(128 + SIGABRT)
        }
    }

    fn imp___cxa_atexit(f: u64, arg: u64, dso: u64) -> i32 {
        AT_EXIT.with(|v| v.push(AtExit::Call { f, arg, dso }));
        0
    }

    fn imp___cxa_finalize[c](dso: u64) {
        run_at_exit(c, (dso != 0).then_some(dso))
    }

    fn imp___cxa_thread_atexit_impl[c](f: u64, obj: u64, _dso: u64) -> i32 {
        match malloc(24) {
            0 => -1,
            node => {
                let t = thread(c);
                wr(node, f);
                wr(node + 8, obj);
                wr(node + 16, unsafe { (*t).dtors });
                unsafe { (*t).dtors = node };
                0
            }
        }
    }

    fn imp_pthread_create(out: u64, attr: u64, start: u64, arg: u64) -> i32 {
        let (stack, detach) = match attr {
            0 => (STACK, 0),
            a => (rd::<u64>(a + ATTR_STACK) as usize, rd::<i32>(a + ATTR_DETACH)),
        };
        let stack = match stack {
            0 => STACK,
            n => n,
        };
        let small = stack.min(SMALL_STACK);
        let before = asking();
        set_asking(OPTIONAL);
        let mut e = start_thread(out, stack, detach, start, arg);
        if e == 0 {
            if SPARE.load(Ordering::Relaxed) == 0 {
                free(SPARE.swap(malloc(SPARE_SIZE), Ordering::Relaxed));
            }
        } else {
            e = start_thread(out, small, detach, start, arg);
        }
        if e != 0 {
            free(SPARE.swap(0, Ordering::Relaxed));
            e = start_thread(out, small, detach, start, arg);
        }
        set_asking(before);
        if e != 0 {
            short(HOST_STACK);
        }
        e
    }

    fn imp_pthread_join(t: u64, out: u64) -> i32 {
        let mut r = null_mut();
        match unsafe { pthread_join(t as usize, &mut r) } {
            0 => {
                let r = match r.cast::<u64>() {
                    r if r.is_null() => 0,
                    r => *unsafe { Box::from_raw(r) },
                };
                if out != 0 {
                    wr(out, r);
                }
                0
            }
            e => errno_to_guest(e),
        }
    }

    fn imp_pthread_detach(t: u64) -> i32 {
        errno_to_guest(unsafe { pthread_detach(t as usize) })
    }

    fn imp_pthread_self() -> u64 {
        unsafe { pthread_self() as u64 }
    }

    fn imp_pthread_exit[c](r: u64) {
        thread_exit(c, r)
    }

    fn imp_pthread_attr_init(a: u64) -> i32 {
        slice_mut::<u8>(a, 64).fill(0);
        wr(a + ATTR_STACK, STACK as u64);
        0
    }

    fn imp_pthread_attr_setdetachstate(a: u64, d: i32) -> i32 {
        match d {
            0 | 1 => {
                wr(a + ATTR_DETACH, d);
                0
            }
            _ => EINVAL,
        }
    }

    fn imp_pthread_attr_setstacksize(a: u64, n: u64) -> i32 {
        match n {
            ..0x20000 => EINVAL,
            n => {
                wr(a + ATTR_STACK, n);
                0
            }
        }
    }

    // jmp_buf as glibc lays it out: x19-x30, sp in slot 13, d8-d15 from slot 14
    fn imp__setjmp | imp___sigsetjmp[c](env: u64) -> i32 {
        slice_mut(env, 12).copy_from_slice(&c.x[19..31]);
        wr(env + 13 * 8, c.sp);
        for (i, v) in c.v[8..16].iter().enumerate() {
            wr(env + (14 + i as u64) * 8, *v as u64);
        }
        0
    }

    // Restores the setjmp registers; translated frames then return until the one that called setjmp resumes.
    fn imp_longjmp | imp__longjmp | imp_siglongjmp[c](env: u64, v: i32) {
        c.x[19..31].copy_from_slice(slice(env, 12));
        c.sp = rd(env + 13 * 8);
        for i in 0..8 {
            c.v[8 + i] = rd::<u64>(env + (14 + i as u64) * 8).into();
        }
        c.x[0] = match v {
            0 => 1,
            v => v as u32 as u64,
        };
        rethrow();
    }

    fn imp_dlopen(name: u64, _flags: i32) -> u64 {
        dl_fail(&[cstr(name), b": cannot open shared object file: No such file or directory"])
    }

    fn imp_dlsym(_handle: u64, name: u64) -> u64 {
        dl_fail(&[b"undefined symbol: ", cstr(name)])
    }

    fn imp_dlclose(_handle: u64) -> i32 {
        0
    }

    fn imp_dlerror() -> u64 {
        DLERROR.with(|(latest, shown)| {
            free(core::mem::replace(shown, core::mem::replace(latest, 0)));
            *shown
        })
    }

    // Dl_info for an address in the image: file and base only, as for a stripped executable
    fn imp_dladdr(a: u64, info: u64) -> i32 {
        let im = image();
        match (im.base..im.end).contains(&a) {
            true => {
                wr(info, exe());
                wr(info + 8, im.base);
                wr(info + 16, 0u64);
                wr(info + 24, 0u64);
                1
            }
            false => 0,
        }
    }

    fn imp_dl_iterate_phdr[c](f: u64, data: u64) -> i32 {
        let im = image();
        let info = malloc(64);
        if info == 0 {
            return -1;
        }
        static NAME: u8 = 0;
        let tls = match im.tls_memsz {
            0 => 0,
            _ => c.tpidr + tls_align(),
        };
        // dl_phdr_info: address, name, headers, header count, adds, subs, TLS module and block
        let fields = [im.base, addr(&NAME), im.phdr, im.phnum, 1, 0, (tls != 0) as u64, tls];
        slice_mut(info, fields.len()).copy_from_slice(&fields);
        let r = call(c, f, &[info, 64, data]) as i32;
        free(info);
        r
    }

    fn imp__dl_find_object(pc: u64, out: u64) -> i32 {
        let im = image();
        match (im.base..im.end).contains(&pc) {
            true => {
                slice_mut::<u64>(out, 12).fill(0);
                wr(out + 8, im.base);
                wr(out + 16, im.end);
                wr(out + 32, im.eh_frame_hdr);
                0
            }
            false => -1,
        }
    }

    fn imp_sigaction[c](sig: i32, act: u64, old: u64) -> i32 {
        status(c, signal(sig).map(|s| {
            SIGNALS.with(|t| {
                if old != 0 {
                    slice_mut::<u8>(old, 152).fill(0);
                    wr(old, t[s].0);
                    wr(old + 136, t[s].1);
                }
                if act != 0 {
                    t[s] = (rd(act), rd(act + 136));
                }
            })
        }))
    }

    fn imp_signal[c](sig: i32, handler: u64) -> u64 {
        match signal(sig) {
            Ok(s) => SIGNALS.with(|t| core::mem::replace(&mut t[s], (handler, 0)).0),
            Err(e) => {
                set_errno(c, e);
                u64::MAX
            }
        }
    }

    fn imp_sigemptyset(set: u64) -> i32 {
        slice_mut::<u8>(set, 128).fill(0);
        0
    }

    fn imp_sigfillset(set: u64) -> i32 {
        slice_mut::<u8>(set, 128).fill(0xff);
        0
    }

    fn imp_sigaddset[c](set: u64, sig: i32) -> i32 {
        status(c, signal(sig).map(|s| wr(set, rd::<u64>(set) | 1 << (s - 1))))
    }

    fn imp_sigdelset[c](set: u64, sig: i32) -> i32 {
        status(c, signal(sig).map(|s| wr(set, rd::<u64>(set) & !(1 << (s - 1)))))
    }

    fn imp_sigismember[c](set: u64, sig: i32) -> i32 {
        match signal(sig) {
            Ok(s) => (rd::<u64>(set) >> (s - 1) & 1) as i32,
            Err(e) => fail(c, e),
        }
    }

    // nothing is ever pending, so the mask has nothing to hold back
    fn imp_sigprocmask | imp_pthread_sigmask(_how: i32, _set: u64, old: u64) -> i32 {
        if old != 0 {
            slice_mut::<u8>(old, 128).fill(0);
        }
        0
    }

    fn imp_raise[c](sig: i32) -> i32 {
        let r = raise(c, sig);
        status(c, r)
    }

    fn imp_kill[c](pid: i32, sig: i32) -> i32 {
        match pid == 0 || pid == unsafe { getpid() } {
            true if sig == 0 => 0,
            true => {
                let r = raise(c, sig);
                status(c, r)
            }
            false => fail(c, ESRCH),
        }
    }

    fn imp_sigtimedwait[c](_set: u64, _info: u64, timeout: u64) -> i32 {
        let ts = match timeout {
            0 => libc::Timespec { sec: i64::MAX, nsec: 0 },
            t => libc::Timespec { sec: rd(t), nsec: rd::<i64>(t + 8) as isize },
        };
        unsafe { libc::nanosleep(&ts, core::ptr::null_mut()) };
        fail(c, EAGAIN)
    }

    fn imp___libc_current_sigrtmin() -> i32 {
        34
    }

    fn imp___libc_current_sigrtmax() -> i32 {
        64
    }

    fn imp_mmap[c](a: u64, len: usize, _prot: i32, flags: i32, fd: i32, off: i64) -> u64 {
        match mmap(a, len, flags, fd, off) {
            Ok(a) => a,
            Err(e) => {
                set_errno(c, e);
                MAP_FAILED
            }
        }
    }

    // A mapping is one heap block: unmapping part of it keeps the block, which the rest still uses.
    fn imp_munmap(a: u64, len: u64) -> i32 {
        let whole = MAPS.with(|m| match m.get(&a) {
            Some(&n) if len >= n => m.remove(&a).is_some(),
            _ => false,
        });
        if whole {
            free(a);
        }
        0
    }

    fn imp_mprotect(_a: u64, _len: u64, _prot: i32) -> i32 {
        0
    }

    fn imp_madvise(_a: u64, _len: u64, _advice: i32) -> i32 {
        0
    }

    fn imp_mlock(_a: u64, _len: u64) -> i32 {
        0
    }

    fn imp_getauxval | imp___getauxval[c](kind: u64) -> u64 {
        match auxv().into_iter().find(|&(k, _)| k == kind) {
            Some((_, v)) => v,
            None => {
                set_errno(c, ENOENT);
                0
            }
        }
    }

    fn imp_getpagesize() -> i32 {
        PAGE as i32
    }

    fn imp_sysconf[c](name: i32) -> i64 {
        match name {
            2 => 100,
            4 => 1024,
            30 => PAGE as i64,
            70 | 69 => 1024,
            83 | 84 => logical_cores().into(),
            // The game runs (RAM MB - 2500) / 1000 sprite loader threads, each holding about 200 MB of the 4 GiB
            // wasm32 address space, and from 7 GiB up picks the Medium graphics preset (high-resolution sprites)
            // over Low. 6500 MB gives 4 loaders, which peak at 2.2 GB (8 reach 3 GB, 16 run out), and Low.
            85 | 86 => (6500 << 20) / PAGE as i64,
            180 => 64,
            _ => fail(c, EINVAL),
        }
    }

    fn imp_get_nprocs() -> i32 {
        logical_cores()
    }

    fn imp_uname(u: u64) -> i32 {
        slice_mut::<u8>(u, 6 * 65).fill(0);
        unsafe { gethostname(slice_mut::<u8>(u + 65, 64).as_mut_ptr(), 64) };
        for (i, s) in [(0, b"Linux" as &[u8]), (2, b"6.1.0"), (3, b"#1 SMP"), (4, b"aarch64"), (5, b"(none)")] {
            put_str(u + 65 * i, s);
        }
        0
    }

    fn imp_gethostname[c](name: u64, len: usize) -> i32 {
        match unsafe { gethostname(slice_mut::<u8>(name, len).as_mut_ptr(), len) } {
            0 => 0,
            _ => fail(c, ENAMETOOLONG),
        }
    }

    fn imp_getpid() -> i32 {
        crate::fork::pid()
    }

    fn imp_getuid | imp_geteuid() -> u32 {
        unsafe { getuid() }
    }

    fn imp_getgid | imp_getegid() -> u32 {
        unsafe { getgid() }
    }

    fn imp_getresuid(r: u64, e: u64, s: u64) -> i32 {
        for p in [r, e, s] {
            wr(p, unsafe { getuid() });
        }
        0
    }

    fn imp_getresgid(r: u64, e: u64, s: u64) -> i32 {
        for p in [r, e, s] {
            wr(p, unsafe { getgid() });
        }
        0
    }

    fn imp_getpwuid[c](uid: u32) -> u64 {
        static PW: Lock<u64> = Lock::new(0);
        PW.with(|pw| {
            if *pw == 0 {
                *pw = malloc(48 + 512);
            }
            match *pw != 0 && passwd(uid, *pw, *pw + 48, 512).is_ok() {
                true => *pw,
                false => {
                    set_errno(c, ENOMEM);
                    0
                }
            }
        })
    }

    fn imp_getpwuid_r(uid: u32, pw: u64, buf: u64, len: usize, out: u64) -> i32 {
        match passwd(uid, pw, buf, len) {
            Ok(()) => {
                wr(out, pw);
                0
            }
            Err(e) => {
                wr(out, 0u64);
                e
            }
        }
    }

    // RLIMIT_STACK is glibc's default, RLIMIT_NOFILE a common soft limit, the rest unlimited
    fn imp_getrlimit[c](res: i32, out: u64) -> i32 {
        let (cur, max) = match res {
            3 => (STACK as u64, u64::MAX),
            7 => (1024, 4096),
            0..16 => (u64::MAX, u64::MAX),
            _ => return fail(c, EINVAL),
        };
        wr(out, cur);
        wr(out + 8, max);
        0
    }

    fn imp_setrlimit[c](res: i32, _limit: u64) -> i32 {
        match res {
            0..16 => 0,
            _ => fail(c, EINVAL),
        }
    }

    fn imp_setsid[c]() -> i32 {
        fail(c, EPERM)
    }

    // Only the game's background save forks. A browser tab starts no other program.
    fn imp_fork[c]() -> i32 {
        let r = crate::fork::fork(c);
        or(c, r, -1)
    }

    fn imp_vfork | imp_execl[c]() -> i32 {
        fail(c, ENOSYS)
    }

    // The game restarts itself with execv: a page reloads, starting it with the new arguments.
    fn imp_execv[c](_path: u64, argv: u64) -> i32 {
        let args: Vec<usize> = (0..)
            .map(|i| rd::<u64>(argv + 8 * i) as usize)
            .take_while(|&a| a != 0)
            .chain([0])
            .collect();
        match unsafe { game_restart(args.as_ptr()) } {
            0 => fail(c, ENOSYS),
            _ => quit(0),
        }
    }

    fn imp_popen[c](_cmd: u64, _mode: u64) -> u64 {
        set_errno(c, ENOSYS);
        0
    }

    fn imp_pclose[c](_f: u64) -> i32 {
        fail(c, ECHILD)
    }

    fn imp_waitpid[c](pid: i32, status: u64, options: i32) -> i32 {
        or(c, crate::fork::wait(pid, status, options), -1)
    }

    fn imp_posix_spawnp() -> i32 {
        ENOSYS
    }

    fn imp_posix_spawn_file_actions_init
        | imp_posix_spawn_file_actions_destroy
        | imp_posix_spawn_file_actions_addclose
        | imp_posix_spawn_file_actions_adddup2
        | imp_posix_spawn_file_actions_addopen
        | imp_posix_spawn_file_actions_addchdir_np
        | imp_posix_spawnattr_init
        | imp_posix_spawnattr_destroy() -> i32 {
        0
    }

    fn imp___register_atfork(_prepare: u64, _parent: u64, _child: u64, _dso: u64) -> i32 {
        0
    }

    fn imp_getcontext | imp_setcontext[c]() -> i32 {
        fail(c, ENOSYS)
    }

    fn imp_makecontext(_u: u64, _f: u64, _argc: i32) {}

    fn imp_shmget | imp_shmdt | imp_shmctl[c]() -> i32 {
        fail(c, ENOSYS)
    }

    fn imp_shmat[c]() -> u64 {
        set_errno(c, ENOSYS);
        u64::MAX
    }
}
