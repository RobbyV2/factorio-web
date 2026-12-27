// What the sprite loader takes from each image, recorded at build time so that no PNG is decoded.
use crate::fs::{self, sys};
use crate::game::{accesses, has, holds, is, mapped};
use crate::start::context;
use crate::sync::futex;
use crate::*;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::sync::atomic::AtomicU32;

unsafe extern "C" {
    fn pthread_self() -> usize;
}

syms! {
    DIRECTORY = "_ZTV16DirectoryPackage",
    DECODE = "_ZN13SpriteLoaders4loadERK8FileDatabSt17basic_string_viewIcSt11char_traitsIcEE",
    CROP = "_Z23calculateSpriteCropRectR12MemoryBitmapRK18SpriteRegistrationR10SpriteCropb",
    MINIMAL = "_ZN23SpriteRegistrationGroup17loadInMinimalModeEv",
}

const FILE: &[u8] = b"/usr/share/factorio/sprites";
const VOLUME: usize = 8 << 20;
const HEAD: usize = 40;

// MemoryBitmap: width, height, pixels, its size twice, bottom-up
type Head = [u8; HEAD];
type Key = [u64; 2];

fn width(h: &Head) -> u32 {
    u32::from_le_bytes(h[..4].try_into().unwrap())
}
fn bytes(h: &Head) -> u64 {
    u64::from(width(h)) * u64::from(u32::from_le_bytes(h[4..8].try_into().unwrap())) * 4
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Op {
    key: Key,
    at: u32,
    len: u32,
}

#[derive(Clone, Copy)]
struct Source {
    // pixels: the blob's digest
    head: Head,
    flag: u32,
    volume: u32,
    at: u32,
    ops: u32,
    len: u32,
}

struct Bitmap {
    head: Head,
    flag: u32,
    pixels: u64,
    path: Vec<u8>,
    blob: Vec<u64>,
    ops: u32,
    decoded: bool,
}

impl Bitmap {
    fn has(&self, p: u64) -> bool {
        (self.pixels..self.pixels + bytes(&self.head)).contains(&p)
    }

    fn answer(&self, key: &Key) -> Option<(u64, usize)> {
        let ops = slice::<Op>(addr(self.blob.as_ptr()), self.ops as usize);
        let i = ops.binary_search_by(|o| o.key.cmp(key)).ok()?;
        let at = addr(self.blob.as_ptr()) + u64::from(ops[i].at);
        Some((at, ops[i].len as usize))
    }
}

struct Recorded {
    path: Vec<u8>,
    head: Head,
    flag: u32,
    ops: Option<BTreeMap<Key, Vec<u8>>>,
}

#[derive(Default)]
struct State {
    volumes: BTreeMap<u32, i32>,
    sources: BTreeMap<Vec<u8>, Source>,
    recorded: Option<Vec<Recorded>>,
    misses: u32,
    loading: Vec<usize>,
    array: Option<(u64, u64, bool)>,
    live: Vec<Bitmap>,
}
static STATE: Lock<Option<State>> = Lock::new(None);
static LIVE: AtomicU32 = AtomicU32::new(0);

fn state<R>(f: impl FnOnce(&mut State) -> R) -> R {
    STATE.with(|s| f(s.get_or_insert_with(State::default)))
}

fn file(name: &[u8]) -> Option<i32> {
    let fd = unsafe { sys::open([name, b"\0"].concat().as_ptr().cast(), 0, 0) };
    (fd >= 0).then_some(fd)
}

fn volume(index: &[u8], n: u32) -> Vec<u8> {
    [index, alloc::format!(".{n:02}").as_bytes()].concat()
}

fn digest(bytes: &[u8]) -> u64 {
    let (words, rest) = bytes.as_chunks();
    let mut last = [0; 8];
    last[..rest.len()].copy_from_slice(rest);
    let mut lanes = [1, 2, 3, 4];
    for block in words.chunks(4).chain([&[last][..]]) {
        for (h, w) in lanes.iter_mut().zip(block) {
            *h = (*h ^ u64::from_le_bytes(*w))
                .wrapping_mul(0x9fb2_1c65_1e98_df25)
                .rotate_left(29);
        }
    }
    let [a, b, c, d] = lanes;
    a ^ b.rotate_left(17) ^ c.rotate_left(31) ^ d.rotate_left(47)
}

#[unsafe(no_mangle)]
extern "C" fn record_digest(at: *const u8, len: u32) -> u64 {
    digest(slice(addr(at), len as usize))
}

pub(crate) fn checked(name: &[u8]) -> Option<Vec<u8>> {
    let mut data = fs::load(name).ok()?;
    let sum = u64::from_le_bytes(*data.first_chunk()?);
    data.drain(..8);
    (digest(&data) == sum).then_some(data)
}

crate::switches! { RECORDED = "recorded-sprites" }

fn open() -> Option<BTreeMap<Vec<u8>, Source>> {
    if !RECORDED.on() {
        return None;
    }
    let index = checked(variable(c"SPRITES").unwrap_or(FILE))?;
    let mut rest = &index[..];
    let mut sources = BTreeMap::new();
    while let Some((words, tail)) = rest.split_at_checked(24 + HEAD) {
        let word = |i: usize| u32::from_le_bytes(words[4 * i..4 * i + 4].try_into().unwrap());
        let head = words[24..].try_into().unwrap();
        let (path, tail) = tail.split_at_checked(word(0) as usize)?;
        sources.insert(
            path.to_vec(),
            Source {
                head,
                volume: word(1),
                at: word(2),
                ops: word(3),
                len: word(4),
                flag: word(5),
            },
        );
        rest = tail;
    }
    Some(sources)
}

fn blob(source: &Source) -> Option<Vec<u64>> {
    let fd = match state(|s| s.volumes.get(&source.volume).copied()) {
        Some(fd) => fd,
        None => {
            let index = variable(c"SPRITES").unwrap_or(FILE);
            let fd = file(&volume(index, source.volume))?;
            let kept = state(|s| *s.volumes.entry(source.volume).or_insert(fd));
            if kept != fd {
                unsafe { sys::close(fd) };
            }
            kept
        }
    };
    let mut blob = alloc::vec![0u64; (source.len as usize).div_ceil(8)];
    let mut rest = slice_mut::<u8>(addr(blob.as_mut_ptr()), size_of_val(&blob[..]));
    let mut at = i64::from(source.at);
    while !rest.is_empty() {
        match fs::read(fd, rest, Some(at)) {
            Ok(n) if n > 0 => {
                rest = &mut rest[n..];
                at += n as i64;
            }
            _ => return None,
        }
    }
    let sum = digest(slice(addr(blob.as_ptr()), size_of_val(&blob[..])));
    (source.head[8..16] == sum.to_le_bytes()).then_some(blob)
}

fn layout_known() -> bool {
    const EDIT: &str = "ParallelSpriteLoader";
    let fields = [
        (&CROP, 0x7940_6020),
        (&CROP, 0x7940_a020),
        (&CROP, 0x3941_6c20),
        (&MINIMAL, 0xf940_1800),
    ];
    has(EDIT, &[&DECODE])
        && holds(
            EDIT,
            "2.1's sprite fields",
            fields
                .iter()
                .all(|&(f, load)| !accesses(f, 0xffff_ffe0, load).is_empty()),
        )
}

fn ready() {
    static READY: AtomicU32 = AtomicU32::new(0);
    if let Err(at) = READY.compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire) {
        if at == 1 {
            while READY.load(Ordering::Acquire) == 1 {
                let _ = futex::wait(&READY, 1, None);
            }
        }
        return;
    }
    match (layout_known(), variable(c"RECORD_SPRITES")) {
        (false, _) => {}
        (true, Some(_)) => state(|s| s.recorded = Some(Vec::new())),
        (true, None) => {
            let found = open().unwrap_or_default();
            state(|s| s.sources = found);
        }
    }
    READY.store(2, Ordering::Release);
    futex::wake(&READY, u32::MAX);
}

fn data() -> &'static [u8] {
    variable(c"SPRITES_DATA").unwrap_or(b"/usr/share/factorio/")
}

// A DirectoryPackage keeps its directory at 0x40.
fn game_file(package_path: u64) -> Option<Vec<u8>> {
    let package = rd::<u64>(package_path);
    if !is(package, &DIRECTORY) {
        return None;
    }
    let text = |at: u64| {
        let [p, n]: [u64; 2] = rd(at);
        mapped(p, n).then(|| slice::<u8>(p, n as usize))
    };
    [text(package + 0x40)?, b"/", text(package_path + 8)?]
        .concat()
        .strip_prefix(data())
        .map(<[u8]>::to_vec)
}

fn add(s: &mut State, b: Bitmap) {
    s.live.push(b);
    LIVE.store(s.live.len() as u32, Ordering::Release);
}

// Other data can take a freed bitmap's address.
pub(crate) fn freed(p: u64) {
    if LIVE.load(Ordering::Acquire) != 0 {
        let gone = state(|s| {
            let i = s.live.iter().position(|b| b.pixels == p)?;
            LIVE.store(s.live.len() as u32 - 1, Ordering::Release);
            Some(s.live.swap_remove(i))
        });
        drop(gone);
    }
}

macro_rules! loading {
    ($($symbol:literal $name:ident;)*) => {$(
        #[unsafe(export_name = $symbol)]
        extern "C" fn $name(c: &mut Ctx, real: Real) {
            ready();
            let me = unsafe { pthread_self() };
            state(|s| s.loading.push(me));
            let done = catch_call(c, guest_fn(real), &[]);
            state(|s| s.loading.retain(|&t| t != me));
            if done.is_none() {
                rethrow();
            }
        }
    )*};
}
loading! {
    "wrap__ZN20ParallelSpriteLoader16loadInThisThreadER23SpriteRegistrationGroup" load_in_this_thread;
    "wrap__ZNSt6thread11_State_implINS_8_InvokerISt5tupleIJZN13PreloadWorker7computeEvEUlvE_EEEEE6_M_runEv" preload_worker;
}

#[unsafe(export_name = "wrap__ZN12MemoryBitmap12loadFromPathERK11PackagePathb")]
extern "C" fn load_from_path(c: &mut Ctx, real: Real) {
    let (out, package_path, flag) = (c.x[0], c.x[1], c.x[2] as u32 & 1);
    let me = unsafe { pthread_self() };
    let Some(path) = state(|s| s.loading.contains(&me))
        .then(|| game_file(package_path))
        .flatten()
    else {
        return real(c);
    };
    let source = state(|s| s.sources.get(&path).filter(|s| s.flag == flag).copied());
    if let Some((source, blob)) = source.and_then(|s| Some((s, blob(&s)?))) {
        let mut head = source.head;
        let (bitmap, pixels) = (malloc(HEAD), malloc(bytes(&head) as usize));
        if bitmap == 0 || pixels == 0 {
            fatal(format_args!("no memory for a bitmap"));
        }
        head[8..16].copy_from_slice(&pixels.to_le_bytes());
        wr(bitmap, head);
        state(|s| {
            add(
                s,
                Bitmap {
                    head,
                    flag,
                    pixels,
                    path,
                    blob,
                    ops: source.ops,
                    decoded: false,
                },
            )
        });
        wr(out, bitmap);
        return;
    }
    if try_call(c, guest_fn(real), &[]).is_none() || rd::<u64>(out) == 0 {
        return;
    }
    let head: Head = rd(rd(out));
    let pixels = u64::from_le_bytes(head[8..16].try_into().unwrap());
    state(|s| {
        if let Some(r) = &mut s.recorded {
            r.push(Recorded {
                path: path.clone(),
                head,
                flag,
                ops: Some(BTreeMap::new()),
            });
            add(
                s,
                Bitmap {
                    head,
                    flag,
                    pixels,
                    path,
                    blob: Vec::new(),
                    ops: 0,
                    decoded: true,
                },
            );
        }
    });
}

// Has to run before anything else reads a bitmap's pixels.
pub(crate) fn decode(p: u64) {
    if LIVE.load(Ordering::Acquire) == 0 {
        return;
    }
    let bitmap = state(|s| {
        let b = s.live.iter_mut().find(|b| b.has(p))?;
        if let Some(r) = &mut s.recorded {
            r.iter_mut().find(|r| r.path == b.path)?.ops = None;
        }
        if core::mem::replace(&mut b.decoded, true) {
            return None;
        }
        let bitmap = (b.pixels, bytes(&b.head), b.flag, b.path.clone());
        // With other graphics settings no image matches.
        s.misses += 1;
        if s.misses == 8 {
            s.sources.clear();
        }
        Some(bitmap)
    });
    let Some((pixels, len, flag, path)) = bitmap else {
        return;
    };
    let png = fs::load(&[data(), &path[..]].concat())
        .unwrap_or_else(|e| fatal(format_args!("reading a sprite: errno {e}")));
    let file = [addr(png.as_ptr()), png.len() as u64, 0];
    let (mut out, c) = (0u64, context());
    let (x, v) = (c.x, c.v);
    call(
        c,
        DECODE.get(),
        &[
            addr(&raw mut out),
            addr(file.as_ptr()),
            flag.into(),
            3,
            addr(b"png".as_ptr()),
        ],
    );
    (c.x, c.v) = (x, v);
    let from = rd::<u64>(out + 8);
    slice_mut::<u8>(pixels, len as usize).copy_from_slice(slice(from, len as usize));
    free(from);
    free(out);
}

fn record(p: u64, key: Key, out: &[u8]) {
    state(|s| {
        if let Some(b) = s.live.iter().find(|b| b.has(p))
            && let Some(r) = s.recorded.iter_mut().flatten().find(|r| r.path == b.path)
            && let Some(ops) = &mut r.ops
        {
            ops.insert(key, out.to_vec());
        }
    });
}

enum Found {
    Answer(u64, usize),
    Record(u64),
    Nothing,
}

fn find(p: u64, key: Option<Key>) -> Found {
    if LIVE.load(Ordering::Acquire) == 0 {
        return Found::Nothing;
    }
    state(|s| {
        let b = s.live.iter().find(|b| b.has(p))?;
        Some(match key.and_then(|k| b.answer(&k)) {
            Some((at, len)) => Found::Answer(at, len),
            None if s.recorded.is_some() && key.is_some() => Found::Record(b.pixels),
            None => Found::Nothing,
        })
    })
    .unwrap_or(Found::Nothing)
}

#[unsafe(export_name = "wrap__Z23calculateSpriteCropRectR12MemoryBitmapRK18SpriteRegistrationR10SpriteCropb")]
extern "C" fn calculate_sprite_crop_rect(c: &mut Ctx, real: Real) {
    let [bitmap, sprite, out, all, ..] = c.x;
    let pixels = rd::<u64>(bitmap + 8);
    let whole = rd::<u16>(sprite + 0x50) & 1 << 10 != 0;
    let any = rd::<u8>(sprite + 0x5b) != 0;
    let flags = (all & 1) | (u64::from(whole) << 1) | (u64::from(any) << 2);
    let key = [rd(sprite + 0x30), (1 << 63) | flags];
    match find(pixels, Some(key)) {
        Found::Answer(at, len) => slice_mut::<u8>(out, len).copy_from_slice(slice(at, len)),
        Found::Record(p) => {
            if try_call(c, guest_fn(real), &[]).is_some() {
                record(p, key, slice(out, 20));
            }
        }
        Found::Nothing => {
            decode(pixels);
            real(c)
        }
    }
}

#[unsafe(export_name = "wrap__ZN10BitmapUtil24copyWithDuplicatedBorderEjjjjPhi12BitmapFormatPKhiS1_NS_16ConversionOptionE")]
extern "C" fn copy_with_duplicated_border(c: &mut Ctx, real: Real) {
    let [w, h, scale, border, to, pitch, format, from, ..] = c.x;
    let [w, h, scale, border, pitch, format] =
        [w, h, scale, border, pitch, format].map(|v| u64::from(v as u32));
    let [stride, source, option] = [0, 8, 16].map(|i| u64::from(rd::<u32>(c.sp + i)));
    let place = state(|s| {
        if let Some(b) = s.live.iter().find(|b| b.has(from)) {
            let whole = stride == u64::from(width(&b.head)) * 4;
            return Some((b.pixels, from - b.pixels, whole, false));
        }
        let (pixels, turn, _) = s.array.as_mut()?;
        *turn += 1;
        Some((*pixels, *turn, stride == w * 4, true))
    });
    let Some((pixels, place, whole, array)) = place else {
        return real(c);
    };
    let small = w < 1 << 16
        && h < 1 << 16
        && scale < 1 << 8
        && border < 1 << 4
        && source < 1 << 4
        && format < 1 << 4;
    let key = (whole && small && option < 2).then(|| {
        [
            place | (w << 32) | (h << 48),
            pitch
                | (scale << 32)
                | (border << 40)
                | (source << 44)
                | (format << 48)
                | (option << 52)
                | (u64::from(array) << 53),
        ]
    });
    match find(pixels, key) {
        Found::Answer(at, len) => slice_mut::<u8>(to, len).copy_from_slice(slice(at, len)),
        Found::Record(_) => {
            // Written bytes are those on which two runs over different fills agree.
            let len = (pitch * (h.div_ceil(scale) + 2 * border)) as usize;
            let (x, mut runs) = (c.x, [0xaau8, 0x55].map(|b| alloc::vec![b; len]));
            for run in &mut runs {
                c.x = x;
                c.x[4] = addr(run.as_mut_ptr());
                real(c);
            }
            let [a, b] = &runs;
            let n = a.iter().zip(b).take_while(|(a, b)| a == b).count();
            assert!(
                a[n..].iter().all(|&b| b == 0xaa),
                "a sprite copy leaves gaps in its rows"
            );
            slice_mut::<u8>(to, n).copy_from_slice(&a[..n]);
            record(pixels, key.unwrap(), &a[..n]);
        }
        Found::Nothing if array => state(|s| {
            if let Some((.., missed)) = &mut s.array {
                *missed = true;
            }
        }),
        Found::Nothing => {
            decode(pixels);
            real(c)
        }
    }
}

#[unsafe(export_name = "wrap__ZN12AtlasBuilder15loadSpriteArrayESt17basic_string_viewIcSt11char_traitsIcEERK12MemoryBitmapR16MemoryBitmapData")]
extern "C" fn sprite_array(c: &mut Ctx, real: Real) {
    let (x, pixels) = (c.x, rd::<u64>(c.x[3] + 8));
    state(|s| {
        let recording = s.recorded.is_some();
        let ours = |b: &Bitmap| b.has(pixels) && (recording || !b.decoded);
        s.array = s.live.iter().any(ours).then_some((pixels, 0, false));
    });
    let done = catch_call(c, guest_fn(real), &[]);
    let array = state(|s| s.array.take());
    if done.is_none() {
        return rethrow();
    }
    if array.is_some_and(|(.., missed)| missed) {
        decode(pixels);
        let made = rd::<u64>(x[0]);
        call(c, rd(rd::<u64>(made) + 8), &[made]);
        c.x = x;
        real(c)
    }
}

macro_rules! decoding {
    ($($symbol:literal $name:ident $bitmap:expr;)*) => {$(
        #[unsafe(export_name = $symbol)]
        extern "C" fn $name(c: &mut Ctx, real: Real) {
            let bitmap: fn(&Ctx) -> u64 = $bitmap;
            match bitmap(c) {
                0 => {}
                b => decode(rd(b + 8)),
            }
            real(c)
        }
    )*};
}
decoding! {
    "wrap__ZN12AtlasBuilder25createSignedDistanceFieldER11VideoBitmapRK18SpriteRegistrationRK12MemoryBitmapjjR16MemoryBitmapData"
        signed_distance_field |c| c.x[2];
    "wrap__ZNK23SpriteRegistrationGroup23checkUsedSpriteSectionsEv" used_sprite_sections |c| rd(c.x[0] + 0x30);
    "wrap__ZN23SpriteRegistrationGroup17loadInMinimalModeEv" minimal_mode |c| rd(c.x[0] + 0x30);
}

pub(crate) fn release() {
    let left = |s: &mut State| s.live.iter().find(|b| !b.decoded).map(|b| b.pixels);
    while let Some(p) = state(left) {
        decode(p);
    }
    state(|s| {
        s.live.clear();
        LIVE.store(0, Ordering::Release);
    });
}

pub(crate) fn finish() {
    let recorded = state(|s| {
        s.sources.clear();
        for fd in core::mem::take(&mut s.volumes).into_values() {
            unsafe { sys::close(fd) };
        }
        s.recorded.take()
    });
    let Some(file) = variable(c"RECORD_SPRITES") else {
        return;
    };
    // This run's order depends on its threads.
    let reads = variable(c"READS").and_then(|f| fs::load(f).ok());
    let reads = reads.unwrap_or_default();
    let lines = reads.split(|&b| b == b'\n').enumerate();
    let rank: BTreeMap<_, _> = lines.map(|(i, path)| (path, i)).collect();
    let mut recorded = recorded.unwrap_or_default();
    recorded.sort_by_cached_key(|r| {
        let rank = rank.get(&r.path[..]).copied();
        (rank.unwrap_or(usize::MAX), r.path.clone())
    });
    let save = |name: &[u8], data: &[u8]| {
        fs::save(name, data, false)
            .unwrap_or_else(|e| fatal(format_args!("writing the sprite cache: errno {e}")))
    };
    let (mut index, mut data, mut number) = (Vec::new(), Vec::new(), 0u32);
    for Recorded {
        path,
        head,
        flag,
        ops,
    } in &recorded
    {
        let Some(ops) = ops else { continue };
        let mut table: Vec<u64> = Vec::new();
        let mut outputs: Vec<u8> = Vec::new();
        for (key, out) in ops {
            let at = ops.len() * size_of::<Op>() + outputs.len();
            table.extend([key[0], key[1], at as u64 | ((out.len() as u64) << 32)]);
            outputs.extend_from_slice(out);
        }
        let len = size_of_val(&table[..]) + outputs.len();
        if !data.is_empty() && data.len() + len > VOLUME {
            save(&volume(file, number), &data);
            data.clear();
            number += 1;
        }
        for v in [
            path.len(),
            number as usize,
            data.len(),
            ops.len(),
            len,
            *flag as usize,
        ] {
            index.extend_from_slice(&(v as u32).to_le_bytes());
        }
        let at = data.len();
        data.extend(table.iter().flat_map(|v| v.to_le_bytes()));
        data.extend_from_slice(&outputs);
        data.resize(data.len().next_multiple_of(8), 0);
        let sum = digest(&data[at..]);
        index.extend([&head[..8], &sum.to_le_bytes(), &head[16..]].concat());
        index.extend_from_slice(path);
    }
    if !data.is_empty() {
        save(&volume(file, number), &data);
    }
    let sum = digest(&index);
    save(file, &[&sum.to_le_bytes()[..], &index].concat());
}
