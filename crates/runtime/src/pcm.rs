use crate::{Ctx, Real, addr, call, cstr, fs, game, rd, slice, sound, syms, try_call, wr};

syms! {
    VORBIS = "MIX_Decoder_VORBIS",
    CLAMP_SIZE = "MIX_IoClamp_size",
    CLAMP_SEEK = "MIX_IoClamp_seek",
    CLAMP_READ = "MIX_IoClamp_read",
    LOAD = "MIX_LoadAudioWithProperties",
    MEM_SIZE = "mem_size",
    MEM_SEEK = "mem_seek",
    ALLOC = "SDL_malloc_REAL",
    CONST_IO = "SDL_IOFromConstMem_REAL",
    SDL_FREE = "SDL_free_REAL",
    OPEN = "SDL_OpenIO_REAL",
    CLOSE = "SDL_CloseIO_REAL",
    SEEK = "SDL_SeekIO_REAL",
    PROPS = "SDL_CreateProperties_REAL",
    DESTROY = "SDL_DestroyProperties_REAL",
    INIT = "VORBIS_init_audio",
    QUIT = "VORBIS_quit_audio",
    DECODE = "DecodeWholeFile",
}

// The mixer has already chosen the decoder and rewound the stream at this call.
fn return_address() -> Option<u64> {
    let site = LOAD.find()?.checked_add(0x5b8)?;
    (game::mapped(site, 4) && game::calls(site, rd(site), DECODE.find()?)).then_some(site + 4)
}

// Node runs the translated decoder before the game constructors. Check its table first.
pub(crate) fn decode_all(c: &mut Ctx, files: &[u64]) {
    let required = [
        &CONST_IO,
        &SDL_FREE,
        &OPEN,
        &CLOSE,
        &SEEK,
        &PROPS,
        &DESTROY,
        &INIT,
        &QUIT,
        &VORBIS,
        &CLAMP_SIZE,
        &CLAMP_SEEK,
        &CLAMP_READ,
    ];
    if return_address().is_none()
        || required.iter().any(|s| s.find().is_none())
        || !game::mapped(VORBIS.get(), 72)
        || rd::<u64>(VORBIS.get() + 16) != INIT.get()
        || rd::<u64>(VORBIS.get() + 64) != QUIT.get()
    {
        return;
    }
    for &[source, dest] in files.as_chunks::<2>().0 {
        if let Ok(bytes) = fs::load(cstr(source))
            && bytes.starts_with(b"OggS")
        {
            decode(c, &bytes, cstr(dest));
        }
    }
}

fn decode(c: &mut Ctx, bytes: &[u8], dest: &[u8]) {
    let base = addr(bytes.as_ptr());
    let len = bytes.len() as u64;
    let input = call(c, CONST_IO.get(), &[base, len]);
    if input == 0 {
        return;
    }

    // The mixer wraps the input with a second stream for the selected byte range.
    let ops = [
        56,
        CLAMP_SIZE.get(),
        CLAMP_SEEK.get(),
        CLAMP_READ.get(),
        0,
        0,
        0,
    ];
    let mut range = [input, 0, len, 0];
    let io = call(
        c,
        OPEN.get(),
        &[addr(ops.as_ptr()), addr(range.as_mut_ptr())],
    );
    let props = call(c, PROPS.get(), &[]);

    // MIX_Audio's requested device format is replaced with the native sample spec.
    const STEREO_F32: u64 = 0x2_0000_8120;
    let mut audio = [0u64; 13];
    audio[0] = props << 32;
    audio[1] = STEREO_F32;
    audio[2] = 48_000;
    audio[3] = VORBIS.get();
    audio[8..11].fill(u64::MAX);
    let a = addr(audio.as_mut_ptr());
    let ready =
        io != 0 && props != 0 && call(c, INIT.get(), &[io, a + 8, props, a + 64, a + 32]) != 0;
    if ready
        && audio[1] == STEREO_F32
        && audio[2] == 44_100
        && call(c, SEEK.get(), &[io, 0, 0]) == 0
    {
        let data = call(c, DECODE.get(), &[a, io, a + 48]);
        let n = audio[6];
        let mem = rd::<u64>(input + 56);
        // Only cache the EOF state the live path can reproduce.
        if data != 0
            && sound::cacheable(len, n, n)
            && range == [input, 0, len, len]
            && rd::<u32>(io + 64) == 2
            && rd::<u32>(input + 64) == 0
            && mem != 0
            && rd::<[u64; 3]>(mem) == [base, base + len, base + len]
        {
            fs::save(dest, slice(data, n as usize), true).unwrap_or_else(|e| {
                crate::fatal(format_args!("writing decoded audio failed with errno {e}"))
            });
        }
        call(c, SDL_FREE.get(), &[data]);
    }
    if ready {
        call(c, QUIT.get(), &[audio[4]]);
    }
    if props != 0 {
        call(c, DESTROY.get(), &[props]);
    }
    if io != 0 {
        call(c, CLOSE.get(), &[io]);
    }
    call(c, CLOSE.get(), &[input]);
}

unsafe extern "C" {
    fn web_sample(source: *const u8, length: u32, dest: *mut u8, size: u32) -> u32;
}

// SDL_mixer wraps the input in a byte range. Only consume a complete,
// untouched memory stream with the same decoder and format as the build.
struct Input {
    window: u64,
    memory: u64,
    source: *const u8,
    length: u32,
}

impl Input {
    fn find(c: &Ctx) -> Option<Self> {
        let [audio, io, out] = [c.x[0], c.x[1], c.x[2]];
        let valid = |p, n| p != 0 && game::mapped(p, n);
        if !game::known_sound_layout()
            || c.x[30] != return_address()?
            || !valid(audio, 104)
            || out != audio + 48
            || rd::<[u32; 3]>(audio + 8) != [0x8120, 2, 44100]
            || rd::<u64>(audio + 24) != VORBIS.find()?
            || !valid(io, 72)
            || rd::<u32>(io + 64) != 0
            || rd::<[u64; 6]>(io + 8)
                != [
                    CLAMP_SIZE.find()?,
                    CLAMP_SEEK.find()?,
                    CLAMP_READ.find()?,
                    0,
                    0,
                    0,
                ]
        {
            return None;
        }
        let window = rd::<u64>(io + 56);
        if !valid(window, 32) {
            return None;
        }
        let [inner, start, length, pos] = rd::<[u64; 4]>(window);
        // Two functions are named mem_read. The const-memory one follows mem_seek.
        let seek = MEM_SEEK.find()?;
        if start != 0
            || pos != 0
            || !(1..=16 << 20).contains(&length)
            || !valid(inner, 72)
            || rd::<u32>(inner + 64) != 0
            || rd::<[u64; 3]>(inner + 8) != [MEM_SIZE.find()?, seek, seek + 0x70]
        {
            return None;
        }
        let memory = rd::<u64>(inner + 56);
        if !valid(memory, 24) {
            return None;
        }
        let [data, cursor, end] = rd::<[u64; 3]>(memory);
        if !valid(data, length) || cursor != data || end != data + length {
            return None;
        }
        let spans = [
            (addr(c), size_of::<Ctx>() as u64),
            (audio, 104),
            (io, 72),
            (window, 32),
            (inner, 72),
            (memory, 24),
            (data, length),
        ];
        for (i, &(p, size)) in spans.iter().enumerate() {
            if spans[..i].iter().any(|&(q, n)| p < q + n && q < p + size) {
                return None;
            }
        }
        Some(Self {
            window,
            memory,
            source: data as usize as *const u8,
            length: length as u32,
        })
    }
}

#[unsafe(export_name = "wrap_DecodeWholeFile")]
extern "C" fn decode_whole_file(c: &mut Ctx, real: Real) {
    let (Some(input), Some(alloc), Some(free)) = (Input::find(c), ALLOC.find(), SDL_FREE.find())
    else {
        return real(c);
    };
    let n = unsafe { web_sample(input.source, input.length, core::ptr::null_mut(), 0) } as u64;
    let len = u64::from(input.length);
    if !sound::cacheable(len, n, n) {
        return real(c);
    }
    let args = [c.x[0], c.x[1], c.x[2]];
    let Some(p) = try_call(c, alloc, &[n]) else {
        return;
    };
    if p != 0 {
        let copied =
            unsafe { web_sample(input.source, input.length, p as usize as *mut u8, n as u32) };
        if sound::cacheable(len, n, u64::from(copied)) {
            // The read reached EOF on the range, leaving the inner stream ready.
            wr(input.window + 24, len);
            wr(args[1] + 64, 2u32);
            wr(input.memory + 8, addr(input.source) + len);
            wr(args[2], n);
            c.x[0] = p;
            return;
        }
        if try_call(c, free, &[p]).is_none() {
            return;
        }
    }
    c.x[..3].copy_from_slice(&args);
    real(c);
}
