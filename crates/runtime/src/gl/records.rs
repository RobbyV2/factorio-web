// Sprites as one record each: the vertex shader makes the four corners, the fragment shader picks the atlas.
use super::*;

const UNIT: u32 = 8;
const ATLASES: usize = 8;
const RECORD: usize = 40;
const ROOM: usize = 8 << 20;
const TRIANGLES: u32 = 4;
const STREAM_DRAW: u32 = 0x88E0;
const STATIC_DRAW: u32 = 0x88E4;
const FLOAT: u32 = 0x1406;

pub(super) type Instanced = unsafe extern "C" fn(u32, i32, u32, P, i32, u32);

pub(super) struct Records {
    pub(super) instanced: Option<Instanced>,
    program: Option<Program>,
    failed: bool,
    vao: u32,
    buffer: u32,
    at: usize,
    // what the units from UNIT on hold; the game has no use for them
    bound: [(u32, u32); ATLASES],
}

#[derive(Clone, Copy)]
struct Program {
    name: u32,
    block: u32,
    lut: i32,
    // unit of the lookup table and binding of the block, as the game's program has them
    set: (i32, u32),
}

impl Records {
    pub(super) const fn new() -> Self {
        Self {
            instanced: None,
            program: None,
            failed: false,
            vao: 0,
            buffer: 0,
            at: 0,
            bound: [(0, 0); ATLASES],
        }
    }

    pub(super) fn invalidate(&mut self, unit: usize) {
        if let Some(b) = self.bound.get_mut(unit.wrapping_sub(UNIT as usize)) {
            *b = (u32::MAX, u32::MAX);
        }
    }

    pub(super) fn forget(&mut self, name: u32, sampler: bool) {
        for b in &mut self.bound {
            if name == if sampler { b.1 } else { b.0 } {
                *b = (u32::MAX, u32::MAX);
            }
        }
    }
}

unsafe extern "C" {
    static gl_records: [*const c_char; 2];
}

#[unsafe(no_mangle)]
pub extern "C" fn sprite_records_enabled() -> bool {
    mesa().is_some()
}

// With the program in use.
unsafe fn set_atlases(name: u32) {
    for (i, atlas) in [
        c"atlas0", c"atlas1", c"atlas2", c"atlas3", c"atlas4", c"atlas5", c"atlas6", c"atlas7",
    ]
    .into_iter()
    .enumerate()
    {
        unsafe {
            let at = raw!(GetUniformLocation(name, atlas.as_ptr() as P));
            raw!(Uniform1i(at, UNIT as i32 + i as i32));
        }
    }
}

fn build() -> Option<Program> {
    unsafe {
        if gl_records.iter().any(|s| s.is_null()) {
            return None;
        }
        let name = raw!(CreateProgram());
        if name == 0 {
            return None;
        }
        let mut shaders = [0; 2];
        for (i, kind) in [0x8B31, 0x8B30].into_iter().enumerate() {
            let shader = raw!(CreateShader(kind));
            let source = gl_records[i];
            raw!(ShaderSource(
                shader,
                1,
                (&raw const source).cast_mut().cast(),
                null_mut()
            ));
            raw!(CompileShader(shader));
            raw!(AttachShader(name, shader));
            shaders[i] = shader;
        }
        raw!(LinkProgram(name));
        for shader in shaders {
            raw!(DetachShader(name, shader));
            raw!(DeleteShader(shader));
        }
        let mut ok = 0i32;
        raw!(GetProgramiv(name, 0x8B82, (&raw mut ok).cast()));
        let block = raw!(GetUniformBlockIndex(name, c"vsConstants".as_ptr() as P));
        if ok == 0 || block == u32::MAX {
            let mut log = [0u8; 1000];
            let mut len = 0i32;
            raw!(GetProgramInfoLog(
                name,
                1000,
                (&raw mut len).cast(),
                log.as_mut_ptr().cast()
            ));
            _ = crate::write(2, b"sprites as records: the program does not link\n");
            _ = crate::write(2, &log[..len.clamp(0, 1000) as usize]);
            raw!(DeleteProgram(name));
            return None;
        }
        raw!(UseProgram(name));
        set_atlases(name);
        let at = |s: &CStr| raw!(GetUniformLocation(name, s.as_ptr() as P));
        Some(Program {
            name,
            block,
            lut: at(c"lut"),
            set: (-1, u32::MAX),
        })
    }
}

// The run the game's thread adds to. It is drawn before any other call to GL.
#[repr(C)]
pub struct Run {
    open: u32,
    count: u32,
    atlases: u32,
    last: u32,
    textures: [u32; ATLASES],
    samplers: [u32; ATLASES],
    keys: [u64; ATLASES],
    records: *const u8,
}

#[unsafe(no_mangle)]
pub static mut sprite_run: Run = Run {
    open: 0,
    count: 0,
    atlases: 0,
    last: 0,
    textures: [0; ATLASES],
    samplers: [0; ATLASES],
    keys: [0; ATLASES],
    records: core::ptr::null(),
};

pub(super) fn flush() {
    if unsafe { sprite_run.open } != 0 {
        STATE.with(State::flush_sprites);
    }
}

// Begins a run behind the sprite the game has just drawn. False: it was drawn by another program.
#[unsafe(no_mangle)]
pub extern "C" fn sprite_run_open(sampler: u32) -> bool {
    STATE.with(|s| {
        let ready = s.records_ready(sampler);
        if ready {
            unsafe { (sprite_run.open, sprite_run.count, sprite_run.atlases) = (1, 0, 0) };
            s.records_pending();
        }
        ready
    })
}

// Draws an open run and begins the next one in the same state.
#[unsafe(no_mangle)]
pub extern "C" fn sprite_run_next() -> bool {
    let open = unsafe { sprite_run.open } != 0;
    if open {
        STATE.with(|s| {
            s.flush_sprites();
            unsafe { (sprite_run.open, sprite_run.count, sprite_run.atlases) = (1, 0, 0) };
            s.records_pending();
        });
    }
    open
}

#[unsafe(no_mangle)]
pub extern "C" fn sprite_run_atlas(texture: u32) -> bool {
    texture != 0 && STATE.with(|s| s.sprites.usable(texture))
}

impl Records {
    // Every declared sampler needs a binding, even if this run uses only one.
    pub(super) fn atlases(&mut self, atlases: &[(u32, u32)]) {
        for (i, have) in self.bound.iter_mut().enumerate() {
            let want = *atlases.get(i).unwrap_or(&atlases[0]);
            let empty = matches!(have.0, 0 | u32::MAX);
            if *have != want && (i < atlases.len() || empty) {
                *have = want;
                unsafe {
                    raw!(ActiveTexture(TEXTURE0 + UNIT + i as u32));
                    raw!(BindTexture(TEXTURE_2D, want.0));
                    raw!(BindSampler(UNIT + i as u32, want.1));
                }
            }
        }
    }
}

impl State {
    // Gives back the units the game uses itself.
    pub(super) fn release_atlases(&mut self) {
        let r = &mut self.records;
        for (i, u) in self
            .units
            .iter()
            .enumerate()
            .skip(UNIT as usize)
            .take(ATLASES)
        {
            if u.textures != [0; 3] || u.sampler != 0 {
                unsafe {
                    raw!(ActiveTexture(TEXTURE0 + i as u32));
                    raw!(BindTexture(TEXTURE_2D, u.textures[0]));
                    raw!(BindSampler(i as u32, if u.buffer { 0 } else { u.sampler }));
                }
                r.bound[i - UNIT as usize] = (u32::MAX, u32::MAX);
            }
        }
    }

    pub(super) fn flush_records(&mut self) {
        let (bytes, textures, samplers) = unsafe {
            let run = &raw mut sprite_run;
            if (*run).open == 0 {
                return;
            }
            (*run).open = 0;
            if (*run).count == 0 {
                return;
            }
            (
                core::slice::from_raw_parts((*run).records, (*run).count as usize * RECORD),
                core::slice::from_raw_parts(
                    (&raw const (*run).textures).cast::<u32>(),
                    (*run).atlases as usize,
                ),
                (*run).samplers,
            )
        };
        self.records(bytes, textures, samplers);
    }

    // Whether the last sprite left a state that records can be drawn with
    fn records_ready(&mut self, sampler: u32) -> bool {
        let Some((original, _, unit)) = self.programs.active() else {
            return false;
        };
        if self.records.instanced.is_none()
            || self.records.failed
            || sampler == 0
            || self.units.get(unit).is_none_or(|u| u.sampler != sampler)
        {
            return false;
        }
        if self.records.program.is_none() {
            self.records.program = build();
            if self.records.program.is_none() {
                self.records.failed = true;
                return false;
            }
            let (mut names, mut elements) = ([0u32; 2], 0u32);
            unsafe {
                raw!(UseProgram(original));
                raw!(GenBuffers(2, names.as_mut_ptr().cast()));
                raw!(GenVertexArrays(1, (&raw mut elements).cast()));
                raw!(BindVertexArray(elements));
                // the order in which the game's quads name their corners
                let quad: [u16; 6] = [0, 1, 2, 2, 1, 3];
                raw!(BindBuffer(ELEMENT_ARRAY_BUFFER, names[1]));
                raw!(BufferData(
                    ELEMENT_ARRAY_BUFFER,
                    12,
                    quad.as_ptr() as P,
                    STATIC_DRAW
                ));
                for i in 0..4 {
                    raw!(EnableVertexAttribArray(i));
                    raw!(VertexAttribDivisor(i, 1));
                }
                self.bind_array(names[0]);
                let stride = RECORD as i32;
                raw!(VertexAttribPointer(0, 4, FLOAT, 0, stride, null_mut()));
                raw!(VertexAttribPointer(1, 4, FLOAT, 0, stride, 16 as P));
                raw!(VertexAttribPointer(2, 4, UNSIGNED_BYTE, 1, stride, 32 as P));
                raw!(VertexAttribIPointer(3, 1, UNSIGNED_INT, stride, 36 as P));
                raw!(BindVertexArray(self.vao));
            }
            (self.records.buffer, self.records.vao) = (names[0], elements);
            unsafe {
                raw!(BufferData(
                    ARRAY_BUFFER,
                    ROOM as isize,
                    null_mut(),
                    STREAM_DRAW
                ))
            };
        }
        !self.records.failed
    }

    fn records(&mut self, bytes: &[u8], textures: &[u32], samplers: [u32; ATLASES]) {
        let Some((original, _, lut, binding)) = self.programs.sprite() else {
            return;
        };
        let Some(program) = &mut self.records.program else {
            return;
        };
        unsafe {
            raw!(UseProgram(program.name));
            if program.set != (lut, binding) {
                program.set = (lut, binding);
                raw!(Uniform1i(program.lut, lut));
                raw!(UniformBlockBinding(program.name, program.block, binding));
            }
        }
        let mut atlases = [(0, 0); ATLASES];
        for (a, both) in atlases.iter_mut().zip(textures.iter().zip(samplers)) {
            *a = (*both.0, both.1);
        }
        self.records.atlases(&atlases[..textures.len()]);
        let buffer = self.records.buffer;
        self.bind_array(buffer);
        let r = &mut self.records;
        unsafe {
            raw!(BindVertexArray(r.vao));
            if r.at + bytes.len() > ROOM {
                r.at = 0;
            }
            raw!(BufferSubData(
                ARRAY_BUFFER,
                r.at as isize,
                bytes.len() as isize,
                bytes.as_ptr() as P
            ));
            let n = (bytes.len() / RECORD) as i32;
            let Some(draw) = r.instanced else {
                return;
            };
            draw(
                TRIANGLES,
                6,
                UNSIGNED_SHORT,
                null_mut(),
                n,
                (r.at / RECORD) as u32,
            );
            r.at += bytes.len();
            raw!(BindVertexArray(self.vao));
            raw!(UseProgram(original));
        }
        self.release_atlases();
        unsafe {
            raw!(ActiveTexture(TEXTURE0 + self.unit as u32));
        }
    }
}
