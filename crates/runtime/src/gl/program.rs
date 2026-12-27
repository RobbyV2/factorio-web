use super::*;

pub(super) const EXTRA: usize = 7;
const FRAGMENT_SHADER: u32 = 0x8b30;
const LINK_STATUS: u32 = 0x8b82;

struct Stage {
    source: &'static CStr,
    compiled: bool,
    deleted: bool,
}

struct Pair {
    program: u32,
    original: [i32; 2],
    locations: [i32; 3],
    units: [i32; 2],
    blocks: [u32; 2],
    binding: u32,
}

impl Pair {
    fn valid(&self) -> bool {
        let [tex, lut] = self.units;
        tex != lut && (tex as usize) < EXTRA && (lut as usize) < EXTRA
    }
}

pub(super) struct Programs {
    stages: BTreeMap<u32, Stage>,
    attached: BTreeMap<u32, Vec<u32>>,
    pairs: BTreeMap<u32, Pair>,
    current: u32,
}

impl Programs {
    pub(super) const fn new() -> Self {
        Self {
            stages: BTreeMap::new(),
            attached: BTreeMap::new(),
            pairs: BTreeMap::new(),
            current: 0,
        }
    }

    pub(super) fn source(&mut self, shader: u32, pair: *const u8) {
        if pair.is_null() {
            self.stages.remove(&shader);
            return;
        }
        let source = unsafe { CStr::from_ptr(pair.cast()) };
        self.stages.insert(
            shader,
            Stage {
                source,
                compiled: false,
                deleted: false,
            },
        );
    }

    pub(super) fn active(&self) -> Option<(u32, u32, usize)> {
        let pair = self.pairs.get(&self.current)?;
        pair.valid()
            .then_some((self.current, pair.program, pair.units[0] as usize))
    }

    pub(super) fn sprite(&self) -> Option<(u32, usize, i32, u32)> {
        let (program, _, unit) = self.active()?;
        let pair = self.pairs.get(&program)?;
        Some((program, unit, pair.units[1], pair.binding))
    }

    fn prune(&mut self) {
        self.stages
            .retain(|id, s| !s.deleted || self.attached.values().any(|ids| ids.contains(id)));
    }

    fn unlink(&mut self, program: u32) {
        if let Some(pair) = self.pairs.remove(&program) {
            unsafe { raw!(DeleteProgram(pair.program)) }
        }
    }

    fn link(&self, program: u32) -> Option<Pair> {
        let &[a, b] = self.attached.get(&program)?.as_slice() else {
            return None;
        };
        let stage = |id| {
            self.stages
                .get(&id)
                // Emscripten forgets the name of a deleted shader
                .filter(|s| s.compiled && !s.deleted)
                .map(|s| s.source)
        };
        let (vertex, source) = match (stage(a)?.to_bytes(), stage(b)?.to_bytes()) {
            ([], [_, ..]) => (a, stage(b)?),
            ([_, ..], []) => (b, stage(a)?),
            _ => return None,
        };
        let linked = |p| {
            let mut ok = 0i32;
            unsafe { raw!(GetProgramiv(p, LINK_STATUS, (&raw mut ok).cast())) };
            ok != 0
        };
        if !linked(program) {
            return None;
        }
        let shader = unsafe { raw!(CreateShader(FRAGMENT_SHADER)) };
        if shader == 0 {
            return None;
        }
        let pair = unsafe { raw!(CreateProgram()) };
        if pair == 0 {
            unsafe { raw!(DeleteShader(shader)) };
            return None;
        }
        let src = source.as_ptr();
        unsafe {
            raw!(ShaderSource(
                shader,
                1,
                (&raw const src).cast_mut().cast(),
                null_mut()
            ));
            raw!(CompileShader(shader));
            raw!(AttachShader(pair, vertex));
            raw!(AttachShader(pair, shader));
            raw!(LinkProgram(pair));
            raw!(DetachShader(pair, vertex));
            raw!(DetachShader(pair, shader));
            raw!(DeleteShader(shader));
        }
        if linked(pair) {
            let loc = |p, name: &CStr| unsafe { raw!(GetUniformLocation(p, name.as_ptr() as P)) };
            let original = [loc(program, c"tex1"), loc(program, c"lut")];
            let locations = [loc(pair, c"tex1"), loc(pair, c"lut"), loc(pair, c"atlas2")];
            let blocks = [program, pair]
                .map(|p| unsafe { raw!(GetUniformBlockIndex(p, c"vsConstants".as_ptr() as P)) });
            if !original.contains(&-1) && !locations.contains(&-1) && !blocks.contains(&u32::MAX) {
                return Some(Pair {
                    program: pair,
                    original,
                    locations,
                    units: [0; 2],
                    blocks,
                    binding: 0,
                });
            }
        }
        unsafe { raw!(DeleteProgram(pair)) };
        None
    }
}

pub(super) extern "C" fn compile_shader(shader: u32) {
    unsafe { raw!(CompileShader(shader)) }
    STATE.with(|s| {
        if let Some(stage) = s.programs.stages.get_mut(&shader) {
            stage.compiled = true;
        }
    });
}

pub(super) extern "C" fn attach_shader(program: u32, shader: u32) {
    unsafe { raw!(AttachShader(program, shader)) }
    STATE.with(|s| s.programs.attached.entry(program).or_default().push(shader));
}

pub(super) extern "C" fn detach_shader(program: u32, shader: u32) {
    unsafe { raw!(DetachShader(program, shader)) }
    STATE.with(|s| {
        if let Some(ids) = s.programs.attached.get_mut(&program) {
            ids.retain(|&id| id != shader);
        }
        s.programs.prune();
    });
}

pub(super) extern "C" fn delete_shader(shader: u32) {
    unsafe { raw!(DeleteShader(shader)) }
    STATE.with(|s| {
        if let Some(stage) = s.programs.stages.get_mut(&shader) {
            stage.deleted = true;
            s.programs.prune();
        }
    });
}

pub(super) extern "C" fn link_program(program: u32) {
    unsafe { raw!(LinkProgram(program)) }
    STATE.with(|s| {
        s.programs.unlink(program);
        if let Some(pair) = s.programs.link(program) {
            s.programs.pairs.insert(program, pair);
        }
    });
}

pub(super) extern "C" fn delete_program(program: u32) {
    unsafe { raw!(DeleteProgram(program)) }
    STATE.with(|s| {
        s.programs.unlink(program);
        s.programs.attached.remove(&program);
        s.programs.prune();
    });
}

pub(super) extern "C" fn use_program(program: u32) {
    unsafe { raw!(UseProgram(program)) }
    STATE.with(|s| s.programs.current = program);
}

pub(super) extern "C" fn uniform_1i(location: i32, v: i32) {
    unsafe { raw!(Uniform1i(location, v)) }
    STATE.with(|s| {
        let current = s.programs.current;
        let Some(pair) = s.programs.pairs.get_mut(&current) else {
            return;
        };
        let Some(i) = pair.original.iter().position(|&id| id == location) else {
            return;
        };
        if pair.units[i] == v {
            return;
        }
        pair.units[i] = v;
        if pair.valid() {
            unsafe {
                raw!(UseProgram(pair.program));
                raw!(Uniform1i(pair.locations[0], pair.units[0]));
                raw!(Uniform1i(pair.locations[1], pair.units[1]));
                raw!(Uniform1i(pair.locations[2], EXTRA as i32));
                raw!(UseProgram(current));
            }
        }
    });
}

pub(super) extern "C" fn uniform_block_binding(program: u32, index: u32, binding: u32) {
    unsafe { raw!(UniformBlockBinding(program, index, binding)) }
    STATE.with(|s| {
        if let Some(pair) = s.programs.pairs.get_mut(&program)
            && pair.blocks[0] == index
        {
            pair.binding = binding;
            unsafe { raw!(UniformBlockBinding(pair.program, pair.blocks[1], binding)) }
        }
    });
}
