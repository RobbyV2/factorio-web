use super::*;
use crate::geometry::SpriteRun;
use alloc::collections::BTreeSet;
use core::sync::atomic::AtomicBool;

const TRIANGLES: u32 = 4;
const FLOAT: u32 = 0x1406;
const STRIDE: usize = 24;

crate::switches! { REMEMBERED = "remembered-sprite-inputs" }

// lets GL calls without pending work skip the lock
static PENDING: AtomicBool = AtomicBool::new(false);

// Only these can change without ending a run.
#[derive(Clone, Copy)]
struct Inputs {
    unit: usize,
    quads: Quads,
    vertices: usize,
}

pub(super) struct Sprites {
    inputs: Option<Inputs>,
    run: SpriteRun,
    scratch: Vec<u8>,
    targets: BTreeSet<u32>,
    queries: BTreeSet<u32>,
}

impl Sprites {
    pub(super) const fn new() -> Self {
        Self {
            inputs: None,
            run: SpriteRun {
                textures: [0; 2],
                vertices: 0..0,
                slots: Vec::new(),
            },
            scratch: Vec::new(),
            targets: BTreeSet::new(),
            queries: BTreeSet::new(),
        }
    }

    pub(super) fn usable(&self, texture: u32) -> bool {
        self.queries.is_empty() && !self.targets.contains(&texture)
    }
}

pub(super) fn flush() {
    if PENDING.load(Ordering::Relaxed) {
        STATE.with(State::flush_sprites);
    }
}

impl Vao {
    fn sprite_buffer(&self) -> Option<u32> {
        if self.enabled != 15 || self.shifted || self.attribs[0].buffer == 0 {
            return None;
        }
        let buffer = self.attribs[0].buffer;
        let fields = [
            (2, FLOAT, 0, false, 0),
            (2, FLOAT, 0, false, 8),
            (4, UNSIGNED_BYTE, 1, false, 16),
            (1, UNSIGNED_INT, 0, true, 20),
        ];
        for (a, expected) in self.attribs.iter().zip(fields) {
            if a.buffer != buffer
                || a.divisor != 0
                || a.stride != STRIDE as i32
                || (a.size, a.kind, a.normalized, a.integer, a.offset) != expected
            {
                return None;
            }
        }
        Some(buffer)
    }
}

impl State {
    fn sprite_inputs(&self) -> Option<Inputs> {
        let (_, _, unit) = self.programs.active()?;
        let u = self.units.get(unit)?;
        if !self.sprites.queries.is_empty() || u.sampler == 0 || u.buffer {
            return None;
        }
        let vao = self.vaos.get(&self.vao)?;
        let index = self.buffers.get(&vao.element)?;
        let b = self.buffers.get(&vao.sprite_buffer()?)?;
        if b.stale || b.eager || b.map.1 != 0 || index.stale || index.map.1 != 0 {
            return None;
        }
        Some(Inputs {
            unit,
            quads: index.quads,
            vertices: b.shadow.len() / STRIDE,
        })
    }

    fn sprite(
        &self,
        mode: u32,
        count: i32,
        kind: u32,
        at: usize,
    ) -> Option<(Inputs, u32, Range<usize>)> {
        if mode != TRIANGLES || kind != UNSIGNED_INT || count <= 0 {
            return None;
        }
        let known = self.sprites.inputs.filter(|_| REMEMBERED.on());
        let inputs = known.or_else(|| self.sprite_inputs())?;
        let tex = self.units[inputs.unit].textures[0];
        if tex == 0 || self.sprites.targets.contains(&tex) {
            return None;
        }
        let vertices = inputs.quads.range(at, count as usize)?;
        (vertices.end <= inputs.vertices).then_some((inputs, tex, vertices))
    }

    pub(super) fn queue_sprites(&mut self, mode: u32, count: i32, kind: u32, at: usize) -> bool {
        let Some((inputs, tex, vertices)) = self.sprite(mode, count, kind, at) else {
            self.flush_sprites();
            return false;
        };
        let run = &self.sprites.run;
        if run.vertices.end == vertices.start && !run.is_empty() && run.textures != [tex; 2] {
            let bytes = (vertices.end - run.vertices.start) * STRIDE;
            let scratch = &mut self.sprites.scratch;
            if scratch
                .try_reserve(bytes.saturating_sub(scratch.len()))
                .is_err()
            {
                self.flush_sprites();
                return false;
            }
        }
        if !self.sprites.run.push(tex, vertices.clone()) {
            self.flush_sprites();
            if !self.sprites.run.push(tex, vertices) {
                return false;
            }
        }
        self.sprites.inputs = Some(inputs);
        PENDING.store(true, Ordering::Relaxed);
        true
    }

    pub(super) fn flush_sprites(&mut self) {
        self.flush_pairs();
        self.flush_records();
        PENDING.store(false, Ordering::Relaxed);
    }

    pub(super) fn records_pending(&self) {
        PENDING.store(true, Ordering::Relaxed);
    }

    fn flush_pairs(&mut self) {
        if self.sprites.run.is_empty() {
            return;
        }
        let run = &self.sprites.run;
        let [first, second] = run.textures;
        let vertices = run.vertices.clone();
        let (original, paired, unit) = self.programs.active().unwrap();
        let count = (run.slots.len() * 6) as i32;
        let at = (vertices.start * STRIDE / 4) as P;
        let current = self.units[unit];

        if first != second {
            let vbo = self.vaos[&self.vao].attribs[0].buffer;
            let bytes = vertices.start * STRIDE..vertices.end * STRIDE;
            let b = self.buffers.get_mut(&vbo).unwrap();
            let upload = &mut self.sprites.scratch;
            upload.clear();
            upload.extend_from_slice(&b.shadow[bytes.clone()]);
            run.tag(upload);
            let p = upload.as_mut_ptr().cast();
            // The shadow stays dirty, so any other use restores the untagged bytes.
            b.pending.mark(bytes.clone());
            if !self.pending.contains(&vbo) {
                self.pending.push(vbo);
            }
            self.bind_array(vbo);
            unsafe {
                raw!(BufferSubData(
                    ARRAY_BUFFER,
                    bytes.start as isize,
                    bytes.len() as isize,
                    p
                ));
                raw!(UseProgram(paired));
                raw!(ActiveTexture(TEXTURE0 + program::EXTRA as u32));
                raw!(BindTexture(TEXTURE_2D, second));
                raw!(BindSampler(program::EXTRA as u32, current.sampler));
            }
        } else {
            self.upload_for_draw(Some(vertices.clone()), 0..1);
        }
        unsafe {
            raw!(ActiveTexture(TEXTURE0 + unit as u32));
            raw!(BindTexture(TEXTURE_2D, first));
            (self.draw_range.unwrap())(
                TRIANGLES,
                vertices.start as u32,
                vertices.end as u32 - 1,
                count,
                UNSIGNED_INT,
                at,
            );
            if current.textures[0] != first {
                raw!(BindTexture(TEXTURE_2D, current.textures[0]));
            }
            if first != second {
                let saved = self.units.get(program::EXTRA).copied().unwrap_or_default();
                raw!(ActiveTexture(TEXTURE0 + program::EXTRA as u32));
                raw!(BindTexture(TEXTURE_2D, saved.textures[0]));
                let sampler = if saved.buffer { 0 } else { saved.sampler };
                raw!(BindSampler(program::EXTRA as u32, sampler));
                raw!(UseProgram(original));
            }
            raw!(ActiveTexture(TEXTURE0 + self.unit as u32));
        }
        self.sprites.run.clear();
        self.sprites.inputs = None;
    }
}

pub(super) extern "C" fn active_texture(texture: u32) {
    let i = texture.wrapping_sub(TEXTURE0) as usize;
    STATE.with(|s| {
        if i < MAX_UNITS {
            s.unit = i;
            if !s.sprites.run.is_empty() {
                return;
            }
        }
        unsafe { raw!(ActiveTexture(texture)) }
    });
}

pub(super) extern "C" fn bind_texture(target: u32, texture: u32) {
    let queued = STATE.with(|s| {
        if target == TEXTURE_2D
            && texture != 0
            && s.sprites.inputs.is_some_and(|inputs| inputs.unit == s.unit)
        {
            s.unit_at(s.unit).textures[0] = texture;
            return true;
        }
        s.flush_sprites();
        if target == TEXTURE_2D && mesa().is_some() {
            s.records.invalidate(s.unit);
            s.unit_at(s.unit).textures[0] = texture;
        }
        false
    });
    match mesa() {
        _ if queued => {}
        Some(m) => unsafe { (m.BindTexture)(target, texture) },
        None => textures::bind_texture(target, texture),
    }
}

pub(super) extern "C" fn bind_sampler(unit: u32, sampler: u32) {
    let u = unit as usize;
    let same = u < MAX_UNITS
        && STATE.with(|s| {
            if s.unit_at(u).sampler == sampler {
                return true;
            }
            s.flush_sprites();
            if mesa().is_some() {
                s.records.invalidate(u);
                s.unit_at(u).sampler = sampler;
            }
            false
        });
    match mesa() {
        _ if same => {}
        Some(m) => unsafe { (m.BindSampler)(unit, sampler) },
        None => textures::bind_sampler(unit, sampler),
    }
}

pub(super) extern "C" fn delete_samplers(n: i32, samplers: P) {
    STATE.with(|s| {
        for &id in names(n, samplers) {
            s.records.forget(id, true);
        }
        for u in &mut s.units {
            if names(n, samplers).contains(&u.sampler) {
                u.sampler = 0;
            }
        }
    });
    unsafe { raw!(DeleteSamplers(n, samplers)) }
}

pub(super) extern "C" fn delete_textures(n: i32, textures: P) {
    STATE.with(|s| {
        for id in names(n, textures) {
            s.sprites.targets.remove(id);
            s.records.forget(*id, false);
            for u in &mut s.units {
                if u.textures[0] == *id {
                    u.textures[0] = 0;
                }
            }
        }
    });
    match mesa() {
        Some(m) => unsafe { (m.DeleteTextures)(n, textures) },
        None => textures::delete_textures(n, textures),
    }
}

pub(super) extern "C" fn framebuffer_texture_2d(
    target: u32,
    attachment: u32,
    tex_target: u32,
    texture: u32,
    level: i32,
) {
    STATE.with(|s| s.sprites.targets.insert(texture));
    match mesa() {
        Some(m) => unsafe {
            (m.FramebufferTexture2D)(target, attachment, tex_target, texture, level)
        },
        None => textures::framebuffer_texture_2d(target, attachment, tex_target, texture, level),
    }
}

pub(super) extern "C" fn begin_query(target: u32, id: u32) {
    STATE.with(|s| s.sprites.queries.insert(target));
    unsafe { raw!(BeginQuery(target, id)) }
}
pub(super) extern "C" fn end_query(target: u32) {
    STATE.with(|s| s.sprites.queries.remove(&target));
    unsafe { raw!(EndQuery(target)) }
}

pub(super) extern "C" fn enable_vertex_attrib_array(i: u32) {
    STATE.with(|s| s.vaos.entry(s.vao).or_default().enabled |= 1u32.checked_shl(i).unwrap_or(0));
    unsafe { raw!(EnableVertexAttribArray(i)) }
}
pub(super) extern "C" fn disable_vertex_attrib_array(i: u32) {
    STATE.with(|s| s.vaos.entry(s.vao).or_default().enabled &= !1u32.checked_shl(i).unwrap_or(0));
    unsafe { raw!(DisableVertexAttribArray(i)) }
}
