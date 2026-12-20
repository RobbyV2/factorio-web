use super::*;
use crate::geometry::SpriteRun;
use alloc::collections::BTreeSet;
use core::sync::atomic::AtomicBool;

const TRIANGLES: u32 = 4;
const FLOAT: u32 = 0x1406;
const STRIDE: usize = 24;

// The submission thread owns the run. Other GL calls only need the lock
// when there is work to submit before their state changes.
static PENDING: AtomicBool = AtomicBool::new(false);

// Only the texture and active unit can change without ending a run.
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
        if !self.sprites.queries.is_empty() || self.units.get(unit)?.sampler == 0 {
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
        let inputs = self.sprites.inputs.or_else(|| self.sprite_inputs())?;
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

    fn flush_sprites(&mut self) {
        if self.sprites.run.is_empty() {
            return;
        }
        let run = &self.sprites.run;
        let [first, second] = run.textures;
        let vertices = run.vertices.clone();
        let (original, paired, unit) = self.programs.active().unwrap();
        let count = (run.slots.len() * 6) as i32;
        let at = (vertices.start * STRIDE / 4) as P;
        let m = mesa().unwrap();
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
            // Leave the original shadow dirty: any other use or readback
            // restores untagged bytes before observing the buffer.
            b.pending.mark(bytes.clone());
            if !self.pending.contains(&vbo) {
                self.pending.push(vbo);
            }
            self.bind_array(vbo);
            unsafe {
                (m.BufferSubData)(ARRAY_BUFFER, bytes.start as isize, bytes.len() as isize, p);
                (m.UseProgram)(paired);
                (m.ActiveTexture)(TEXTURE0 + program::EXTRA as u32);
                (m.BindTexture)(TEXTURE_2D, second);
                (m.BindSampler)(program::EXTRA as u32, current.sampler);
            }
        } else {
            self.upload_for_draw(Some(vertices.clone()), 0..1);
        }
        unsafe {
            (m.ActiveTexture)(TEXTURE0 + unit as u32);
            (m.BindTexture)(TEXTURE_2D, first);
            (self.draw_range.unwrap())(
                TRIANGLES,
                vertices.start as u32,
                vertices.end as u32 - 1,
                count,
                UNSIGNED_INT,
                at,
            );
            if current.textures[0] != first {
                (m.BindTexture)(TEXTURE_2D, current.textures[0]);
            }
            if first != second {
                let saved = self.units.get(program::EXTRA).copied().unwrap_or_default();
                (m.ActiveTexture)(TEXTURE0 + program::EXTRA as u32);
                (m.BindTexture)(TEXTURE_2D, saved.textures[0]);
                (m.BindSampler)(program::EXTRA as u32, saved.sampler);
                (m.UseProgram)(original);
            }
            (m.ActiveTexture)(TEXTURE0 + self.unit as u32);
        }
        self.sprites.run.clear();
        self.sprites.inputs = None;
        PENDING.store(false, Ordering::Relaxed);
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
        unsafe { (mesa().unwrap().ActiveTexture)(texture) }
    });
}

pub(super) extern "C" fn bind_texture(target: u32, texture: u32) {
    STATE.with(|s| {
        if target == TEXTURE_2D
            && texture != 0
            && s.sprites.inputs.is_some_and(|inputs| inputs.unit == s.unit)
        {
            s.unit_at(s.unit).textures[0] = texture;
            return;
        }
        s.flush_sprites();
        if target == TEXTURE_2D {
            s.unit_at(s.unit).textures[0] = texture;
        }
        unsafe { (mesa().unwrap().BindTexture)(target, texture) }
    })
}

pub(super) extern "C" fn bind_sampler(unit: u32, sampler: u32) {
    STATE.with(|s| {
        let u = unit as usize;
        if u < MAX_UNITS {
            if s.unit_at(u).sampler == sampler {
                return;
            }
            s.flush_sprites();
            s.unit_at(u).sampler = sampler;
        }
        unsafe { (mesa().unwrap().BindSampler)(unit, sampler) }
    })
}

pub(super) extern "C" fn delete_samplers(n: i32, samplers: P) {
    STATE.with(|s| {
        for u in &mut s.units {
            if names(n, samplers).contains(&u.sampler) {
                u.sampler = 0;
            }
        }
    });
    unsafe { (mesa().unwrap().DeleteSamplers)(n, samplers) }
}

pub(super) extern "C" fn delete_textures(n: i32, textures: P) {
    STATE.with(|s| {
        for id in names(n, textures) {
            s.sprites.targets.remove(id);
            for u in &mut s.units {
                if u.textures[0] == *id {
                    u.textures[0] = 0;
                }
            }
        }
    });
    unsafe { (mesa().unwrap().DeleteTextures)(n, textures) }
}

pub(super) extern "C" fn framebuffer_texture_2d(
    target: u32,
    attachment: u32,
    tex_target: u32,
    texture: u32,
    level: i32,
) {
    STATE.with(|s| s.sprites.targets.insert(texture));
    unsafe {
        (mesa().unwrap().FramebufferTexture2D)(target, attachment, tex_target, texture, level)
    }
}

pub(super) extern "C" fn begin_query(target: u32, id: u32) {
    STATE.with(|s| s.sprites.queries.insert(target));
    unsafe { (mesa().unwrap().BeginQuery)(target, id) }
}
pub(super) extern "C" fn end_query(target: u32) {
    STATE.with(|s| s.sprites.queries.remove(&target));
    unsafe { (mesa().unwrap().EndQuery)(target) }
}

pub(super) extern "C" fn enable_vertex_attrib_array(i: u32) {
    STATE.with(|s| s.vaos.entry(s.vao).or_default().enabled |= 1u32.checked_shl(i).unwrap_or(0));
    unsafe { (mesa().unwrap().EnableVertexAttribArray)(i) }
}
pub(super) extern "C" fn disable_vertex_attrib_array(i: u32) {
    STATE.with(|s| s.vaos.entry(s.vao).or_default().enabled &= !1u32.checked_shl(i).unwrap_or(0));
    unsafe { (mesa().unwrap().DisableVertexAttribArray)(i) }
}
