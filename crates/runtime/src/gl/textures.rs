// What WebGL2 lacks: texture buffers, BGRA, copies between images, readback.
use super::*;
use crate::slice_mut;

const TEXTURE_2D_ARRAY: u32 = 0x8C1A;
const TEXTURE_3D: u32 = 0x806F;
const TEXTURE_WIDTH: u32 = 0x1000;
const TEXTURE_HEIGHT: u32 = 0x1001;
const TEXTURE_DEPTH: u32 = 0x8071;
const TEXTURE_INTERNAL_FORMAT: u32 = 0x1003;
const TEXTURE_COMPRESSED: u32 = 0x86A1;
const TEXTURE_COMPRESSED_IMAGE_SIZE: u32 = 0x86A0;
const TEXTURE_MIN_FILTER: u32 = 0x2801;
const TEXTURE_MAG_FILTER: u32 = 0x2800;
const TEXTURE_WRAP_S: u32 = 0x2802;
const TEXTURE_WRAP_T: u32 = 0x2803;
const TEXTURE_WRAP_R: u32 = 0x8072;
const TEXTURE_BORDER_COLOR: u32 = 0x1004;
const TEXTURE_LOD_BIAS: u32 = 0x8501;
const CLAMP_TO_BORDER: i32 = 0x812D;
const CLAMP_TO_EDGE: i32 = 0x812F;
const NEAREST: i32 = 0x2600;
const READ_FRAMEBUFFER: u32 = 0x8CA8;
const COLOR_BUFFER_BIT: u32 = 0x4000;
const READ_FRAMEBUFFER_BINDING: u32 = 0x8CAA;
const COLOR_ATTACHMENT0: u32 = 0x8CE0;
const RGBA: u32 = 0x1908;
const BGRA: u32 = 0x80E1;
const RGBA_INTEGER: u32 = 0x8D99;
const UNSIGNED_INT_8_8_8_8_REV: u32 = 0x8367;
const UNPACK_ROW_LENGTH: u32 = 0x0CF2;
const UNPACK_SKIP_ROWS: u32 = 0x0CF3;
const UNPACK_SKIP_PIXELS: u32 = 0x0CF4;
const KEPT_BYTES: i32 = 1 << 20;
const PACK_ROW_LENGTH: u32 = 0x0D02;
const PACK_SKIP_ROWS: u32 = 0x0D03;
const PACK_SKIP_PIXELS: u32 = 0x0D04;
const RG32UI: u32 = 0x823C;
const RGBA8: u32 = 0x8058;
const RGBA32UI: u32 = 0x8D70;

fn texture_slot(target: u32) -> Option<usize> {
    match target {
        TEXTURE_2D | TEXTURE_BUFFER => Some(0),
        TEXTURE_2D_ARRAY => Some(1),
        TEXTURE_3D => Some(2),
        _ => None,
    }
}

fn store_slot(pname: u32) -> Option<usize> {
    match pname {
        0x0CF2..=0x0CF5 => Some((pname - 0x0CF2) as usize),
        0x806D | 0x806E => Some((pname - 0x806D) as usize + 4),
        0x0D02..=0x0D05 => Some((pname - 0x0D02) as usize + 6),
        _ => None,
    }
}

fn span(s: &[i32], w: i32, h: i32, d: Option<i32>, bytes: usize) -> usize {
    let [row_length, skip_rows, skip_pixels, alignment] =
        [s[0], s[1], s[2], s[3]].map(|v| v.max(0) as usize);
    let (w, h, d) = (
        w.max(0) as usize,
        h.max(0) as usize,
        d.map(|d| d.max(0) as usize),
    );
    if w == 0 || h == 0 || d == Some(0) {
        return 0;
    }
    let row =
        (if row_length > 0 { row_length } else { w } * bytes).next_multiple_of(alignment.max(1));
    let image = match d {
        None => 0,
        Some(d) => row * if s[5] > 0 { s[5] as usize } else { h } * (s[4].max(0) as usize + d - 1),
    };
    image + (skip_rows + h - 1) * row + (skip_pixels + w) * bytes
}

fn buffer_format(internal: u32) -> (u32, u32, u32, usize) {
    const RED: [u32; 2] = [0x1903, 0x8D94];
    const RG: [u32; 2] = [0x8227, 0x8228];
    const RGB: [u32; 2] = [0x1907, 0x8D98];
    let (format, kind, bytes) = match internal {
        0x8229 => (RED[0], UNSIGNED_BYTE, 1),
        0x822D => (RED[0], 0x140B, 2),
        0x822E => (RED[0], 0x1406, 4),
        0x8231 => (RED[1], 0x1400, 1),
        0x8232 => (RED[1], UNSIGNED_BYTE, 1),
        0x8233 => (RED[1], 0x1402, 2),
        0x8234 => (RED[1], 0x1403, 2),
        0x8235 => (RED[1], 0x1404, 4),
        0x8236 => (RED[1], UNSIGNED_INT, 4),
        0x822B => (RG[0], UNSIGNED_BYTE, 2),
        0x822F => (RG[0], 0x140B, 4),
        0x8230 => (RG[0], 0x1406, 8),
        0x8237 => (RG[1], 0x1400, 2),
        0x8238 => (RG[1], UNSIGNED_BYTE, 2),
        0x8239 => (RG[1], 0x1402, 4),
        0x823A => (RG[1], 0x1403, 4),
        0x823B => (RG[1], 0x1404, 8),
        0x823C => (RG[1], UNSIGNED_INT, 8),
        0x8815 => (RGB[0], 0x1406, 12),
        0x8D83 => (RGB[1], 0x1404, 12),
        0x8D71 => (RGB[1], UNSIGNED_INT, 12),
        0x8058 => (RGBA, UNSIGNED_BYTE, 4),
        0x881A => (RGBA, 0x140B, 8),
        0x8814 => (RGBA, 0x1406, 16),
        0x8D8E => (RGBA_INTEGER, 0x1400, 4),
        0x8D7C => (RGBA_INTEGER, UNSIGNED_BYTE, 4),
        0x8D88 => (RGBA_INTEGER, 0x1402, 8),
        0x8D76 => (RGBA_INTEGER, 0x1403, 8),
        0x8D82 => (RGBA_INTEGER, 0x1404, 16),
        0x8D70 => (RGBA_INTEGER, UNSIGNED_INT, 16),
        f => panic!("glTexBuffer: format {f:#x} has no WebGL2 texture form"),
    };
    (internal, format, kind, bytes)
}

fn decode_blocks(format: u32, w: i32, h: i32, blocks: &[u8]) -> Option<Vec<[u8; 4]>> {
    let (w, h) = (w.max(0) as usize, h.max(0) as usize);
    let size = block_bytes(format)?;
    let mut out = alloc::vec![[0, 0, 0, 255]; w * h];
    for (i, b) in blocks.chunks_exact(size).enumerate() {
        let texels: [[u8; 4]; 16] = match format {
            0x83F0 | 0x8C4C => colors(b, Some(255)),
            0x83F1 | 0x8C4D => colors(b, Some(0)),
            0x83F2 | 0x8C4E => {
                let mut t = colors(&b[8..], None);
                for (j, t) in t.iter_mut().enumerate() {
                    t[3] = (b[j / 2] >> (4 * (j % 2)) & 15) * 17;
                }
                t
            }
            0x83F3 | 0x8C4F => {
                let mut t = colors(&b[8..], None);
                for (t, a) in t.iter_mut().zip(channel(b)) {
                    t[3] = a;
                }
                t
            }
            0x8DBB => channel(b).map(|r| [r, 0, 0, 255]),
            0x8DBD => {
                let (r, g) = (channel(b), channel(&b[8..]));
                core::array::from_fn(|j| [r[j], g[j], 0, 255])
            }
            _ => return None,
        };
        let (bx, by) = (i % w.div_ceil(4) * 4, i / w.div_ceil(4) * 4);
        for (j, t) in texels.into_iter().enumerate() {
            let (x, y) = (bx + j % 4, by + j / 4);
            if x < w && y < h {
                out[y * w + x] = t;
            }
        }
    }
    Some(out)
}

// DXT1 blocks with color0 <= color1 have three colors, BC2's and BC3's always four.
fn colors(b: &[u8], three: Option<u8>) -> [[u8; 4]; 16] {
    let c = [
        u16::from_le_bytes([b[0], b[1]]),
        u16::from_le_bytes([b[2], b[3]]),
    ];
    let rgb = |c: u16| {
        [
            (c >> 11) as u32 * 255 / 31,
            (c >> 5 & 63) as u32 * 255 / 63,
            (c & 31) as u32 * 255 / 31,
        ]
    };
    let (p, q) = (rgb(c[0]), rgb(c[1]));
    let mix = |a: u32, b: u32| -> [u8; 4] {
        core::array::from_fn(|k| match k {
            3 => 255,
            k => ((p[k] * a + q[k] * b) / (a + b)) as u8,
        })
    };
    let palette = match three {
        Some(alpha) if c[0] <= c[1] => [mix(1, 0), mix(0, 1), mix(1, 1), [0, 0, 0, alpha]],
        _ => [mix(1, 0), mix(0, 1), mix(2, 1), mix(1, 2)],
    };
    let bits = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
    core::array::from_fn(|j| palette[(bits >> (2 * j) & 3) as usize])
}

fn channel(b: &[u8]) -> [u8; 16] {
    let (a, z) = (u32::from(b[0]), u32::from(b[1]));
    let palette: [u8; 8] = core::array::from_fn(|i| {
        let i = i as u32;
        (match (i, a > z) {
            (0, _) => a,
            (1, _) => z,
            (i, true) => ((8 - i) * a + (i - 1) * z) / 7,
            (6, false) => 0,
            (7, false) => 255,
            (i, false) => ((6 - i) * a + (i - 1) * z) / 5,
        }) as u8
    });
    let bits = u64::from_le_bytes([b[2], b[3], b[4], b[5], b[6], b[7], 0, 0]);
    core::array::from_fn(|j| palette[(bits >> (3 * j) & 7) as usize])
}

fn block_bytes(format: u32) -> Option<usize> {
    match format {
        0x83F0 | 0x83F1 | 0x8C4C | 0x8C4D | 0x8DBB | 0x8DBC => Some(8),
        0x83F2 | 0x83F3 | 0x8C4E | 0x8C4F | 0x8DBD | 0x8DBE | 0x8E8C..=0x8E8F => Some(16),
        _ => None,
    }
}

impl State {
    fn texture(&self, target: u32) -> Option<u32> {
        let slot = texture_slot(target)?;
        Some(self.units.get(self.unit).map_or(0, |u| u.textures[slot]))
    }

    fn without_pixel_store(&mut self, f: impl FnOnce(&mut State)) {
        let (pack, unpack) = (
            self.bound(PIXEL_PACK_BUFFER),
            self.bound(PIXEL_UNPACK_BUFFER),
        );
        let store = [PACK_ROW_LENGTH, PACK_SKIP_ROWS, PACK_SKIP_PIXELS];
        unsafe {
            webgl::BindBuffer(PIXEL_PACK_BUFFER, 0);
            webgl::BindBuffer(PIXEL_UNPACK_BUFFER, 0);
            for p in store {
                webgl::PixelStorei(p, 0);
            }
        }
        f(self);
        unsafe {
            webgl::BindBuffer(PIXEL_PACK_BUFFER, pack);
            webgl::BindBuffer(PIXEL_UNPACK_BUFFER, unpack);
        }
        self.restore_store(&store);
    }

    fn level(&self, texture: u32, level: i32) -> Level {
        self.levels
            .get(&(texture, level))
            .copied()
            .unwrap_or_default()
    }

    fn record(
        &mut self,
        target: u32,
        level: i32,
        (w, h, d): (i32, i32, i32),
        format: u32,
        compressed: i32,
    ) {
        if let Some(t) = self.texture(target) {
            self.blocks.remove(&(t, level));
            if target == TEXTURE_2D
                && (1..=KEPT_BYTES).contains(&compressed)
                && block_bytes(format).is_some()
            {
                self.blocks
                    .insert((t, level), alloc::vec![0; compressed as usize]);
            }
            self.levels.insert(
                (t, level),
                Level {
                    w,
                    h,
                    d,
                    format,
                    compressed,
                },
            );
        }
    }

    fn keep(&mut self, texture: u32, level: i32, (x, y, across): (i32, i32, usize), data: &[u8]) {
        let l = self.level(texture, level);
        let Some(size) = block_bytes(l.format) else {
            return;
        };
        let row = (l.w as usize).div_ceil(4) * size;
        let (bx, by) = (x as usize / 4, y as usize / 4);
        let Some(kept) = self.blocks.get_mut(&(texture, level)) else {
            if self.saving {
                let (at, len) = (by * row + bx * size, data.len());
                let (total, width) = (l.compressed as usize, across * size);
                self.saving = unsafe {
                    gl_keep(texture, level, total, at, row, width, data.as_ptr(), len) != 0
                };
            }
            return;
        };
        for (i, src) in data.chunks(across * size).enumerate() {
            let at = (by + i) * row + bx * size;
            if let Some(dst) = kept.get_mut(at..at + src.len()) {
                dst.copy_from_slice(src);
            }
        }
    }

    fn kept(&self, target: u32, level: i32, pixels: P) -> Option<&[u8]> {
        self.blocks
            .get(&(self.readable(target, pixels)?, level))
            .map(Vec::as_slice)
    }

    fn readable(&self, target: u32, pixels: P) -> Option<u32> {
        if target != TEXTURE_2D || self.bound(PIXEL_PACK_BUFFER) != 0 || pixels.is_null() {
            return None;
        }
        self.texture(target)
    }

    fn keep_upload(
        &mut self,
        target: u32,
        level: i32,
        (x, y, w): (i32, i32, i32),
        size: i32,
        data: P,
    ) {
        let Some(t) = self.texture(target) else {
            return;
        };
        if self.bound(PIXEL_UNPACK_BUFFER) != 0 || data.is_null() {
            self.blocks.remove(&(t, level));
        } else if w > 0 && size > 0 {
            let across = (w as usize).div_ceil(4);
            self.keep(t, level, (x, y, across), slice(addr(data), size as usize));
        }
    }

    // A mirror is a 2D texture standing in for a texture buffer.
    pub(super) fn refresh(&mut self, buffer: u32, from: usize, to: usize) {
        if self.mirrors.is_empty() {
            return;
        }
        let width = unsafe { gl_texture_buffer_width } as usize;
        let size = self.buffers.get(&buffer).map_or(0, |b| b.size);
        let (unit_texture, unpack) = (
            self.texture(TEXTURE_2D).unwrap_or(0),
            self.bound(PIXEL_UNPACK_BUFFER),
        );
        let mut touched = false;
        for m in self.mirrors.iter_mut().filter(|m| m.buffer == buffer) {
            let (internal, format, kind, bytes) = m.format;
            let (texels, rows) = (size / bytes, (size / bytes).div_ceil(width).max(1) as i32);
            let rows_at = |start: usize, w: usize, h: usize| unsafe {
                let at = (start * bytes) as P;
                let (x, y) = (start % width, start / width);
                webgl::TexSubImage2D(
                    TEXTURE_2D, 0, x as i32, y as i32, w as i32, h as i32, format, kind, at,
                )
            };
            unsafe {
                webgl::BindTexture(TEXTURE_2D, m.texture);
                if rows != m.rows {
                    m.rows = rows;
                    webgl::BindBuffer(PIXEL_UNPACK_BUFFER, 0);
                    let w = width as i32;
                    webgl::TexImage2D(
                        TEXTURE_2D,
                        0,
                        internal as i32,
                        w,
                        rows,
                        0,
                        format,
                        kind,
                        null_mut(),
                    );
                    webgl::TexParameteri(TEXTURE_2D, TEXTURE_MIN_FILTER, NEAREST);
                    webgl::TexParameteri(TEXTURE_2D, TEXTURE_MAG_FILTER, NEAREST);
                }
                webgl::BindBuffer(PIXEL_UNPACK_BUFFER, buffer);
                if !touched {
                    touched = true;
                    for p in [UNPACK_ROW_LENGTH, UNPACK_SKIP_ROWS, UNPACK_SKIP_PIXELS] {
                        webgl::PixelStorei(p, 0);
                    }
                }
            }
            let first = from / bytes;
            let end = to.min(size).div_ceil(bytes).min(texels);
            if first < end {
                let full = first.next_multiple_of(width).min(end);
                let tail = (end / width * width).max(full);
                if first < full {
                    rows_at(first, full - first, 1);
                }
                if full < tail {
                    rows_at(full, width, (tail - full) / width);
                }
                if tail < end {
                    rows_at(tail, end - tail, 1);
                }
            }
        }
        if touched {
            unsafe {
                webgl::BindTexture(TEXTURE_2D, unit_texture);
                webgl::BindBuffer(PIXEL_UNPACK_BUFFER, unpack);
            }
            self.restore_store(&[UNPACK_ROW_LENGTH, UNPACK_SKIP_ROWS, UNPACK_SKIP_PIXELS]);
        }
    }

    fn restore_store(&self, pnames: &[u32]) {
        for &p in pnames {
            unsafe { webgl::PixelStorei(p, store_slot(p).map_or(0, |i| self.store[i])) }
        }
    }

    fn reading(&mut self, texture: u32, target: u32, level: i32, layer: i32, f: impl FnOnce()) {
        let mut previous = 0u32;
        unsafe {
            webgl::GetIntegerv(READ_FRAMEBUFFER_BINDING, (&raw mut previous).cast());
            if self.framebuffer == 0 {
                webgl::GenFramebuffers(1, (&raw mut self.framebuffer).cast());
            }
            webgl::BindFramebuffer(READ_FRAMEBUFFER, self.framebuffer);
            match target {
                TEXTURE_2D => webgl::FramebufferTexture2D(
                    READ_FRAMEBUFFER,
                    COLOR_ATTACHMENT0,
                    TEXTURE_2D,
                    texture,
                    level,
                ),
                _ => emscripten_glFramebufferTextureLayer(
                    READ_FRAMEBUFFER,
                    COLOR_ATTACHMENT0,
                    texture,
                    level,
                    layer,
                ),
            }
            f();
            webgl::BindFramebuffer(READ_FRAMEBUFFER, previous);
        }
    }
}

fn swap_red_blue(v: &mut [u8]) {
    for p in v.as_chunks_mut::<4>().0 {
        p.swap(0, 2);
    }
}

pub(super) extern "C" fn bind_framebuffer(target: u32, framebuffer: u32) {
    if target != READ_FRAMEBUFFER {
        STATE.with(|s| s.draw_framebuffer = framebuffer);
    }
    unsafe { webgl::BindFramebuffer(target, framebuffer) }
}

pub(super) extern "C" fn framebuffer_texture_2d(
    target: u32,
    attachment: u32,
    tex_target: u32,
    texture: u32,
    level: i32,
) {
    if target != READ_FRAMEBUFFER && attachment == COLOR_ATTACHMENT0 {
        STATE.with(|s| {
            let format = s.level(texture, level).format;
            s.colors.insert(s.draw_framebuffer, format);
        });
    }
    unsafe { webgl::FramebufferTexture2D(target, attachment, tex_target, texture, level) }
}

pub(super) extern "C" fn delete_framebuffers(n: i32, framebuffers: P) {
    STATE.with(|s| {
        for f in names(n, framebuffers) {
            s.colors.remove(f);
            if s.draw_framebuffer == *f {
                s.draw_framebuffer = 0;
            }
        }
    });
    unsafe { webgl::DeleteFramebuffers(n, framebuffers) }
}

// WebGL2 rejects a clear of integer color buffers.
pub(super) extern "C" fn clear(mask: u32) {
    let integer = STATE.with(|s| {
        s.colors
            .get(&s.draw_framebuffer)
            .is_some_and(|&f| matches!(f, 0x8231..=0x823C | 0x8D70..=0x8D8E))
    });
    match (integer, mask & !COLOR_BUFFER_BIT) {
        (true, 0) => {}
        (true, rest) => unsafe { webgl::Clear(rest) },
        (false, _) => unsafe { webgl::Clear(mask) },
    }
}

// GL samples a texture buffer without the unit's sampler.
pub(super) extern "C" fn bind_texture(target: u32, texture: u32) {
    let sampler = STATE.with(|s| {
        let unit = s.unit as u32;
        let u = s.unit_at(unit as usize);
        if let Some(slot) = texture_slot(target) {
            u.textures[slot] = texture;
        }
        let buffer = target == TEXTURE_BUFFER;
        let change = (u.buffer != buffer).then_some((unit, if buffer { 0 } else { u.sampler }));
        u.buffer = buffer;
        change
    });
    let target = match target {
        TEXTURE_BUFFER => TEXTURE_2D,
        t => t,
    };
    unsafe { webgl::BindTexture(target, texture) }
    if let Some((unit, s)) = sampler {
        unsafe { webgl::BindSampler(unit, s) }
    }
}

pub(super) extern "C" fn bind_sampler(unit: u32, sampler: u32) {
    let buffer = (unit as usize) < MAX_UNITS
        && STATE.with(|s| {
            let u = s.unit_at(unit as usize);
            u.sampler = sampler;
            u.buffer
        });
    if !buffer {
        unsafe { webgl::BindSampler(unit, sampler) }
    }
}

pub(super) extern "C" fn generate_mipmap(target: u32) {
    STATE.with(|s| {
        let Some(t) = s.texture(target) else {
            return;
        };
        let mut l = s.level(t, 0);
        for level in 1.. {
            if l.w <= 1 && l.h <= 1 && (target != TEXTURE_3D || l.d <= 1) {
                break;
            }
            let d = if target == TEXTURE_3D {
                (l.d / 2).max(1)
            } else {
                l.d
            };
            l = Level {
                w: (l.w / 2).max(1),
                h: (l.h / 2).max(1),
                d,
                ..l
            };
            s.levels.insert((t, level), l);
        }
    });
    unsafe { webgl::GenerateMipmap(target) }
}

pub(super) extern "C" fn delete_textures(n: i32, textures: P) {
    STATE.with(|s| {
        for &t in names(n, textures) {
            s.levels.retain(|&(x, _), _| x != t);
            s.storage.remove(&t);
            s.blocks.retain(|&(x, _), _| x != t);
            s.mirrors.retain(|m| m.texture != t);
            for u in s
                .units
                .iter_mut()
                .flat_map(|u| &mut u.textures)
                .filter(|u| **u == t)
            {
                *u = 0;
            }
        }
    });
    unsafe { webgl::DeleteTextures(n, textures) }
}

pub(super) extern "C" fn tex_buffer(target: u32, format: u32, buffer: u32) {
    STATE.with(|s| {
        s.make_eager(buffer);
        match mesa() {
            Some(m) => unsafe { (m.TexBuffer)(target, format, buffer) },
            None => {
                let (texture, format) = (
                    s.texture(TEXTURE_BUFFER).unwrap_or(0),
                    buffer_format(format),
                );
                let same =
                    |m: &Mirror| m.texture == texture && m.buffer == buffer && m.format == format;
                if !s.mirrors.iter().any(same) {
                    s.mirrors.retain(|m| m.texture != texture);
                    s.mirrors.push(Mirror {
                        texture,
                        buffer,
                        format,
                        rows: 0,
                    });
                    s.refresh(buffer, 0, usize::MAX);
                }
            }
        }
    })
}

fn rgba(
    w: i32,
    h: i32,
    d: Option<i32>,
    format: u32,
    kind: u32,
    pixels: P,
    upload: impl FnOnce(u32, u32, P),
) {
    if format != BGRA {
        return upload(format, kind, pixels);
    }
    assert!(
        matches!(kind, UNSIGNED_BYTE | UNSIGNED_INT_8_8_8_8_REV),
        "BGRA upload of type {kind:#x}"
    );
    let store = STATE.with(|s| {
        assert_eq!(
            s.bound(PIXEL_UNPACK_BUFFER),
            0,
            "BGRA upload from a pixel unpack buffer"
        );
        s.store
    });
    if pixels.is_null() {
        return upload(RGBA, UNSIGNED_BYTE, pixels);
    }
    let mut v = slice::<u8>(addr(pixels), span(&store[..6], w, h, d, 4)).to_vec();
    swap_red_blue(&mut v);
    upload(RGBA, UNSIGNED_BYTE, v.as_mut_ptr().cast())
}

// WebGL2 has no BGRA and defines compressed levels only through glCompressedTexImage.
fn tex_image(
    target: u32,
    level: i32,
    internal: i32,
    (w, h, d): (i32, i32, Option<i32>),
    border: i32,
    format: u32,
    kind: u32,
    pixels: P,
) {
    let internal = match internal as u32 {
        BGRA => RGBA8,
        f => f,
    };
    let Some(block) = block_bytes(internal) else {
        STATE.with(|s| s.record(target, level, (w, h, d.unwrap_or(1)), internal, 0));
        return rgba(w, h, d, format, kind, pixels, |f, k, p| unsafe {
            match d {
                None => webgl::TexImage2D(target, level, internal as i32, w, h, border, f, k, p),
                Some(d) => {
                    webgl::TexImage3D(target, level, internal as i32, w, h, d, border, f, k, p)
                }
            }
        });
    };
    let blocks = [w, h].map(|n| (n.max(0) as usize).div_ceil(4));
    let size = blocks[0] * blocks[1] * d.unwrap_or(1).max(0) as usize * block;
    STATE.with(|s| {
        assert!(
            pixels.is_null() && s.bound(PIXEL_UNPACK_BUFFER) == 0,
            "glTexImage compressing pixels into format {internal:#x}"
        );
        s.record(target, level, (w, h, d.unwrap_or(1)), internal, size as i32);
        // WebGL2 takes no compressed level without data. The game sets the last level first.
        if let (Some(t), None) = (s.texture(target), d)
            && let Some((last, all)) = s.storage.get_mut(&t)
        {
            if level == 0 && !*all && *last <= w.max(h).max(1).ilog2() as i32 {
                *all = true;
                return unsafe { emscripten_glTexStorage2D(target, *last + 1, internal, w, h) };
            } else if level > 0 && *all {
                return;
            }
        }
        let zero = alloc::vec![0u8; size];
        let (n, p) = (size as i32, zero.as_ptr() as P);
        unsafe {
            match d {
                None => webgl::CompressedTexImage2D(target, level, internal, w, h, border, n, p),
                Some(d) => emscripten_glCompressedTexImage3D(
                    target, level, internal, w, h, d, border, n, p,
                ),
            }
        }
    })
}

pub(super) extern "C" fn tex_image_2d(
    target: u32,
    level: i32,
    internal: i32,
    w: i32,
    h: i32,
    border: i32,
    format: u32,
    kind: u32,
    pixels: P,
) {
    tex_image(
        target,
        level,
        internal,
        (w, h, None),
        border,
        format,
        kind,
        pixels,
    )
}

pub(super) extern "C" fn tex_image_3d(
    target: u32,
    level: i32,
    internal: i32,
    w: i32,
    h: i32,
    d: i32,
    border: i32,
    format: u32,
    kind: u32,
    pixels: P,
) {
    tex_image(
        target,
        level,
        internal,
        (w, h, Some(d)),
        border,
        format,
        kind,
        pixels,
    )
}

pub(super) extern "C" fn tex_sub_image_2d(
    target: u32,
    level: i32,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
    format: u32,
    kind: u32,
    pixels: P,
) {
    rgba(w, h, None, format, kind, pixels, |f, k, p| unsafe {
        webgl::TexSubImage2D(target, level, x, y, w, h, f, k, p)
    })
}

pub(super) extern "C" fn tex_sub_image_3d(
    target: u32,
    level: i32,
    x: i32,
    y: i32,
    z: i32,
    w: i32,
    h: i32,
    d: i32,
    format: u32,
    kind: u32,
    pixels: P,
) {
    rgba(w, h, Some(d), format, kind, pixels, |f, k, p| unsafe {
        webgl::TexSubImage3D(target, level, x, y, z, w, h, d, f, k, p)
    })
}

pub(super) extern "C" fn compressed_tex_image_2d(
    target: u32,
    level: i32,
    format: u32,
    w: i32,
    h: i32,
    border: i32,
    size: i32,
    data: P,
) {
    STATE.with(|s| {
        s.record(target, level, (w, h, 1), format, size);
        s.keep_upload(target, level, (0, 0, w), size, data);
    });
    unsafe { webgl::CompressedTexImage2D(target, level, format, w, h, border, size, data) }
}

pub(super) extern "C" fn compressed_tex_sub_image_2d(
    target: u32,
    level: i32,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
    format: u32,
    size: i32,
    data: P,
) {
    STATE.with(|s| s.keep_upload(target, level, (x, y, w), size, data));
    unsafe { webgl::CompressedTexSubImage2D(target, level, x, y, w, h, format, size, data) }
}

crate::switches! { QUEUED = "queued-compressed-uploads" }

// Mesa queues up to 1 MiB for the browser's main thread and waits for it with more.
pub(super) extern "C" fn mesa_compressed_tex_sub_image_2d(
    target: u32,
    level: i32,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
    format: u32,
    size: i32,
    data: P,
) {
    let rows = (h.max(1) + 3) / 4;
    let strip = match QUEUED.on() {
        true => ((1 << 20) / (size / rows).max(1)).max(1),
        false => rows,
    };
    for row in (0..rows).step_by(strip as usize) {
        let (at, n) = (size / rows * row, strip.min(rows - row));
        let (y, h) = (y + 4 * row, (4 * n).min(h - 4 * row));
        let data = data.wrapping_byte_add(at as usize);
        unsafe {
            (mesa().unwrap().CompressedTexSubImage2D)(
                target,
                level,
                x,
                y,
                w,
                h,
                format,
                size / rows * n,
                data,
            )
        }
    }
}

pub(super) extern "C" fn get_tex_level_parameter_iv(
    target: u32,
    level: i32,
    pname: u32,
    params: P,
) {
    let l = STATE.with(|s| {
        s.texture(target)
            .map(|t| s.level(t, level))
            .unwrap_or_default()
    });
    let v = match pname {
        TEXTURE_WIDTH => l.w,
        TEXTURE_HEIGHT => l.h,
        TEXTURE_DEPTH => l.d,
        TEXTURE_INTERNAL_FORMAT => l.format as i32,
        TEXTURE_COMPRESSED => (l.compressed > 0) as i32,
        TEXTURE_COMPRESSED_IMAGE_SIZE => l.compressed,
        p => panic!("glGetTexLevelParameteriv: parameter {p:#x} is not tracked"),
    };
    wr(addr(params), v)
}

pub(super) extern "C" fn get_tex_image(target: u32, level: i32, format: u32, kind: u32, pixels: P) {
    STATE.with(|s| {
        if target != TEXTURE_2D || (format == BGRA && s.bound(PIXEL_PACK_BUFFER) != 0) {
            return unsafe { gl_invalid_operation() };
        }
        let texture = s.texture(target).unwrap_or(0);
        let l = s.level(texture, level);
        if l.compressed != 0 {
            let Some(texels) = s
                .kept(target, level, pixels)
                .filter(|_| matches!((format, kind), (RGBA | BGRA, UNSIGNED_BYTE)))
                .and_then(|blocks| decode_blocks(l.format, l.w, l.h, blocks))
            else {
                return unsafe { gl_invalid_operation() };
            };
            let out = slice_mut::<[u8; 4]>(addr(pixels), texels.len());
            for (o, t) in out.iter_mut().zip(texels) {
                *o = match format {
                    BGRA => [t[2], t[1], t[0], t[3]],
                    _ => t,
                };
            }
            return;
        }
        let (read, kind) = match format {
            BGRA => (RGBA, UNSIGNED_BYTE),
            f => (f, kind),
        };
        s.reading(texture, TEXTURE_2D, level, 0, || unsafe {
            webgl::ReadPixels(0, 0, l.w, l.h, read, kind, pixels)
        });
        if format == BGRA {
            swap_red_blue(slice_mut(
                addr(pixels),
                span(&s.store[6..], l.w, l.h, None, 4),
            ));
        }
    })
}

pub(super) extern "C" fn get_compressed_tex_image(target: u32, level: i32, data: P) {
    STATE.with(|s| {
        if let Some(blocks) = s.kept(target, level, data) {
            return slice_mut(addr(data), blocks.len()).copy_from_slice(blocks);
        }
        let texture = s.readable(target, data).filter(|_| s.saving);
        match texture.map(|t| (t, s.level(t, level).compressed as usize)) {
            None | Some((_, 0)) => unsafe { gl_invalid_operation() },
            Some((texture, size)) => {
                if unsafe { gl_kept(texture, level, data.cast()) } == 0 {
                    slice_mut::<u8>(addr(data), size).fill(0);
                }
            }
        }
    })
}

pub(crate) fn save_atlases(on: bool) {
    STATE.with(|s| s.saving = on);
    if !on {
        unsafe { gl_forget() };
    }
}

pub(crate) fn saving_atlases() -> bool {
    STATE.with(|s| s.saving)
}

pub(super) extern "C" fn copy_image_sub_data(
    src: u32,
    src_target: u32,
    src_level: i32,
    sx: i32,
    sy: i32,
    sz: i32,
    dst: u32,
    dst_target: u32,
    dst_level: i32,
    dx: i32,
    dy: i32,
    dz: i32,
    w: i32,
    h: i32,
    d: i32,
) {
    let (w, h) = (w.max(0), h.max(0));
    STATE.with(|s| {
        let (from, to) = (s.level(src, src_level), s.level(dst, dst_level));
        assert_eq!(
            from.compressed, 0,
            "glCopyImageSubData from a compressed texture"
        );
        let previous = s.texture(dst_target).unwrap_or(0);
        unsafe { webgl::BindTexture(dst_target, dst) };
        for z in 0..d {
            let (layer, from_layer) = (dz + z, sz + z);
            if to.compressed == 0 {
                s.reading(src, src_target, src_level, from_layer, || unsafe {
                    match dst_target {
                        TEXTURE_2D => {
                            webgl::CopyTexSubImage2D(dst_target, dst_level, dx, dy, sx, sy, w, h)
                        }
                        _ => webgl::CopyTexSubImage3D(
                            dst_target, dst_level, dx, dy, layer, sx, sy, w, h,
                        ),
                    }
                });
                continue;
            }
            let block = match (from.format, block_bytes(to.format)) {
                (RG32UI, Some(8)) => 8,
                (RGBA32UI, Some(16)) => 16,
                (f, _) => panic!(
                    "glCopyImageSubData from format {f:#x} into compressed format {:#x}",
                    to.format
                ),
            };
            s.without_pixel_store(|s| {
                let mut texels = alloc::vec![[0u8; 16]; (w * h) as usize];
                s.reading(src, src_target, src_level, from_layer, || unsafe {
                    webgl::ReadPixels(
                        sx,
                        sy,
                        w,
                        h,
                        RGBA_INTEGER,
                        UNSIGNED_INT,
                        texels.as_mut_ptr().cast(),
                    )
                });
                let blocks: Vec<u8> = texels.iter().flat_map(|t| &t[..block]).copied().collect();
                let (bw, bh) = ((w * 4).min(to.w - dx), (h * 4).min(to.h - dy));
                if dst_target == TEXTURE_2D {
                    s.keep(dst, dst_level, (dx, dy, w as usize), &blocks);
                }
                let (f, n, p) = (to.format, blocks.len() as i32, blocks.as_ptr() as P);
                unsafe {
                    match dst_target {
                        TEXTURE_2D => webgl::CompressedTexSubImage2D(
                            dst_target, dst_level, dx, dy, bw, bh, f, n, p,
                        ),
                        _ => webgl::CompressedTexSubImage3D(
                            dst_target, dst_level, dx, dy, layer, bw, bh, 1, f, n, p,
                        ),
                    }
                }
            });
        }
        unsafe { webgl::BindTexture(dst_target, previous) };
    })
}

pub(super) extern "C" fn pixel_store_i(pname: u32, param: i32) {
    STATE.with(|s| {
        if let Some(i) = store_slot(pname) {
            s.store[i] = param;
        }
    });
    unsafe { webgl::PixelStorei(pname, param) }
}

// WebGL2 has no border color or LOD bias.
fn wrap(pname: u32, param: i32) -> i32 {
    match (pname, param) {
        (TEXTURE_WRAP_S | TEXTURE_WRAP_T | TEXTURE_WRAP_R, CLAMP_TO_BORDER) => CLAMP_TO_EDGE,
        (_, p) => p,
    }
}

pub(super) extern "C" fn sampler_parameter_i(sampler: u32, pname: u32, param: i32) {
    unsafe { webgl::SamplerParameteri(sampler, pname, wrap(pname, param)) }
}

pub(super) extern "C" fn tex_parameter_i(target: u32, pname: u32, param: i32) {
    if pname == TEXTURE_MAX_LEVEL {
        STATE.with(|s| {
            if let Some(t) = s.texture(target) {
                s.storage.entry(t).or_default().0 = param;
            }
        });
    }
    unsafe { webgl::TexParameteri(target, pname, wrap(pname, param)) }
}

pub(super) extern "C" fn sampler_parameter_f(sampler: u32, pname: u32, param: f32) {
    if pname != TEXTURE_LOD_BIAS {
        unsafe { webgl::SamplerParameterf(sampler, pname, param) }
    }
}

pub(super) extern "C" fn sampler_parameter_fv(sampler: u32, pname: u32, params: P) {
    if pname != TEXTURE_BORDER_COLOR {
        unsafe { webgl::SamplerParameterfv(sampler, pname, params) }
    }
}
