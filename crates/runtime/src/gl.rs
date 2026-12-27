// GL 3.3 on Mesa (mesa-wink on WebGPU) or on WebGL2
#![allow(non_snake_case, clippy::too_many_arguments)]

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char, c_void};
use core::ops::Range;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use crate::geometry::{Pending, Quads};
use crate::{Lock, addr, cstr, imports, rd, slice, wr};

mod program;
mod records;
mod sprites;
mod textures;

pub(crate) use textures::{save_atlases, saving_atlases};

use textures::mesa_compressed_tex_sub_image_2d;

type P = *mut c_void;
type DrawRange = unsafe extern "C" fn(u32, u32, u32, i32, u32, P);

macro_rules! on_mesa {
    ($raw:expr) => {
        $raw
    };
    ($raw:expr, $emu:path) => {
        $emu
    };
    ($raw:expr, $emu:path, raw) => {
        $raw
    };
    ($raw:expr, $emu:path, $own:ident) => {
        $own
    };
}

macro_rules! pick {
    ($a:path, $b:path) => {
        $a
    };
    (, $b:path) => {
        $b
    };
}
pub(crate) use pick;

// Every call but these four submits the pending draws first.
macro_rules! before {
    (DrawElements) => {
        records::flush()
    };
    (ActiveTexture) => {
        records::flush()
    };
    (BindTexture) => {
        records::flush()
    };
    (BindSampler) => {
        records::flush()
    };
    ($name:ident) => {
        sprites::flush()
    };
}

macro_rules! source {
    (TexImage2D $($a:ident)*) => { source!(@ $($a)*) };
    (TexImage3D $($a:ident)*) => { source!(@ $($a)*) };
    (TexSubImage2D $($a:ident)*) => { source!(@ $($a)*) };
    (TexSubImage3D $($a:ident)*) => { source!(@ $($a)*) };
    (@ $pixels:ident) => { crate::bitmaps::decode(addr($pixels)) };
    (@ $a:ident $($rest:ident)*) => { source!(@ $($rest)*) };
    ($($a:ident)*) => {};
}

// `=> f` on both backends, `=> f | raw` on WebGL2 only, `=> f | g` with g on Mesa
macro_rules! gl {
    ($($name:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $(=> $emu:path $(| $own:ident)?)?;)*) => {
        #[derive(Clone, Copy)]
        struct Table {
            $($name: unsafe extern "C" fn($($t),*) $(-> $r)?,)*
        }

        #[allow(dead_code)]
        mod webgl {
            use super::*;
            unsafe extern "C" {
                $(
                    #[link_name = concat!("emscripten_gl", stringify!($name))]
                    pub fn $name($($a: $t),*) $(-> $r)?;
                )*
            }
        }

        static WEBGL2: Table = Table {
            $($name: pick!($($emu)?, webgl::$name),)*
        };

        fn mesa_table() -> Result<Table, &'static str> {
            Ok(Table {
                $($name: match unsafe { wink_get_proc_address(concat!("gl", stringify!($name), "\0").as_ptr().cast()) } {
                    p if p.is_null() => return Err(stringify!($name)),
                    p => unsafe { core::mem::transmute::<P, unsafe extern "C" fn($($t),*) $(-> $r)?>(p) },
                },)*
            })
        }

        fn emulated(raw: &Table) -> Table {
            Table {
                $($name: on_mesa!(raw.$name $(, $emu $(, $own)?)?),)*
            }
        }

        imports! {$(
            #[export_name = concat!("imp_gl", stringify!($name))]
            fn $name($($a: $t),*) $(-> $r)? {
                before!($name);
                source!($name $($a)*);
                unsafe { (gl().$name)($($a),*) }
            }
        )*}

        pub fn proc_address(name: &[u8]) -> u64 {
            let procs: &[(&str, extern "C" fn(*mut crate::Ctx))] = &[
                $((concat!("gl", stringify!($name)), $name),)*
                ("glDebugMessageCallback", imp_glDebugMessageCallback),
                ("glDebugMessageControl", imp_glDebugMessageControl),
            ];
            procs.iter().find(|p| p.0.as_bytes() == name).map_or(0, |p| crate::guest_fn(p.1))
        }
    };
}

gl! {
    ActiveTexture(texture: u32) => sprites::active_texture;
    AttachShader(program: u32, shader: u32) => program::attach_shader;
    BeginQuery(target: u32, id: u32) => sprites::begin_query;
    BindBuffer(target: u32, buffer: u32) => bind_buffer;
    BindBufferBase(target: u32, index: u32, buffer: u32) => bind_buffer_base;
    BindFramebuffer(target: u32, framebuffer: u32) => textures::bind_framebuffer | raw;
    BindSampler(unit: u32, sampler: u32) => sprites::bind_sampler;
    BindTexture(target: u32, texture: u32) => sprites::bind_texture;
    BindVertexArray(array: u32) => bind_vertex_array;
    BlendEquationSeparate(rgb: u32, alpha: u32);
    BlendFuncSeparate(src_rgb: u32, dst_rgb: u32, src_alpha: u32, dst_alpha: u32);
    BlitFramebuffer(sx0: i32, sy0: i32, sx1: i32, sy1: i32, dx0: i32, dy0: i32, dx1: i32, dy1: i32, mask: u32, filter: u32);
    BufferData(target: u32, size: isize, data: P, usage: u32) => buffer_data;
    BufferSubData(target: u32, offset: isize, size: isize, data: P) => buffer_sub_data;
    Clear(mask: u32) => textures::clear | raw;
    ClearColor(r: f32, g: f32, b: f32, a: f32);
    ColorMaski(index: u32, r: u8, g: u8, b: u8, a: u8) => color_mask_i | raw;
    CompileShader(shader: u32) => program::compile_shader;
    CompressedTexImage2D(target: u32, level: i32, format: u32, w: i32, h: i32, border: i32, size: i32, data: P) => textures::compressed_tex_image_2d | raw;
    CompressedTexSubImage2D(target: u32, level: i32, x: i32, y: i32, w: i32, h: i32, format: u32, size: i32, data: P) => textures::compressed_tex_sub_image_2d | mesa_compressed_tex_sub_image_2d;
    CompressedTexSubImage3D(target: u32, level: i32, x: i32, y: i32, z: i32, w: i32, h: i32, d: i32, format: u32, size: i32, data: P);
    CopyImageSubData(src: u32, src_target: u32, src_level: i32, sx: i32, sy: i32, sz: i32, dst: u32, dst_target: u32, dst_level: i32, dx: i32, dy: i32, dz: i32, w: i32, h: i32, d: i32) => textures::copy_image_sub_data | raw;
    CopyTexSubImage2D(target: u32, level: i32, dx: i32, dy: i32, x: i32, y: i32, w: i32, h: i32);
    CopyTexSubImage3D(target: u32, level: i32, dx: i32, dy: i32, dz: i32, x: i32, y: i32, w: i32, h: i32);
    CreateProgram() -> u32;
    CreateShader(kind: u32) -> u32;
    DeleteBuffers(n: i32, buffers: P) => delete_buffers;
    DeleteFramebuffers(n: i32, framebuffers: P) => textures::delete_framebuffers | raw;
    DeleteProgram(program: u32) => program::delete_program;
    DeleteQueries(n: i32, ids: P);
    DeleteSamplers(n: i32, samplers: P) => sprites::delete_samplers;
    DeleteShader(shader: u32) => program::delete_shader;
    DeleteTextures(n: i32, textures: P) => sprites::delete_textures;
    DeleteVertexArrays(n: i32, arrays: P) => delete_vertex_arrays;
    DetachShader(program: u32, shader: u32) => program::detach_shader;
    Disable(cap: u32);
    DisableVertexAttribArray(index: u32) => sprites::disable_vertex_attrib_array;
    DrawArrays(mode: u32, first: i32, count: i32) => draw_arrays;
    DrawArraysInstancedBaseInstance(mode: u32, first: i32, count: i32, instances: i32, base: u32) => draw_arrays_instanced_base_instance;
    DrawBuffers(n: i32, bufs: P);
    DrawElements(mode: u32, count: i32, kind: u32, indices: P) => draw_elements;
    Enable(cap: u32);
    EnableVertexAttribArray(index: u32) => sprites::enable_vertex_attrib_array;
    EndQuery(target: u32) => sprites::end_query;
    Finish();
    Flush();
    FramebufferTexture2D(target: u32, attachment: u32, tex_target: u32, texture: u32, level: i32) => sprites::framebuffer_texture_2d;
    GenBuffers(n: i32, buffers: P);
    GenerateMipmap(target: u32) => textures::generate_mipmap | raw;
    GenFramebuffers(n: i32, framebuffers: P);
    GenQueries(n: i32, ids: P);
    GenSamplers(n: i32, samplers: P);
    GenTextures(n: i32, textures: P);
    GenVertexArrays(n: i32, arrays: P);
    GetCompressedTexImage(target: u32, level: i32, data: P) => textures::get_compressed_tex_image | raw;
    GetError() -> u32;
    GetBufferSubData(target: u32, offset: isize, size: isize, data: P) => get_buffer_sub_data;
    GetIntegerv(pname: u32, data: P) => get_integerv;
    GetProgramInfoLog(program: u32, size: i32, len: P, log: P);
    GetProgramiv(program: u32, pname: u32, params: P);
    GetQueryObjecti64v(id: u32, pname: u32, params: P) => get_query_object_i64v;
    GetShaderInfoLog(shader: u32, size: i32, len: P, log: P);
    GetShaderiv(shader: u32, pname: u32, params: P);
    GetString(name: u32) -> P => get_string | raw;
    GetStringi(name: u32, index: u32) -> P => get_string_i | raw;
    GetTexImage(target: u32, level: i32, format: u32, kind: u32, pixels: P) => textures::get_tex_image | raw;
    GetTexLevelParameteriv(target: u32, level: i32, pname: u32, params: P) => textures::get_tex_level_parameter_iv | raw;
    GetUniformBlockIndex(program: u32, name: P) -> u32;
    GetUniformLocation(program: u32, name: P) -> i32;
    LinkProgram(program: u32) => program::link_program;
    MapBuffer(target: u32, access: u32) -> P => map_buffer;
    MapBufferRange(target: u32, offset: isize, len: isize, access: u32) -> P => map_buffer_range;
    PixelStorei(pname: u32, param: i32) => textures::pixel_store_i | raw;
    QueryCounter(id: u32, target: u32) => query_counter;
    ReadPixels(x: i32, y: i32, w: i32, h: i32, format: u32, kind: u32, pixels: P);
    SamplerParameterf(sampler: u32, pname: u32, param: f32) => textures::sampler_parameter_f | raw;
    SamplerParameterfv(sampler: u32, pname: u32, params: P) => textures::sampler_parameter_fv | raw;
    SamplerParameteri(sampler: u32, pname: u32, param: i32) => textures::sampler_parameter_i | raw;
    Scissor(x: i32, y: i32, w: i32, h: i32);
    ShaderSource(shader: u32, count: i32, strings: P, lens: P) => shader_source | mesa_shader_source;
    StencilFunc(func: u32, reference: i32, mask: u32);
    StencilMask(mask: u32);
    StencilOp(fail: u32, zfail: u32, zpass: u32);
    TexBuffer(target: u32, format: u32, buffer: u32) => textures::tex_buffer;
    TexImage2D(target: u32, level: i32, internal: i32, w: i32, h: i32, border: i32, format: u32, kind: u32, pixels: P) => textures::tex_image_2d | raw;
    TexImage3D(target: u32, level: i32, internal: i32, w: i32, h: i32, d: i32, border: i32, format: u32, kind: u32, pixels: P) => textures::tex_image_3d | raw;
    TexParameteri(target: u32, pname: u32, param: i32) => textures::tex_parameter_i | raw;
    TexSubImage2D(target: u32, level: i32, x: i32, y: i32, w: i32, h: i32, format: u32, kind: u32, pixels: P) => textures::tex_sub_image_2d | raw;
    TexSubImage3D(target: u32, level: i32, x: i32, y: i32, z: i32, w: i32, h: i32, d: i32, format: u32, kind: u32, pixels: P) => textures::tex_sub_image_3d | raw;
    Uniform1i(location: i32, v: i32) => program::uniform_1i;
    UniformBlockBinding(program: u32, index: u32, binding: u32) => program::uniform_block_binding;
    UnmapBuffer(target: u32) -> u8 => unmap_buffer;
    UseProgram(program: u32) => program::use_program;
    VertexAttribDivisor(index: u32, divisor: u32) => vertex_attrib_divisor;
    VertexAttribIPointer(index: u32, size: i32, kind: u32, stride: i32, offset: P) => vertex_attrib_i_pointer;
    VertexAttribPointer(index: u32, size: i32, kind: u32, normalized: u8, stride: i32, offset: P) => vertex_attrib_pointer;
    Viewport(x: i32, y: i32, w: i32, h: i32);
}

static GL: AtomicPtr<Table> = AtomicPtr::new(&WEBGL2 as *const Table as *mut Table);

fn gl() -> &'static Table {
    unsafe { &*GL.load(Ordering::Acquire) }
}

static MESA: AtomicPtr<Table> = AtomicPtr::new(null_mut());

fn mesa() -> Option<&'static Table> {
    unsafe { MESA.load(Ordering::Acquire).as_ref() }
}

macro_rules! raw {
    ($name:ident($($a:expr),*)) => {
        match mesa() {
            Some(m) => (m.$name)($($a),*),
            None => webgl::$name($($a),*),
        }
    };
}
pub(crate) use raw;

imports! {
    // A guest callback is no host function pointer.
    fn imp_glDebugMessageCallback(_callback: u64, _user: u64) {}

    fn imp_glDebugMessageControl(_source: u32, _kind: u32, _severity: u32, _n: i32, _ids: u64, _enabled: u8) {}
}

unsafe extern "C" {
    fn gl_camera(x: f64, y: f64, zoom: f64, w: i32, h: i32, surface: i32, tick: u32);
    fn wink_get_proc_address(name: *const c_char) -> P;
    fn wink_init_attribs_default(a: *mut WinkInit);
    fn wink_surface_attribs_default(a: *mut WinkSurface);
    fn wink_context_attribs_default(a: *mut WinkContext);
    fn wink_init(a: *const WinkInit) -> i32;
    fn wink_surface_create(a: *const WinkSurface, status: *mut i32) -> P;
    fn wink_context_create(a: *const WinkContext, status: *mut i32) -> P;
    fn wink_make_current(context: P, draw: P, read: P) -> i32;
    fn wink_swap_buffers(surface: P) -> i32;
    fn wink_surface_resize(surface: P, w: i32, h: i32) -> i32;
    fn wink_swap_interval(surface: P, interval: i32) -> i32;
    fn gex_wgsl_cache_load(blob: *const u8, len: u32) -> i32;
    fn gl_frame(vsync: bool) -> i32;
    fn emscripten_get_now() -> f64;
    pub(crate) fn emscripten_current_thread_process_queued_calls();
    fn emscripten_webgl_init_context_attributes(a: *mut WebGlAttributes);
    fn emscripten_webgl_create_context(target: *const c_char, a: *const WebGlAttributes) -> isize;
    fn emscripten_webgl_make_context_current(context: isize) -> i32;
    fn emscripten_webgl_enable_extension(context: isize, name: *const c_char) -> bool;
    fn emscripten_webgl_enable_WEBGL_draw_instanced_base_vertex_base_instance(
        context: isize,
    ) -> bool;
    fn emscripten_set_canvas_element_size(target: *const c_char, w: i32, h: i32) -> i32;
    fn emscripten_glColorMask(r: u8, g: u8, b: u8, a: u8);
    fn emscripten_glDrawArraysInstanced(mode: u32, first: i32, count: i32, instances: i32);
    fn emscripten_glFramebufferTextureLayer(
        target: u32,
        attachment: u32,
        texture: u32,
        level: i32,
        layer: i32,
    );
    fn emscripten_glDrawRangeElements(
        mode: u32,
        start: u32,
        end: u32,
        count: i32,
        kind: u32,
        at: P,
    );
    fn emscripten_glQueryCounterEXT(id: u32, target: u32);
    fn emscripten_glGetQueryObjecti64vEXT(id: u32, pname: u32, params: P);
    fn emscripten_glGetQueryiv(target: u32, pname: u32, params: *mut i32);
    fn emscripten_glTexStorage2D(target: u32, levels: i32, internal: u32, w: i32, h: i32);
    fn emscripten_glCompressedTexImage3D(
        target: u32,
        level: i32,
        format: u32,
        w: i32,
        h: i32,
        d: i32,
        border: i32,
        size: i32,
        data: P,
    );
    fn gl_invalid_operation();
    fn gl_keep(
        texture: u32,
        level: i32,
        size: usize,
        at: usize,
        row: usize,
        width: usize,
        data: *const u8,
        len: usize,
    ) -> i32;
    fn gl_kept(texture: u32, level: i32, data: *mut u8) -> i32;
    fn gl_forget();
    // OES_draw_buffers_indexed, which Emscripten does not bind
    fn gl_color_mask_i(index: u32, r: u8, g: u8, b: u8, a: u8);
    // generated by `fw assets`
    static gl_shader_variants: [Shader; 0];
    static gl_shaders_len: u32;
    static gl_texture_buffer_width: u32;
}

#[repr(C)]
struct Shader {
    src: *const u8,
    src_len: u32,
    out: *const u8,
    out_len: u32,
    // for Mesa and for WebGL2
    pair: [*const u8; 2],
}

#[repr(C)]
struct WinkInit {
    size: u32,
    flags: u32,
    device: P,
}

#[repr(C)]
struct WinkSurface {
    size: u32,
    canvas: *const c_char,
    width: i32,
    height: i32,
    alpha_bits: u8,
    depth_bits: u8,
    stencil_bits: u8,
    samples: u8,
    srgb: u8,
    premultiplied_alpha: u8,
    manage_canvas_size: u8,
    offscreen: u8,
    native_layer: P,
    opaque: u8,
}

#[repr(C)]
struct WinkContext {
    size: u32,
    api: i32,
    major: i32,
    minor: i32,
    flags: u32,
    share: P,
}

#[repr(C)]
struct WebGlAttributes {
    alpha: bool,
    depth: bool,
    stencil: bool,
    antialias: bool,
    premultiplied_alpha: bool,
    preserve_drawing_buffer: bool,
    power_preference: i32,
    fail_if_major_performance_caveat: bool,
    major_version: i32,
    minor_version: i32,
    enable_extensions_by_default: bool,
    explicit_swap_control: bool,
    proxy_context_to_main_thread: i32,
    render_via_offscreen_back_buffer: bool,
    desynchronized: bool,
}

crate::switches! {
    MERGED = "merged-sprite-draws",
    QUADS = "known-quad-indices",
    LATE = "late-uploads",
    BOUNDED = "bounded-draws",
    FIRST_VERTEX = "first-vertex-shading",
    FEWER_FRAMES = "fewer-frames-while-loading",
    TRANSLATED = "recorded-shaders",
}

static SURFACE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static VSYNC: AtomicBool = AtomicBool::new(true);

#[unsafe(no_mangle)]
pub extern "C" fn gl_motion(x: f64, y: f64, zoom: f64, w: i32, h: i32, surface: i32, tick: u32) {
    if mesa().is_some() && VSYNC.load(Ordering::Relaxed) {
        unsafe { gl_camera(x, y, zoom, w, h, surface, tick) };
    }
}

// The game turns vsync off while it loads.
pub fn gl_swap_interval(interval: i32) {
    VSYNC.store(interval != 0, Ordering::Relaxed);
    match SURFACE.load(Ordering::Relaxed) {
        s if s.is_null() => {}
        s => _ = unsafe { wink_swap_interval(s, interval) },
    }
}

pub fn gl_create(
    webgpu: bool,
    canvas: *const c_char,
    w: i32,
    h: i32,
) -> Result<(), (&'static str, i32)> {
    match webgpu {
        true => create_mesa(w, h),
        false => create_webgl2(canvas, w, h),
    }
}

// WINK_NO_FRAME: nobody sees the window.
pub const NO_FRAME: i32 = 1;

// WebGL2 shows a frame only when its thread's event loop runs.
#[unsafe(no_mangle)]
pub extern "C" fn gl_swap() -> i32 {
    sprites::flush();
    match SURFACE.load(Ordering::Relaxed) {
        s if s.is_null() => {
            // Frames closer than a display refresh replace each other.
            static SHOWN: Lock<f64> = Lock::new(0.0);
            let (vsync, now) = (VSYNC.load(Ordering::Relaxed), unsafe {
                emscripten_get_now()
            });
            if vsync || !FEWER_FRAMES.on() || now - SHOWN.with(|t| *t) >= 12.0 {
                SHOWN.with(|t| *t = now);
                unsafe { gl_frame(vsync) }
            } else {
                unsafe { emscripten_current_thread_process_queued_calls() };
                0
            }
        }
        s => unsafe {
            let r = wink_swap_buffers(s);
            emscripten_current_thread_process_queued_calls();
            r
        },
    }
}

// SDL resizes the WebGL2 canvas.
pub fn gl_resize(w: i32, h: i32) {
    let s = SURFACE.load(Ordering::Relaxed);
    if !s.is_null() {
        sprites::flush();
        unsafe { wink_surface_resize(s, w, h) };
    }
}

// Without a selector wink takes Module.winkCanvas. The game's alpha is not the page's.
fn create_mesa(w: i32, h: i32) -> Result<(), (&'static str, i32)> {
    const GL_ON_MAIN_THREAD: u32 = 1;
    const OPENGL_CORE: i32 = 1;
    let mut status = 0;
    let check = |call, r| match r {
        0 => Ok(()),
        r => Err((call, r)),
    };
    // wink refuses another build's file and translates what it lacks.
    let translated: &[u8] = if cfg!(target_pointer_width = "64") {
        b"/usr/share/factorio/shaders64"
    } else {
        b"/usr/share/factorio/shaders"
    };
    if TRANSLATED.on()
        && let Some(blob) = crate::bitmaps::checked(translated)
    {
        unsafe { gex_wgsl_cache_load(blob.as_ptr(), blob.len() as u32) };
    }
    unsafe {
        let mut i: WinkInit = core::mem::zeroed();
        wink_init_attribs_default(&mut i);
        i.flags = GL_ON_MAIN_THREAD;
        let mut s: WinkSurface = core::mem::zeroed();
        wink_surface_attribs_default(&mut s);
        (s.width, s.height, s.opaque) = (w, h, 1);
        // SDL sizes the game thread's canvas, not this one.
        s.manage_canvas_size = 1;
        let mut c: WinkContext = core::mem::zeroed();
        wink_context_attribs_default(&mut c);
        (c.api, c.major, c.minor) = (OPENGL_CORE, 3, 3);
        check("wink_init", wink_init(&i))?;
        let surface = wink_surface_create(&s, &mut status);
        if surface.is_null() {
            return Err(("wink_surface_create", status));
        }
        let context = wink_context_create(&c, &mut status);
        if context.is_null() {
            return Err(("wink_context_create", status));
        }
        check(
            "wink_make_current",
            wink_make_current(context, surface, surface),
        )?;
        SURFACE.store(surface, Ordering::Relaxed);
    }
    let raw: &'static Table = match mesa_table() {
        Ok(t) => Box::leak(Box::new(t)),
        Err(name) => panic!("mesa-wink has no gl{name}"),
    };
    MESA.store(raw as *const Table as *mut Table, Ordering::Release);
    // For GL's last vertex wink rewrites the indices of every flat-shaded draw.
    let convention = match FIRST_VERTEX.on() {
        true => FIRST_VERTEX_CONVENTION,
        false => LAST_VERTEX_CONVENTION,
    };
    match unsafe { wink_get_proc_address(c"glProvokingVertex".as_ptr()) } {
        p if p.is_null() => panic!("mesa-wink has no glProvokingVertex"),
        p => unsafe { core::mem::transmute::<P, unsafe extern "C" fn(u32)>(p)(convention) },
    }
    let range = unsafe { wink_get_proc_address(c"glDrawRangeElements".as_ptr()) };
    let instanced =
        unsafe { wink_get_proc_address(c"glDrawElementsInstancedBaseInstance".as_ptr()) };
    STATE.with(|s| {
        s.base_instance = true;
        s.draw_range =
            (!range.is_null()).then(|| unsafe { core::mem::transmute::<P, DrawRange>(range) });
        s.records.instanced = (!instanced.is_null())
            .then(|| unsafe { core::mem::transmute::<P, records::Instanced>(instanced) });
    });
    // A call that answers waits for the browser's main thread, so maps and timestamps are emulated.
    GL.store(Box::leak(Box::new(emulated(raw))), Ordering::Release);
    Ok(())
}

fn create_webgl2(canvas: *const c_char, w: i32, h: i32) -> Result<(), (&'static str, i32)> {
    let ctx = unsafe {
        let mut a: WebGlAttributes = core::mem::zeroed();
        emscripten_webgl_init_context_attributes(&mut a);
        (a.alpha, a.depth, a.stencil, a.antialias) = (false, true, true, false);
        (
            a.major_version,
            a.minor_version,
            a.enable_extensions_by_default,
        ) = (2, 0, true);
        emscripten_set_canvas_element_size(canvas, w, h);
        let ctx = emscripten_webgl_create_context(canvas, &a);
        if ctx <= 0 {
            return Err(("emscripten_webgl_create_context", ctx as i32));
        }
        match emscripten_webgl_make_context_current(ctx) {
            0 => ctx,
            r => return Err(("emscripten_webgl_make_context_current", r)),
        }
    };
    let has = |name: &CStr| unsafe { emscripten_webgl_enable_extension(ctx, name.as_ptr()) };
    STATE.with(|s| {
        s.base_instance =
            unsafe { emscripten_webgl_enable_WEBGL_draw_instanced_base_vertex_base_instance(ctx) };
        s.draw_range = Some(emscripten_glDrawRangeElements);
        s.indexed = has(c"OES_draw_buffers_indexed");
        let mut bits = 0;
        if has(c"EXT_disjoint_timer_query_webgl2") {
            unsafe { emscripten_glGetQueryiv(TIMESTAMP, QUERY_COUNTER_BITS, &mut bits) };
        }
        s.timer = bits > 0;
        s.extensions = [
            c"GL_ARB_base_instance",
            c"GL_ARB_copy_image",
            c"GL_ARB_timer_query",
        ]
        .into();
        if has(c"WEBGL_compressed_texture_s3tc") {
            s.extensions.push(c"GL_EXT_texture_compression_s3tc");
        }
    });
    GL.store(&WEBGL2 as *const Table as *mut Table, Ordering::Release);
    Ok(())
}

const TEXTURE0: u32 = 0x84C0;
const TEXTURE_2D: u32 = 0x0DE1;
const TEXTURE_BUFFER: u32 = 0x8C2A;
const TEXTURE_MAX_LEVEL: u32 = 0x813D;
const ARRAY_BUFFER: u32 = 0x8892;
const ARRAY_BUFFER_BINDING: u32 = 0x8894;
const ELEMENT_ARRAY_BUFFER: u32 = 0x8893;
const PIXEL_PACK_BUFFER: u32 = 0x88EB;
const PIXEL_UNPACK_BUFFER: u32 = 0x88EC;
const UNIFORM_BUFFER: u32 = 0x8A11;
const COPY_READ_BUFFER: u32 = 0x8F36;
const COPY_WRITE_BUFFER: u32 = 0x8F37;
const TRANSFORM_FEEDBACK_BUFFER: u32 = 0x8C8E;
const READ_ONLY: u32 = 0x88B8;
const WRITE_ONLY: u32 = 0x88B9;
const MAP_READ: u32 = 0x1;
const MAP_WRITE: u32 = 0x2;
const UNSIGNED_BYTE: u32 = 0x1401;
const UNSIGNED_SHORT: u32 = 0x1403;
const UNSIGNED_INT: u32 = 0x1405;
const VERSION: u32 = 0x1F02;
const SHADING_LANGUAGE_VERSION: u32 = 0x8B8C;
const EXTENSIONS: u32 = 0x1F03;
const NUM_EXTENSIONS: u32 = 0x821D;
const MAJOR_VERSION: u32 = 0x821B;
const MINOR_VERSION: u32 = 0x821C;
const MAX_TEXTURE_SIZE: u32 = 0x0D33;
const MAX_TEXTURE_BUFFER_SIZE: u32 = 0x8C2B;
const TIMESTAMP: u32 = 0x8E28;
const QUERY_COUNTER_BITS: u32 = 0x8864;
const QUERY_RESULT: u32 = 0x8866;
const FIRST_VERTEX_CONVENTION: u32 = 0x8E4D;
const LAST_VERTEX_CONVENTION: u32 = 0x8E4E;
const MAP_INVALIDATE_RANGE: u32 = 0x4;
const MAP_INVALIDATE_BUFFER: u32 = 0x8;
const MAX_UNITS: usize = 256;

#[derive(Default, Clone, Copy)]
struct Level {
    w: i32,
    h: i32,
    d: i32,
    format: u32,
    compressed: i32,
}

// stale: holds data the shadow never saw. pending: mapped bytes the GL buffer lacks.
#[derive(Default)]
struct Buffer {
    size: usize,
    shadow: Vec<u8>,
    stale: bool,
    map: (usize, usize, u32),
    pending: Pending,
    quads: Quads,
    eager: bool,
}

struct Mirror {
    texture: u32,
    buffer: u32,
    format: (u32, u32, u32, usize),
    rows: i32,
}

#[derive(Default, Clone, Copy)]
struct Attrib {
    buffer: u32,
    size: i32,
    kind: u32,
    normalized: u8,
    integer: bool,
    stride: i32,
    offset: usize,
    divisor: u32,
    base: u32,
}

#[derive(Default)]
struct Vao {
    element: u32,
    enabled: u32,
    attribs: [Attrib; 16],
    shifted: bool,
}

#[derive(Default, Clone, Copy)]
struct Unit {
    textures: [u32; 3],
    sampler: u32,
    buffer: bool,
}

struct State {
    programs: program::Programs,
    sprites: sprites::Sprites,
    records: records::Records,
    draw_range: Option<DrawRange>,
    base_instance: bool,
    indexed: bool,
    timer: bool,
    timestamps: BTreeMap<u32, i64>,
    extensions: Vec<&'static CStr>,
    unit: usize,
    units: Vec<Unit>,
    binding: [u32; 7],
    array: u32,
    vao: u32,
    vaos: BTreeMap<u32, Vao>,
    buffers: BTreeMap<u32, Buffer>,
    pending: Vec<u32>,
    mirrors: Vec<Mirror>,
    levels: BTreeMap<(u32, i32), Level>,
    // TEXTURE_MAX_LEVEL, and whether all levels are allocated at once
    storage: BTreeMap<u32, (i32, bool)>,
    // WebGL2 gives no compressed data back.
    blocks: BTreeMap<(u32, i32), Vec<u8>>,
    saving: bool,
    store: [i32; 10],
    framebuffer: u32,
    draw_framebuffer: u32,
    colors: BTreeMap<u32, u32>,
}

static STATE: Lock<State> = Lock::new(State {
    programs: program::Programs::new(),
    sprites: sprites::Sprites::new(),
    records: records::Records::new(),
    draw_range: None,
    base_instance: false,
    indexed: false,
    timer: false,
    timestamps: BTreeMap::new(),
    extensions: Vec::new(),
    unit: 0,
    units: Vec::new(),
    binding: [0; 7],
    array: 0,
    vao: 0,
    vaos: BTreeMap::new(),
    buffers: BTreeMap::new(),
    pending: Vec::new(),
    mirrors: Vec::new(),
    levels: BTreeMap::new(),
    storage: BTreeMap::new(),
    blocks: BTreeMap::new(),
    saving: false,
    store: [0, 0, 0, 4, 0, 0, 0, 0, 0, 4],
    framebuffer: 0,
    draw_framebuffer: 0,
    colors: BTreeMap::new(),
});

// WebGL2 has no TEXTURE_BUFFER, and the game never binds COPY_READ_BUFFER.
fn buffer_target(target: u32) -> u32 {
    match (target, mesa()) {
        (TEXTURE_BUFFER, None) => COPY_READ_BUFFER,
        (t, _) => t,
    }
}

fn buffer_slot(target: u32) -> usize {
    match target {
        ARRAY_BUFFER => 0,
        PIXEL_PACK_BUFFER => 1,
        PIXEL_UNPACK_BUFFER => 2,
        UNIFORM_BUFFER => 3,
        TEXTURE_BUFFER | COPY_READ_BUFFER => 4,
        COPY_WRITE_BUFFER => 5,
        TRANSFORM_FEEDBACK_BUFFER => 6,
        t => panic!("buffer target {t:#x} is not in GL 3.3"),
    }
}

fn attrib_bytes(size: i32, kind: u32) -> i32 {
    match kind {
        0x1400 | 0x1401 => size,
        0x1402 | 0x1403 | 0x140B => 2 * size,
        0x8D9F | 0x8368 => 4,
        _ => 4 * size,
    }
}

impl State {
    fn unit_at(&mut self, i: usize) -> &mut Unit {
        if self.units.len() <= i {
            self.units.resize(i + 1, Unit::default());
        }
        &mut self.units[i]
    }

    fn bound(&self, target: u32) -> u32 {
        match target {
            ELEMENT_ARRAY_BUFFER => self.vaos.get(&self.vao).map_or(0, |v| v.element),
            t => self.binding[buffer_slot(t)],
        }
    }

    fn bind(&mut self, target: u32, buffer: u32) {
        if target != ARRAY_BUFFER {
            self.make_eager(buffer);
        }
        match target {
            ELEMENT_ARRAY_BUFFER => self.vaos.entry(self.vao).or_default().element = buffer,
            t => self.binding[buffer_slot(t)] = buffer,
        }
    }

    // The game rebinds for each map. Only transfers and pointers need the real binding.
    fn current(&mut self, target: u32) -> u32 {
        if target == ARRAY_BUFFER {
            self.bind_array(self.binding[0]);
        }
        buffer_target(target)
    }

    fn bind_array(&mut self, buffer: u32) {
        if buffer != self.array {
            unsafe { raw!(BindBuffer(ARRAY_BUFFER, buffer)) }
            self.array = buffer;
        }
    }

    fn make_eager(&mut self, buffer: u32) {
        if buffer != 0 {
            self.upload(buffer, 0..usize::MAX);
            self.buffers.entry(buffer).or_default().eager = true;
        }
    }

    fn upload(&mut self, buffer: u32, range: Range<usize>) {
        let Some(b) = self.buffers.get_mut(&buffer) else {
            return;
        };
        let Some(bytes) = b.pending.take(range) else {
            return;
        };
        let p = b.shadow[bytes.clone()].as_ptr().cast_mut().cast();
        if b.pending.is_empty() {
            self.pending.retain(|&n| n != buffer);
        }
        self.bind_array(buffer);
        unsafe {
            raw!(BufferSubData(
                ARRAY_BUFFER,
                bytes.start as isize,
                bytes.len() as isize,
                p
            ))
        }
    }

    fn index_range(&self, count: usize, kind: u32, at: usize) -> Option<Range<usize>> {
        let element = self.vaos.get(&self.vao)?.element;
        let size = match kind {
            UNSIGNED_BYTE => 1,
            UNSIGNED_SHORT => 2,
            _ => 4,
        };
        let b = self.buffers.get(&element).filter(|b| !b.stale)?;
        b.quads.vertices(&b.shadow, size, at, count)
    }

    fn upload_for_draw(&mut self, vertices: Option<Range<usize>>, instances: Range<usize>) {
        if self.pending.is_empty() {
            return;
        }
        let Some(vao) = self.vaos.get(&self.vao) else {
            return;
        };
        let mut reads = [const { (0, 0..0) }; 16];
        let mut used = 0;
        for a in vao
            .attribs
            .iter()
            .filter(|a| self.pending.contains(&a.buffer))
        {
            let (bytes, stride) = (attrib_bytes(a.size, a.kind) as usize, a.stride as usize);
            let stride = match stride {
                0 => bytes,
                s => s,
            };
            let elements = match (a.divisor as usize, &vertices) {
                (0, Some(v)) => v.clone(),
                (0, None) => 0..usize::MAX,
                (d, _) => instances.start..instances.start + instances.len().div_ceil(d),
            };
            if elements.is_empty() {
                continue;
            }
            let at = |e: usize| a.offset.saturating_add(e.saturating_mul(stride));
            let range = at(elements.start)..at(elements.end - 1).saturating_add(bytes);
            let touches = |(b, r): &&mut (u32, Range<usize>)| {
                *b == a.buffer && r.start <= range.end && range.start <= r.end
            };
            match reads[..used].iter_mut().find(touches) {
                Some((_, r)) => *r = r.start.min(range.start)..r.end.max(range.end),
                None => {
                    reads[used] = (a.buffer, range);
                    used += 1;
                }
            }
        }
        for (buffer, range) in &reads[..used] {
            self.upload(*buffer, range.clone());
        }
    }

    fn map(&mut self, target: u32, offset: usize, len: usize, access: u32) -> P {
        let name = self.bound(target);
        let (size, stale) = self
            .buffers
            .get(&name)
            .map_or((0, false), |b| (b.size, b.stale));
        // The upload takes the whole mapped range, unwritten bytes too.
        let whole = stale && access & (MAP_INVALIDATE_RANGE | MAP_INVALIDATE_BUFFER) == 0;
        let read = match (whole, access & MAP_READ != 0) {
            (true, _) => 0..size,
            (false, true) => offset..offset + len,
            (false, false) => 0..0,
        };
        // The readback replaces pending bytes.
        self.upload(name, read.clone());
        if !read.is_empty() {
            self.current(target);
        }
        let b = self.buffers.entry(name).or_default();
        b.quads.invalidate(if whole { 0 } else { offset });
        b.shadow.resize(b.size, 0);
        if !read.is_empty() {
            b.stale &= !whole;
            let p = b.shadow.as_mut_ptr().wrapping_add(read.start);
            unsafe {
                raw!(GetBufferSubData(
                    buffer_target(target),
                    read.start as isize,
                    read.len() as isize,
                    p.cast()
                ))
            }
        }
        b.map = (offset, len, access);
        let range = b.shadow.get_mut(offset..offset + len);
        range
            .expect("glMapBufferRange beyond the buffer")
            .as_mut_ptr()
            .cast()
    }

    fn shift(&mut self, base: u32) {
        let vao = self.vaos.entry(self.vao).or_default();
        for (i, a) in vao.attribs.iter_mut().enumerate() {
            let target = if a.divisor == 0 { 0 } else { base };
            if a.base == target {
                continue;
            }
            a.base = target;
            let stride = if a.stride > 0 {
                a.stride
            } else {
                attrib_bytes(a.size, a.kind)
            };
            let at = (a.offset + target as usize * stride as usize) as P;
            unsafe {
                if self.array != a.buffer {
                    webgl::BindBuffer(ARRAY_BUFFER, a.buffer);
                    self.array = a.buffer;
                }
                match a.integer {
                    true => webgl::VertexAttribIPointer(i as u32, a.size, a.kind, a.stride, at),
                    false => webgl::VertexAttribPointer(
                        i as u32,
                        a.size,
                        a.kind,
                        a.normalized,
                        a.stride,
                        at,
                    ),
                }
            }
        }
        vao.shifted = vao.attribs.iter().any(|a| a.base != 0);
    }

    fn unshift(&mut self) {
        if self.vaos.get(&self.vao).is_some_and(|v| v.shifted) {
            self.shift(0);
        }
    }

    fn attrib(&mut self, index: u32) -> &mut Attrib {
        let vao = self.vaos.entry(self.vao).or_default();
        vao.attribs
            .get_mut(index as usize)
            .unwrap_or_else(|| panic!("vertex attribute {index} beyond 16"))
    }
}

fn names<'a>(n: i32, p: P) -> &'a [u32] {
    slice(addr(p), n.max(0) as usize)
}

extern "C" fn bind_buffer(target: u32, buffer: u32) {
    STATE.with(|s| s.bind(target, buffer));
    if target != ARRAY_BUFFER {
        unsafe { raw!(BindBuffer(buffer_target(target), buffer)) }
    }
}

extern "C" fn bind_buffer_base(target: u32, index: u32, buffer: u32) {
    STATE.with(|s| s.bind(target, buffer));
    unsafe { raw!(BindBufferBase(target, index, buffer)) }
}

extern "C" fn delete_buffers(n: i32, buffers: P) {
    STATE.with(|s| {
        for &b in names(n, buffers) {
            if b == 0 {
                continue;
            }
            // Another VAO can keep the buffer after its name is reused.
            if s.vaos
                .iter()
                .any(|(&id, v)| id != s.vao && v.attribs.iter().any(|a| a.buffer == b))
            {
                s.upload(b, 0..usize::MAX);
            }
            for a in s.vaos.values_mut().flat_map(|v| &mut v.attribs) {
                if a.buffer == b {
                    a.buffer = 0;
                }
            }
            s.buffers.remove(&b);
            s.pending.retain(|&n| n != b);
            s.mirrors.retain(|m| m.buffer != b);
            for x in s
                .binding
                .iter_mut()
                .chain([&mut s.array])
                .chain(s.vaos.values_mut().map(|v| &mut v.element))
            {
                if *x == b {
                    *x = 0;
                }
            }
        }
    });
    unsafe { raw!(DeleteBuffers(n, buffers)) }
}

extern "C" fn buffer_data(target: u32, size: isize, data: P, usage: u32) {
    STATE.with(|s| {
        unsafe { raw!(BufferData(s.current(target), size, data, usage)) }
        let name = s.bound(target);
        let b = s.buffers.entry(name).or_default();
        (b.size, b.map) = (size as usize, (0, 0, 0));
        b.pending.clear();
        b.quads.invalidate(0);
        s.pending.retain(|&n| n != name);
        if !b.shadow.is_empty() || target == ELEMENT_ARRAY_BUFFER {
            b.shadow.resize(b.size, 0);
            if !data.is_null() {
                b.shadow.copy_from_slice(slice(addr(data), b.size));
                if target == ELEMENT_ARRAY_BUFFER && QUADS.on() {
                    b.quads = Quads::uploaded(&b.shadow);
                }
            }
        }
        b.stale = b.shadow.is_empty() && !data.is_null();
        if !data.is_null() {
            s.refresh(name, 0, usize::MAX);
        }
    })
}

// Pending bytes uploaded later must not undo this write.
extern "C" fn buffer_sub_data(target: u32, offset: isize, size: isize, data: P) {
    STATE.with(|s| {
        unsafe { raw!(BufferSubData(s.current(target), offset, size, data)) }
        let name = s.bound(target);
        let b = s.buffers.entry(name).or_default();
        let (at, n) = (offset as usize, size as usize);
        b.quads.invalidate(at);
        match (b.shadow.get_mut(at..at.saturating_add(n)), data.is_null()) {
            (Some(shadow), false) => shadow.copy_from_slice(slice(addr(data), n)),
            (None, false) => b.stale |= b.shadow.is_empty(),
            (_, true) => {}
        }
        s.refresh(name, at, at.saturating_add(n));
    })
}

extern "C" fn get_buffer_sub_data(target: u32, offset: isize, size: isize, data: P) {
    let point = STATE.with(|s| {
        let (name, at) = (s.bound(target), offset as usize);
        s.upload(name, at..at.saturating_add(size as usize));
        s.current(target)
    });
    unsafe { raw!(GetBufferSubData(point, offset, size, data)) }
}

extern "C" fn map_buffer_range(target: u32, offset: isize, len: isize, access: u32) -> P {
    STATE.with(|s| s.map(target, offset as usize, len as usize, access))
}

extern "C" fn map_buffer(target: u32, access: u32) -> P {
    STATE.with(|s| {
        let name = s.bound(target);
        let size = s.buffers.get(&name).map_or(0, |b| b.size);
        let access = match access {
            READ_ONLY => MAP_READ,
            WRITE_ONLY => MAP_WRITE,
            _ => MAP_READ | MAP_WRITE,
        };
        s.map(target, 0, size, access)
    })
}

extern "C" fn unmap_buffer(target: u32) -> u8 {
    STATE.with(|s| {
        let name = s.bound(target);
        let Some(b) = s.buffers.get_mut(&name) else {
            return 0;
        };
        let (offset, len, access) = core::mem::take(&mut b.map);
        // a stale shadow holds only what was mapped, so it cannot join ranges
        match (access & MAP_WRITE != 0, b.eager || b.stale || !LATE.on()) {
            (false, _) => {}
            (true, false) => {
                b.pending.mark(offset..offset + len);
                if len > 0 && !s.pending.contains(&name) {
                    s.pending.push(name);
                }
            }
            (true, true) => {
                let p = b.shadow[offset..].as_ptr().cast_mut().cast();
                unsafe {
                    raw!(BufferSubData(
                        s.current(target),
                        offset as isize,
                        len as isize,
                        p
                    ))
                }
                s.refresh(name, offset, offset + len);
            }
        }
        1
    })
}

extern "C" fn get_string(name: u32) -> P {
    match name {
        VERSION => c"3.3 (WebGL 2.0)".as_ptr() as P,
        SHADING_LANGUAGE_VERSION => c"3.30".as_ptr() as P,
        n => unsafe { webgl::GetString(n) },
    }
}

extern "C" fn get_string_i(name: u32, index: u32) -> P {
    match name {
        EXTENSIONS => STATE.with(|s| {
            s.extensions
                .get(index as usize)
                .map_or(null_mut(), |e| e.as_ptr() as P)
        }),
        n => panic!("glGetStringi({n:#x}): only GL_EXTENSIONS is defined"),
    }
}

extern "C" fn get_integerv(pname: u32, data: P) {
    let v = match pname {
        ARRAY_BUFFER_BINDING => STATE.with(|s| s.binding[0] as i32),
        _ if mesa().is_some() => return unsafe { raw!(GetIntegerv(pname, data)) },
        NUM_EXTENSIONS => STATE.with(|s| s.extensions.len() as i32),
        MAJOR_VERSION | MINOR_VERSION => 3,
        MAX_TEXTURE_BUFFER_SIZE => {
            let mut max = 0i32;
            unsafe { webgl::GetIntegerv(MAX_TEXTURE_SIZE, (&raw mut max).cast()) };
            max.saturating_mul(unsafe { gl_texture_buffer_width } as i32)
        }
        p => return unsafe { webgl::GetIntegerv(p, data) },
    };
    wr(addr(data), v)
}

extern "C" fn color_mask_i(index: u32, r: u8, g: u8, b: u8, a: u8) {
    match (STATE.with(|s| s.indexed), index) {
        (true, i) => unsafe { gl_color_mask_i(i, r, g, b, a) },
        // Without the extension one mask applies to all buffers.
        (false, 0) => unsafe { emscripten_glColorMask(r, g, b, a) },
        (false, _) => {}
    }
}

// The game uses timestamps unconditionally.
extern "C" fn query_counter(id: u32, target: u32) {
    match STATE.with(|s| s.timer) {
        true => unsafe { emscripten_glQueryCounterEXT(id, target) },
        false => {
            let now = crate::clock(1).unwrap_or(0);
            STATE.with(|s| s.timestamps.insert(id, now));
        }
    }
}

extern "C" fn get_query_object_i64v(id: u32, pname: u32, params: P) {
    match STATE.with(|s| (s.timer, s.timestamps.get(&id).copied())) {
        (true, _) => unsafe { emscripten_glGetQueryObjecti64vEXT(id, pname, params) },
        (false, t) => wr(
            addr(params),
            match pname {
                QUERY_RESULT => t.unwrap_or(0),
                _ => 1,
            },
        ),
    }
}

extern "C" fn bind_vertex_array(array: u32) {
    STATE.with(|s| s.vao = array);
    unsafe { raw!(BindVertexArray(array)) }
}

extern "C" fn delete_vertex_arrays(n: i32, arrays: P) {
    STATE.with(|s| {
        for a in names(n, arrays) {
            s.vaos.remove(a);
            if s.vao == *a {
                s.vao = 0;
            }
        }
    });
    unsafe { raw!(DeleteVertexArrays(n, arrays)) }
}

fn specify(
    index: u32,
    size: i32,
    kind: u32,
    normalized: u8,
    integer: bool,
    stride: i32,
    offset: P,
) {
    STATE.with(|s| {
        let buffer = s.bound(ARRAY_BUFFER);
        s.bind_array(buffer);
        let a = s.attrib(index);
        *a = Attrib {
            buffer,
            size,
            kind,
            normalized,
            integer,
            stride,
            offset: offset as usize,
            base: 0,
            ..*a
        };
    })
}

extern "C" fn vertex_attrib_pointer(
    index: u32,
    size: i32,
    kind: u32,
    normalized: u8,
    stride: i32,
    offset: P,
) {
    specify(index, size, kind, normalized, false, stride, offset);
    unsafe {
        raw!(VertexAttribPointer(
            index, size, kind, normalized, stride, offset
        ))
    }
}

extern "C" fn vertex_attrib_i_pointer(index: u32, size: i32, kind: u32, stride: i32, offset: P) {
    specify(index, size, kind, 0, true, stride, offset);
    unsafe { raw!(VertexAttribIPointer(index, size, kind, stride, offset)) }
}

extern "C" fn vertex_attrib_divisor(index: u32, divisor: u32) {
    STATE.with(|s| s.attrib(index).divisor = divisor);
    unsafe { raw!(VertexAttribDivisor(index, divisor)) }
}

fn elements(first: i32, count: i32) -> Range<usize> {
    let first = first.max(0) as usize;
    first..first + count.max(0) as usize
}

extern "C" fn draw_arrays_instanced_base_instance(
    mode: u32,
    first: i32,
    count: i32,
    instances: i32,
    base: u32,
) {
    match STATE.with(|s| {
        let instanced = base as usize..base as usize + instances.max(0) as usize;
        s.upload_for_draw(Some(elements(first, count)), instanced);
        if !s.base_instance {
            s.shift(base);
        }
        s.base_instance
    }) {
        true => unsafe {
            raw!(DrawArraysInstancedBaseInstance(
                mode, first, count, instances, base
            ))
        },
        false => unsafe { emscripten_glDrawArraysInstanced(mode, first, count, instances) },
    }
}

extern "C" fn draw_arrays(mode: u32, first: i32, count: i32) {
    STATE.with(|s| {
        s.upload_for_draw(Some(elements(first, count)), 0..1);
        s.unshift();
    });
    unsafe { raw!(DrawArrays(mode, first, count)) }
}

extern "C" fn draw_elements(mode: u32, count: i32, kind: u32, indices: P) {
    STATE.with(|s| {
        s.unshift();
        if MERGED.on()
            && s.draw_range.is_some()
            && s.queue_sprites(mode, count, kind, indices as usize)
        {
            return;
        }
        if !s.pending.is_empty() {
            let vertices = s.index_range(count.max(0) as usize, kind, indices as usize);
            s.upload_for_draw(vertices.clone(), 0..1);
            // Smaller uploads do not wait for draws from the rest of the buffer.
            if let (Some(draw), Some(v)) = (s.draw_range.filter(|_| BOUNDED.on()), vertices)
                && kind == UNSIGNED_INT
                && !v.is_empty()
                && v.end <= i32::MAX as usize
            {
                unsafe { draw(mode, v.start as u32, v.end as u32 - 1, count, kind, indices) };
                return;
            }
        }
        unsafe { raw!(DrawElements(mode, count, kind, indices)) }
    });
}

fn guest_source<'a>(count: i32, strings: P, lens: P) -> Cow<'a, [u8]> {
    let strings = slice::<u64>(addr(strings), count.max(0) as usize);
    let part = |(i, &s): (usize, &u64)| {
        if !lens.is_null()
            && let n @ 0.. = rd::<i32>(addr(lens) + 4 * i as u64)
        {
            return slice(s, n as usize);
        }
        cstr(s)
    };
    match strings {
        [s] => Cow::Borrowed(part((0, s))),
        _ => Cow::Owned(strings.iter().enumerate().flat_map(part).copied().collect()),
    }
}

extern "C" fn mesa_shader_source(shader: u32, count: i32, strings: P, lens: P) {
    let src = guest_source(count, strings, lens);
    let pair = lookup_shader(&src).map_or(core::ptr::null(), |s| s.pair[0]);
    STATE.with(|s| s.programs.source(shader, pair));
    let (ptr, len) = (src.as_ptr(), src.len() as i32);
    unsafe {
        raw!(ShaderSource(
            shader,
            1,
            &raw const ptr as P,
            &raw const len as P
        ))
    }
}

fn lookup_shader(src: &[u8]) -> Option<&'static Shader> {
    let table = unsafe {
        core::slice::from_raw_parts(
            (&raw const gl_shader_variants).cast::<Shader>(),
            gl_shaders_len as usize,
        )
    };
    let found = table.binary_search_by(|s| {
        (s.src_len as usize)
            .cmp(&src.len())
            .then_with(|| slice::<u8>(addr(s.src), src.len()).cmp(src))
    });
    Some(&table[found.ok()?])
}

extern "C" fn shader_source(shader: u32, count: i32, strings: P, lens: P) {
    let src = &guest_source(count, strings, lens)[..];
    let Some(s) = lookup_shader(src) else {
        let head = &src[..src.len().min(300)];
        panic!(
            "glShaderSource: no GLSL ES form of this {}-byte shader in the shader table (run just assets):\n{}",
            src.len(),
            core::str::from_utf8(head).unwrap_or("(not UTF-8)")
        )
    };
    STATE.with(|g| g.programs.source(shader, s.pair[1]));
    let (ptr, len) = (s.out, s.out_len as i32);
    unsafe { webgl::ShaderSource(shader, 1, &raw const ptr as P, &raw const len as P) }
}
