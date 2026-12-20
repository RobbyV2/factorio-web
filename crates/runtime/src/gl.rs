// The game's GL 3.3 calls on one of two backends, chosen once at context creation: Mesa from mesa-wink on
// WebGPU, or Emscripten's WebGL2 bindings plus emulation of what WebGL2 lacks.
#![allow(non_snake_case, clippy::too_many_arguments)]

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char, c_void};
use core::ops::Range;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, Ordering};

use crate::geometry::{Pending, Quads};
use crate::{Lock, addr, cstr, imports, rd, slice, slice_mut, wr};

mod program;
mod sprites;

type P = *mut c_void;
type DrawRange = unsafe extern "C" fn(u32, u32, u32, i32, u32, P);

macro_rules! pick {
    ($a:path, $b:path) => {
        $a
    };
    (, $b:path) => {
        $b
    };
}
pub(crate) use pick;

// These four handlers decide whether a run can continue. Every other GL
// operation observes or changes state and must first submit pending draws.
macro_rules! before {
    (DrawElements) => {};
    (ActiveTexture) => {};
    (BindTexture) => {};
    (BindSampler) => {};
    ($name:ident) => {
        sprites::flush()
    };
}

// Each GL function once: its guest entry imp_glX, Mesa's glX on WebGPU, and on WebGL2 either Emscripten's
// emscripten_glX or the emulation after `=>`.
macro_rules! gl {
    ($($name:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $(=> $emu:path)?;)*) => {
        #[derive(Clone, Copy)]
        struct Table {
            $($name: unsafe extern "C" fn($($t),*) $(-> $r)?,)*
        }

        // Emulated entries without an Emscripten binding stay unreferenced, so never imported.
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

        imports! {$(
            #[export_name = concat!("imp_gl", stringify!($name))]
            fn $name($($a: $t),*) $(-> $r)? {
                before!($name);
                unsafe { (gl().$name)($($a),*) }
            }
        )*}

        // The guest address of the entry for a GL function name, 0 for none: what SDL_GL_GetProcAddress answers.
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
    ActiveTexture(texture: u32) => active_texture;
    AttachShader(program: u32, shader: u32);
    BeginQuery(target: u32, id: u32);
    BindBuffer(target: u32, buffer: u32) => bind_buffer;
    BindBufferBase(target: u32, index: u32, buffer: u32) => bind_buffer_base;
    BindFramebuffer(target: u32, framebuffer: u32) => bind_framebuffer;
    BindSampler(unit: u32, sampler: u32) => bind_sampler;
    BindTexture(target: u32, texture: u32) => bind_texture;
    BindVertexArray(array: u32) => bind_vertex_array;
    BlendEquationSeparate(rgb: u32, alpha: u32);
    BlendFuncSeparate(src_rgb: u32, dst_rgb: u32, src_alpha: u32, dst_alpha: u32);
    BlitFramebuffer(sx0: i32, sy0: i32, sx1: i32, sy1: i32, dx0: i32, dy0: i32, dx1: i32, dy1: i32, mask: u32, filter: u32);
    BufferData(target: u32, size: isize, data: P, usage: u32) => buffer_data;
    BufferSubData(target: u32, offset: isize, size: isize, data: P) => buffer_sub_data;
    Clear(mask: u32) => clear;
    ClearColor(r: f32, g: f32, b: f32, a: f32);
    ColorMaski(index: u32, r: u8, g: u8, b: u8, a: u8) => color_mask_i;
    CompileShader(shader: u32);
    CompressedTexImage2D(target: u32, level: i32, format: u32, w: i32, h: i32, border: i32, size: i32, data: P) => compressed_tex_image_2d;
    CompressedTexSubImage2D(target: u32, level: i32, x: i32, y: i32, w: i32, h: i32, format: u32, size: i32, data: P) => compressed_tex_sub_image_2d;
    CompressedTexSubImage3D(target: u32, level: i32, x: i32, y: i32, z: i32, w: i32, h: i32, d: i32, format: u32, size: i32, data: P);
    CopyImageSubData(src: u32, src_target: u32, src_level: i32, sx: i32, sy: i32, sz: i32, dst: u32, dst_target: u32, dst_level: i32, dx: i32, dy: i32, dz: i32, w: i32, h: i32, d: i32) => copy_image_sub_data;
    CopyTexSubImage2D(target: u32, level: i32, dx: i32, dy: i32, x: i32, y: i32, w: i32, h: i32);
    CopyTexSubImage3D(target: u32, level: i32, dx: i32, dy: i32, dz: i32, x: i32, y: i32, w: i32, h: i32);
    CreateProgram() -> u32;
    CreateShader(kind: u32) -> u32;
    DeleteBuffers(n: i32, buffers: P) => delete_buffers;
    DeleteFramebuffers(n: i32, framebuffers: P) => delete_framebuffers;
    DeleteProgram(program: u32);
    DeleteQueries(n: i32, ids: P);
    DeleteSamplers(n: i32, samplers: P);
    DeleteShader(shader: u32);
    DeleteTextures(n: i32, textures: P) => delete_textures;
    DeleteVertexArrays(n: i32, arrays: P) => delete_vertex_arrays;
    DetachShader(program: u32, shader: u32);
    Disable(cap: u32);
    DisableVertexAttribArray(index: u32);
    DrawArrays(mode: u32, first: i32, count: i32) => draw_arrays;
    DrawArraysInstancedBaseInstance(mode: u32, first: i32, count: i32, instances: i32, base: u32) => draw_arrays_instanced_base_instance;
    DrawBuffers(n: i32, bufs: P);
    DrawElements(mode: u32, count: i32, kind: u32, indices: P) => draw_elements;
    Enable(cap: u32);
    EnableVertexAttribArray(index: u32);
    EndQuery(target: u32);
    Finish();
    Flush();
    FramebufferTexture2D(target: u32, attachment: u32, tex_target: u32, texture: u32, level: i32) => framebuffer_texture_2d;
    GenBuffers(n: i32, buffers: P);
    GenerateMipmap(target: u32) => generate_mipmap;
    GenFramebuffers(n: i32, framebuffers: P);
    GenQueries(n: i32, ids: P);
    GenSamplers(n: i32, samplers: P);
    GenTextures(n: i32, textures: P);
    GenVertexArrays(n: i32, arrays: P);
    GetCompressedTexImage(target: u32, level: i32, data: P) => get_compressed_tex_image;
    GetError() -> u32;
    GetBufferSubData(target: u32, offset: isize, size: isize, data: P) => get_buffer_sub_data;
    GetIntegerv(pname: u32, data: P) => get_integerv;
    GetProgramInfoLog(program: u32, size: i32, len: P, log: P);
    GetProgramiv(program: u32, pname: u32, params: P);
    GetQueryObjecti64v(id: u32, pname: u32, params: P) => get_query_object_i64v;
    GetShaderInfoLog(shader: u32, size: i32, len: P, log: P);
    GetShaderiv(shader: u32, pname: u32, params: P);
    GetString(name: u32) -> P => get_string;
    GetStringi(name: u32, index: u32) -> P => get_string_i;
    GetTexImage(target: u32, level: i32, format: u32, kind: u32, pixels: P) => get_tex_image;
    GetTexLevelParameteriv(target: u32, level: i32, pname: u32, params: P) => get_tex_level_parameter_iv;
    GetUniformBlockIndex(program: u32, name: P) -> u32;
    GetUniformLocation(program: u32, name: P) -> i32;
    LinkProgram(program: u32);
    MapBuffer(target: u32, access: u32) -> P => map_buffer;
    MapBufferRange(target: u32, offset: isize, len: isize, access: u32) -> P => map_buffer_range;
    PixelStorei(pname: u32, param: i32) => pixel_store_i;
    QueryCounter(id: u32, target: u32) => query_counter;
    ReadPixels(x: i32, y: i32, w: i32, h: i32, format: u32, kind: u32, pixels: P);
    SamplerParameterf(sampler: u32, pname: u32, param: f32) => sampler_parameter_f;
    SamplerParameterfv(sampler: u32, pname: u32, params: P) => sampler_parameter_fv;
    SamplerParameteri(sampler: u32, pname: u32, param: i32) => sampler_parameter_i;
    Scissor(x: i32, y: i32, w: i32, h: i32);
    ShaderSource(shader: u32, count: i32, strings: P, lens: P) => shader_source;
    StencilFunc(func: u32, reference: i32, mask: u32);
    StencilMask(mask: u32);
    StencilOp(fail: u32, zfail: u32, zpass: u32);
    TexBuffer(target: u32, format: u32, buffer: u32) => tex_buffer;
    TexImage2D(target: u32, level: i32, internal: i32, w: i32, h: i32, border: i32, format: u32, kind: u32, pixels: P) => tex_image_2d;
    TexImage3D(target: u32, level: i32, internal: i32, w: i32, h: i32, d: i32, border: i32, format: u32, kind: u32, pixels: P) => tex_image_3d;
    TexParameteri(target: u32, pname: u32, param: i32) => tex_parameter_i;
    TexSubImage2D(target: u32, level: i32, x: i32, y: i32, w: i32, h: i32, format: u32, kind: u32, pixels: P) => tex_sub_image_2d;
    TexSubImage3D(target: u32, level: i32, x: i32, y: i32, z: i32, w: i32, h: i32, d: i32, format: u32, kind: u32, pixels: P) => tex_sub_image_3d;
    Uniform1i(location: i32, v: i32);
    UniformBlockBinding(program: u32, index: u32, binding: u32);
    UnmapBuffer(target: u32) -> u8 => unmap_buffer;
    UseProgram(program: u32);
    VertexAttribDivisor(index: u32, divisor: u32) => vertex_attrib_divisor;
    VertexAttribIPointer(index: u32, size: i32, kind: u32, stride: i32, offset: P) => vertex_attrib_i_pointer;
    VertexAttribPointer(index: u32, size: i32, kind: u32, normalized: u8, stride: i32, offset: P) => vertex_attrib_pointer;
    Viewport(x: i32, y: i32, w: i32, h: i32);
}

static GL: AtomicPtr<Table> = AtomicPtr::new(&WEBGL2 as *const Table as *mut Table);

fn gl() -> &'static Table {
    unsafe { &*GL.load(Ordering::Acquire) }
}

// Mesa's own entries on WebGPU, which the emulations shared by both backends call; none on WebGL2.
static MESA: AtomicPtr<Table> = AtomicPtr::new(null_mut());

fn mesa() -> Option<&'static Table> {
    unsafe { MESA.load(Ordering::Acquire).as_ref() }
}

// The backend's own entry: Mesa's, or Emscripten's WebGL2 binding.
macro_rules! raw {
    ($name:ident($($a:expr),*)) => {
        match mesa() {
            Some(m) => (m.$name)($($a),*),
            None => webgl::$name($($a),*),
        }
    };
}

imports! {
    // A guest callback is no host function pointer; debug output stays inside the driver.
    fn imp_glDebugMessageCallback(_callback: u64, _user: u64) {}

    fn imp_glDebugMessageControl(_source: u32, _kind: u32, _severity: u32, _n: i32, _ids: u64, _enabled: u8) {}
}

unsafe extern "C" {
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
    fn gl_frame();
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
    fn emscripten_glQueryCounterEXT(id: u32, target: u32);
    fn emscripten_glGetQueryObjecti64vEXT(id: u32, pname: u32, params: P);
    fn emscripten_glGetQueryiv(target: u32, pname: u32, params: *mut i32);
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
    // gl.js: OES_draw_buffers_indexed, which Emscripten does not bind.
    fn gl_color_mask_i(index: u32, r: u8, g: u8, b: u8, a: u8);
    // The table `fw assets` generates from the game's shaders.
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
    pair: *const u8,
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

static SURFACE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

// Creates the GL context on the calling thread and routes every imp_gl* entry to its backend. On WebGPU the
// GL runs on the browser's main thread (wink's GL_ON_MAIN_THREAD) on the page's Module.winkCanvas; WebGL2 runs on
// this thread, which Emscripten gave the canvas at startup. A failure names the call and the status it returned.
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

// Presents a frame and runs the calls other threads queued for this one, such as SDL's input events, as a return
// to the event loop would. WebGL2 shows a frame only when its thread's event loop runs, so the thread suspends
// (JSPI) until its next animation frame; wink presents from the browser's main thread and paces the swap itself.
#[unsafe(no_mangle)]
pub extern "C" fn gl_swap() -> i32 {
    match SURFACE.load(Ordering::Relaxed) {
        s if s.is_null() => {
            unsafe { gl_frame() };
            0
        }
        s => unsafe {
            sprites::flush();
            let r = wink_swap_buffers(s);
            emscripten_current_thread_process_queued_calls();
            r
        },
    }
}

// Follows the window's drawable size. SDL resizes the WebGL2 canvas itself.
pub fn gl_resize(w: i32, h: i32) {
    let s = SURFACE.load(Ordering::Relaxed);
    if !s.is_null() {
        sprites::flush();
        unsafe { wink_surface_resize(s, w, h) };
    }
}

// The page's Module.canvas is a stand-in on WebGPU (Emscripten moves it to the game's thread), so wink draws on
// Module.winkCanvas, which it takes when given no selector. Opaque as WebGL2's: the game's alpha is not the page's.
fn create_mesa(w: i32, h: i32) -> Result<(), (&'static str, i32)> {
    const GL_ON_MAIN_THREAD: u32 = 1;
    const OPENGL_CORE: i32 = 1;
    let mut status = 0;
    let check = |call, r| match r {
        0 => Ok(()),
        r => Err((call, r)),
    };
    unsafe {
        let mut i: WinkInit = core::mem::zeroed();
        wink_init_attribs_default(&mut i);
        i.flags = GL_ON_MAIN_THREAD;
        let mut s: WinkSurface = core::mem::zeroed();
        wink_surface_attribs_default(&mut s);
        (s.width, s.height, s.opaque) = (w, h, 1);
        // SDL sizes the canvas the page transferred to the game's thread, not this one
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
    // The game's flat varyings hold one value per primitive, as its Direct3D and Metal renderers (first vertex) need,
    // so the first vertex provokes as in WebGPU; for GL's last, wink rewrites every flat-shaded draw's indices.
    match unsafe { wink_get_proc_address(c"glProvokingVertex".as_ptr()) } {
        p if p.is_null() => panic!("mesa-wink has no glProvokingVertex"),
        p => unsafe {
            core::mem::transmute::<P, unsafe extern "C" fn(u32)>(p)(FIRST_VERTEX_CONVENTION)
        },
    }
    let range = unsafe { wink_get_proc_address(c"glDrawRangeElements".as_ptr()) };
    STATE.with(|s| {
        s.base_instance = true;
        s.draw_range =
            (!range.is_null()).then(|| unsafe { core::mem::transmute::<P, DrawRange>(range) });
    });
    // Mesa runs GL on the browser's main thread, so a call that answers waits for it: maps hand out runtime memory
    // uploaded as on WebGL2, which tracks draws and vertex attributes for it, and timestamps are the CPU's.
    let table = Table {
        ActiveTexture: sprites::active_texture,
        AttachShader: program::attach_shader,
        BeginQuery: sprites::begin_query,
        BindSampler: sprites::bind_sampler,
        BindTexture: sprites::bind_texture,
        CompileShader: program::compile_shader,
        DeleteProgram: program::delete_program,
        DeleteSamplers: sprites::delete_samplers,
        DeleteShader: program::delete_shader,
        DeleteTextures: sprites::delete_textures,
        DetachShader: program::detach_shader,
        DisableVertexAttribArray: sprites::disable_vertex_attrib_array,
        EnableVertexAttribArray: sprites::enable_vertex_attrib_array,
        EndQuery: sprites::end_query,
        FramebufferTexture2D: sprites::framebuffer_texture_2d,
        LinkProgram: program::link_program,
        Uniform1i: program::uniform_1i,
        UniformBlockBinding: program::uniform_block_binding,
        UseProgram: program::use_program,
        BindBuffer: bind_buffer,
        BindBufferBase: bind_buffer_base,
        BindVertexArray: bind_vertex_array,
        BufferData: buffer_data,
        BufferSubData: buffer_sub_data,
        DeleteBuffers: delete_buffers,
        DeleteVertexArrays: delete_vertex_arrays,
        DrawArrays: draw_arrays,
        DrawArraysInstancedBaseInstance: draw_arrays_instanced_base_instance,
        DrawElements: draw_elements,
        GetBufferSubData: get_buffer_sub_data,
        GetIntegerv: get_integerv,
        GetQueryObjecti64v: get_query_object_i64v,
        MapBuffer: map_buffer,
        MapBufferRange: map_buffer_range,
        QueryCounter: query_counter,
        ShaderSource: mesa_shader_source,
        TexBuffer: tex_buffer,
        UnmapBuffer: unmap_buffer,
        VertexAttribDivisor: vertex_attrib_divisor,
        VertexAttribIPointer: vertex_attrib_i_pointer,
        VertexAttribPointer: vertex_attrib_pointer,
        ..*raw
    };
    GL.store(Box::leak(Box::new(table)), Ordering::Release);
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
const TEXTURE_2D_ARRAY: u32 = 0x8C1A;
const TEXTURE_3D: u32 = 0x806F;
const TEXTURE_BUFFER: u32 = 0x8C2A;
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
const READ_FRAMEBUFFER: u32 = 0x8CA8;
const COLOR_BUFFER_BIT: u32 = 0x4000;
const READ_FRAMEBUFFER_BINDING: u32 = 0x8CAA;
const COLOR_ATTACHMENT0: u32 = 0x8CE0;
const RGBA: u32 = 0x1908;
const BGRA: u32 = 0x80E1;
const RGBA_INTEGER: u32 = 0x8D99;
const UNSIGNED_BYTE: u32 = 0x1401;
const UNSIGNED_SHORT: u32 = 0x1403;
const UNSIGNED_INT: u32 = 0x1405;
const UNSIGNED_INT_8_8_8_8_REV: u32 = 0x8367;
const UNPACK_ROW_LENGTH: u32 = 0x0CF2;
const UNPACK_SKIP_ROWS: u32 = 0x0CF3;
const UNPACK_SKIP_PIXELS: u32 = 0x0CF4;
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
const KEPT_BYTES: i32 = 1 << 20;
const MAP_INVALIDATE_RANGE: u32 = 0x4;
const MAP_INVALIDATE_BUFFER: u32 = 0x8;
const PACK_ROW_LENGTH: u32 = 0x0D02;
const PACK_SKIP_ROWS: u32 = 0x0D03;
const PACK_SKIP_PIXELS: u32 = 0x0D04;
const RG32UI: u32 = 0x823C;
const RGBA8: u32 = 0x8058;
const RGBA32UI: u32 = 0x8D70;
const MAX_UNITS: usize = 256;

#[derive(Default, Clone, Copy)]
struct Level {
    w: i32,
    h: i32,
    d: i32,
    format: u32,
    compressed: i32,
}

// `stale`: the buffer holds data the shadow, not yet allocated then, never saw. `pending`: bytes written through a
// map that the GL buffer lacks. The game maps all of a buffer's free space and writes a little of it, so a vertex
// buffer's mapped bytes go up when a draw reads them; one ever bound otherwise (`eager`) or stale takes them at unmap.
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

// A texture unit: its 2D, 2D array and 3D textures, the game's sampler, and whether the 2D binding holds a
// texture buffer's stand-in, which GL samples without the unit's sampler.
#[derive(Default, Clone, Copy)]
struct Unit {
    textures: [u32; 3],
    sampler: u32,
    buffer: bool,
}

// Shadow of the GL state the emulations depend on.
struct State {
    programs: program::Programs,
    sprites: sprites::Sprites,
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
    // buffers with pending bytes
    pending: Vec<u32>,
    mirrors: Vec<Mirror>,
    levels: BTreeMap<(u32, i32), Level>,
    // CPU copies of small compressed 2D levels, the only compressed data WebGL2 can give back (the game reads its
    // GPU compression test images). While `saving`, gl.js keeps the larger ones for the game's atlas cache.
    blocks: BTreeMap<(u32, i32), Vec<u8>>,
    saving: bool,
    store: [i32; 10],
    framebuffer: u32,
    draw_framebuffer: u32,
    // the internal format of each framebuffer's first color attachment
    colors: BTreeMap<u32, u32>,
}

static STATE: Lock<State> = Lock::new(State {
    programs: program::Programs::new(),
    sprites: sprites::Sprites::new(),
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
    blocks: BTreeMap::new(),
    saving: false,
    store: [0, 0, 0, 4, 0, 0, 0, 0, 0, 4],
    framebuffer: 0,
    draw_framebuffer: 0,
    colors: BTreeMap::new(),
});

fn texture_slot(target: u32) -> Option<usize> {
    match target {
        TEXTURE_2D | TEXTURE_BUFFER => Some(0),
        TEXTURE_2D_ARRAY => Some(1),
        TEXTURE_3D => Some(2),
        _ => None,
    }
}

// WebGL2 has no TEXTURE_BUFFER binding point; COPY_READ_BUFFER, which the game never binds, stands in.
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

// Pixel store state: unpack row length, skip rows, skip pixels, alignment, skip images, image height, then the
// same first four for pack.
fn store_slot(pname: u32) -> Option<usize> {
    match pname {
        0x0CF2..=0x0CF5 => Some((pname - 0x0CF2) as usize),
        0x806D | 0x806E => Some((pname - 0x806D) as usize + 4),
        0x0D02..=0x0D05 => Some((pname - 0x0D02) as usize + 6),
        _ => None,
    }
}

// Bytes a transfer of w x h pixels (by d images for 3D) of `bytes` each spans under pixel store state s.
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

// The 2D texture format holding a texture buffer: (internal format, format, type, bytes per texel).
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

// RGBA8 texels of BC1 to BC5 blocks, as desktop GL decodes a compressed level for glGetTexImage.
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

// A BC1 color block. `three` is the alpha of the black entry of DXT1's three-color blocks (color0 <= color1);
// BC2 and BC3 always interpolate four colors.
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

// A BC4 channel block, which is also BC3's alpha.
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

// Bytes per 4 x 4 block of the compressed formats WebGL2 extensions offer: S3TC, sRGB S3TC, RGTC and BPTC.
fn block_bytes(format: u32) -> Option<usize> {
    match format {
        0x83F0 | 0x83F1 | 0x8C4C | 0x8C4D | 0x8DBB | 0x8DBC => Some(8),
        0x83F2 | 0x83F3 | 0x8C4E | 0x8C4F | 0x8DBD | 0x8DBE | 0x8E8C..=0x8E8F => Some(16),
        _ => None,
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
    fn texture(&self, target: u32) -> Option<u32> {
        let slot = texture_slot(target)?;
        Some(self.units.get(self.unit).map_or(0, |u| u.textures[slot]))
    }

    fn unit_at(&mut self, i: usize) -> &mut Unit {
        if self.units.len() <= i {
            self.units.resize(i + 1, Unit::default());
        }
        &mut self.units[i]
    }

    // Runs f with no pixel pack or unpack buffer and no pack row length or skips: a transfer to runtime memory.
    fn plain(&mut self, f: impl FnOnce(&mut State)) {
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

    // The game binds and unbinds the vertex buffer for each map and unmap. Only
    // transfers and attribute pointers need to change the actual GL binding.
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

    // The vertices that `count` indices of type `kind` at byte `at` of the element buffer select, from its shadow.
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

    // Uploads the pending bytes a draw's vertex attributes read: `vertices` (all for None) and `instances`, the
    // overlapping ranges of interleaved attributes as one.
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

    // Writes rows of `across` blocks at texel x, y into the copy of a kept compressed level.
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

    // The 2D texture that a readback copies to memory
    fn readable(&self, target: u32, pixels: P) -> Option<u32> {
        if target != TEXTURE_2D || self.bound(PIXEL_PACK_BUFFER) != 0 || pixels.is_null() {
            return None;
        }
        self.texture(target)
    }

    // Uploads from a pixel unpack buffer stay on the GPU, so the level is no longer kept.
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

    // Re-uploads the bytes from..to of `buffer` into every 2D texture standing in for a texture buffer on it.
    fn refresh(&mut self, buffer: u32, from: usize, to: usize) {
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

    fn map(&mut self, target: u32, offset: usize, len: usize, access: u32) -> P {
        let name = self.bound(target);
        let (size, stale) = self
            .buffers
            .get(&name)
            .map_or((0, false), |b| (b.size, b.stale));
        // The GL buffer takes any of the mapped range from the shadow, so bytes the game leaves unwritten must
        // already be in it.
        let whole = stale && access & (MAP_INVALIDATE_RANGE | MAP_INVALIDATE_BUFFER) == 0;
        let read = match (whole, access & MAP_READ != 0) {
            (true, _) => 0..size,
            (false, true) => offset..offset + len,
            (false, false) => 0..0,
        };
        // the readback replaces pending bytes, which go up first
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

    // Runs f with level `level` (layer `layer`) of `texture` as the read framebuffer.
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

    // Moves instanced attributes so instance 0 reads element `base`, as glDraw*BaseInstance does.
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

fn swap_red_blue(v: &mut [u8]) {
    for p in v.as_chunks_mut::<4>().0 {
        p.swap(0, 2);
    }
}

extern "C" fn bind_framebuffer(target: u32, framebuffer: u32) {
    if target != READ_FRAMEBUFFER {
        STATE.with(|s| s.draw_framebuffer = framebuffer);
    }
    unsafe { webgl::BindFramebuffer(target, framebuffer) }
}

extern "C" fn framebuffer_texture_2d(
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

extern "C" fn delete_framebuffers(n: i32, framebuffers: P) {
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

// Desktop GL clears integer color buffers to undefined values; WebGL2 rejects the whole clear.
extern "C" fn clear(mask: u32) {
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

fn names<'a>(n: i32, p: P) -> &'a [u32] {
    slice(addr(p), n.max(0) as usize)
}

extern "C" fn active_texture(texture: u32) {
    let unit = texture.wrapping_sub(TEXTURE0) as usize;
    if unit < MAX_UNITS {
        STATE.with(|s| s.unit = unit);
    }
    unsafe { webgl::ActiveTexture(texture) }
}

// The stand-in of a texture buffer is sampled without the unit's sampler object, as GL samples a texture buffer.
extern "C" fn bind_texture(target: u32, texture: u32) {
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

extern "C" fn bind_sampler(unit: u32, sampler: u32) {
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

extern "C" fn generate_mipmap(target: u32) {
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

extern "C" fn delete_textures(n: i32, textures: P) {
    STATE.with(|s| {
        for &t in names(n, textures) {
            s.levels.retain(|&(x, _), _| x != t);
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
            // A non-current VAO can retain the object after the numeric name
            // becomes available for reuse. Restore any tagged bytes first.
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
        // draws find their vertex ranges in index data
        if !b.shadow.is_empty() || target == ELEMENT_ARRAY_BUFFER {
            b.shadow.resize(b.size, 0);
            if !data.is_null() {
                b.shadow.copy_from_slice(slice(addr(data), b.size));
                if target == ELEMENT_ARRAY_BUFFER {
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

// The shadow keeps what the buffer holds: pending bytes uploaded later must not undo this write.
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
        match (access & MAP_WRITE != 0, b.eager || b.stale) {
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

extern "C" fn tex_buffer(target: u32, format: u32, buffer: u32) {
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

// Runs `upload` with the client pixels, or for BGRA with an RGBA copy of them.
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

// Desktop GL defines a level of any internal format through glTexImage. WebGL2 has no BGRA internal format and
// defines compressed levels only through glCompressedTexImage, here with zeroed blocks.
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
    let zero = alloc::vec![0u8; size];
    STATE.with(|s| {
        assert!(
            pixels.is_null() && s.bound(PIXEL_UNPACK_BUFFER) == 0,
            "glTexImage compressing pixels into format {internal:#x}"
        );
        s.record(target, level, (w, h, d.unwrap_or(1)), internal, size as i32);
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

extern "C" fn tex_image_2d(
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

extern "C" fn tex_image_3d(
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

extern "C" fn tex_sub_image_2d(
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

extern "C" fn tex_sub_image_3d(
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

extern "C" fn compressed_tex_image_2d(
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

extern "C" fn compressed_tex_sub_image_2d(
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

extern "C" fn get_tex_level_parameter_iv(target: u32, level: i32, pname: u32, params: P) {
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

extern "C" fn get_tex_image(target: u32, level: i32, format: u32, kind: u32, pixels: P) {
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

// WebGL2 can return the original compressed bytes only for levels kept on the CPU.
extern "C" fn get_compressed_tex_image(target: u32, level: i32, data: P) {
    STATE.with(|s| {
        if let Some(blocks) = s.kept(target, level, data) {
            return slice_mut(addr(data), blocks.len()).copy_from_slice(blocks);
        }
        let texture = s.readable(target, data).filter(|_| s.saving);
        match texture.map(|t| (t, s.level(t, level).compressed as usize)) {
            None | Some((_, 0)) => unsafe { gl_invalid_operation() },
            // A level without uploads holds the zeros it was made with.
            Some((texture, size)) => {
                if unsafe { gl_kept(texture, level, data.cast()) } == 0 {
                    slice_mut::<u8>(addr(data), size).fill(0);
                }
            }
        }
    })
}

/// Keeps compressed uploads for the game to save, or forgets what is left of them.
pub(crate) fn save_atlases(on: bool) {
    STATE.with(|s| s.saving = on);
    if !on {
        unsafe { gl_forget() };
    }
}

pub(crate) fn saving_atlases() -> bool {
    STATE.with(|s| s.saving)
}

extern "C" fn copy_image_sub_data(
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
            // Texels of a 64- or 128-bit unsigned format become compressed blocks of 4 x 4 texels.
            let block = match (from.format, block_bytes(to.format)) {
                (RG32UI, Some(8)) => 8,
                (RGBA32UI, Some(16)) => 16,
                (f, _) => panic!(
                    "glCopyImageSubData from format {f:#x} into compressed format {:#x}",
                    to.format
                ),
            };
            s.plain(|s| {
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

extern "C" fn pixel_store_i(pname: u32, param: i32) {
    STATE.with(|s| {
        if let Some(i) = store_slot(pname) {
            s.store[i] = param;
        }
    });
    unsafe { webgl::PixelStorei(pname, param) }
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
        // Without OES_draw_buffers_indexed the first draw buffer's mask applies to all of them.
        (false, 0) => unsafe { emscripten_glColorMask(r, g, b, a) },
        (false, _) => {}
    }
}

// GL 3.3 has timestamp queries, which the game uses unconditionally; without EXT_disjoint_timer_query_webgl2 a
// timestamp is the time of the glQueryCounter call.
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

// WebGL2 samplers have no border color or LOD bias; a border clamp becomes an edge clamp.
fn wrap(pname: u32, param: i32) -> i32 {
    match (pname, param) {
        (TEXTURE_WRAP_S | TEXTURE_WRAP_T | TEXTURE_WRAP_R, CLAMP_TO_BORDER) => CLAMP_TO_EDGE,
        (_, p) => p,
    }
}

extern "C" fn sampler_parameter_i(sampler: u32, pname: u32, param: i32) {
    unsafe { webgl::SamplerParameteri(sampler, pname, wrap(pname, param)) }
}

extern "C" fn tex_parameter_i(target: u32, pname: u32, param: i32) {
    unsafe { webgl::TexParameteri(target, pname, wrap(pname, param)) }
}

extern "C" fn sampler_parameter_f(sampler: u32, pname: u32, param: f32) {
    if pname != TEXTURE_LOD_BIAS {
        unsafe { webgl::SamplerParameterf(sampler, pname, param) }
    }
}

extern "C" fn sampler_parameter_fv(sampler: u32, pname: u32, params: P) {
    if pname != TEXTURE_BORDER_COLOR {
        unsafe { webgl::SamplerParameterfv(sampler, pname, params) }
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

// `count` elements from `first`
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
        if s.draw_range.is_some() && s.queue_sprites(mode, count, kind, indices as usize) {
            return;
        }
        if !s.pending.is_empty() {
            let vertices = s.index_range(count.max(0) as usize, kind, indices as usize);
            s.upload_for_draw(vertices.clone(), 0..1);
            // Bounded draws keep disjoint uploads from waiting on the entire buffer.
            if let (Some(draw), Some(v)) = (s.draw_range, vertices)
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

// The guest's strings, from an array of 64-bit pointers, each with its length or NUL-terminated.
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
    let pair = lookup_shader(&src).map_or(core::ptr::null(), |s| s.pair);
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

// The game's sources are swapped for their GLSL ES 3.00 forms, matched on the full text.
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
    let (ptr, len) = (s.out, s.out_len as i32);
    unsafe { webgl::ShaderSource(shader, 1, &raw const ptr as P, &raw const len as P) }
}
