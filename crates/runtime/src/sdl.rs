// The game's SDL 3 on the SDL web build. The game links SDL statically with SDL's dynamic API, and LTO inlined the
// public functions into their callers, so every call goes through SDL's jump table to SDL_X_REAL: hook_SDL_X_REAL
// replaces it for the game, SDL_mixer and what translated SDL still runs. That is SDL's stateless part: its C
// library, atomics, mutexes and IO streams, whose properties and errors reach the hooks below.
#![allow(non_snake_case, clippy::too_many_arguments)]

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char, c_void};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, Ordering};

use crate::gl::{self, pick};
use crate::ui::open_url;
use crate::{Ctx, Lock, VaList, addr, call, cstr, imports, rd, wr};

type P = *mut c_void;

fn ptr(a: u64) -> P {
    a as usize as P
}

fn name(s: &CStr) -> P {
    s.as_ptr().cast_mut().cast()
}

// A forwarded function's host declaration; converted ones declare theirs below, with host types.
macro_rules! host_fn {
    ($name:ident($($a:ident: $t:ty),*) $(-> $r:ty)?;) => {
        #[link_name = concat!("SDL_", stringify!($name))]
        pub fn $name($($a: $t),*) $(-> $r)?;
    };
    ($($_:tt)*) => {};
}

// Each hooked function once: SDL_X of the web build with the same arguments, or the conversion after `=>`.
macro_rules! sdl {
    ($($name:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $(=> $f:path)?;)*) => {
        mod host {
            use super::*;
            unsafe extern "C" {
                $(host_fn!($name($($a: $t),*) $(-> $r)?; $($f)?);)*
            }
        }

        imports! {$(
            #[export_name = concat!("hook_SDL_", stringify!($name), "_REAL")]
            fn $name($($a: $t),*) $(-> $r)? {
                #[allow(unused_unsafe)]
                unsafe { pick!($($f)?, host::$name)($($a),*) }
            }
        )*}
    };
}

sdl! {
    Init(flags: u32) -> bool;
    InitSubSystem(flags: u32) -> bool;
    QuitSubSystem(flags: u32) => quit_sub_system;
    WasInit(flags: u32) -> u32;
    Quit() => quit;
    GetError() -> P;
    ClearError() -> bool;
    GetTicks() -> u64;
    GetTicksNS() -> u64;
    SetHint(name: P, value: P) -> bool;
    SetHintWithPriority(name: P, value: P, priority: i32) -> bool;
    GetHint(name: P) -> P;
    GetHintBoolean(name: P, default: bool) -> bool;
    SetAppMetadataProperty(name: P, value: P) -> bool;
    GetPowerInfo(seconds: P, percent: P) -> i32;
    OpenURL(url: P) -> bool => open_url;

    // every property call, so property IDs are host ones wherever they come from
    GetGlobalProperties() -> u32;
    CreateProperties() -> u32;
    CopyProperties(src: u32, dst: u32) -> bool;
    LockProperties(props: u32) -> bool;
    UnlockProperties(props: u32);
    SetPointerPropertyWithCleanup(props: u32, name: P, value: P, cleanup: u64, data: u64) -> bool => set_pointer_property_with_cleanup;
    SetPointerProperty(props: u32, name: P, value: P) -> bool;
    SetStringProperty(props: u32, name: P, value: P) -> bool;
    SetNumberProperty(props: u32, name: P, value: i64) -> bool;
    SetFloatProperty(props: u32, name: P, value: f32) -> bool;
    SetBooleanProperty(props: u32, name: P, value: bool) -> bool;
    HasProperty(props: u32, name: P) -> bool;
    GetPropertyType(props: u32, name: P) -> i32;
    GetPointerProperty(props: u32, name: P, default: P) -> P;
    GetStringProperty(props: u32, name: P, default: P) -> P;
    GetNumberProperty(props: u32, name: P, default: i64) -> i64;
    GetFloatProperty(props: u32, name: P, default: f32) -> f32;
    GetBooleanProperty(props: u32, name: P, default: bool) -> bool;
    ClearProperty(props: u32, name: P) -> bool;
    EnumerateProperties(props: u32, callback: u64, data: u64) -> bool => enumerate_properties;
    DestroyProperties(props: u32);

    CreateWindowWithProperties(props: u32) -> P => create_window;
    DestroyWindow(window: P);
    GetWindowFlags(window: P) -> u64;
    GetWindowSize(window: P, w: P, h: P) -> bool;
    GetWindowSizeInPixels(window: P, w: P, h: P) -> bool;
    GetWindowDisplayScale(window: P) -> f32;
    GetDisplayForWindow(window: P) -> u32;
    SetWindowTitle(window: P, title: P) -> bool;
    SetWindowIcon(window: P, icon: P) -> bool;
    SetWindowPosition(window: P, x: i32, y: i32) -> bool;
    SetWindowMinimumSize(window: P, w: i32, h: i32) -> bool;
    SetWindowFullscreen(window: P, fullscreen: bool) -> bool => set_window_fullscreen;
    MaximizeWindow(window: P) -> bool;
    RestoreWindow(window: P) -> bool;
    SetWindowRelativeMouseMode(window: P, on: bool) -> bool;
    GetWindowRelativeMouseMode(window: P) -> bool;
    SetWindowProgressState(window: P, state: i32) -> bool;
    SetWindowProgressValue(window: P, value: f32) -> bool;
    WarpMouseInWindow(window: P, x: f32, y: f32);
    GetCurrentVideoDriver() -> P;
    GetDisplays(count: P) -> P;
    GetPrimaryDisplay() -> u32;
    GetDisplayName(display: u32) -> P;
    GetDisplayBounds(display: u32, rect: P) -> bool;
    // The trailing private pointer is narrower on wasm32.
    GetCurrentDisplayMode(display: u32) -> P;
    CreateSurfaceFrom(w: i32, h: i32, format: u32, pixels: P, pitch: i32) -> P;
    DestroySurface(surface: P);

    StartTextInputWithProperties(window: P, props: u32) -> bool => start_text_input;
    StopTextInput(window: P) -> bool => stop_text_input;
    TextInputActive(window: P) -> bool;
    SetTextInputArea(window: P, rect: P, cursor: i32) -> bool => set_text_input_area;
    ScreenKeyboardShown(window: P) -> bool;
    GetKeyboardState(count: P) -> P;
    GetKeyFromScancode(scancode: u32, modstate: u16, key_event: bool) -> u32;
    GetScancodeFromKey(key: u32, modstate: P) -> u32;
    GetScancodeName(scancode: u32) -> P;
    GetMouseState(x: P, y: P) -> u32;
    CreateSystemCursor(id: u32) -> P;
    CreateColorCursor(surface: P, x: i32, y: i32) -> P;
    SetCursor(cursor: P) -> bool;
    DestroyCursor(cursor: P);
    ShowCursor() -> bool;
    HideCursor() -> bool;
    CursorVisible() -> bool;
    GetClipboardText() -> P => get_clipboard_text;
    SetClipboardText(text: P) -> bool => set_clipboard_text;
    ShowSimpleMessageBox(flags: u32, title: P, message: P, window: P) -> bool => show_simple_message_box;
    ShowMessageBox(data: u64, button: P) -> bool => show_message_box;
    PollEvent(event: u64) -> bool => poll_event;
    AddEventWatch(filter: u64, data: u64) -> bool => add_event_watch;
    RemoveEventWatch(filter: u64, data: u64) => remove_event_watch;

    GL_SetAttribute(attr: u32, value: i32) -> bool => gl_set_attribute;
    GL_GetAttribute(attr: u32, value: P) -> bool => gl_get_attribute;
    GL_CreateContext(window: P) -> P => gl_create_context;
    GL_MakeCurrent(window: P, context: P) -> bool => gl_make_current;
    GL_DestroyContext(context: P) -> bool => gl_destroy_context;
    GL_GetProcAddress(name: u64) -> u64 => gl_get_proc_address;
    GL_SetSwapInterval(interval: i32) -> bool => gl_set_swap_interval;
    GL_SwapWindow(window: P) -> bool => gl_swap_window;
    Vulkan_LoadLibrary(path: P) -> bool;
    Vulkan_UnloadLibrary();
    Vulkan_GetVkGetInstanceProcAddr() -> P;

    GetCurrentAudioDriver() -> P;
    GetAudioPlaybackDevices(count: P) -> P;
    GetAudioDeviceName(device: u32) -> P;
    OpenAudioDeviceStream(device: u32, spec: P, callback: u64, data: u64) -> P => open_audio_device_stream;
    ResumeAudioStreamDevice(stream: P) -> bool => resume_audio_stream_device;
    GetAudioStreamDevice(stream: P) -> u32 => get_audio_stream_device;
    CreateAudioStream(src: P, dst: P) -> P;
    DestroyAudioStream(stream: P) => destroy_audio_stream;
    GetAudioStreamProperties(stream: P) -> u32;
    GetAudioStreamFormat(stream: P, src: P, dst: P) -> bool;
    SetAudioStreamFormat(stream: P, src: P, dst: P) -> bool => set_audio_stream_format;
    GetAudioStreamFrequencyRatio(stream: P) -> f32;
    SetAudioStreamFrequencyRatio(stream: P, ratio: f32) -> bool;
    GetAudioStreamGain(stream: P) -> f32;
    SetAudioStreamGain(stream: P, gain: f32) -> bool;
    SetAudioStreamInputChannelMap(stream: P, map: P, count: i32) -> bool;
    SetAudioStreamGetCallback(stream: P, callback: u64, data: u64) -> bool => set_audio_stream_get_callback;
    PutAudioStreamData(stream: P, buf: P, len: i32) -> bool;
    PutAudioStreamDataNoCopy(stream: P, buf: P, len: i32, callback: u64, data: u64) -> bool => put_audio_stream_data_no_copy;
    PutAudioStreamPlanarData(stream: P, channels: u64, count: i32, samples: i32) -> bool => put_audio_stream_planar_data;
    GetAudioStreamData(stream: P, buf: P, len: i32) -> i32;
    GetAudioStreamAvailable(stream: P) -> i32;
    FlushAudioStream(stream: P) -> bool;
    ClearAudioStream(stream: P) -> bool => clear_audio_stream;
    LockAudioStream(stream: P) -> bool;
    UnlockAudioStream(stream: P) -> bool;

    HasGamepad() -> bool;
    GetGamepads(count: P) -> P;
    OpenGamepad(id: u32) -> P;
    CloseGamepad(gamepad: P);
    GetGamepadFromID(id: u32) -> P;
    GetGamepadJoystick(gamepad: P) -> P;
    GetGamepadName(gamepad: P) -> P;
    GetGamepadType(gamepad: P) -> i32;
    GetGamepadAxis(gamepad: P, axis: i32) -> i16;
    GetGamepadButton(gamepad: P, button: i32) -> bool;
    GetGamepadAxisFromString(name: P) -> i32;
    GetGamepadButtonFromString(name: P) -> i32;
    GetGamepadStringForAxis(axis: i32) -> P;
    GetGamepadStringForButton(button: i32) -> P;
    RumbleGamepad(gamepad: P, low: u16, high: u16, ms: u32) -> bool;
    SetGamepadLED(gamepad: P, r: u8, g: u8, b: u8) -> bool;
    GetJoystickName(joystick: P) -> P;
    GetJoystickNameForID(id: u32) -> P;
}

// SDL formats with its own printf, which cannot read AArch64 variable arguments.
imports! {
    #[export_name = "hook_SDL_SetError_REAL"]
    fn set_error[c](fmt: u64) -> bool {
        error(c, fmt, VaList::new(c, 1, 0))
    }

    #[export_name = "hook_SDL_SetErrorV_REAL"]
    fn set_error_v[c](fmt: u64, ap: u64) -> bool {
        error(c, fmt, rd(ap))
    }
}

fn error(c: &Ctx, fmt: u64, mut ap: VaList) -> bool {
    let mut s = crate::fmt::format(c, fmt, &mut ap).unwrap_or_else(|_| cstr(fmt).to_vec());
    s.push(0);
    unsafe { SDL_SetError(c"%s".as_ptr(), s.as_ptr()) }
}

fn fail(message: core::fmt::Arguments) -> bool {
    let mut s = alloc::fmt::format(message).into_bytes();
    s.push(0);
    unsafe { SDL_SetError(c"%s".as_ptr(), s.as_ptr()) }
}

#[repr(C, align(8))]
struct Event([u32; 32]);

#[repr(C)]
struct MessageBoxButton {
    flags: u32,
    id: i32,
    text: u64,
}

type StreamCallback = unsafe extern "C" fn(P, P, i32, i32);

unsafe extern "C" {
    fn SDL_SetError(fmt: *const c_char, ...) -> bool;
    fn SDL_SetPointerPropertyWithCleanup(
        props: u32,
        name: P,
        value: P,
        cleanup: Option<unsafe extern "C" fn(P, P)>,
        data: P,
    ) -> bool;
    fn SDL_EnumerateProperties(
        props: u32,
        callback: unsafe extern "C" fn(P, u32, P),
        data: P,
    ) -> bool;
    fn SDL_CreateWindowWithProperties(props: u32) -> P;
    fn SDL_GetWindowProperties(window: P) -> u32;
    fn SDL_SetWindowFullscreen(window: P, fullscreen: bool) -> bool;
    fn SDL_StartTextInputWithProperties(window: P, props: u32) -> bool;
    fn SDL_StopTextInput(window: P) -> bool;
    fn SDL_GetTextInputType(props: u32) -> i32;
    fn SDL_SetTextInputArea(window: P, rect: P, cursor: i32) -> bool;
    fn SDL_GetTextInputArea(window: P, rect: *mut [i32; 4], cursor: *mut i32) -> bool;
    fn SDL_SendKeyboardText(text: P);
    fn SDL_SendEditingText(text: P, start: i32, length: i32);
    fn SDL_GetClipboardText() -> P;
    fn SDL_SetClipboardText(text: P) -> bool;
    fn sdl_text_input(callback: Option<extern "C" fn(i32, P, P) -> bool>, kind: i32);
    fn sdl_text_area(x: i32, y: i32, w: i32, h: i32, cursor: i32);
    fn sdl_paste() -> P;
    fn sdl_copy(text: P);
    fn sdl_user_gesture() -> bool;
    fn sdl_first_frame();
    fn sdl_message_box(
        title: P,
        message: P,
        buttons: *const MessageBoxButton,
        n: i32,
        answer: *const AtomicU32,
    );
    fn SDL_PollEvent(event: *mut Event) -> bool;
    fn SDL_AddEventWatch(filter: unsafe extern "C" fn(P, *mut Event) -> bool, data: P) -> bool;
    fn SDL_RemoveEventWatch(filter: unsafe extern "C" fn(P, *mut Event) -> bool, data: P);
    fn SDL_OpenAudioDeviceStream(
        device: u32,
        spec: P,
        callback: Option<StreamCallback>,
        data: P,
    ) -> P;
    fn SDL_DestroyAudioStream(stream: P);
    fn SDL_ResumeAudioStreamDevice(stream: P) -> bool;
    fn SDL_GetAudioStreamDevice(stream: P) -> u32;
    fn SDL_GetAudioDeviceFormat(device: u32, spec: *mut AudioSpec, frames: *mut i32) -> bool;
    fn SDL_GetAudioStreamQueued(stream: P) -> i32;
    fn SDL_AudioStreamDevicePaused(stream: P) -> bool;
    fn SDL_SetAudioStreamFormat(stream: P, src: P, dst: P) -> bool;
    fn SDL_ClearAudioStream(stream: P) -> bool;
    fn SDL_QuitSubSystem(flags: u32);
    fn SDL_Quit();
    fn SDL_CreateThreadRuntime(
        f: extern "C" fn(P) -> i32,
        name: *const c_char,
        data: P,
        begin: P,
        end: P,
    ) -> P;
    fn SDL_DetachThread(thread: P);
    fn SDL_DelayNS(ns: u64);
    fn SDL_SetAudioStreamGetCallback(stream: P, callback: Option<StreamCallback>, data: P) -> bool;
    fn SDL_PutAudioStreamDataNoCopy(
        stream: P,
        buf: P,
        len: i32,
        callback: Option<unsafe extern "C" fn(P, P, i32)>,
        data: P,
    ) -> bool;
    fn SDL_PutAudioStreamPlanarData(
        stream: P,
        channels: *const P,
        count: i32,
        samples: i32,
    ) -> bool;
    fn emscripten_is_main_browser_thread() -> bool;
    fn emscripten_get_element_css_size(target: *const c_char, w: *mut f64, h: *mut f64) -> i32;
}

// A guest function and the user data it was registered with.
#[derive(Clone, Copy, PartialEq)]
struct Callback {
    f: u64,
    data: u64,
}

impl Callback {
    // Runs on the calling thread's guest context, which is the browser thread's own for audio and pointer events.
    fn run(self, args: &[u64]) -> u64 {
        let mut a = [self.data; 4];
        a[1..=args.len()].copy_from_slice(args);
        call(crate::start::context(), self.f, &a[..=args.len()])
    }

    fn boxed(self) -> P {
        Box::into_raw(Box::new(self)).cast()
    }

    fn unbox(p: P) -> Self {
        *unsafe { Box::from_raw(p.cast::<Callback>()) }
    }
}

// One-shot callbacks, whose host user data is the boxed guest callback.
extern "C" fn cleanup_property(r: P, value: P) {
    Callback::unbox(r).run(&[addr(value)]);
}

extern "C" fn stream_data_consumed(r: P, buf: P, len: i32) {
    Callback::unbox(r).run(&[addr(buf), len as u64]);
}

fn set_pointer_property_with_cleanup(props: u32, name: P, value: P, f: u64, data: u64) -> bool {
    let cleanup = Callback { f, data };
    unsafe {
        match f {
            0 => SDL_SetPointerPropertyWithCleanup(props, name, value, None, null_mut()),
            _ => SDL_SetPointerPropertyWithCleanup(
                props,
                name,
                value,
                Some(cleanup_property),
                cleanup.boxed(),
            ),
        }
    }
}

fn enumerate_properties(props: u32, f: u64, data: u64) -> bool {
    extern "C" fn each(r: P, props: u32, name: P) {
        unsafe { *r.cast::<Callback>() }.run(&[props.into(), addr(name)]);
    }
    let mut c = Callback { f, data };
    unsafe { SDL_EnumerateProperties(props, each, (&raw mut c).cast()) }
}

// The window is the page's canvas: sized by the page's CSS and resized with it, at the device's pixel ratio, and
// windowed at first (set_window_fullscreen). SDL returns a window to its size at creation, as when its minimum size
// is set, so that is the canvas's. GL contexts come from gl.rs, so SDL is built without GL and the window must not
// ask for it.
fn create_window(props: u32) -> P {
    const FULLSCREEN: i64 = 0x1;
    const OPENGL: i64 = 0x2;
    const RESIZABLE: i64 = 0x20;
    const MAXIMIZED: i64 = 0x80;
    const HIGH_PIXEL_DENSITY: i64 = 0x2000;
    let flags = name(c"SDL.window.create.flags");
    let (mut w, mut h) = (0f64, 0f64);
    unsafe {
        let canvas = host::GetStringProperty(
            props,
            name(c"SDL.window.create.emscripten.canvas_id"),
            name(c"#canvas"),
        );
        if emscripten_get_element_css_size(canvas.cast(), &mut w, &mut h) == 0
            && w >= 1.0
            && h >= 1.0
        {
            host::SetNumberProperty(props, name(c"SDL.window.create.width"), w as i64);
            host::SetNumberProperty(props, name(c"SDL.window.create.height"), h as i64);
        }
        for p in [
            c"SDL.window.create.fullscreen",
            c"SDL.window.create.maximized",
            c"SDL.window.create.opengl",
        ] {
            host::ClearProperty(props, name(p));
        }
        host::SetNumberProperty(
            props,
            flags,
            host::GetNumberProperty(props, flags, 0) & !(FULLSCREEN | OPENGL | MAXIMIZED)
                | RESIZABLE
                | HIGH_PIXEL_DENSITY,
        );
        SDL_CreateWindowWithProperties(props)
    }
}

// Browsers enter fullscreen only during a user gesture, such as the click on the game's fullscreen setting, and SDL
// holds a request made outside one until the next click. The game's saved setting would make that the page's first
// click, so such a request is refused.
fn set_window_fullscreen(window: P, fullscreen: bool) -> bool {
    match fullscreen && !unsafe { sdl_user_gesture() } {
        true => fail(format_args!("Entering fullscreen takes a user gesture")),
        false => unsafe { SDL_SetWindowFullscreen(window, fullscreen) },
    }
}

// Queued on the window thread alongside SDL's key events. Negative start commits the text.
extern "C" fn input_text(start: i32, text: P, length: P) -> bool {
    unsafe {
        match start {
            ..0 => SDL_SendKeyboardText(text),
            _ => SDL_SendEditingText(text, start, length as usize as i32),
        }
    }
    true
}

fn start_text_input(window: P, props: u32) -> bool {
    unsafe {
        if !SDL_StartTextInputWithProperties(window, props) {
            return false;
        }
        sdl_text_input(Some(input_text), SDL_GetTextInputType(props));
    }
    true
}

fn stop_text_input(window: P) -> bool {
    unsafe {
        sdl_text_input(None, 0);
        SDL_StopTextInput(window)
    }
}

fn set_text_input_area(window: P, rect: P, cursor: i32) -> bool {
    let area = match rect.is_null() {
        true => [0; 4],
        false => rd(addr(rect)),
    };
    let (mut old, mut caret) = ([0; 4], 0);
    unsafe {
        if SDL_GetTextInputArea(window, &mut old, &mut caret) && old == area && caret == cursor {
            return true;
        }
        if !SDL_SetTextInputArea(window, rect, cursor) {
            return false;
        }
        let [x, y, w, h] = area;
        sdl_text_area(x, y, w, h, cursor);
    }
    true
}

fn get_clipboard_text() -> P {
    unsafe {
        match sdl_paste() {
            p if p.is_null() => SDL_GetClipboardText(),
            p => p,
        }
    }
}

fn set_clipboard_text(text: P) -> bool {
    unsafe {
        sdl_copy(text);
        SDL_SetClipboardText(text)
    }
}

// A page call's answer word before the browser's main thread stores the answer.
pub(crate) const PENDING: u32 = 1 << 31;

// The answer a page call proxied to the browser's main thread stores in `word`, once it does.
pub(crate) fn answer(word: &AtomicU32) -> u32 {
    while word.load(Ordering::Acquire) == PENDING {
        let _ = crate::sync::futex::wait(word, PENDING, None);
    }
    word.load(Ordering::Relaxed)
}

// The page shows message boxes, and the calling thread waits for the answer. The browser's main thread, where SDL
// runs audio and pointer callbacks, would wait for a click only it can deliver: there the box shows and the answer
// is no button (-1).
fn message_box(title: P, message: P, buttons: &[MessageBoxButton], button: P) -> bool {
    let answer_word = AtomicU32::new(PENDING);
    let main = unsafe { emscripten_is_main_browser_thread() };
    let waiter = if main { null() } else { &raw const answer_word };
    let n = buttons.len() as i32;
    unsafe { sdl_message_box(title, message, buttons.as_ptr(), n, waiter) };
    let id = match main {
        true => -1,
        false => answer(&answer_word) as i32,
    };
    if !button.is_null() {
        wr(addr(button), id);
    }
    true
}

pub(crate) fn show_simple_message_box(_flags: u32, title: P, message: P, _window: P) -> bool {
    const RETURN_AND_ESCAPE: u32 = 3;
    let ok = MessageBoxButton {
        flags: RETURN_AND_ESCAPE,
        id: 0,
        text: addr(c"OK".as_ptr()),
    };
    message_box(title, message, &[ok], null_mut())
}

fn show_message_box(data: u64, button: P) -> bool {
    let count = rd::<i32>(data + 32).max(0) as usize;
    let buttons = crate::slice(rd(data + 40), count);
    message_box(ptr(rd(data + 16)), ptr(rd(data + 24)), buttons, button)
}

// The guest and wasm64 share SDL_Event's layout. On wasm32 widen inline pointers and hide
// arrays of host pointers (IME candidates and clipboard MIME types).
fn to_guest(e: &Event, g: u64) {
    wr(g, e.0);
    if size_of::<P>() == 8 {
        return;
    }
    const TEXT_EDITING: u32 = 0x302;
    const TEXT_INPUT: u32 = 0x303;
    const TEXT_EDITING_CANDIDATES: u32 = 0x307;
    const CLIPBOARD_UPDATE: u32 = 0x900;
    const DROP_FILE: u32 = 0x1000;
    const DROP_POSITION: u32 = 0x1004;
    const USER: u32 = 0x8000;
    const LAST: u32 = 0xffff;
    let w = |i: usize| u64::from(e.0[i]);
    match e.0[0] {
        TEXT_EDITING => {
            wr(g + 24, w(5));
            wr(g + 32, e.0[6]);
            wr(g + 36, e.0[7]);
        }
        TEXT_INPUT => wr(g + 24, w(5)),
        TEXT_EDITING_CANDIDATES => {
            wr(g + 24, 0u64);
            wr(g + 32, [0, -1i32]);
            wr(g + 40, e.0[8]);
        }
        CLIPBOARD_UPDATE => {
            wr(g + 20, 0u32);
            wr(g + 24, 0u64);
        }
        DROP_FILE..=DROP_POSITION => {
            wr(g + 32, w(7));
            wr(g + 40, w(8));
        }
        USER..=LAST => {
            wr(g + 24, w(6));
            wr(g + 32, w(7));
        }
        _ => {}
    }
}

// DOM events reach the thread that made the window through its proxying queue, which a thread that never returns to
// the browser runs only when asked.
fn poll_event(e: u64) -> bool {
    unsafe { gl::emscripten_current_thread_process_queued_calls() };
    if e == 0 {
        return unsafe { SDL_PollEvent(null_mut()) };
    }
    let mut h = Event([0; 32]);
    let polled = unsafe { SDL_PollEvent(&mut h) };
    if polled {
        to_guest(&h, e);
    }
    polled
}

// guest event watchers with the host user data each was registered under
static WATCHERS: Lock<Vec<(Callback, usize)>> = Lock::new(Vec::new());

extern "C" fn watch(r: P, e: *mut Event) -> bool {
    let mut g = Event([0; 32]);
    to_guest(unsafe { &*e }, addr(&raw mut g));
    unsafe { *r.cast::<Callback>() }.run(&[addr(&raw mut g)]);
    true
}

fn add_event_watch(f: u64, data: u64) -> bool {
    let c = Callback { f, data };
    let r = c.boxed();
    let added = unsafe { SDL_AddEventWatch(watch, r) };
    match added {
        true => WATCHERS.with(|w| w.push((c, r as usize))),
        false => drop(Callback::unbox(r)),
    }
    added
}

fn remove_event_watch(f: u64, data: u64) {
    let c = Callback { f, data };
    let found = WATCHERS.with(|w| Some(w.remove(w.iter().position(|e| e.0 == c)?).1));
    if let Some(r) = found {
        unsafe { SDL_RemoveEventWatch(watch, r as P) };
        Callback::unbox(r as P);
    }
}

// the guest get callback of each audio stream that has one, keyed by the stream
static STREAMS: Lock<BTreeMap<usize, Callback>> = Lock::new(BTreeMap::new());

extern "C" fn stream_get(_: P, stream: P, more: i32, total: i32) {
    if let Some(c) = STREAMS.with(|s| s.get(&(stream as usize)).copied()) {
        c.run(&[addr(stream), more as u64, total as u64]);
    }
}

fn stream_callback(stream: P, f: u64, data: u64) -> Option<StreamCallback> {
    STREAMS.with(|s| match f {
        0 => {
            s.remove(&(stream as usize));
            None
        }
        f => {
            s.insert(stream as usize, Callback { f, data });
            Some(stream_get as StreamCallback)
        }
    })
}

#[repr(C)]
#[derive(Default)]
struct AudioSpec {
    format: u32,
    channels: i32,
    freq: i32,
}

// SDL's web build pulls a device's audio on the browser's main thread, where a guest callback would decode, mix and
// resample between wink's GL. So each device stream is two: the guest's, unbound and converting to the device's
// format, and one bound to the device that a feeder thread keeps `queue` bytes ahead from the guest's.
struct Feed {
    bound: usize,
    queue: i32,
}

// The fed streams by guest stream, and the one the feeder is reading, which its destroyer waits for.
struct Feeds {
    streams: BTreeMap<usize, Feed>,
    reading: usize,
}

static FEEDS: Lock<Feeds> = Lock::new(Feeds {
    streams: BTreeMap::new(),
    reading: 0,
});

// Takes streams out of the feed, then waits while the feeder still reads one of them.
fn unfeed<R>(take: impl FnOnce(&mut BTreeMap<usize, Feed>) -> R) -> R {
    let taken = FEEDS.with(|f| take(&mut f.streams));
    while FEEDS.with(|f| f.reading != 0 && !f.streams.contains_key(&f.reading)) {
        unsafe { SDL_DelayNS(1_000_000) };
    }
    taken
}

extern "C" fn feed(_: P) -> i32 {
    let mut buf = Vec::new();
    loop {
        let streams: Vec<usize> = FEEDS.with(|f| f.streams.keys().copied().collect());
        for guest in streams {
            let Some((bound, queue)) = FEEDS.with(|f| {
                let feed = f.streams.get(&guest).map(|d| (d.bound as P, d.queue));
                f.reading = feed.map_or(0, |_| guest);
                feed
            }) else {
                continue;
            };
            let missing = queue - unsafe { SDL_GetAudioStreamQueued(bound) };
            if missing > 0 && !unsafe { SDL_AudioStreamDevicePaused(bound) } {
                buf.resize(missing as usize, 0u8);
                let p = buf.as_mut_ptr().cast();
                let got = unsafe { host::GetAudioStreamData(guest as P, p, missing) };
                if got > 0 {
                    unsafe { host::PutAudioStreamData(bound, p, got) };
                }
            }
            FEEDS.with(|f| f.reading = 0);
        }
        unsafe { SDL_DelayNS(4_000_000) };
    }
}

fn open_audio_device_stream(device: u32, spec: P, f: u64, data: u64) -> P {
    let bound = unsafe { SDL_OpenAudioDeviceStream(device, spec, None, null_mut()) };
    if bound.is_null() {
        return bound;
    }
    let (mut out, mut frames) = (AudioSpec::default(), 0);
    let guest = unsafe {
        let out = &raw mut out;
        let src = match spec.is_null() {
            true => out.cast(),
            false => spec,
        };
        match SDL_GetAudioDeviceFormat(SDL_GetAudioStreamDevice(bound), out, &mut frames) {
            true => {
                SDL_SetAudioStreamFormat(bound, out.cast(), out.cast());
                host::CreateAudioStream(src, out.cast())
            }
            false => null_mut(),
        }
    };
    if guest.is_null() {
        unsafe { SDL_DestroyAudioStream(bound) };
        return guest;
    }
    if f != 0 {
        set_audio_stream_get_callback(guest, f, data);
    }
    // two device buffers
    let queue = 2 * frames * (out.format & 0xFF) as i32 / 8 * out.channels;
    FEEDS.with(|feeds| {
        feeds.streams.insert(
            guest as usize,
            Feed {
                bound: bound as usize,
                queue,
            },
        )
    });
    static STARTED: AtomicBool = AtomicBool::new(false);
    if !STARTED.swap(true, Ordering::Relaxed) {
        let null = null_mut();
        match unsafe { SDL_CreateThreadRuntime(feed, c"audio feeder".as_ptr(), null, null, null) } {
            t if t.is_null() => crate::fatal(format_args!("sdl: no audio feeder thread")),
            t => unsafe { SDL_DetachThread(t) },
        }
    }
    guest
}

// The device-bound stream behind a guest's stream.
fn bound(stream: P) -> P {
    FEEDS.with(|f| {
        f.streams
            .get(&(stream as usize))
            .map_or(stream, |d| d.bound as P)
    })
}

// The device's side stays its format, as SDL keeps it for a bound stream.
fn set_audio_stream_format(stream: P, src: P, dst: P) -> bool {
    let dst = match bound(stream) == stream {
        true => dst,
        false => null_mut(),
    };
    unsafe { SDL_SetAudioStreamFormat(stream, src, dst) }
}

fn clear_audio_stream(stream: P) -> bool {
    let bound = bound(stream);
    unsafe { SDL_ClearAudioStream(stream) && (bound == stream || SDL_ClearAudioStream(bound)) }
}

// Quitting audio destroys every stream, so the feeder lets go of them first.
fn quit_sub_system(flags: u32) {
    const AUDIO: u32 = 0x10;
    if flags & AUDIO != 0 {
        unfeed(BTreeMap::clear);
    }
    unsafe { SDL_QuitSubSystem(flags) }
}

fn quit() {
    quit_sub_system(u32::MAX);
    unsafe { SDL_Quit() }
}

fn resume_audio_stream_device(stream: P) -> bool {
    unsafe { SDL_ResumeAudioStreamDevice(bound(stream)) }
}

fn get_audio_stream_device(stream: P) -> u32 {
    unsafe { SDL_GetAudioStreamDevice(bound(stream)) }
}

fn set_audio_stream_get_callback(stream: P, f: u64, data: u64) -> bool {
    unsafe { SDL_SetAudioStreamGetCallback(stream, stream_callback(stream, f, data), null_mut()) }
}

fn destroy_audio_stream(stream: P) {
    let fed = unfeed(|streams| streams.remove(&(stream as usize)));
    stream_callback(stream, 0, 0);
    unsafe { SDL_DestroyAudioStream(stream) };
    if let Some(feed) = fed {
        unsafe { SDL_DestroyAudioStream(feed.bound as P) }
    }
}

// SDL runs the callback once it consumed the data, and never when it refuses the data.
fn put_audio_stream_data_no_copy(stream: P, buf: P, len: i32, f: u64, data: u64) -> bool {
    if f == 0 {
        return unsafe { SDL_PutAudioStreamDataNoCopy(stream, buf, len, None, null_mut()) };
    }
    let done = Callback { f, data }.boxed();
    let put =
        unsafe { SDL_PutAudioStreamDataNoCopy(stream, buf, len, Some(stream_data_consumed), done) };
    if !put {
        Callback::unbox(done);
    }
    put
}

fn put_audio_stream_planar_data(stream: P, channels: u64, count: i32, samples: i32) -> bool {
    if channels == 0 || size_of::<P>() == 8 {
        return unsafe {
            SDL_PutAudioStreamPlanarData(stream, ptr(channels).cast(), count, samples)
        };
    }
    let buffers: Vec<P> = (0..u64::try_from(count).unwrap_or(0))
        .map(|i| ptr(rd(channels + 8 * i)))
        .collect();
    unsafe { SDL_PutAudioStreamPlanarData(stream, buffers.as_ptr(), count, samples) }
}

// What the game sets before creating its context; the context gl.rs makes is GL 3.3 core whatever they say.
static GL_ATTRIBUTES: [AtomicI32; 32] = [const { AtomicI32::new(0) }; 32];

fn gl_set_attribute(attr: u32, value: i32) -> bool {
    match GL_ATTRIBUTES.get(attr as usize) {
        Some(a) => {
            a.store(value, Ordering::Relaxed);
            true
        }
        None => fail(format_args!("Unknown OpenGL attribute {attr}")),
    }
}

fn gl_get_attribute(attr: u32, value: P) -> bool {
    match GL_ATTRIBUTES.get(attr as usize) {
        Some(a) => {
            wr(addr(value), a.load(Ordering::Relaxed));
            true
        }
        None => fail(format_args!("Unknown OpenGL attribute {attr}")),
    }
}

// The one GL context, on the window's canvas; its handle is the window.
fn gl_create_context(window: P) -> P {
    let (mut w, mut h) = (0i32, 0i32);
    let created = unsafe {
        let canvas = host::GetStringProperty(
            SDL_GetWindowProperties(window),
            name(c"SDL.window.emscripten.canvas_id"),
            name(c"#canvas"),
        );
        host::GetWindowSizeInPixels(window, (&raw mut w).cast(), (&raw mut h).cast());
        gl::gl_create(crate::start::webgpu(), canvas.cast(), w, h)
    };
    match created {
        Ok(()) => window,
        Err((call, status)) => {
            fail(format_args!(
                "Creating the GL context failed: {call} returned {status}"
            ));
            null_mut()
        }
    }
}

fn gl_make_current(_window: P, _context: P) -> bool {
    true
}

fn gl_destroy_context(_context: P) -> bool {
    true
}

fn gl_get_proc_address(name: u64) -> u64 {
    gl::proc_address(cstr(name))
}

// Browsers present at their own rate.
fn gl_set_swap_interval(_interval: i32) -> bool {
    true
}

// The next frame draws at the window's size; this one was drawn for the size it is presented at.
fn gl_swap_window(window: P) -> bool {
    static FIRST: AtomicBool = AtomicBool::new(true);
    let presented = gl::gl_swap();
    if presented == 0 && FIRST.load(Ordering::Relaxed) && FIRST.swap(false, Ordering::Relaxed) {
        unsafe { sdl_first_frame() };
    }
    let (mut w, mut h) = (0i32, 0i32);
    unsafe { host::GetWindowSizeInPixels(window, (&raw mut w).cast(), (&raw mut h).cast()) };
    gl::gl_resize(w, h);
    match presented {
        0 => true,
        _ => fail(format_args!("Presenting the frame failed with {presented}")),
    }
}
