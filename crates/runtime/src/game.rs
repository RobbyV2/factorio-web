// What the browser build changes in the game itself: the features a browser tab cannot have
// (updater, crash-log upload and saving through fork, mod portal downloads), removed where the game decides on them,
// the automatic UI scale for the page's pixel ratio, and the platform the version names. Edits take the game's
// fields from its own code where a small function shows them, else from offsets they first check against what lives
// there; a failed check leaves the edit out with one line on stderr.

use crate::fs::{errno, sys};
use crate::*;
use alloc::vec::Vec;
use core::ffi::c_char;

unsafe extern "C" {
    fn getenv(name: *const c_char) -> *const c_char;
    fn game_language(buf: *mut u8, size: usize) -> usize;
    fn game_scenes(first: *const u8, len: usize, second: *const u8, next_len: usize);
}

syms! {
    pub(crate) SET_VISIBLE = "_ZN4agui6Widget10setVisibleEb",
    pub(crate) LOCALISE = "_ZN13GlobalContext8localiseB5cxx11ESt17basic_string_viewIcSt11char_traitsIcEESt16initializer_listIS3_E",
    SCALE = "_ZN17InterfaceSettings26refreshAutomaticScaleValueEv",
    BOOL_ITEM = "_ZTV16SimpleConfigItemIbE",
    LOAD_BOOL = "_ZN16SimpleConfigItemIbE9loadValueERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    PARSE_BOOL = "_ZN16SimpleConfigItemIbE10parseValueERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES8_",
    LOBBY = "_ZN40AppManagerStateWithGuiManualConstructionI16MultiplayerLobbyE6getGuiEv",
    CHECK_BOX = "_ZTVN4agui8CheckBoxE",
    TEXT = "_ZNK4agui6Widget7getTextB5cxx11Ev",
    NEXT_CHECK = "_ZN4agui12ToggleButton14nextCheckStateEv",
    SYNC_ROW = "_ZN14SyncModGuiDataC2ERK5ModID13SyncModStatusbb",
    CURRENT_VERSION = "_ZN18ApplicationVersion14currentVersionE",
    SAMPLE = "_ZTV9SampleSDL",
    ADAPTER = "_ZTV31SDLIOStreamToPackagePathAdapter",
    LOGIN = "_ZTV11InUserLogin",
    LOGIN_DELETE = "_ZN11InUserLoginD0Ev",
    SYNC_SAVE = "_ZNSt17_Function_handlerIFvvEZN10AppManager20pushSyncModsWithSaveERK14LoadMapModDataRK12PropertyTree20WhatToDoAfterRestartE3$_1E9_M_invokeERKSt9_Any_data",
    SYNC_SERVER = "_ZNSt17_Function_handlerIFvvEZZN10AppManager13checkSyncModsERKSt6vectorI5ModIDSaIS3_EERK13SocketAddressRK12PropertyTreeRKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEESt8functionIS0_EENK3$_0clEvEUlvE_E9_M_invokeERKSt9_Any_data",
    FINISH_SPRITES = "_ZN12AtlasBuilder20finishLoadingSpritesEb",
    ROTATE_ATLASES = "_ZN10AtlasCache11rotateFilesEi",
    PREPARE = "_ZN8MainLoop7prepareEv",
    NEXT_SCENE = "_ZN26MainMenuSimulationSelector4nextEv",
}

// 2.1.25's offsets no small function shows, each checked before use. OtherSettings: the two
// std::vector<SimpleConfigItem<bool>*> the Other settings GUI shows as checkboxes (general and developer).
// MultiplayerLobby: the agui::CheckBox "Enable non-blocking saving". InUserLogin: its success callback, a
// std::function<void()> (functor storage, manager, invoker). GlobalContext: its system locale, a std::string.
const OTHER_CHECKBOXES: [u64; 2] = [0x33b0, 0x33c8];
const LOBBY_NON_BLOCKING: u64 = 0xb460;
const LOGIN_SUCCESS: u64 = 0x10;
const SYSTEM_LOCALE: u64 = 0x388;

// The Linux build initializes the system language to "en". Only Auto uses this field.
#[unsafe(export_name = "wrap__ZN13GlobalContextC2ERKN10Filesystem4PathES3_")]
extern "C" fn global_context(c: &mut Ctx, real: Real) {
    let locale = c.x[0] + SYSTEM_LOCALE;
    if try_call(c, guest_fn(real), &[]).is_none() {
        return;
    }
    let inline = locale + 16;
    let english = mapped(locale, 32)
        && rd::<[u64; 2]>(locale) == [inline, 2]
        && rd::<[u8; 3]>(inline) == *b"en\0";
    if holds("GlobalContext", "the default system language", english) {
        let n = unsafe { game_language(inline as *mut u8, 16) };
        if n != 0 {
            wr(locale + 8, n as u64);
        }
    }
}

// An edit's check: false after one line on stderr naming the edit and what it found missing.
pub(crate) fn holds(edit: &str, expected: &str, ok: bool) -> bool {
    if !ok {
        let line = alloc::format!("{edit}: left unedited, expected {expected}\n");
        let _ = write(2, line.as_bytes());
    }
    ok
}

// Whether the game has all of an edit's functions and classes: false after one line on stderr naming one it lacks.
pub(crate) fn has(edit: &str, syms: &[&Sym]) -> bool {
    match syms.iter().find(|s| s.find().is_none()) {
        Some(s) => holds(edit, s.name(), false),
        None => true,
    }
}

// Whether `n` bytes at `at` lie in guest memory, so reading them cannot trap.
pub(crate) fn mapped(at: u64, n: u64) -> bool {
    at.checked_add(n)
        .is_some_and(|end| end <= (memory_pages() as u64) << 16)
}

// Whether `at` holds an object of the class with vtable symbol `class` (its address point is 16 bytes in).
pub(crate) fn is(at: u64, class: &Sym) -> bool {
    at.is_multiple_of(8) && mapped(at, 8) && class.find().is_some_and(|v| rd::<u64>(at) == v + 16)
}

// A function's instructions up to its first ret or tail call through a register, with their addresses.
fn code(f: &Sym) -> impl Iterator<Item = (u64, u32)> {
    let start = f.find();
    (0..4096)
        .map_while(move |i| start.map(|s| (s + 4 * i, rd::<u32>(s + 4 * i))))
        .take_while(|&(_, i)| i != 0xd65f_03c0 && i & 0xffff_fc1f != 0xd61f_0000)
}

// The byte offset an add of an immediate or an unsigned-offset load or store carries.
fn offset(i: u32) -> u64 {
    let imm = u64::from(i >> 10 & 0xfff);
    match i >> 24 & 0x1f {
        0x11 => imm,
        _ => imm << (i >> 30),
    }
}

// The offsets of a function's loads or stores of one form: the instructions equal to `form` in the bits of `mask`.
pub(crate) fn accesses(f: &Sym, mask: u32, form: u32) -> Vec<u64> {
    code(f)
        .filter(|&(_, i)| i & mask == form)
        .map(|(_, i)| offset(i))
        .collect()
}

// Whether the instruction `i` at `at` is a bl to `callee`.
pub(crate) fn calls(at: u64, i: u32, callee: u64) -> bool {
    i & 0xfc00_0000 == 0x9400_0000
        && at.wrapping_add_signed(i64::from((i << 6) as i32 >> 4)) == callee
}

// The offset the last instruction of one form (equal to `form` in the bits of `mask`) carries before a function's
// first call to `callee`.
fn before(f: &Sym, callee: &Sym, mask: u32, form: u32) -> Option<u64> {
    let callee = callee.find()?;
    let mut last = None;
    for (at, i) in code(f) {
        if i & mask == form {
            last = Some(offset(i));
        } else if calls(at, i, callee) {
            return last;
        }
    }
    None
}

// Where the object a function's first call to `callee` works on sits in the function's own: the last add of an
// immediate into register x`r` before that call.
pub(crate) fn member(f: &Sym, callee: &Sym, r: u32) -> Option<u64> {
    before(f, callee, 0xffc0_001f, 0x9100_0000 | r)
}

// The field holding the object a function's first call to `callee` works on: the last load of a pointer into
// register x`r` before that call.
pub(crate) fn pointer(f: &Sym, callee: &Sym, r: u32) -> Option<u64> {
    before(f, callee, 0xffc0_001f, 0xf940_0000 | r)
}

// The size of the object a function allocates and then builds with its first call to `ctor`: the last mov of an
// immediate into w0 or x0 (operator new's argument) before that call.
pub(crate) fn allocation(f: &Sym, ctor: &Sym) -> Option<u64> {
    let ctor = ctor.find()?;
    let mut last = None;
    for (at, i) in code(f) {
        if i & 0x7fe0_001f == 0x5280_0000 {
            last = Some(u64::from(i >> 5 & 0xffff));
        } else if calls(at, i, ctor) {
            return last;
        }
    }
    None
}

// The size of the objects a deleting destructor frees: its first mov of an immediate into w1, for operator delete.
pub(crate) fn deleted(f: &Sym) -> Option<u64> {
    code(f)
        .find(|&(_, i)| i & 0xffe0_001f == 0x5280_0001)
        .map(|(_, i)| u64::from(i >> 5 & 0xffff))
}

// A std::string's bytes: its pointer, then its length.
pub(crate) fn string<'a>(s: u64) -> &'a [u8] {
    slice(rd(s), rd::<u64>(s + 8) as usize)
}

// Runs `f` on the game's translation of a locale key, a std::string in place that `f` may move out.
pub(crate) fn localised<R>(
    c: &mut Ctx,
    key: &str,
    f: impl FnOnce(&mut Ctx, u64) -> Option<R>,
) -> Option<R> {
    // pointer, length, then capacity or the short string itself
    let mut s = [0u64; 4];
    let at = addr(s.as_mut_ptr());
    let global = rd::<u64>(GLOBAL_CONTEXT.get());
    // result, GlobalContext, the key as std::string_view (length, pointer), and no parameters
    try_call(
        c,
        LOCALISE.get(),
        &[at, global, key.len() as u64, addr(key.as_ptr()), 0, 0],
    )?;
    let r = f(c, at);
    if s[0] != at + 16 {
        free(s[0]);
    }
    r
}

// <HOME>/.factorio/<dir>/, made when missing: the browser's system-install layout keeps the game's data there. The
// guest's environment starts with the guest; HOME is Emscripten's.
pub(crate) fn data_dir(dir: &[u8]) -> Result<Vec<u8>, i32> {
    let home = match unsafe { getenv(c"HOME".as_ptr()) } {
        h if h.is_null() => return Err(ENOENT),
        h => cstr(addr(h)),
    };
    let path = [home, b"/.factorio/", dir, b"/"].concat();
    for end in [home.len() + 10, path.len() - 1] {
        let made = [&path[..end], b"\0"].concat();
        if unsafe { sys::mkdir(made.as_ptr().cast(), 0o755) } != 0 && errno() != EEXIST {
            return Err(errno());
        }
    }
    Ok(path)
}

// Other settings a browser tab cannot honour, off and gone from the settings GUI: the updater's (it fetches native
// builds; with it off the game starts without the updater and its login prompt), the crash-log upload and
// non-blocking saving, which fork the game, and the lighting of desktop keyboards and mice.
const OFF: [&[u8]; 7] = [
    b"check-updates",
    b"enable-experimental-updates",
    b"enable-crash-log-uploading",
    b"non-blocking-saving",
    b"enable-razer-chroma-support",
    b"enable-logitech-led-support",
    b"enable-steelseries-gamesense-support",
];

#[unsafe(export_name = "wrap__ZN13OtherSettingsC2ERK12PropertyTree")]
extern "C" fn other_settings(c: &mut Ctx, real: Real) {
    let settings = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| settings_off(c, settings));
}

fn settings_off(c: &mut Ctx, settings: u64) -> Option<()> {
    const EDIT: &str = "OtherSettings::OtherSettings";
    // ConfigItemBase's name, which SimpleConfigItem<bool>::loadValue hands to parseValue
    let name_at = member(&LOAD_BOOL, &PARSE_BOOL, 0);
    let name = |item: u64| string(item + name_at.unwrap_or(0));
    let lists = OTHER_CHECKBOXES.map(|at| settings + at);
    let items = lists.map(|list| {
        let [begin, end, cap]: [u64; 3] = rd(list);
        let n = end.wrapping_sub(begin) / 8;
        let sane = begin <= end && end <= cap && (end - begin).is_multiple_of(8) && n < 1 << 12;
        (sane && mapped(begin, end - begin))
            .then(|| slice::<u64>(begin, n as usize).to_vec())
            .filter(|items| items.iter().all(|&i| is(i, &BOOL_ITEM)))
    });
    let [Some(general), Some(developer)] = items else {
        holds(EDIT, "two lists of boolean settings", false);
        return Some(());
    };
    let found = name_at.is_some() && general.iter().any(|&i| name(i) == b"check-updates");
    if !holds(EDIT, "check-updates among its settings", found) {
        return Some(());
    }
    // a const std::string& loadValue only reads
    let no = [addr(b"false".as_ptr()), 5, 0, 0];
    for (list, items) in lists.into_iter().zip([general, developer]) {
        let (off, kept): (Vec<u64>, Vec<u64>) =
            items.into_iter().partition(|&i| OFF.contains(&name(i)));
        for i in off {
            try_call(c, LOAD_BOOL.get(), &[i, addr(&no)])?;
        }
        let begin: u64 = rd(list);
        slice_mut(begin, kept.len()).copy_from_slice(&kept);
        wr(list + 8, begin + 8 * kept.len() as u64);
    }
    Some(())
}

// The host dialog has its own non-blocking saving for the server it starts: the box is unchecked and hidden, and the
// dialog stores that when confirmed.
#[unsafe(export_name = "wrap__ZN22AppManagerStateWithGuiI16MultiplayerLobbyE9enableGuiEv")]
extern "C" fn multiplayer_lobby(c: &mut Ctx, real: Real) {
    let state = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| lobby_saving_off(c, state));
}

fn lobby_saving_off(c: &mut Ctx, state: u64) -> Option<()> {
    const EDIT: &str = "AppManagerStateWithGui<MultiplayerLobby>::enableGui";
    const CAPTION: &str = "gui-multiplayer-lobby.non-blocking-saving";
    if !has(EDIT, &[&LOBBY, &LOCALISE, &TEXT, &SET_VISIBLE]) {
        return Some(());
    }
    let checkbox = try_call(c, LOBBY.get(), &[state])? + LOBBY_NON_BLOCKING;
    let captioned = match is(checkbox, &CHECK_BOX) {
        false => false,
        // the caption, which the lobby follows with an icon for its tooltip
        true => localised(c, CAPTION, |c, caption| {
            try_call(c, TEXT.get(), &[checkbox])
                .map(|text| string(text).starts_with(string(caption)))
        })?,
    };
    // agui::ToggleButton's check state, the one value nextCheckState stores: 0 unchecked
    let checked = accesses(&NEXT_CHECK, 0xffc0_0000, 0xb900_0000);
    match (captioned, &checked[..]) {
        (true, &[at]) => {
            wr(checkbox + at, 0u32);
            try_call(c, SET_VISIBLE.get(), &[checkbox, 0]).map(drop)
        }
        _ => {
            holds(EDIT, "its non-blocking saving checkbox", false);
            Some(())
        }
    }
}

// The only other way into the updater is About's "Check for updates", which is left out.
#[unsafe(export_name = "wrap__ZN6DialogI14AboutGuiResultE15addResultButtonERK15LocalisedStringS0_PKN4agui11ButtonStyleE")]
extern "C" fn about_button(c: &mut Ctx, real: Real) {
    // a LocalisedString starts with its key
    if string(c.x[1]) != b"gui-update.check-updates-now" {
        real(c)
    }
}

imports! {
    #[export_name = "hook__ZN24ParallelModUpdateChecker5startEv"]
    fn mod_update_check() {}
}

// The game's own version names its build's platform wherever it shows (main menu, About, --version, the log header,
// the User-Agent factorio.com sees); the page's platform is wasm. Saves and multiplayer messages carry the version and
// build only, so a native server or game sees no difference.
#[unsafe(export_name = "wrap__ZN18ApplicationVersionC2EPKcjNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE")]
extern "C" fn application_version(c: &mut Ctx, real: Real) {
    const EDIT: &str = "ApplicationVersion::ApplicationVersion";
    // a std::string by value comes as a pointer to it, which the constructor copies from
    let wasm = [addr(b"wasm".as_ptr()), 4, 0, 0];
    if has(EDIT, &[&CURRENT_VERSION]) && CURRENT_VERSION.get() == c.x[0] {
        c.x[3] = addr(&wasm);
    }
    real(c)
}

pub(crate) fn known_sound_layout() -> bool {
    CURRENT_VERSION
        .find()
        .is_some_and(|v| rd::<[u16; 3]>(v) == [2, 1, 25] && rd::<u32>(v + 8) == 88022)
}

// In 2.1.25 SDL_IOFromConstMem retains only the data, not its adapter.
// Move the adapter before the sample escapes, never a disk stream or worker.
#[unsafe(export_name = "wrap__ZN17SoundInterfaceSDL12createSampleERK11PackagePath")]
extern "C" fn create_sample(c: &mut Ctx, real: Real) {
    let out = c.x[8];
    if try_call(c, guest_fn(real), &[]).is_none() || out == 0 {
        return;
    }
    if !known_sound_layout() {
        return;
    }
    let sample = rd::<u64>(out);
    if sample == 0 || !is(sample, &SAMPLE) || !mapped(sample, 0x50) {
        return;
    }
    let input = sample + 0x48;
    let a = rd::<u64>(input);
    if a == 0 || !is(a, &ADAPTER) || !mapped(a, samples::RING + 256) {
        return;
    }
    let [data, size] = rd::<[u64; 2]>(a + 8);
    let io = rd::<u64>(a + samples::RING + 0xf8);
    let external = |p, n| p != 0 && mapped(p, n) && (p >= a + samples::RING + 256 || p + n <= a);
    if size == 0
        || !external(data, size)
        || rd::<u64>(a + 0x28) != 0
        || rd::<u64>(a + 0xc0) != 0
        || !external(io, 64)
    {
        return;
    }
    let mem = rd::<u64>(io + 56);
    if external(mem, 24)
        && rd::<[u64; 3]>(mem) == [data, data, data + size]
        && let Some(new) = samples::pack(a)
    {
        wr(input, new);
        free(a);
    }
}

// Saving the sprite atlas cache reads each atlas back from the GPU, which WebGL2 cannot do for compressed textures.
// There gl.rs keeps what the game uploads, from here, where it starts filling atlases it found no cache of (its bool
// argument asks only to crop the sprites), until it has saved them.
#[unsafe(export_name = "wrap__ZN12AtlasBuilder39tryLoadSpritesWithFallbackToMinimalModeEb")]
extern "C" fn load_sprites(c: &mut Ctx, real: Real) {
    if !crate::start::webgpu() && c.x[1] & 1 == 0 {
        crate::gl::save_atlases(true);
    }
    real(c)
}

// Without those copies the game finishes loading sprites as it does after loading them from the cache: its bool
// argument, kept in a register, is tested once, by a tbnz that jumps past the save (which begins by rotating the cache
// files).
#[unsafe(export_name = "wrap__ZN12AtlasBuilder20finishLoadingSpritesEb")]
extern "C" fn finish_loading_sprites(c: &mut Ctx, real: Real) {
    const EDIT: &str = "AtlasBuilder::finishLoadingSprites";
    let saving = crate::gl::saving_atlases();
    let edit = !crate::start::webgpu()
        && !saving
        && c.x[1] & 1 == 0
        && has(EDIT, &[&FINISH_SPRITES, &ROTATE_ATLASES])
        && holds(EDIT, "an argument that skips the save", skips_save());
    if edit {
        c.x[1] = 1;
    }
    real(c);
    if saving {
        crate::gl::save_atlases(false);
    }
}

fn skips_save() -> bool {
    let f = || code(&FINISH_SPRITES);
    // mov wN, w1, then the first tbz or tbnz on bit 0 of wN
    let kept = f().find_map(|(_, i)| (i & !31 == 0x2a01_03e0).then_some(i & 31));
    let test = kept.and_then(|r| f().find(|&(_, i)| i & 0xfef8_001f == 0x3600_0000 | r));
    let save = f().find(|&(at, i)| calls(at, i, ROTATE_ATLASES.get()));
    let (Some((at, i)), Some((save, _))) = (test, save) else {
        return false;
    };
    let target = at.wrapping_add_signed(i64::from((i << 13) as i32 >> 18 << 2));
    i >> 24 & 1 == 1 && at < save && save < target
}

// PlayerData has shuffled the menu simulations before the atlas starts loading. Read the
// queue after construction and after each real selection, without advancing the game's RNG.
#[unsafe(export_name = "wrap__ZN10PlayerDataC2Ev")]
extern "C" fn player_data(c: &mut Ctx, real: Real) {
    let data = c.x[0];
    if try_call(c, guest_fn(real), &[]).is_some()
        && let Some(offset) = member(&PREPARE, &NEXT_SCENE, 0)
    {
        menu_scenes(data + offset, false);
    }
}

#[unsafe(export_name = "wrap__ZN26MainMenuSimulationSelector4nextEv")]
extern "C" fn next_scene(c: &mut Ctx, real: Real) {
    let selector = c.x[0];
    if try_call(c, guest_fn(real), &[]).is_some() {
        menu_scenes(selector, true);
    }
}

fn menu_scenes(selector: u64, advanced: bool) {
    // next() has two vectors of std::string, played then pending. Its first two pre-indexed
    // ldp instructions step to pending, then back one string from pending.end().
    let mut steps = code(&NEXT_SCENE)
        .filter(|&(_, i)| i & 0xffc0_0000 == 0xa9c0_0000)
        .map(|(_, i)| ((i << 10) as i32 >> 25) * 8);
    if selector == 0
        || !mapped(selector, 48)
        || steps.next() != Some(24)
        || steps.next() != Some(-32)
    {
        return;
    }
    let scene = |vector: u64, from_end: u64| -> Option<&[u8]> {
        let [begin, end, cap]: [u64; 3] = rd(vector);
        let size = end.checked_sub(begin)?;
        if begin == 0
            || end > cap
            || size < from_end * 32
            || !size.is_multiple_of(32)
            || !mapped(begin, size)
        {
            return None;
        }
        let [p, n]: [u64; 2] = rd(end - from_end * 32);
        if p == 0 || n == 0 || n > 256 || !mapped(p, n) {
            return None;
        }
        Some(slice(p, n as usize))
    };
    let pending = selector + 24;
    let (first, next) = if advanced {
        (scene(selector, 1), scene(pending, 1))
    } else {
        (scene(pending, 1), scene(pending, 2))
    };
    let first = first.unwrap_or_default();
    let next = next.unwrap_or_default();
    if !first.is_empty() || !next.is_empty() {
        unsafe { game_scenes(first.as_ptr(), first.len(), next.as_ptr(), next.len()) };
    }
}

// A row of the dialog that syncs mods with a save or a server: a mod the player lacks that the portal has comes as
// status 5, ready to download, the one status that row offers a Download box for. It becomes status 8, not on the
// mod portal, and the player installs the mod (the dialog's Install, ui.rs).
#[unsafe(export_name = "wrap__ZN14SyncModGuiDataC2ERK5ModID13SyncModStatusbb")]
extern "C" fn sync_row(c: &mut Ctx, real: Real) {
    const EDIT: &str = "SyncModGuiData::SyncModGuiData";
    const READY: u32 = 5;
    const ABSENT: u64 = 8;
    if c.x[2] as u32 == READY {
        // the constructor copies the status (w2) aside, then compares it with 5 to offer the download
        let status = code(&SYNC_ROW).find_map(|(_, i)| (i & !31 == 0x2a02_03e0).then_some(i & 31));
        let offers = status
            .is_some_and(|s| code(&SYNC_ROW).any(|(_, i)| i == 0x7100_001f | READY << 10 | s << 5));
        if holds(EDIT, "status 5 offering the download", offers) {
            c.x[2] = ABSENT;
        }
    }
    real(c)
}

// Password login returns normally only after the server issued a token. Failed attempts (including requests for
// a second factor) throw. The authentication code is a separate argument and stays out of the password manager.
#[unsafe(export_name = "wrap__ZN19AuthServerConnector5loginERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES7_S7_mS7_")]
extern "C" fn account_login(c: &mut Ctx, real: Real) {
    let [name, password, steam] = [c.x[1], c.x[2], c.x[4]];
    if try_call(c, guest_fn(real), &[]).is_some() && steam == 0 {
        ui::store_login(b"", string(name), string(password));
    }
}

// Without portal credentials the game asks the player to log in before that dialog opens, to download the missing
// mods; the dialog opens at once instead. The login's success callback is the step that opens it.
#[unsafe(export_name = "wrap__ZN10AppManager9pushStateEP15AppManagerState")]
extern "C" fn push_state(c: &mut Ctx, real: Real) {
    let state = c.x[1];
    let success = state + LOGIN_SUCCESS;
    let invoker = match is(state, &LOGIN) {
        true => rd::<u64>(success + 24),
        false => 0,
    };
    let sync = [&SYNC_SAVE, &SYNC_SERVER]
        .iter()
        .any(|s| s.find() == Some(invoker))
        && has("AppManager::pushState", &[&LOGIN_DELETE]);
    match sync {
        false => real(c),
        true => {
            if try_call(c, invoker, &[success]).is_some() {
                let _ = try_call(c, LOGIN_DELETE.get(), &[state]);
            }
        }
    }
}

// The game fits its automatic UI scale to the window's pixels: 1.0 per 1856 x 1016, in quarter steps from 0.75 to 2
// (1 to 2 on a Steam Deck, which a page never is). A page's window is its CSS size times the device pixel ratio, so
// the higher the ratio the smaller the UI on the page (half the size at 2 in a small window). The same fit to the CSS
// size, times the ratio, keeps that size.
#[unsafe(export_name = "wrap__ZN17InterfaceSettings26refreshAutomaticScaleValueEv")]
extern "C" fn ui_scale(c: &mut Ctx, real: Real) {
    const EDIT: &str = "InterfaceSettings::refreshAutomaticScaleValue";
    // Scale modes as the function tests them: a new automatic scale counts in mode 0, a new display scale in mode 2.
    const AUTOMATIC: u8 = 0;
    const DISPLAY: u8 = 2;
    // The function reads GlobalContext's window size (an i32 pair it loads as two i16) and InterfaceSettings' scale
    // mode (its one byte load), stores the display scale and then the automatic scale (f64), and sets GlobalContext's
    // flag that has the main loop apply a new scale (its one byte store).
    let fields = [
        (0xffc0_0000, 0x79c0_0000),
        (0xffc0_0000, 0x3940_0000),
        (0xffc0_0000, 0xfd00_0000),
        (0xffc0_0000, 0x3900_0000),
    ]
    .map(|(mask, form)| accesses(&SCALE, mask, form));
    let (size, mode, display, auto, changed) = match fields.each_ref().map(|f| &f[..]) {
        [&[w, h], &[mode], &[display, auto], &[changed]] if h == w + 4 => {
            (w, mode, display, auto, changed)
        }
        _ => {
            holds(EDIT, "its accesses to the scales", false);
            return real(c);
        }
    };
    let settings = c.x[0];
    let global = rd::<u64>(GLOBAL_CONTEXT.get());
    // the game compares its own scale with the one stored, which is ours: the flag is decided again below
    let before: (f64, f64) = (rd(settings + auto), rd(settings + display));
    let was = rd::<u8>(global + changed) != 0;
    if try_call(c, guest_fn(real), &[]).is_none() {
        return;
    }
    // SDL's display scale of the window, the device pixel ratio
    let ratio: f64 = rd(settings + display);
    let [w, h]: [i32; 2] = rd(global + size);
    let fit = f64::min(f64::from(w) / 1856.0, f64::from(h) / 1016.0) / ratio;
    let scale = (libm::floor(fit * 4.0) / 4.0).clamp(0.75, 2.0) * ratio;
    wr(settings + auto, scale);
    let new = match rd::<u8>(settings + mode) {
        AUTOMATIC => before.0 != scale,
        DISPLAY => before.1 != ratio,
        _ => false,
    };
    wr(global + changed, was || new);
}
