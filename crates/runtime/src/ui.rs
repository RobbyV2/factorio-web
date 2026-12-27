use crate::game::{
    LOCALISE, SET_VISIBLE, accesses, deleted, has, holds, is, localised, mapped, member, pointer,
    string,
};
use crate::net::{self, Relay, Status};
use crate::string::strerror;
use crate::*;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

mod files;
mod settings;

pub(crate) use settings::{load_memory_limit, ui_memory_limit};

use files::{EXPORT, IMPORT, INSTALL};
use settings::open_relay;

unsafe extern "C" {
    fn ui_watch_files(ready: *const AtomicU32);
    fn ui_memory_ready();
    fn ui_ask_controls() -> bool;
    fn ui_firefox() -> bool;
    fn ui_playing(playing: bool);
    fn ui_open(url: *const c_char) -> bool;
    fn ui_login_store(address: *const u8, name: *const u8, password: *const u8);
    fn ui_login_offer(dialog: Login, request: u32);
    fn guest_find(a: u64) -> u64;
}

const REPOSITORY: &CStr = c"https://github.com/RobbyV2/factorio-web";
const ASK_CONTROLS: &str = "Holding Ctrl while you walk up closes this tab (Ctrl+W). Swap Ctrl and Alt in the game's shortcuts (Alt+click moves items)? Alt alone still toggles the detailed view.";
const ASK_FIREFOX: &str = "Holding Ctrl while you walk up closes this tab (Ctrl+W), and Shift+right-click opens Firefox's menu. Swap Ctrl and Alt in the game's shortcuts (Alt+click moves items), and use Shift+middle-click instead of Shift+right-click? Alt alone still toggles the detailed view.";

syms! {
    BUTTON = "_ZN4agui6buttonEONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEPNS_6WidgetESt8functionIFvvEEPKNS_11ButtonStyleE",
    ADD_LEFT = "_ZN6DialogI19ConfirmCancelResultE19addResultButtonLeftERK15LocalisedStringS0_PKN4agui11ButtonStyleE",
    ROW = "_ZTVN4agui14HorizontalFlowE",
    ADD = "_ZN4agui6Widget3addEPS0_",
    GUI_STYLE = "_ZTV8GuiStyle",
    STYLE = "_ZN8GuiStyle8getStyleESt17basic_string_viewIcSt11char_traitsIcEE",
    BUTTON_STYLE = "_ZTV15IntegratedStyleI24ButtonStyleSpecificationE",
    AGUI_STYLE = "_ZN15IntegratedStyleI24ButtonStyleSpecificationE12getAguiStyleEv",
    COLUMN = "_ZTVN4agui12VerticalFlowE",
    TABS = "_ZTVN4agui10TabbedPaneE",
    REMOVE_TAB = "_ZN4agui10TabbedPane9removeTabEi",
    LABEL = "_ZN4agui5labelEONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEPKNS_10LabelStyleENS_10SingleLineE",
    LABEL_STYLE = "_ZTV15IntegratedStyleI23LabelStyleSpecificationE",
    LABEL_AGUI_STYLE = "_ZN15IntegratedStyleI23LabelStyleSpecificationE12getAguiStyleEv",
    LABEL_ROOT_STYLE = "_ZTV19IntegratedRootStyleI23LabelStyleSpecificationE",
    LABEL_ROOT_AGUI_STYLE = "_ZN19IntegratedRootStyleI23LabelStyleSpecificationE12getAguiStyleEv",
    LABEL_TEXT = "_ZN4agui5Label7setTextERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    NEW = "_Znwm",
    TEXT_FIELD = "_ZTVN4agui9TextFieldE",
    BOX_TEXT = "_ZNK4agui7TextBox7getTextB5cxx11Ev",
    BOX_SET_TEXT = "_ZN4agui7TextBox7setTextERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    AGUI_WIDGET = "_ZTVN4agui6WidgetE",
    AGUI_LABEL = "_ZTVN4agui5LabelE",
    LABEL_DEFAULT = "_ZN4agui5Label12defaultStyleE",
    RESIZE_BACKGROUND = "_ZN10AppManager21resizeBackgroundImageEv",
    REQUIRED_WIDTH = "_ZN4agui5Label16getRequiredWidthEv",
    GUI = "_ZN4agui3Gui8instanceE",
    GUI_ADD = "_ZN4agui3Gui3addEPNS_6WidgetE",
    LOCATION = "_ZNK4agui6Widget11getLocationEv",
    SET_LOCATION = "_ZN4agui6Widget11setLocationEii",
    CONTENT_SIZE = "_ZNK4agui6Widget14getContentSizeEv",
    MOVE_BEFORE = "_ZN4agui6Widget16moveWidgetBeforeEPS0_S1_",
    LOGIN_GUI = "_ZN40AppManagerStateWithGuiManualConstructionI23FactorioAccountLoginGuiE6getGuiEv",
    ON_CLICK = "_ZN4agui6Widget7onClickEPNS_17GenericTargetableESt8functionIFvvEE",
    ABOUT_ENABLE = "_ZN22AppManagerStateWithGuiI8AboutGuiE9enableGuiEv",
    LINK = "_ZN9HyperLinkC2EONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES6_",
    LINK_DELETE = "_ZN9HyperLinkD0Ev",
    TABLE = "_ZTVN4agui5TableE",
    CONTROL_ENABLE = "_ZN22AppManagerStateWithGuiI18ControlSettingsGuiE9enableGuiEv",
    CONTROL_GET_GUI = "_ZN40AppManagerStateWithGuiManualConstructionI18ControlSettingsGuiE6getGuiEv",
    IN_GAME_PROCESS = "_ZN6InGame7processEP10AppManager",
    CONTROLS_SHOW = "_ZN18ControlSettingsGui32refreshButtonToInputValueMappingEv",
    CONTROLS_CHANGED = "_ZN11SettingsGui22updateResetButtonStateEv",
    CONTROLS = "_ZZN12ControlInput19getControlInputListEvE16controlInputList",
    CONTROL_ITEM = "_ZTV16SimpleConfigItemI17ControlInputValueE",
    CONTROL_LIST = "_ZTV15ControlSettings",
    CONTROL_LIST_RELEASE = "_ZN15ListChangeGuardD2Ev",
    CONTROL_SET = "_ZN17StorageConfigItemI17ControlInputValueE8setValueES0_",
    CONTROL_SAME = "_ZNK17ControlInputValueeqERKS_",
    CONTROL_COLLISIONS = "_ZN17ControlInputValue27refreshCollidesWithGuiInputEv",
    TRANSLATIONS_DROP = "_ZN13GlobalContext32clearPrototypeTranslationResultsEv",
    NEXT_NODE = "_ZSt18_Rb_tree_incrementPSt18_Rb_tree_node_base",
    POP_STATE = "_ZN10AppManager8popStateEv",
    NOTICE = "_ZN10AppManager6noticeERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES7_St8functionIFvvEE",
    CONFIRM = "_ZN10AppManager7confirmERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEPKcSt8functionIFvvEESC_PKN4agui11ButtonStyleEbb",
}

// 2.1.25's offsets, each checked before use
const GUI_STYLE_AT: u64 = 0x260;
const MODS_TABS: u64 = 0xd10;
const MENU_BUTTONS: u64 = 0xf80;
// agui::TextField's flag for hidden text
const SECRET: u64 = 0xa67;
// FactorioAccountLoginGui's name and password
const LOGIN_FIELDS: [u64; 2] = [0x1db0, 0x2820];

type Handler = fn(&mut Ctx, u64) -> Option<()>;

// vtable, getAguiStyle
type StyleClass<'a> = (&'a Sym, &'a Sym);

static LABELS: [StyleClass; 2] = [
    (&LABEL_STYLE, &LABEL_AGUI_STYLE),
    (&LABEL_ROOT_STYLE, &LABEL_ROOT_AGUI_STYLE),
];

enum Caption {
    // a locale key
    Key(&'static str),
    // up to 15 bytes, which a std::string keeps in place
    Text(&'static str),
}

struct Button {
    caption: Caption,
    click: Handler,
    calls: &'static [&'static Sym],
}

static GITHUB: Button = Button {
    caption: Caption::Text("GitHub"),
    click: open_repository,
    calls: &[],
};
static WEB_CONTROLS: Button = Button {
    caption: Caption::Text("Web controls"),
    click: fill_web_controls,
    calls: &[
        &CONTROLS_SHOW,
        &CONTROLS_CHANGED,
        &CONTROL_ITEM,
        &CONTROL_SAME,
        &NEXT_NODE,
    ],
};
static OPEN_RELAY: Handler = open_relay;
static USE_WEB_CONTROLS: Handler = use_web_controls;

// the config item's value, its default behind it
const VALUE: u64 = 0x98;
const DEFAULT: u64 = VALUE + size_of::<Binding>() as u64;
type Binding = [u64; 7];
// the binding and its alternative
const BINDINGS: [u64; 2] = [0x18, 0x128];

// Browsers keep Ctrl+W, T, N and Tab. Firefox opens its menu on Shift+right-click.
fn web_binding(at: u64) {
    const CTRL: u8 = 1;
    const SHIFT: u8 = 2;
    const ALT: u8 = 4;
    const KEY: u8 = 1;
    const MOUSE: u8 = 2;
    const WHEEL: u8 = 3;
    let (kind, code, held) = (rd::<u8>(at), rd::<u32>(at + 4), rd::<u8>(at + 8));
    if !matches!(kind, KEY | MOUSE | WHEEL) {
        return;
    }
    let function = kind == KEY && matches!(code, 58..=69);
    if matches!(held & (CTRL | ALT), CTRL | ALT) && !function {
        wr(at + 8, held ^ (CTRL | ALT));
    }
    if kind == MOUSE && held & SHIFT != 0 && matches!(code, 2 | 3) && unsafe { ui_firefox() } {
        wr(at + 4, 5 - code);
    }
}

fn is_default(c: &mut Ctx, item: u64, at: u64) -> Option<bool> {
    let empty = |v: u64| rd::<[u64; 2]>(v + 16) == [v + 32, 0];
    if !is(item, &CONTROL_ITEM) || !empty(item + DEFAULT) || !empty(at) {
        return Some(false);
    }
    try_call(c, CONTROL_SAME.get(), &[at, item + DEFAULT]).map(|same| same & 1 != 0)
}

// std::map nodes: button, a second word, config item, binding
fn fill_web_controls(c: &mut Ctx, gui: u64) -> Option<()> {
    unsafe { ui_ask_controls() };
    let first = accesses(&CONTROLS_SHOW, 0xffc0_03e0, 0xf940_0260)
        .first()
        .map_or(0, |at| gui + at);
    let mut node = rd::<u64>(first);
    let found = first != 0 && mapped(node, 0x38) && is(rd(node + 0x30), &CONTROL_ITEM);
    if !holds("Web controls", "the dialog's bindings", found) {
        return Some(());
    }
    while node != first - 16 {
        if is_default(c, rd(node + 0x30), node + 0x38)? {
            web_binding(node + 0x38);
        }
        node = try_call(c, NEXT_NODE.get(), &[node])?;
    }
    try_call(c, CONTROLS_SHOW.get(), &[gui])?;
    try_call(c, CONTROLS_CHANGED.get(), &[gui]).map(|_| ())
}

// The flag holds reports back: the game saves all settings at each.
fn use_web_controls(c: &mut Ctx, app: u64) -> Option<()> {
    try_call(c, POP_STATE.get(), &[app])?;
    let [first, end] = rd::<[u64; 2]>(CONTROLS.get());
    let controls = slice::<u64>(first, ((end - first) / 8) as usize);
    let list = rd::<u64>(controls.first()? + BINDINGS[0] + 0x90);
    let held = accesses(&CONTROL_LIST_RELEASE, 0xffc0_03ff, 0x3900_001f);
    let found = is(list, &CONTROL_LIST) && !held.is_empty();
    if !holds("Web controls", "the controls' settings", found) {
        return Some(());
    }
    wr(list + held[0], 1u8);
    for item in controls
        .iter()
        .flat_map(|control| BINDINGS.map(|at| control + at))
    {
        if is_default(c, item, item + VALUE)? {
            let mut new: Binding = rd(item + DEFAULT);
            let at = addr(new.as_mut_ptr());
            new[2] = at + 32;
            web_binding(at);
            try_call(c, CONTROL_SET.get(), &[item, at])?;
        }
    }
    try_call(c, CONTROL_LIST_RELEASE.get(), &[list])?;
    try_call(c, CONTROL_COLLISIONS.get(), &[])?;
    try_call(c, TRANSLATIONS_DROP.get(), &[rd(GLOBAL_CONTEXT.get())]).map(|_| ())
}

#[unsafe(export_name = "wrap__ZN7ModsGuiC2Ev")]
extern "C" fn mods_gui(c: &mut Ctx, real: Real) {
    const EDIT: &str = "ModsGui::ModsGui";
    let gui = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        let tabs = gui + MODS_TABS;
        if holds(EDIT, "its agui::TabbedPane", is(tabs, &TABS)) && has(EDIT, &[&REMOVE_TAB]) {
            for tab in [2, 1] {
                try_call(c, REMOVE_TAB.get(), &[tabs, tab])?;
            }
        }
        add_buttons(c, EDIT, gui, &[&INSTALL])
    });
}

#[unsafe(export_name = "wrap__ZN10LoadMapGuiC2ERKN10Filesystem4PathEONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEibbb")]
extern "C" fn load_map_gui(c: &mut Ctx, real: Real) {
    let gui = c.x[0];
    let _ = try_call(c, guest_fn(real), &[])
        .and_then(|_| add_buttons(c, "LoadMapGui::LoadMapGui", gui, &[&IMPORT, &EXPORT]));
}

// The dialog for a server's mods is built here too.
#[unsafe(export_name = "wrap__ZN19SyncModsWithSaveGuiC2ERK14LoadMapModDataRKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEERK12PropertyTree20WhatToDoAfterRestart")]
extern "C" fn sync_mods_gui(c: &mut Ctx, real: Real) {
    let gui = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        add_buttons(
            c,
            "SyncModsWithSaveGui::SyncModsWithSaveGui",
            gui,
            &[&INSTALL],
        )
    });
}

#[unsafe(export_name = "wrap__ZN11MainMenuGuiC2ERK21PackageFilesystemInfo")]
extern "C" fn main_menu_gui(c: &mut Ctx, real: Real) {
    const EDIT: &str = "MainMenuGui::MainMenuGui";
    unsafe { ui_memory_ready() };
    let gui = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        add_to(
            c,
            EDIT,
            gui,
            rd(gui + MENU_BUTTONS),
            "menu_button",
            &[&GITHUB],
        )
    });
}

#[unsafe(export_name = "wrap__ZN22AppManagerStateWithGuiI8AboutGuiE9enableGuiEv")]
extern "C" fn about_gui(c: &mut Ctx, real: Real) {
    const EDIT: &str = "AboutGui::enableGui";
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        let calls = [&ADD, &LABEL, &LABEL_DEFAULT, &NEW, &LINK, &LINK_DELETE];
        has(EDIT, &calls).then_some(())?;
        // agui::Widget::add loads its argument's parent first.
        let parent = *accesses(&ADD, 0xffc0_03e0, 0xf940_0020).first()?;
        let table = rd(LAST_LINK.load(Ordering::Relaxed) + parent);
        holds(EDIT, "Forums in a table", is(table, &TABLE)).then_some(())?;
        let size = deleted(&LINK_DELETE)?;
        let label = short("Port GitHub:", |s| {
            try_call(c, LABEL.get(), &[s, LABEL_DEFAULT.get(), 0])
        })?;
        add(c, table, label)?;
        let link = try_call(c, NEW.get(), &[size])?;
        let url = REPOSITORY.to_bytes();
        long(url.strip_prefix(b"https://")?, |text| {
            long(url, |url| try_call(c, LINK.get(), &[link, text, url]))
        })?;
        wr(link + 0x88, rd::<u32>(link + 0x88) | 0x200);
        add(c, table, link)
    });
}

// Forums, in the table that the GitHub row joins
static LAST_LINK: AtomicU64 = AtomicU64::new(0);

#[unsafe(export_name = "wrap__ZN9HyperLinkC2EONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES6_")]
extern "C" fn hyper_link(c: &mut Ctx, real: Real) {
    LAST_LINK.store(c.x[0], Ordering::Relaxed);
    let _ = try_call(c, guest_fn(real), &[]);
}

#[unsafe(export_name = "wrap__ZN22AppManagerStateWithGuiI18ControlSettingsGuiE9enableGuiEv")]
extern "C" fn control_settings_gui(c: &mut Ctx, real: Real) {
    let state = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        let gui = try_call(c, CONTROL_GET_GUI.get(), &[state])?;
        add_buttons(c, "ControlSettingsGui::enableGui", gui, &[&WEB_CONTROLS])
    });
}

fn add_buttons(c: &mut Ctx, edit: &str, gui: u64, buttons: &[&'static Button]) -> Option<()> {
    let row = member(&ADD_LEFT, &SET_VISIBLE, 0).map_or(0, |at| gui + at);
    add_to(c, edit, gui, row, "dialog_button", buttons)
}

fn add_to(
    c: &mut Ctx,
    edit: &str,
    gui: u64,
    flow: u64,
    name: &str,
    buttons: &[&'static Button],
) -> Option<()> {
    let found = is(flow, &ROW) || is(flow, &COLUMN);
    let calls = [&LOCALISE, &BUTTON, &ADD, &AGUI_WIDGET];
    if !holds(edit, "its flow of buttons", found) || !has(edit, &calls) {
        return Some(());
    }
    let style = style(c, edit, name, &[(&BUTTON_STYLE, &AGUI_STYLE)])?;
    for &b in buttons.iter().filter(|b| has(edit, b.calls)) {
        let click = handler(gui, &b.click);
        let make =
            |c: &mut Ctx, caption| try_call(c, BUTTON.get(), &[caption, gui, addr(&click), style]);
        let button = match b.caption {
            Caption::Key(key) => localised(c, key, make),
            Caption::Text(text) => short(text, |s| make(c, s)),
        }?;
        add(c, flow, button)?;
    }
    Some(())
}

fn style(c: &mut Ctx, edit: &str, name: &str, classes: &[StyleClass]) -> Option<u64> {
    let styles = rd::<u64>(rd::<u64>(GLOBAL_CONTEXT.get()) + GUI_STYLE_AT);
    let found = holds(edit, "the game's GuiStyle", is(styles, &GUI_STYLE)) && has(edit, &[&STYLE]);
    found.then_some(())?;
    let named = [styles, name.len() as u64, addr(name.as_ptr())];
    let style = try_call(c, STYLE.get(), &named)?;
    let agui = classes
        .iter()
        .find(|(class, _)| is(style, class))
        .map(|&(_, agui)| agui);
    holds(
        edit,
        &format!("a {name} style"),
        agui.is_some_and(|a| has(edit, &[a])),
    )
    .then_some(())?;
    try_call(c, agui?.get(), &[style])
}

// two words in place, manager, invoker
fn handler(data: u64, h: &'static Handler) -> [u64; 4] {
    [
        data,
        addr(h),
        guest_fn(ui_function_manager),
        guest_fn(ui_click),
    ]
}

// a std::string in place, which `f` may move out
fn short<R>(text: &str, f: impl FnOnce(u64) -> R) -> R {
    let mut s = [0u64; 4];
    let at = addr(s.as_mut_ptr());
    wr(at, [at + 16, text.len() as u64]);
    put_str(at + 16, text.as_bytes());
    f(at)
}

// a std::string on the heap, which `f` may move out
fn long<R>(text: &[u8], f: impl FnOnce(u64) -> R) -> R {
    let n = text.len();
    let mut s = [malloc(n + 1), n as u64, n as u64, 0];
    put_str(s[0], text);
    let at = addr(s.as_mut_ptr());
    let r = f(at);
    if s[0] != at + 16 {
        free(s[0]);
    }
    r
}

fn borrowed(text: &[u8]) -> [u64; 4] {
    [addr(text.as_ptr()), text.len() as u64, 0, 0]
}

fn once<T: Copy>(cell: &Lock<Option<T>>, f: impl FnOnce() -> T) -> T {
    if let Some(v) = cell.with(|v| *v) {
        return v;
    }
    let v = f();
    cell.with(|c| *c = Some(v));
    v
}

fn vtable(class: &Sym) -> Vec<u64> {
    let start = class.get();
    let mut v = Vec::from([rd(start), rd(start + 8)]);
    loop {
        let f = rd::<u64>(start + 8 * v.len() as u64);
        if unsafe { guest_find(f) } == 0 {
            return v;
        }
        v.push(f);
    }
}

fn find(v: &[u64], f: &Sym) -> Option<usize> {
    let i = v.iter().skip(2).position(|&e| Some(e) == f.find())?;
    Some(i + 2)
}

fn derive(base: &Sym, ours: &[(&Sym, extern "C" fn(*mut Ctx))]) -> Option<Vec<u64>> {
    let mut v = vtable(base);
    for &(f, by) in ours {
        let slot = find(&v, f)?;
        v[slot] = guest_fn(by);
    }
    Some(v)
}

// Frames pass a child on to their content.
fn add(c: &mut Ctx, parent: u64, child: u64) -> Option<()> {
    let slot = find(&vtable(&AGUI_WIDGET), &ADD)? as u64 - 2;
    try_call(c, rd(rd::<u64>(parent) + 8 * slot), &[parent, child]).map(drop)
}

fn delete(c: &mut Ctx, widget: u64) -> Option<()> {
    try_call(c, rd(rd::<u64>(widget) + 8), &[widget]).map(drop)
}

// The chooser can outlive the dialog, so no widget pointer crosses threads.
#[repr(u32)]
enum Login {
    Closed,
    Account,
    Relay,
}

static CHOICE: Lock<(u32, Option<Relay>)> = Lock::new((0, None));

fn offer_login(dialog: Login) {
    let request = CHOICE.with(|(id, choice)| {
        *id = id.wrapping_add(1);
        *choice = None;
        *id
    });
    unsafe { ui_login_offer(dialog, request) };
}

#[unsafe(no_mangle)]
extern "C" fn ui_login_chosen(request: u32, address: *mut u8, name: *mut u8, password: *mut u8) {
    let fields = [addr(address), addr(name), addr(password)];
    if fields.contains(&0) {
        for p in fields {
            free(p);
        }
        return;
    }
    let [address, name, password] = fields.map(|p| {
        let text = cstr(p).to_vec();
        free(p);
        text
    });
    CHOICE.with(|(id, choice)| {
        if request == *id {
            *choice = Some(Relay {
                address,
                name,
                password,
            });
        }
    });
}

fn chosen_login() -> Option<Relay> {
    CHOICE.with(|(_, choice)| choice.take())
}

pub(crate) fn store_login(address: &[u8], name: &[u8], password: &[u8]) {
    let fields = [address, name, password];
    if name.is_empty() || password.is_empty() || fields.iter().any(|s| s.contains(&0)) {
        return;
    }
    let [address, name, password] = fields.map(|s| [s, b"\0"].concat());
    unsafe { ui_login_store(address.as_ptr(), name.as_ptr(), password.as_ptr()) };
}

#[unsafe(export_name = "wrap__ZN25InFactorioAccountLoginGui9enableGuiEv")]
extern "C" fn account_open(c: &mut Ctx, real: Real) {
    const EDIT: &str = "the factorio.com login";
    let state = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        has(EDIT, &[&LOGIN_GUI, &TEXT_FIELD, &BOX_TEXT, &BOX_SET_TEXT]).then_some(())?;
        let gui = try_call(c, LOGIN_GUI.get(), &[state])?;
        let [name, password] = LOGIN_FIELDS.map(|offset| gui + offset);
        let fields =
            is(name, &TEXT_FIELD) && is(password, &TEXT_FIELD) && rd::<u8>(password + SECRET) == 1;
        if holds(EDIT, "name and masked password fields", fields) {
            offer_login(Login::Account);
        }
        Some(())
    });
}

#[unsafe(export_name = "wrap__ZN25InFactorioAccountLoginGui7processEP10AppManager")]
extern "C" fn account_frame(c: &mut Ctx, real: Real) {
    let [state, app] = [c.x[0], c.x[1]];
    if let Some(login) = chosen_login().filter(|l| l.address.is_empty()) {
        let fill = try_call(c, LOGIN_GUI.get(), &[state]).and_then(|gui| {
            let [name, password] = LOGIN_FIELDS.map(|offset| gui + offset);
            let typed = text(c, name)?;
            if (typed.is_empty() || typed == login.name) && text(c, password)?.is_empty() {
                set_text(c, name, &login.name)?;
                set_text(c, password, &login.password)?;
            }
            Some(())
        });
        if fill.is_none() {
            return;
        }
        (c.x[0], c.x[1]) = (state, app);
    }
    real(c);
}

#[unsafe(export_name = "wrap__ZN23FactorioAccountLoginGuiD2Ev")]
extern "C" fn account_close(c: &mut Ctx, real: Real) {
    offer_login(Login::Closed);
    real(c);
}

fn text(c: &mut Ctx, field: u64) -> Option<Vec<u8>> {
    try_call(c, BOX_TEXT.get(), &[field]).map(|s| string(s).to_vec())
}

fn set_text(c: &mut Ctx, field: u64, text: &[u8]) -> Option<()> {
    try_call(c, BOX_SET_TEXT.get(), &[field, addr(&borrowed(text))]).map(drop)
}

fn describe(s: Status) -> String {
    match s {
        Status::Connecting => "connecting".into(),
        Status::Connected(ms) => format!("connected, {ms} ms"),
        Status::NeedsPassword => "needs a name and password".into(),
        Status::WrongPassword => "wrong name or password".into(),
        Status::Invalid => "not a ws:// or wss:// address".into(),
        Status::Blocked => "needs wss:// on an HTTPS page".into(),
        Status::Unreachable => "unreachable".into(),
    }
}

// resizeBackgroundImage measures the version label, Gui::add takes the top widget.
#[derive(Clone, Copy)]
struct Menus {
    version_at: u64,
    top_at: u64,
}

static MENUS: Lock<Option<Option<Menus>>> = Lock::new(None);
static APP: AtomicU64 = AtomicU64::new(0);

fn menus() -> Option<Menus> {
    once(&MENUS, || {
        const EDIT: &str = "the menus' relay status";
        let calls = [
            &RESIZE_BACKGROUND,
            &REQUIRED_WIDTH,
            &GUI,
            &GUI_ADD,
            &ADD,
            &AGUI_LABEL,
            &LOCATION,
            &SET_LOCATION,
            &CONTENT_SIZE,
            &MOVE_BEFORE,
            &LABEL,
            &LABEL_TEXT,
            &ON_CLICK,
        ];
        has(EDIT, &calls).then_some(())?;
        let found = (
            pointer(&RESIZE_BACKGROUND, &REQUIRED_WIDTH, 0),
            pointer(&GUI_ADD, &ADD, 0),
        );
        match found {
            (Some(version_at), Some(top_at)) => Some(Menus { version_at, top_at }),
            _ => {
                holds(EDIT, "the version label and agui::Gui's top widget", false);
                None
            }
        }
    })
}

fn version_label() -> Option<u64> {
    let app = match APP.load(Ordering::Relaxed) {
        0 => return None,
        app => app,
    };
    let label = rd::<u64>(app + menus()?.version_at);
    is(label, &AGUI_LABEL).then_some(label)
}

#[derive(Clone, Copy, PartialEq)]
enum StatusLine {
    Hidden,
    Shown {
        label: u64,
        status: Status,
        at: [i32; 2],
    },
    Unavailable,
}

static STATUS_LINE: Lock<StatusLine> = Lock::new(StatusLine::Hidden);
static FILES_READY: AtomicU32 = AtomicU32::new(0);
static PLAYING: AtomicBool = AtomicBool::new(false);
static ASKED: AtomicBool = AtomicBool::new(false);

#[unsafe(export_name = "wrap__ZN6InGame7processEP10AppManager")]
extern "C" fn in_game_frame(c: &mut Ctx, real: Real) {
    let app = c.x[1];
    let Some(result) = try_call(c, guest_fn(real), &[]) else {
        return;
    };
    const CALLS: [&Sym; 9] = [
        &CONFIRM,
        &POP_STATE,
        &CONTROLS,
        &CONTROL_LIST,
        &CONTROL_LIST_RELEASE,
        &CONTROL_SET,
        &CONTROL_SAME,
        &CONTROL_COLLISIONS,
        &TRANSLATIONS_DROP,
    ];
    if !ASKED.swap(true, Ordering::Relaxed)
        && has("InGame::process", &CALLS)
        && unsafe { ui_ask_controls() }
    {
        let text = match unsafe { ui_firefox() } {
            true => ASK_FIREFOX,
            false => ASK_CONTROLS,
        };
        let _ = confirm(c, app, text, &USE_WEB_CONTROLS, [0; 4]);
    }
    c.x[0] = result;
}

fn confirm(
    c: &mut Ctx,
    app: u64,
    text: &str,
    yes: &'static Handler,
    mut no: [u64; 4],
) -> Option<()> {
    let mut yes = handler(app, yes);
    try_call(
        c,
        CONFIRM.get(),
        &[
            app,
            addr(text.as_ptr()),
            text.len() as u64,
            addr(c"gui.confirm".as_ptr()),
            addr(yes.as_mut_ptr()),
            addr(no.as_mut_ptr()),
            0,
        ],
    )
    .map(drop)
}

#[unsafe(export_name = "wrap__ZN10AppManager7processEv")]
extern "C" fn app_frame(c: &mut Ctx, real: Real) {
    let [app, ret] = [c.x[0], c.x[30]];
    if APP.swap(app, Ordering::Relaxed) == 0 {
        unsafe { ui_watch_files(&FILES_READY) };
    }
    if let Some(result) = try_call(c, guest_fn(real), &[app]) {
        let version = version_label();
        let playing = version.is_none() && menus().is_some();
        if PLAYING.swap(playing, Ordering::Relaxed) != playing {
            unsafe { ui_playing(playing) };
        }
        let line = status_line(c, version, STATUS_LINE.with(|l| *l));
        // the frame's result, unless guest code left by exception
        if c.x[30] == ret {
            STATUS_LINE.with(|l| *l = line.unwrap_or(StatusLine::Unavailable));
            if files::process(c, app, version.is_some()).is_none() {
                return;
            }
            c.x[0] = result;
        }
    }
}

fn status_line(c: &mut Ctx, version: Option<u64>, line: StatusLine) -> Option<StatusLine> {
    let version = match (version, line) {
        (_, StatusLine::Unavailable) | (None, StatusLine::Hidden) => return Some(line),
        (None, StatusLine::Shown { label, .. }) => {
            return delete(c, label).map(|()| StatusLine::Hidden);
        }
        (Some(version), _) => version,
    };
    let top = rd::<u64>(rd::<u64>(GUI.get()) + menus()?.top_at);
    let label = match line {
        StatusLine::Shown { label, .. } => label,
        _ => {
            const EDIT: &str = "the menus' relay status";
            let style = style(c, EDIT, "main_menu_version_label", &LABELS)?;
            let label = short("", |s| try_call(c, LABEL.get(), &[s, style, 0]))?;
            // not deleted by its parent
            wr(label + 0x88, rd::<u32>(label + 0x88) & !0x200);
            try_call(c, GUI_ADD.get(), &[rd(GUI.get()), label])?;
            try_call(c, MOVE_BEFORE.get(), &[top, label, version])?;
            let mut click = handler(0, &OPEN_RELAY);
            try_call(
                c,
                ON_CLICK.get(),
                &[label, label + 8, addr(click.as_mut_ptr())],
            )?;
            label
        }
    };
    let status = net::relay_status();
    if !matches!(line, StatusLine::Shown { status: s, .. } if s == status) {
        let text = format!("Relay: {}", describe(status));
        try_call(
            c,
            LABEL_TEXT.get(),
            &[label, addr(&borrowed(text.as_bytes()))],
        )?;
    }
    let width = try_call(c, REQUIRED_WIDTH.get(), &[label])? as i32;
    let screen = try_call(c, CONTENT_SIZE.get(), &[top])? as i32;
    let [x, y] = rd::<[i32; 2]>(try_call(c, LOCATION.get(), &[version])?);
    let at = [screen - width - x, y];
    if !matches!(line, StatusLine::Shown { at: a, .. } if a == at) {
        let [x, y] = at.map(|v| v as u32 as u64);
        try_call(c, SET_LOCATION.get(), &[label, x, y])?;
    }
    Some(StatusLine::Shown { label, status, at })
}

imports! {
    // std::function's manager
    fn ui_function_manager(to: u64, from: u64, op: u32) -> u32 {
        match op {
            0 => wr(to, 0u64),
            1 => wr(to, from),
            2 => wr(to, rd::<[u64; 2]>(from)),
            _ => {}
        }
        0
    }

    fn ui_click[c](data: u64) {
        let handler = unsafe { *(rd::<u64>(data + 8) as usize as *const Handler) };
        let _ = handler(c, rd(data));
    }

}

fn open_repository(_: &mut Ctx, _: u64) -> Option<()> {
    open_url(REPOSITORY.as_ptr() as *mut c_void);
    Some(())
}

// A mod's javascript: link would run with the page's rights.
pub(crate) fn open_url(url: *mut c_void) -> bool {
    let link = cstr(addr(url));
    if ![&b"https://"[..], b"http://"]
        .iter()
        .any(|s| link.starts_with(s))
    {
        return false;
    }
    let opened = unsafe { ui_open(url.cast()) };
    if !opened {
        refused(b"Opening a page", "a new tab");
    }
    opened
}

pub(crate) fn report<T>(name: &[u8], r: Result<T, i32>) -> Option<T> {
    match r {
        Ok(v) => Some(v),
        Err(e) => {
            alert(name, strerror(e).map_or(&b"Unknown error"[..], cstr));
            None
        }
    }
}

fn refused(title: &[u8], what: &str) {
    let message =
        format!("The browser opens {what} only right after a click. Click the button again.");
    alert(title, message.as_bytes());
}

fn alert(title: &[u8], message: &[u8]) {
    if APP.load(Ordering::Relaxed) != 0 && has("Notice", &[&NOTICE, &POP_STATE]) {
        files::notice(title, message);
        return;
    }
    let [title, message] = [title, message].map(|s| [s, b"\0"].concat());
    let p = |s: &Vec<u8>| s.as_ptr() as *mut c_void;
    sdl::show_simple_message_box(0, p(&title), p(&message), null_mut());
}

#[unsafe(no_mangle)]
extern "C" fn ui_notice(title: *mut u8, message: *mut u8) {
    match title.is_null() || message.is_null() {
        true => alert(b"Opening files", b"Not enough memory."),
        false => alert(cstr(addr(title)), cstr(addr(message))),
    }
    free(addr(title));
    free(addr(message));
}
