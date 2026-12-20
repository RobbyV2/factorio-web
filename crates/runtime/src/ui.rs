// The game's own dialogs gain buttons beside Back: Install in the Mods GUI and in the dialog that syncs mods with a
// save or server uploads mod zips, Import and Export under a save list (Load game and the other LoadMapGui dialogs)
// add save zips and download the selected save. The Mods GUI also loses the mod portal's tabs. The main menu gains
// GitHub, which opens the project's repository as About's GitHub link does, and settings for game memory and the
// network relay. The relay status appears at the top right. The relay and factorio.com logins use the browser's
// password manager.

use crate::game::{
    LOCALISE, SET_VISIBLE, accesses, allocation, data_dir, deleted, has, holds, is, localised,
    mapped, member, pointer, string,
};
use crate::net::{self, Relay, Status};
use crate::sdl::{PENDING, answer};
use crate::string::strerror;
use crate::*;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, Ordering};

unsafe extern "C" {
    fn ui_watch_files(ready: *const AtomicU32);
    fn ui_memory_load() -> u32;
    fn ui_memory_ready();
    fn ui_memory_save(limit: u32) -> bool;
    fn ui_ask_controls() -> bool;
    fn ui_firefox() -> bool;
    fn ui_playing(playing: bool);
    fn ui_pick(pick: *const Pick, kind: *const c_char);
    fn ui_chunk(name: *const c_char, at: f64, buf: *mut u8, len: usize, ready: *const AtomicU32);
    fn ui_release(name: *const c_char);
    fn ui_download(path: *const c_char);
    fn ui_open(url: *const c_char) -> bool;
    fn ui_login_store(address: *const u8, name: *const u8, password: *const u8);
    fn ui_login_offer(dialog: Login, request: u32);
    fn guest_find(a: u64) -> u64;
}

const REPOSITORY: &CStr = c"https://github.com/RobbyV2/factorio-web";
const ASK_CONTROLS: &str = "Holding Ctrl while you walk up closes this tab (Ctrl+W). Use Alt instead of Ctrl for the game's shortcuts (Alt+click moves items), and Ctrl instead of Alt?";
const ASK_FIREFOX: &str = "Holding Ctrl while you walk up closes this tab (Ctrl+W), and Shift+right-click opens Firefox's menu. Use Alt instead of Ctrl for the game's shortcuts (Alt+click moves items), Ctrl instead of Alt, and Shift+middle-click instead of Shift+right-click?";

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
    RESTART = "_ZN10AppManager10restartAppEbSt6vectorINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEESaIS6_EEb",
    SAVE_PATH = "_ZNK10LoadMapGui17getMapPackagePathEv",
    PACKAGE_INFO = "_ZNK14PackageListGui14getPackageInfoEv",
    PACKAGE_LIST = "_ZTV14PackageListGui",
    PATH_DROP = "_ZNSt10filesystem7__cxx114pathD2Ev",
    REFRESH = "_ZN14PackageListGui16refreshKeepIndexEv",
    SELECT = "_ZN14PackageListGui19selectPackageByNameERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    FLOW = "_ZNK4agui5HFlowclEPKNS_19HorizontalFlowStyleE",
    FLOW_STYLE = "_ZTV15IntegratedStyleI32HorizontalFlowStyleSpecificationE",
    FLOW_AGUI_STYLE = "_ZN15IntegratedStyleI32HorizontalFlowStyleSpecificationE12getAguiStyleEv",
    LABEL = "_ZN4agui5labelEONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEPKNS_10LabelStyleENS_10SingleLineE",
    LABEL_STYLE = "_ZTV15IntegratedStyleI23LabelStyleSpecificationE",
    LABEL_AGUI_STYLE = "_ZN15IntegratedStyleI23LabelStyleSpecificationE12getAguiStyleEv",
    LABEL_ROOT_STYLE = "_ZTV19IntegratedRootStyleI23LabelStyleSpecificationE",
    LABEL_ROOT_AGUI_STYLE = "_ZN19IntegratedRootStyleI23LabelStyleSpecificationE12getAguiStyleEv",
    LABEL_TEXT = "_ZN4agui5Label7setTextERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    LABEL_OWN_STYLE = "_ZN4agui5Label8getStyleEv",
    LABEL_RESTYLE = "_ZN4agui10LabelStyle9setParentEPKNS_5StyleE",
    NEW = "_Znwm",
    MAKE_TEXT_FIELD = "_ZN15CustomTextField12createWidgetEv",
    TEXT_FIELD = "_ZTVN4agui9TextFieldE",
    TEXT_BOX = "_ZN4agui7TextBoxC2EPKNS_12TextBoxStyleE",
    TEXT_BOX_ROOT_STYLE = "_ZTV19IntegratedRootStyleI25TextBoxStyleSpecificationE",
    TEXT_BOX_ROOT_AGUI_STYLE = "_ZN19IntegratedRootStyleI25TextBoxStyleSpecificationE12getAguiStyleEv",
    SCROLL_BARS = "_ZN4agui7TextBox16updateScrollBarsEv",
    SCROLL_POLICY = "_ZN4agui7TextBox16setHScrollPolicyENS_12ScrollPolicyE",
    CARET = "_ZN4agui7TextBox20setCaretCharPositionERKNS_5PointEb",
    BOX_OWN_STYLE = "_ZN4agui7TextBox8getStyleEv",
    MIN_WIDTH = "_ZN4agui5Style15setMinimalWidthEi",
    MAX_WIDTH = "_ZN4agui5Style15setMaximalWidthEi",
    SCALED = "_ZN12GuiConstants9getScaledIiEET_S1_",
    BOX_TEXT = "_ZNK4agui7TextBox7getTextB5cxx11Ev",
    BOX_SET_TEXT = "_ZN4agui7TextBox7setTextERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
    AGUI_WIDGET = "_ZTVN4agui6WidgetE",
    AGUI_LABEL = "_ZTVN4agui5LabelE",
    LABEL_DEFAULT = "_ZN4agui5Label12defaultStyleE",
    SCROLL = "_ZNK4agui7VScrollclEPKNS_15ScrollPaneStyleE",
    SCROLL_STYLE = "_ZTV15IntegratedStyleI28ScrollPaneStyleSpecificationE",
    SCROLL_AGUI_STYLE = "_ZN15IntegratedStyleI28ScrollPaneStyleSpecificationE12getAguiStyleEv",
    FRAME = "_ZN4agui5frameEPKNS_10FrameStyleE",
    FRAME_STYLE = "_ZTV15IntegratedStyleI23FrameStyleSpecificationE",
    FRAME_AGUI_STYLE = "_ZN15IntegratedStyleI23FrameStyleSpecificationE12getAguiStyleEv",
    PUSHER = "_ZN4agui6WidgetlsERKNS_16HorizontalPusherE",
    DELETE = "_ZdlPvm",
    MAKE_SLIDER = "_ZN12CustomSlider12createWidgetEv",
    SLIDER = "_ZN4agui6SliderC2EPKNS_11SliderStyleE9NamedBoolINS_30ExternalMouseDragProcessingTagEE",
    SLIDER_STYLE = "_ZTV15IntegratedStyleI24SliderStyleSpecificationE",
    SLIDER_AGUI_STYLE = "_ZN15IntegratedStyleI24SliderStyleSpecificationE12getAguiStyleEv",
    SLIDER_RANGE = "_ZN4agui6Slider15setMinMaxValuesEdd",
    SLIDER_STEP = "_ZN4agui6Slider12setValueStepEd",
    SLIDER_DISCRETE = "_ZN4agui6Slider17setDiscreteSliderEb",
    SLIDER_SET = "_ZN4agui6Slider8setValueEdbb",
    SLIDER_GET = "_ZNK4agui6Slider8getValueEv",
    // The browser settings dialogs derive their classes from the Sound settings'.
    SETTINGS_MENU = "_ZTV15SettingsMenuGui",
    SETTINGS_MENU_GUI = "_ZN40AppManagerStateWithGuiManualConstructionI15SettingsMenuGuiE6getGuiEv",
    PUSH_STATE = "_ZN10AppManager9pushStateEP15AppManagerState",
    SETTINGS_GUI = "_ZTV11SettingsGui",
    SETTINGS_GUI_NEW = "_ZN11SettingsGuiC2EONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEN4agui6Window10HeightRuleE",
    SETTINGS_GUI_DROP = "_ZN11SettingsGuiD2Ev",
    CONTENT_FRAME = "_ZTV18FrameWithSubheader",
    SUBHEADER_FRAME = "_ZTVN4agui5FrameE",
    SOUND_GUI = "_ZTV16SoundSettingsGui",
    SOUND_GUI_DROP = "_ZN16SoundSettingsGuiD2Ev",
    SOUND_GUI_DELETE = "_ZN16SoundSettingsGuiD0Ev",
    SOUND_CONFIRM = "_ZN16SoundSettingsGui9onConfirmEv",
    SOUND_CHANGED = "_ZN16SoundSettingsGui18getChangedSettingsEv",
    SOUND_NON_DEFAULT = "_ZN16SoundSettingsGui21getNonDefaultSettingsEv",
    SOUND_STATE = "_ZTV18InSoundSettingsGui",
    SOUND_STATE_DROP = "_ZN40AppManagerStateWithGuiManualConstructionI16SoundSettingsGuiED2Ev",
    SOUND_STATE_DELETE = "_ZN18InSoundSettingsGuiD0Ev",
    SOUND_STATE_NAME = "_ZNK18InSoundSettingsGui7getNameEv",
    SOUND_PROCESS = "_ZN40AppManagerStateWithGuiManualConstructionI16SoundSettingsGuiE7processEP10AppManager",
    SOUND_ENABLE = "_ZN22AppManagerStateWithGuiI16SoundSettingsGuiE9enableGuiEv",
    SOUND_DISABLE = "_ZN40AppManagerStateWithGuiManualConstructionI16SoundSettingsGuiE10disableGuiEv",
    SOUND_GET_GUI = "_ZN40AppManagerStateWithGuiManualConstructionI16SoundSettingsGuiE6getGuiEv",
    // the menus' relay status
    RESIZE_BACKGROUND = "_ZN10AppManager21resizeBackgroundImageEv",
    REQUIRED_WIDTH = "_ZN4agui5Label16getRequiredWidthEv",
    GUI = "_ZN4agui3Gui8instanceE",
    GUI_ADD = "_ZN4agui3Gui3addEPNS_6WidgetE",
    LOCATION = "_ZNK4agui6Widget11getLocationEv",
    SET_LOCATION = "_ZN4agui6Widget11setLocationEii",
    CONTENT_SIZE = "_ZNK4agui6Widget14getContentSizeEv",
    MOVE_BEFORE = "_ZN4agui6Widget16moveWidgetBeforeEPS0_S1_",
    // the factorio.com login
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
    CONFIRM = "_ZN10AppManager7confirmERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEPKcSt8functionIFvvEESC_PKN4agui11ButtonStyleEbb",
}

// 2.1.25's offsets no small function shows, each checked before use: GlobalContext's GuiStyle, ModsGui's
// agui::TabbedPane of Manage, Explore and Updates, MenuGui's pointer to the agui::VerticalFlow of its buttons (Single
// player to About in the main menu, Graphics to Mod settings in the settings menu), and the parts of a SettingsGui the
// settings dialogs fill: the FrameWithSubheader of their content and its subheader Frame.
const GUI_STYLE_AT: u64 = 0x260;
const MODS_TABS: u64 = 0xd10;
const MENU_BUTTONS: u64 = 0xf80;
const SETTINGS_CONTENT: u64 = 0xb80;
const SETTINGS_SUBHEADER: u64 = 0x1240;
// agui::TextField's size, which the fields CustomTextField::createWidget sets on a new one come with (a size other
// than this one's means another layout), and its flag for drawing its text hidden.
const TEXT_FIELD_SIZE: u64 = 0xa70;
const SECRET: u64 = 0xa67;
// FactorioAccountLoginGui's agui::TextFields for the name and the password (the authentication code's follows).
const LOGIN_FIELDS: [u64; 2] = [0x1db0, 0x2820];
const RELAY_WIDTH: u64 = 250;
// A typed relay is tried once typing pauses this long, in ns.
const PAUSE: i64 = 400_000_000;
// The Sound settings' state: InSoundSettingsGui's deleting destructor frees this many bytes.
const STATE_SIZE: u64 = 24;
// Our derived state adds the panel identifier after the original fields.
const PANEL_SIZE: u64 = STATE_SIZE + 8;

// A click, confirm or focus handler, given the data its widget was registered with.
type Handler = fn(&mut Ctx, u64) -> Option<()>;

// A class of the game's styles: its vtable and getAguiStyle.
type StyleClass<'a> = (&'a Sym, &'a Sym);

static LABELS: [StyleClass; 2] = [
    (&LABEL_STYLE, &LABEL_AGUI_STYLE),
    (&LABEL_ROOT_STYLE, &LABEL_ROOT_AGUI_STYLE),
];

enum Caption {
    // a locale key
    Key(&'static str),
    // text of up to 15 bytes, which a std::string keeps in place
    Text(&'static str),
}

struct Button {
    caption: Caption,
    click: Handler,
    // the game functions `click` calls
    calls: &'static [&'static Sym],
}

static INSTALL: Button = Button {
    caption: Caption::Key("gui-mods.install"),
    click: install_mods,
    calls: &[&RESTART],
};
static IMPORT: Button = Button {
    caption: Caption::Key("gui-permissions.import"),
    click: import_saves,
    calls: &[&REFRESH, &SELECT],
};
static EXPORT: Button = Button {
    caption: Caption::Key("gui-permissions.export"),
    click: export_save,
    calls: &[&SAVE_PATH, &PATH_DROP],
};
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
static RELAY: Button = Button {
    caption: Caption::Text("Relay"),
    click: |_, _| open(Panel::Relay),
    calls: &[],
};
static MEMORY: Button = Button {
    caption: Caption::Text("Memory"),
    click: |_, _| open(Panel::Memory),
    calls: &[
        &MAKE_SLIDER,
        &SLIDER,
        &SLIDER_STYLE,
        &SLIDER_AGUI_STYLE,
        &SLIDER_RANGE,
        &SLIDER_STEP,
        &SLIDER_DISCRETE,
        &SLIDER_SET,
        &SLIDER_GET,
    ],
};

#[repr(u64)]
enum Panel {
    Relay,
    Memory,
}

static OPEN_PANEL: Lock<Option<Panel>> = Lock::new(None);

fn open(panel: Panel) -> Option<()> {
    OPEN_PANEL.with(|p| *p = Some(panel));
    Some(())
}

fn open_relay(c: &mut Ctx, _: u64) -> Option<()> {
    if RELAY_DIALOG.with(|d| d.is_some()) {
        return Some(());
    }
    match APP.load(Ordering::Relaxed) {
        0 => Some(()),
        app => open_settings(c, app, Panel::Relay),
    }
}

// The value of a control's config item and, behind it, its default. A ControlInputValue holds its kind, its key or
// button, the modifiers it takes and a std::string, empty and in place for keys and buttons, then a flag.
const VALUE: u64 = 0x98;
const DEFAULT: u64 = VALUE + size_of::<Binding>() as u64;
type Binding = [u64; 7];
// A ControlInput's config items for the keyboard and mouse: its binding and its alternative.
const BINDINGS: [u64; 2] = [0x18, 0x128];

// Changes the binding at `at` for the browser, which keeps Ctrl+W, T, N and Tab for itself: Ctrl and Alt swap, so no
// two controls meet. Function keys keep Ctrl, which browsers leave alone; with Alt they are the desktop's. Firefox's
// menu opens on Shift+right-click, whatever the page does, so the middle button swaps with the right one there.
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

// Whether the binding at `at` is still the default of the config item `item`, so the browser's may replace it.
fn is_default(c: &mut Ctx, item: u64, at: u64) -> Option<bool> {
    let empty = |v: u64| rd::<[u64; 2]>(v + 16) == [v + 32, 0];
    if !is(item, &CONTROL_ITEM) || !empty(item + DEFAULT) || !empty(at) {
        return Some(false);
    }
    try_call(c, CONTROL_SAME.get(), &[at, item + DEFAULT]).map(|same| same & 1 != 0)
}

// Fills the browser's bindings into the Controls dialog, as its reset button does the defaults: they apply on Confirm.
// The dialog's std::map from button to binding has nodes of the button, a second word, the config item and the binding.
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

// The question's Confirm: closes it, then does the same without the dialog. As the dialog's Confirm does, a flag holds
// the settings' list (0x90 in an item) back until its release reports all changes at once. The game saves all settings
// at each report, which takes up to a second in Firefox.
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

// The Mods GUI keeps the installed mods: the mod portal's tabs (Explore, Updates) go once it is built, and the update
// check it starts is gone (game.rs).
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

// Also the dialog for a server's mods, which this constructor builds before taking the server dialog's class.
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

// GitHub goes below About, with the menu's other buttons; Exit sits apart under them.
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

// The About window's last link is Forums, in the table its GitHub row joins.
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

// Appends buttons to a built dialog's left row, where Dialog<T>::addResultButtonLeft puts them (the widget it makes
// visible), in the style dialogs give their buttons.
fn add_buttons(c: &mut Ctx, edit: &str, gui: u64, buttons: &[&'static Button]) -> Option<()> {
    let row = member(&ADD_LEFT, &SET_VISIBLE, 0).map_or(0, |at| gui + at);
    add_to(c, edit, gui, row, "dialog_button", buttons)
}

// Appends buttons in the style of that name to `flow`, a row or column of the built GUI `gui`, which receives their
// clicks. None when guest code left by exception or the game lacks what the edit expects.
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

// The agui style of the game's style `name`, which has one of these classes. None when guest code left by exception
// or the game lacks it.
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

// A std::function<void()> calling `h` with `data`: the two in place, then manager and invoker.
fn handler(data: u64, h: &'static Handler) -> [u64; 4] {
    [
        data,
        addr(h),
        guest_fn(ui_function_manager),
        guest_fn(ui_click),
    ]
}

// Runs `f` on `text` of up to 15 bytes as a std::string in place (pointer, length, the text), which `f` may move out.
fn short<R>(text: &str, f: impl FnOnce(u64) -> R) -> R {
    let mut s = [0u64; 4];
    let at = addr(s.as_mut_ptr());
    wr(at, [at + 16, text.len() as u64]);
    put_str(at + 16, text.as_bytes());
    f(at)
}

// The same for longer text, on the heap (pointer, length, capacity).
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

// `text` as a const std::string& to a function that only reads its pointer and length.
fn borrowed(text: &[u8]) -> [u64; 4] {
    [addr(text.as_ptr()), text.len() as u64, 0, 0]
}

// Changing relays ends the game's connections, so only the main menu gets the Relay button.
#[unsafe(export_name = "wrap__ZN14InSettingsMenu9enableGuiEv")]
extern "C" fn settings_menu(c: &mut Ctx, real: Real) {
    const EDIT: &str = "the settings menu";
    let state = c.x[0];
    let _ = try_call(c, guest_fn(real), &[]).and_then(|_| {
        settings_classes()?;
        let buttons: &[&Button] = if version_label().is_some() {
            &[&MEMORY, &RELAY]
        } else {
            &[&MEMORY]
        };
        has(EDIT, &[&SETTINGS_MENU_GUI]).then_some(())?;
        let gui = try_call(c, SETTINGS_MENU_GUI.get(), &[state])?;
        holds(EDIT, "SettingsMenuGui", is(gui, &SETTINGS_MENU)).then_some(())?;
        add_to(c, EDIT, gui, rd(gui + MENU_BUTTONS), "menu_button", buttons)
    });
}

// As with other settings, open a clicked panel on the menu's next frame.
#[unsafe(export_name = "wrap__ZN14InSettingsMenu7processEP10AppManager")]
extern "C" fn settings_menu_frame(c: &mut Ctx, real: Real) {
    let [state, app] = [c.x[0], c.x[1]];
    let _ = match OPEN_PANEL.with(Option::take) {
        Some(panel) => open_settings(c, app, panel),
        None => try_call(c, guest_fn(real), &[state, app]).map(drop),
    };
}

// Browser settings use the Sound settings' vtables, GUI allocation size and state's GUI field.
#[derive(Clone, Copy)]
struct SettingsClasses {
    state: u64,
    gui: u64,
    size: u64,
    gui_at: u64,
}

static SETTINGS_CLASSES: Lock<Option<Option<SettingsClasses>>> = Lock::new(None);

// Built at first use; None after one line on stderr when the game lacks what they take.
fn settings_classes() -> Option<SettingsClasses> {
    once(&SETTINGS_CLASSES, derive_settings_classes)
}

// The value `cell` keeps, made by `f` at first use.
fn once<T: Copy>(cell: &Lock<Option<T>>, f: impl FnOnce() -> T) -> T {
    if let Some(v) = cell.with(|v| *v) {
        return v;
    }
    let v = f();
    cell.with(|c| *c = Some(v));
    v
}

fn derive_settings_classes() -> Option<SettingsClasses> {
    const EDIT: &str = "the browser settings";
    let calls = [
        &SETTINGS_GUI,
        &SOUND_GUI,
        &SOUND_STATE,
        &SETTINGS_GUI_NEW,
        &SETTINGS_GUI_DROP,
        &SET_VISIBLE,
        &PUSH_STATE,
        &SOUND_ENABLE,
        &SOUND_GET_GUI,
        &DELETE,
        &NEW,
        &SCROLL,
        &FRAME,
        &PUSHER,
        &FLOW,
        &LABEL,
        &LABEL_DEFAULT,
        &LABEL_TEXT,
        &LABEL_OWN_STYLE,
        &LABEL_RESTYLE,
        &TEXT_BOX,
        &SCROLL_BARS,
        &SCROLL_POLICY,
        &CARET,
        &BOX_OWN_STYLE,
        &SCALED,
        &MIN_WIDTH,
        &MAX_WIDTH,
        &BOX_TEXT,
        &BOX_SET_TEXT,
        &AGUI_WIDGET,
        &ADD,
        &SUBHEADER_FRAME,
        &CONTENT_FRAME,
    ];
    has(EDIT, &calls).then_some(())?;
    let text_field = allocation(&MAKE_TEXT_FIELD, &TEXT_BOX) == Some(TEXT_FIELD_SIZE)
        && TEXT_FIELD.find().is_some();
    holds(EDIT, "agui::TextField of 2.1.25", text_field).then_some(())?;
    let size = allocation(&SOUND_ENABLE, &SETTINGS_GUI_NEW);
    // ldr x0, [x0, #imm]
    let gui_at = accesses(&SOUND_GET_GUI, 0xffc0_03ff, 0xf940_0000)
        .first()
        .copied()
        .filter(|&at| at + 8 <= STATE_SIZE);
    let state = derive(
        &SOUND_STATE,
        &[
            (&SOUND_STATE_DROP, ui_settings_state_drop),
            (&SOUND_STATE_DELETE, ui_settings_state_delete),
            (&SOUND_STATE_NAME, ui_settings_state_name),
            (&SOUND_PROCESS, ui_settings_state_frame),
            (&SOUND_ENABLE, ui_settings_state_enable),
            (&SOUND_DISABLE, ui_settings_state_disable),
        ],
    );
    let mut gui = derive(
        &SOUND_GUI,
        &[
            (&SOUND_GUI_DROP, ui_settings_gui_drop),
            (&SOUND_GUI_DELETE, ui_settings_gui_delete),
            (&SOUND_CONFIRM, ui_settings_gui_confirm),
            (&SOUND_CHANGED, ui_settings_gui_unchanged),
            (&SOUND_NON_DEFAULT, ui_settings_gui_unchanged),
        ],
    );
    // what SoundSettingsGui leaves to SettingsGui stays SettingsGui's, its type info too
    let base = vtable(&SETTINGS_GUI);
    let derived = gui.as_mut().is_some_and(|gui| {
        let same = |(i, (g, b)): (usize, (&u64, &u64))| i < 2 || g == b || is_guest_fn(*g);
        let ok = gui.len() == base.len() && gui.iter().zip(&base).enumerate().all(same);
        gui[..2].copy_from_slice(&base[..2]);
        ok
    });
    let point = |v: Vec<u64>| addr(&Vec::leak(v)[2]);
    match (state, gui, size, gui_at) {
        (Some(state), Some(gui), Some(size), Some(gui_at)) if derived => Some(SettingsClasses {
            state: point(state),
            gui: point(gui),
            size,
            gui_at,
        }),
        _ => {
            holds(EDIT, "the Sound settings' classes of 2.1.25", false);
            None
        }
    }
}

// A class's vtable from its offset to top and type info on, up to the first entry that is not a function.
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

// Where a vtable as `vtable` reads it holds `f`.
fn find(v: &[u64], f: &Sym) -> Option<usize> {
    let i = v.iter().skip(2).position(|&e| Some(e) == f.find())?;
    Some(i + 2)
}

// The vtable of a runtime class derived from `base`: `base`'s with each function `ours` names replaced, or None when
// `base`'s lacks one of them.
fn derive(base: &Sym, ours: &[(&Sym, extern "C" fn(*mut Ctx))]) -> Option<Vec<u64>> {
    let mut v = vtable(base);
    for &(f, by) in ours {
        let slot = find(&v, f)?;
        v[slot] = guest_fn(by);
    }
    Some(v)
}

// Adds `child` to `parent` through agui::Widget's virtual add, as the game does: frames pass it on to their content.
fn add(c: &mut Ctx, parent: u64, child: u64) -> Option<()> {
    let slot = find(&vtable(&AGUI_WIDGET), &ADD)? as u64 - 2;
    try_call(c, rd(rd::<u64>(parent) + 8 * slot), &[parent, child]).map(drop)
}

// Deletes a widget, as the game deletes the ones it made, through its virtual deleting destructor.
fn delete(c: &mut Ctx, widget: u64) -> Option<()> {
    try_call(c, rd(rd::<u64>(widget) + 8), &[widget]).map(drop)
}

fn open_settings(c: &mut Ctx, app: u64, panel: Panel) -> Option<()> {
    let classes = settings_classes()?;
    let state = try_call(c, NEW.get(), &[PANEL_SIZE])?;
    wr(state, [classes.state, 0, 0, panel as u64]);
    try_call(c, PUSH_STATE.get(), &[app, state]).map(drop)
}

// The account chooser can outlive the dialog. Only its request number crosses threads, never a widget pointer.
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

// The open relay settings: their fields (address, name, password), status and scope labels, label styles,
// the relay the fields hold, when it is to be tried and what the labels show.
struct RelayDialog {
    fields: [u64; 3],
    status: u64,
    scope: u64,
    styles: [u64; 3],
    typed: Relay,
    due: Option<i64>,
    shown: Option<(Status, Vec<u8>)>,
}

static RELAY_DIALOG: Lock<Option<RelayDialog>> = Lock::new(None);

// The last slider position removes the user cap. The module's own limit still applies.
const UNLIMITED: u32 = if cfg!(target_pointer_width = "64") {
    16384
} else {
    4096
};
const MIN_LIMIT: u32 = 2048;
const STEP: u32 = 256;
static MEMORY_LIMIT: AtomicU32 = AtomicU32::new(0);
static REQUESTED_LIMIT: AtomicU32 = AtomicU32::new(0);

#[unsafe(no_mangle)]
extern "C" fn ui_memory_limit() -> u32 {
    MEMORY_LIMIT.load(Ordering::Relaxed)
}

pub(crate) fn load_memory_limit() -> u32 {
    let limit = unsafe { ui_memory_load() };
    if (MIN_LIMIT..UNLIMITED).contains(&limit) && limit.is_multiple_of(STEP) {
        REQUESTED_LIMIT.store(limit, Ordering::Relaxed);
        MEMORY_LIMIT.store(limit, Ordering::Relaxed);
    }
    ui_memory_limit()
}

fn allocated_mib() -> u32 {
    (memory_pages() as u32).div_ceil(16)
}

struct MemoryDialog {
    slider: u64,
    value: u64,
    allocated: u64,
    style: u64,
    shown: (u32, u32),
}

static MEMORY_DIALOG: Lock<Option<MemoryDialog>> = Lock::new(None);

impl MemoryDialog {
    fn new(c: &mut Ctx, plain: u64) -> Option<Self> {
        let class = (&SLIDER_STYLE, &SLIDER_AGUI_STYLE);
        let style = style(c, "Memory", "other_settings_slider", &[class])?;
        let size = allocation(&MAKE_SLIDER, &SLIDER)?;
        let slider = try_call(c, NEW.get(), &[size])?;
        try_call(c, SLIDER.get(), &[slider, style, 0])?;
        wr(slider + 0x88, rd::<u32>(slider + 0x88) | 0x200);
        f64::from(STEP).put(c);
        try_call(c, SLIDER_STEP.get(), &[slider])?;
        f64::from(MIN_LIMIT).put(c);
        c.v[1] = f64::from(UNLIMITED).to_bits().into();
        try_call(c, SLIDER_RANGE.get(), &[slider])?;
        try_call(c, SLIDER_DISCRETE.get(), &[slider, 1])?;
        let initial = match REQUESTED_LIMIT.load(Ordering::Relaxed) {
            0 => UNLIMITED,
            mib => mib,
        };
        f64::from(initial).put(c);
        try_call(c, SLIDER_SET.get(), &[slider, 0, 1])?;
        let mut label = || short("", |s| try_call(c, LABEL.get(), &[s, plain, 0]));
        let mut d = Self {
            slider,
            value: label()?,
            allocated: label()?,
            style: plain,
            shown: (0, 0),
        };
        d.update(c)?;
        Some(d)
    }

    fn selected(c: &mut Ctx, slider: u64) -> Option<u32> {
        try_call(c, SLIDER_GET.get(), &[slider])?;
        match f64::from_bits(c.v[0] as u64) as u32 {
            UNLIMITED => Some(0),
            n if (MIN_LIMIT..UNLIMITED).contains(&n) && n.is_multiple_of(STEP) => Some(n),
            _ => None,
        }
    }

    fn update(&mut self, c: &mut Ctx) -> Option<()> {
        let limit = Self::selected(c, self.slider)?;
        let used = allocated_mib();
        if self.shown != (limit, used) {
            let caption = match limit {
                0 => String::from("Unlimited"),
                n if n < used => format!("{n} MiB after restart"),
                n => format!("{n} MiB"),
            };
            set_label(c, self.value, caption.as_bytes(), self.style)?;
            set_label(
                c,
                self.allocated,
                format!("{used} MiB").as_bytes(),
                self.style,
            )?;
            self.shown = (limit, used);
        }
        Some(())
    }
}

fn memory_dialog_frame(c: &mut Ctx) -> Option<()> {
    let Some(mut d) = MEMORY_DIALOG.with(Option::take) else {
        return Some(());
    };
    let result = d.update(c);
    MEMORY_DIALOG.with(|s| *s = Some(d));
    result
}

fn confirm_memory_settings(c: &mut Ctx, slider: u64) -> Option<()> {
    let limit = MemoryDialog::selected(c, slider)?;
    if !unsafe { ui_memory_save(limit) } {
        alert(b"Memory limit", b"Could not save the memory limit.");
        return Some(());
    }
    REQUESTED_LIMIT.store(limit, Ordering::Relaxed);
    // WebAssembly.Memory grows but cannot shrink. Leave a running game intact.
    if limit == 0 || limit >= allocated_mib() {
        MEMORY_LIMIT.store(limit, Ordering::Relaxed);
    }
    Some(())
}

// Laid out as the Other settings lay out theirs: rows of a caption, a pusher and a widget in bordered frames. The
// subheader stays hidden: its only widget in the game's settings is the reset button, which here would never be
// enabled (getNonDefaultSettings names no widget).
fn build_settings(c: &mut Ctx, state: u64) -> Option<()> {
    const EDIT: &str = "the browser settings";
    let classes = settings_classes()?;
    let gui = try_call(c, NEW.get(), &[classes.size])?;
    let memory = rd::<u64>(state + STATE_SIZE) == Panel::Memory as u64;
    short(
        if memory {
            "Memory settings"
        } else {
            "Relay settings"
        },
        |s| try_call(c, SETTINGS_GUI_NEW.get(), &[gui, s, 0]),
    )?;
    wr(gui, classes.gui);
    wr(state + classes.gui_at, gui);
    let parts = is(gui + SETTINGS_CONTENT, &CONTENT_FRAME)
        && is(gui + SETTINGS_SUBHEADER, &SUBHEADER_FRAME);
    holds(EDIT, "SettingsGui of 2.1.25", parts).then_some(())?;
    let styles =
        ["label", "bold_green_label", "bold_red_label"].map(|name| style(c, EDIT, name, &LABELS));
    let styles = [styles[0]?, styles[1]?, styles[2]?];
    let parts: [(&str, StyleClass); 4] = [
        (
            "scroll_pane_under_subheader",
            (&SCROLL_STYLE, &SCROLL_AGUI_STYLE),
        ),
        ("bordered_frame", (&FRAME_STYLE, &FRAME_AGUI_STYLE)),
        (
            "player_input_horizontal_flow",
            (&FLOW_STYLE, &FLOW_AGUI_STYLE),
        ),
        ("textbox", (&TEXT_BOX_ROOT_STYLE, &TEXT_BOX_ROOT_AGUI_STYLE)),
    ];
    let [scroll, frame, flow, textbox] = parts.map(|(name, class)| style(c, EDIT, name, &[class]));
    let [scroll, frame, flow, textbox] = [scroll?, frame?, flow?, textbox?];
    try_call(c, SET_VISIBLE.get(), &[gui + SETTINGS_SUBHEADER, 0])?;
    let row = |c: &mut Ctx, frame: u64, caption: &str, widget: u64| {
        let row = try_call(c, FLOW.get(), &[flow])?;
        let caption = short(caption, |s| {
            try_call(c, LABEL.get(), &[s, LABEL_DEFAULT.get(), 0])
        })?;
        add(c, row, caption)?;
        try_call(c, PUSHER.get(), &[row, row])?;
        add(c, row, widget)?;
        add(c, frame, row).map(|()| row)
    };
    let content = try_call(c, SCROLL.get(), &[scroll])?;
    let login = try_call(c, FRAME.get(), &[frame])?;
    if memory {
        let dialog = MemoryDialog::new(c, styles[0])?;
        let r = row(c, login, "Memory limit", dialog.slider)?;
        add(c, r, dialog.value)?;
        row(c, login, "Allocated", dialog.allocated)?;
        add(c, content, login)?;
        add(c, gui + SETTINGS_CONTENT, content)?;
        MEMORY_DIALOG.with(|d| *d = Some(dialog));
        return Some(());
    }
    let relay = net::relay();
    let mut fields = [0; 3];
    let texts = [&relay.address, &relay.name, &relay.password];
    for (i, caption) in ["Address", "User name", "Password"].into_iter().enumerate() {
        fields[i] = text_field(c, textbox, texts[i], i == 2)?;
        row(c, login, caption, fields[i])?;
    }
    let check = try_call(c, FRAME.get(), &[frame])?;
    let [status, scope] =
        [0; 2].map(|_| short("", |s| try_call(c, LABEL.get(), &[s, styles[0], 0])));
    let [status, scope] = [status?, scope?];
    row(c, check, "Status", status)?;
    row(c, check, "Scope", scope)?;
    for part in [login, check] {
        add(c, content, part)?;
    }
    add(c, gui + SETTINGS_CONTENT, content)?;
    if relay.name.is_empty() && relay.password.is_empty() {
        offer_login(Login::Relay);
    }
    let dialog = RelayDialog {
        fields,
        status,
        scope,
        styles,
        typed: relay,
        due: Some(net::now()),
        shown: None,
    };
    RELAY_DIALOG.with(|d| *d = Some(dialog));
    Some(())
}

// An agui::TextField made as CustomTextField::createWidget makes one, in the text box style `style`, RELAY_WIDTH wide,
// holding `text`, with `secret` drawn hidden as LuaGuiElement's is_password draws it.
fn text_field(c: &mut Ctx, style: u64, text: &[u8], secret: bool) -> Option<u64> {
    let field = try_call(c, NEW.get(), &[TEXT_FIELD_SIZE])?;
    try_call(c, TEXT_BOX.get(), &[field, style])?;
    wr(field, TEXT_FIELD.get() + 16);
    wr(field + 0xa64, [0u8; 5]);
    wr(field + SECRET, u8::from(secret));
    wr(field + 0x19f, 0u8);
    try_call(c, SCROLL_BARS.get(), &[field])?;
    try_call(c, SCROLL_POLICY.get(), &[field, 4])?;
    let start = [0u32; 2];
    try_call(c, CARET.get(), &[field, addr(&start), 0])?;
    wr(field + 0x8f0, 1u8);
    // as agui's own constructors mark a widget its parent deletes
    wr(field + 0x88, rd::<u32>(field + 0x88) | 0x200);
    let own = try_call(c, BOX_OWN_STYLE.get(), &[field])?;
    let width = try_call(c, SCALED.get(), &[RELAY_WIDTH])?;
    for set in [&MIN_WIDTH, &MAX_WIDTH] {
        try_call(c, set.get(), &[own, width])?;
    }
    set_text(c, field, text).map(|()| field)
}

fn text(c: &mut Ctx, field: u64) -> Option<Vec<u8>> {
    try_call(c, BOX_TEXT.get(), &[field]).map(|s| string(s).to_vec())
}

fn set_text(c: &mut Ctx, field: u64, text: &[u8]) -> Option<()> {
    try_call(c, BOX_SET_TEXT.get(), &[field, addr(&borrowed(text))]).map(drop)
}

// A password never follows an address edit to the new relay, even if Confirm comes before the next frame.
fn typed_relay(c: &mut Ctx, fields: &[u64; 3], previous: &[u8]) -> Option<Relay> {
    let address = text(c, fields[0])?.trim_ascii().to_vec();
    let mut password = text(c, fields[2])?;
    if address != previous && !password.is_empty() {
        set_text(c, fields[2], b"")?;
        password.clear();
    }
    Some(Relay {
        address,
        name: text(c, fields[1])?.trim_ascii().to_vec(),
        password,
    })
}

// Each frame of the relay settings: a relay typed is tried once typing pauses, and the labels show how that went and
// what the relay says it reaches.
fn relay_dialog_frame(c: &mut Ctx) -> Option<()> {
    let mut d = match RELAY_DIALOG.with(|d| d.take()) {
        Some(d) => d,
        None => return Some(()),
    };
    let r = show_check(c, &mut d);
    RELAY_DIALOG.with(|s| *s = Some(d));
    r
}

fn show_check(c: &mut Ctx, d: &mut RelayDialog) -> Option<()> {
    let mut typed = typed_relay(c, &d.fields, &d.typed.address)?;
    if let Some(login) = chosen_login().filter(|l| !l.address.is_empty() && typed == net::relay()) {
        let texts = [&login.address, &login.name, &login.password];
        for (&f, text) in d.fields.iter().zip(texts) {
            set_text(c, f, text)?;
        }
        typed = login;
    }
    if typed != d.typed {
        (d.typed, d.due) = (typed, Some(net::now() + PAUSE));
    }
    if d.due.is_some_and(|due| due <= net::now()) {
        net::check(d.typed.clone());
        d.due = None;
    }
    let now = match d.due {
        Some(_) => (Status::Connecting, Vec::new()),
        None => net::check_status(),
    };
    if d.shown.as_ref() == Some(&now) {
        return Some(());
    }
    let [plain, green, red] = d.styles;
    let style = match now.0 {
        Status::Connecting => plain,
        Status::Connected(_) => green,
        _ => red,
    };
    let mut text = describe(now.0).into_bytes();
    text[0].make_ascii_uppercase();
    set_label(c, d.status, &text, style)?;
    set_label(c, d.scope, &now.1, plain)?;
    d.shown = Some(now);
    Some(())
}

fn set_label(c: &mut Ctx, label: u64, text: &[u8], style: u64) -> Option<()> {
    try_call(c, LABEL_TEXT.get(), &[label, addr(&borrowed(text))])?;
    let own = try_call(c, LABEL_OWN_STYLE.get(), &[label])?;
    try_call(c, LABEL_RESTYLE.get(), &[own, style]).map(drop)
}

// Confirm keeps the relay the fields hold. The page asks the player about one on another host.
fn confirm_relay_settings(c: &mut Ctx) -> Option<()> {
    let (fields, address) =
        RELAY_DIALOG.with(|d| d.as_ref().map(|d| (d.fields, d.typed.address.clone())))?;
    let relay = typed_relay(c, &fields, &address)?;
    if relay != net::relay() {
        net::set_relay(relay);
    }
    Some(())
}

// A session's status in words, after "Relay: " in the menus and capitalized in the relay settings.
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

fn close_settings(c: &mut Ctx, state: u64) -> Option<()> {
    MEMORY_DIALOG.with(|d| *d = None);
    if RELAY_DIALOG.with(|d| d.take()).is_some() {
        offer_login(Login::Closed);
    }
    let at = state + settings_classes()?.gui_at;
    let gui = rd::<u64>(at);
    wr(at, 0u64);
    match gui {
        0 => Some(()),
        gui => delete(c, gui),
    }
}

// The state as the Sound settings' destructor ends it, once its GUI is gone.
fn drop_settings_state(c: &mut Ctx, state: u64) -> Option<u64> {
    close_settings(c, state)?;
    try_call(c, SOUND_STATE_DROP.get(), &[state])
}

fn drop_settings_gui(c: &mut Ctx, gui: u64) -> Option<u64> {
    try_call(c, SETTINGS_GUI_DROP.get(), &[gui])
}

imports! {
    fn ui_settings_state_enable[c](state: u64) {
        let _ = build_settings(c, state);
    }

    fn ui_settings_state_disable[c](state: u64) {
        let _ = close_settings(c, state);
    }

    fn ui_settings_state_drop[c](state: u64) {
        let _ = drop_settings_state(c, state);
    }

    fn ui_settings_state_delete[c](state: u64) {
        let _ = drop_settings_state(c, state).and_then(|_| try_call(c, DELETE.get(), &[state, PANEL_SIZE]));
    }

    fn ui_settings_state_name(state: u64) -> u64 {
        let name = match rd::<u64>(state + STATE_SIZE) {
            0 => c"InRelaySettingsGui",
            _ => c"InMemorySettingsGui",
        };
        addr(name.as_ptr())
    }

    // The Sound settings' frame ends the state once the dialog has a result.
    fn ui_settings_state_frame[c](state: u64, app: u64) {
        let update = match rd::<u64>(state + STATE_SIZE) {
            0 => relay_dialog_frame(c),
            _ => memory_dialog_frame(c),
        };
        if update.is_some() {
            let _ = try_call(c, SOUND_PROCESS.get(), &[state, app]);
        }
    }

    fn ui_settings_gui_drop[c](gui: u64) {
        let _ = drop_settings_gui(c, gui);
    }

    fn ui_settings_gui_delete[c](gui: u64) {
        let size = settings_classes().map_or(0, |k| k.size);
        let _ = drop_settings_gui(c, gui).and_then(|_| try_call(c, DELETE.get(), &[gui, size]));
    }

    fn ui_settings_gui_confirm[c](_gui: u64) {
        match MEMORY_DIALOG.with(|d| d.as_ref().map(|d| d.slider)) {
            Some(slider) => { let _ = confirm_memory_settings(c, slider); }
            None => { let _ = confirm_relay_settings(c); }
        }
    }

    // getChangedSettings and getNonDefaultSettings: an empty std::vector, so Back asks nothing.
    fn ui_settings_gui_unchanged[c](_gui: u64) {
        wr(c.x[8], [0u64; 3]);
    }
}

// What the menus' status line takes from the game's code: AppManager's field for the version label at the top left of
// the menus (resizeBackgroundImage measures it) and agui::Gui's for its top widget (Gui::add adds to it). None after
// one line on stderr when the game lacks them.
#[derive(Clone, Copy)]
struct Menus {
    version_at: u64,
    top_at: u64,
}

static MENUS: Lock<Option<Option<Menus>>> = Lock::new(None);
// The AppManager, which runs every frame.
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

// The version label, which the game removes with the menus' background when a game starts.
fn version_label() -> Option<u64> {
    let app = match APP.load(Ordering::Relaxed) {
        0 => return None,
        app => app,
    };
    let label = rd::<u64>(app + menus()?.version_at);
    is(label, &AGUI_LABEL).then_some(label)
}

// The relay's status at the top right of the menus, level with the game's version at the top left and in its style:
// hidden in a game, shown with the label, its text and place, or unavailable after one line on stderr.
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
        let [mut confirm, mut cancel] = [handler(app, &USE_WEB_CONTROLS), [0; 4]];
        let key = c"gui.confirm";
        let _ = try_call(
            c,
            CONFIRM.get(),
            &[
                app,
                addr(text.as_ptr()),
                text.len() as u64,
                addr(key.as_ptr()),
                addr(confirm.as_mut_ptr()),
                addr(cancel.as_mut_ptr()),
                0,
            ],
        );
    }
    c.x[0] = result;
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
        // the frame's ProcessResult, unless guest code the line called left by exception
        if c.x[30] == ret {
            STATUS_LINE.with(|l| *l = line.unwrap_or(StatusLine::Unavailable));
            if version.is_some()
                && FILES_READY.swap(0, Ordering::Acquire) != 0
                && import_files(c, c"").is_none()
            {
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
            // the runtime deletes it with the version label, behind which it sits under the menus' dialogs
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
    // std::function's manager for the click handlers: (destination, source, operation) with operations type_info,
    // functor address, clone and destroy. The handlers live in place and own nothing.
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

fn install_mods(c: &mut Ctx, _: u64) -> Option<()> {
    import_files(c, c"mod")
}

fn import_saves(c: &mut Ctx, _: u64) -> Option<()> {
    import_files(c, c"save")
}

static IMPORTED: Lock<Option<Vec<u8>>> = Lock::new(None);

// A picker takes one kind. Drops and file launches (empty kind) can have both.
fn import_files(c: &mut Ctx, kind: &CStr) -> Option<()> {
    let mut installed = false;
    let mut save = None;
    for f in pick(kind) {
        if f.is_mod != 0 {
            if has("Installing mods", &[&RESTART]) {
                installed |= report(f.name(), store(b"mods", &f, false)).is_some();
            }
        } else {
            save = report(f.name(), store(b"saves", &f, true)).or(save);
        }
    }
    if let Some(name) = save {
        if kind.is_empty() {
            alert(b"Imported into Load game", &name);
        }
        IMPORTED.with(|s| *s = Some(name));
    }
    // ModsGui::onConfirm's restart after a change: false, an empty argument list as begin and end, true.
    match installed {
        false => Some(()),
        true => try_call(c, RESTART.get(), &[0, 0, 0, 1]).map(drop),
    }
}

// Refresh the current or next load dialog without keeping pointers to a dialog the player may have closed.
#[unsafe(export_name = "wrap__ZN10LoadMapGui5logicEd")]
extern "C" fn load_map_frame(c: &mut Ctx, real: Real) {
    let gui = c.x[0];
    if try_call(c, guest_fn(real), &[]).is_some()
        && let Some(name) = IMPORTED.with(Option::take)
        && has("LoadMapGui's Import", &[&REFRESH, &SELECT])
    {
        let _ = select_save(c, gui, &name);
    }
}

fn select_save(c: &mut Ctx, gui: u64, name: &[u8]) -> Option<()> {
    // the save list whose selection getMapPackagePath reads, refreshed by hand (inotify is ENOSYS)
    let list = member(&SAVE_PATH, &PACKAGE_INFO, 1).map_or(0, |at| gui + at);
    let found = is(list, &PACKAGE_LIST);
    if !holds("LoadMapGui's Import", "its save list", found) {
        return Some(());
    }
    try_call(c, REFRESH.get(), &[list])?;
    // a const std::string& the list only reads: the save's name without .zip
    let stem = name.strip_suffix(b".zip").unwrap_or(name);
    try_call(c, SELECT.get(), &[list, addr(&borrowed(stem))]).map(drop)
}

fn export_save(c: &mut Ctx, gui: u64) -> Option<()> {
    // std::filesystem::path: its std::string, then its components
    let mut path = [0u64; 5];
    let at = addr(path.as_mut_ptr());
    try_call(c, SAVE_PATH.get(), &[at, gui])?;
    // empty without a selected save
    if path[1] != 0 {
        let file = unsafe { fs::sys::realpath(path[0] as usize as *const c_char, null_mut()) };
        if file.is_null() {
            report::<()>(cstr(path[0]), Err(fs::errno()));
        } else {
            unsafe { ui_download(file) };
            free(addr(file));
        }
    }
    try_call(c, PATH_DROP.get(), &[at]).map(drop)
}

fn open_repository(_: &mut Ctx, _: u64) -> Option<()> {
    open_url(REPOSITORY.as_ptr() as *mut c_void);
    Some(())
}

// SDL's own runs on the game's thread, which has no window. Mods supply links too, and a javascript: one would run
// with the page's rights.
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

// The address of the allocated filename identifies a File on the main thread, even for duplicate names.
#[repr(C)]
struct File {
    name: *mut c_char,
    is_mod: u32,
    size: u64,
}
const _: () = assert!(size_of::<File>() == 2 * size_of::<usize>() + 8);

impl File {
    fn name(&self) -> &[u8] {
        cstr(addr(self.name))
    }

    fn copy_to(&self, fd: i32) -> Result<(), i32> {
        let mut buf = Vec::new();
        let capacity = self.size.min(1 << 20) as usize;
        buf.try_reserve_exact(capacity).map_err(|_| ENOMEM)?;
        buf.resize(capacity, 0);
        let mut at = 0;
        while at < self.size {
            let n = (self.size - at).min(capacity as u64) as usize;
            let ready = AtomicU32::new(PENDING);
            unsafe { ui_chunk(self.name, at as f64, buf.as_mut_ptr(), n, &ready) };
            if answer(&ready) == 0 {
                return Err(EIO);
            }
            write(fd, &buf[..n])?;
            at += n as u64;
        }
        Ok(())
    }
}

impl Drop for File {
    fn drop(&mut self) {
        unsafe { ui_release(self.name) };
        free(addr(self.name));
    }
}

#[repr(C)]
struct Pick {
    count: AtomicU32,
    files: AtomicPtr<File>,
}

// The browser's main thread opens the files while the game's thread waits.
fn pick(kind: &CStr) -> Vec<File> {
    const REFUSED: u32 = u32::MAX;
    let pick = Pick {
        count: AtomicU32::new(PENDING),
        files: AtomicPtr::new(null_mut()),
    };
    unsafe { ui_pick(&pick, kind.as_ptr()) };
    let count = answer(&pick.count);
    let files = pick.files.load(Ordering::Relaxed);
    let picked = match count {
        REFUSED => {
            refused(b"Opening files", "a file picker");
            Vec::new()
        }
        n => (0..n as usize)
            .map(|i| unsafe { files.add(i).read() })
            .collect(),
    };
    free(addr(files));
    picked
}

// The result, or None after telling the user what failed for the file of that name.
pub(crate) fn report<T>(name: &[u8], r: Result<T, i32>) -> Option<T> {
    match r {
        Ok(v) => Some(v),
        Err(e) => {
            alert(name, strerror(e).map_or(&b"Unknown error"[..], cstr));
            None
        }
    }
}

// The page's message after the browser refused to open `what`, which it opens only right after a click
fn refused(title: &[u8], what: &str) {
    let message =
        format!("The browser opens {what} only right after a click. Click the button again.");
    alert(title, message.as_bytes());
}

// The page's message box, which the calling thread waits for
fn alert(title: &[u8], message: &[u8]) {
    let [title, message] = [title, message].map(|s| [s, b"\0"].concat());
    let p = |s: &Vec<u8>| s.as_ptr() as *mut c_void;
    sdl::show_simple_message_box(0, p(&title), p(&message), null_mut());
}

// Replace a mod only after its new copy closes. A save takes the first free name, "name.zip", "name (2).zip", etc.
fn store(dir: &[u8], f: &File, fresh: bool) -> Result<Vec<u8>, i32> {
    let name = f.name();
    let (stem, ext) = name.split_at(name.iter().rposition(|&b| b == b'.').unwrap_or(name.len()));
    let dir = data_dir(dir)?;
    let mut n = 1;
    loop {
        let name = match n {
            1 => name.to_vec(),
            n => [stem, format!(" ({n})").as_bytes(), ext].concat(),
        };
        match fs::save_with(&[&dir[..], &name].concat(), fresh, |fd| f.copy_to(fd)) {
            Err(EEXIST) if fresh => n += 1,
            result => return result.map(|()| name),
        }
    }
}
