// Settings > Memory and Settings > Relay, derived from the Sound settings
use super::*;
use crate::game::allocation;

unsafe extern "C" {
    fn ui_memory_load() -> u32;
    fn ui_memory_save(limit: u32) -> bool;
}

syms! {
    FLOW = "_ZNK4agui5HFlowclEPKNS_19HorizontalFlowStyleE",
    FLOW_STYLE = "_ZTV15IntegratedStyleI32HorizontalFlowStyleSpecificationE",
    FLOW_AGUI_STYLE = "_ZN15IntegratedStyleI32HorizontalFlowStyleSpecificationE12getAguiStyleEv",
    LABEL_OWN_STYLE = "_ZN4agui5Label8getStyleEv",
    LABEL_RESTYLE = "_ZN4agui10LabelStyle9setParentEPKNS_5StyleE",
    MAKE_TEXT_FIELD = "_ZN15CustomTextField12createWidgetEv",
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
}

const SETTINGS_CONTENT: u64 = 0xb80;
const SETTINGS_SUBHEADER: u64 = 0x1240;
// agui::TextField's size: another one means another layout.
const TEXT_FIELD_SIZE: u64 = 0xa70;
const RELAY_WIDTH: u64 = 250;
const TYPING_PAUSE: i64 = 400_000_000;
// InSoundSettingsGui's deleting destructor frees this many bytes.
const STATE_SIZE: u64 = 24;
const PANEL_SIZE: u64 = STATE_SIZE + 8;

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

pub(super) fn open_relay(c: &mut Ctx, _: u64) -> Option<()> {
    if RELAY_DIALOG.with(|d| d.is_some()) {
        return Some(());
    }
    match APP.load(Ordering::Relaxed) {
        0 => Some(()),
        app => open_settings(c, app, Panel::Relay),
    }
}

// Changing relays ends the game's connections.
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

#[unsafe(export_name = "wrap__ZN14InSettingsMenu7processEP10AppManager")]
extern "C" fn settings_menu_frame(c: &mut Ctx, real: Real) {
    let [state, app] = [c.x[0], c.x[1]];
    let _ = match OPEN_PANEL.with(Option::take) {
        Some(panel) => open_settings(c, app, panel),
        None => try_call(c, guest_fn(real), &[state, app]).map(drop),
    };
}

#[derive(Clone, Copy)]
struct SettingsClasses {
    state: u64,
    gui: u64,
    size: u64,
    gui_at: u64,
}

static SETTINGS_CLASSES: Lock<Option<Option<SettingsClasses>>> = Lock::new(None);

fn settings_classes() -> Option<SettingsClasses> {
    once(&SETTINGS_CLASSES, derive_settings_classes)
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

fn open_settings(c: &mut Ctx, app: u64, panel: Panel) -> Option<()> {
    let classes = settings_classes()?;
    let state = try_call(c, NEW.get(), &[PANEL_SIZE])?;
    wr(state, [classes.state, 0, 0, panel as u64]);
    try_call(c, PUSH_STATE.get(), &[app, state]).map(drop)
}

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
pub(crate) extern "C" fn ui_memory_limit() -> u32 {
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
    // Wasm memory cannot shrink.
    if limit == 0 || limit >= allocated_mib() {
        MEMORY_LIMIT.store(limit, Ordering::Relaxed);
    }
    Some(())
}

// The subheader's reset button would never be enabled.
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
    // flag: its parent deletes it
    wr(field + 0x88, rd::<u32>(field + 0x88) | 0x200);
    let own = try_call(c, BOX_OWN_STYLE.get(), &[field])?;
    let width = try_call(c, SCALED.get(), &[RELAY_WIDTH])?;
    for set in [&MIN_WIDTH, &MAX_WIDTH] {
        try_call(c, set.get(), &[own, width])?;
    }
    set_text(c, field, text).map(|()| field)
}

// A password never follows an address edit to the new relay.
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
        (d.typed, d.due) = (typed, Some(net::now() + TYPING_PAUSE));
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

fn confirm_relay_settings(c: &mut Ctx) -> Option<()> {
    let (fields, address) =
        RELAY_DIALOG.with(|d| d.as_ref().map(|d| (d.fields, d.typed.address.clone())))?;
    let relay = typed_relay(c, &fields, &address)?;
    if relay != net::relay() {
        net::set_relay(relay);
    }
    Some(())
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

    // nothing changed, so Back asks nothing
    fn ui_settings_gui_unchanged[c](_gui: u64) {
        wr(c.x[8], [0u64; 3]);
    }
}
