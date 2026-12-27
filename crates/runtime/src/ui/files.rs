use super::*;
use crate::game::data_dir;
use crate::sdl::{PENDING, answer};
use alloc::{collections::VecDeque, ffi::CString};
use core::sync::atomic::AtomicPtr;

unsafe extern "C" {
    fn ui_pick(pick: *const Pick, kind: *const c_char);
    fn ui_chunk(name: usize, at: f64, buf: *mut u8, len: usize, ready: *const AtomicU32);
    fn ui_release(name: usize);
    fn ui_download(path: *const c_char, direct: bool);
}

syms! {
    RESTART = "_ZN10AppManager10restartAppEbSt6vectorINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEESaIS6_EEb",
    SAVE_PATH = "_ZNK10LoadMapGui17getMapPackagePathEv",
    PACKAGE_INFO = "_ZNK14PackageListGui14getPackageInfoEv",
    PACKAGE_LIST = "_ZTV14PackageListGui",
    PATH_DROP = "_ZNSt10filesystem7__cxx114pathD2Ev",
    REFRESH = "_ZN14PackageListGui16refreshKeepIndexEv",
    SELECT = "_ZN14PackageListGui19selectPackageByNameERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
}

pub(super) static INSTALL: Button = Button {
    caption: Caption::Key("gui-mods.install"),
    click: install_mods,
    calls: &[&RESTART],
};
pub(super) static IMPORT: Button = Button {
    caption: Caption::Key("gui-permissions.import"),
    click: import_saves,
    calls: &[&REFRESH, &SELECT],
};
pub(super) static EXPORT: Button = Button {
    caption: Caption::Key("gui-permissions.export"),
    click: export_save,
    calls: &[&SAVE_PATH, &PATH_DROP],
};

fn install_mods(_: &mut Ctx, _: u64) -> Option<()> {
    import_files(c"mod");
    Some(())
}

fn import_saves(_: &mut Ctx, _: u64) -> Option<()> {
    import_files(c"save");
    Some(())
}

static IMPORTED: Lock<Option<Vec<u8>>> = Lock::new(None);

enum Dialog {
    Notice(String, String),
    Install(File),
    Download(CString),
}

static DIALOGS: Lock<VecDeque<Dialog>> = Lock::new(VecDeque::new());
static READY: AtomicBool = AtomicBool::new(false);
static INSTALLED: AtomicBool = AtomicBool::new(false);
static DISMISS: Handler = |c, app| finish(c, app, false);
static ACCEPT: Handler = |c, app| finish(c, app, true);

// Filenames are plain text even in the game's rich text widgets.
fn plain(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace('[', "[\u{200b}")
}

pub(super) fn notice(title: &[u8], message: &[u8]) {
    enqueue(Dialog::Notice(plain(title), plain(message)));
}

#[unsafe(no_mangle)]
extern "C" fn ui_share_cancelled(path: *mut c_char) {
    if path.is_null() {
        alert(b"Export failed", b"Not enough memory.");
        return;
    }
    match has("Download", &[&CONFIRM, &POP_STATE]) {
        true => {
            let name = unsafe { CStr::from_ptr(path) };
            enqueue(Dialog::Download(CString::from(name)));
        }
        false => alert(b"Sharing cancelled", b"The save is still in Load game."),
    }
    free(addr(path));
}

// The front belongs to the visible dialog until its callback runs.
fn enqueue(dialog: Dialog) {
    DIALOGS.with(|q| {
        q.push_back(dialog);
        if q.len() == 1 {
            READY.store(true, Ordering::Release);
        }
    });
}

fn dequeue() -> Option<Dialog> {
    let dialog = DIALOGS.with(VecDeque::pop_front);
    READY.store(true, Ordering::Release);
    dialog
}

fn finish(c: &mut Ctx, app: u64, accepted: bool) -> Option<()> {
    let dialog = dequeue()?;
    try_call(c, POP_STATE.get(), &[app])?;
    match dialog {
        Dialog::Install(file) if accepted => install(&file),
        Dialog::Download(path) if accepted => unsafe { ui_download(path.as_ptr(), true) },
        _ => (),
    }
    Some(())
}

pub(super) fn process(c: &mut Ctx, app: u64, menus: bool) -> Option<()> {
    if menus && FILES_READY.load(Ordering::Acquire) != 0 && DIALOGS.with(|q| q.is_empty()) {
        FILES_READY.store(0, Ordering::Relaxed);
        import_files(c"");
    }
    if !READY.load(Ordering::Acquire) {
        return Some(());
    }
    let next = DIALOGS.with(|q| {
        READY.store(false, Ordering::Relaxed);
        Some(match q.front_mut()? {
            Dialog::Notice(title, text) => (Some(core::mem::take(title)), core::mem::take(text)),
            Dialog::Install(f) => (None, format!(
                "Install {} and restart?\n\nThis replaces any mod with the same filename. Only install mods you trust.",
                plain(f.name())
            )),
            Dialog::Download(path) => {
                let name = path.as_bytes().rsplit(|&b| b == b'/').next()?;
                (None, format!("Download {} instead?", plain(name)))
            }
        })
    });
    let mut close = handler(app, &DISMISS);
    let shown = match next {
        Some((None, text)) => confirm(c, app, &text, &ACCEPT, close),
        Some((Some(title), text)) => try_call(
            c,
            NOTICE.get(),
            &[
                app,
                addr(&borrowed(text.as_bytes())),
                addr(&borrowed(title.as_bytes())),
                addr(close.as_mut_ptr()),
            ],
        )
        .map(drop),
        // onConfirm's call: false, no arguments (begin, end), true
        None if INSTALLED.swap(false, Ordering::Relaxed) => {
            return try_call(c, RESTART.get(), &[0, 0, 0, 1]).map(drop);
        }
        None => return Some(()),
    };
    if shown.is_none() {
        drop(dequeue());
    }
    shown
}

fn install(f: &File) {
    if report(f.name(), store(b"mods", f, false)).is_some() {
        INSTALLED.store(true, Ordering::Relaxed);
        READY.store(true, Ordering::Release);
    }
}

fn import_files(kind: &CStr) {
    let mut save = None;
    for f in pick(kind) {
        if f.is_mod == 0 {
            save = report(f.name(), store(b"saves", &f, true)).or(save);
        } else if !has("Installing mods", &[&RESTART]) {
            alert(f.name(), b"Installing mods is unavailable.");
        } else if !kind.is_empty() {
            install(&f);
        } else if has("Installing dropped mods", &[&CONFIRM, &POP_STATE]) {
            enqueue(Dialog::Install(f));
        } else {
            alert(f.name(), b"Use Install in Mods to choose this file.");
        }
    }
    if let Some(name) = save {
        if kind.is_empty() {
            alert(b"Imported into Load game", &name);
        }
        IMPORTED.with(|s| *s = Some(name));
    }
}

// The player may have closed the dialog, so no pointer to it is kept.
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
    // inotify is ENOSYS
    let list = member(&SAVE_PATH, &PACKAGE_INFO, 1).map_or(0, |at| gui + at);
    let found = is(list, &PACKAGE_LIST);
    if !holds("LoadMapGui's Import", "its save list", found) {
        return Some(());
    }
    try_call(c, REFRESH.get(), &[list])?;
    let stem = name.strip_suffix(b".zip").unwrap_or(name);
    try_call(c, SELECT.get(), &[list, addr(&borrowed(stem))]).map(drop)
}

fn export_save(c: &mut Ctx, gui: u64) -> Option<()> {
    // std::filesystem::path: a std::string, then its components
    let mut path = [0u64; 5];
    let at = addr(path.as_mut_ptr());
    try_call(c, SAVE_PATH.get(), &[at, gui])?;
    if path[1] == 0 {
        alert(b"Export", b"Select a saved game to export.");
    } else {
        let file = unsafe { fs::sys::realpath(path[0] as usize as *const c_char, null_mut()) };
        if file.is_null() {
            report::<()>(cstr(path[0]), Err(fs::errno()));
        } else {
            unsafe { ui_download(file, false) };
            free(addr(file));
        }
    }
    try_call(c, PATH_DROP.get(), &[at]).map(drop)
}

#[repr(C)]
struct File {
    name: usize,
    is_mod: u32,
    size: u64,
}
const _: () = assert!(size_of::<File>() == 2 * size_of::<usize>() + 8);

impl File {
    fn name(&self) -> &[u8] {
        cstr(self.name as u64)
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
        free(self.name as u64);
    }
}

#[repr(C)]
struct Pick {
    count: AtomicU32,
    files: AtomicPtr<File>,
}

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

// A mod is replaced only after its new copy closes.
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
