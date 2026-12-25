use super::*;
use crate::game::data_dir;
use crate::sdl::{PENDING, answer};
use core::sync::atomic::AtomicPtr;

unsafe extern "C" {
    fn ui_pick(pick: *const Pick, kind: *const c_char);
    fn ui_chunk(name: *const c_char, at: f64, buf: *mut u8, len: usize, ready: *const AtomicU32);
    fn ui_release(name: *const c_char);
    fn ui_download(path: *const c_char);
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

fn install_mods(c: &mut Ctx, _: u64) -> Option<()> {
    import_files(c, c"mod")
}

fn import_saves(c: &mut Ctx, _: u64) -> Option<()> {
    import_files(c, c"save")
}

static IMPORTED: Lock<Option<Vec<u8>>> = Lock::new(None);

pub(super) fn import_files(c: &mut Ctx, kind: &CStr) -> Option<()> {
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
    // onConfirm's call: false, no arguments (begin, end), true
    match installed {
        false => Some(()),
        true => try_call(c, RESTART.get(), &[0, 0, 0, 1]).map(drop),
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
