use std::{
    collections::{HashMap, HashSet},
    ffi::OsStr,
    fs,
    io::{BufRead, BufReader, ErrorKind},
    os::unix::{ffi::OsStrExt, process::CommandExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::mpsc::{self, RecvTimeoutError},
    thread,
    time::{Duration, Instant},
};

use anyhow::{Context, Result, anyhow, ensure};
use flate2::Crc;
use inotify::{EventMask, Inotify, WatchMask};

// The game's caches of sprite crops and atlases in its write-data directory, ~/.factorio on the page.
const CACHES: [&str; 2] = ["crop-cache.dat", "atlas-cache.dat"];
const PROTOTYPES: &str = "data-cache.dat";
// A native start to the main menu takes 30-60 s; a native error dialog on Xvfb would wait forever.
const PATIENCE: Duration = Duration::from_secs(600);

/// Makes the sprite and prototype caches the page installs and lists the data files the game reads up to its
/// main menu once they exist, in the order it opens them. The native game of the host runs on `data` with the page's
/// `config` under xvfb-run twice: the first start writes the caches, the second loads them, which checks that the game
/// takes them (it rewrites a cache it rejects or extends). Writes out/home/.factorio/<cache>, out/reads.txt and
/// out/config.ini, the native config, which names the executable and the data and leaves the step out while they
/// and the page's config stay the same. Returns whether it ran the game.
pub fn cache(exe: &Path, data: &Path, config: &Path, out: &Path) -> Result<bool> {
    let text =
        fs::read_to_string(config).with_context(|| format!("reading {}", config.display()))?;
    let (version, settings) = text.split_once('\n').context("the config is empty")?;
    let exe = fs::canonicalize(exe).with_context(|| format!("finding {}", exe.display()))?;
    let data = fs::canonicalize(data).with_context(|| format!("finding {}", data.display()))?;
    let run = out.join("run");
    let home = out.join("home/.factorio");
    let prototype = run.join(PROTOTYPES);
    let stamp = out.join("config.ini");
    let native = |run: &Path| {
        format!(
            "{version}\n; {}\n[path]\nread-data={}\nwrite-data={}\n{settings}",
            exe.display(),
            data.display(),
            run.display()
        )
    };
    let current = fs::read_to_string(&stamp)
        .is_ok_and(|s| fs::canonicalize(&run).is_ok_and(|r| s == native(&r)))
        && out.join("reads.txt").exists()
        && prototype.is_file() == home.join(PROTOTYPES).is_file()
        && CACHES.iter().all(|c| home.join(c).exists());
    if current {
        return Ok(false);
    }
    if out.exists() {
        fs::remove_dir_all(out).with_context(|| format!("removing {}", out.display()))?;
    }
    fs::create_dir_all(&run)?;
    fs::create_dir_all(&home)?;
    fs::write(&stamp, native(&fs::canonicalize(&run)?))?;

    start(&exe, &stamp, || Ok(()))?;
    let made = |c: &str| {
        fs::metadata(run.join(c))
            .and_then(|m| Ok((m.len(), m.modified()?)))
            .with_context(|| format!("the game wrote no {c}"))
    };
    let before = CACHES.iter().map(|c| made(c)).collect::<Result<Vec<_>>>()?;
    let generated = prototype
        .try_exists()?
        .then(|| made(PROTOTYPES))
        .transpose()?;

    let mut inotify = Inotify::init()?;
    let mut dirs = HashMap::new();
    let mut scripts = HashSet::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(rel) = pending.pop() {
        let dir = data.join(&rel);
        for e in fs::read_dir(&dir)? {
            let e = e?;
            let kind = e.file_type()?;
            if kind.is_dir() {
                pending.push(rel.join(e.file_name()));
            } else if kind.is_file() && e.path().extension().is_some_and(|ext| ext == "lua") {
                scripts.insert(e.path());
            }
        }
        dirs.insert(inotify.watches().add(&dir, WatchMask::OPEN)?, rel);
    }
    let (mut reads, mut seen, mut buffer) = (Vec::new(), HashSet::new(), vec![0; 1 << 16]);
    start(&exe, &stamp, || {
        loop {
            let events = match inotify.read_events(&mut buffer) {
                Err(e) if e.kind() == ErrorKind::WouldBlock => return Ok(()),
                events => events?,
            };
            for e in events {
                ensure!(
                    !e.mask.contains(EventMask::Q_OVERFLOW),
                    "inotify dropped events"
                );
                let (Some(dir), Some(name), false) =
                    (dirs.get(&e.wd), e.name, e.mask.contains(EventMask::ISDIR))
                else {
                    continue;
                };
                let path = dir.join(name);
                if seen.insert(path.clone()) {
                    reads.push(path.to_string_lossy().into_owned());
                }
            }
        }
    })?;
    drop(inotify);
    for (c, before) in CACHES.iter().zip(before) {
        ensure!(
            made(c)? == before,
            "the game rewrote its {c} on the start that loads it"
        );
        fs::rename(run.join(c), home.join(c))?;
    }
    if prototype.try_exists()? {
        if Some(made(PROTOTYPES)?) == generated
            && let Some(bytes) = rebase(&fs::read(&prototype)?, &data, scripts)
        {
            fs::write(home.join(PROTOTYPES), bytes)?;
        } else {
            fs::remove_file(prototype)?;
            eprintln!("Skipping incompatible prototype cache. The game will rebuild it.");
        }
    }
    fs::write(out.join("reads.txt"), reads.join("\n") + "\n")?;
    Ok(true)
}

// The game records each Lua source as a length-prefixed absolute path and its CRC32.
// Only rewrite entries that match the installed tree exactly. The game still validates
// its own mod list, settings and source checksums before accepting the serialized data.
fn rebase(mut src: &[u8], data: &Path, mut scripts: HashSet<PathBuf>) -> Option<Vec<u8>> {
    const ROOT: &[u8] = b"/usr/share/factorio/";
    let dir = data.as_os_str().as_bytes();
    if dir.is_empty() || scripts.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(src.len());
    while let Some(at) = src.windows(dir.len()).position(|s| s == dir) {
        let (prefix, script) = [1, 5].into_iter().find_map(|width| {
            let prefix = at.checked_sub(width)?;
            let len = match src.get(prefix..at)? {
                [n] if *n < 255 => *n as usize,
                [255, n @ ..] => u32::from_le_bytes(n.try_into().ok()?) as usize,
                _ => return None,
            };
            let name = src.get(at..at.checked_add(len)?)?;
            let script = scripts.take(Path::new(OsStr::from_bytes(name)))?;
            (script.as_os_str().as_bytes() == name).then_some((prefix, script))
        })?;
        let mut crc = Crc::new();
        crc.update(&fs::read(&script).ok()?);
        out.extend_from_slice(&src[..prefix]);
        src = &src[at + script.as_os_str().len()..];
        if !src.starts_with(&crc.sum().to_le_bytes()) {
            return None;
        }
        let path = script.strip_prefix(data).ok()?.as_os_str().as_bytes();
        let len = u32::try_from(ROOT.len() + path.len()).ok()?;
        if len < 255 {
            out.push(len as u8);
        } else {
            out.push(255);
            out.extend_from_slice(&len.to_le_bytes());
        }
        out.extend_from_slice(ROOT);
        out.extend_from_slice(path);
    }
    out.extend_from_slice(src);
    scripts.is_empty().then_some(out)
}

// Starts the game with a config, without a display or sound, to its main menu and ends it. `poll` runs at least every
// 50 ms meanwhile.
fn start(exe: &Path, config: &Path, mut poll: impl FnMut() -> Result<()>) -> Result<()> {
    let mut game = Command::new("xvfb-run")
        .args(["-a", "-s", "-screen 0 1280x720x24"])
        .arg(exe)
        .arg("--config")
        .arg(config)
        .env_remove("DISPLAY")
        .env_remove("WAYLAND_DISPLAY")
        .env_remove("EGL_PLATFORM")
        .env("SDL_AUDIO_DRIVER", "dummy")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn()
        .context("running xvfb-run")?;
    let stdout = game.stdout.take().context("no output from xvfb-run")?;
    let (lines, log) = mpsc::channel();
    let reader = thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if lines.send(line).is_err() {
                break;
            }
        }
    });
    let deadline = Instant::now() + PATIENCE;
    let mut tail = Vec::new();
    let reached = loop {
        if let Err(e) = poll() {
            break Err(e);
        }
        match log.recv_timeout(Duration::from_millis(50)) {
            Ok(line) if line.contains("Factorio initialised") => break poll(),
            Ok(line) => tail.push(line),
            Err(RecvTimeoutError::Timeout) if Instant::now() < deadline => {}
            Err(RecvTimeoutError::Timeout) => {
                break Err(anyhow!("no main menu after {} s", PATIENCE.as_secs()));
            }
            Err(RecvTimeoutError::Disconnected) => {
                break Err(anyhow!("the game ended before its main menu"));
            }
        }
    };
    // xvfb-run, Xvfb and the game share the process group; the game's output ends when it has quit.
    unsafe { libc::kill(-(game.id() as i32), libc::SIGTERM) };
    game.wait()?;
    let _ = reader.join();
    reached.with_context(|| tail[tail.len().saturating_sub(20)..].join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(file: &Path) -> Vec<u8> {
        let name = file.as_os_str().as_bytes();
        let mut bytes = vec![name.len().min(255) as u8];
        if name.len() >= 255 {
            bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
        }
        bytes.extend_from_slice(name);
        bytes.extend_from_slice(&0xcbf43926u32.to_le_bytes());
        bytes
    }

    #[test]
    fn checks_every_script_before_rebasing() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("prototype-cache-{}", std::process::id()));
        let names = [
            PathBuf::from("data.lua"),
            PathBuf::from("lib").join(format!("{}.lua", "x".repeat(235))),
        ];
        let paths = names.each_ref().map(|name| dir.join(name));
        let scripts = HashSet::from(paths.clone());
        fs::create_dir_all(dir.join("lib"))?;
        for path in &paths {
            fs::write(path, b"123456789")?;
        }
        let bytes = |root: &Path| {
            let mut buf = b"header".to_vec();
            for name in &names {
                buf.extend(record(&root.join(name)));
            }
            buf.extend_from_slice(b"state");
            buf
        };
        let original = bytes(&dir);
        let rewrite = |src: &[u8]| rebase(src, &dir, scripts.clone());
        assert_eq!(
            rewrite(&original),
            Some(bytes(Path::new("/usr/share/factorio")))
        );
        assert!(rewrite(&record(&paths[0])).is_none());
        assert!(rewrite(&[&original[..], &record(&paths[0])].concat()).is_none());
        assert!(rewrite(&original[..original.len() - 6]).is_none());
        let mut malformed = original.clone();
        malformed[6] = 0;
        assert!(rewrite(&malformed).is_none());
        fs::write(&paths[1], b"changed")?;
        assert!(rewrite(&original).is_none());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
