use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fmt::{self, Write as _},
    fs::{self, File},
    io::{
        self, BufRead, BufReader,
        ErrorKind::{BrokenPipe, ConnectionAborted, ConnectionReset},
        Read, Seek, Write,
    },
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    thread,
    time::{SystemTime, UNIX_EPOCH},
};

use anyhow::{Context, Result, anyhow, bail};
use flate2::{Compression, write::GzEncoder};
use rayon::prelude::*;
use sha2::{Digest, Sha256};

use crate::{digest, node, proof::packing, read, unpack::PACK};

pub struct Stats {
    dirs: usize,
    files: usize,
    unique: usize,
    bytes: u64,
    stored: u64,
    packed: usize,
    added: usize,
    removed: usize,
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mib = |b: u64| b as f64 / 1048576.0;
        writeln!(f, "directories    {}", self.dirs)?;
        writeln!(
            f,
            "files          {} ({} distinct, {:.1} MiB)",
            self.files,
            self.unique,
            mib(self.bytes)
        )?;
        writeln!(
            f,
            "data/          {:.1} MiB, {} gzip files, {} added, {} removed",
            mib(self.stored),
            self.packed,
            self.added,
            self.removed
        )
    }
}

struct Entry {
    path: String,
    size: u64,
    mtime: u64,
}

// crates/runtime/src/bitmaps.rs writes this index.
fn recorded(index: &[u8]) -> Option<Vec<&str>> {
    let (mut rest, mut paths) = (index.get(8..)?, Vec::new());
    while !rest.is_empty() {
        let (head, tail) = rest.split_at_checked(64)?;
        let len = u32::from_le_bytes(head[..4].try_into().ok()?) as usize;
        let (path, tail) = tail.split_at_checked(len)?;
        paths.push(std::str::from_utf8(path).ok()?);
        rest = tail;
    }
    Some(paths)
}

const START_PACK: u64 = 8 << 20;
const SCENE_PACK: u64 = 2 << 20;
const MAX_PCM: u64 = 16 << 20;
pub(crate) const PAGE: [&str; 6] = [
    "icon.png",
    "index.html",
    "main.js",
    "install.js",
    "loader.js",
    "manifest.webmanifest",
];

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Group {
    Startup,
    Locale,
    Simulations,
    Fonts,
    Sounds,
    Other,
}

// Another language or menu scene should not need packs of unrelated textures.
fn priority<'a>(path: &'a str, rank: &HashMap<&str, usize>) -> (Group, usize, &'a str) {
    if let Some(&i) = rank.get(path) {
        (Group::Startup, i, "")
    } else if let Some((_, locale)) = path.split_once("/locale/") {
        (
            Group::Locale,
            0,
            locale.split('/').next().unwrap_or_default(),
        )
    } else if path.contains("/fonts/") {
        (Group::Fonts, 0, "")
    } else if path.contains("/menu-simulations/") {
        (Group::Simulations, 0, "")
    } else if path.contains("/sound/") {
        (Group::Sounds, 0, "")
    } else {
        (Group::Other, 0, "")
    }
}

fn startup_order<'a>(
    reads: &'a str,
    entries: &'a [Entry],
    volumes: &'a HashSet<String>,
    index: &'a [u8],
) -> Result<HashMap<&'a str, usize>> {
    // The recorded menu scene is random, so its map goes with the other scenes.
    let mut rank: HashMap<&str, usize> = reads
        .lines()
        .enumerate()
        .filter(|(_, p)| !(p.ends_with(".zip") && p.contains("/menu-simulations/")))
        .map(|(i, p)| (p, i))
        .collect();
    let images = if index.is_empty() {
        Vec::new()
    } else {
        recorded(index).context("the record of sprites is damaged")?
    };
    if let Some(first) = images.iter().filter_map(|p| rank.remove(p)).min() {
        // The game compiles its shaders before it reads anything else.
        let at = |p: &str| if p.starts_with("sprites") { first } else { 0 };
        rank.extend(volumes.iter().map(|p| (&p[..], at(p))));
    }
    // The prototype cache's check reads all scripts.
    let scripts = reads.lines().position(|p| p.ends_with(".lua")).unwrap_or(0);
    for e in entries {
        // A fresh profile also opens the changelog and package thumbnails.
        if !e.path.contains('/') || e.path.ends_with("/thumbnail.png") {
            rank.entry(&e.path).or_insert(usize::MAX);
        } else if e.path.ends_with(".lua") {
            rank.insert(&e.path, scripts);
        }
    }
    Ok(rank)
}

struct Part {
    path: PathBuf,
    offset: u64,
    bytes: usize,
}

fn load(parts: &[Part]) -> Result<Vec<u8>> {
    let mut buf = Vec::with_capacity(parts.iter().map(|p| p.bytes).sum());
    for part in parts {
        let mut input = File::open(&part.path)?;
        input.seek(io::SeekFrom::Start(part.offset))?;
        if input.take(part.bytes as u64).read_to_end(&mut buf)? != part.bytes {
            bail!("short read of {}", part.path.display());
        }
    }
    Ok(buf)
}

type Blob = (String, usize, String, u64);

pub(crate) type Installed = (String, u64, String, &'static str, String);

struct Sounds {
    dir: PathBuf,
    rows: Vec<[u64; 6]>,
}

impl Drop for Sounds {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn decode(
    module: &Path,
    cache: &Path,
    inputs: BTreeMap<u64, Option<(PathBuf, u64)>>,
    packs: &mut Vec<Vec<Part>>,
) -> Result<Sounds> {
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let dir = cache.canonicalize()?.join(format!("sounds-{stamp}"));
    fs::create_dir(&dir)?;
    let mut sounds = Sounds {
        dir,
        rows: Vec::new(),
    };
    let mut command = node();
    command.arg(module.canonicalize()?).arg("--decode-sounds");
    let mut outputs = Vec::new();
    for (size, input) in inputs {
        let Some((source, position)) = input else {
            continue;
        };
        let file = sounds.dir.join(format!("{size}.pcm"));
        command.arg(source.canonicalize()?).arg(&file);
        outputs.push((size, position, file));
    }
    if !outputs.is_empty() {
        let status = command.status().context("starting the sound decoder")?;
        if !status.success() {
            bail!("sound decoder exited with {status}");
        }
    }

    // outside the game's directory listing
    let mut offset = PACK;
    for (size, position, path) in outputs {
        if !path.try_exists()? {
            continue;
        }
        let meta = fs::metadata(&path)?;
        let bytes = meta.len();
        if !meta.is_file() || !(8..=MAX_PCM).contains(&bytes) || !bytes.is_multiple_of(8) {
            bail!("invalid stereo PCM size for {}", path.display());
        }
        if !packing::fits(offset, bytes, PACK) {
            packs.push(Vec::new());
            offset = 0;
        }
        let pack = (packs.len() - 1) as u64;
        packs.last_mut().unwrap().push(Part {
            path,
            offset: 0,
            bytes: bytes as usize,
        });
        sounds.rows.push([
            size,
            position >> 32,
            position & 0xffff_ffff,
            bytes,
            pack,
            offset,
        ]);
        offset += bytes;
    }
    Ok(sounds)
}

pub fn site(
    web: &Path,
    data: &Path,
    module: &Path,
    memory64: Option<&Path>,
    decoder: Option<&Path>,
    cache: &Path,
    out: &Path,
) -> Result<Stats> {
    let image = module.with_file_name("image.bin");
    if let Some(wide) = memory64
        && hash(&wide.with_file_name("image.bin"))? != hash(&image)?
    {
        bail!("the two memory widths use different game images");
    }
    let home = cache.join("home");
    let (mut dirs, mut entries, mut installs) = (Vec::new(), Vec::new(), Vec::new());
    walk(data, "", &mut dirs, &mut entries)?;
    u32::try_from(entries.len()).context("too many game files for 32-bit pack numbers")?;
    walk(&home, "", &mut Vec::new(), &mut installs)?;
    let record = cache.join("start");
    let (mut files, mut index) = (Vec::new(), Vec::new());
    if record.is_dir() {
        walk(&record, "", &mut Vec::new(), &mut files)?;
        index = fs::read(record.join("sprites"))?;
    }
    let volumes: HashSet<String> = files.iter().map(|e| e.path.clone()).collect();
    entries.extend(files);
    let reads = fs::read_to_string(cache.join("reads.txt"))
        .context("reading the game's data access order")?;
    let rank = startup_order(&reads, &entries, &volumes, &index)?;
    let mut ordered: Vec<_> = entries
        .iter()
        .map(|e| (priority(&e.path, &rank), e))
        .collect();
    ordered.sort_by_key(|&(key, _)| key);

    let store = out.join("data");
    fs::create_dir_all(&store)?;
    let existing = fs::read_dir(&store)?
        .map(|f| f.map(|f| f.file_name().to_string_lossy().into_owned()))
        .collect::<io::Result<HashSet<_>>>()?;
    let mut packs: Vec<Vec<Part>> = Vec::new();
    let mut positions = HashMap::new();
    let mut sounds = BTreeMap::new();
    let mut offset = 0;
    let mut previous = None;
    let mut startup = 0;
    let mut list: String = dirs.iter().map(|d| format!("{d}/\n")).collect();
    for ((group, _, _), e) in ordered {
        let root = if volumes.contains(&e.path) {
            record.as_path()
        } else {
            data
        };
        let path = root.join(&e.path);
        if e.size > PACK {
            bail!("{} is larger than a game data pack", path.display());
        }
        let position = positions.entry(hash(&path)?).or_insert_with_key(|key| {
            // Small startup packs bound the wait for a missing one.
            let limit = match group {
                Group::Other => PACK,
                Group::Simulations => SCENE_PACK,
                _ => START_PACK,
            };
            let section = (group, e.path.ends_with(".lua"));
            if previous != Some(section)
                || !packing::fits(offset, e.size, limit)
                || (group == Group::Other && offset >= PACK / 4 && key.starts_with('0'))
            {
                packs.push(Vec::new());
                offset = 0;
                previous = Some(section);
                if group == Group::Startup {
                    startup = packs.len();
                }
            }
            let position = ((packs.len() - 1) as u64) << 32 | offset;
            packs.last_mut().unwrap().push(Part {
                path,
                offset: 0,
                bytes: e.size as usize,
            });
            offset += e.size;
            position
        });
        writeln!(list, "{position:016x} {} {} {}", e.size, e.mtime, e.path)?;
        if decoder.is_some()
            && let Some((_, tail)) = e.path.split_once('/')
            && let Some(name) = tail.strip_prefix("sound/world/semi-persistent/")
            && !name.contains('/')
            && name.ends_with(".ogg")
        {
            sounds
                .entry(e.size)
                .and_modify(|v| *v = None)
                .or_insert(Some((data.join(&e.path), *position)));
        }
    }
    let sounds = decoder
        .map(|module| decode(module, cache, sounds, &mut packs))
        .transpose()?;
    let count = packs.len();
    let mut seeds = Vec::new();
    for e in &installs {
        let start = packs.len();
        for offset in (0..e.size).step_by(PACK as usize) {
            packs.push(vec![Part {
                path: home.join(&e.path),
                offset,
                bytes: (e.size - offset).min(PACK) as usize,
            }]);
        }
        seeds.push((&e.path, start, packs.len()));
    }
    let blobs = packs
        .into_par_iter()
        .enumerate()
        .map(|(index, parts)| put(&store, &load(&parts)?, index))
        .collect::<Result<Vec<_>>>()?;
    let manifest = match sounds {
        Some(samples) if !samples.rows.is_empty() => {
            serde_json::to_vec(&(count, &blobs, seeds, startup, &samples.rows))?
        }
        _ => serde_json::to_vec(&(count, &blobs, seeds, startup))?,
    };
    fs::write(out.join("data.txt"), list)?;
    fs::write(out.join("packs.json"), manifest)?;

    let mut files = Vec::new();
    for name in PAGE {
        let file = out.join(name);
        fs::copy(web.join(name), &file).with_context(|| format!("copying {name}"))?;
        files.push(entry(
            name,
            fs::metadata(&file)?.len(),
            hash(&file)?,
            name.to_owned(),
        ));
    }
    let mut wanted: HashSet<_> = blobs.into_iter().map(|(_, _, name, _)| name).collect();
    let mut index = count;
    let mut asset = |path: &Path, name: &str, target: &str| -> Result<_> {
        let bytes = read(path)?;
        let (digest, size, stored, _) = put(&store, &bytes, index)?;
        index += 1;
        let target = out.join(target);
        if path != target {
            fs::write(target, bytes)?;
        }
        let url = format!("data/{stored}");
        wanted.insert(stored);
        Ok(entry(name, size as u64, digest, url))
    };
    for name in ["data.txt", "packs.json"] {
        files.push(asset(&out.join(name), name, name)?);
    }
    files.push(asset(&image, "image.bin", "image.bin")?);
    let mut modules = Vec::new();
    for (path, suffix) in [(Some(module), ""), (memory64, "64")] {
        let mut variant = Vec::new();
        for ext in ["js", "wasm"] {
            let name = format!("game.{ext}");
            let target = format!("game{suffix}.{ext}");
            if let Some(path) = path {
                variant.push(asset(&path.with_extension(ext), &name, &target)?);
            } else if out.join(&target).is_file() {
                fs::remove_file(out.join(target))?;
            }
        }
        if !variant.is_empty() {
            modules.push(variant);
        }
    }
    shell(web, out, &files, &modules)?;
    for name in existing.difference(&wanted) {
        if let Err(e) = fs::remove_file(store.join(name))
            && e.kind() != io::ErrorKind::NotFound
        {
            return Err(e.into());
        }
    }
    Ok(Stats {
        dirs: dirs.len(),
        files: entries.len(),
        unique: positions.len(),
        bytes: entries.iter().map(|e| e.size).sum(),
        stored: wanted
            .iter()
            .map(|n| fs::metadata(store.join(n)).map(|m| m.len()))
            .sum::<io::Result<u64>>()?,
        packed: wanted.iter().filter(|n| n.ends_with(".gz")).count(),
        added: wanted.difference(&existing).count(),
        removed: existing.difference(&wanted).count(),
    })
}

pub(crate) fn entry(name: &str, size: u64, hash: String, file: String) -> Installed {
    let url = if name == "index.html" { "./" } else { name };
    let ty = content_type(Path::new(name));
    (url.to_owned(), size, hash, ty, file)
}

pub(crate) fn shell(
    web: &Path,
    out: &Path,
    files: &[Installed],
    modules: &[Vec<Installed>],
) -> Result<()> {
    let worker = fs::read_to_string(web.join("sw.js"))?;
    let manifest = serde_json::to_string(&(files, modules))?;
    let build = &digest(format!("{manifest}{worker}").as_bytes())[..16];
    fs::write(
        out.join("sw.js"),
        format!("const build = {build:?};\nconst [shell, modules] = {manifest};\n{worker}"),
    )?;
    Ok(())
}

fn hash(path: &Path) -> Result<String> {
    let mut hasher = Sha256::new();
    io::copy(&mut File::open(path)?, &mut hasher)?;
    Ok(format!("{:x}", hasher.finalize()))
}

// The browser verifies the uncompressed bytes.
pub(crate) fn put(store: &Path, bytes: &[u8], index: usize) -> Result<Blob> {
    let hash = digest(bytes);
    let packed = format!("{hash}.gz");
    let size = bytes.len();
    let name = if store.join(&packed).exists() {
        packed
    } else if store.join(&hash).exists() {
        hash.clone()
    } else {
        let part = store.join(format!("{index}.part"));
        if part.exists() {
            fs::remove_file(&part)?;
        }
        let mut name = hash.clone();
        if size >= 16384 {
            let mut gz = GzEncoder::new(File::create(&part)?, Compression::new(6));
            gz.write_all(bytes)?;
            if gz.finish()?.metadata()?.len() * 10 <= size as u64 * 9 {
                name = packed;
            }
        }
        if name == hash {
            fs::write(&part, bytes)?;
        }
        fs::rename(&part, store.join(&name))?;
        name
    };
    let stored = fs::metadata(store.join(&name))?.len();
    Ok((hash, size, name, stored))
}

// Directories in pre-order
fn walk(root: &Path, rel: &str, dirs: &mut Vec<String>, files: &mut Vec<Entry>) -> Result<()> {
    let dir = root.join(rel);
    let mut list = fs::read_dir(&dir)
        .with_context(|| format!("reading {}", dir.display()))?
        .collect::<io::Result<Vec<_>>>()?;
    list.sort_by_key(|e| e.file_name());
    for e in list {
        let name = e
            .file_name()
            .into_string()
            .map_err(|n| anyhow!("{n:?} in {} is not UTF-8", dir.display()))?;
        if name.contains('\n') {
            bail!("{name:?} in {} contains a newline", dir.display());
        }
        let path = match rel {
            "" => name,
            _ => format!("{rel}/{name}"),
        };
        let meta = fs::metadata(e.path())?;
        match meta.is_dir() {
            true => {
                dirs.push(path.clone());
                walk(root, &path, dirs, files)?;
            }
            false => files.push(Entry {
                path,
                size: meta.len(),
                mtime: meta.modified()?.duration_since(UNIX_EPOCH)?.as_millis() as u64,
            }),
        }
    }
    Ok(())
}

fn content_type(path: &Path) -> &'static str {
    match path.extension().and_then(|e| e.to_str()) {
        Some("html") => "text/html; charset=utf-8",
        Some("js") => "text/javascript",
        Some("css") => "text/css; charset=utf-8",
        Some("woff2") => "font/woff2",
        Some("wasm") => "application/wasm",
        Some("json") => "application/json",
        Some("webmanifest") => "application/manifest+json",
        Some("png") => "image/png",
        Some("svg") => "image/svg+xml",
        Some("txt") => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

pub fn serve(root: &Path, port: u16) -> Result<()> {
    let listener = TcpListener::bind(("127.0.0.1", port))
        .with_context(|| format!("listening on port {port}"))?;
    println!("http://localhost:{port}/");
    for stream in listener.incoming() {
        let (root, stream) = (root.to_path_buf(), stream?);
        thread::spawn(move || match respond(&root, stream) {
            // Browsers drop connections whenever a page reloads.
            Err(e) if !matches!(e.kind(), ConnectionReset | ConnectionAborted | BrokenPipe) => {
                eprintln!("{e}")
            }
            _ => {}
        });
    }
    Ok(())
}

fn respond(root: &Path, stream: TcpStream) -> io::Result<()> {
    stream.set_nodelay(true)?;
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut out = stream;
    let mut request = String::new();
    while reader.read_line(&mut request)? > 0 {
        let mut header = String::new();
        while reader.read_line(&mut header)? > 2 {
            header.clear();
        }
        let mut words = request.split_whitespace();
        let (method, target) = (words.next().unwrap_or(""), words.next().unwrap_or("/"));
        let rel = target.split(['?', '#']).next().unwrap_or("");
        let mut path = root.join(rel.trim_start_matches('/'));
        if path.is_dir() {
            path.push("index.html");
        }
        let file = match rel.split('/').any(|c| c == "..") {
            true => None,
            false => fs::File::open(&path).ok().filter(|_| path.is_file()),
        };
        match file {
            Some(mut f) => {
                let ty = content_type(&path);
                let len = f.metadata()?.len();
                out.write_all(
                    format!("HTTP/1.1 200 OK\r\nContent-Type: {ty}\r\nContent-Length: {len}\r\nCache-Control: no-cache\r\n\r\n")
                        .as_bytes(),
                )?;
                if method == "GET" {
                    io::copy(&mut f, &mut out)?;
                }
            }
            None => out.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")?,
        }
        request.clear();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    type Manifest = (usize, Vec<Blob>, Vec<(String, usize, usize)>, usize);

    fn fixture(name: &str) -> Result<(PathBuf, [PathBuf; 4])> {
        let dir = std::env::temp_dir().join(format!("fw-{name}-{}", std::process::id()));
        let [web, data, cache, out] = ["web", "input", "cache", "site"].map(|name| dir.join(name));
        for path in [&web, &data, &cache.join("home")] {
            fs::create_dir_all(path)?;
        }
        for name in PAGE.into_iter().chain(["sw.js", "notes"]) {
            fs::write(web.join(name), name)?;
        }
        fs::write(dir.join("game.js"), "original")?;
        fs::write(dir.join("game.wasm"), "wasm")?;
        fs::write(dir.join("image.bin"), "image")?;
        Ok((dir, [web, data, cache, out]))
    }

    #[test]
    fn startup_precedes_variants_and_background_even_with_shared_files() -> Result<()> {
        let (dir, [web, data, cache, out]) = fixture("packs")?;
        for (path, bytes) in [
            ("core/info.json", "info"),
            ("base/data.lua", "lua"),
            ("base/menu-simulations/tutorial.lua", "script"),
            ("base/copy", "info"),
            ("base/locale/fr/base.cfg", "fr"),
            ("core/locale/es/core.cfg", "es"),
            ("core/locale/fr/core.cfg", "fr2"),
            ("core/fonts/optional.ttf", "font"),
            ("base/menu-simulations/other.zip", "other"),
            ("base/graphics/sprite.png", "later"),
        ] {
            let path = data.join(path);
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, bytes)?;
        }
        for n in 0..400 {
            fs::write(data.join(format!("duplicate-{n}")), "info")?;
        }
        let size = START_PACK + 1;
        File::create(data.join("large"))?.set_len(size)?;
        fs::write(
            cache.join("reads.txt"),
            "core/info.json\nlarge\nbase/data.lua\nbase/menu-simulations/other.zip\n",
        )?;
        let build = || site(&web, &data, &dir.join("game.js"), None, None, &cache, &out);
        build()?;
        let (count, packs, seeds, startup): Manifest =
            serde_json::from_slice(&fs::read(out.join("packs.json"))?)?;
        assert_eq!((count, startup), (7, 3));
        assert!(seeds.is_empty());
        assert_eq!(packs[1].1 as u64, size);
        for (i, text) in [
            (0, "info"),
            (2, "luascript"),
            (3, "esfrfr2"),
            (4, "other"),
            (5, "font"),
            (6, "later"),
        ] {
            assert_eq!(
                fs::read(out.join("data").join(&packs[i].2))?,
                text.as_bytes()
            );
        }
        let list = fs::read_to_string(out.join("data.txt"))?;
        assert!(
            list.lines()
                .any(|line| line.ends_with(" base/copy") && line.starts_with("0000000000000000 "))
        );
        let packed = format!("data/{}.gz", digest(list.as_bytes()));
        assert!(fs::read_to_string(out.join("sw.js"))?.contains(&packed));
        let mut decoded = String::new();
        flate2::read::GzDecoder::new(File::open(out.join(packed))?).read_to_string(&mut decoded)?;
        assert_eq!(decoded, list);
        fs::write(data.join("base/graphics/sprite.png"), "changed")?;
        build()?;
        let (_, updated, _, _): Manifest =
            serde_json::from_slice(&fs::read(out.join("packs.json"))?)?;
        assert_eq!(packs[..6], updated[..6]);
        assert_ne!(packs[6], updated[6]);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn decoded_sounds_use_original_offsets_and_separate_packs() -> Result<()> {
        let (dir, [web, data, cache, out]) = fixture("sounds")?;
        let bank = data.join("base/sound/world/semi-persistent");
        fs::create_dir_all(bank.join("nested"))?;
        for (name, bytes) in [
            ("a.ogg", "aaa"),
            ("b.ogg", "bbbb"),
            ("skip.ogg", "xxxxx"),
            ("c.ogg", "other1"),
            ("d.ogg", "other2"),
            ("nested/e.ogg", "ignored"),
        ] {
            fs::write(bank.join(name), bytes)?;
        }
        fs::write(data.join("base/first"), "head")?;
        fs::write(data.join("base/copy"), "aaa")?;
        fs::write(cache.join("reads.txt"), "base/first\nbase/copy\n")?;
        fs::write(cache.join("home/seed"), "template")?;
        let decoder = dir.join("decode.js");
        let build = |decode| {
            site(
                &web,
                &data,
                &dir.join("game.js"),
                None,
                decode,
                &cache,
                &out,
            )
        };
        build(None)?;
        let listing = fs::read(out.join("data.txt"))?;
        let read = || fs::read(out.join("packs.json"));
        let original = read()?;
        let (count, blobs, _, startup): Manifest = serde_json::from_slice(&original)?;

        fs::write(
            &decoder,
            r#"
const fs = require("node:fs"), path = require("node:path");
const [flag, ...args] = process.argv.slice(2);
if (flag !== "--decode-sounds" || args.length !== 6 || !args.every(path.isAbsolute)) process.exit(1);
for (let i = 0; i < args.length; i += 2) {
  const bytes = fs.readFileSync(args[i]);
  if (bytes.length !== 5) fs.writeFileSync(args[i+1], Buffer.alloc((bytes.length - 2) * 8, bytes[0]));
}
"#,
        )?;
        build(Some(&decoder))?;
        assert_eq!(fs::read(out.join("data.txt"))?, listing);
        let manifest: serde_json::Value = serde_json::from_slice(&read()?)?;
        assert_eq!(manifest[0], count + 1);
        assert_eq!(
            manifest[2],
            serde_json::json!([["seed", count + 1, count + 2]])
        );
        assert_eq!(manifest[3], startup);
        assert_eq!(
            manifest[4],
            serde_json::json!([[3, 0, 4, 8, count, 0], [4, 1, 0, 16, count, 8]])
        );
        let packs: Vec<Blob> = serde_json::from_value(manifest[1].clone())?;
        assert_eq!(packs[..count], blobs[..count]);
        assert_eq!(
            fs::read(out.join("data").join(&packs[count].2))?,
            b"aaaaaaaabbbbbbbbbbbbbbbb"
        );
        assert_eq!(packs[count + 1], blobs[count]);

        fs::write(&decoder, "")?;
        build(Some(&decoder))?;
        assert_eq!(read()?, original);
        assert!(!out.join("data").join(&packs[count].2).exists());
        fs::write(
            &decoder,
            r#"require("node:fs").writeFileSync(process.argv[4], "partial")"#,
        )?;
        assert!(build(Some(&decoder)).is_err());
        assert_eq!(fs::read_dir(&cache)?.count(), 2);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn decoded_frames_stop_at_pack_boundaries() -> Result<()> {
        let (dir, [_, _, cache, _]) = fixture("pcm")?;
        let decoder = dir.join("decode.js");
        fs::write(
            &decoder,
            r#"
const fs = require("node:fs");
for (let i = 4; i < process.argv.length; i += 2) {
  const out = fs.openSync(process.argv[i], "wx");
  fs.ftruncateSync(out, i === 12 ? 8 : 16 << 20);
  fs.closeSync(out);
}
"#,
        )?;
        let inputs = (1..=5).map(|n| (n, Some((decoder.clone(), 0)))).collect();
        let mut packs = Vec::new();
        let sounds = decode(&decoder, &cache, inputs, &mut packs)?;
        assert_eq!(&sounds.rows[3][3..], &[MAX_PCM, 0, PACK - MAX_PCM]);
        assert_eq!(&sounds.rows[4][3..], &[8, 1, 0]);
        assert_eq!(packs.len(), 2);
        drop(sounds);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn rebuild_refreshes_module_and_only_packages_page_files() -> Result<()> {
        let (dir, [web, data, cache, out]) = fixture("site")?;
        fs::write(data.join("first"), "one")?;
        fs::write(data.join("second"), "two")?;
        fs::write(data.join("copy"), "one")?;
        fs::write(cache.join("reads.txt"), "second\nfirst\n")?;
        fs::write(cache.join("home").join("atlas"), "sprites")?;
        let module = dir.join("game.js");
        let build = || site(&web, &data, &module, None, None, &cache, &out);
        assert_eq!(build()?.unique, 2);
        let (count, packs, seeds, startup): Manifest =
            serde_json::from_slice(&fs::read(out.join("packs.json"))?)?;
        assert_eq!(count, 1);
        assert_eq!(startup, 1);
        assert_eq!(seeds, [("atlas".to_owned(), 1, 2)]);
        assert_eq!(fs::read(out.join("data").join(&packs[0].2))?, b"twoone");
        assert_eq!(packs[0].0, digest(b"twoone"));
        let list = fs::read_to_string(out.join("data.txt"))?;
        let positions: Vec<_> = list.lines().map(|line| &line[..16]).collect();
        assert_eq!(
            positions,
            ["0000000000000000", "0000000000000003", "0000000000000003"]
        );
        let worker = fs::read_to_string(out.join("sw.js"))?;
        assert!(out.join("loader.js").exists() && worker.contains("loader.js"));
        assert!(!out.join("notes").exists() && !worker.contains("notes"));
        fs::write(&module, "changed")?;
        assert_eq!(fs::read_to_string(out.join("game.js"))?, "original");
        let hash = hash(&module)?;
        fs::hard_link(&module, out.join("data/1.part"))?;
        assert_eq!(build()?.added, 1);
        assert_eq!(fs::read_to_string(out.join("game.js"))?, "changed");
        let updated = fs::read_to_string(out.join("sw.js"))?;
        assert_ne!(worker, updated);
        assert!(updated.contains(&format!("data/{hash}")));
        assert_eq!(build()?.added, 0);
        let wide = dir.join("wide");
        fs::create_dir(&wide)?;
        fs::write(wide.join("image.bin"), "image")?;
        fs::write(wide.join("wide.js"), "wide")?;
        fs::write(wide.join("wide.wasm"), "wasm64")?;
        let dual = || {
            site(
                &web,
                &data,
                &module,
                Some(&wide.join("wide.js")),
                None,
                &cache,
                &out,
            )
        };
        assert_eq!(dual()?.added, 2);
        let worker = fs::read_to_string(out.join("sw.js"))?;
        assert!(worker.contains(&digest(b"wasm64")) && worker.contains(&digest(b"wasm")));
        fs::write(wide.join("image.bin"), "different")?;
        assert!(dual().is_err());
        assert_eq!(worker, fs::read_to_string(out.join("sw.js"))?);
        assert_eq!(build()?.removed, 2);
        assert!(!out.join("game64.wasm").exists());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
