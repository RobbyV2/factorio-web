use std::{fmt::Write, io::Read};

use anyhow::{Context, Result, bail, ensure};
use lzma_rust2::XzReader;
use serde_json::{Value, json};
use tar::{Archive, Entry};

use crate::proof::packing;

/// No file spans two packs.
pub const PACK: u64 = 64 << 20;
const PART: usize = 1 << 20;

type Out<'a> = dyn FnMut(&str, &[u8]) -> Result<()> + 'a;

const ICON: &str = "core/graphics/factorio-icon@2x.png";

fn open<R: Read>(archive: R) -> Archive<XzReader<R>> {
    Archive::new(XzReader::new(archive, false))
}

fn path(entry: &Entry<impl Read>) -> Result<String> {
    let path = entry.path()?;
    let path = path.to_str().context("a file name is not UTF-8")?;
    Ok(path.split_once('/').map_or("", |(_, p)| p).to_owned())
}

fn is_executable(path: &str) -> bool {
    path.starts_with("bin/") && path.ends_with("/factorio")
}

fn contents(entry: &mut Entry<impl Read>) -> Result<Vec<u8>> {
    let mut bytes = Vec::with_capacity(entry.size() as usize);
    entry.read_to_end(&mut bytes)?;
    Ok(bytes)
}

pub fn version_number(text: &str) -> Option<[u16; 3]> {
    let mut parts = text.splitn(3, '.');
    let mut next = || parts.next()?.parse().ok();
    Some([next()?, next()?, next()?])
}

// Libraries leave version strings of their own. Prefer a match in the archive name.
pub fn version<'a>(exe: &'a [u8], file_name: &str) -> Option<&'a str> {
    exe.split(|&b| b == 0)
        .filter(|s| (5..=17).contains(&s.len()))
        .filter_map(|s| {
            let v = str::from_utf8(s).ok()?;
            Some((v, version_number(v)?))
        })
        .max_by_key(|(v, numbers)| (file_name.contains(*v), *numbers))
        .map(|(v, _)| v)
}

/// The executable comes first in the archive.
pub fn identify(archive: impl Read, file_name: &str) -> Result<Value> {
    let mut archive = open(archive);
    for entry in archive.entries()?.take(16) {
        let mut entry = entry?;
        if !is_executable(&path(&entry)?) {
            continue;
        }
        let exe = contents(&mut entry)?;
        ensure!(exe.starts_with(b"\x7fELF"), "not a Linux executable");
        let arch = match exe.get(18..20) {
            Some([183, 0]) => "arm64",
            Some([62, 0]) => "x86-64",
            _ => "unknown",
        };
        let version = version(&exe, file_name);
        let headless = exe.split(|&b| b == 0).any(|s| s == b"headless");
        return Ok(json!({"arch": arch, "version": version, "headless": headless}));
    }
    bail!("no game executable at the start of the archive")
}

pub fn unpack(archive: impl Read, out: &mut Out) -> Result<()> {
    split(archive, PACK, out)
}

fn split(archive: impl Read, limit: u64, out: &mut Out) -> Result<()> {
    let (mut dirs, mut files) = (String::new(), String::new());
    let mut shaders = Vec::new();
    let mut pack = Vec::new();
    let mut index = 0u64;
    for entry in open(archive).entries()? {
        let mut entry = entry?;
        let path = path(&entry)?;
        if is_executable(&path) {
            let mut part = Vec::with_capacity(PART);
            while (&mut entry).take(PART as u64).read_to_end(&mut part)? > 0 {
                out("factorio", &part)?;
                part.clear();
            }
            out("factorio", &[])?;
            continue;
        }
        let Some(name) = path
            .strip_prefix("data/")
            .map(|p| p.trim_end_matches('/'))
            .filter(|p| !p.is_empty())
        else {
            continue;
        };
        ensure!(!name.contains('\n'), "{name:?} contains a newline");
        let (kind, size) = (entry.header().entry_type(), entry.size());
        if kind.is_dir() {
            writeln!(dirs, "{name}/")?;
            continue;
        }
        ensure!(kind.is_file(), "{name} is not a plain file");
        ensure!(size <= limit, "{name} is larger than a game data pack");
        if !packing::fits(pack.len() as u64, size, limit) {
            out("pack", &pack)?;
            pack.clear();
            index += 1;
        }
        let offset = pack.len();
        entry.read_to_end(&mut pack)?;
        let bytes = &pack[offset..];
        ensure!(bytes.len() as u64 == size, "{name} is cut short");
        let mtime = entry.header().mtime()? * 1000;
        writeln!(
            files,
            "{:016x} {size} {mtime} {name}",
            index << 32 | offset as u64
        )?;
        if name == ICON {
            out("icon.png", bytes)?;
        }
        if path.starts_with(crate::SHADERS) && crate::stage(name).is_some() {
            let source = str::from_utf8(bytes).with_context(|| path.clone())?;
            let file = name.rsplit('/').next().unwrap_or(name);
            shaders.push((file.to_owned(), source.to_owned()));
        }
    }
    ensure!(!shaders.is_empty(), "the archive has no game data");
    out("pack", &pack)?;
    out("shaders.c", crate::shaders(shaders)?.0.as_bytes())?;
    dirs.push_str(&files);
    out("data.txt", dirs.as_bytes())
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use lzma_rust2::{XzOptions, XzWriter};

    use super::*;

    const HEADLESS: &[u8] =
        b"\x7fELF\0\0\0\0\0\0\0\0\0\0\0\0\0\0\xb7\x00\x001.3.2\x002.1.25\0headless\0";
    const FULL: &[u8] = b"\x7fELF\0\0\0\0\0\0\0\0\0\0\0\0\0\0\x3e\x00\x001.3.2\x002.1.25\0";

    fn archive(files: &[(&str, &[u8])]) -> Result<Vec<u8>> {
        let mut tar = tar::Builder::new(Vec::new());
        for (path, bytes) in files {
            let mut header = tar::Header::new_gnu();
            header.set_mtime(1_700_000_000);
            header.set_mode(0o755);
            header.set_size(bytes.len() as u64);
            if path.ends_with('/') {
                header.set_entry_type(tar::EntryType::Directory);
            }
            tar.append_data(&mut header, path, *bytes)?;
        }
        let mut xz = XzWriter::new(Vec::new(), XzOptions::with_preset(1))?;
        xz.write_all(&tar.into_inner()?)?;
        Ok(xz.finish()?)
    }

    #[test]
    fn version_prefers_a_matching_name_then_the_largest_number() {
        let exe = b"2.10.1\x002.9.4\x001.2.3\0";
        assert_eq!(version(exe, "factorio_2.9.4.tar.xz"), Some("2.9.4"));
        assert_eq!(version(exe, ""), Some("2.10.1"));
        assert_eq!(version(exe, "game_3.0.0/bin/factorio"), Some("2.10.1"));
    }

    #[test]
    fn version_requires_three_numbers_in_the_executable() {
        let exe = b"\xff.2.3\x001.2\x001.2.3.4\x001.65536.0\x00v1.2.3\0";
        assert_eq!(version(exe, "factorio_1.2.3.tar.xz"), None);
    }

    #[test]
    fn the_executable_names_the_game() -> Result<()> {
        for (exe, arch, headless) in [(HEADLESS, "arm64", true), (FULL, "x86-64", false)] {
            let archive = archive(&[("factorio/bin/any/factorio", exe), ("factorio/data/", b"")])?;
            let game = identify(&archive[..], "renamed.tar.xz")?;
            let want = json!({"arch": arch, "version": "2.1.25", "headless": headless});
            assert_eq!(game, want);
        }
        assert!(identify(&archive(&[("photos/one", b"x")])?[..], "").is_err());
        assert!(identify(&b"not an archive"[..], "").is_err());
        Ok(())
    }

    #[test]
    fn data_is_packed_and_listed_as_a_site_lists_it() -> Result<()> {
        let large = vec![7; 98];
        let archive = archive(&[
            ("factorio/bin/arm64/factorio", FULL),
            ("factorio/data/", b""),
            ("factorio/data/core/", b""),
            ("factorio/data/core/info.json", b"info"),
            ("factorio/data/core/large", &large),
            ("factorio/data/core/graphics/factorio-icon@2x.png", b"png"),
            (
                "factorio/data/core/graphics/shaders/a.vert",
                b"#version 330\nvoid main() {}\n",
            ),
            ("factorio/data/core/graphics/shaders/a.vsh.cso", b"\xff\xfe"),
            ("factorio/config-path.cfg", b"skipped"),
        ])?;
        let mut made = Vec::new();
        split(&archive[..], 100, &mut |name, bytes| {
            made.push((name.to_owned(), bytes.to_vec()));
            Ok(())
        })?;
        assert_eq!(made.remove(1), ("factorio".to_owned(), Vec::new()));
        let names: Vec<_> = made.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            names,
            [
                "factorio",
                "pack",
                "pack",
                "icon.png",
                "pack",
                "shaders.c",
                "data.txt"
            ]
        );
        assert_eq!(
            (&made[0].1[..], &made[1].1[..], &made[3].1[..]),
            (FULL, &b"info"[..], &b"png"[..])
        );
        assert_eq!(
            (made[2].1.len(), made[4].1.len()),
            (large.len(), 3 + 28 + 2)
        );
        let list = str::from_utf8(&made[6].1)?;
        let time = 1_700_000_000_000u64;
        let large = large.len();
        assert_eq!(
            list,
            format!(
                "core/\n0000000000000000 4 {time} core/info.json\n0000000100000000 {large} {time} core/large\n\
                 0000000200000000 3 {time} core/graphics/factorio-icon@2x.png\n\
                 0000000200000003 28 {time} core/graphics/shaders/a.vert\n\
                 000000020000001f 2 {time} core/graphics/shaders/a.vsh.cso\n"
            )
        );
        Ok(())
    }
}
