use crate::{ENOENT, fs};
use alloc::{borrow::Cow, collections::BTreeSet, string::String, vec::Vec};

// GPU compression reads every sprite back, which WebGL2 cannot do.
const DEFAULT: &str = include_str!("config.ini");
const REQUIRED: [&str; 3] = [
    "cache-sprite-atlas",
    "gpu-accelerated-compression",
    "gpu-accelerated-mipmap-compression",
];

crate::switches! { MIPMAPS = "mipmaps-compressed-on-the-gpu" }

fn defaults() -> Cow<'static, str> {
    let key = "gpu-accelerated-mipmap-compression=";
    match MIPMAPS.on() {
        true => DEFAULT.into(),
        false => (DEFAULT.replace(&[key, "true"].concat(), &[key, "false"].concat())).into(),
    }
}

pub(crate) fn install(file: &[u8]) -> Result<(), i32> {
    let defaults = defaults();
    let old = match fs::load(file) {
        Ok(old) => old,
        Err(ENOENT) => return fs::save(file, defaults.as_bytes(), false),
        Err(e) => return Err(e),
    };
    match update(&old) {
        Some(text) if text.as_bytes() == old => Ok(()),
        Some(text) => fs::save(file, text.as_bytes(), false),
        None => {
            if !old.is_empty() {
                fs::save(&[file, b".bak"].concat(), &old, false)?;
            }
            fs::save(file, defaults.as_bytes(), false)
        }
    }
}

// The game resets the whole file on a missing version or a duplicate.
fn update(old: &[u8]) -> Option<String> {
    let text = core::str::from_utf8(old).ok()?;
    let mut lines: Vec<_> = text.lines().collect();
    let version = lines
        .first()?
        .strip_prefix("; version=")?
        .parse::<u32>()
        .ok()?;
    if version == 0 || text.contains('\0') {
        return None;
    }
    let mut section = "";
    let mut graphics = None;
    let mut seen = BTreeSet::new();
    let defaults = defaults();
    let default = |key: &str| {
        defaults
            .lines()
            .find(|line| line.split_once('=').is_some_and(|(k, _)| k == key))
            .unwrap()
    };
    let mut required = REQUIRED.map(default);
    for (i, line) in lines.iter_mut().enumerate() {
        let s = line.trim();
        if s.is_empty() || s.starts_with(';') {
            continue;
        }
        if let Some(header) = s.strip_prefix('[') {
            section = header.strip_suffix(']')?.trim();
            if section.is_empty() || !seen.insert((section, "")) {
                return None;
            }
            if section == "graphics" {
                graphics = Some(i + 1);
            }
            continue;
        }
        let key = s.split_once('=')?.0.trim();
        if key.is_empty() || !seen.insert((section, key)) {
            return None;
        }
        if section == "graphics"
            && let Some(index) = REQUIRED.iter().position(|&k| k == key)
        {
            *line = core::mem::take(&mut required[index]);
        }
    }
    let at = graphics.unwrap_or_else(|| {
        lines.push("[graphics]");
        lines.len()
    });
    lines.splice(at..at, required.into_iter().filter(|l| !l.is_empty()));
    if !seen.contains(&("other", "cache-prototype-data")) {
        let value = default("cache-prototype-data");
        match lines.iter().position(|s| {
            s.trim()
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .map(str::trim)
                == Some("other")
        }) {
            Some(i) => lines.insert(i + 1, value),
            None => {
                let first = lines.iter().position(|s| s.trim().starts_with('['))?;
                lines.splice(first..first, ["[other]", value]);
            }
        }
    }
    if text.ends_with('\n') {
        lines.push("");
    }
    Some(lines.join(if text.contains("\r\n") { "\r\n" } else { "\n" }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_player_settings() {
        let input = "; version=13\r\n[sound]\r\nvolume=0.5\r\n[graphics]\r\n; cache-sprite-atlas=false\r\ngpu-accelerated-compression=true\r\n[input]\r\nvolume=+\r\n";
        let text = update(input.as_bytes()).unwrap();
        assert!(text.contains("[sound]\r\nvolume=0.5\r\n"));
        assert!(text.contains("; cache-sprite-atlas=false\r\n"));
        assert!(text.ends_with("[input]\r\nvolume=+\r\n"));
        assert!(text.contains("gpu-accelerated-compression=false\r\n"));
        assert!(text.contains("gpu-accelerated-mipmap-compression=true\r\n"));
        assert!(text.contains("cache-sprite-atlas=true\r\n"));
        assert_eq!(update(text.as_bytes()), Some(text));
        assert_eq!(update(DEFAULT.as_bytes()).as_deref(), Some(DEFAULT));
        let missing = update(b"; version=13\n[sound]\nvolume=0.5").unwrap();
        assert!(missing.contains("volume=0.5\n[graphics]\n"));
        assert_eq!(update(missing.as_bytes()), Some(missing));
    }

    #[test]
    fn seeds_prototypes_only_for_default_settings() {
        for (input, choice) in [
            ("[graphics]\n[other]\n; cache-prototype-data=false", true),
            ("[other]\ncache-prototype-data=false\n[graphics]", false),
            ("[graphics]\n[ other ]\ncache-prototype-data=true", true),
            ("[sound]\nvolume=1", true),
        ] {
            let text = update(std::format!("; version=13\n{input}\n").as_bytes()).unwrap();
            let active = text
                .lines()
                .filter(|s| s.starts_with("cache-prototype-data="))
                .collect::<Vec<_>>();
            assert_eq!(active, [std::format!("cache-prototype-data={choice}")]);
            assert_eq!(update(text.as_bytes()), Some(text));
        }
    }

    #[test]
    fn resets_malformed_settings() {
        for input in [
            "",
            "[graphics]",
            "; version=0",
            "; version=x",
            "; version=13\n[graphics",
            "; version=13\n[graphics]\n; a=1\n[graphics]",
            "; version=13\n[sound]\nx=1\nx=2",
            "; version=13\n[graphics]\nbroken",
            "; version=13\n[graphics]\n=1",
        ] {
            assert!(update(input.as_bytes()).is_none(), "{input:?}");
        }
    }

    #[test]
    fn replaces_bad_file_and_keeps_original() {
        let dir = std::env::temp_dir().join(std::format!("runtime-config-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let path = dir.join("config.ini");
        let file = path.as_os_str().as_encoded_bytes();
        install(file).unwrap();
        assert_eq!(fs::load(file).unwrap(), DEFAULT.as_bytes());
        assert_eq!(fs::save(file, b"other", true), Err(crate::EEXIST));
        fs::save(file, b"\xffbad", false).unwrap();
        install(file).unwrap();
        install(file).unwrap();
        assert_eq!(fs::load(file).unwrap(), DEFAULT.as_bytes());
        assert_eq!(
            std::fs::read(dir.join("config.ini.bak")).unwrap(),
            b"\xffbad"
        );
        std::fs::remove_dir_all(dir).unwrap();
    }
}
