use std::{collections::BTreeSet, fmt::Write, fs, path::Path};

use anyhow::{Context, Result, ensure};

use crate::{catalog::Catalog, choice, choice::Entry, list};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const RULES: &str = "crates/recomp/optimizations";

// tested-in-play: it ran in the game, nothing was compared.
const EVIDENCE: &str = "proven proven-in-part tested-in-all-cases tested-byte-for-byte tested-pixel-for-pixel \
    tested-by-checksum tested-by-planted-mistakes tested-with-random-waits tested-in-multiplayer tested-in-play compiled-only";
// what gets faster or smaller
const GAIN: &str = "game-update drawing loading saving sound network download-size memory-use";
const MEANS: &str = "skips-work fewer-instructions several-threads reads-ahead merges-calls better-layout \
    done-at-build-time";
const PLACE: &str = "webgl2-only webgpu-only 64-bit-only site-only needs-a-profile needs-8-workers";
// The game world stays the same even with these. Without them, so do the picture and what the game reads.
const DIFFERENCE: &str = "differs-in-camera-motion differs-in-unused-memory differs-in-draw-times differs-in-moment-of-saving \
    differs-in-moment-of-logging differs-in-sound-delay differs-in-distant-sprites differs-in-distant-shadows-and-smoke \
    differs-in-smoothness-of-windows differs-in-smoothness-of-sounds differs-in-worker-scheduling";
// Nobody playing can tell, or a player can: that is off until asked for.
const RELAXED: &str = "safe-relaxed unsafe-relaxed";

fn known(tags: &[String]) -> Result<()> {
    let all = [EVIDENCE, GAIN, MEANS, PLACE, DIFFERENCE, RELAXED].join(" ");
    let mut tags = tags.iter();
    tags.try_for_each(|t| {
        ensure!(all.split(' ').any(|a| a == t), "no tag {t} among {all}");
        Ok(())
    })
}

fn check(entry: &Entry) -> Result<()> {
    known(&entry.tags)?;
    ensure!(entry.has(EVIDENCE), "no tag for its evidence");
    ensure!(entry.has(GAIN), "no tag for what gets faster or smaller");
    let relaxed = RELAXED.split(' ').filter(|r| entry.has(r)).count();
    ensure!(
        relaxed == usize::from(entry.has(DIFFERENCE)),
        "a tag for what differs goes with one of {RELAXED}"
    );
    ensure!(
        !entry.has("compiled-only") || entry.has("unsafe-relaxed"),
        "an untested optimization cannot be on by default"
    );
    ensure!(!entry.files.is_empty(), "no files");
    let mut proof = false;
    for file in &entry.files {
        let path = Path::new(ROOT).join(file);
        ensure!(path.exists(), "no file {file}");
        proof |= path.join("Proof.lean").is_file();
    }
    ensure!(
        proof == entry.has("proven proven-in-part"),
        "a proof without its tag, or the tag without a proof"
    );
    Ok(())
}

fn folders(dir: &str) -> Result<Vec<String>> {
    let mut paths = list(&Path::new(ROOT).join(dir))?;
    paths.retain(|p| p.is_dir());
    let names = paths.iter().map(|p| p.strip_prefix(ROOT));
    names
        .map(|p| Ok(p?.to_string_lossy().into_owned()))
        .collect()
}

pub fn catalog() -> Result<Catalog> {
    Catalog::load(&Path::new(ROOT).join(RULES))
}

pub fn entries(catalog: &Catalog) -> Result<choice::List> {
    let mut entries = choice::general()?;
    for version in catalog.versions() {
        for name in catalog.names(version) {
            let folder = catalog.dir().join(name);
            let text = fs::read_to_string(folder.join("rule.toml"))
                .with_context(|| folder.display().to_string())?;
            let mut entry: Entry =
                toml::from_str(&text).with_context(|| folder.display().to_string())?;
            entry.files.push(folder.to_string_lossy().into_owned());
            entry.switch = true;
            entries.insert(format!("{version}/{name}"), entry);
        }
    }
    for (name, entry) in &entries {
        check(entry).with_context(|| name.clone())?;
        if let Some(other) = &entry.needs {
            let beside = name.rsplit_once('/');
            let beside = beside.map_or(other.clone(), |(version, _)| format!("{version}/{other}"));
            ensure!(
                entries.contains_key(&beside),
                "{name} needs {other}, which is not there"
            );
        }
    }
    for part in folders("crates")? {
        let proofs = part + "/proof";
        if !Path::new(ROOT).join(&proofs).is_dir() {
            continue;
        }
        for proof in folders(&proofs)? {
            let named = entries.values().any(|e| e.files.contains(&proof));
            ensure!(named, "no optimization names {proof}");
        }
    }
    Ok(entries)
}

/// A table of those that have all the given tags: + is in the build of a choice, - is left out, and the others always are
pub fn table(tags: &[String], choice: &str) -> Result<String> {
    known(tags)?;
    let catalog = catalog()?;
    let mut entries = entries(&catalog)?;
    let names: Vec<String> = entries.keys().cloned().collect();
    let elsewhere = elsewhere(&names);
    let mut off = BTreeSet::new();
    for version in catalog.versions() {
        let list = choice::list(&catalog.bundle(version)?)?;
        for name in choice::off(&list, choice, &elsewhere)? {
            off.insert(format!("{version}/{name}"));
            off.insert(name);
        }
    }
    entries.retain(|_, e| tags.iter().all(|t| e.tags.contains(t)));
    let width = entries.keys().map(String::len).max().unwrap_or(0);
    let mut table = String::new();
    for (name, entry) in entries {
        let mark = match (entry.switch, off.contains(&name)) {
            (false, _) => ' ',
            (true, false) => '+',
            (true, true) => '-',
        };
        writeln!(table, "{mark} {name:width$}  {}", entry.tags.join(" "))?;
    }
    Ok(table)
}

/// The names without their version
pub fn elsewhere(names: &[String]) -> BTreeSet<&str> {
    let names = names.iter();
    names.filter_map(|n| Some(n.rsplit_once('/')?.1)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_entry_is_right() -> Result<()> {
        let catalog = catalog()?;
        let entries = entries(&catalog)?;
        for version in catalog.versions() {
            let list = choice::list(&catalog.bundle(version)?)?;
            for name in catalog.names(version) {
                let entry = &entries[&format!("{version}/{name}")];
                assert_eq!(entry.tags, list[name].tags);
                assert!(
                    entry
                        .files
                        .iter()
                        .any(|p| Path::new(p) == catalog.dir().join(name))
                );
            }
        }
        Ok(())
    }

    // A switch is a pass of the translator, or the runtime looks it up in one of the files.
    #[test]
    fn every_switch_is_in_the_code() {
        for (name, entry) in choice::general().unwrap() {
            let quoted = format!("= \"{name}\"");
            let read = |f: &String| fs::read_to_string(Path::new(ROOT).join(f)).unwrap_or_default();
            let runtime = ["crates/runtime/src/start.rs".to_owned()];
            let mut files = entry.files.iter().chain(&runtime);
            let found = recomp::is_pass(&name) || files.any(|f| read(f).contains(&quoted));
            assert_eq!(found, entry.switch, "{name}");
        }
    }

    #[test]
    fn wrong_entries_are_refused() {
        let (code, proof) = ("justfile", "crates/recomp/proof/table");
        for (tags, file, why) in [
            ("tested-in-play loading", code, ""),
            ("proven loading", proof, ""),
            ("tested-in-play loading fast", code, "no tag fast"),
            ("loading", code, "evidence"),
            ("tested-in-play", code, "faster or smaller"),
            ("tested-in-play loading", "justfiles", "no file"),
            ("proven loading", code, "without a proof"),
            ("tested-in-play loading", proof, "without its tag"),
            (
                "tested-in-play loading safe-relaxed differs-in-draw-times",
                code,
                "",
            ),
            ("tested-in-play loading safe-relaxed", code, "differs"),
            (
                "tested-in-play loading differs-in-draw-times",
                code,
                "differs",
            ),
            (
                "tested-in-play loading safe-relaxed unsafe-relaxed differs-in-draw-times",
                code,
                "differs",
            ),
        ] {
            let entry = Entry {
                tags: tags.split(' ').map(str::to_owned).collect(),
                files: vec![file.to_owned()],
                needs: None,
                switch: false,
            };
            let found = check(&entry).map_or_else(|e| e.to_string(), |()| String::new());
            assert!(
                found.contains(why) && found.is_empty() == why.is_empty(),
                "{tags}: {found}"
            );
        }
    }
}
