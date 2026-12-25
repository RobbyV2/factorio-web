use std::{collections::BTreeMap, fmt::Write, fs, path::Path};

use anyhow::{Context, Result, ensure};
use serde::Deserialize;

use crate::list;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

// tested-in-play: it ran in the game, nothing was compared.
const EVIDENCE: &str = "proven proven-in-part tested-in-all-cases tested-byte-for-byte tested-pixel-for-pixel \
    tested-by-checksum tested-by-planted-mistakes tested-with-random-waits tested-in-multiplayer tested-in-play";
// what gets faster or smaller
const GAIN: &str = "game-update drawing loading saving sound network download-size memory-use";
const MEANS: &str = "skips-work fewer-instructions several-threads reads-ahead merges-calls better-layout \
    done-at-build-time";
const PLACE: &str = "webgl2-only webgpu-only 64-bit-only needs-a-profile needs-8-workers";
// The game world stays the same even with these. Without them, so do the picture and what the game reads.
const DIFFERENCE: &str = "differs-in-unused-memory differs-in-draw-times differs-in-moment-of-saving \
    differs-in-moment-of-logging differs-in-sound-delay differs-in-distant-sprites";
// Nobody playing can tell, or a player can: that is off until asked for.
const RELAXED: &str = "safe-relaxed unsafe-relaxed";

#[derive(Deserialize)]
pub struct Entry {
    tags: Vec<String>,
    #[serde(default)]
    files: Vec<String>,
}

fn known(tags: &[String]) -> Result<()> {
    let all = [EVIDENCE, GAIN, MEANS, PLACE, DIFFERENCE, RELAXED].join(" ");
    let mut tags = tags.iter();
    tags.try_for_each(|t| {
        ensure!(all.split(' ').any(|a| a == t), "no tag {t} among {all}");
        Ok(())
    })
}

impl Entry {
    fn has(&self, group: &str) -> bool {
        group.split(' ').any(|g| self.tags.iter().any(|t| t == g))
    }

    fn check(&self) -> Result<()> {
        known(&self.tags)?;
        ensure!(self.has(EVIDENCE), "no tag for its evidence");
        ensure!(self.has(GAIN), "no tag for what gets faster or smaller");
        let relaxed = RELAXED.split(' ').filter(|r| self.has(r)).count();
        ensure!(
            relaxed == usize::from(self.has(DIFFERENCE)),
            "a tag for what differs goes with one of {RELAXED}"
        );
        ensure!(!self.files.is_empty(), "no files");
        let mut proof = false;
        for file in &self.files {
            let path = Path::new(ROOT).join(file);
            ensure!(path.exists(), "no file {file}");
            proof |= path.join("Proof.lean").is_file();
        }
        ensure!(
            proof == self.has("proven proven-in-part"),
            "a proof without its tag, or the tag without a proof"
        );
        Ok(())
    }
}

fn folders(dir: &str) -> Result<Vec<String>> {
    let mut paths = list(&Path::new(ROOT).join(dir))?;
    paths.retain(|p| p.is_dir());
    let names = paths.iter().map(|p| p.strip_prefix(ROOT));
    names
        .map(|p| Ok(p?.to_string_lossy().into_owned()))
        .collect()
}

/// Every optimization, the rules named by version, or what is wrong with one
pub fn read() -> Result<BTreeMap<String, Entry>> {
    let mut entries: BTreeMap<String, Entry> = toml::from_str(include_str!("optimizations.toml"))?;
    let rules = "crates/recomp/optimizations";
    for folder in folders(rules)?.iter().map(|v| folders(v)) {
        for folder in folder? {
            let text = fs::read_to_string(Path::new(ROOT).join(&folder).join("rule.toml"))
                .with_context(|| folder.clone())?;
            let mut entry: Entry = toml::from_str(&text).with_context(|| folder.clone())?;
            let name = folder[rules.len() + 1..].to_owned();
            entry.files.push(folder);
            entries.insert(name, entry);
        }
    }
    for (name, entry) in &entries {
        entry.check().with_context(|| name.clone())?;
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

/// A table of those that have all the given tags
pub fn table(tags: &[String]) -> Result<String> {
    known(tags)?;
    let mut entries = read()?;
    entries.retain(|_, e| tags.iter().all(|t| e.tags.contains(t)));
    let width = entries.keys().map(String::len).max().unwrap_or(0);
    let mut table = String::new();
    for (name, entry) in entries {
        writeln!(table, "{name:width$}  {}", entry.tags.join(" "))?;
    }
    Ok(table)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_entry_is_right() {
        read().unwrap();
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
            };
            let found = entry
                .check()
                .map_or_else(|e| e.to_string(), |()| String::new());
            assert!(
                found.contains(why) && found.is_empty() == why.is_empty(),
                "{tags}: {found}"
            );
        }
    }
}
