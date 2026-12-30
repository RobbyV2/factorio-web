use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use anyhow::{Context, Result, ensure};
use assets::unpack::{version, version_number};
use serde::{Deserialize, Serialize};

const CONFIG: &str = "versions.toml";

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Game {
    executable: String,
    translation: Option<[String; 4]>,
    rules: Option<BTreeSet<String>>,
}

pub struct Catalog {
    dir: PathBuf,
    config: String,
    games: BTreeMap<String, Game>,
    rules: BTreeSet<String>,
}

impl Catalog {
    pub fn load(dir: &Path) -> Result<Self> {
        let path = dir.join(CONFIG);
        let text =
            fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        Self::parse(dir, text).with_context(|| format!("loading {}", path.display()))
    }

    fn parse(dir: &Path, config: String) -> Result<Self> {
        let games: BTreeMap<String, Game> = toml::from_str(&config)?;
        let mut rules = BTreeSet::new();
        for path in super::list(dir)? {
            if path.is_dir() {
                ensure!(
                    path.join("rule.toml").is_file(),
                    "no rule.toml in {}",
                    path.display()
                );
                rules.insert(
                    path.strip_prefix(dir)?
                        .to_str()
                        .context("non-UTF-8 rule name")?
                        .to_owned(),
                );
            }
        }
        let mut executables = BTreeSet::new();
        for (version, game) in &games {
            ensure!(
                version_number(version).is_some(),
                "invalid game version {version}"
            );
            ensure!(
                executables.insert(&game.executable),
                "duplicate executable for {version}"
            );
            for hash in std::iter::once(&game.executable).chain(game.translation.iter().flatten()) {
                ensure!(
                    hash.len() == 64
                        && hash
                            .bytes()
                            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')),
                    "invalid digest for {version}"
                );
            }
            if let Some(names) = &game.rules
                && let Some(name) = names.difference(&rules).next()
            {
                anyhow::bail!("{version} lists missing rule {name}");
            }
        }
        Ok(Self {
            dir: std::path::absolute(dir)?,
            config,
            games,
            rules,
        })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn versions(&self) -> impl Iterator<Item = &str> {
        self.games.keys().map(String::as_str)
    }

    pub fn newest(&self) -> Result<&str> {
        self.versions()
            .max_by_key(|v| version_number(v))
            .context("no configured game versions")
    }

    pub fn names(&self, version: &str) -> impl Iterator<Item = &str> {
        self.games
            .get(version)
            .into_iter()
            .flat_map(|game| game.rules.as_ref().unwrap_or(&self.rules))
            .map(String::as_str)
    }

    pub fn exact(&self, binary: &[u8]) -> Option<&str> {
        let hash = recomp::digest(binary);
        self.versions().find(|v| self.games[*v].executable == hash)
    }

    pub fn select(&self, binary: &[u8], path: &Path) -> Option<&str> {
        self.exact(binary).or_else(|| {
            let name = version(binary, &path.to_string_lossy())?;
            self.games.get_key_value(name).map(|(key, _)| key.as_str())
        })
    }

    pub fn for_game(&self, binary: &[u8], path: &Path) -> Result<Vec<u8>> {
        match self.select(binary, path) {
            Some(version) => self.bundle(version),
            None => Ok(Vec::new()),
        }
    }

    pub fn sources(&self, version: &str) -> Result<BTreeMap<String, String>> {
        let game = self.games.get(version).context("unknown game version")?;
        let mut files = BTreeMap::new();
        for name in self.names(version) {
            for path in super::list(&self.dir.join(name))? {
                let file = path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .context("non-UTF-8 rule file")?;
                if !matches!(file, "rule.toml" | "border" | "code")
                    && !matches!(
                        path.extension().and_then(|e| e.to_str()),
                        Some("h" | "c" | "cpp" | "hpp")
                    )
                {
                    continue;
                }
                files.insert(
                    format!("{name}/{file}"),
                    String::from_utf8(assets::read(&path)?)?,
                );
            }
        }
        // The installer verifies the same file map as the native translation.
        files.insert("executable".into(), format!("{}\n", game.executable));
        if let Some(record) = &game.translation {
            files.insert("translation".into(), record.join("\n") + "\n");
        }
        Ok(files)
    }

    pub fn bundle(&self, version: &str) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(&(version, self.sources(version)?))?)
    }

    fn save(&mut self) -> Result<()> {
        let path = self.dir.join(CONFIG);
        ensure!(
            fs::read_to_string(&path)? == self.config,
            "{} changed during translation",
            path.display()
        );
        let text = toml::to_string_pretty(&self.games)?;
        recomp::write_if_changed(&path, text.as_bytes())?;
        self.config = text;
        Ok(())
    }

    pub fn record(&mut self, version: &str, record: [String; 4]) -> Result<()> {
        let game = self
            .games
            .get_mut(version)
            .context("unknown game version")?;
        if game.translation.as_ref() == Some(&record) {
            return Ok(());
        }
        game.translation = Some(record);
        self.save()
    }

    pub fn add(&mut self, version: &str, binary: &[u8], applied: BTreeSet<String>) -> Result<()> {
        ensure!(
            !self.games.contains_key(version),
            "{version} already configured"
        );
        ensure!(
            self.exact(binary).is_none(),
            "executable already configured"
        );
        // Freeze older selections before adding new rules to the shared directory.
        for game in self.games.values_mut() {
            game.rules.get_or_insert_with(|| self.rules.clone());
        }
        self.games.insert(
            version.into(),
            Game {
                executable: recomp::digest(binary),
                translation: None,
                rules: (applied != self.rules).then_some(applied),
            },
        );
        self.save()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_selects_flat_rules() -> Result<()> {
        let root = crate::tags::catalog()?;
        let first = recomp::digest(b"original");
        let next = recomp::digest(b"new");
        let config = format!(
            r#"
            ["3.0.9"]
            executable = "{first}"
            rules = ["lane"]
            ["3.0.10"]
            executable = "{next}"
            rules = []
        "#
        );
        let catalog = Catalog::parse(root.dir(), config)?;
        assert_eq!(catalog.newest()?, "3.0.10");
        let path = Path::new("factorio");
        let bundle = catalog.for_game(b"original", path)?;
        assert_eq!(bundle, catalog.for_game(b"other\x003.0.9\0", path)?);
        let (v, files): (String, BTreeMap<String, String>) = serde_json::from_slice(&bundle)?;
        assert_eq!(v, "3.0.9");
        assert_eq!(files["executable"], first + "\n");
        assert!(files.contains_key("lane/rule.toml"));
        assert!(!files.contains_key("lane/Proof.lean"));
        assert!(!files.contains_key(CONFIG));
        let known = catalog.for_game(b"new", path)?;
        assert!(!crate::choice::list(&known)?.contains_key("lane"));
        crate::chosen(&catalog, &known, b"new", "default -lane")?;
        assert!(crate::chosen(&catalog, &known, b"new", "default -typo").is_err());
        assert!(catalog.for_game(b"3.0.11\0", path)?.is_empty());
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_or_incomplete_versions() -> Result<()> {
        let root = crate::tags::catalog()?;
        let hash = recomp::digest(b"game");
        let text = format!("[\"1.2.3\"]\nexecutable = \"{hash}\"\n");
        for config in [
            text.replace(&hash, &hash.to_uppercase()),
            text.replace("1.2.3", "1.2"),
            format!("{text}rules = [\"missing\"]"),
            format!("{text}translation = [\"{hash}\"]"),
            format!("{text}[\"1.2.4\"]\nexecutable = \"{hash}\""),
        ] {
            assert!(Catalog::parse(root.dir(), config).is_err());
        }
        Ok(())
    }
}
