use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

#[derive(Clone, Deserialize)]
pub struct Entry {
    pub tags: Vec<String>,
    #[cfg(not(target_family = "wasm"))]
    #[serde(default)]
    pub files: Vec<String>,
    pub needs: Option<String>,
    #[serde(default)]
    pub switch: bool,
}

impl Entry {
    pub fn has(&self, group: &str) -> bool {
        group.split(' ').any(|g| self.tags.iter().any(|t| t == g))
    }

    fn group(&self) -> usize {
        let last = [
            "proven proven-in-part",
            "",
            "safe-relaxed",
            "unsafe-relaxed",
        ];
        last.iter().rposition(|g| self.has(g)).unwrap_or(1)
    }
}

pub type List = BTreeMap<String, Entry>;

pub fn general() -> Result<List> {
    Ok(toml::from_str(include_str!("optimizations.toml"))?)
}

pub fn list(bundle: &[u8]) -> Result<List> {
    let mut list = general()?;
    list.retain(|_, e| e.switch);
    let files = match bundle {
        [] => BTreeMap::new(),
        _ => serde_json::from_slice::<(String, BTreeMap<String, String>)>(bundle)?.1,
    };
    for (path, text) in files {
        if let Some(name) = path.strip_suffix("/rule.toml") {
            let entry: Entry = toml::from_str(&text).with_context(|| path.clone())?;
            ensure!(
                list.insert(name.to_owned(), entry).is_none(),
                "duplicate optimization {name}"
            );
        }
    }
    for (name, entry) in &list {
        ensure!(
            !GROUPS.iter().any(|g| g.0 == name),
            "reserved group name {name}"
        );
        let mut at = entry;
        let mut seen = BTreeSet::new();
        while let Some(other) = &at.needs {
            ensure!(seen.insert(other), "circular dependency at {other}");
            at = list
                .get(other)
                .with_context(|| format!("{name} needs {other}"))?;
            ensure!(
                entry.group() == UNSAFE || at.group() != UNSAFE,
                "{name} needs optional {other}"
            );
        }
    }
    Ok(list)
}

const PRESETS: [(&str, &str); 3] = [
    ("default", "Recommended"),
    ("all", "Everything"),
    ("none", "None"),
];
const GROUPS: [(&str, &str, &str); 4] = [
    (
        "proven",
        "Proven",
        "Mathematical proofs, in full or in part, and tests show that the game stays the same.",
    ),
    (
        "tested",
        "Tested",
        "Tested in the game, nearly all of them side by side with the original.",
    ),
    (
        "safe-relaxed",
        "No noticeable loss",
        "Something inside differs, such as memory or timing. Nobody playing can tell.",
    ),
    (
        "unsafe-relaxed",
        "Small losses for more speed",
        "For more speed, the game may show fewer details or update the picture and sound less often.",
    ),
];
const UNSAFE: usize = 3;

fn title(name: &str) -> String {
    let word = |w| match w {
        "gl" | "gpu" | "webgl2" => w.to_uppercase().replace("WEB", "Web"),
        "nan" => "NaN".to_owned(),
        _ => w.to_owned(),
    };
    capital(&name.split('-').map(word).collect::<Vec<_>>().join(" "))
}

fn capital(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map_or_else(String::new, |c| {
        c.to_uppercase().to_string() + chars.as_str()
    })
}

fn about(entry: &Entry) -> String {
    let mut parts = [const { Vec::new() }; 3];
    for tag in &entry.tags {
        let gain = match &tag[..] {
            "game-update" => "faster updates",
            "drawing" => "faster drawing",
            "loading" => "faster loading",
            "saving" => "faster saving",
            "sound" => "faster sound",
            "network" => "faster network",
            "download-size" => "smaller download",
            "memory-use" => "less memory",
            "webgl2-only" => "only with WebGL2",
            "webgpu-only" => "only with WebGPU",
            "64-bit-only" => "only with 64 bits",
            _ => "",
        };
        let words = tag.replace('-', " ");
        match words.split_once(' ') {
            _ if !gain.is_empty() => parts[0].push(gain.to_owned()),
            Some(("compiled", "only")) => parts[2].push("not yet tested in play".into()),
            Some(("needs" | "differs", _)) => parts[1].push(words),
            Some(("tested", how)) if parts[2].iter().any(|p| p.starts_with("tested")) => {
                parts[2].push(how.to_owned());
            }
            Some(("proven" | "tested", _)) => parts[2].push(words),
            None if tag == "proven" => parts[2].push(words),
            _ => {}
        }
    }
    if let Some(other) = &entry.needs {
        parts[1].push(format!("needs {}", title(other).to_lowercase()));
    }
    let sentences = parts.iter().filter(|p| !p.is_empty());
    let sentences = sentences.map(|p| capital(&p.join(", ")) + ".");
    sentences.collect::<Vec<_>>().join(" ")
}

#[derive(Serialize)]
pub struct Row {
    pub name: String,
    pub title: String,
    pub about: String,
    pub on: bool,
}

#[derive(Serialize)]
pub struct Group {
    #[serde(flatten)]
    pub row: Row,
    pub rows: Vec<Row>,
}

#[derive(Serialize)]
pub struct View {
    pub text: String,
    pub title: &'static str,
    pub presets: Vec<Row>,
    pub groups: Vec<Group>,
    pub note: String,
}

pub struct Choice<'a> {
    list: &'a List,
    on: BTreeSet<&'a str>,
    note: String,
    pub unknown: Vec<String>,
    everything: bool,
}

impl<'a> Choice<'a> {
    fn preset(list: &'a List, name: &str) -> Self {
        let on = list.iter().filter(|(_, e)| match name {
            "none" => false,
            "all" => true,
            _ => e.group() != UNSAFE,
        });
        let on = on.map(|(name, _)| name.as_str()).collect();
        Self {
            list,
            on,
            note: String::new(),
            unknown: Vec::new(),
            everything: name == "all",
        }
    }

    pub fn read(list: &'a List, text: &str) -> Self {
        let mut choice = Self::preset(list, "default");
        for word in text.split_whitespace() {
            let preset = match word {
                "0" => "none",
                "1" => "default",
                word => word,
            };
            let (sign, name) = word.split_at_checked(1).unwrap_or_default();
            let named = list
                .iter()
                .filter(|(n, e)| *n == name || GROUPS[e.group()].0 == name);
            let named: Vec<&str> = named.map(|(n, _)| n.as_str()).collect();
            let known = !named.is_empty() || GROUPS.iter().any(|g| g.0 == name);
            let before = choice.on.clone();
            choice.note.clear();
            if PRESETS.iter().any(|p| p.0 == preset) {
                choice.on = Self::preset(list, preset).on;
                choice.everything = preset == "all";
            } else if known && (sign == "+" || sign == "-") {
                named.iter().for_each(|n| choice.set(n, sign == "+"));
                let along = choice.on.symmetric_difference(&before);
                let along: Vec<_> = along
                    .filter(|n| !named.contains(n))
                    .map(|n| title(n))
                    .collect();
                if !along.is_empty() {
                    let on = if sign == "+" { "on" } else { "off" };
                    choice.note = format!("Also switched {on}: {}.", along.join(", "));
                }
            } else {
                choice.unknown.push(word.to_owned());
            }
        }
        if !choice.unknown.is_empty() {
            let words: Vec<_> = choice
                .unknown
                .iter()
                .map(|w| w.trim_start_matches(['+', '-']))
                .collect();
            choice.note = format!("This version has no {}.", words.join(", "));
        }
        choice
    }

    fn set(&mut self, name: &'a str, on: bool) {
        let list = self.list;
        if on {
            self.on.insert(name);
            let other = list[name]
                .needs
                .as_ref()
                .and_then(|n| list.get_key_value(n));
            if let Some((other, _)) = other {
                self.set(other, on);
            }
        } else {
            self.on.remove(name);
            let others = list
                .iter()
                .filter(|(_, e)| e.needs.as_deref() == Some(name));
            others.for_each(|(other, _)| self.set(other, on));
        }
    }

    pub fn off(&self) -> BTreeSet<String> {
        let off = self.list.keys().filter(|n| !self.on.contains(n.as_str()));
        off.cloned().collect()
    }

    pub fn text(&self) -> String {
        if self.everything && self.on.len() == self.list.len() {
            return "all".to_owned();
        }
        let texts = PRESETS.map(|(preset, _)| {
            let start = Self::preset(self.list, preset).on;
            let mut words = vec![preset.to_owned()];
            for (k, (group, ..)) in GROUPS.iter().enumerate() {
                let all = self.list.iter().filter(|(_, e)| e.group() == k);
                let all: Vec<&str> = all.map(|(n, _)| n.as_str()).collect();
                for (sign, from, to) in [('-', &start, &self.on), ('+', &self.on, &start)] {
                    let mut changed = all.clone();
                    changed.retain(|n| from.contains(n) && !to.contains(n));
                    match changed.len() {
                        n if n > 1 && n == all.len() => words.push(format!("{sign}{group}")),
                        _ => words.extend(changed.iter().map(|n| format!("{sign}{n}"))),
                    }
                }
            }
            words
        });
        let shortest = texts.into_iter().min_by_key(Vec::len);
        shortest.unwrap_or_default().join(" ")
    }

    pub fn view(&self, browser_bits: Option<u32>) -> View {
        let available = |entry: &Entry| match browser_bits {
            None => true,
            Some(bits) => {
                !entry.has("needs-a-profile site-only") && (bits != 32 || !entry.has("64-bit-only"))
            }
        };
        let text = self.text();
        let row = |name: &str, title: String, about: String, on: bool| Row {
            name: name.to_owned(),
            title,
            about,
            on,
        };
        let presets = PRESETS.iter();
        let presets =
            presets.map(|&(name, title)| row(name, title.into(), String::new(), text == name));
        let presets: Vec<Row> = presets.collect();
        let mut groups = Vec::new();
        for (k, &(name, title_of, about_of)) in GROUPS.iter().enumerate() {
            let entries = self.list.iter();
            let entries = entries.filter(|(_, e)| e.group() == k && available(e));
            let rows =
                entries.map(|(n, e)| row(n, title(n), about(e), self.on.contains(n.as_str())));
            let rows: Vec<Row> = rows.collect();
            if !rows.is_empty() {
                let on = rows.iter().all(|r| r.on);
                let row = row(name, title_of.into(), about_of.into(), on);
                groups.push(Group { row, rows });
            }
        }
        let preset = PRESETS.iter().find(|p| p.0 == text);
        View {
            text,
            title: preset.map_or("Custom", |p| p.1),
            presets,
            groups,
            note: self.note.clone(),
        }
    }
}

pub fn off(list: &List, text: &str, elsewhere: &BTreeSet<&str>) -> Result<BTreeSet<String>> {
    let mut choice = Choice::read(list, text);
    choice.unknown.retain(|word| {
        word.strip_prefix(['+', '-'])
            .is_none_or(|name| !elsewhere.contains(name))
    });
    ensure!(
        choice.unknown.is_empty(),
        "no optimization is named {}",
        choice.unknown.join(" or ")
    );
    Ok(choice.off())
}

// The link step uses the same choice, with no version-specific rules of its own.
pub fn linked(text: &str, name: &str) -> Result<bool> {
    Ok(Choice::read(&list(&[])?, text).on.contains(name))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn linking_uses_the_build_choice() {
        for name in ["static-branch-hints", "shared-cold-bodies"] {
            assert!(linked("default", name).unwrap());
            assert!(!linked("none", name).unwrap());
            assert!(!linked(&format!("all -{name}"), name).unwrap());
            assert!(linked(&format!("none +{name}"), name).unwrap());
        }
        assert!(linked("default -branch-hints", "shared-cold-bodies").unwrap());
    }

    fn entry(tags: &str, needs: &str) -> Entry {
        Entry {
            tags: tags.split(' ').map(str::to_owned).collect(),
            files: Vec::new(),
            needs: (!needs.is_empty()).then(|| needs.to_owned()),
            switch: true,
        }
    }

    fn list() -> List {
        let entries = [
            ("a", "proven", ""),
            ("b", "proven-in-part", "c"),
            ("c", "tested-in-play", ""),
            ("d", "tested-in-play", "b"),
            ("e", "proven safe-relaxed", ""),
            ("f", "tested-in-play unsafe-relaxed", "a"),
            ("g", "tested-in-play unsafe-relaxed", ""),
        ];
        let entries = entries.map(|(n, tags, needs)| (n.to_owned(), entry(tags, needs)));
        entries.into()
    }

    #[test]
    fn one_text_for_each_choice() {
        let plain = super::list(&[]).unwrap();
        assert_eq!(Choice::read(&plain, "all").text(), "all");
        let list = list();
        for (text, same) in [
            ("", "default"),
            ("1", "default"),
            ("0", "none"),
            ("default +unsafe-relaxed", "all"),
            ("all -f -g", "default"),
            ("default +f", "default +f"),
            ("all -unsafe-relaxed -a", "default -a"),
            // d needs b, and b needs c
            ("default -c", "default -b -tested"),
            ("none +d", "default -a -e"),
            ("default -a +f", "default +f"),
            ("default +f -a", "default -a"),
            ("none +e", "none +e"),
        ] {
            let choice = Choice::read(&list, text);
            assert!(choice.unknown.is_empty(), "{text}");
            assert_eq!(choice.text(), same, "{text}");
        }
        for all in 0..1 << list.len() {
            let names = list.keys().enumerate().filter(|(i, _)| all >> i & 1 != 0);
            let words = names.map(|(_, n)| format!(" +{n}")).collect::<String>();
            let choice = Choice::read(&list, &format!("none{words}"));
            let text = choice.text();
            assert_eq!(Choice::read(&list, &text).on, choice.on, "{text}");
        }
    }

    #[test]
    fn notes() {
        let list = list();
        let note = |text: &str| Choice::read(&list, text).view(None).note;
        assert_eq!(note("none +d"), "Also switched on: B, C.");
        assert_eq!(note("default -c"), "Also switched off: B, D.");
        assert_eq!(note("default -c +c"), "");
        assert_eq!(note("none +tested"), "Also switched on: B.");
        assert_eq!(note("none +d +y"), "This version has no y.");
        let choice = Choice::read(&list, "default -z a +a +proven");
        let unknown = choice.unknown.clone();
        assert_eq!(
            (choice.text().as_str(), unknown),
            ("default", vec!["-z".into(), "a".into()])
        );
        let elsewhere = BTreeSet::from(["a", "z"]);
        assert!(off(&list, "-z +z", &elsewhere).unwrap().contains("f"));
        for word in ["a", "--a", "+-z", "z"] {
            assert!(off(&list, word, &elsewhere).is_err(), "{word}");
        }
        let error = off(&list, "-z", &BTreeSet::new()).unwrap_err().to_string();
        assert_eq!(error, "no optimization is named -z");
    }

    #[test]
    fn browser_lists_rules_compiled_from_the_archive() {
        let files = BTreeMap::from([("generated/rule.toml", "tags = ['done-at-build-time']")]);
        let bundle = serde_json::to_vec(&("game", files)).unwrap();
        let list = super::list(&bundle).unwrap();
        let choice = Choice::read(&list, "default");
        let shown = |bits, name: &str| {
            choice
                .view(bits)
                .groups
                .iter()
                .flat_map(|g| &g.rows)
                .any(|r| r.name == name)
        };
        assert!(shown(Some(32), "generated"));
        assert!(!shown(Some(32), "background-save"));
        assert!(shown(Some(64), "background-save"));
        assert!(!shown(Some(64), "recorded-sprites"));
        assert!(shown(None, "recorded-sprites"));
    }

    #[test]
    fn invalid_requirements() {
        let rules = |needs: &str| {
            let text = format!("tags = []\nneeds = '{needs}'");
            let files = BTreeMap::from([("a/rule.toml", text)]);
            let bundle = serde_json::to_vec(&("test", files)).unwrap();
            super::list(&bundle).err().unwrap().to_string()
        };
        assert!(rules("a").contains("circular"));
        assert!(rules("missing").contains("needs missing"));
    }

    #[test]
    fn tags_as_sentences() {
        let tags = "proven-in-part tested-byte-for-byte tested-in-multiplayer game-update memory-use skips-work \
            needs-8-workers safe-relaxed differs-in-unused-memory";
        assert_eq!(title("one-nan-test-on-webgl2"), "One NaN test on WebGL2");
        assert_eq!(
            about(&entry(tags, "the-other")),
            "Faster updates, less memory. Needs 8 workers, differs in unused memory, needs the other. \
             Proven in part, tested byte for byte, in multiplayer."
        );
    }
}
