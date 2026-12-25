use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use anyhow::{Context, Result, anyhow, ensure};
use serde::{Deserialize, de::IgnoredAny};
use sha2::{Digest, Sha256};
use yaxpeax_arm::armv8::a64::{Opcode::*, Operand::PCOffset};

use crate::{
    Program,
    lift::{Env, LOAD_BASE},
    sem::Needs,
};

// A rule.toml, for code written against the text `Named` gives a function
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    // for crates/fw/src/tags.rs
    #[serde(default, rename = "tags")]
    _tags: IgnoredAny,
    // C++ whose hook_<symbol> and wrap_<symbol> stand for functions below as those of the runtime do
    replace: Option<String>,
    // the replacement without which this rule's edits would be wrong
    needs: Option<String>,
    // everything the rule relies on, with the digest of each text
    functions: BTreeMap<String, String>,
    #[serde(default)]
    edit: Vec<Edit>,
    #[serde(default)]
    copy: Vec<Copy>,
}

// The emitted C of one of the functions, for the word COPIES of the replacement. There it is `call<address>`, as is what it
// calls, and it stores with PUT.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Copy {
    function: String,
    #[serde(default)]
    change: Vec<Change>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    old: String,
    new: String,
    // how often the old text is there
    #[serde(default = "once")]
    times: usize,
}

fn once() -> usize {
    1
}

// The part of a replacement that runs updates on several threads
const AHEAD: [&str; 2] = ["#include \"ahead.h\"\n", include_str!("ahead.h")];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edit {
    // needed where the rule lists several functions
    function: Option<String>,
    // The offset of an instruction. The insertion goes behind its C, or before it but behind its label, where every jump
    // to it passes. 0 is the start of the body.
    at: u64,
    #[serde(default)]
    before: bool,
    // C or the file it is in
    insert: String,
}

/// What was written against the code of one version of the game: `optimizations/<version>/`
#[derive(Default)]
pub struct Optimizations {
    version: String,
    exact: bool,
    // the digest of the translation without a profile that `just verify` checked
    checked: Option<String>,
    rules: BTreeMap<String, Rule>,
}

/// The C of an edit that applies, with its addresses. It goes behind the C of the instruction `at`, or before it but
/// behind its label.
pub struct Insert {
    pub rule: String,
    pub at: u64,
    pub before: bool,
    pub text: String,
}

/// The rules that apply, why others do not, and the text each was compared with
#[derive(Default)]
pub struct Report {
    version: String,
    pub inserts: Vec<Insert>,
    pub checked: Option<String>,
    pub applied: BTreeSet<String>,
    pub left: BTreeMap<String, String>,
    pub texts: BTreeMap<String, String>,
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.version.is_empty() {
            return write!(f, "none");
        }
        let (applied, left) = (self.applied.len(), self.left.len());
        write!(f, "{}: {applied} of {} apply", self.version, applied + left)?;
        let mut left = self.left.iter();
        left.try_for_each(|(rule, why)| write!(f, "\n  {rule}: {why}"))
    }
}

pub fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

impl Optimizations {
    /// `bundle` is JSON: the version, and the files of its folder by path, such as lane/rule.toml
    pub fn new(bundle: &[u8], program: &[u8]) -> Result<Self> {
        let (version, files): (_, BTreeMap<String, String>) = serde_json::from_slice(bundle)?;
        let mut rules = BTreeMap::new();
        for (path, text) in &files {
            let Some(name) = path.strip_suffix("/rule.toml") else {
                continue;
            };
            let mut rule: Rule = toml::from_str(text).with_context(|| path.clone())?;
            ensure!(
                rule.replace.is_none() != rule.edit.is_empty(),
                "{path} needs either edits or a replacement"
            );
            let file = |file: &str| files.get(&format!("{name}/{file}"));
            let source = |code: &str| file(code).map_or(code, |s| s).to_owned();
            // the translator's own check of a read, in last_, span_ and pages_
            let read = format!("({})", crate::prefetch::condition!());
            let load = |code: &str| -> String {
                let code = source(code);
                let words = words(&code).into_iter();
                words
                    .map(|w| if w == "CAN_READ" { &read } else { w })
                    .collect()
            };
            rule.replace = (rule.replace).map(|code| load(&code).replace(AHEAD[0], AHEAD[1]));
            for edit in &mut rule.edit {
                edit.insert = load(&edit.insert);
            }
            rules.insert(name.to_owned(), rule);
        }
        let line = |file: &str| files.get(file).map(|s| s.trim().to_owned());
        let exact = line("executable").is_some_and(|s| s == digest(program));
        Ok(Self {
            version,
            exact,
            checked: line("translation").filter(|_| exact),
            rules,
        })
    }
}

// Runs of characters that make up a name or a number, and each other character by itself
fn words(text: &str) -> Vec<&str> {
    let part = |b: &u8| b.is_ascii_alphanumeric() || b"_$.".contains(b) || !b.is_ascii();
    let runs = text.as_bytes().chunk_by(|a, b| part(a) && part(b));
    runs.map(|w| str::from_utf8(w).unwrap()).collect()
}

fn hex(digits: &str) -> Option<u64> {
    u64::from_str_radix(digits, 16).ok()
}

fn number(word: &str) -> Option<u64> {
    let digits = word.trim_end_matches(['u', 'l']);
    digits.strip_prefix("0x").map_or(digits.parse().ok(), hex)
}

// The C of a function with names for addresses, so that it stays the same where only addresses change: L+<offset> for
// its labels, @+<offset> for the addresses of its code, @<symbol>, and G<n> in order of appearance for data without a
// symbol. What it loads from such read-only data follows the text.
#[derive(Default)]
struct Named {
    entry: u64,
    text: String,
    data: Vec<u64>,
}

impl Named {
    fn address(&mut self, p: &Program, a: u64) -> String {
        match p.located.range(..=a).next_back() {
            Some((&start, (_, name))) if a == start => format!("@{name}"),
            Some((&start, &(end, name))) if a < end => format!("@{name} + {}", a - start),
            _ => {
                let known = self.data.iter().position(|&d| d == a);
                let n = known.unwrap_or_else(|| {
                    self.data.push(a);
                    self.data.len() - 1
                });
                format!("G{n}")
            }
        }
    }

    // An address split into a page and an offset gets its name at the offset. The page is taken from the last write to
    // the register above; if code jumps in with another one, the digest only tells more functions apart.
    fn new(env: &Env, entry: u64, c: &str) -> Self {
        let code = entry..env.entries[&entry];
        let targets = code.clone().step_by(4).filter_map(|a| {
            let i = env.decode(a)?;
            match (i.opcode, i.operands[1]) {
                (ADR, PCOffset(off)) => Some((a.wrapping_add_signed(off), false)),
                (ADRP, PCOffset(off)) => Some(((a & !0xfff).wrapping_add_signed(off), true)),
                _ => None,
            }
        });
        let split: BTreeMap<u64, bool> = targets.collect();
        let mut named = Self {
            entry,
            ..Self::default()
        };
        let mut pages = [None; 31];
        let mut constants = BTreeSet::new();
        for line in c.split_inclusive('\n') {
            let words = words(line);
            let mut written = pages;
            for (i, &w) in words.iter().enumerate() {
                let back = |n| i.checked_sub(n).map_or("", |i| words[i]);
                let page = |register: &str| {
                    let n = register.strip_prefix('x')?.parse::<usize>().ok()?;
                    pages.get(n).map(|&page| (n, page))
                };
                let assigned = |i: usize| words.get(i..i + 3) == Some(&[" ", "=", " "]);
                let base = match back(2) {
                    "," => page(back(3)),
                    "+" => page(back(4)),
                    _ => None,
                };
                let name = match (w.split_once('_'), number(w), base) {
                    (Some((kind @ ("L" | "R" | "T" | "j"), a)), ..) if let Some(a) = hex(a) => {
                        format!("{kind}+{:x}", a.wrapping_sub(entry))
                    }
                    (Some((kind @ ("f" | "leaf" | "w"), a)), ..) if let Some(a) = hex(a) => {
                        format!("{kind}_{}", named.address(env.p, a))
                    }
                    // a store shows that this is no address of a constant
                    (_, Some(offset), Some((_, Some(page))))
                        if !assigned(i + 2) || env.p.constant(page + offset, 1).is_none() =>
                    {
                        let name = named.address(env.p, page + offset);
                        let bits = back(6).get(1..).and_then(|n| n.parse::<u64>().ok());
                        let read = bits.and_then(|n| env.p.constant(page + offset, n / 8));
                        if let Some(bytes) = read.filter(|_| back(8) == "MEM") {
                            constants.insert(format!("// {name} = {bytes:02x?}\n"));
                        }
                        name
                    }
                    (_, Some(a), _) if let Some(a) = a.checked_sub(LOAD_BASE) => {
                        let set = page(back(4)).filter(|_| back(2) == "=");
                        match (split.get(&a), set) {
                            (Some(true), Some((n, _))) => {
                                written[n] = Some(a);
                                "PAGE".into()
                            }
                            (Some(false), _) => named.address(env.p, a),
                            _ if code.contains(&a) || a == code.end => format!("@+{:x}", a - entry),
                            _ => w.into(),
                        }
                    }
                    _ => {
                        if let Some((n, _)) = page(w).filter(|_| assigned(i + 1)) {
                            written[n] = None;
                        }
                        w.into()
                    }
                };
                named.text.push_str(&name);
            }
            pages = written;
        }
        named.text.extend(constants);
        named
    }

    // Puts the addresses back into C written with the names.
    fn real(&self, p: &Program, c: &str) -> Result<String> {
        let mut out = String::with_capacity(c.len());
        let words = words(c);
        let mut words = words.iter().copied().peekable();
        while let Some(w) = words.next() {
            let relative = matches!(w, "L" | "@") && words.next_if_eq(&"+").is_some();
            let data = w.strip_prefix('G').and_then(|n| n.parse::<usize>().ok());
            let a = if relative {
                let a = words.next().and_then(hex).context("no offset after +")?;
                self.entry.wrapping_add(a)
            } else if w == "@" {
                let name = words.next().unwrap_or_default();
                p.unique(name)
                    .with_context(|| format!("no unique {name}"))?
            } else if let Some(&a) = data.and_then(|n| self.data.get(n)) {
                a
            } else {
                out.push_str(w);
                continue;
            };
            out += &match (w, relative) {
                ("L", _) => format!("L_{a:x}"),
                (_, true) => format!("{:#x}", LOAD_BASE + a),
                _ if out.ends_with('_') => format!("{a:x}"),
                _ => format!("{:#x}ull", LOAD_BASE + a),
            };
        }
        Ok(out)
    }
}

impl Edit {
    // The place in the text of the function at `entry`, given where the C of each instruction starts
    fn place(&self, entry: u64, starts: &BTreeMap<u64, usize>, text: &str) -> Option<usize> {
        let a = entry + self.at;
        let at = if self.before {
            let line = &text[*starts.get(&a)?..];
            let line = line.strip_prefix(&format!("L_{a:x}:")).unwrap_or(line);
            text.len() - line.strip_prefix("BARRIER; ").unwrap_or(line).len()
        } else if self.at == 0 {
            *starts.values().next()?
        } else {
            starts.get(&a)?;
            *starts.range(a + 1..).next()?.1
        };
        // Fused arithmetic puts several instructions into one block.
        let count = |c| text[..at].matches(c).count();
        (count('{') == count('}') + 1).then_some(at)
    }
}

// Around the C of an edit until its file is written
pub(crate) const INSERTED: [char; 2] = ['\u{1}', '\u{2}'];

pub(crate) struct Replacement {
    pub rule: String,
    pub code: String,
    // the name that takes the place of the function at each address
    pub hooks: BTreeMap<u64, String>,
}

impl Report {
    fn record<T>(&mut self, rule: &str, result: Result<T>) -> Option<T> {
        match &result {
            Ok(_) => _ = self.applied.insert(rule.to_owned()),
            Err(why) => _ = self.left.insert(rule.to_owned(), format!("{why:#}")),
        }
        result.ok()
    }
}

impl Rule {
    // The rule's functions, if each is still translated to the text the rule was written for
    fn compare(
        &self,
        env: &Env,
        read: &mut String,
        text: impl Fn(u64) -> String,
    ) -> Result<BTreeMap<u64, Named>> {
        let (mut found, mut why) = (BTreeMap::new(), Vec::new());
        for (symbol, expected) in &self.functions {
            match env.p.unique(symbol).filter(|a| env.entries.contains_key(a)) {
                Some(a) => {
                    let named = Named::new(env, a, &text(a));
                    let digest = digest(named.text.as_bytes());
                    if digest != *expected {
                        why.push(format!("now {symbol} = \"{digest}\""));
                    }
                    read.push_str(&named.text);
                    found.insert(a, named);
                }
                None => why.push(format!("not translated: {symbol}")),
            }
        }
        ensure!(why.is_empty(), "{}", why.join("\n    "));
        Ok(found)
    }
}

impl Optimizations {
    // A replacement depends on what its functions do, not on what their callers read, so it is settled before those
    // are translated.
    pub(crate) fn replacements(&self, env: &Env) -> (Vec<Replacement>, Report) {
        let mut found = Vec::new();
        let mut report = Report {
            version: self.version.clone(),
            checked: self.checked.clone(),
            ..Report::default()
        };
        for (name, rule) in &self.rules {
            let Some(code) = &rule.replace else { continue };
            let read = report.texts.entry(name.clone()).or_default();
            let text = |a| {
                let lifted = crate::sem::lift(env, a, false, None);
                lifted.stores.plain(&lifted.c)
            };
            let replacement = rule.compare(env, read, text).and_then(|_| {
                let mut hooks = BTreeMap::new();
                for word in words(code) {
                    if let Some(("hook" | "wrap", symbol)) = word.split_once('_') {
                        let a = env.p.unique(symbol);
                        let a = a.filter(|_| rule.functions.contains_key(symbol));
                        let a = a.with_context(|| format!("{word} is not for its functions"))?;
                        hooks.insert(a, word.to_owned());
                    }
                }
                ensure!(!hooks.is_empty(), "no hook_ or wrap_ in it");
                Ok(Replacement {
                    rule: name.clone(),
                    code: Named::default().real(env.p, code)?,
                    hooks,
                })
            });
            found.extend(report.record(name, replacement));
        }
        (found, report)
    }

    // The functions with edits, translated alike with and without a profile, and whether the inserted C names vector
    // registers, which then all have the vector type.
    pub(crate) fn edited(&self, env: &Env) -> BTreeMap<u64, bool> {
        let vector = |w: &str| (0..32).any(|n| w == format!("v{n}"));
        let mut found = BTreeMap::new();
        for rule in self.rules.values().filter(|r| r.replace.is_none()) {
            let mut code = rule.edit.iter().flat_map(|e| words(&e.insert));
            let vectors = code.any(vector);
            for a in rule.functions.keys().filter_map(|f| env.p.unique(f)) {
                *found.entry(a).or_default() |= vectors;
            }
        }
        let copies = self.rules.values().flat_map(|r| &r.copy);
        for a in copies.filter_map(|c| env.p.unique(&c.function)) {
            found.entry(a).or_default();
        }
        found
    }

    // Puts the copies into the replacements, from the texts without the marks between instructions.
    pub(crate) fn copy(
        &self,
        env: &Env,
        needs: &Needs,
        texts: &[String],
        replacements: &mut [Replacement],
    ) -> Result<()> {
        for replacement in replacements {
            let rule = &self.rules[&replacement.rule];
            let (mut heads, mut copies) = (String::new(), String::new());
            for Copy { function, change } in &rule.copy {
                let entry = env.p.unique(function);
                let entry = entry.filter(|_| rule.functions.contains_key(function));
                let entry = entry.with_context(|| format!("no digest of {function}"))?;
                let named = Named {
                    entry,
                    ..Named::default()
                };
                let mut text = texts[needs.index[&entry]].clone();
                for Change { old, new, times } in change {
                    let old = named.real(env.p, old)?;
                    let found = text.matches(&old).count();
                    ensure!(
                        found == *times,
                        "{}: {old:?} is {found} times in {function}, not {times}",
                        replacement.rule
                    );
                    text = text.replace(&old, &named.real(env.p, new)?);
                }
                for before in ["\n", "; ", ":"] {
                    text = text.replace(&format!("{before}MEM("), &format!("{before}PUT("));
                }
                let call = |a: u64| format!("call<{:#x}ull>", LOAD_BASE + a);
                let part = |w: &str| w.strip_prefix("f_").and_then(hex).map(call);
                let words = words(&text).into_iter();
                let text: String = words
                    .map(|w| part(w).map_or(Cow::Borrowed(w), Cow::Owned))
                    .collect();
                copies += &text.replace("\nvoid call<", "\ntemplate <> void call<");
                heads += &format!("template <> void {}(Ctx *);\n", call(entry));
            }
            replacement.code = replacement.code.replace("COPIES\n", &(heads + &copies));
        }
        Ok(())
    }

    // All places are those of the unedited texts, so rules can share a function.
    pub(crate) fn edit(
        &self,
        env: &Env,
        needs: &Needs,
        edited: impl Iterator<Item = u64>,
        texts: &mut [String],
        report: &mut Report,
    ) -> Result<()> {
        let mut starts = BTreeMap::new();
        for a in edited.filter(|a| needs.index.contains_key(a)) {
            let (mut text, mut places) = (String::new(), BTreeMap::new());
            for (i, part) in texts[needs.index[&a]].split('\0').enumerate() {
                match hex(part).filter(|_| i % 2 == 1) {
                    Some(a) => _ = places.insert(a, text.len()),
                    None => text.push_str(part),
                }
            }
            texts[needs.index[&a]] = text;
            starts.insert(a, places);
        }
        let image = LOAD_BASE..LOAD_BASE + env.p.end();
        let mut inserts = Vec::new();
        for (name, rule) in self.rules.iter().filter(|(_, r)| r.replace.is_none()) {
            let read = report.texts.entry(name.clone()).or_default();
            let text = |a| texts[needs.index[&a]].clone();
            let lacks = |other: &&String| !report.applied.contains(*other);
            let found = match rule.needs.as_ref().filter(lacks) {
                Some(other) => Err(anyhow!("needs {other}")),
                None => rule.compare(env, read, text),
            };
            let edits = found.and_then(|found| {
                let place = |edit: &Edit| {
                    let mut listed = rule.functions.keys();
                    let only = listed.next().filter(|_| listed.next().is_none());
                    let function = edit.function.as_ref().or(only);
                    let a = function.and_then(|f| env.p.unique(f));
                    let a = a.filter(|a| found.contains_key(a));
                    let a = a.context("an edit without one of the functions")?;
                    for w in words(&edit.insert) {
                        let named = number(w).is_none_or(|a| !image.contains(&a));
                        ensure!(named, "{w} may be an address, which needs its name");
                    }
                    let k = needs.index[&a];
                    let at = edit.place(a, &starts[&a], &texts[k]);
                    let at = at.with_context(|| format!("no statement ends at {:#x}", edit.at))?;
                    let text = found[&a].real(env.p, &edit.insert)?;
                    let (rule, a, before) = (name.clone(), a + edit.at, edit.before);
                    Ok((
                        k,
                        at,
                        Insert {
                            rule,
                            at: a,
                            before,
                            text,
                        },
                    ))
                };
                rule.edit.iter().map(place).collect::<Result<Vec<_>>>()
            });
            inserts.extend(report.record(name, edits).into_iter().flatten());
        }
        inserts.sort_by_key(|&(k, at, _): &(usize, usize, Insert)| (k, at));
        for (k, at, insert) in inserts.iter().rev() {
            let [open, close] = INSERTED;
            texts[*k].insert_str(*at, &format!("{open}{}{close}", insert.text));
        }
        report.inserts = inserts.into_iter().map(|(.., insert)| insert).collect();
        ensure!(
            !self.exact || report.left.is_empty(),
            "the translator's output changed for optimizations of this very executable\n{report}"
        );
        Ok(())
    }
}
