use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write},
};

use anyhow::{Context, Result, anyhow, ensure};
use serde::{Deserialize, de::IgnoredAny};
use sha2::{Digest, Sha256};
use yaxpeax_arm::armv8::a64::{Opcode::*, Operand::PCOffset};

use crate::{
    Program,
    border::{self, Border},
    lift::{Env, LOAD_BASE, Lifted},
    profile::Profile,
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
    // the rule this one depends on
    needs: Option<String>,
    // everything the rule relies on, with the digest of each text
    functions: BTreeMap<String, String>,
    #[serde(default)]
    edit: Vec<Edit>,
    #[serde(default)]
    copy: Vec<Copy>,
    // the file that says which functions a helper runs copies of, and where both threads leave the known code
    border: Option<String>,
    #[serde(skip)]
    sides: Border,
    // Entry points whose emitted bodies the rule can run with an observing MEM.
    #[serde(default)]
    sample: Vec<String>,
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

impl Change {
    fn make(&self, p: &Program, named: &Named, function: &str, text: &mut String) -> Result<()> {
        let (old, times) = (named.real(p, &self.old)?, self.times);
        let found = text.matches(&old).count();
        ensure!(
            found == times,
            "{old:?} is {found} times in {function}, not {times}"
        );
        *text = text.replace(&old, &named.real(p, &self.new)?);
        Ok(())
    }
}

// The part of a replacement that runs updates on several threads
const AHEAD: [&str; 2] = ["#include \"ahead.h\"\n", include_str!("ahead.h")];
const BESIDE: [&str; 2] = ["#include \"beside.h\"\n", include_str!("beside.h")];

/// What replacements include, which calls the runtime by name as they do
pub const INCLUDED: [&str; 2] = [AHEAD[1], BESIDE[1]];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edit {
    // needed where the rule lists several functions
    function: Option<String>,
    // The matched function whose unnamed constants G0, G1, ... the edit uses.
    data_from: Option<String>,
    // The offset of an instruction. The insertion goes behind its C, or before it but behind its label, where every jump
    // to it passes. 0 is the start of the body.
    at: u64,
    #[serde(default)]
    before: bool,
    #[serde(default)]
    clock_gettime: bool,
    // C or the file it is in
    insert: String,
}

/// What was written against the code of one version of the game: `optimizations/<version>/`
#[derive(Default)]
pub struct Optimizations {
    version: String,
    exact: bool,
    // Unprofiled default and all, common C, and every rule source.
    checked: Option<Vec<String>>,
    pub(crate) sources: String,
    rules: BTreeMap<String, Rule>,
    // the optimizations left out, and the rules among them
    off: BTreeSet<String>,
    known: BTreeSet<String>,
    clock_runtime: Option<String>,
}

/// The C of an edit that applies, with its addresses. It goes behind the C of the instruction `at`, or before it but
/// behind its label.
pub struct Insert {
    pub rule: String,
    pub at: u64,
    pub before: bool,
    pub text: String,
    clock: Option<(u64, u64)>,
}

impl Insert {
    pub fn ordinary(rule: String, at: u64, before: bool, text: String) -> Self {
        Self {
            rule,
            at,
            before,
            text,
            clock: None,
        }
    }

    pub fn clock_call(&self, at: u64, target: u64) -> bool {
        self.clock == Some((at, target)) && self.before && self.at == at
    }
}

/// The rules that apply, why others do not, and the text each was compared with
#[derive(Default)]
pub struct Report {
    version: String,
    pub inserts: Vec<Insert>,
    pub checked: Option<Vec<String>>,
    pub applied: BTreeSet<String>,
    pub left: BTreeMap<String, String>,
    pub off: BTreeSet<String>,
    pub texts: BTreeMap<String, String>,
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (applied, left) = (self.applied.len(), self.left.len());
        match &self.version[..] {
            "" => write!(f, "no rules")?,
            version => write!(f, "{version}: {applied} of {} apply", applied + left)?,
        }
        if !self.off.is_empty() {
            let off: Vec<_> = self.off.iter().map(String::as_str).collect();
            write!(f, ", without {}", off.join(" "))?;
        }
        let mut left = self.left.iter();
        left.try_for_each(|(rule, why)| write!(f, "\n  {rule}: {why}"))
    }
}

pub fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

impl Optimizations {
    pub fn clock_runtime(&self) -> &str {
        self.clock_runtime.as_deref().unwrap_or("-")
    }

    pub fn runtime(&mut self, archive: &[u8]) -> Result<BTreeSet<String>> {
        self.clock_runtime = None;
        if self
            .rules
            .values()
            .flat_map(|r| &r.edit)
            .any(|e| e.clock_gettime)
        {
            crate::clock::check(archive)?;
            self.clock_runtime = Some(digest(archive));
        }
        crate::defined(archive)
    }

    /// `bundle` is JSON: the version, and the files of its folder by path, such as lane/rule.toml
    pub fn new(bundle: &[u8], program: &[u8]) -> Result<Self> {
        let (version, mut files): (_, BTreeMap<String, String>) = serde_json::from_slice(bundle)?;
        let mut rules = BTreeMap::new();
        for (path, text) in &files {
            let Some(name) = path.strip_suffix("/rule.toml") else {
                continue;
            };
            let mut rule: Rule = toml::from_str(text).with_context(|| path.clone())?;
            ensure!(
                rule.replace.is_some() || !rule.edit.is_empty(),
                "{path} has neither edits nor a replacement"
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
            rule.replace = rule.replace.map(|code| {
                let parts = [AHEAD, BESIDE].into_iter();
                parts.fold(load(&code), |code, [name, text]| code.replace(name, text))
            });
            if let Some(name) = &rule.border {
                ensure!(
                    rule.replace.is_some(),
                    "{path} has a border and no replacement"
                );
                rule.sides = Border::parse(&source(name)).with_context(|| name.clone())?;
            }
            for edit in &mut rule.edit {
                edit.insert = load(&edit.insert);
            }
            rules.insert(name.to_owned(), rule);
        }
        let exact = files.get("executable");
        let exact = exact.is_some_and(|s| s.trim() == digest(program));
        let checked = files.remove("translation").filter(|_| exact);
        let checked = checked.map(|s| Vec::from_iter(s.lines().map(str::to_owned)));
        Ok(Self {
            version,
            exact,
            checked,
            sources: digest(&serde_json::to_vec(&files)?),
            rules,
            ..Self::default()
        })
    }

    pub fn translate_browser(
        &self,
        p: &Program,
        out: &mut crate::lift::Out,
        runtime: &BTreeSet<String>,
        choice: &str,
    ) -> Result<crate::Stats> {
        let (text, base) = match self.checked.as_deref() {
            Some([default, all, base, sources]) => {
                ensure!(sources == &self.sources, "not the rules that were checked");
                match choice {
                    "default" => (Some(default), None),
                    "all" => (Some(all), None),
                    _ => (None, Some(base)),
                }
            }
            Some([default, base]) => ((choice == "default").then_some(default), Some(base)),
            Some(_) => anyhow::bail!("invalid translation record"),
            None => (None, None),
        };
        let check_base = base.is_some() || text.is_none();
        let stats = crate::lift::generate(p, out, false, runtime, None, self, check_base)?;
        if let Some(text) = text {
            ensure!(text == &stats.text, "not the translation that was checked");
        }
        if let Some(base) = base {
            ensure!(
                Some(base) == stats.base.as_ref(),
                "not the C that was checked"
            );
        }
        Ok(stats)
    }

    pub fn without(mut self, off: BTreeSet<String>) -> Self {
        let left = self.rules.extract_if(.., |name, _| off.contains(name));
        self.known = left.map(|(name, _)| name).collect();
        Self { off, ..self }
    }
}

// Runs of characters that make up a name or a number, and each other character by itself
pub(crate) fn words(text: &str) -> Vec<&str> {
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
        self.with_data(p, c, &self.data)
    }

    fn with_data(&self, p: &Program, c: &str, globals: &[u64]) -> Result<String> {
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
            } else if let Some(&a) = data.and_then(|n| globals.get(n)) {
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
            border::behind_label(text, *starts.get(&a)?, a)
        } else if self.at == 0 {
            *starts.values().next()?
        } else {
            starts.get(&a)?;
            *starts.range(a + 1..).next()?.1
        };
        between(text, at).then_some(at)
    }
}

// Fused arithmetic puts several instructions into one block.
fn between(text: &str, at: usize) -> bool {
    let count = |c| text[..at].matches(c).count();
    count('{') == count('}') + 1
}

// Around the C of an edit until its file is written
pub(crate) const INSERTED: [char; 2] = ['\u{1}', '\u{2}'];

pub(crate) struct Replacement {
    pub rule: String,
    pub code: String,
    // the name that takes the place of the function at each address
    pub hooks: BTreeMap<u64, String>,
    samples: BTreeMap<u64, String>,
}

impl Replacement {
    pub(crate) fn sample(
        &mut self,
        lifted: &BTreeMap<u64, Lifted>,
        profile: &Profile,
        needs: &Needs,
        texts: &[String],
    ) {
        if self.samples.is_empty() {
            return;
        }
        let mut pending = Vec::from_iter(self.samples.keys().copied());
        let mut selected = BTreeSet::from_iter(pending.iter().copied());
        let mut remaining = 2 << 20;
        let mut declarations = BTreeSet::new();
        while let Some(a) = pending.pop() {
            let body = &lifted[&a];
            declarations.extend(body.imports.iter().cloned());
            for &t in &body.callees {
                declarations.insert(format!("f_{t:x}"));
                let size = texts[needs.index[&t]].len();
                if size <= remaining && profile.hot(t) && selected.insert(t) {
                    remaining -= size;
                    pending.push(t);
                }
            }
        }
        let mut out = String::from("extern \"C\" {\n");
        for &a in &selected {
            writeln!(
                out,
                "#define f_{a:x} sample_{a:x}\n#define leaf_{a:x} sample_leaf_{a:x}"
            )
            .unwrap();
        }
        for name in declarations {
            writeln!(out, "void {name}(Ctx *);").unwrap();
        }
        for &a in &selected {
            out.push_str(&texts[needs.index[&a]].replace(INSERTED, ""));
        }
        for &a in &selected {
            writeln!(out, "#undef f_{a:x}\n#undef leaf_{a:x}").unwrap();
        }
        for (&a, name) in &self.samples {
            writeln!(
                out,
                "void f_{a:x}(Ctx *);\nvoid {name}(Ctx *c, Fn *) {{ visit(c, f_{a:x}, sample_{a:x}); }}"
            )
            .unwrap();
        }
        out.push_str("}\n");
        self.code = self.code.replace("SAMPLES\n", &out);
    }

    pub fn rename(&mut self, old: &str, new: &str) {
        let words = words(&self.code).into_iter();
        self.code = words.map(|w| if w == old { new } else { w }).collect();
    }
}

impl Report {
    fn record<T>(&mut self, rule: &str, result: Result<T>) -> Option<T> {
        match &result {
            Ok(_) => _ = self.applied.insert(rule.to_owned()),
            Err(why) => {
                self.applied.remove(rule);
                self.left.insert(rule.to_owned(), format!("{why:#}"));
            }
        }
        result.ok()
    }
}

impl Rule {
    fn vectors(&self) -> bool {
        let vector = |w: &str| (0..32).any(|n| w == format!("v{n}"));
        let mut code = self.edit.iter().flat_map(|e| words(&e.insert));
        code.any(vector)
    }

    // Compare before stores and replacements, independently of the other rules.
    fn compare(&self, env: &Env, read: &mut String) -> Result<BTreeMap<u64, Named>> {
        let (mut found, mut why) = (BTreeMap::new(), Vec::new());
        let (hot, edited) = match self.replace {
            Some(_) => (false, None),
            None => (true, Some(self.vectors())),
        };
        for (symbol, expected) in &self.functions {
            match env.p.unique(symbol).filter(|a| env.entries.contains_key(a)) {
                Some(a) => {
                    let lifted = crate::sem::lift(env, a, hot, edited);
                    let named = Named::new(env, a, &unmarked(&lifted.stores.plain(&lifted.c)).0);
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

    fn replacement(&self, env: &Env, name: &str, code: &str) -> Result<Replacement> {
        let mut hooks = BTreeMap::new();
        for word in words(code) {
            if let Some(("hook" | "wrap", symbol)) = word.split_once('_') {
                let a = env.p.unique(symbol);
                let a = a.filter(|_| self.functions.contains_key(symbol));
                let a = a.with_context(|| format!("{word} is not for its functions"))?;
                hooks.insert(a, word.to_owned());
            }
        }
        ensure!(!hooks.is_empty(), "no hook_ or wrap_ in it");
        let mut samples = BTreeMap::new();
        for symbol in &self.sample {
            ensure!(self.functions.contains_key(symbol), "no digest of {symbol}");
            let a = env.p.unique(symbol).context("missing sample entry")?;
            samples.insert(a, format!("wrap_{symbol}"));
        }
        ensure!(
            samples.is_empty() || code.contains("SAMPLES\n"),
            "missing SAMPLES"
        );
        Ok(Replacement {
            samples,
            rule: name.to_owned(),
            code: Named::default().real(env.p, code)?,
            hooks,
        })
    }
}

// The C of a function without the marks between instructions, and where the C of each starts
fn unmarked(text: &str) -> (String, BTreeMap<u64, usize>) {
    let (mut plain, mut places) = (String::new(), BTreeMap::new());
    for (i, part) in text.split('\0').enumerate() {
        match hex(part).filter(|_| i % 2 == 1) {
            Some(a) => _ = places.insert(a, plain.len()),
            None => plain.push_str(part),
        }
    }
    (plain, places)
}

/// The rules that hold: what replaces functions, and for the others the names in the texts they edit
#[derive(Default)]
pub(crate) struct Holding {
    pub replacements: Vec<Replacement>,
    edits: BTreeMap<String, BTreeMap<u64, Named>>,
}

impl Optimizations {
    pub(crate) fn off(&self) -> &BTreeSet<String> {
        &self.off
    }

    pub(crate) fn has(&self, name: &str) -> bool {
        self.known.contains(name)
    }

    // Before any function is replaced
    pub(crate) fn compare(&self, env: &Env) -> (Holding, Report) {
        let mut holding = Holding::default();
        let mut report = Report {
            version: self.version.clone(),
            checked: self.checked.clone(),
            off: self.off.clone(),
            ..Report::default()
        };
        let mut found = BTreeMap::new();
        for (name, rule) in &self.rules {
            let named = rule.compare(env, report.texts.entry(name.clone()).or_default());
            found.extend(report.record(name, named).map(|named| (name, named)));
        }
        for (name, rule) in &self.rules {
            let other = rule.needs.as_ref();
            if let Some(other) = other.filter(|o| !report.applied.contains(*o))
                && found.remove(name).is_some()
            {
                report.record::<()>(name, Err(anyhow!("needs {other}")));
            }
        }
        for (name, named) in found {
            let rule = &self.rules[name];
            if let Some(code) = &rule.replace {
                let replacement = match rule.border.is_some() && !self.exact {
                    true => Err(anyhow!("its border is that of another executable")),
                    false => rule.replacement(env, name, code),
                };
                let Some(replacement) = report.record(name, replacement) else {
                    continue;
                };
                holding.replacements.push(replacement);
            }
            if !rule.edit.is_empty() {
                holding.edits.insert(name.clone(), named);
            }
        }
        let found = &mut holding.replacements;
        if found.iter().all(|r| r.samples.is_empty()) {
            return (holding, report);
        }
        // An existing wrapper or replacement always takes precedence.
        let mut taken = BTreeSet::from_iter(env.imports.keys().copied());
        taken.extend(found.iter().flat_map(|r| r.hooks.keys().copied()));
        for r in found.iter_mut().filter(|r| !r.samples.is_empty()) {
            r.samples.retain(|&a, _| taken.insert(a));
            r.hooks.extend(r.samples.clone());
            if r.samples.is_empty() {
                r.code = r.code.replace("SAMPLES\n", "");
            }
        }
        (holding, report)
    }

    // The functions with edits, translated alike with and without a profile, and whether the inserted C names vector
    // registers, which then all have the vector type. None for those that only have a border.
    pub(crate) fn edited(&self, env: &Env, report: &Report) -> BTreeMap<u64, Option<bool>> {
        let mut found = BTreeMap::new();
        for rule in self.rules.values().filter(|r| !r.edit.is_empty()) {
            let vectors = rule.vectors();
            let named = |f: &&String| {
                let mut edits = rule.edit.iter();
                rule.replace.is_none() || edits.any(|e| e.function.as_ref() == Some(*f))
            };
            let functions = rule.functions.keys().filter(named);
            for a in functions.filter_map(|f| env.p.unique(f)) {
                *found.entry(a).or_insert(Some(false)).get_or_insert(false) |= vectors;
            }
        }
        let copies = self.rules.values().flat_map(|r| &r.copy);
        for a in copies.filter_map(|c| env.p.unique(&c.function)) {
            found.entry(a).or_insert(Some(false));
        }
        for sides in self.sides(report) {
            let (tick, helper) = (sides.tick.keys(), sides.helper.keys());
            let checked = sides.loads.keys().chain(sides.stores.keys());
            for &a in tick.chain(helper).chain(checked) {
                found.entry(a).or_insert(None);
            }
        }
        found
    }

    fn sides<'a>(&'a self, report: &'a Report) -> impl Iterator<Item = &'a Border> {
        let applied = |(name, _): &(&String, &Rule)| report.applied.contains(*name);
        self.rules
            .iter()
            .filter(applied)
            .map(|(_, rule)| &rule.sides)
    }

    // The functions the tick thread was seen to run beside a helper
    pub(crate) fn beside(&self, report: &Report) -> BTreeSet<u64> {
        self.sides(report)
            .flat_map(|b| b.tick.keys().copied())
            .collect()
    }

    // Puts the copies into the replacements, from the texts without the marks between instructions.
    pub(crate) fn copy(
        &self,
        env: &Env,
        needs: &Needs,
        texts: &[String],
        ahead: BTreeMap<u64, String>,
        replacements: &mut [Replacement],
        (direct, beside): (&BTreeSet<u64>, &BTreeSet<u64>),
    ) -> Result<()> {
        for replacement in replacements {
            let rule = &self.rules[&replacement.rule];
            if rule.border.is_some() {
                self.helper(env, &ahead, rule, replacement)?;
                continue;
            }
            let (mut heads, mut copies) = (String::new(), String::new());
            let mut targets = BTreeSet::new();
            for Copy { function, change } in &rule.copy {
                let entry = env.p.unique(function);
                let entry = entry.filter(|_| rule.functions.contains_key(function));
                let entry = entry.with_context(|| format!("no digest of {function}"))?;
                let named = Named {
                    entry,
                    ..Named::default()
                };
                let mut text = texts[needs.index[&entry]].clone();
                for change in change {
                    change.make(env.p, &named, function, &mut text)?;
                }
                // On a thread of this rule a border gives the update back: the tick thread then does it, and crosses.
                text = text.replace(INSERTED, "");
                let checked = [border::CHECKED, "MEM("].concat();
                ensure!(
                    !text.contains(&checked) && !text.contains(border::STORED),
                    "{function} shares memory with another rule's helper"
                );
                text = text.replace(border::CROSSED, "if (border_on) return leave(c); ");
                for before in ["\n", "; ", ":"] {
                    text = text.replace(&format!("{before}MEM("), &format!("{before}PUT("));
                }
                let call = |a: u64| format!("call<{:#x}ull>", LOAD_BASE + a);
                let mut part = |w: &str| {
                    let a = hex(w.strip_prefix("f_")?)?;
                    if direct.contains(&a) {
                        targets.insert(a);
                    }
                    Some(call(a))
                };
                let words = words(&text).into_iter();
                let text: String = words
                    .map(|w| part(w).map_or(Cow::Borrowed(w), Cow::Owned))
                    .collect();
                copies += &text.replace("\nvoid call<", "\ntemplate <> void call<");
                heads += &format!("template <> void {}(Ctx *);\n", call(entry));
            }
            direct_calls(&mut heads, &replacement.code, targets, beside);
            replacement.code = replacement.code.replace("COPIES\n", &(heads + &copies));
        }
        Ok(())
    }

    // The copies of a rule with a border: every function a helper was seen to run
    fn helper(
        &self,
        env: &Env,
        ahead: &BTreeMap<u64, String>,
        rule: &Rule,
        replacement: &mut Replacement,
    ) -> Result<()> {
        let code = &replacement.code;
        let copied = |a: u64| rule.sides.helper.contains_key(&a);
        let has: BTreeSet<&str> = words(code).into_iter().collect();
        let knows = |name: &str| has.contains(format!("own_{name}").as_str());
        let (mut heads, mut copies, mut cases) = (String::new(), String::new(), String::new());
        let addressed = env.p.addressed();
        for &entry in rule.sides.helper.keys() {
            let mut text = format!("\n{}", ahead[&entry]);
            let changed = |c: &&Copy| env.p.unique(&c.function) == Some(entry);
            for Copy { function, change } in rule.copy.iter().filter(changed) {
                ensure!(
                    rule.functions.contains_key(function),
                    "no digest of {function}"
                );
                let named = Named {
                    entry,
                    ..Named::default()
                };
                for change in change {
                    change.make(env.p, &named, function, &mut text)?;
                }
            }
            let text = border::copy(&text, copied, knows);
            for line in text.lines() {
                let kinds = [
                    "template <> void call<",
                    "static u64 near_",
                    "static void near_",
                ];
                if kinds.iter().any(|kind| line.starts_with(kind)) {
                    let head = line.split(" {").next().unwrap_or(line);
                    writeln!(heads, "{head};").unwrap();
                }
            }
            copies += &text;
            let address = LOAD_BASE + entry;
            if addressed.contains(&entry) {
                writeln!(cases, "case {address:#x}ull: return call<{address:#x}ull>;").unwrap();
            }
        }
        for (name, text) in [("COPIES\n", heads + &copies), ("CASES\n", cases)] {
            replacement.code = replacement.code.replace(name, &text);
        }
        Ok(())
    }

    // All places are those of the unedited texts, so rules can share a function. Returns the texts of a helper's copies,
    // which stop at the border.
    pub(crate) fn edit(
        &self,
        env: &Env,
        needs: &Needs,
        edited: impl Iterator<Item = u64>,
        holding: &Holding,
        texts: &mut [String],
        report: &mut Report,
    ) -> Result<BTreeMap<u64, String>> {
        let mut starts = BTreeMap::new();
        for a in edited.filter(|a| needs.index.contains_key(a)) {
            let text = &mut texts[needs.index[&a]];
            let (plain, places) = unmarked(text);
            *text = plain;
            starts.insert(a, places);
        }
        let image = LOAD_BASE..LOAD_BASE + env.p.end();
        let mut inserts = Vec::new();
        for (name, found) in &holding.edits {
            let rule = &self.rules[name];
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
                let k = needs.index.get(&a);
                let k = *k.context("another rule replaces the function it edits")?;
                let at = edit.place(a, &starts[&a], &texts[k]);
                let at = at.with_context(|| format!("no statement ends at {:#x}", edit.at))?;
                let data = match &edit.data_from {
                    None => &found[&a],
                    Some(f) => env
                        .p
                        .unique(f)
                        .and_then(|b| found.get(&b))
                        .with_context(|| format!("no matched function {f} for the edit's data"))?,
                };
                let text = found[&a].with_data(env.p, &edit.insert, &data.data)?;
                let (rule, a, before) = (name.clone(), a + edit.at, edit.before);
                let clock = if edit.clock_gettime {
                    let i = env.decode(a).context("clock call")?;
                    let PCOffset(off) = i.operands[0] else {
                        return Err(anyhow!("expected clock call at {a:#x}"));
                    };
                    let target = a.wrapping_add_signed(off);
                    ensure!(
                        self.clock_runtime.is_some()
                            && before
                            && i.opcode == BL
                            && env
                                .imports
                                .get(&target)
                                .is_some_and(|n| n == "imp_clock_gettime"),
                        "expected a checked call to imp_clock_gettime at {a:#x}"
                    );
                    Some((a, target))
                } else {
                    None
                };
                Ok((
                    k,
                    at,
                    Insert {
                        rule,
                        at: a,
                        before,
                        clock,
                        text,
                    },
                ))
            };
            let edits = rule.edit.iter().map(place).collect::<Result<Vec<_>>>();
            match rule.replace {
                Some(_) => inserts.extend(edits.with_context(|| name.clone())?),
                None => inserts.extend(report.record(name, edits).into_iter().flatten()),
            }
        }
        inserts.sort_by_key(|&(k, at, _): &(usize, usize, Insert)| (k, at));
        // by text: what goes in, behind the label and before what a rule puts there
        let (mut tick, mut helper) = (
            BTreeMap::<usize, Vec<_>>::new(),
            BTreeMap::<_, Vec<_>>::new(),
        );
        let mut lost = Vec::new();
        for sides in self.sides(report) {
            let crossed = [
                (&sides.tick, &mut tick, border::CROSSED),
                (&sides.helper, &mut helper, "OUT; "),
            ];
            for (points, to, part) in crossed {
                for (a, points) in points {
                    let k = needs.index[a];
                    let to = to.entry(k).or_default();
                    for p in points {
                        let start = starts[a].get(p);
                        let at = start.map(|&at| border::behind_label(&texts[k], at, *p));
                        match at.filter(|&at| between(&texts[k], at)) {
                            Some(at) => to.push((at, part.into())),
                            None => lost.push(format!("no border at {p:x}")),
                        }
                    }
                }
            }
            let loads = [
                (&sides.loads, true, Some(border::CHECKED)),
                (&sides.stores, true, None),
                (&sides.looks, false, Some(border::LOOKED)),
                (&sides.reads, false, Some(border::READ)),
            ];
            for (points, on_tick, mark) in loads {
                let to = if on_tick { &mut tick } else { &mut helper };
                for (a, points) in points {
                    let (k, text) = (needs.index[a], &texts[needs.index[a]]);
                    for p in points {
                        let end = starts[a].range(p + 1..).next().map_or(0, |e| *e.1);
                        let from = starts[a].get(p).map_or(end, |&at| at);
                        let found: Vec<_> = match mark {
                            Some(mark) => {
                                let found = text[from..end].match_indices("MEM(");
                                found.map(|(n, _)| (from + n, mark.into())).collect()
                            }
                            None => border::stores(text, from..end),
                        };
                        if found.is_empty() {
                            lost.push(format!("nothing to check at {p:x}"));
                        }
                        to.entry(k).or_default().extend(found);
                    }
                }
            }
        }
        ensure!(lost.is_empty(), "{}", lost.join(", "));
        let [open, close] = INSERTED;
        let with = |k: usize, parts: &[(usize, String)]| {
            let rules = inserts.iter().filter(|i| i.0 == k);
            let rules = rules.map(|(_, at, i)| (*at, 1, i.text.as_str()));
            let parts = parts.iter().map(|(at, part)| (*at, 0, part.as_str()));
            let mut all: Vec<_> = parts.chain(rules).collect();
            all.sort_by_key(|&(at, order, _)| (at, order));
            let mut text = texts[k].clone();
            for (at, _, part) in all.iter().rev() {
                text.insert_str(*at, &format!("{open}{part}{close}"));
            }
            text
        };
        let copies = self.sides(report).flat_map(|sides| sides.helper.keys());
        let copies: BTreeMap<u64, String> = copies
            .map(|a| {
                let k = needs.index[a];
                (*a, with(k, &helper[&k]).replace(INSERTED, ""))
            })
            .collect();
        let mut changed: BTreeSet<usize> = inserts.iter().map(|i| i.0).collect();
        changed.extend(tick.keys());
        let none = Vec::new();
        let changed: Vec<_> = (changed.into_iter())
            .map(|k| (k, with(k, tick.get(&k).unwrap_or(&none))))
            .collect();
        for (k, text) in changed {
            texts[k] = text;
        }
        report.inserts = inserts.into_iter().map(|(.., insert)| insert).collect();
        ensure!(
            !self.exact || report.left.is_empty(),
            "the translator's output changed for optimizations of this very executable\n{report}"
        );
        Ok(copies)
    }
}

// Copies use guest_call by default. Only the original direct call can reach a private body.
fn direct_calls(heads: &mut String, code: &str, targets: BTreeSet<u64>, beside: &BTreeSet<u64>) {
    for a in targets {
        let name = format!("call<{:#x}ull>", LOAD_BASE + a);
        let declaration = format!("template <> void {name}(");
        if heads.contains(&declaration) || code.contains(&declaration) {
            continue;
        }
        let cross = if beside.is_empty() || beside.contains(&a) {
            ""
        } else {
            "BORDER; "
        };
        writeln!(heads, "extern \"C\" void f_{a:x}(Ctx *);").unwrap();
        writeln!(
            heads,
            "template <> inline void {name}(Ctx *c) {{ {cross}TAIL(f_{a:x}); }}"
        )
        .unwrap();
    }
}

#[test]
fn private_calls_preserve_copies_and_the_helper_border() {
    let mut heads = "template <> void call<0x1000010ull>(Ctx *);\n".to_owned();
    let code = "template <> void call<0x1000020ull>(Ctx *c) { TAIL(f_20); }";
    direct_calls(
        &mut heads,
        code,
        BTreeSet::from([16, 32, 48, 64]),
        &BTreeSet::from([48]),
    );
    assert_eq!(heads.matches("extern \"C\"").count(), 2);
    assert!(heads.contains("call<0x1000030ull>(Ctx *c) { TAIL(f_30); }"));
    assert!(heads.contains("call<0x1000040ull>(Ctx *c) { BORDER; TAIL(f_40); }"));
}

#[test]
fn sampling_leaves_an_existing_wrapper_in_charge() -> Result<()> {
    let defined = BTreeMap::from([("sym_tick".into(), true), ("sym_step".into(), true)]);
    let program = Program::stand_in(&defined);
    let run = |functions: &str, runtime: BTreeSet<String>| {
        let rule = format!("replace = 'sample.cpp'\nsample = ['step']\n[functions]\n{functions}");
        let source = "#include \"rt.h\"\nextern \"C\" void wrap_tick(Ctx *c, Fn *f) { f(c); }\nvoid visit(Ctx *c, Fn *, Fn *copy) { copy(c); }\nSAMPLES\n";
        let files = BTreeMap::from([("r/rule.toml", rule.as_str()), ("r/sample.cpp", source)]);
        let rules = Optimizations::new(&serde_json::to_vec(&("test", files))?, b"")?;
        let mut code = String::new();
        let mut out = |name: &str, bytes: &[u8]| {
            if name == "f_r.c" {
                code.push_str(str::from_utf8(bytes)?);
            }
            Ok(())
        };
        let stats = crate::translate(&program, &mut out, false, &runtime, None, &rules)?;
        anyhow::Ok((stats.optimizations, code))
    };
    let (missing, _) = run("tick = ''\nstep = ''", BTreeSet::new())?;
    let functions = missing.left["r"].replace("now ", "");
    for taken in [false, true] {
        let runtime = taken.then(|| "wrap_step".into()).into_iter().collect();
        let (report, code) = run(&functions, runtime)?;
        assert!(report.applied.contains("r"), "{report}");
        assert!(!code.contains("SAMPLES"));
        assert_eq!(code.contains("void wrap_step("), !taken);
        assert_eq!(code.contains("#define f_"), !taken);
    }
    Ok(())
}

#[test]
fn browser_checks_the_selected_output_or_the_common_translation() -> Result<()> {
    let defined = BTreeMap::from([("sym_tick".into(), true), ("sym_step".into(), true)]);
    let program = Program::stand_in(&defined);
    let runtime = BTreeSet::from(["off_extra".to_owned()]);
    let mut files = BTreeMap::from([
        (
            "test/rule.toml",
            "replace = 'call.cpp'\n[functions]\ntick = ''".to_owned(),
        ),
        (
            "test/call.cpp",
            "void wrap_tick(Ctx *c, Fn *f) { f(c); }".to_owned(),
        ),
    ]);
    let rules = |files: &BTreeMap<_, _>, off: &[&str]| {
        let bundle = serde_json::to_vec(&("game", files))?;
        let rules = Optimizations::new(&bundle, b"exe")?;
        anyhow::Ok(rules.without(off.iter().map(|s| s.to_string()).collect()))
    };
    let mut sink = |_: &str, _: &[u8]| Ok(());
    let full = |rules: &Optimizations| {
        crate::translate(&program, &mut |_, _| Ok(()), false, &runtime, None, rules)
    };
    let missing = full(&rules(&files, &[])?)?;
    files.insert(
        "test/rule.toml",
        format!(
            "replace = 'call.cpp'\n[functions]\n{}",
            missing.optimizations.left["test"].replace("now ", "")
        ),
    );
    files.insert("executable", digest(b"exe"));
    let default = full(&rules(&files, &["test"])?)?;
    let all = full(&rules(&files, &[])?)?;
    let base = default.base.as_ref().unwrap();
    assert_eq!(Some(base), all.base.as_ref());
    assert_ne!(default.text, all.text);
    let record = format!(
        "{}\n{}\n{base}\n{}",
        default.text, all.text, default.rule_sources
    );
    files.insert("translation", record.clone());
    let browser = |rules: &Optimizations, choice: &str| {
        rules.translate_browser(&program, &mut |_, _| Ok(()), &runtime, choice)
    };
    for (choice, off) in [
        ("default", &["test"][..]),
        ("all", &[]),
        ("none", &["test", "extra"]),
        ("all -extra", &["extra"]),
    ] {
        let selected = rules(&files, off)?;
        let stats = browser(&selected, choice)?;
        assert_eq!(stats.text, full(&selected)?.text);
        assert_eq!(stats.base.is_none(), matches!(choice, "default" | "all"));
        let mut changed = runtime.clone();
        changed.insert("hook_step".to_owned());
        assert!(
            selected
                .translate_browser(&program, &mut sink, &changed, choice)
                .is_err()
        );
    }
    assert!(browser(&rules(&files, &[])?, "default").is_err());
    assert!(browser(&rules(&files, &["test"])?, "all").is_err());
    files.insert("translation", record.replace(base, "old common C"));
    let custom = rules(&files, &["extra"])?;
    assert!(browser(&custom, "all -extra").is_err());
    assert_eq!(full(&custom)?.base.as_ref(), Some(base));
    files.insert("translation", record.replace(&default.text, "old output"));
    assert!(browser(&rules(&files, &["test"])?, "default").is_err());
    files.insert("translation", format!("{}\n{base}", default.text));
    let legacy = rules(&files, &["test"])?;
    assert_eq!(browser(&legacy, "default")?.base.as_ref(), Some(base));
    assert!(browser(&rules(&files, &[])?, "default").is_err());
    files.insert("translation", record);
    files.get_mut("test/call.cpp").unwrap().push(' ');
    assert!(browser(&rules(&files, &["test"])?, "default").is_err());
    Ok(())
}
