use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Display,
    fs,
    io::{Write, stdin, stdout},
    path::{Path, PathBuf},
};

use anyhow::{Context, Result, bail, ensure};
use assets::read;
use clap::{Args, Parser, Subcommand};
use recomp::{
    Optimizations, Program, Report, hints,
    lean::{Options, lean},
};

mod catalog;
mod choice;
mod configure;
mod relay;
mod tags;

use catalog::Catalog;

/// Tooling for the Factorio web port
#[derive(Parser)]
enum Command {
    /// Summarize what the translator reads from a game executable
    Inspect { binary: PathBuf },
    /// Translate an AArch64 executable to C, a relocated image and metadata
    Translate(Translate),
    /// Start the optimizations of a new version with those of another that still apply, and put the texts of the
    /// functions behind the rest side by side
    Adapt(Adapt),
    /// List the rule directories for an executable
    Rules {
        binary: PathBuf,
        #[arg(long)]
        optimizations: PathBuf,
    },
    /// List the optimizations that have all the given tags, and which of them a choice has
    Optimizations {
        tags: Vec<String>,
        #[arg(long, default_value = "default")]
        choice: String,
    },
    /// Choose the optimizations of the builds to come from a list in the terminal, or take the given choice
    Configure {
        /// The file that keeps OPTIMIZATIONS
        env: PathBuf,
        /// The choice so far
        #[arg(long, default_value = "default")]
        choice: String,
        /// default, all or none, then -<name> and +<name>
        #[arg(last = true)]
        new: Vec<String>,
    },
    /// Write the Lean definitions a proof speaks about, over crates/recomp/lean/Rt.lean
    Lean(Lean),
    /// Record how often a linked module takes its branches, and pass that on to the browser's compiler
    #[command(subcommand)]
    Branches(Branches),
    /// Fix the results in a linked module that the WebAssembly specification leaves to the engine, where anything sees
    /// them
    Settle {
        module: PathBuf,
        /// The linker's map of the module
        map: PathBuf,
    },
    /// Check every translated function under `out` against the executable
    Check(Check),
    /// Translate a stand-in for a game: empty functions that use all the runtime defines, listed on stdin by
    /// `llvm-nm --defined-only --format=posix`. The link keeps what the rules of any version call
    StandIn {
        out: PathBuf,
        /// The folder of the optimizations of all versions
        #[arg(long)]
        optimizations: PathBuf,
    },
    /// Convert the game's shaders under a game directory into the WebGL2 shader table
    Assets { game: PathBuf, out: PathBuf },
    /// Make the sprite caches the page installs, and the order the game reads its data in, by starting the host's
    /// native game on the data with the page's config under xvfb-run
    Cache {
        /// The native game executable
        exe: PathBuf,
        data: PathBuf,
        /// The config.ini the page writes on its first start
        config: PathBuf,
        out: PathBuf,
    },
    /// Record work every start repeats (sprites the atlas cache leaves out, shader translations), by starting the page's
    /// own game in Node
    Record {
        /// The executable the game was translated from
        exe: PathBuf,
        /// The output of `cache`, which gains the record
        cache: PathBuf,
        /// The game linked for Node (main.js) with 32-bit memory
        #[arg(long, required_unless_present = "memory64")]
        memory32: Option<PathBuf>,
        /// The same with 64-bit memory
        #[arg(long)]
        memory64: Option<PathBuf>,
    },
    /// Assemble the web site from the page sources, a game data directory, the linked game module (.js) and the output
    /// of `cache`
    Site(Site),
    /// Assemble the page that builds the game from a visitor's archive, which holds no game file
    Page(Page),
    /// Serve a directory on localhost as a plain static host
    Serve {
        dir: PathBuf,
        #[arg(long, default_value_t = 8000)]
        port: u16,
    },
    /// Run the wisp relay that browser clients connect through: to factorio.com, and over UDP to any public address or
    /// only to one server
    Relay(relay::Options),
}

#[derive(Args)]
struct Translate {
    binary: PathBuf,
    out: PathBuf,
    /// Print the address of every instruction run to stderr, as `qemu-aarch64 -one-insn-per-tb -d exec,nochain`
    /// logs it less the load base
    #[arg(long)]
    trace: bool,
    #[arg(long, conflicts_with = "trace")]
    verify: bool,
    /// Directory of CPU, indirect call and allocation profiles for this executable
    #[arg(long, conflicts_with = "trace")]
    profile: Option<PathBuf>,
    /// The runtime archive: its hook_<symbol> replaces guest function <symbol>, wrap_<symbol> replaces it and calls
    /// the original, sym_<symbol> receives the symbol's address, and weak imports it lacks are 0
    #[arg(long)]
    runtime: PathBuf,
    /// The rule directory containing versions.toml
    #[arg(long, conflicts_with = "trace")]
    optimizations: Option<PathBuf>,
    /// The optimizations to use: default, all or none, then -<name> and +<name>
    #[arg(long, default_value = "default")]
    choice: String,
}

#[derive(Args)]
struct Adapt {
    binary: PathBuf,
    #[arg(long)]
    optimizations: PathBuf,
    /// Previous executables available for comparing the old function texts
    #[arg(long)]
    old: Vec<PathBuf>,
    #[arg(long)]
    runtime: PathBuf,
    #[arg(long)]
    texts: PathBuf,
}

#[derive(Args)]
struct Lean {
    binary: PathBuf,
    /// The output of `translate`
    translated: PathBuf,
    /// One line per module: `<Module> <symbol> [--from L<offset> --to L<offset>...]` for a function of the game,
    /// without and with the edits of the rules, or `<Module> <file> [<function>...]` for functions of a C file
    code: PathBuf,
    out: PathBuf,
    #[arg(
        long,
        env = "CLANG",
        default_value = "third_party/emsdk/upstream/bin/clang++"
    )]
    clang: PathBuf,
}

// A line of the file `code`
#[derive(Parser)]
#[command(no_binary_name = true)]
struct Subject {
    module: String,
    symbol: String,
    functions: Vec<String>,
    /// Compare the wrapper with its original. List callbacks wrapped by the same outer rules after the file.
    #[arg(long, conflicts_with_all = ["from", "edited"])]
    wrapper: Option<String>,
    /// Require an edit to this function.
    #[arg(long, conflicts_with = "functions")]
    edited: bool,
    #[arg(long)]
    from: Option<String>,
    #[arg(long, requires = "from")]
    to: Vec<String>,
}

#[derive(Subcommand)]
enum Branches {
    /// Add the static branch hints used by the browser builder
    Predict {
        module: PathBuf,
        map: PathBuf,
        #[arg(long, default_value = "default")]
        choice: String,
    },
    /// Count every branch: rewrites the module and lists its branches in a key
    Count {
        module: PathBuf,
        /// The linker's map of the module
        map: PathBuf,
        key: PathBuf,
    },
    /// Make a profile of the counts a run of that module recorded
    Collect {
        key: PathBuf,
        counts: PathBuf,
        out: PathBuf,
    },
    /// Add hints for the branches that nearly always go one way in the profile
    Hint {
        module: PathBuf,
        map: PathBuf,
        profile: PathBuf,
        /// Share cold translated bodies that differ only in integer constants
        #[arg(long)]
        share: bool,
        #[arg(long, default_value = "default")]
        choice: String,
    },
}

#[derive(Args)]
struct Check {
    binary: PathBuf,
    out: PathBuf,
    /// The folder it was translated with, whose edits have to be in it, and nothing else written by hand
    #[arg(long, requires = "runtime")]
    optimizations: Option<PathBuf>,
    #[arg(long)]
    runtime: Option<PathBuf>,
    /// Verify and record the unprofiled presets for the configured executable
    #[arg(long, requires = "optimizations")]
    record: bool,
    /// The choice it was translated with
    #[arg(long, default_value = "default")]
    choice: String,
}

#[derive(Args)]
struct Site {
    web: PathBuf,
    data: PathBuf,
    module: PathBuf,
    /// Additional Memory64 build for browsers that support it
    #[arg(long)]
    memory64: Option<PathBuf>,
    /// Node module that predecodes intermittent environmental sounds
    #[arg(long)]
    decoder: Option<PathBuf>,
    cache: PathBuf,
    out: PathBuf,
}

#[derive(Args)]
struct Page {
    web: PathBuf,
    /// LLVM as WebAssembly (`just llvm`), without extension
    llvm: PathBuf,
    /// This crate as WebAssembly
    tools: PathBuf,
    out: PathBuf,
    /// A linked stand-in per memory width, such as 32=build/kit
    #[arg(long = "kit", value_parser = |s: &str| s.split_once('=').map(|(b, d)| (b.to_owned(), PathBuf::from(d))).ok_or("expected <bits>=<dir>"))]
    kits: Vec<(String, PathBuf)>,
    /// The folder of the optimizations of all versions
    #[arg(long)]
    optimizations: PathBuf,
}

fn show(report: impl Display) -> Result<()> {
    Ok(write!(stdout().lock(), "{report}")?)
}

fn list(dir: &Path) -> Result<Vec<PathBuf>> {
    let entries = fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))?;
    entries.map(|e| Ok(e?.path())).collect()
}

fn chosen(catalog: &Catalog, bundle: &[u8], binary: &[u8], choice: &str) -> Result<Optimizations> {
    let names: Vec<_> = tags::entries(catalog)?.into_keys().collect();
    let off = choice::off(&choice::list(bundle)?, choice, &tags::elsewhere(&names))?;
    let rules = match bundle {
        [] => Optimizations::default(),
        _ => Optimizations::new(bundle, binary)?,
    };
    Ok(rules.without(off))
}

// Compare against an explicit set, including when adapting to a new executable.
fn applied(
    binary: &[u8],
    program: &Program,
    catalog: &Catalog,
    bundle: &[u8],
    runtime: &Path,
    choice: &str,
    translated: Option<&Path>,
) -> Result<Report> {
    let mut rules = chosen(catalog, bundle, binary, choice)?;
    let runtime = rules.runtime(&read(runtime)?)?;
    if let Some(out) = translated {
        ensure!(
            fs::read_to_string(out.join("clock-runtime"))? == rules.clock_runtime(),
            "clock runtime changed"
        );
    }
    let mut drop = |_: &str, _: &[u8]| Ok(());
    Ok(recomp::translate(program, &mut drop, false, &runtime, None, &rules)?.optimizations)
}

impl Translate {
    fn run(self) -> Result<()> {
        let binary = read(&self.binary)?;
        let (catalog, bundle) = match self.optimizations {
            Some(dir) => {
                let catalog = Catalog::load(&dir)?;
                let bundle = catalog.for_game(&binary, &self.binary)?;
                (catalog, bundle)
            }
            None => (tags::catalog()?, Vec::new()),
        };
        let mut rules = chosen(&catalog, &bundle, &binary, &self.choice)?;
        let program = Program::parse(&binary)?;
        let stats = recomp::translate_into(
            &program,
            &self.out,
            self.trace,
            &rules.runtime(&read(&self.runtime)?)?,
            self.profile.as_deref(),
            &rules,
        )?;
        show(&stats)?;
        if self.verify {
            verify(&program, &self.out, &stats.optimizations.inserts)?;
        }
        Ok(())
    }
}

impl Adapt {
    fn run(self) -> Result<()> {
        let mut catalog = Catalog::load(&self.optimizations)?;
        let binary = read(&self.binary)?;
        ensure!(
            catalog.select(&binary, &self.binary).is_none(),
            "game already configured"
        );
        let version = assets::unpack::version(&binary, &self.binary.to_string_lossy())
            .context("no game version in the executable")?;
        let from = catalog.newest()?;
        let bundle = catalog.bundle(from)?;
        let report = |binary: &[u8]| {
            let program = Program::parse(binary)?;
            applied(
                binary,
                &program,
                &catalog,
                &bundle,
                &self.runtime,
                "all",
                None,
            )
        };
        let new = report(&binary)?;
        let mut old = Report::default();
        for path in self.old {
            let data = read(&path)?;
            if catalog.exact(&data) == Some(from) {
                old = report(&data)?;
                break;
            }
        }
        for rule in new.left.keys() {
            let dir = self.texts.join(rule);
            fs::create_dir_all(&dir)?;
            for (name, report) in [("old.c", &old), ("new.c", &new)] {
                let text = report.texts.get(rule).map_or("", String::as_str);
                fs::write(dir.join(name), text)?;
            }
        }
        show(format_args!("{new}\n"))?;
        catalog.add(version, &binary, new.applied)
    }
}

struct Translation<'a> {
    dir: &'a Path,
    hashes: BTreeMap<String, String>,
}

impl<'a> Translation<'a> {
    fn new(dir: &'a Path) -> Result<Self> {
        let hashes = serde_json::from_slice(&read(&dir.join("sources.json"))?)?;
        Ok(Self { dir, hashes })
    }

    fn check(&self, name: &str, text: &str) -> Result<()> {
        ensure!(
            self.hashes.get(name) == Some(&recomp::digest(text.as_bytes())),
            "changed translation {name}"
        );
        Ok(())
    }

    fn read(&self, name: &str) -> Result<String> {
        ensure!(
            Path::new(name).file_name() == Some(name.as_ref()),
            "expected a translated file"
        );
        let text = String::from_utf8(read(&self.dir.join(name))?)?;
        self.check(name, &text)?;
        Ok(text)
    }

    // A function can share a file with an edit in one profile and not in another.
    fn original(&self, source: &Path, text: &str) -> Result<String> {
        let name = source
            .file_name()
            .and_then(|n| n.to_str())
            .context("file name")?;
        self.check(name, text)?;
        let path = source.with_extension("c.old");
        let expected = self.hashes.get(&format!("{name}.old"));
        match fs::read_to_string(&path) {
            Ok(old) => {
                ensure!(
                    expected == Some(&recomp::digest(old.as_bytes())),
                    "unexpected original for {name}"
                );
                Ok(old)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && expected.is_none() => {
                Ok(text.to_owned())
            }
            Err(e) => Err(e).with_context(|| path.display().to_string()),
        }
    }

    fn dispatch(&self) -> Result<(String, BTreeMap<String, String>)> {
        let dispatch = self.read("dispatch.c")?;
        let replacement = |name: &str| name.starts_with("f_") && name.ends_with(".c");
        let mut replacements = BTreeMap::new();
        for name in self.hashes.keys().filter(|name| replacement(name)) {
            replacements.insert(name.clone(), self.read(name)?);
        }
        for path in list(self.dir)? {
            if let Some(name) = path
                .file_name()
                .and_then(|n| n.to_str())
                .filter(|s| replacement(s))
            {
                ensure!(
                    replacements.contains_key(name),
                    "unrecorded replacement {name}"
                );
            }
        }
        let workers = replacements
            .values()
            .flat_map(|s| s.lines())
            .filter(|l| l.starts_with("void border_crossed(void) {"))
            .count();
        let worker = recomp::lean::dispatch_bitmap(&dispatch)?.is_some();
        ensure!(
            workers == usize::from(worker),
            "dispatch bitmap does not match the selected worker"
        );
        ensure!(
            workers == dispatch.matches("border_crossed();").count(),
            "dispatch callback does not match the selected worker"
        );
        Ok((dispatch, replacements))
    }
}

fn wrapper<'a>(
    program: &Program,
    subject: &Subject,
    entry: u64,
    file: &str,
    dispatch: &str,
    replacements: &'a BTreeMap<String, String>,
) -> Result<(String, &'a str)> {
    let text = replacements
        .get(file)
        .with_context(|| format!("wrapper {file} not selected"))?;
    let chains = check::wrappers(program, dispatch)?;
    let chain = |a| chains.get(&a).map_or(&[][..], Vec::as_slice);
    let owner = |hook: &&str| -> Result<&str> {
        let head = format!("void {hook}(Ctx *c, Fn *");
        let mut found = replacements.iter().flat_map(|(name, src)| {
            src.lines()
                .filter(|l| {
                    l.strip_prefix("extern \"C\" ")
                        .unwrap_or(l)
                        .starts_with(&head)
                        && l.contains(") {")
                })
                .map(move |_| name.as_str())
        });
        let name = found
            .next()
            .with_context(|| format!("missing wrapper {hook}"))?;
        ensure!(found.next().is_none(), "duplicate wrapper {hook}");
        Ok(name)
    };
    let hooks = chain(entry);
    let (inner, outer) = hooks.split_first().context("missing wrapper dispatch")?;
    let mut name = subject.symbol.clone();
    if hooks.len() > 1 {
        name.push_str(&format!("_{}", hooks.len()));
    }
    ensure!(
        *inner == format!("wrap_{name}") && owner(inner)? == file,
        "expected {file} as the innermost wrapper of {}",
        subject.symbol
    );
    let surrounding = outer.iter().map(owner).collect::<Result<Vec<_>>>()?;
    let mut declared: BTreeSet<_> = text
        .lines()
        .filter(|l| l.starts_with("extern \"C\" void w_"))
        .collect();
    for callback in &subject.functions {
        let address = program
            .unique(callback)
            .with_context(|| format!("no unique {callback}"))?;
        let calls = chain(address);
        let target = format!("w_{address:x}");
        ensure!(
            declared.remove(format!("extern \"C\" void {target}(Ctx *);").as_str())
                && calls.iter().map(owner).collect::<Result<Vec<_>>>()? == surrounding
                && text.contains(&format!("{target}(c);")) != calls.is_empty(),
            "wrong wrapper callback {target}"
        );
    }
    ensure!(declared.is_empty(), "unlisted wrapper callback");
    Ok((name, text))
}

impl Lean {
    fn run(self) -> Result<()> {
        let binary = read(&self.binary)?;
        let mut program = None;
        let inputs = Translation::new(&self.translated)?;
        ensure!(
            inputs.read("rt.h")? == recomp::RT_H,
            "different runtime header"
        );
        let sources = check::translated_files(&self.translated)?;
        let folder = self.code.parent().unwrap_or(Path::new("."));
        for line in fs::read_to_string(&self.code)?.lines() {
            let s = Subject::try_parse_from(line.split_whitespace())?;
            let options = Options {
                clang: &self.clang,
                include: &self.translated,
                folder,
                name: &s.module,
                from: s.from.as_deref(),
                to: &s.to,
            };
            let file = [folder, &self.translated].map(|d| d.join(&s.symbol));
            let lean = if let Some(file) = file.iter().find(|f| f.is_file()) {
                ensure!(s.wrapper.is_none() && !s.edited, "expected a game symbol");
                let functions: Vec<_> = s.functions.iter().map(String::as_str).collect();
                let text = if s.symbol == "dispatch.c" || functions.contains(&"guest_find") {
                    ensure!(
                        file == &self.translated.join("dispatch.c"),
                        "expected the translated dispatcher"
                    );
                    inputs.dispatch()?.0
                } else {
                    fs::read_to_string(file)?
                };
                lean(&options, &functions, &text, None)
            } else {
                let p = match &program {
                    Some(p) => p,
                    None => program.insert(Program::parse(&binary)?),
                };
                let a = p.unique(&s.symbol);
                let a = a.with_context(|| format!("no {}", s.symbol))?;
                let function = format!("f_{a:x}");
                let head = format!("\nvoid {function}(Ctx *c) {{\n");
                let mut found = None;
                for source in &sources {
                    let text =
                        fs::read_to_string(source).with_context(|| source.display().to_string())?;
                    if text.contains(&head) {
                        found = Some((source, text));
                        break;
                    }
                }
                let (source, text) = found.with_context(|| format!("no C of {}", s.symbol))?;
                let old = inputs.original(source, &text)?;
                ensure!(
                    !s.edited || check::edited(&old, &text, &function)?,
                    "no edit to {}",
                    s.symbol
                );
                match &s.wrapper {
                    None => lean(&options, &[&function], &old, Some(&text)),
                    Some(file) => {
                        let (dispatch, replacements) = inputs.dispatch()?;
                        let (symbol, new) = wrapper(p, &s, a, file, &dispatch, &replacements)?;
                        recomp::lean::wrapped_lean(&options, &symbol, a, &text, new, &dispatch)
                    }
                }
            };
            let lean = lean.with_context(|| line.to_owned())?;
            if s.wrapper.is_some() {
                eprintln!(
                    "{} models the inner wrapper with the helper inactive. The proof excludes outer wrappers and worker execution.",
                    s.module
                );
            }
            fs::write(self.out.join(s.module + ".lean"), lean)?;
        }
        Ok(())
    }
}

impl Branches {
    fn run(self) -> Result<()> {
        match self {
            Branches::Predict {
                module,
                map,
                choice,
            } => {
                if !choice::linked(&choice, "static-branch-hints")? {
                    return Ok(());
                }
                let (code, hints) =
                    hints::static_hints(&read(&module)?, &fs::read_to_string(map)?)?;
                fs::write(&module, code)?;
                println!("{hints} branch hints in {}", module.display());
            }
            Branches::Count { module, map, key } => {
                let (code, list) = hints::count(&read(&module)?, &fs::read_to_string(map)?)?;
                fs::write(module, code)?;
                fs::write(key, list)?;
            }
            Branches::Collect { key, counts, out } => {
                let profile = hints::collect(&fs::read_to_string(key)?, &read(&counts)?)?;
                fs::write(out, profile)?;
            }
            Branches::Hint {
                module,
                map,
                profile,
                share,
                choice,
            } => {
                let (map, profile) = (fs::read_to_string(map)?, fs::read_to_string(profile)?);
                let bytes = read(&module)?;
                let (mut code, hints) = match choice::linked(&choice, "branch-hints")? {
                    true => hints::hint(&bytes, &map, &profile)?,
                    false => (bytes, 0),
                };
                if share && choice::linked(&choice, "shared-cold-bodies")? {
                    let before = code.len();
                    let (smaller, copies, bodies) = recomp::share::cold(code, &map, &profile)?;
                    code = smaller;
                    println!(
                        "{copies} functions share {bodies} bodies, {} bytes saved",
                        before - code.len()
                    );
                }
                fs::write(&module, code)?;
                println!("{hints} branch hints in {}", module.display());
            }
        }
        Ok(())
    }
}

impl Check {
    fn run(self) -> Result<()> {
        // The executable stays unchanged during verification, so its pages can be reclaimed.
        let binary = fs::File::open(&self.binary)
            .and_then(|f| unsafe { memmap2::MmapOptions::new().map_copy_read_only(&f) })
            .with_context(|| format!("mapping {}", self.binary.display()))?;
        let program = Program::parse(&binary)?;
        let (Some(dir), Some(runtime)) = (self.optimizations, self.runtime) else {
            return verify(&program, &self.out, &[]);
        };
        let mut catalog = Catalog::load(&dir)?;
        let bundle = catalog.for_game(&binary, &self.binary)?;
        let report = applied(
            &binary,
            &program,
            &catalog,
            &bundle,
            &runtime,
            &self.choice,
            Some(&self.out),
        )?;
        verify(&program, &self.out, &report.inserts)?;
        if self.record
            && let Some(version) = catalog.exact(&binary).map(str::to_owned)
        {
            let plain = self.out.join("plain");
            let archive = read(&runtime)?;
            let preset = |choice: &str| -> Result<_> {
                let mut rules = chosen(&catalog, &bundle, &binary, choice)?;
                let runtime = rules.runtime(&archive)?;
                let stats =
                    recomp::translate_into(&program, &plain, false, &runtime, None, &rules)?;
                verify(&program, &plain, &stats.optimizations.inserts)?;
                Ok((
                    stats.text,
                    stats.base.context("no base translation")?,
                    stats.rule_sources,
                ))
            };
            let (all, base, sources) = preset("all")?;
            let (default, other, rules) = preset("default")?;
            ensure!(
                base == other && sources == rules,
                "different base translations"
            );
            catalog.record(&version, [default, all, base, sources])?;
        }
        Ok(())
    }
}

fn verify(program: &Program, out: &Path, inserts: &[recomp::Insert]) -> Result<()> {
    let report = check::run(program, out, inserts)?;
    show(&report)?;
    let rejected = report.rejected.iter();
    let rejected = rejected.map(|(f, why)| format!("{f}\t{why}\n"));
    fs::write(out.join("rejected.tsv"), rejected.collect::<String>())?;
    for (name, list) in [
        ("unset.tsv", &report.stale),
        ("spare.tsv", &report.spare),
        ("saves.tsv", &report.saves),
    ] {
        let lines = list.iter().map(|(f, a, m)| format!("{f}\t{a:x}\t{m}\n"));
        fs::write(out.join(name), lines.collect::<String>())?;
    }
    // The checker no longer classifies stale reads as idle.
    let idle = out.join("idle.tsv");
    if idle.try_exists()? {
        fs::remove_file(idle)?;
    }
    // the proof ends where such a jump leads to a function
    if let Some(f) = report.lands.iter().find(|f| !f.contains(" _Unwind_")) {
        bail!("{f} jumps through a register with its frame in place");
    }
    if !report.together || !report.rejected.is_empty() || !report.stale.is_empty() {
        bail!("{} functions rejected", report.rejected.len());
    }
    Ok(())
}

fn stand_in(out: &Path, optimizations: &Path) -> Result<()> {
    let (mut defined, mut strong) = (BTreeMap::new(), BTreeSet::new());
    for line in stdin().lines() {
        if let [name, kind, ..] = line?.split(' ').collect::<Vec<_>>()[..] {
            defined.insert(name.to_owned(), matches!(kind, "T" | "W"));
            if kind == "T" {
                strong.insert(name.to_owned());
            }
        }
    }
    let runtime = defined.keys().cloned().collect();
    let rules = Optimizations::default();
    recomp::translate_into(
        &Program::stand_in(&defined),
        out,
        false,
        &runtime,
        None,
        &rules,
    )?;
    // Rules call the runtime by name.
    let mut called = BTreeSet::new();
    let mut calls = |text: &str| {
        let words = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        called.extend(words.filter_map(|w| strong.get(w)).cloned());
    };
    recomp::INCLUDED.into_iter().for_each(&mut calls);
    let catalog = Catalog::load(optimizations)?;
    for version in catalog.versions() {
        catalog
            .sources(version)?
            .values()
            .for_each(|text| calls(text));
    }
    let options = out.join("image.rsp");
    let mut text = fs::read_to_string(&options)?;
    for name in called {
        text += &format!(" -Wl,--export={name}");
    }
    fs::write(options, text)?;
    let shaders = assets::shaders(Vec::new())?.0;
    recomp::write_if_changed(&out.join("shaders.c"), shaders.as_bytes())
}

fn main() -> Result<()> {
    match Command::parse() {
        Command::Inspect { binary } => show(Program::parse(&read(&binary)?)?),
        Command::Translate(c) => c.run(),
        Command::Adapt(c) => c.run(),
        Command::Rules {
            binary,
            optimizations,
        } => {
            let catalog = Catalog::load(&optimizations)?;
            if let Some(version) = catalog.select(&read(&binary)?, &binary) {
                for name in catalog.names(version) {
                    writeln!(stdout().lock(), "{}", optimizations.join(name).display())?;
                }
            }
            Ok(())
        }
        Command::Optimizations { tags, choice } => show(tags::table(&tags, &choice)?),
        Command::Configure { env, choice, new } => {
            let catalog = tags::catalog()?;
            let list = choice::list(&catalog.bundle(catalog.newest()?)?)?;
            let new = new.join(" ");
            configure::run(&list, &choice, (!new.is_empty()).then_some(&new), &env)
        }
        Command::Lean(c) => c.run(),
        Command::Branches(c) => c.run(),
        Command::Settle { module, map } => {
            let map = fs::read_to_string(map)?;
            let (code, fixed) = recomp::open::settle(&read(&module)?, &map)?;
            fs::write(&module, code)?;
            println!("{fixed} open results fixed in {}", module.display());
            Ok(())
        }
        Command::Check(c) => c.run(),
        Command::StandIn { out, optimizations } => stand_in(&out, &optimizations),
        Command::Assets { game, out } => {
            let (c, stats) = assets::shaders(assets::read_shaders(&game)?)?;
            fs::create_dir_all(&out)?;
            recomp::write_if_changed(&out.join("shaders.c"), c.as_bytes())?;
            show(stats)
        }
        Command::Cache {
            exe,
            data,
            config,
            out,
        } => {
            if assets::cache::cache(&exe, &data, &config, &out)? {
                println!("sprite caches and read order in {}", out.display());
            }
            Ok(())
        }
        Command::Record {
            exe,
            cache,
            memory32,
            memory64,
        } => assets::cache::record(&exe, &cache, memory32.as_deref(), memory64.as_deref()),
        Command::Site(c) => show(assets::site::site(
            &c.web,
            &c.data,
            &c.module,
            c.memory64.as_deref(),
            c.decoder.as_deref(),
            &c.cache,
            &c.out,
        )?),
        Command::Page(c) => {
            let catalog = Catalog::load(&c.optimizations)?;
            let bundles = catalog
                .versions()
                .map(|v| Ok((v.to_owned(), catalog.bundle(v)?)))
                .collect::<Result<_>>()?;
            assets::page::page(&c.web, &c.llvm, &c.tools, &c.kits, &bundles, &c.out)
        }
        Command::Serve { dir, port } => assets::site::serve(&dir, port),
        Command::Relay(options) => options.run(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requires_original_after_edit() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("fw-lean-{}", std::process::id()));
        fs::create_dir(&dir)?;
        let draw = dir.join("f0012.c");
        let old = draw.with_extension("c.old");
        let changed = "void f_123(Ctx *c) { PX(9); }";
        let plain = "void f_123(Ctx *c) { }";
        let record = |files: &BTreeMap<&str, String>| {
            fs::write(dir.join("sources.json"), serde_json::to_vec(files)?)
        };
        let original = |path: &Path, text: &str| Translation::new(&dir)?.original(path, text);
        let mut files = BTreeMap::from([("f0012.c", recomp::digest(plain.as_bytes()))]);
        record(&files)?;
        assert_eq!(original(&draw, plain)?, plain);
        assert!(original(&draw, changed).is_err());
        fs::create_dir(&old)?;
        assert!(original(&draw, plain).is_err());
        fs::remove_dir(&old)?;
        files.insert("f0012.c.old", recomp::digest(plain.as_bytes()));
        files.insert("f0012.c", recomp::digest(changed.as_bytes()));
        record(&files)?;
        assert!(original(&draw, changed).is_err());
        fs::write(&old, changed)?;
        assert!(original(&draw, changed).is_err());
        fs::write(&old, plain)?;
        assert_eq!(original(&draw, changed)?, plain);
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
