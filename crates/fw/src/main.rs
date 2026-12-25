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

mod relay;
mod tags;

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
    /// List the optimizations that have all the given tags
    Optimizations { tags: Vec<String> },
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
    /// Directory of CPU, indirect call and allocation profiles for this executable
    #[arg(long, conflicts_with = "trace")]
    profile: Option<PathBuf>,
    /// The runtime archive: its hook_<symbol> replaces guest function <symbol>, wrap_<symbol> replaces it and calls
    /// the original, sym_<symbol> receives the symbol's address, and weak imports it lacks are 0
    #[arg(long)]
    runtime: PathBuf,
    /// The folder optimizations/<version> of the game's version
    #[arg(long, conflicts_with = "trace")]
    optimizations: Option<PathBuf>,
}

#[derive(Args)]
struct Adapt {
    from: PathBuf,
    to: PathBuf,
    binary: PathBuf,
    /// The executable `from` was written for
    #[arg(long)]
    old: Option<PathBuf>,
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
    #[arg(long)]
    from: Option<String>,
    #[arg(long, requires = "from")]
    to: Vec<String>,
}

#[derive(Subcommand)]
enum Branches {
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

// The files of optimizations/<version>/ without the proofs
fn sources(dir: &Path) -> Result<BTreeMap<String, String>> {
    let mut files = BTreeMap::new();
    for entry in list(dir)? {
        let paths = if entry.is_dir() {
            list(&entry)?
        } else {
            vec![entry]
        };
        for path in paths
            .iter()
            .filter(|p| p.extension().is_none_or(|e| e != "lean"))
        {
            let name = path.strip_prefix(dir)?.to_string_lossy();
            files.insert(name.into_owned(), String::from_utf8(read(path)?)?);
        }
    }
    Ok(files)
}

// optimizations/<version>/ as the translator takes it
fn bundle(dir: &Path) -> Result<Vec<u8>> {
    let version = dir.file_name().unwrap_or_default().to_string_lossy();
    Ok(serde_json::to_vec(&(version, sources(dir)?))?)
}

// How the rules in `dir` apply to an executable, from a translation that writes nothing
fn applied(binary: &[u8], program: &Program, dir: &Path, runtime: &Path) -> Result<Report> {
    let rules = Optimizations::new(&bundle(dir)?, binary)?;
    let runtime = recomp::defined(&read(runtime)?)?;
    let mut drop = |_: &str, _: &[u8]| Ok(());
    Ok(recomp::translate(program, &mut drop, false, &runtime, None, &rules)?.optimizations)
}

impl Translate {
    fn run(self) -> Result<()> {
        tags::read()?;
        let binary = read(&self.binary)?;
        let rules = match self.optimizations {
            Some(dir) => Optimizations::new(&bundle(&dir)?, &binary)?,
            None => Optimizations::default(),
        };
        show(recomp::translate_into(
            &Program::parse(&binary)?,
            &self.out,
            self.trace,
            &recomp::defined(&read(&self.runtime)?)?,
            self.profile.as_deref(),
            &rules,
        )?)
    }
}

impl Adapt {
    fn run(self) -> Result<()> {
        let Self { from, to, .. } = &self;
        ensure!(!to.exists(), "{} exists", to.display());
        let report = |binary: &[u8]| applied(binary, &Program::parse(binary)?, from, &self.runtime);
        let binary = read(&self.binary)?;
        let new = report(&binary)?;
        let old = match &self.old {
            Some(old) => report(&read(old)?)?,
            None => Report::default(),
        };
        let executable = recomp::digest(&binary) + "\n";
        let mut files = vec![(to.join("executable"), executable.into_bytes())];
        for rule in &new.applied {
            for file in list(&from.join(rule))? {
                files.push((to.join(file.strip_prefix(from)?), read(&file)?));
            }
        }
        for rule in new.left.keys() {
            for (name, report) in [("old.c", &old), ("new.c", &new)] {
                let text = report.texts.get(rule).cloned().unwrap_or_default();
                files.push((self.texts.join(rule).join(name), text.into_bytes()));
            }
        }
        for (path, text) in files {
            fs::create_dir_all(path.parent().unwrap_or(to))?;
            fs::write(path, text)?;
        }
        show(format_args!("{new}\n"))
    }
}

impl Lean {
    fn run(self) -> Result<()> {
        let binary = read(&self.binary)?;
        let mut program = None;
        let mut sources = list(&self.translated)?;
        sources.retain(|p| p.extension().is_some_and(|e| e == "c"));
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
                let functions: Vec<_> = s.functions.iter().map(String::as_str).collect();
                lean(&options, &functions, &fs::read_to_string(file)?, None)
            } else {
                let p = match &program {
                    Some(p) => p,
                    None => program.insert(Program::parse(&binary)?),
                };
                let a = p.unique(&s.symbol);
                let a = a.with_context(|| format!("no {}", s.symbol))?;
                let function = format!("f_{a:x}");
                let head = format!("\nvoid {function}(Ctx *c) {{\n");
                let has = |p: &&PathBuf| fs::read_to_string(p).is_ok_and(|t| t.contains(&head));
                let source = sources.iter().find(has);
                let source = source.with_context(|| format!("no C of {}", s.symbol))?;
                let text = fs::read_to_string(source)?;
                match fs::read_to_string(source.with_extension("c.old")) {
                    Ok(old) => lean(&options, &[&function], &old, Some(&text)),
                    Err(_) => lean(&options, &[&function], &text, None),
                }
            };
            let lean = lean.with_context(|| line.to_owned())?;
            fs::write(self.out.join(s.module + ".lean"), lean)?;
        }
        Ok(())
    }
}

impl Branches {
    fn run(self) -> Result<()> {
        match self {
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
            } => {
                let (map, profile) = (fs::read_to_string(map)?, fs::read_to_string(profile)?);
                let (code, hints) = hints::hint(&read(&module)?, &map, &profile)?;
                fs::write(&module, code)?;
                println!("{hints} branch hints in {}", module.display());
            }
        }
        Ok(())
    }
}

impl Check {
    fn run(self) -> Result<()> {
        let binary = read(&self.binary)?;
        let program = Program::parse(&binary)?;
        let inserts = match (self.optimizations, self.runtime) {
            (Some(dir), Some(runtime)) => applied(&binary, &program, &dir, &runtime)?.inserts,
            _ => Vec::new(),
        };
        let report = check::run(&program, &self.out, &inserts)?;
        show(&report)?;
        let rejected = report.rejected.iter();
        let rejected = rejected.map(|(f, why)| format!("{f}\t{why}\n"));
        fs::write(self.out.join("rejected.tsv"), rejected.collect::<String>())?;
        let unset = report.unset.iter();
        let unset = unset.map(|(f, a, m, why)| format!("{f}\t{a:x}\t{m}\t{why}\n"));
        fs::write(self.out.join("unset.tsv"), unset.collect::<String>())?;
        for (name, list) in [
            ("idle.tsv", &report.idle),
            ("spare.tsv", &report.spare),
            ("saves.tsv", &report.saves),
        ] {
            let lines = list.iter().map(|(f, a, m)| format!("{f}\t{a:x}\t{m}\n"));
            fs::write(self.out.join(name), lines.collect::<String>())?;
        }
        // the proof ends where such a jump leads to a function
        if let Some(f) = report.lands.iter().find(|f| !f.contains(" _Unwind_")) {
            bail!("{f} jumps through a register with its frame in place");
        }
        if !report.together || !report.rejected.is_empty() {
            bail!("{} functions rejected", report.rejected.len());
        }
        Ok(())
    }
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
    for version in list(optimizations)? {
        for text in sources(&version)?.values() {
            let words = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
            called.extend(words.filter_map(|w| strong.get(w)));
        }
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
        Command::Optimizations { tags } => show(tags::table(&tags)?),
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
            let bundles = list(&c.optimizations)?.into_iter().map(|dir| {
                let version = dir.file_name().unwrap_or_default().to_string_lossy();
                Ok((version.into_owned(), bundle(&dir)?))
            });
            let bundles = bundles.collect::<Result<_>>()?;
            assets::page::page(&c.web, &c.llvm, &c.tools, &c.kits, &bundles, &c.out)
        }
        Command::Serve { dir, port } => assets::site::serve(&dir, port),
        Command::Relay(options) => options.run(),
    }
}
