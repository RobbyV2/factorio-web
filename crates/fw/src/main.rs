use std::{
    collections::BTreeMap,
    fs,
    io::{Write, stdin, stdout},
    path::PathBuf,
};

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use recomp::Program;

mod relay;

#[derive(Parser)]
#[command(about = "Tooling for the Factorio web port")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Summarize what the translator reads from a game executable
    Inspect { binary: PathBuf },
    /// Translate an AArch64 executable to C, a relocated image and metadata
    Translate {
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
    },
    /// Record how often a linked module takes its branches, and pass that on to the browser's compiler
    #[command(subcommand)]
    Branches(Branches),
    /// Translate a stand-in for a game: empty functions that use all the runtime defines, listed on stdin by
    /// `llvm-nm --defined-only --format=posix`
    StandIn { out: PathBuf },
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
    /// Assemble the web site from the page sources, a game data directory, the linked game module (.js) and the output
    /// of `cache`
    Site {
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
    },
    /// Assemble the page that builds the game from a visitor's archive, which holds no game file
    Page {
        web: PathBuf,
        /// LLVM as WebAssembly (`just llvm`), without extension
        llvm: PathBuf,
        /// This crate as WebAssembly
        tools: PathBuf,
        out: PathBuf,
        /// A linked stand-in per memory width, such as 32=build/kit
        #[arg(long = "kit", value_parser = |s: &str| s.split_once('=').map(|(b, d)| (b.to_owned(), PathBuf::from(d))).ok_or("expected <bits>=<dir>"))]
        kits: Vec<(String, PathBuf)>,
    },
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

fn main() -> Result<()> {
    let read = |binary: &PathBuf| {
        fs::read(binary).with_context(|| format!("reading {}", binary.display()))
    };
    match Cli::parse().command {
        Command::Inspect { binary } => {
            write!(stdout().lock(), "{}", Program::parse(&read(&binary)?)?)?;
        }
        Command::Translate {
            binary,
            out,
            trace,
            profile,
            runtime,
        } => {
            let runtime = recomp::defined(&read(&runtime)?)?;
            let stats = recomp::translate_into(
                &Program::parse(&read(&binary)?)?,
                &out,
                trace,
                &runtime,
                profile.as_deref(),
            )?;
            write!(stdout().lock(), "{stats}")?;
        }
        Command::Branches(Branches::Count { module, map, key }) => {
            let (code, list) = recomp::hints::count(&read(&module)?, &fs::read_to_string(map)?)?;
            fs::write(module, code)?;
            fs::write(key, list)?;
        }
        Command::Branches(Branches::Collect { key, counts, out }) => {
            let profile = recomp::hints::collect(&fs::read_to_string(key)?, &read(&counts)?)?;
            fs::write(out, profile)?;
        }
        Command::Branches(Branches::Hint {
            module,
            map,
            profile,
        }) => {
            let (map, profile) = (fs::read_to_string(map)?, fs::read_to_string(profile)?);
            let (code, hints) = recomp::hints::hint(&read(&module)?, &map, &profile)?;
            fs::write(&module, code)?;
            println!("{hints} branch hints in {}", module.display());
        }
        Command::StandIn { out } => {
            let defined = stdin()
                .lines()
                .filter_map(|line| match line {
                    Ok(line) => {
                        let mut words = line.split(' ');
                        let name = words.next()?.to_owned();
                        Some(Ok((name, matches!(words.next()?, "T" | "W"))))
                    }
                    Err(e) => Some(Err(e)),
                })
                .collect::<Result<BTreeMap<_, _>, _>>()?;
            let runtime = defined.keys().cloned().collect();
            recomp::translate_into(&Program::stand_in(&defined), &out, false, &runtime, None)?;
            recomp::write_if_changed(
                &out.join("shaders.c"),
                assets::shaders(Vec::new())?.0.as_bytes(),
            )?;
        }
        Command::Assets { game, out } => {
            let (c, stats) = assets::shaders(assets::read_shaders(&game)?)?;
            fs::create_dir_all(&out)?;
            recomp::write_if_changed(&out.join("shaders.c"), c.as_bytes())?;
            write!(stdout().lock(), "{stats}")?;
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
        }
        Command::Site {
            web,
            data,
            module,
            memory64,
            decoder,
            cache,
            out,
        } => {
            write!(
                stdout().lock(),
                "{}",
                assets::site::site(
                    &web,
                    &data,
                    &module,
                    memory64.as_deref(),
                    decoder.as_deref(),
                    &cache,
                    &out,
                )?
            )?;
        }
        Command::Page {
            web,
            llvm,
            tools,
            out,
            kits,
        } => assets::page::page(&web, &llvm, &tools, &kits, &out)?,
        Command::Serve { dir, port } => assets::site::serve(&dir, port)?,
        Command::Relay(options) => options.run()?,
    }
    Ok(())
}
