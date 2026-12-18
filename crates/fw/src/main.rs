use std::{
    collections::BTreeSet,
    fmt, fs,
    io::{Write, stdout},
    ops::Range,
    path::PathBuf,
};

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use gimli::{BaseAddresses, CieOrFde, EhFrame, LittleEndian, UnwindSection};
use object::{
    Architecture, Object, ObjectSection, ObjectSymbol, RelocationFlags, SectionKind, SymbolKind,
    elf,
};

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
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Inspect { binary } => {
            let data =
                fs::read(&binary).with_context(|| format!("reading {}", binary.display()))?;
            write!(stdout().lock(), "{}", Binary::parse(&data)?)?;
            Ok(())
        }
    }
}

struct Binary {
    arch: Architecture,
    text: Range<u64>,
    function_symbols: usize,
    functions: BTreeSet<u64>,
    unwind: BTreeSet<u64>,
    pointer_relocations: usize,
    code_pointers: BTreeSet<u64>,
    needed: Vec<String>,
    imports: BTreeSet<String>,
    dlopen: BTreeSet<String>,
    compilers: Vec<String>,
}

impl Binary {
    fn parse(data: &[u8]) -> Result<Self> {
        let file = object::File::parse(data)?;
        let relative = match file.architecture() {
            Architecture::Aarch64 => elf::R_AARCH64_RELATIVE,
            Architecture::X86_64 => elf::R_X86_64_RELATIVE,
            arch => bail!("unsupported architecture {arch:?}"),
        };
        let section = |name| {
            file.section_by_name(name)
                .with_context(|| format!("no {name} section"))
        };
        let text = section(".text")?;
        let text = text.address()..text.address() + text.size();

        let symbols: Vec<u64> = file
            .symbols()
            .filter(|s| s.kind() == SymbolKind::Text && s.is_definition() && s.size() > 0)
            .map(|s| s.address())
            .collect();

        let eh = section(".eh_frame")?;
        let eh_frame = EhFrame::new(eh.data()?, LittleEndian);
        let bases = BaseAddresses::default()
            .set_eh_frame(eh.address())
            .set_text(text.start);
        let mut unwind = BTreeSet::new();
        let mut entries = eh_frame.entries(&bases);
        while let Some(entry) = entries.next()? {
            if let CieOrFde::Fde(fde) = entry {
                unwind.insert(fde.parse(UnwindSection::cie_from_offset)?.initial_address());
            }
        }

        let mut pointer_relocations = 0;
        let mut code_pointers = BTreeSet::new();
        for (_, reloc) in file.dynamic_relocations().into_iter().flatten() {
            let target = reloc.addend() as u64;
            if reloc.flags() == (RelocationFlags::Elf { r_type: relative })
                && text.contains(&target)
            {
                pointer_relocations += 1;
                code_pointers.insert(target);
            }
        }

        let needed = file
            .import_libraries()?
            .map(|lib| lib.map(|lib| String::from_utf8_lossy(lib.name()).into_owned()))
            .collect::<object::Result<Vec<_>>>()?;
        let imports = file
            .dynamic_symbols()
            .filter(|s| s.is_undefined())
            .map(|s| s.name().map(str::to_owned))
            .collect::<object::Result<_>>()?;

        let mut dlopen = BTreeSet::new();
        for s in file.sections().filter(|s| {
            matches!(
                s.kind(),
                SectionKind::ReadOnlyData | SectionKind::ReadOnlyString
            )
        }) {
            for word in s.data()?.split(|&b| b == 0) {
                if let Ok(name) = std::str::from_utf8(word)
                    && is_soname(name)
                    && !needed.iter().any(|n| n == name)
                {
                    dlopen.insert(name.to_owned());
                }
            }
        }

        let compilers = match file.section_by_name(".comment") {
            Some(comment) => comment
                .data()?
                .split(|&b| b == 0)
                .filter(|s| !s.is_empty())
                .map(|s| String::from_utf8_lossy(s).into_owned())
                .collect(),
            None => Vec::new(),
        };

        Ok(Self {
            arch: file.architecture(),
            text,
            function_symbols: symbols.len(),
            functions: symbols.into_iter().collect(),
            unwind,
            pointer_relocations,
            code_pointers,
            needed,
            imports,
            dlopen,
            compilers,
        })
    }
}

fn is_soname(s: &str) -> bool {
    let Some((stem, version)) = s.split_once(".so") else {
        return false;
    };
    let name_ok = stem.strip_prefix("lib").is_some_and(|n| {
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_+-.".contains(&b))
    });
    let version_ok = version.is_empty()
        || version.strip_prefix('.').is_some_and(|v| {
            v.split('.')
                .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        });
    name_ok && version_ok
}

impl fmt::Display for Binary {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let Self {
            arch,
            text,
            function_symbols,
            functions,
            unwind,
            pointer_relocations,
            code_pointers,
            needed,
            imports,
            dlopen,
            compilers,
        } = self;
        let mib = (text.end - text.start) as f64 / (1 << 20) as f64;
        writeln!(f, "arch           {arch:?}")?;
        writeln!(f, "text           {mib:.1} MiB at {:#x}", text.start)?;
        writeln!(
            f,
            "functions      {function_symbols} symbols at {} addresses",
            functions.len()
        )?;
        writeln!(
            f,
            "unwind         {} entries, {} at a function symbol",
            unwind.len(),
            unwind.intersection(functions).count()
        )?;
        writeln!(
            f,
            "code pointers  {} targets from {pointer_relocations} relocations, {} at a function symbol",
            code_pointers.len(),
            code_pointers.intersection(functions).count()
        )?;
        writeln!(
            f,
            "imports        {} from {}",
            imports.len(),
            needed.join(" ")
        )?;
        writeln!(
            f,
            "dlopen         {}",
            Vec::from_iter(dlopen.iter().map(String::as_str)).join(" ")
        )?;
        for compiler in compilers {
            writeln!(f, "compiler       {compiler}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_own_executable() {
        let data = fs::read(std::env::current_exe().unwrap()).unwrap();
        let binary = Binary::parse(&data).unwrap();
        assert!(binary.functions.len() > 100);
        assert!(binary.unwind.intersection(&binary.functions).count() > 100);
        assert!(binary.needed.iter().any(|n| n.starts_with("libc.so")));
    }

    #[test]
    fn recognizes_sonames() {
        for name in [
            "libGL.so.1",
            "libX11-xcb.so.1",
            "libsteam_api.so",
            "libstdc++.so.6",
            "libpipewire-0.3.so.0",
        ] {
            assert!(is_soname(name), "{name}");
        }
        for name in [
            "lib.so",
            "libfoo.so.",
            "libfoo.so.x",
            "foo.so.1",
            "libfoo.dll",
        ] {
            assert!(!is_soname(name), "{name}");
        }
    }
}
