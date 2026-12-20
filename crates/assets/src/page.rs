//! The page that builds the game in a visitor's browser. `glue` runs there. `page` assembles what the site hosts, from a
//! link of a stand-in for the game (`just kit`).
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use wasmparser::{Operator, Parser, Payload, TypeRef};

use crate::digest;

// The addresses Emscripten writes into game.js, by the exported symbol that holds them.
const RODATA: [&str; 2] = ["__rodata_start", "__rodata_end"];
const EM_ASM: [&str; 2] = ["__start_em_asm", "__stop_em_asm"];

#[derive(Default)]
struct Module<'a> {
    memory: u64,
    symbols: BTreeMap<&'a str, u64>,
    imports: BTreeSet<&'a str>,
    data: Vec<&'a [u8]>,
}

impl<'a> Module<'a> {
    fn parse(wasm: &'a [u8]) -> Result<Self> {
        let mut m = Self::default();
        let mut globals = Vec::new();
        for payload in Parser::new(0).parse_all(wasm) {
            match payload? {
                Payload::ImportSection(imports) => {
                    for import in imports.into_imports() {
                        let import = import?;
                        match import.ty {
                            TypeRef::Memory(memory) => m.memory = memory.initial << 16,
                            TypeRef::Global(_) => globals.push(None),
                            _ => _ = m.imports.insert(import.name),
                        }
                    }
                }
                Payload::GlobalSection(section) => {
                    for global in section {
                        globals.push(match global?.init_expr.get_operators_reader().read()? {
                            Operator::I32Const { value } => Some(u64::from(value as u32)),
                            Operator::I64Const { value } => Some(value as u64),
                            _ => None,
                        });
                    }
                }
                Payload::ExportSection(section) => {
                    for export in section {
                        let export = export?;
                        if export.kind == wasmparser::ExternalKind::Global
                            && let Some(&Some(at)) = globals.get(export.index as usize)
                        {
                            m.symbols.insert(export.name, at);
                        }
                    }
                }
                Payload::DataSection(section) => {
                    m.data = section
                        .into_iter()
                        .map(|d| Ok(d?.data))
                        .collect::<Result<_>>()?;
                }
                _ => {}
            }
        }
        Ok(m)
    }

    fn range(&self, names: [&str; 2]) -> Result<[u64; 2]> {
        let at = |name| {
            let at = self.symbols.get(name).copied();
            at.with_context(|| format!("the module does not export {name}"))
        };
        Ok([at(names[0])?, at(names[1])?])
    }

    // The C sources' inline JavaScript, a segment of its own.
    fn inline_js(&self) -> Result<&'a [u8]> {
        let [start, end] = self.range(EM_ASM)?;
        let mut same = self.data.iter().filter(|d| d.len() as u64 == end - start);
        match (same.next(), same.next()) {
            (Some(d), None) => Ok(d),
            _ => anyhow::bail!("the module's inline JavaScript was not found"),
        }
    }
}

/// The game.js of the stand-in, with `@{symbol}` or `@{symbol+offset}` for the addresses that depend on the game, and
/// what a module must agree on to use it.
#[derive(Serialize, Deserialize)]
struct Template {
    imports: BTreeSet<String>,
    inline_js: String,
    js: String,
}

const MEMORY: &str = "memory";

pub fn template(js: &str, wasm: &[u8]) -> Result<Vec<u8>> {
    ensure!(!js.contains("@{"), "game.js contains the template's marker");
    let m = Module::parse(wasm)?;
    let ([start, end], rodata) = (m.range(EM_ASM)?, m.range(RODATA)?);
    let mut js = js.to_owned();
    for (old, new) in [
        (
            format!("INITIAL_MEMORY = {};", m.memory),
            format!("INITIAL_MEMORY = @{{{MEMORY}}};"),
        ),
        (
            format!("ptr >= {} && ptr < {};", rodata[0], rodata[1]),
            format!("ptr >= @{{{}}} && ptr < @{{{}}};", RODATA[0], RODATA[1]),
        ),
    ] {
        ensure!(js.matches(&old).count() == 1, "game.js has no single {old}");
        js = js.replace(&old, &new);
    }
    const TABLE: &str = "var ASM_CONSTS = {\n";
    let from = js.find(TABLE).context("game.js has no ASM_CONSTS")? + TABLE.len();
    let to = from + js[from..].find("\n};").context("ASM_CONSTS has no end")?;
    let mut keys = 0;
    let table: Vec<String> = js[from..to]
        .lines()
        .map(|line| {
            let entry = line.strip_prefix("  ").and_then(|l| l.split_once(": "));
            let key = entry.and_then(|(k, rest)| Some((k.parse::<f64>().ok()? as u64, rest)));
            match key.filter(|(at, _)| (start..end).contains(at)) {
                Some((at, rest)) => {
                    keys += 1;
                    format!("  @{{{}+{}}}: {rest}", EM_ASM[0], at - start)
                }
                None => line.to_owned(),
            }
        })
        .collect();
    let inline_js = m.inline_js()?;
    let strings = inline_js.split(|&b| b == 0).filter(|s| !s.is_empty());
    let strings = strings.count();
    ensure!(
        keys == strings,
        "{keys} entries in ASM_CONSTS for {strings} strings"
    );
    js.replace_range(from..to, &table.join("\n"));
    Ok(serde_json::to_vec(&Template {
        imports: m.imports.iter().map(|&s| s.to_owned()).collect(),
        inline_js: digest(inline_js),
        js,
    })?)
}

/// The game.js of a module linked like the stand-in the template came from.
pub fn glue(template: &[u8], wasm: &[u8]) -> Result<String> {
    let template: Template = serde_json::from_slice(template)?;
    let mut m = Module::parse(wasm)?;
    if let Some(name) = m.imports.iter().find(|&&s| !template.imports.contains(s)) {
        anyhow::bail!("the game imports {name}, which this page does not provide");
    }
    ensure!(
        digest(m.inline_js()?) == template.inline_js,
        "the game links other inline JavaScript than this page provides"
    );
    m.symbols.insert(MEMORY, m.memory);
    let mut parts = template.js.split("@{");
    let mut js = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let (name, rest) = part.split_once('}').context("malformed template")?;
        let (name, offset) = name.split_once('+').unwrap_or((name, "0"));
        let at = m.symbols.get(name);
        let at = at.with_context(|| format!("the module does not export {name}"))?;
        js.push_str(&(at + offset.parse::<u64>()?).to_string());
        js.push_str(rest);
    }
    Ok(js)
}

#[cfg(not(target_family = "wasm"))]
pub use host::page;

#[cfg(not(target_family = "wasm"))]
mod host {
    use std::{
        collections::{BTreeMap, HashSet},
        fs,
        path::Path,
    };

    use anyhow::{Context, Result, ensure};
    use serde_json::{Value, json};

    use crate::{
        digest,
        site::{PAGE, entry, put, shell},
    };

    // The page takes the icon from the visitor's archive.
    const ICON: &str = "icon.png";
    const BUILD: [&str; 7] = [
        "OFL.txt",
        "build.js",
        "index.html",
        "style.css",
        "titillium-web-regular.woff2",
        "titillium-web-semibold.woff2",
        "worker.js",
    ];

    // The words of a command line as clang and lld print them.
    fn words(line: &str) -> Vec<String> {
        let (mut words, mut word, mut quoted, mut chars) =
            (Vec::new(), None::<String>, false, line.chars());
        while let Some(c) = chars.next() {
            match c {
                '"' => {
                    quoted = !quoted;
                    word.get_or_insert_default();
                }
                '\\' => word.get_or_insert_default().extend(chars.next()),
                c if c.is_whitespace() && !quoted => words.extend(word.take()),
                c => word.get_or_insert_default().push(c),
            }
        }
        words.extend(word);
        words
    }

    // The flags of a compiler command that `em++ -###` printed, without its files and search paths.
    fn compiler_flags(path: &Path) -> Result<Vec<String>> {
        let text = fs::read_to_string(path).with_context(|| format!("{}", path.display()))?;
        let command = text.lines().find(|l| l.contains("\"-###\""));
        let mut flags = Vec::new();
        let mut words = words(command.context("no compiler command")?)
            .into_iter()
            .skip(1);
        while let Some(word) = words.next() {
            match word.as_str() {
                "-Xclang" => _ = words.next(),
                "-mllvm" | "-target" => flags.extend([word, words.next().unwrap_or_default()]),
                "-###" => {}
                w if !w.starts_with('-')
                    || ["-o", "-I", "--sysroot="].iter().any(|p| w.starts_with(p)) => {}
                _ => flags.push(word),
            }
        }
        flags.push("-nostdinc".into());
        Ok(flags)
    }

    fn read(path: &Path) -> Result<Vec<u8>> {
        fs::read(path).with_context(|| format!("reading {}", path.display()))
    }

    // A file the page downloads: its size, digest and name in the store.
    type Stored = (usize, String, String);

    // What a browser links the game with: the command the SDK's linker recorded for the stand-in, with the stand-in's
    // own files and addresses left open, and every other file it read.
    fn kit(dir: &Path, keep: &mut impl FnMut(&[u8]) -> Result<Stored>) -> Result<Value> {
        let read = |name: &str| read(&dir.join(name));
        let mut inputs = BTreeMap::new();
        for entry in fs::read_dir(dir.join("link"))? {
            let path = entry?.path();
            let name = path.file_name().context("nameless input")?;
            let name = base(&name.to_string_lossy()).to_owned();
            inputs.insert(name, fs::read(&path)?);
        }
        inputs.remove("version.txt");
        let command = inputs.remove("response.txt").context("no linker command")?;
        let placed = String::from_utf8(read("placement.rsp")?)?;
        let placed: HashSet<_> = placed
            .split_whitespace()
            .filter_map(|w| w.strip_prefix("-Wl,--wrap="))
            .collect();
        let mut link = Vec::new();
        // An option and its values, or a file, per line.
        for line in String::from_utf8(command)?.lines() {
            let line = words(line);
            let (word, values) = line.split_first().context("empty linker option")?;
            let open = ["--global-base=", "--initial-memory="];
            match (word.as_str(), values) {
                ("-L" | "--Map", _) => {}
                ("--wrap", [name]) if placed.contains(name.as_str()) => {}
                ("-l", [library]) => link.push(format!("lib{library}.a")),
                // Emscripten drops the names after the link.
                ("--strip-debug", []) => {
                    link.extend(["--strip-all", "--keep-section=target_features"].map(Into::into));
                }
                (w, []) => match open.iter().find(|f| w.starts_with(**f)) {
                    Some(flag) => link.push((*flag).to_owned()),
                    None => link.push(base(w).to_owned()),
                },
                (w, values) if w.ends_with('=') => link.push(format!("{w}{}", values.join(","))),
                _ => link.extend(line),
            }
        }
        for name in ["f0000", "dispatch", "imports", "shaders"] {
            let name = format!("{name}.c.o");
            ensure!(inputs.remove(&name).is_some(), "the stand-in has no {name}");
        }
        let placement = match inputs.remove("placement.o") {
            Some(_) => {
                let source = String::from_utf8(read("placement.ii")?)?;
                let header = String::from_utf8(read("placement.h")?)?;
                ensure!(
                    source.matches(&header).count() == 1,
                    "placement.h is not in placement.ii"
                );
                let [before, after] = [0, 1].map(|i| source.split(&header).nth(i).unwrap());
                json!({
                    "flags": compiler_flags(&dir.join("placement.txt"))?,
                    "before": keep(before.as_bytes())?,
                    "after": keep(after.as_bytes())?,
                })
            }
            None => Value::Null,
        };
        let glue = super::template(&String::from_utf8(read("game.js")?)?, &read("game.wasm")?)?;
        let files = inputs
            .iter()
            .map(|(name, bytes)| Ok((name.clone(), keep(bytes)?)))
            .collect::<Result<BTreeMap<_, _>>>()?;
        Ok(json!({
            "compile": compiler_flags(&dir.join("compile.txt"))?,
            "placement": placement,
            "link": link,
            "glue": keep(&glue)?,
            "files": files,
        }))
    }

    // File names without directories, nor the random prefix of Emscripten's temporary one.
    fn base(path: &str) -> &str {
        const SYMBOLS: &str = "libemscripten_js_symbols.so";
        match path {
            p if p.starts_with('-') => p,
            p if p.ends_with(SYMBOLS) => SYMBOLS,
            p => p.rsplit('/').next().unwrap_or(p),
        }
    }

    /// Assembles the page (`web/build`) and all it downloads, but no game: the site's own page files for the game it
    /// will install, the LLVM and `fw` modules, and a link kit per memory width.
    pub fn page(
        web: &Path,
        llvm: &Path,
        tools: &Path,
        kits: &[(String, std::path::PathBuf)],
        out: &Path,
    ) -> Result<()> {
        let store = out.join("data");
        fs::create_dir_all(&store)?;
        let mut wanted = HashSet::new();
        let mut keep = |bytes: &[u8]| -> Result<Stored> {
            let (hash, size, name, _) = put(&store, bytes, wanted.len())?;
            wanted.insert(name.clone());
            Ok((size, hash, name))
        };
        let mut files = Vec::new();
        for name in PAGE.into_iter().filter(|&n| n != ICON) {
            let (size, hash, stored) = keep(&read(&web.join(name))?)?;
            files.push(entry(name, size as u64, hash, format!("data/{stored}")));
        }
        let mut modules = BTreeMap::new();
        for (name, path) in [
            ("llvm.js", llvm.with_extension("js")),
            ("llvm.wasm", llvm.with_extension("wasm")),
            ("fw.wasm", tools.to_owned()),
        ] {
            modules.insert(name, keep(&read(&path)?)?);
        }
        let kits = kits
            .iter()
            .map(|(bits, dir)| Ok((bits, kit(dir, &mut keep)?)))
            .collect::<Result<BTreeMap<_, _>>>()?;
        let kit =
            serde_json::to_string(&json!({"shell": files, "modules": modules, "kits": kits}))?;
        for file in fs::read_dir(&store)? {
            let file = file?;
            if !wanted.contains(&*file.file_name().to_string_lossy()) {
                fs::remove_file(file.path())?;
            }
        }
        let build = out.join("build");
        fs::create_dir_all(&build)?;
        for name in BUILD {
            fs::copy(web.join("build").join(name), build.join(name))
                .with_context(|| format!("copying build/{name}"))?;
        }
        fs::write(
            build.join("kit.json"),
            format!("{{\"id\":{:?},{}", &digest(kit.as_bytes())[..16], &kit[1..]),
        )?;
        // The service worker answers the outer one from the installed game.
        for dir in [out, &build] {
            fs::copy(web.join("install.js"), dir.join("install.js"))?;
        }
        // Until a build is committed the site has no game to open.
        fs::write(
            out.join("index.html"),
            "<!doctype html>\n<meta charset=\"utf-8\">\n<title>Factorio</title>\n<meta http-equiv=\"refresh\" content=\"0; url=build/\">\n<a href=\"build/\">Build Factorio from your game files</a>\n",
        )?;
        shell(web, out, &[], &[Vec::new()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // A module as the linker lays one out: imported memory and functions, addresses as exported globals, and data.
    fn module(imports: &[&str], pages: u8, asm: u8, js: &[u8]) -> Vec<u8> {
        let name = |s: &str| [&[s.len() as u8], s.as_bytes()].concat();
        let section = |id: u8, count: usize, body: Vec<u8>| {
            let size = body.len() + 1;
            [
                &[id, size as u8 & 127 | 128, (size >> 7) as u8, count as u8],
                &body[..],
            ]
            .concat()
        };
        let mut list: Vec<u8> = [name("env"), name("memory"), vec![2, 0, pages]].concat();
        for import in imports {
            list.extend([name("env"), name(import), vec![0, 0]].concat());
        }
        // i32.const takes values below 64 in one byte
        let symbols = [
            (RODATA[0], 1),
            (RODATA[1], 5),
            (EM_ASM[0], asm),
            (EM_ASM[1], asm + js.len() as u8),
        ];
        let globals = symbols
            .iter()
            .flat_map(|&(_, at)| [0x7f, 0, 0x41, at, 0x0b]);
        let exports = symbols.iter().zip(0..);
        let exports = exports.flat_map(|(&(s, _), i)| [name(s), vec![3, i]].concat());
        let data = [&[1, 1, b'r', 1, js.len() as u8], js].concat();
        [
            b"\0asm\x01\0\0\0".to_vec(),
            section(1, 1, vec![0x60, 0, 0]),
            section(2, 1 + imports.len(), list),
            section(6, 4, globals.collect()),
            section(7, 4, exports.collect()),
            section(11, 2, data),
        ]
        .concat()
    }

    fn js(memory: u32, asm: u8) -> String {
        format!(
            "var INITIAL_MEMORY = {memory};\nvar useCache = ptr >= 1 && ptr < 5;\nvar ASM_CONSTS = {{\n  {asm}: () => {{\n    f({{\n      3: 1\n    }});\n  }},\n  {}: $0 => g($0)\n}};\n",
            asm + 2
        )
    }

    #[test]
    fn the_glue_follows_the_module() -> Result<()> {
        let text = b"a\0bc\0";
        let template = template(&js(65536, 10), &module(&["f", "g"], 1, 10, text))?;
        assert_eq!(
            glue(&template, &module(&["g"], 2, 20, text))?,
            js(131_072, 20)
        );
        for other in [
            module(&["h"], 2, 20, text),
            module(&["g"], 2, 20, b"a\0bd\0"),
        ] {
            assert!(glue(&template, &other).is_err());
        }
        Ok(())
    }
}
