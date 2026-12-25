mod support;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use recomp::{Optimizations, Program, digest, open, prefetch, translate, translate_into};
use support::{first_difference, ok, run};

const TESTS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests");

fn aarch64(out: &Path, args: &[&str]) {
    ok(support::aarch64("clang")
        .args([
            "-nostdlib",
            "-ffreestanding",
            "-fno-stack-protector",
            "-mno-outline-atomics",
            "-funwind-tables",
            "-fno-math-errno",
        ])
        .args(args)
        .current_dir(format!("{TESTS}/guest"))
        .arg("-o")
        .arg(out))
    .unwrap();
}

fn wasm(
    elf: &Path,
    dir: &Path,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
    optimizations: &Optimizations,
) -> Output {
    let out = dir.join("out");
    let _ = fs::remove_dir_all(&out);
    let data = fs::read(elf).unwrap();
    let stats = translate_into(
        &Program::parse(&data).unwrap(),
        &out,
        false,
        runtime,
        profile,
        optimizations,
    )
    .unwrap();
    if profile.is_some() {
        assert!(stats.hot > 0, "{stats}");
    }
    assert!(stats.unsupported.is_empty(), "{stats}");
    let mut sources: Vec<PathBuf> = fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "c"))
        .collect();
    sources.push(format!("{TESTS}/host/host.c").into());
    let (module, map) = (dir.join("module.wasm"), dir.join("module.map"));
    ok(Command::new("clang")
        .args([
            "--target=wasm32",
            "-O2",
            "-matomics",
            "-mbulk-memory",
            "-msimd128",
            "-mtail-call",
            "-mnontrapping-fptoint",
            "-fno-strict-aliasing",
            "-ffp-contract=off",
            "-nostdlib",
            "-Wl,--no-entry,--shared-memory,--initial-memory=67108864,--max-memory=67108864",
        ])
        .arg(format!("-Wl,-Map={}", map.display()))
        .arg("-I")
        .arg(&out)
        .args(&sources)
        .arg("-o")
        .arg(&module))
    .unwrap();
    let bytes = fs::read(&module).unwrap();
    let open = open::check(&bytes, &fs::read_to_string(&map).unwrap()).unwrap();
    // a stub of the host answers for itself
    let seen: Vec<_> = open
        .iter()
        .filter(|o| o.seen.is_some() && !o.function.starts_with("imp_"))
        .map(|o| (&o.function, o.at))
        .collect();
    assert!(
        seen.is_empty(),
        "NaN bits of the engine reach the guest: {seen:x?}"
    );
    run(Command::new("node")
        .arg(format!("{TESTS}/host/host.mjs"))
        .arg(&module)
        .arg(out.join("image.bin")))
    .unwrap()
}

fn compare(name: &str, want: &[&str], translated: &[&[&str]]) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join(name);
    aarch64(&elf, &[&["-static-pie"], want].concat());
    let want = run(Command::new("qemu-aarch64").args(["-cpu", "max"]).arg(&elf)).unwrap();
    for args in translated {
        let out = dir.join(args.last().unwrap());
        aarch64(&out, &args[..args.len() - 1]);
    }
    let elf = translated
        .last()
        .map_or(elf, |a| dir.join(a.last().unwrap()));
    let got = wasm(&elf, &dir, &BTreeSet::new(), None, &Default::default());
    if let Some(d) = first_difference(&want.stdout, &got.stdout) {
        panic!("{d}\n{}", String::from_utf8_lossy(&got.stderr));
    }
    assert_eq!(got.status.code(), want.status.code());
}

fn diff(name: &str, args: &[&str]) {
    compare(name, args, &[]);
}

#[test]
fn arith() {
    diff("arith", &["arith.c"]);
    let c = fs::read_to_string(Path::new(env!("CARGO_TARGET_TMPDIR")).join("arith/out/f0000.c"))
        .unwrap();
    assert!(c.contains(" / 10ull;") && c.contains(" / 60ull;"));
}

#[test]
fn arith_o0() {
    diff("arith_o0", &["arith.c", "-O0"]);
}

#[test]
fn mem() {
    diff("mem", &["mem.c"]);
}

#[test]
fn grouped_allocations() {
    // Use the same expressions the translator writes into placement.h.
    #[path = "../src/proof/occupancy.rs"]
    #[allow(dead_code)]
    mod occupancy;

    let js = Path::new(env!("CARGO_TARGET_TMPDIR")).join("groups.js");
    let mut compiler = Command::new("../../third_party/emsdk/upstream/emscripten/em++");
    ok(compiler
        .args([
            "-m64",
            "-pthread",
            "-UNDEBUG",
            "-fwasm-exceptions",
            "-sWASM_LEGACY_EXCEPTIONS=0",
            "-sMALLOC=mimalloc",
            "-sALLOW_MEMORY_GROWTH",
            "-sENVIRONMENT=node",
            "-Isrc",
        ])
        .args([
            format!("-Dattempted(mask,slot)=({})", occupancy::attempted!()),
            format!("-Dmark(mask,slot)=({})", occupancy::mark!()),
            format!("-Dadmit(charge,available)=({})", occupancy::admit!()),
        ])
        .args(["tests/host/groups.cpp", "-o"])
        .arg(&js))
    .unwrap();
    ok(Command::new("node").arg(js)).unwrap();
}

#[test]
fn profiled_prefetch() {
    let c = profiled("mem", &[]);
    assert_eq!(c.matches("M(first_) +").count(), 3);
    let (_, guard) = c.split_once("__builtin_expect(").unwrap();
    let guard = guard.split_once(", 1)").unwrap().0;
    // Check the emitted C predicate against the verified Rust model.
    let mut checks = format!("#define take(last_,pages_) ({guard})\n");
    for pages in [0, 1, 1024, 65536, 262144, 1u64 << 48] {
        let limit = pages << 16;
        for end in [
            0,
            127,
            128,
            129,
            limit.wrapping_sub(1),
            limit,
            limit + 1,
            u64::MAX,
        ] {
            let take = u8::from(prefetch::readable(end, 128, pages));
            checks.push_str(&format!(
                "_Static_assert(take({end}ull,{pages}ull) == {take}, \"guard\");\n"
            ));
        }
    }
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("profiled-mem/guard.c");
    fs::write(&file, checks).unwrap();
    ok(Command::new("clang").arg("-fsyntax-only").arg(file)).unwrap();
}

#[test]
fn branch() {
    diff("branch", &["branch.c"]);
}

#[test]
fn branch_o0() {
    diff("branch_o0", &["branch.c", "-O0"]);
}

fn profiled(name: &str, callees: &[&str]) -> String {
    profile_calls(name, "main", callees, &[])
}

fn profile_calls(name: &str, caller: &str, callees: &[&str], counted: &[&str]) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("profiled-{name}"));
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join(name);
    aarch64(&elf, &["-static-pie", &format!("{name}.c"), "-O0"]);
    let data = fs::read(&elf).unwrap();
    let p = Program::parse(&data).unwrap();
    let frame = |name: &str| {
        serde_json::json!({
            "functionName": format!("f_{:x}", p.names[name].first().unwrap()),
            "url": "wasm://wasm/main.wasm"
        })
    };
    let children: Vec<_> = (2..2 + callees.len()).collect();
    let mut nodes = vec![serde_json::json!({
        "id": 1, "callFrame": frame(caller), "hitCount": 100, "children": children
    })];
    for (id, name) in children.iter().zip(callees) {
        nodes.push(serde_json::json!({"id": id, "callFrame": frame(name), "hitCount": 40}));
    }
    let profile = serde_json::json!({"nodes": nodes});
    fs::write(dir.join("test.cpuprofile"), profile.to_string()).unwrap();
    if !counted.is_empty() {
        let start = *p.names[caller].first().unwrap();
        let blr = (start..p.symbols[&start])
            .step_by(4)
            .find(|&pc| p.word(pc).unwrap() & 0xffff_fc1f == 0xd63f_0000)
            .unwrap();
        let base = 0x100_0000u64;
        let mut bytes = 2u64.to_le_bytes().to_vec();
        for (i, name) in counted.iter().enumerate() {
            let t = base + p.names[name].first().unwrap();
            bytes.extend(t.to_le_bytes());
            bytes.extend(((base + blr + 4) as u32).to_le_bytes());
            bytes.extend((500u32 - i as u32 * 100).to_le_bytes());
        }
        fs::write(dir.join("test.calls"), bytes).unwrap();
    }
    let want = run(Command::new("qemu-aarch64").args(["-cpu", "max"]).arg(&elf)).unwrap();
    let got = wasm(
        &elf,
        &dir,
        &BTreeSet::new(),
        Some(&dir),
        &Default::default(),
    );
    assert_eq!(
        want.status,
        got.status,
        "{}",
        String::from_utf8_lossy(&got.stderr)
    );
    assert_eq!(want.stdout, got.stdout);
    fs::read_to_string(dir.join("out/f0000.c")).unwrap()
}

#[test]
fn profiled_indirect_calls() {
    // Train on one target. branch.c's loop also calls the three targets absent from the profile.
    let c = profiled("branch", &["f0", "pair", "observe_pair", "early"]);
    assert!(c.contains("__builtin_expect(t_ =="));
    assert!(c.contains("MEM(V128, a_, 32) = (v128){x20, x19}"));
    assert!(c.contains("PX(0), PX(1), PX(30)"));
    assert!(c.contains("*(V128*)(c->x + 19) = (v128){x19, x20}"));
    assert!(c.contains("x0 = c->x[0], x1 = c->x[1]"));
    assert!(c.contains("x16 = c->x[16], x17 = c->x[17]"));
    assert!(!c.contains("v128 pair_0 ="));
    assert!(c.contains("x19 = pair_19[0], x20 = pair_19[1]"));
    assert!(!c.contains("x21 = c->x[21]"));
    assert!(c.contains("x29 = c->x[29], x30 = c->x[30], sp = c->sp"));
    assert!(!c.contains("v128 pair_29 ="));
    assert!(c.contains("if (!x0) {return;}"));
    assert!(c.contains("if (!x1) {return;}"));
    assert!(c.contains("if (csub64(fa_, fb_, 0)) {PX(0); return;}"));
    assert!(c.contains("if (x1) {PX(0); goto L_"));
    let dispatch = Path::new(env!("CARGO_TARGET_TMPDIR")).join("profiled-branch/out/dispatch.c");
    assert!(
        fs::read_to_string(dispatch)
            .unwrap()
            .contains("void group_1(")
    );
}

#[test]
fn profiled_inline_calls() {
    let c = profile_calls(
        "inline",
        "main",
        &["combine", "adjust"],
        &["nested", "other", "fallback"],
    );
    // The game can store a function pointer at runtime. The hottest counted
    // target has no relocation and calls another function. The fourth misses.
    let elf =
        fs::read(Path::new(env!("CARGO_TARGET_TMPDIR")).join("profiled-inline/inline")).unwrap();
    let p = Program::parse(&elf).unwrap();
    let entry = p.names["nested"].first().unwrap();
    assert!(!p.code_pointers.contains(entry));
    assert!(c.contains(&format!(")) inline_{entry:x}(c); else ")));
    assert_eq!(c.matches("always_inline").count(), 4);
    assert_eq!(c.matches("__builtin_expect(t_ ==").count(), 3);
    assert!(c.contains(")) inline_"));
    assert!(c.contains("(c); else guest_call(c, t_);"));
    assert!(c.contains("TAIL(f_"));
}

#[test]
fn profiled_typed_leaf() {
    // calls.c also calls the same leaf through a volatile function pointer.
    // Hot, keeps_state has v8 as a scalar, though the functions it calls also use the upper half.
    let c = profile_calls("calls", "leaf_caller", &["leaf_sum", "keeps_state"], &[]);
    let (_, rest) = c.split_once("always_inline)) u64 inline_leaf_").unwrap();
    let (entry, _) = rest.split_once('(').unwrap();
    assert!(c.contains(&format!("inline_leaf_{entry}(c, c->x[0], x1, v0)")));
    let public = format!("void f_{entry}(Ctx *c) {{ c->x[0] = leaf_{entry}(");
    assert_eq!(c.matches(&public).count(), 1);
}

#[test]
fn profiled_flags() {
    let c = profiled("flags", &["choose"]);
    for tag in 4..=7 {
        assert!(c.contains(&format!("ft_ = {tag};")));
    }
    assert!(c.contains("c->nzcv = packed_flags("));
    assert!(c.contains("cc(packed_flags("));
}

#[test]
fn profiled_vtable_tail_calls() {
    // Only adjust unconditionally jumps to body. The loop also takes a conditional
    // fallback. Two thunks share one destination and a direct call explains overlap.
    let c = profiled("vtable", &["body", "shared", "overlap"]);
    let elf =
        fs::read(Path::new(env!("CARGO_TARGET_TMPDIR")).join("profiled-vtable/vtable")).unwrap();
    let entry = *Program::parse(&elf).unwrap().names["adjust"]
        .first()
        .unwrap();
    assert_eq!(c.matches("__builtin_expect(t_ ==").count(), 1);
    assert!(c.contains(&format!("f_{entry:x}(c); else guest_call(c, t_);")));
}

#[test]
fn calls() {
    diff("calls", &["calls.c"]);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("calls");
    let elf = fs::read(dir.join("calls")).unwrap();
    let entry = Program::parse(&elf).unwrap().names["leaf_sum"]
        .first()
        .copied()
        .unwrap();
    let c = fs::read_to_string(dir.join("out/f0000.c")).unwrap();
    assert!(c.contains(&format!(
        "extern u64 leaf_{entry:x}(Ctx *c, u64 x0, u64 x1, v128 v0)"
    )));
    assert!(c.contains(&format!(
        "void f_{entry:x}(Ctx *c) {{ c->x[0] = leaf_{entry:x}("
    )));
}

#[test]
fn frame() {
    diff("frame", &["frame.c"]);
}

#[test]
fn bank() {
    diff("bank", &["bank.c"]);
    diff("bank_o0", &["bank.c", "-O0"]);
}

#[test]
fn fp() {
    diff("fp", &["fp.c"]);
}

// Every guard computes from the operands again, so one fixed NaN for all open results changes no output.
#[test]
fn settling_keeps_every_value() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("settled");
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join("fp");
    aarch64(&elf, &["-static-pie", "fp.c"]);
    let want = wasm(
        &elf,
        &dir,
        &BTreeSet::new(),
        None,
        &Optimizations::default(),
    );
    let module = dir.join("module.wasm");
    let bytes = fs::read(&module).unwrap();
    let map = fs::read_to_string(dir.join("module.map")).unwrap();
    let open = open::check(&bytes, &map).unwrap();
    assert!(open.len() > 100);
    let bytes = open::fix(&bytes, &open.iter().collect::<Vec<_>>()).unwrap();
    fs::write(&module, bytes).unwrap();
    let got = run(Command::new("node")
        .arg(format!("{TESTS}/host/host.mjs"))
        .arg(&module)
        .arg(dir.join("out/image.bin")))
    .unwrap();
    assert_eq!(first_difference(&want.stdout, &got.stdout), None);
}

#[test]
fn profiled_arithmetic() {
    let c = profiled("fp", &[]);
    assert!(c.contains("f32 fp_0 ="));
    assert!(c.contains("f64 fp_0 ="));
    assert!(c.contains("__builtin_expect(fused64(fp_2) && fused64(fp_3), 1)"));
    assert!(c.contains("v27 = fp_0;"));
    assert!(c.contains("__builtin_expect(fused64(fp_0), 1)"));
    assert!(c.contains("v30 = (v128)(f64x2){fadd64("));
}

#[test]
fn simd() {
    diff("simd", &["simd.c"]);
}

#[test]
fn atomic() {
    diff("atomic", &["atomic.c"]);
}

#[test]
fn atomic_lse() {
    diff("atomic_lse", &["atomic.c", "-march=armv8.1-a"]);
}

#[test]
fn unwind() {
    diff("unwind", &["unwind.c"]);
}

#[test]
fn crypto() {
    diff("crypto", &["crypto.c", "-march=armv8.2-a+aes+sha2+sha3"]);
}

const THROW: [&str; 5] = [
    "-std=c++14",
    "-Wl,--eh-frame-hdr",
    "-lsupc++",
    "-lgcc_eh",
    "-lgcc",
];

#[test]
fn throw() {
    diff("throw", &[&["throw.cc"], &THROW[..]].concat());
}

#[test]
fn pads() {
    diff("pads", &[&["throw.cc", "pads.cc"], &THROW[..]].concat());
}

#[test]
fn plt() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("plt");
    let lib = format!("-L{}", dir.display());
    compare(
        "plt",
        &["plt.c", "stub.c"],
        &[
            &["-shared", "-fPIC", "stub.c", "libstub.so"],
            &["-pie", "plt.c", &lib, "-lstub", "plt-dynamic"],
        ],
    );
}

// host.c's hook_hooked replaces the guest's hooked() and wrap_wrapped wraps its wrapped(), for direct calls and calls
// through a pointer alike; the wrapper calls the original and, through sym_twice, the guest's twice()
#[test]
fn hook() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hook");
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join("hook");
    aarch64(&elf, &["-static-pie", "hook.c"]);
    let runtime = ["hook_hooked", "wrap_wrapped", "sym_twice"].map(String::from);
    let got = wasm(
        &elf,
        &dir,
        &BTreeSet::from(runtime),
        None,
        &Default::default(),
    );
    assert_eq!(
        String::from_utf8_lossy(&got.stdout),
        "direct 0000000000000065\npointer 0000000000000066\nwrapped 0000000000000506\nwrapped pointer 0000000000000608\n",
        "{}",
        String::from_utf8_lossy(&got.stderr)
    );
}

// a hook fails translation when local functions of several files share its name
#[test]
fn hook_ambiguous() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hook_ambiguous");
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join("hook_ambiguous");
    aarch64(&elf, &["-static-pie", "hook.c", "hook_again.c"]);
    let data = fs::read(&elf).unwrap();
    let runtime = BTreeSet::from(["hook_hooked".into()]);
    let e = translate_into(
        &Program::parse(&data).unwrap(),
        &dir.join("out"),
        false,
        &runtime,
        None,
        &Default::default(),
    );
    assert_eq!(
        e.err().map(|e| e.to_string()).as_deref(),
        Some("hook_hooked: 2 symbols are named hooked")
    );
}

// An edit and a replacement hold in a program whose addresses all differ. Another instruction or constant leaves the
// edit out, or fails for the program the rules name. So does the lack of the replacement, which the edit needs.
#[test]
fn rules() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rules");
    fs::create_dir_all(&dir).unwrap();
    let build = |name: &str, args: &[&str]| {
        let elf = dir.join(name);
        aarch64(&elf, &[&["-static-pie", "rules.c"], args].concat());
        (fs::read(&elf).unwrap(), elf)
    };
    let files = [
        (
            "scan/rule.toml",
            r#"needs = "replaced"
            functions = { scan = "" }
            edit = [
                { at = 0x14, before = true, insert = "scan.h" },
                { at = 0x18, insert = "if (x10 == 1) x2 += MEM(U64, @bias, 0) << 32;" },
            ]"#,
        ),
        (
            "scan/scan.h",
            "{
              const u64 pages_ = __builtin_wasm_memory_size(0);
              const u64 base_ = MEM(U64, x0, 0), span_ = 7, last_ = base_ + span_;
              if (CAN_READ && base_ % 8 == 0) x2 += 0x100;
            }",
        ),
        (
            "replaced/rule.toml",
            r#"replace = "replaced.cpp"
            functions = { replaced = "" }"#,
        ),
        (
            "replaced/replaced.cpp",
            r#"#include "rt.h"
            void f_@finish(Ctx *);
            void hook_replaced(Ctx *c) { c->x[0] += 0x100; f_@finish(c); }"#,
        ),
    ];
    let mut files = BTreeMap::from(files.map(|(path, text)| (path.to_owned(), text.to_owned())));
    let report = |files: &BTreeMap<String, String>, data: &[u8]| {
        let (program, runtime) = (Program::parse(data)?, BTreeSet::new());
        let rules = Optimizations::new(&serde_json::to_vec(&("test", files))?, data)?;
        let stats = translate(&program, &mut |_, _| Ok(()), false, &runtime, None, &rules)?;
        anyhow::Ok(stats.optimizations)
    };
    let (first, _) = build("first", &[]);
    let (moved, elf) = build("moved", &["-DMOVED"]);
    // What a replacement reads of its caller's registers can show in the text of an edited function.
    for rule in ["replaced", "scan"] {
        let now = report(&files, &first).unwrap().left[rule].clone();
        assert_eq!(now, report(&files, &moved).unwrap().left[rule]);
        let toml = files.get_mut(&format!("{rule}/rule.toml")).unwrap();
        *toml = toml.replace(&format!("{rule} = \"\""), now.strip_prefix("now ").unwrap());
    }
    let mut alone = files.clone();
    alone.retain(|path, _| !path.starts_with("replaced/"));
    let left = report(&alone, &first).unwrap().left;
    assert_eq!(left["scan"], "needs replaced");
    for change in ["-DLIMIT=8", "-DSTEP=7"] {
        let (data, _) = build("changed", &[change]);
        let left = report(&files, &data).unwrap();
        assert!(left.left.keys().eq(["scan"]) && left.applied.contains("replaced"));
        files.insert("executable".into(), digest(&data));
        let error = report(&files, &data).err().unwrap().to_string();
        assert!(error.contains(&left.left["scan"]), "{error}");
    }
    files.insert("executable".into(), digest(&moved));
    let bundle = serde_json::to_vec(&("test", files)).unwrap();
    let rules = Optimizations::new(&bundle, &moved).unwrap();
    let got = wasm(&elf, &dir, &BTreeSet::new(), None, &rules);
    assert_eq!(
        String::from_utf8_lossy(&got.stdout),
        "scan 0000000604000103\nreplaced 0000000000000104\n",
        "{}",
        String::from_utf8_lossy(&got.stderr)
    );
}

// A replacement gets the text of a function with its stores and calls renamed, if each change is found as often as it says.
#[test]
fn copies() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("copies");
    fs::create_dir_all(&dir).unwrap();
    let elf = dir.join("copies");
    aarch64(&elf, &["-static-pie", "-O0", "rules.c"]);
    let data = fs::read(&elf).unwrap();
    let code = "#include \"rt.h\"\nvoid wrap_finish(Ctx *c, Fn *f) { f(c); }\nCOPIES\n";
    let text = |digest: &str, times: usize| {
        let toml = format!(
            r#"replace = "copied.cpp"
            functions = {{ finish = "{digest}" }}
            copy = [{{ function = "finish", change = [{{ old = "return;", new = "goto L+0;", times = {times} }}] }}]"#
        );
        let files = [("copied/rule.toml", &toml[..]), ("copied/copied.cpp", code)];
        let bundle = serde_json::to_vec(&("test", BTreeMap::from(files)))?;
        let rules = Optimizations::new(&bundle, &data)?;
        let mut copied = String::new();
        let mut out = |name: &str, bytes: &[u8]| {
            if name == "f_copied.c" {
                copied = String::from_utf8(bytes.to_vec())?;
            }
            Ok(())
        };
        let program = Program::parse(&data)?;
        let stats = translate(&program, &mut out, false, &BTreeSet::new(), None, &rules)?;
        anyhow::Ok((stats.optimizations, copied))
    };
    let left = text("", 1).unwrap().0.left["copied"].clone();
    let digest = left.rsplit('"').nth(1).unwrap();
    let (report, copied) = text(digest, 1).unwrap();
    assert!(report.applied.contains("copied"));
    let a = 0x100_0000 + Program::parse(&data).unwrap().unique("finish").unwrap();
    for part in [
        format!("template <> void call<{a:#x}ull>(Ctx *);"),
        format!("\ntemplate <> void call<{a:#x}ull>(Ctx *c) {{"),
        format!("goto L_{:x};", a - 0x100_0000),
        "PUT(U64, ".into(),
    ] {
        assert!(copied.contains(&part), "no {part} in\n{copied}");
    }
    let error = text(digest, 2).err().unwrap().to_string();
    assert!(
        error.contains("\"return;\" is 1 times in finish, not 2"),
        "{error}"
    );
}
