// Translates the guest programs of the translator's own tests and checks every function, then makes wrong edits in the
// emitted C and expects each to be rejected.
#[path = "../../recomp/tests/support/mod.rs"]
#[allow(dead_code)]
mod support;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use rayon::prelude::*;
use recomp::{Insert, Optimizations, Program, translate, translate_into};

const GUEST: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../recomp/tests/guest");

const THROW: [&str; 6] = [
    "throw.cc",
    "-std=c++14",
    "-Wl,--eh-frame-hdr",
    "-lsupc++",
    "-lgcc_eh",
    "-lgcc",
];

struct Guest {
    data: Vec<u8>,
    out: PathBuf,
    inserts: Vec<Insert>,
}

impl Guest {
    // `hot` translates every function as one a profile found hot: inlined, specialized, with returns that skip epilogues.
    fn new(name: &str, args: &[&str], hot: bool, rules: impl Fn(&[u8]) -> Optimizations) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}{}", u8::from(hot)));
        fs::create_dir_all(&dir).unwrap();
        let elf = dir.join("guest");
        let base = [
            "-nostdlib",
            "-ffreestanding",
            "-fno-stack-protector",
            "-mno-outline-atomics",
            "-funwind-tables",
            "-fno-math-errno",
        ];
        support::ok(
            support::aarch64("clang")
                .args(base)
                .args(args)
                .current_dir(GUEST)
                .arg("-o")
                .arg(&elf),
        )
        .unwrap();
        let data = fs::read(&elf).unwrap();
        let out = dir.join("out");
        let _ = fs::remove_dir_all(&out);
        let program = Program::parse(&data).unwrap();
        let nodes: Vec<String> = program
            .symbols
            .keys()
            .map(|a| {
                format!(
                    r#"{{"id":{a},"hitCount":100,"callFrame":{{"functionName":"f_{a:x}","url":"wasm://wasm/main.wasm"}}}}"#
                )
            })
            .collect();
        let profile = format!(r#"{{"nodes":[{}]}}"#, nodes.join(","));
        fs::write(dir.join("test.cpuprofile"), profile).unwrap();
        let profile = hot.then_some(dir.as_path());
        let rules = rules(&data);
        let stats =
            translate_into(&program, &out, false, &BTreeSet::new(), profile, &rules).unwrap();
        let inserts = stats.optimizations.inserts;
        Self { data, out, inserts }
    }

    fn rejected(&self) -> Vec<(String, String)> {
        let report = check::run(
            &Program::parse(&self.data).unwrap(),
            &self.out,
            &self.inserts,
        )
        .unwrap();
        assert!(report.together, "{report}");
        // the kernel reads registers a program need not set; the game makes no system calls itself
        let own = |why: &str| why.contains("system call");
        report
            .rejected
            .into_iter()
            .filter(|(_, why)| !own(why))
            .collect()
    }
}

#[test]
fn reports_every_rejected_body() {
    let guest = Guest::new("all_bad", &["rules.c"], false, |_| Optimizations::default());
    let path = guest.out.join("f0000.c");
    let text = fs::read_to_string(&path).unwrap();
    fs::write(
        path,
        text.replace("\n}\n#undef RA", "\nunknown = 1;\n}\n#undef RA"),
    )
    .unwrap();
    let program = Program::parse(&guest.data).unwrap();
    let report = check::run(&program, &guest.out, &[]).unwrap();
    assert!(report.functions > 0);
    assert_eq!(report.rejected.len(), report.functions);
    assert_eq!(report.rows, 1);
}

#[test]
fn accepts_translated_programs() {
    let programs: [(&str, &[&str]); 11] = [
        ("arith", &["arith.c"]),
        ("branch", &["branch.c"]),
        ("calls", &["calls.c"]),
        ("frame", &["frame.c"]),
        ("flags", &["flags.c"]),
        ("fp", &["fp.c"]),
        ("mem", &["mem.c"]),
        ("simd", &["simd.c"]),
        ("vtable", &["vtable.c"]),
        ("unwind", &["unwind.c"]),
        ("throw", &THROW),
    ];
    programs.par_iter().for_each(|(name, args)| {
        for hot in [false, true] {
            assert_eq!(
                Guest::new(name, args, hot, |_| Optimizations::default()).rejected(),
                [],
                "{name}, hot {hot}"
            );
        }
    });
}

#[test]
fn checks_both_guards_for_a_repeated_virtual_call() {
    let guest = Guest::new("twice", &["vtable.c", "-O0", "-static-pie"], false, |_| {
        Optimizations::default()
    });
    let program = Program::parse(&guest.data).unwrap();
    let entry = |name: &str| *program.names[name].first().unwrap();
    let (caller, child) = (entry("twice"), entry("body"));
    let profile = format!(
        r#"{{"nodes":[
        {{"id":1,"callFrame":{{"functionName":"f_{caller:x}","url":"wasm://game"}},"hitCount":0,"children":[2]}},
        {{"id":2,"callFrame":{{"functionName":"__wrap_guest_call","url":"wasm://game"}},"hitCount":0,"children":[3]}},
        {{"id":3,"callFrame":{{"functionName":"f_{child:x}","url":"wasm://game"}},"hitCount":40}}
    ]}}"#
    );
    let dir = guest.out.parent().unwrap();
    fs::write(dir.join("test.cpuprofile"), profile).unwrap();
    translate_into(
        &program,
        &guest.out,
        false,
        &BTreeSet::new(),
        Some(dir),
        &Optimizations::default(),
    )
    .unwrap();
    assert_eq!(guest.rejected(), []);
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let target = entry("adjust");
    let guard = format!(
        "t_ == {:#x}, 1)) f_{target:x}(c); else guest_call(c, t_);",
        0x100_0000 + target
    );
    assert_eq!(text.matches(&guard).count(), 2);
    for (at, _) in text.match_indices(&guard) {
        let mut wrong = text.clone();
        wrong.insert(at + "t_ == 0x".len(), '1');
        fs::write(&file, wrong).unwrap();
        assert_ne!(guest.rejected(), []);
    }
}

#[test]
fn restores_before_pointer_tail() {
    for hot in [false, true] {
        let guest = Guest::new("restore", &["-static-pie", "restore.c"], hot, |_| {
            Optimizations::default()
        });
        assert_eq!(guest.rejected(), []);
        let file = guest.out.join("f0000.c");
        let text = fs::read_to_string(&file).unwrap();
        let program = Program::parse(&guest.data).unwrap();
        let relay = format!("f_{:x}", program.names["relay"].first().unwrap());
        let head = format!("void {relay}(Ctx *c) {{");
        for (from, to) in [
            ("entry_x21 = c->x[21]", "entry_x21 = c->x[20]"),
            ("entry_v8 = c->v[8][0]", "entry_v8 = c->v[8][1]"),
            ("x21 = entry_x21;", "x21 = 0;"),
            ("v8 = (v128){entry_v8};", "v8 = (v128){0};"),
        ] {
            fs::write(&file, edited(&text, &head, from, to)).unwrap();
            assert!(
                guest.rejected().iter().any(|(name, _)| name == &relay),
                "{to}"
            );
        }
    }
}

#[test]
fn rejects_unpublished_reads() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/unset.c");
    let here = format!("-I{GUEST}");
    let guest = Guest::new("unset", &[&here, source], false, |_| {
        Optimizations::default()
    });
    assert_eq!(guest.rejected(), []);
    let program = Program::parse(&guest.data).unwrap();
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let body = program.names["d_stored"].first().unwrap();
    let bad = edited(
        &text,
        &format!("void f_{body:x}(Ctx *c) {{"),
        "x21 = c->x[21]",
        "x21 = 0",
    );
    fs::write(file, bad).unwrap();
    let report = check::run(&program, &guest.out, &[]).unwrap();
    assert!(
        report
            .stale
            .iter()
            .any(|(name, _, m)| name == &format!("f_{body:x}") && m.contains("x21"))
    );
    assert!(!report.rejected.is_empty());
}

#[test]
fn checks_leaf_passthrough() {
    let guest = Guest::new("leaf_passthrough", &["leftovers.c"], false, |_| {
        Optimizations::default()
    });
    let program = Program::parse(&guest.data).unwrap();
    let name = |symbol: &str| format!("{:x}", program.names[symbol].first().unwrap());
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    assert!(text.contains(&format!("extern u64 leaf_{}(", name("holds_results"))));
    assert_eq!(guest.rejected(), []);
    for symbol in ["typed_entry", "through_pointer"] {
        let caller = format!("f_{}", name(symbol));
        let header = format!("void {caller}(Ctx *c) {{");
        for drop in ["PX(1), ", ", PV(0)", ", PV(1)", ", PV(2)"] {
            fs::write(&file, edited(&text, &header, drop, "")).unwrap();
            let report = check::run(&program, &guest.out, &[]).unwrap();
            assert!(
                report.stale.iter().any(|(f, _, _)| *f == caller),
                "{symbol} without {drop}"
            );
            assert!(report.rejected.iter().any(|(f, _)| *f == caller));
        }
    }
}

// A save left out though something else is stored there, and a register that comes back from a second copy while its local
// starts with 0.
#[test]
fn rejects_lost_saves() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/saves.c");
    let here = format!("-I{GUEST}");
    let guest = Guest::new("saves", &[&here, source], false, |_| {
        Optimizations::default()
    });
    assert_eq!(guest.rejected(), []);
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let program = Program::parse(&guest.data).unwrap();
    let body = |name: &str| format!("f_{:x}", program.names[name].first().unwrap());
    let rejected = |name: &str, edits: &[[&str; 2]]| {
        let mut text = text.clone();
        for [from, to] in edits {
            text = edited(&text, &format!("void {}(Ctx *c) {{", body(name)), from, to);
        }
        fs::write(&file, &text).unwrap();
        let mut rejected = guest.rejected().into_iter();
        rejected.find(|r| r.0 == body(name)).unwrap().1
    };
    let left_out = "{u64 a_ = sp;  }";
    let edits = [
        ["MEM(U64, sp, 16) = x19;", left_out],
        ["x19 = MEM(U64, sp, 16);", left_out],
    ];
    let why = rejected("copies_frame", &edits);
    assert!(why.contains("lost what was saved there: x19"), "{why}");
    rejected("copies_register", &[["x19 = c->x[19]", "x19 = 0"]]);
}

// Saves left out though a callee reads them by its own sp or by x8, or another piece of the function does.
#[test]
fn rejects_lent_saves() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lent.c");
    let here = format!("-I{GUEST}");
    let guest = Guest::new("lent", &[&here, source], false, |_| {
        Optimizations::default()
    });
    let program = Program::parse(&guest.data).unwrap();
    let body = |name: &str| format!("f_{:x}", program.names[name].first().unwrap());
    let lent = |name: &str| {
        let why = guest.rejected().into_iter().find(|r| r.0 == body(name));
        why.is_some_and(|r| r.1.contains("save it leaves out"))
    };
    assert!(lent("through_sp") && lent("through_x8") && !lent("through_a_piece"));
    let rounds = guest.rejected().into_iter().find(|r| r.0 == body("rounds"));
    assert_eq!(rounds.unwrap().1, "sets the rounding mode");
    let file = guest.out.join("f0000.c");
    let mut text = fs::read_to_string(&file).unwrap();
    for (name, from) in [
        ("through_a_piece", "MEM(U64, sp, 16) = x19;"),
        ("through_a_piece", "x19 = MEM(U64, sp, 16);"),
        ("restores", "x19 = MEM(U64, sp, 16);"),
    ] {
        let head = format!("void {}(Ctx *c) {{", body(name));
        text = edited(&text, &head, from, "{u64 a_ = sp;  }");
    }
    fs::write(&file, text).unwrap();
    assert!(lent("through_a_piece"));
}

// The first line behind `after` that `from` is in, with `to` in its place
fn edited(text: &str, after: &str, from: &str, to: &str) -> String {
    let (before, rest) = text.split_once(after).expect(after);
    assert!(rest.contains(from) && from != to, "{from}");
    [before, after, &rest.replacen(from, to, 1)].concat()
}

// Registers a caller keeps in locals: not passed to a callee that reads them or not taken by it, not handed back, stores
// and loads left out that are no saves and restores, and the wrong reload at a landing pad and where setjmp returns.
#[test]
fn rejects_lost_registers() {
    let left_out = "{u64 a_ = sp;  }";
    let cases: [(&str, &[[&str; 3]]); 2] = [
        (
            "calls",
            &[
                [
                    "BARRIER; x30 = ",
                    "PX(19), PX(30); CALL_RET",
                    "PX(30); CALL_RET",
                ],
                ["BARRIER; x30 = ", "x19 = c->x[19]", "x19 = 0"],
                ["if (!x0) goto", "PX(19); return;", "return;"],
                [
                    "x20 = c->x[20];",
                    "MEM(U64, x1, 0) = x20;",
                    "{u64 a_ = x1;  }",
                ],
                ["x21 = x21 + x0;", left_out, "x21 = MEM(U64, sp, 32);"],
            ],
        ),
        (
            "unwind",
            &[
                ["UNWIND_END", "RP; goto", "RA; goto"],
                ["j_", "PX(19), PX(20)", "PX(20)"],
                ["u64 j_", ": RA; goto", ": RP; goto"],
            ],
        ),
    ];
    for (name, cases) in cases {
        let source = format!("{name}.c");
        let guest = Guest::new(&format!("lost_{name}"), &[&source], false, |_| {
            Optimizations::default()
        });
        assert_eq!(guest.rejected(), []);
        let file = guest.out.join("f0000.c");
        let text = fs::read_to_string(&file).unwrap();
        for [after, from, to] in cases {
            fs::write(&file, edited(&text, after, from, to)).unwrap();
            assert_ne!(guest.rejected(), [], "{name}: {from} as {to}");
        }
    }
}

// A call or its stores left out, statements that a C compiler sees and the reader could miss or the other way round, a
// macro for the functions after it, a reload left out behind a jump without a frame.
#[test]
fn rejects_wrong_text() {
    let guest = Guest::new("refused_calls", &["calls.c"], false, |_| {
        Optimizations::default()
    });
    assert_eq!(guest.rejected(), []);
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let call = *lines
        .iter()
        .find(|l| l.starts_with("x30 = ") && l.contains("; PX(") && l.contains("; CALL_RET( f_"))
        .unwrap();
    let [link, stores, made] = call.splitn(3, "; ").collect::<Vec<_>>()[..] else {
        panic!("{call}")
    };
    let plain = "x12 = 0ull | x0;";
    let used = lines.iter().position(|l| *l == "x0 = x0 + (x19 << 24);");
    let reload = lines[used.unwrap() - 1];
    let end = "\n}\n#undef RA";
    let cases = [
        (call, format!("{link}; {stores}; (void)0;")),
        (call, format!("{link}; {made}")),
        (call, format!("{{ {link}; // \\\n{stores};\n{made} }}")),
        (
            plain,
            "{ x12 = 0ull | x0 + 0*'#'; x12 = x12 ^ 1;\n; }".to_owned(),
        ),
        (
            plain,
            "x12 = 0ull | x0 + 0*\"//\"[0]; x12 = x12 ^ 1;\n;".to_owned(),
        ),
        (plain, format!("{plain} add64(0, 0, 0, (u32 *)&x0);")),
        (end, format!("\n#define if(x) if (!(x)){end}")),
        (reload, reload.replace(", GX(19)", "")),
    ];
    for (from, to) in cases {
        assert!(text.contains(from) && from != to, "{from}");
        fs::write(&file, text.replacen(from, &to, 1)).unwrap();
        assert_ne!(guest.rejected(), [], "{to}");
    }
    // and a store macro that stores nothing
    fs::write(&file, text).unwrap();
    let stores = "#define PX(n) c->x[n] = x##n";
    assert!(recomp::RT_H.contains(stores));
    let idle = recomp::RT_H.replace(stores, "#define PX(n) (void)0");
    fs::write(guest.out.join("rt.h"), idle).unwrap();
    assert!(check::run(&Program::parse(&guest.data).unwrap(), &guest.out, &[]).is_err());
}

// A switch over the index of a jump table that goes elsewhere for one, leaves one out, has one more than the table, or is over
// another register.
#[test]
fn rejects_wrong_switches() {
    let guest = Guest::new("switches", &["branch.c"], false, |_| {
        Optimizations::default()
    });
    assert_eq!(guest.rejected(), []);
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let switches = text.lines().filter(|l| l.starts_with("switch ((u32)x"));
    let mut seen = 0;
    for line in switches {
        let (on, cases) = line.split_once(" { ").unwrap();
        let [first, second, _] = cases.splitn(3, "; ").collect::<Vec<_>>()[..] else {
            panic!("{line}")
        };
        let label = |case: &str| case.rsplit(' ').next().unwrap().to_owned();
        let count = cases.matches("case ").count();
        let wrong = [
            line.replacen(first, &first.replace(&label(first), &label(second)), 1),
            line.replacen(&format!("{first}; "), "", 1),
            line.replacen(first, &format!("case {count}: {first}"), 1),
            line.replacen("case 1:", &format!("case {count}:"), 1),
            line.replacen(on, "switch ((u32)x30)", 1),
            line.replacen(on, "switch ((u32)x29)", 1),
        ];
        for w in wrong {
            assert_ne!(w, line);
            fs::write(&file, text.replacen(line, &w, 1)).unwrap();
            assert_ne!(guest.rejected(), [], "{w}");
        }
        seen += 1;
    }
    assert!(seen > 4, "{seen} switches over an index");
}

// A block written by hand is the text of a rule's edit at the place the rule names, or an error.
#[test]
fn checks_inserted_reload() {
    let args = ["-static-pie", "-Wl,-e,stub_add3", "stub.c"];
    let load = "GX(1);\n";
    let guest = Guest::new("reload", &args, false, |data| {
        let rule = |digest: &str| {
            let toml = format!(
                "edit = [{{ at = 4, before = true, insert = {load:?} }}]\n[functions]\n{digest}"
            );
            let files = BTreeMap::from([("test/rule.toml", toml)]);
            Optimizations::new(&serde_json::to_vec(&("test", files)).unwrap(), data).unwrap()
        };
        let program = Program::parse(data).unwrap();
        let first = rule("stub_add3 = \"\"");
        let mut drop = |_: &str, _: &[u8]| Ok(());
        let stats = translate(&program, &mut drop, false, &BTreeSet::new(), None, &first).unwrap();
        rule(
            stats.optimizations.left["test"]
                .strip_prefix("now ")
                .unwrap(),
        )
    });
    let p = Program::parse(&guest.data).unwrap();
    let check = || check::run(&p, &guest.out, &guest.inserts);
    let clean = check().unwrap();
    assert!(clean.together && clean.rejected.is_empty(), "{clean}");
    let entry = p.unique("stub_add3").unwrap();
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let (start, rest) = text.split_once(load).unwrap();
    let (line, rest) = rest.split_once('\n').unwrap();
    fs::write(&file, text.replacen(load, "", 1)).unwrap();
    assert!(check().is_err());
    let wrong = [
        text.replacen(load, "GX(0);\n", 1),
        text.replacen(load, "GX(31);\n", 1),
        format!("{start}{line}\n{load}{rest}"),
    ];
    for changed in wrong {
        fs::write(&file, changed).unwrap();
        assert!(
            check()
                .unwrap()
                .rejected
                .iter()
                .any(|(name, _)| name == &format!("f_{entry:x}"))
        );
    }
}

#[test]
fn takes_only_the_edits_of_rules() {
    let block = "{\n  u64 q_ = 0;\n  if (q_) goto L+14;\n}\n";
    let rules = |data: &[u8]| {
        let rule = |digest: &str| {
            let toml =
                format!("edit = [{{ at = 0x14, insert = {block:?} }}]\n[functions]\n{digest}");
            let files = BTreeMap::from([("scan/rule.toml", toml)]);
            Optimizations::new(&serde_json::to_vec(&("test", files)).unwrap(), data).unwrap()
        };
        let (program, mut drop) = (Program::parse(data).unwrap(), |_: &str, _: &[u8]| Ok(()));
        let first = rule("scan = \"\"");
        let stats = translate(&program, &mut drop, false, &BTreeSet::new(), None, &first).unwrap();
        rule(
            stats.optimizations.left["scan"]
                .strip_prefix("now ")
                .unwrap(),
        )
    };
    let guest = Guest::new("rules", &["-static-pie", "rules.c"], false, rules);
    assert_eq!(guest.rejected(), []);
    let file = guest.out.join("f0000.c");
    let text = fs::read_to_string(&file).unwrap();
    let real = &guest.inserts[0].text;
    let label = real
        .split("goto ")
        .nth(1)
        .unwrap()
        .split(';')
        .next()
        .unwrap();
    let (before, after) = text.split_once(real.as_str()).unwrap();
    let bare = [before, after].concat();
    let (start, line) = before.split_at(before.trim_end().rfind('\n').unwrap() + 1);
    let early = [start, real, line, after].concat();
    let other = "x0 = x0 + 0x1u;";
    let elsewhere = |block: &str| {
        assert!(bare.contains(other));
        [
            before,
            real,
            &after.replacen(other, &format!("{block}\n{other}"), 1),
        ]
        .concat()
    };
    let wrong = [
        bare.clone(),
        text.replacen("q_ = 0", "q_ = 1", 1),
        early,
        elsewhere(real),
        elsewhere(&format!("{{\n  u64 q_ = 0;\n  if (!q_) goto {label};\n}}")),
        elsewhere("do {} while (0);"),
    ];
    let refused = |inserts: &[Insert]| {
        let program = Program::parse(&guest.data).unwrap();
        check::run(&program, &guest.out, inserts).map_or(true, |r| !r.rejected.is_empty())
    };
    for c in wrong {
        assert_ne!(c, text);
        fs::write(&file, &c).unwrap();
        assert!(refused(&guest.inserts), "{c}");
    }
    fs::write(&file, &text).unwrap();
    assert!(refused(&[]));
}
