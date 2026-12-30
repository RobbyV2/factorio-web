// The Lean reader takes what the translator writes and what replacements use, and refuses what it does not know.
use std::path::Path;

use recomp::lean::{Options, lean};

fn read(before: &str, body: &str, from: Option<&str>, to: &[String]) -> anyhow::Result<String> {
    let include = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let clang =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../third_party/emsdk/upstream/bin/clang++");
    let options = Options {
        clang: &clang,
        include: &include,
        folder: &include,
        name: "Code",
        from,
        to,
    };
    let text = format!(
        "extern \"C\" {{ void f_2000(Ctx *); }}\n{before}\nextern \"C\" void f_1000(Ctx *c) {{\nu64 x0 = c->x[0], x1 = c->x[1], sp = c->sp;\nv128 v0 = c->v[0];\n{body}\n}}\n"
    );
    lean(&options, &["f_1000"], &text, None)
}

#[test]
fn reads() {
    let mut wrong = Vec::new();
    for (before, body, written) in [
        (
            "",
            "x0 = MEM(U64, x1, 8); PX(0); return;",
            "if !inside m x1 8 8 then .trap else\n  let x0 := ld64 m ((at' x1) + 0x8)",
        ),
        (
            "",
            "x0 = (u64)((i64)(x0 << 32) >> 32); PX(0); return;",
            "(x0 <<< 32).sshiftRight 32",
        ),
        (
            "",
            "v0 = (v128)(f64x2){fmul64(((f64x2)v0)[0], -0.0)}; PV(0); return;",
            "fneg64 0x0#64",
        ),
        (
            "",
            "x0 = csub64(x0, x1, 11) ? x0 : x1; PX(0); return;",
            "if csub64 x0 x1 11 then x0 else x1",
        ),
        (
            "",
            "L_1010:BARRIER; x0 = x0 - 1; if (x0) goto L_1010; PX(0); return;",
            ".goto .L10",
        ),
        (
            "",
            "x1 = 7; PX(1); CALL_RET( f_2000(c);, c->x[30] != 7) GX(0); x0 = x0 + 1; PX(0); return;",
            ".call (.guest 0x1002000)",
        ),
        // what C gives no meaning
        (
            "",
            "x0 = (u64)((i32)x0 + (i32)x1); PX(0); return;",
            "if !(!BitVec.saddOverflow (x0.setWidth 32) (x1.setWidth 32)) then undefined c m else",
        ),
        (
            "",
            "x0 = (u32)x0 >> (x1 & 63); PX(0); return;",
            ".toNat < 32) then undefined c m else",
        ),
        (
            "",
            "u32 a_[4]; a_[x1] = 1; x0 = a_[0]; PX(0); return;",
            "let a_ : (Nat → BitVec 32) := upd a_ x1.toNat 1#32",
        ),
        (
            "",
            "u32 a_[4]; a_[x1] = 1; x0 = a_[0]; PX(0); return;",
            "if !(x1.toNat < 4) then undefined c m else",
        ),
        // a product of small numbers does not overflow
        (
            "",
            "i64 a_ = MEM(I32, x0, 0), b_ = MEM(I16, x1, 0); x0 = (u64)(a_ * b_); PX(0); return;",
            "let x0 := a_ * b_",
        ),
        // a load that not every way reaches
        (
            "",
            "if (x0 && MEM(U64, x0, 0) == 3) x1 = 1; PX(1); return;",
            "pick (fun (k : Bool → _) => if x0 != 0#64 then (",
        ),
        (
            "",
            "for (u64 i = 0; i < 3; i++) { if (i == 1) continue; x0 += i; } PX(0); return;",
            ".goto .entry_1",
        ),
        (
            "",
            "extern u32 other(Ctx *, u64); u32 a_ = other(c, x0); x0 = a_; PX(0); return;",
            ".call (.host \"other\" [x0]) c m",
        ),
        (
            "extern \"C\" int other(const Ctx *);",
            "if (other(c)) return; x0 = 1; PX(0); return;",
            ".call (.host \"other\" []) c m",
        ),
        // functions of the text
        (
            "static u64 twice(u64 a) { return a + a; }",
            "x0 = twice(x1); PX(0); return;",
            "def twice (a : BitVec 64) : BitVec 64 :=",
        ),
        (
            "static u64 twice(u64 a) { return a + a; }",
            "x0 = twice(x1); PX(0); return;",
            "let x0 := twice x1",
        ),
        (
            "static void put(u64 a, u64 v) { if (a) MEM(U64, a, 0) = v; }",
            "put(x0, x1); return;",
            "put m x0 x1 fun m =>",
        ),
        (
            "static u64 last(u64 a) { while (MEM(U64, a, 0)) a = MEM(U64, a, 0); return a; }",
            "x0 = last(x1); PX(0); return;",
            "let go := rounds (last.step ret) n",
        ),
        (
            "static u64 last(u64 a) { while (MEM(U64, a, 0)) a = MEM(U64, a, 0); return a; }",
            "x0 = last(x1); PX(0); return;",
            "last n c m x1 fun t_1 =>",
        ),
        (
            "static u64 depth(u64 a) { if (!a) return 0; return depth(MEM(U64, a, 0)) + 1; }",
            "x0 = depth(x1); PX(0); return;",
            "| n + 1 => depth.body (depth n) n",
        ),
        (
            "struct Pair { u64 at; u32 rest[2]; };",
            "Pair p_[2] = {}; Pair &q_ = p_[x1]; q_.rest[1] = 3; x0 = p_[1].rest[1]; PX(0); return;",
            "structure Pair where\n  at_ : BitVec 64 := 0\n  rest : (Nat → BitVec 32) := fun _ => 0",
        ),
    ] {
        match read(before, body, None, &[]) {
            Ok(text) if text.contains(written) => {}
            Ok(text) => wrong.push(format!("{body} lacks {written}\n{text}")),
            Err(e) => wrong.push(format!("{body}: {e:#}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// the state at an exit holds every local that is still in scope there
#[test]
fn exits_with_the_locals_in_scope() {
    let body = "L_1010:x0 = MEM(U64, x1, 0); { u64 a_ = x0; x1 = a_ + 8; } goto L_1020;\nL_1020:PX(1); return;";
    let text = read("", body, Some("L_1010"), &["L_1020".to_owned()]).unwrap();
    assert!(
        text.contains(".exit .L20 ⟨c, m, { r with x0 := x0, x1 := x1 }⟩"),
        "{text}"
    );
}

#[test]
fn refuses() {
    let mut wrong = Vec::new();
    for (body, why) in [
        ("x0 = x0 << 64; PX(0); return;", "a shift"),
        (
            "u64 a_; if (x1) a_ = 1; x0 = a_; PX(0); return;",
            "before it has a value",
        ),
        ("x0 = x1++ + x1; PX(0); return;", "read and changed"),
        ("x0 = (x1 = 3) + x1; PX(0); return;", "read and changed"),
        (
            "x0 = x0 && (x1 = 3); PX(0); return;",
            "a side effect under a condition",
        ),
        ("x0 = v0[x1 & 1]; PX(0); return;", "not constant"),
        ("x0 = *(u64 *)&c->x[2]; PX(0); return;", "address"),
        ("x0 = stx64(x0, x1, x0, x1); PX(0); return;", "stx64"),
        ("v0 = aese(v0, v0); PV(0); return;", "aese"),
        ("void (*g)(Ctx *) = f_2000; g(c); return;", "type"),
        ("__asm__(\"nop\"); return;", "__asm__"),
        (
            "x0 = __builtin_wasm_relaxed_trunc_s_i32x4_f32x4((f32x4)v0)[0]; PX(0); return;",
            "the function __builtin_wasm_relaxed",
        ),
        (
            "v0 = (v128)__builtin_elementwise_sqrt((f64x2)v0); PV(0); return;",
            "NaN",
        ),
        (
            "x0 = (u64)((f64x2)v0)[0]; PX(0); return;",
            "FloatingToIntegral",
        ),
        (
            "extern u64 other(u64); x0 = other(x0); PX(0); return;",
            "other",
        ),
        ("extern u32 seen; x0 = seen; PX(0); return;", "seen"),
        ("__builtin_memcpy(M(x0), M(x1), 24); return;", "a copy"),
    ] {
        match read("", body, None, &[]) {
            Ok(text) => wrong.push(format!("{body} was read as\n{text}")),
            Err(e) if format!("{e:#}").contains(why) => {}
            Err(e) => wrong.push(format!("{body}: {e:#}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn reads_helpers() {
    let include = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let clang =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../third_party/emsdk/upstream/bin/clang++");
    let options = Options {
        clang: &clang,
        include: &include,
        folder: &include,
        name: "Code",
        from: None,
        to: &[],
    };
    for (function, written) in [
        ("fmaxnm64", "(Rt.nannm64 a b)"),
        ("trunc_s_i32_f64", "(Rt.trunc_s_i32_f64 (lane 64 (of64 x"),
        ("csub32", "BitVec.ssubOverflow a b"),
        ("add64", ": BitVec 32 × BitVec 64 :="),
    ] {
        let text =
            lean(&options, &[function], "", None).unwrap_or_else(|e| panic!("{function}: {e:#}"));
        assert!(text.contains(written), "{function}\n{text}");
    }
    let find = |src: &str| lean(&options, &["guest_find"], src, None);
    let source = "const Target guest_targets[16] = {};\n\
                  __attribute__((weak)) void border_crossed(void) {}\n\
                  u64 guest_find(u64 a) { return guest_targets[(u32)a & 15].address; }";
    assert!(find(source).is_ok());
    for (src, reason) in [
        (
            source.replace(".address;", ".address + __SIZEOF_POINTER__;"),
            "different dispatch lookup on wasm32",
        ),
        (
            format!(
                "namespace other {{ static const Target guest_targets[16] = {{}}; }}\n{}",
                source.replace("return guest_targets", "return other::guest_targets")
            ),
            "expected the dispatch table",
        ),
    ] {
        let error = find(&src).expect_err("accepted a different lookup");
        assert!(format!("{error:#}").contains(reason), "{error:#}");
    }
}
