use std::{collections::BTreeMap, fmt::Write, ops::Range};

use anyhow::{Context, Result, bail, ensure};

use crate::{lift::LOAD_BASE, rules::words};

// The code that two threads were seen to run side by side in a tick, as where it ends: by function, the instructions at
// which code outside it begins. There the tick thread takes back what the helper did, and the helper's copies stop.
#[derive(Default)]
pub(crate) struct Border {
    pub tick: BTreeMap<u64, Vec<u64>>,
    pub helper: BTreeMap<u64, Vec<u64>>,
    // loads of the tick thread from memory the helper was seen to write
    pub loads: BTreeMap<u64, Vec<u64>>,
    // stores of the tick thread to memory of which the helper may have read or written the like
    pub stores: BTreeMap<u64, Vec<u64>>,
    // loads of the helper from memory the tick thread was seen to write, compared when the list's turn comes
    pub looks: BTreeMap<u64, Vec<u64>>,
    // loads of the helper that a store of the tick thread has to know of
    pub reads: BTreeMap<u64, Vec<u64>>,
}

pub(crate) const CROSSED: &str = "BORDER; ";
// in front of the MEM of a load
pub(crate) const CHECKED: &str = "BORDER_";
pub(crate) const LOOKED: &str = "LOOK_";
pub(crate) const READ: &str = "READ_";
pub(crate) const STORED: &str = "BORDER_STORE(";

impl Border {
    // lines of the thread, the function's address and the offsets, in hexadecimal; a part of a function can lie before it
    pub fn parse(text: &str) -> Result<Self> {
        let mut border = Self::default();
        for line in text.lines() {
            let mut words = line.split(' ');
            let thread = words.next().unwrap_or_default();
            let entry = words.next().context("a line without a function")?;
            let entry = u64::from_str_radix(entry, 16)?;
            let offsets = words.map(|n| i64::from_str_radix(n, 16));
            let offsets = offsets.map(|o| anyhow::Ok(entry.wrapping_add_signed(o?)));
            let side = match thread {
                "tick" => &mut border.tick,
                "helper" => &mut border.helper,
                "loads" => &mut border.loads,
                "stores" => &mut border.stores,
                "looks" => &mut border.looks,
                "reads" => &mut border.reads,
                _ => bail!("no line begins with {thread}"),
            };
            let points = offsets.collect::<Result<_>>()?;
            ensure!(side.insert(entry, points).is_none(), "{entry:x} twice");
        }
        Ok(border)
    }
}

// Where the C of the instruction at `a` begins, behind its label
pub(crate) fn behind_label(text: &str, start: usize, a: u64) -> usize {
    let line = &text[start..];
    let line = line.strip_prefix(&format!("L_{a:x}:")).unwrap_or(line);
    text.len() - line.strip_prefix("BARRIER; ").unwrap_or(line).len()
}

// What goes before each store in a part of a text: beside a helper the store is made with a look for its notes.
pub(crate) fn stores(text: &str, part: Range<usize>) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    for (at, _) in text[part.clone()].match_indices("MEM(") {
        let at = part.start + at;
        let before = text[..at].trim_end_matches(' ');
        let store = text[at + "MEM(".len()..part.end].split_once(") = ");
        let store = store.and_then(|(place, rest)| Some((place, rest.split_once(';')?.0)));
        if let Some((place, value)) = store
            && (before.is_empty() || before.ends_with([';', ':', '\n', '{', '}']))
        {
            found.push((at, format!("if (!{STORED}{place}, {value})) ")));
        }
    }
    found
}

fn hex(name: &str, kinds: &[&str]) -> Option<u64> {
    let (kind, a) = name.split_once('_')?;
    (kinds.contains(&kind)).then(|| u64::from_str_radix(a, 16).ok())?
}

// Accesses of the function's own frame need no log and no look at the address.
fn frame(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    let next = |rest: &str| {
        let kinds = ["PUT(", "MEM("].map(|kind| rest.find(kind));
        kinds.into_iter().flatten().min()
    };
    while let Some(at) = next(rest) {
        let (before, access) = rest.split_at(at);
        out += before;
        let base = access.split(", ").nth(1).unwrap_or_default();
        let block = out.rfind("{u64 a_ = ").map(|k| &out[k..]);
        let own = base == "sp"
            || base == "a_"
                && block.is_some_and(|b| {
                    let value = b["{u64 a_ = ".len()..]
                        .split(';')
                        .next()
                        .unwrap_or_default();
                    !b.contains('}') && (value == "sp" || value.starts_with("sp + "))
                });
        // READ_MEM and LOOK_MEM are those of shared memory
        let own = own && !out.ends_with('_');
        out += if own { "OWN(" } else { &access[.."PUT(".len()] };
        rest = &access["PUT(".len()..];
    }
    out + rest
}

// The copy a helper runs of a function, from its C with `exit` at the border: calls lead to copies or out, and stores
// can be taken back. `knows` says which imports the replacement has a form of, `copied` which functions have a copy.
pub(crate) fn copy(
    text: &str,
    copied: impl Fn(u64) -> bool,
    knows: impl Fn(&str) -> bool,
) -> String {
    let mut out = String::with_capacity(text.len());
    let mut returns = false;
    for line in text.split_inclusive('\n') {
        if line.starts_with("unwind_:") || line.starts_with("R_") {
            continue;
        }
        returns = line.starts_with("u64 leaf_") || returns && line != "}\n";
        // the registers of the one helper have a fixed address
        let heads = ["void f_", "void leaf_", "u64 leaf_"];
        let head = heads.iter().any(|head| line.starts_with(head)) && !line.ends_with(";\n");
        let line = if head {
            line.replacen(") {", ") { HERE;", 1)
        } else {
            line.to_owned()
        };
        let exit = if returns { "OUT 0; " } else { "OUT; " };
        let mut line = line.replace("OUT; ", exit);
        for before in ["; ", ":"] {
            line = line.replace(&format!("{before}MEM("), &format!("{before}PUT("));
        }
        // the code of a rule is indented
        if line.trim_start().starts_with("MEM(") {
            line = line.replacen("MEM(", "PUT(", 1);
        }
        // a loop over what the tick thread changes may have no end
        line = line.replace("BARRIER;", &format!("if (halted()) {{ {exit}}}"));
        while let Some(at) = line.find("{ extern ") {
            let end = at + line[at..].find("; ").map_or(line.len() - at, |n| n + 2);
            line.replace_range(at..end, "{ ");
            if let Some(close) = line[at..].find("; }") {
                line.insert_str(at + close + 1, " LEFT;");
            }
        }
        for word in words(&frame(&line)) {
            if let Some(a) = hex(word, &["f", "w"]) {
                match copied(a) {
                    true => write!(out, "call<{:#x}ull>", LOAD_BASE + a).unwrap(),
                    false => out += "leave",
                }
            } else if let Some(a) = hex(word, &["leaf"]) {
                match copied(a) {
                    true => write!(out, "near_{a:x}").unwrap(),
                    false => out += "far",
                }
            } else if let Some(name) = word.strip_prefix("imp_") {
                match knows(name) {
                    true => write!(out, "own_{name}").unwrap(),
                    false => out += "leave",
                }
            } else if word.starts_with("hook_") || word.starts_with("wrap_") {
                out += "leave";
            } else {
                out += word;
            }
        }
    }
    out.replace("\nvoid call<", "\ntemplate <> void call<")
        .replace("\nu64 near_", "\nstatic u64 near_")
        .replace("\nvoid near_", "\nstatic void near_")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_border_is_read_by_function() {
        let border = Border::parse("helper 40 0 1c\ntick 40\ntick 80 4 -8").unwrap();
        assert_eq!(border.helper[&0x40], [0x40, 0x5c]);
        assert!(border.tick[&0x40].is_empty());
        assert_eq!(border.tick[&0x80], [0x84, 0x78]);
        let border = Border::parse("loads 40 8\nlooks 40 c").unwrap();
        assert_eq!(border.loads[&0x40], [0x48]);
        assert_eq!(border.looks[&0x40], [0x4c]);
        let border = Border::parse("stores 40 8\nreads 40 c").unwrap();
        assert_eq!(border.stores[&0x40], [0x48]);
        assert_eq!(border.reads[&0x40], [0x4c]);
        for wrong in ["tick", "both 40", "tick 40 x", "tick 40\ntick 40 4"] {
            assert!(Border::parse(wrong).is_err(), "{wrong}");
        }
    }

    #[test]
    fn a_store_looks_for_notes() {
        let text = "x1 = MEM(U64, x0, 0);\n{u64 a_ = x0; MEM(U64, a_, 8) = (u64)x1; MEM(V128, a_, 16) = (v128){x1, 2}; }\n";
        let mut checked = text.to_owned();
        for (at, part) in stores(text, 0..text.len()).into_iter().rev() {
            checked.insert_str(at, &part);
        }
        let want = "x1 = MEM(U64, x0, 0);\n{u64 a_ = x0; if (!BORDER_STORE(U64, a_, 8, (u64)x1)) MEM(U64, a_, 8) = (u64)x1; \
            if (!BORDER_STORE(V128, a_, 16, (v128){x1, 2})) MEM(V128, a_, 16) = (v128){x1, 2}; }\n";
        assert_eq!(checked, want);
    }

    #[test]
    fn copies_store_through_the_log_and_leave_unknown_calls() {
        let text = "\nvoid f_40(Ctx *c) {\n\
            {u64 a_ = sp + -16; MEM(U64, a_, 0) = x19; sp = a_;}\n\
            L_44:BARRIER; MEM(U32, x0, 8) = (u32)x1; x2 = MEM(U32, x0, 4);\n\
            MEM(U64, sp, 8) = x2;\n  MEM(U64, MEM(U64, x3, 0), 16) = x2;\n\
            {u64 a_ = x3; MEM(U64, a_, 0) = x2; }\n\
            {u64 a_ = sp; x29 = MEM(U64, a_, 0); sp = a_ + 16;} x4 = MEM(U64, sp, 8) + READ_MEM(U64, x5, 0);\n\
            CALL_RET( f_80(c);, c->x[30] != 1) CALL_RET( w_c0(c);, 0) imp_free(c); imp_open(c);\n\
            { extern u64 leaf_90(Ctx *c, u64 x0); x0 = leaf_90(c, x0); } (void)0;\n\
            unwind_: switch (c->x[30]) { } UNWIND_END\nR_48: RP; goto L_48;\n}\n";
        let copied = copy(text, |a| a == 0x40 || a == 0x80, |name| name == "free");
        for part in [
            "\ntemplate <> void call<0x1000040ull>(Ctx *c) { HERE;",
            "{u64 a_ = sp + -16; OWN(U64, a_, 0) = x19;",
            "L_44:if (halted()) { OUT; } PUT(U32, x0, 8) = (u32)x1; x2 = MEM(U32, x0, 4);",
            "\nOWN(U64, sp, 8) = x2;\n  PUT(U64, MEM(U64, x3, 0), 16) = x2;",
            "{u64 a_ = x3; PUT(U64, a_, 0) = x2; }",
            "{u64 a_ = sp; x29 = OWN(U64, a_, 0); sp = a_ + 16;} x4 = OWN(U64, sp, 8) + READ_MEM(U64, x5, 0);",
            "CALL_RET( call<0x1000080ull>(c);, c->x[30] != 1) CALL_RET( leave(c);, 0)",
            "own_free(c); leave(c);",
            "{ x0 = far(c, x0); LEFT; }",
        ] {
            assert!(copied.contains(part), "no {part} in\n{copied}");
        }
        let leaf =
            "\nu64 leaf_40(Ctx *c, u64 x0) {\nOUT; return x0;\n}\nvoid f_40(Ctx *c) {\nOUT; }\n";
        let copied_leaf = copy(leaf, |_| true, |_| false);
        assert_eq!(
            copied_leaf,
            "\nstatic u64 near_40(Ctx *c, u64 x0) { HERE;\nOUT 0; return x0;\n}\n\
            template <> void call<0x1000040ull>(Ctx *c) { HERE;\nOUT; }\n"
        );
        assert!(
            !copied.contains("unwind_") && !copied.contains("R_48"),
            "{copied}"
        );
    }
}
