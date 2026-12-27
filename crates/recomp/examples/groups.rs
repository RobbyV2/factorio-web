// cargo run -p recomp --example groups -- <clang++> <translated> <file.c> <f_hex> ... > Batch.lean
// Each pair names an update. Its input context is fixed when the caller prepares the cache.
use std::{collections::BTreeMap, env, fmt::Write, fs, path::Path};

use anyhow::{Context, Result, ensure};
use recomp::lean::{Options, group_member};

fn access(text: &str) -> Option<(&str, &str, &str)> {
    let (width, arg) = text.split_once(" m ")?;
    if !matches!(width, "8" | "16" | "32" | "64" | "128") || !arg.starts_with('(') {
        return None;
    }
    let mut depth = 0;
    for (i, ch) in arg.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => (),
        }
        if depth == 0 {
            let (addr, tail) = arg.split_at(i + 1);
            return Some((width, addr, tail));
        }
    }
    None
}

fn block(body: &str) -> Option<String> {
    let mut out = String::new();
    let mut branches = 0usize;
    let mut tuple = false;
    for line in body.lines().map(str::trim) {
        if line.is_empty() || matches!(line, "let c := s.c" | "let r := s.r" | "let m := s.m") {
            continue;
        }
        let code = if let Some(test) = line.strip_prefix("if !inside m ") {
            let (a, n) = test.strip_suffix(" then .trap else")?.rsplit_once(' ')?;
            let (a, k) = a.rsplit_once(' ')?;
            format!(".guard ((addr {a}).toNat + {k} + {n}) <|")
        } else if let Some(test) = line.strip_prefix("if ") {
            branches += 1;
            format!(".branch ({}) (", test.strip_suffix(" then (")?)
        } else if line == "else" {
            branches = branches.checked_sub(1)?;
            "<|".to_string()
        } else if let Some(store) = line.strip_prefix("let m := st") {
            let (w, a, value) = access(store)?;
            format!(".write .b{w} {a}{value} <|")
        } else if let Some(go) = line.strip_prefix(".goto ") {
            let (label, fields) = go.split_once(" ⟨c, m, ")?;
            let (r, end) = fields.split_once('⟩')?;
            format!(".done (.jump {label} c {r}){end}")
        } else if let Some(v) = line.strip_prefix(".ret c m ") {
            format!(".done (.ret c {v})")
        } else if tuple
            && line.starts_with('(')
            && (line.ends_with(") else (") || line.ends_with("))"))
        {
            tuple = line.ends_with(") else (");
            line.to_owned()
        } else if line.starts_with("let ") {
            tuple |=
                line.starts_with("let (") && line.contains(" := if ") && line.ends_with(" then (");
            let mut code = line.to_owned();
            while let Some((before, load)) = code
                .split_once("ld")
                .filter(|(_, l)| l.starts_with(|c: char| c.is_ascii_digit()))
            {
                let (w, a, after) = access(load)?;
                let name = format!("read_{}", out.len());
                writeln!(out, "  .read .b{w} {a} fun ({name} : BitVec {w}) =>").ok()?;
                code = format!("{before}{name}{after}");
            }
            code
        } else {
            return None;
        };
        if code
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|t| matches!(t, "s" | "m"))
        {
            return None;
        }
        writeln!(out, "  {code}").ok()?;
    }
    (branches == 0 && !tuple).then(|| out.replace("at' ", "addr "))
}

fn emit(out: &mut String, name: &str, args: &str, code: &str) -> Result<()> {
    writeln!(out, "\ndef {name} (addr : U64 → U64) {args} : Block L R :=")?;
    match block(code) {
        Some(body) => out.push_str(&body),
        None => writeln!(out, "  .stop")?,
    }
    Ok(())
}

fn generate(name: &str, text: &str, out: &mut String) -> Result<()> {
    let (_, defs) = text
        .split_once("\nnamespace Old\n")
        .context("expected a fw lean module")?;
    let (entry, arms) = defs
        .split_once("\ndef step : L → St R → Step L R\n")
        .context("expected a whole function")?;
    let (arms, _) = arms
        .split_once("\nend Old")
        .context("expected step cases")?;
    let start = entry
        .split_once("def entry (c : Ctx) (m : Mem) : Step L R :=\n")
        .context("unsupported entry")?
        .1;
    writeln!(out, "\nnamespace {name}.Checked")?;
    emit(
        out,
        "start",
        "(c : Ctx)",
        start.split("\ndef ").next().context("empty entry")?,
    )?;
    let mut labels = String::new();
    for arm in arms.lines().map(str::trim).filter(|s| !s.is_empty()) {
        if arm == "| l, _ => nomatch l" {
            writeln!(labels, "  | l, _, _ => nomatch l")?;
            continue;
        }
        let (label, f) = arm
            .strip_prefix("| .")
            .and_then(|s| s.split_once(", s => "))
            .context("unsupported step")?;
        let func = f
            .strip_prefix("Old.")
            .and_then(|s| s.strip_suffix(" s"))
            .context("unsupported label")?;
        let code = defs
            .split_once(&format!("\ndef {func} (s : St R) : Step L R :=\n"))
            .and_then(|(_, d)| d.split("\ndef ").next())
            .context("missing block")?;
        emit(out, label, "(c : Ctx) (r : R)", code)?;
        writeln!(labels, "  | .{label}, c, r => {label} addr c r")?;
    }
    writeln!(
        out,
        "
def next (addr : U64 → U64) : L → Ctx → R → Block L R
{labels}
def plan (addr : U64 → U64) : Plan := ⟨L, R, start addr, next addr⟩

def update : Update where
  plan := plan at'
  entry := Old.entry
  step := Old.step
  atEntry := by intros; rfl
  atLabel := by intro l; cases l <;> intros <;> rfl

end {name}.Checked"
    )?;
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let usage = "usage: groups <clang++> <translated> <file.c> <f_hex> ...";
    let clang = args.next().context(usage)?;
    let dir = args.next().context(usage)?;
    let folder = Path::new(&dir);
    let mut out = String::from(
        "import Groups\nopen Rt Groups\nnoncomputable section\nset_option linter.unusedVariables false\nset_option maxRecDepth 4096\n",
    );
    let mut seen = BTreeMap::new();
    let mut inputs = Vec::new();
    let mut plans = Vec::new();
    let mut jobs = Vec::new();
    while let Some(file) = args.next() {
        let f = args.next().context(usage)?;
        let address = f
            .strip_prefix("f_")
            .context("expected an emitted Ctx entry")?;
        let name = format!("F{:x}", u64::from_str_radix(address, 16)?);
        match seen.insert(name.clone(), file.clone()) {
            Some(prev) => ensure!(prev == file, "two sources for {name}"),
            None => {
                let opt = Options {
                    clang: Path::new(&clang),
                    include: folder,
                    folder,
                    name: &name,
                    from: None,
                    to: &[],
                };
                let src = fs::read_to_string(folder.join(&file))?;
                let text = group_member(&opt, &f, &src).with_context(|| f.clone())?;
                let (_, body) = text
                    .split_once("noncomputable section\n")
                    .context("expected Lean definitions")?;
                out.push_str(body);
                generate(&name, &text, &mut out)?;
            }
        }
        let c = format!("c{}", inputs.len());
        plans.push(format!("({name}.Checked.plan addr, {c})"));
        jobs.push(format!("({name}.Checked.update, {c})"));
        inputs.push(c);
    }
    ensure!(!jobs.is_empty(), usage);
    let inputs = inputs.join(" ");
    let plans = plans.join(", ");
    let jobs = jobs.join(", ");
    println!(
        "{out}
def capture (is64 : Bool) (fuel : Nat) ({inputs} : Ctx) (m : Mem) :=
  let addr := fun a : U64 => if is64 then a else a &&& 0xffffffff#64
  record fuel [{plans}] m

def batch ({inputs} : Ctx) : Jobs := [{jobs}]

def cached (is64 : Bool) (fuel : Nat) ({inputs} : Ctx) (m : Mem) :=
  prepare (capture is64 fuel {inputs} m)

theorem batch_skip {{σ : Type}} (world : World σ) (w : σ) ({inputs} : Ctx) (fuel : Nat) (m i : Mem)
    (original : Mem → Groups.Answer) :
    Correct world w (batch {inputs}) (cached wide fuel {inputs} m) original i :=
  reuse_sound world w (batch {inputs}) fuel m i original

#print axioms batch_skip"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_tuple_branch() {
        let text = "let (x, y) := if b then (\n(x, y)) else (\n(y, x))\n.ret c m 0";
        assert!(block(text).is_some());
        assert!(block(&text.replace("(y, x)", "(y, ld8 m a)")).is_none());
    }

    #[test]
    fn reject_unlogged_effects() {
        assert!(block(".call (.guest 12) c m pad k").is_none());
        assert!(block("let x := ld32 m a").is_none());
        assert!(block("let m := stn m a 2 4 8 r").is_none());
        assert!(
            block("if !inside m a 8 4 then .trap else\nlet x := ld32 m ((at' a) + 8)\n.ret c m 0")
                .is_some_and(|b| b.contains(".read .b32 ((addr a) + 8)"))
        );
    }
}
