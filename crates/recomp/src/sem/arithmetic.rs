use super::*;

// Recover division by a constant before Wasm expands UMULH into four products.
// Require a single use so the division replaces all four products.
pub(super) fn quotients(f: &F, addrs: &[u64], code: &mut [Site]) -> Vec<Division> {
    use SizeCode::X;
    let mut nums = Vec::new();
    let mut values = [None; 32];
    let mut products: [Option<(usize, u16, u64)>; 32] = [None; 32];
    for (k, &a) in addrs.iter().enumerate() {
        if f.labels.contains(&a) || k > 0 && addrs[k - 1] + 4 != a {
            values.fill(None);
            products.fill(None);
        }
        let Some(i) =
            f.insts[&a].filter(|i| code[k].reader.is_none() && matches!(flow(a, i), Flow::Next))
        else {
            values.fill(None);
            products.fill(None);
            continue;
        };
        let (mut value, mut product) = (None, None);
        match (i.opcode, i.operands) {
            (MOVZ, [Register(X, _), v, ..]) => value = imm(&v),
            (MOVN, [Register(X, _), v, ..]) => value = imm(&v).map(|n| !n),
            (ORR, [_, Register(X, 31), v, ..]) => value = imm(&v),
            (MOVK, [Register(X, d), ImmShift(v, s), ..]) => {
                value = values[d as usize].map(|x| x & !(0xffffu64 << s) | (u64::from(v) << s));
            }
            (UMULH, [_, Register(X, n), Register(X, m), _]) if n != 31 && m != 31 => {
                product = values[m as usize]
                    .map(|v| (k, n, v))
                    .or_else(|| values[n as usize].map(|v| (k, m, v)));
            }
            (UBFM, [Register(X, d), Register(X, n), r, end]) if n == d && imm(&end) == Some(63) => {
                if let Some((p, x, m)) = products[d as usize]
                    && m != 0
                    && let Some(shift @ 0..64) = imm(&r)
                    && let Ok(divisor) =
                        u64::try_from((1u128 << (64 + shift)).div_ceil(u128::from(m)))
                    && crate::quotient::exact(m, divisor, shift as u32)
                    && !code[p + 1..k].iter().any(|s| s.used & (1 << d) != 0)
                {
                    let at = addrs[p];
                    nums.push(Division { number: p, at });
                    code[p].main.insert_str(0, &format!("num_{p} = x{x}; "));
                    code[k].main = format!("x{d} = num_{p} / {divisor}ull;");
                }
            }
            _ => {}
        }
        for r in bits(code[k].defd & 0x7fff_ffff) {
            values[r as usize] = value;
            products[r as usize] = product;
        }
    }
    nums
}

// A comparison or saturating conversion observes that a value is NaN, but
// cannot see its payload. A use at a different width can see it as a number.
fn numeric(f: &F, addrs: &[u64], code: &[Site], succs: &[Vec<usize>], dirty: &[u64]) -> Vec<bool> {
    let mut raw = vec![false; code.len()];
    let mut strict = vec![[u64::MAX; 2]; code.len()];
    loop {
        let mut changed = false;
        for (k, &a) in addrs.iter().enumerate().rev() {
            let site = &code[k];
            if site.reader.is_some() || site.tail_reader.is_some() || succs[k].is_empty() {
                continue;
            }
            let Some(i) = f.insts[&a] else { continue };
            let width = F::fbits(&i.operands[0]);
            for (bank, bits) in [32, 64].into_iter().enumerate() {
                // A value that leaves the dirty set is published to Ctx on that edge.
                let after = succs[k]
                    .iter()
                    .fold(0, |m, &t| m | strict[t][bank] | !dirty[t]);
                let insensitive = match i.opcode {
                    FCMP | FCMPE | FCCMP | FCCMPE => width == Some(bits),
                    FCVTZS | FCVTZU | FCVTNS | FCVTNU | FCVTMS | FCVTMU | FCVTPS | FCVTPU
                    | FCVTAS | FCVTAU => F::fbits(&i.operands[1]) == Some(bits),
                    FADD | FSUB | FMUL | FDIV if width == Some(bits) => {
                        raw[k] = after & site.defd == 0;
                        raw[k]
                    }
                    _ => false,
                };
                let read = if insensitive { 0 } else { site.used >> 32 };
                let before = crate::nan_guard::sinks(after >> 32, site.defd >> 32, read) << 32;
                changed |= strict[k][bank] != before;
                strict[k][bank] = before;
            }
        }
        if !changed {
            return raw;
        }
    }
}

// A run of operations with one test: the instructions it stands for, and the C. proof/rt/Group.lean says what it computes.
#[derive(Default)]
pub(crate) struct Group {
    width: u32,
    // the registers held as f64
    scalar: u32,
    // operation, destination, operands, whether the test names the result, and whether nothing sees the bits of its NaN
    items: Vec<(&'static str, u16, u16, u16, bool, bool)>,
    text: String,
}

// Retain exact arithmetic wherever a NaN's bits can escape the block.
pub(super) fn fuse(
    f: &F,
    addrs: &[u64],
    code: &mut [Site],
    succs: &[Vec<usize>],
    dirty: &[u64],
) -> Vec<Group> {
    let raw = numeric(f, addrs, code, succs, dirty);
    for (site, _) in code.iter_mut().zip(&raw).filter(|(_, raw)| **raw) {
        for op in ["fadd", "fsub", "fmul", "fdiv"] {
            site.main = site.main.replace(op, &format!("raw_{op}"));
        }
    }
    let mut groups = Vec::new();
    let mut start = 0;
    while start < addrs.len() {
        let mut group = Group::default();
        let len = chain(
            f,
            &addrs[start..],
            &mut code[start..],
            &raw[start..],
            &mut group,
        );
        if group.width != 0 {
            let text = code[start..start + len].iter().map(|s| s.main.as_str());
            group.text = text.collect::<Vec<_>>().join("\n");
            groups.push(group);
        }
        start += len.max(1);
    }
    groups
}

fn chain(f: &F, addrs: &[u64], code: &mut [Site], raw: &[bool], group: &mut Group) -> usize {
    let Some(width) = f.insts[&addrs[0]].and_then(|i| F::fbits(&i.operands[0])) else {
        return 0;
    };
    let vector = if width == 64 { "f64x2" } else { "f32x4" };
    // A register names its most recent producer, or zero for an input.
    let mut last = [0u64; 32];
    let mut pending = 0;
    let mut len = 0;
    let mut fast = String::new();
    let mut items = Vec::new();
    for (k, &a) in addrs.iter().take(64).enumerate() {
        if a != addrs[0] + 4 * k as u64 || f.labels.contains(&a) {
            break;
        }
        let Some(i) = f.insts[&a] else { break };
        let op = match i.opcode {
            FADD => '+',
            FSUB => '-',
            FMUL => '*',
            FDIV => '/',
            _ => break,
        };
        let [
            SIMDRegister(size, d),
            SIMDRegister(s, x),
            SIMDRegister(t, y),
            _,
        ] = i.operands
        else {
            break;
        };
        if s != size || t != size || F::fbits(&i.operands[0]) != Some(width) {
            break;
        }
        let arg = |n: u16| match last[n as usize] {
            0 if width == 64 && f.is_scalar_d(n) => format!("v{n}"),
            0 => format!("(({vector})v{n})[0]"),
            bit => format!("fp_{}", bit.trailing_zeros()),
        };
        writeln!(fast, "f{width} fp_{k} = {} {op} {};", arg(x), arg(y)).unwrap();
        // A numeric consumer cannot discharge a strict producer's guard.
        if !raw[k] {
            let inputs = last[x as usize] | last[y as usize];
            pending = crate::nan_guard::sinks(pending, inputs, 1 << k);
        }
        last[d as usize] = 1 << k;
        let name = [("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "div")];
        let name = name.iter().find(|n| n.0.starts_with(op)).unwrap().1;
        items.push((name, d, x, y, false, raw[k]));
        len += 1;
    }
    if pending.count_ones() as usize == len {
        return len;
    }
    for k in bits(pending) {
        items[k as usize].4 = true;
    }
    (group.width, group.scalar, group.items) = (width, f.scalar_d, items);
    if pending != 0 {
        let guard = bits(pending)
            .map(|k| format!("fused{width}(fp_{k})"))
            .collect::<Vec<_>>()
            .join(" && ");
        writeln!(fast, "if (__builtin_expect({guard}, 1)) {{").unwrap();
    }
    for (n, bit) in last.iter().enumerate() {
        if *bit != 0 {
            let k = bit.trailing_zeros();
            if width == 64 && f.is_scalar_d(n as u16) {
                writeln!(fast, "v{n} = fp_{k};").unwrap();
            } else {
                writeln!(fast, "v{n} = (v128)({vector}){{fp_{k}}};").unwrap();
            }
        }
    }
    if pending == 0 {
        for site in &mut code[..len] {
            site.main.clear();
        }
        code[0].main = format!("{{ {fast}}}");
    } else {
        code[0]
            .main
            .insert_str(0, &format!("{{ {fast}}} else {{\n"));
        code[len - 1].main.push_str("\n} }");
    }
    len
}

impl Group {
    // the same but for the names of registers
    pub(crate) fn form(&self) -> String {
        let mut names = Vec::new();
        let mut name = |r: u16| {
            let known = names.iter().position(|&n| n == r);
            let n = known.unwrap_or_else(|| {
                names.push(r);
                names.len() - 1
            });
            format!("{n}{}", if self.held(r) { "s" } else { "" })
        };
        let mut form = self.width.to_string();
        for &(op, d, x, y, tested, raw) in &self.items {
            let (x, y) = (name(x), name(y));
            write!(form, " {op} {} {x} {y} {tested} {raw}", name(d)).unwrap();
        }
        form
    }

    fn held(&self, r: u16) -> bool {
        self.width == 64 && self.scalar >> r & 1 != 0
    }

    /// The text as a function group_<k> of the registers it uses; in Lean what it stands for, what that claims, and the proof
    pub(crate) fn proof(&self, k: usize) -> [String; 4] {
        let w = self.width;
        let lanes = if w == 64 { "f64x2" } else { "f32x4" };
        let used: BTreeSet<u16> = self.items.iter().flat_map(|i| [i.1, i.2, i.3]).collect();
        let ds: BTreeSet<u16> = self.items.iter().map(|i| i.1).collect();
        let list = |all: &BTreeSet<u16>, f: &dyn Fn(u16) -> String, by: &str| {
            all.iter().map(|&r| f(r)).collect::<Vec<_>>().join(by)
        };
        let place = |r| format!("v128 {}r{r}", if ds.contains(&r) { "&" } else { "" });
        let mut c = format!("void group_{k}({}) {{\n", list(&used, &place, ", "));
        for &r in &used {
            match self.held(r) {
                true => writeln!(c, "f64 v{r} = ((f64x2)r{r})[0];"),
                false => writeln!(c, "v128 v{r} = r{r};"),
            }
            .unwrap();
        }
        writeln!(c, "{}", self.text).unwrap();
        for &d in &ds {
            match self.held(d) {
                true => writeln!(c, "r{d} = (v128)({lanes}){{v{d}}};"),
                false => writeln!(c, "r{d} = v{d};"),
            }
            .unwrap();
        }
        c.push_str("}\n");
        let items: Vec<_> = self
            .items
            .iter()
            .map(|(o, d, x, y, t, r)| format!("⟨.{o}, {d}, {x}, {y}, {t}, {r}⟩"))
            .collect();
        let mut bank = "r".to_owned();
        for (i, d) in ds.iter().enumerate() {
            let last = if i + 1 < ds.len() { ".1" } else { "" };
            bank = format!("(set {bank} {d} new{}{last})", ".2".repeat(i));
        }
        let listed = format!(
            "def l{k} : List Item := [{}]\n\
             def f{k} (r : Bank) (new : {}) : Bank := {bank}\n\
             def g{k} (r : Bank) : Bank := f{k} r (Groups.group_{k} {})\n",
            items.join(", "),
            vec!["V128"; ds.len()].join(" × "),
            list(&used, &|r| format!("(r {r})"), " ")
        );
        let claim = format!("Agrees{w} g{k} l{k}");
        let proof = format!(
            "theorem t{k} : {claim} := agree{w} (ds := [{}]) (by tie Groups.group_{k} f{k} g{k} l{k}) (by decide) (by decide)\n",
            list(&ds, &|d| d.to_string(), ", ")
        );
        [c, listed, claim, proof]
    }
}
