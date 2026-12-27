use super::*;
use SizeCode::X;

struct Group {
    low: i64,
    written: bool,
    last: Option<(i64, i64)>,
}

fn transfer(i: &Instruction) -> Option<(i64, bool)> {
    let size = F::reg_ty(&i.operands[0])?.1 as i64;
    Some(match i.opcode {
        LDR | LDUR | LDTR => (size, false),
        LDP | LDNP => (2 * size, false),
        LDURB | LDURSB | LDRB | LDRSB | LDTRB | LDTRSB => (1, false),
        LDURH | LDURSH | LDRH | LDRSH | LDTRH | LDTRSH => (2, false),
        LDURSW | LDRSW | LDTRSW => (4, false),
        LDPSW => (8, false),
        STR | STUR | STTR => (size, true),
        STP | STNP => (2 * size, true),
        STURB | STRB | STTRB => (1, true),
        STURH | STRH | STTRH => (2, true),
        _ => return None,
    })
}

fn address(i: &Instruction) -> Option<(u16, i32, Option<i32>)> {
    i.operands.iter().find_map(|o| match *o {
        RegPreIndex(n, v, back) => Some((n, v, back.then_some(v))),
        RegPostIndex(n, v) => Some((n, 0, Some(v))),
        _ => None,
    })
}

// Give clang one pointer and constant byte offsets, even across adjustments of the base.
// Subtract from the instruction's own input so no other register has to stay live.
pub(super) fn group(f: &F, addrs: &[u64], code: &mut [Site]) {
    let mut bases = [None; 32];
    let mut groups = Vec::new();
    let mut uses = Vec::new();
    for (k, ((&a, &i), site)) in f.insts.iter().zip(code.iter()).enumerate() {
        if f.labels.contains(&a) || k > 0 && addrs[k - 1] + 4 != a {
            bases.fill(None);
        }
        let Some(i) = i.filter(|i| {
            site.reader.is_none() && matches!(flow(a, i), Flow::Next | Flow::Branch(_))
        }) else {
            bases.fill(None);
            continue;
        };
        let mut base = |n: u16| {
            *bases[n as usize].get_or_insert_with(|| {
                groups.push(Group {
                    low: i64::MAX,
                    written: false,
                    last: None,
                });
                (groups.len() - 1, 0i64)
            })
        };
        let next = match (i.opcode, i.operands) {
            (ADD | SUB, [RegisterOrSP(X, d), RegisterOrSP(X, n), amount, _])
                if let Some(v) = imm(&amount).and_then(|v| i32::try_from(v).ok()) =>
            {
                let (id, p) = base(n);
                let delta = if i.opcode == ADD { v } else { -v };
                Some((d, (id, p + i64::from(delta))))
            }
            (
                ORR,
                [
                    Register(X, d @ 0..31),
                    Register(X, 31),
                    RegShift(ShiftStyle::LSL, 0, X, n @ 0..31),
                    _,
                ],
            ) => Some((d, base(n))),
            _ if let Some((n, delta, back)) = address(&i)
                && let Some((size, store)) = transfer(&i)
                && !f.elided.contains_key(&a)
                && !f.env.p.atomics.contains(&a)
                && site.main.contains("MEM(") =>
            {
                let (id, p) = base(n);
                let g = &mut groups[id];
                let start = p + i64::from(delta);
                let end = start + size;
                let at = if back.is_some() { start } else { start.min(p) };
                g.low = g.low.min(at);
                let inside = g.last.filter(|&(lo, hi)| lo <= start && end <= hi);
                g.written |= store;
                if !store {
                    uses.push((k, id, at, inside.map(|(lo, _)| lo)));
                }
                if store || inside.is_none() {
                    g.last = Some((start, end));
                }
                back.map(|v| (n, (id, p + i64::from(v))))
            }
            _ => None,
        };
        for n in bits(site.defd & 0xffff_ffff) {
            bases[n as usize] = None;
        }
        if let Some((n, value)) = next {
            bases[n as usize] = Some(value);
        }
    }
    for (k, id, at, inside) in uses {
        // Exposing disjoint fields to clang can reorder stores before a bounds trap.
        // With writes, only reuse an already accessed range.
        let g = &groups[id];
        let low = match (g.written, inside) {
            (false, _) => g.low,
            (true, Some(lo)) => lo,
            (true, None) => continue,
        };
        if at > low {
            rebase(&mut code[k].main, (at - low) as u64);
        }
    }
}

fn rebase(c: &mut String, shift: u64) {
    let mut result = String::with_capacity(c.len());
    let mut start = 0;
    for (at, access, offset) in crate::lift::accesses(c) {
        let Some(k) = offset
            .and_then(|v| v.checked_add(shift))
            .filter(|&k| crate::offset::folds(k))
        else {
            return;
        };
        let Some((base, _)) = access.rsplit_once(", ") else {
            return;
        };
        result.push_str(&c[start..at]);
        match base.rsplit_once(" + -") {
            Some((reg, n)) if let Ok(n) = n.parse::<u32>() => {
                write!(result, "{reg} + -{}, {k})", shift + u64::from(n)).unwrap();
            }
            _ => write!(result, "{base} - {shift}, {k})").unwrap(),
        }
        start = at + access.len();
    }
    result.push_str(&c[start..]);
    *c = result;
}

#[test]
fn offsets_fit_the_whole_pair() {
    let pair = "{u64 a_ = x3; x3 = MEM(U64, a_, 0); x4 = MEM(U64, a_, 8);}";
    let mut c = pair.to_owned();
    rebase(&mut c, LOAD_BASE - 7);
    assert_eq!(c, pair);
    rebase(&mut c, LOAD_BASE - 8);
    assert_eq!(
        c,
        "{u64 a_ = x3; x3 = MEM(U64, a_ - 16777208, 16777208); x4 = MEM(U64, a_ - 16777208, 16777216);}"
    );
}
