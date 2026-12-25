// Reads the divisions that arithmetic.rs wrote back from the finished C and compares them with the executable's own
// instructions, so that a mistake in finding or in writing one fails the build.
use anyhow::{Result, ensure};
use yaxpeax_arm::armv8::a64::{Opcode::*, Operand::*, SizeCode::X};

use super::{defs, imm};
use crate::lift::{Env, Flow, flow};

/// `num_<number>` in the C of a function, and the address of the UMULH it stands for
pub(crate) struct Division {
    pub number: usize,
    pub at: u64,
}

// The constant that moves leave in x<r> before `at`, and the address of the first of them
fn constant(env: &Env, r: u16, at: u64) -> Option<(u64, u64)> {
    let mut parts = Vec::new();
    for a in (1..).map(|k| at - 4 * k) {
        let i = env.decode(a)?;
        if !matches!(flow(a, &i), Flow::Next) {
            return None;
        }
        if defs(env, a, &i) >> r & 1 == 0 {
            continue;
        }
        let whole = match (i.opcode, i.operands) {
            (MOVK, [Register(X, _), ImmShift(v, s), ..]) => {
                parts.push((u64::from(v), s));
                continue;
            }
            (MOVZ, [Register(X, _), v, ..]) => imm(&v)?,
            (MOVN, [Register(X, _), v, ..]) => !imm(&v)?,
            (ORR, [_, Register(X, 31), v, ..]) => imm(&v)?,
            _ => return None,
        };
        let put = |x: u64, &(v, s): &(u64, u8)| x & !(0xffff << s) | v << s;
        return Some((parts.iter().rev().fold(whole, put), a));
    }
    None
}

// The C has `num_<n> = x; q = mulhu(..);` for the UMULH and `q = num_<n> / <divisor>` for the LSR of q behind it, and
// does not name q in between. The divisor passes the test that proof/quotient proves, with the multiplier and the shift
// of the instructions.
fn agrees(env: &Env, d: &Division, c: &str) -> Option<()> {
    let umulh = env.decode(d.at)?;
    let (UMULH, [Register(X, q), Register(X, i), Register(X, j), _]) =
        (umulh.opcode, umulh.operands)
    else {
        return None;
    };
    let (_, rest) = c.split_once(&format!("num_{} = x", d.number))?;
    let (x, rest) = rest.split_once(&format!("; x{q} = mulhu(x{i}, x{j});"))?;
    let (between, rest) = rest.split_once(&format!("x{q} = num_{} / ", d.number))?;
    let divisor = rest.split_once("ull;")?.0.parse().ok()?;
    let m = if x.parse() == Ok(i) { j } else { i };
    let (multiplier, start) = constant(env, m, d.at)?;
    let next = |a: &u64| {
        env.decode(*a)
            .is_some_and(|i| defs(env, *a, &i) >> q & 1 != 0)
    };
    let lsr = (d.at + 4..d.at + 256).step_by(4).find(next)?;
    let shift = match env.decode(lsr).map(|i| (i.opcode, i.operands)) {
        Some((UBFM, [Register(X, _), Register(X, n), s, e])) if n == q && imm(&e) == Some(63) => {
            imm(&s)?
        }
        _ => return None,
    };
    let straight = |a| matches!(env.decode(a), Some(i) if matches!(flow(a, &i), Flow::Next));
    let entered = |a| c.contains(&format!("L_{a:x}:"));
    let mut words = between.split(|c: char| !c.is_ascii_alphanumeric());
    let holds = (x.parse() == Ok(i) || x.parse() == Ok(j))
        && (d.at..lsr).step_by(4).all(straight)
        && !(start + 4..=lsr).step_by(4).any(entered)
        && !words.any(|w| w == format!("x{q}"))
        && !between.contains(&format!("X({q})"))
        && crate::quotient::exact(multiplier, divisor, shift.try_into().ok()?);
    holds.then_some(())
}

/// Whether every division in the C of a function gives what its instructions give
pub(crate) fn check(env: &Env, divisions: &[Division], c: &str) -> Result<()> {
    ensure!(
        c.matches("num_").count() == 3 * divisions.len(),
        "the C has other divisions than were found"
    );
    for d in divisions {
        ensure!(
            agrees(env, d, c).is_some(),
            "the C for the UMULH at {:#x} is not a division that gives the same",
            d.at
        );
    }
    Ok(())
}
