// Runs samples of every instruction form in an emulator, to compare the registers they really read and write with the
// checker's table. CHECK_ELF names the executable to take them from, by default a guest program.
#[path = "../../recomp/tests/support/mod.rs"]
#[allow(dead_code)]
mod support;

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use check::{
    arm::{self, Flow},
    frame,
};
use rayon::prelude::*;
use recomp::Program;

const SAMPLES: usize = 6;

#[test]
fn table_agrees_with_an_emulator() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("roles");
    fs::create_dir_all(&dir).unwrap();
    let tests = concat!(env!("CARGO_MANIFEST_DIR"), "/tests");
    let elves: Vec<PathBuf> = env::var("CHECK_ELF").map_or_else(
        |_| {
            let base = [
                "-nostdlib",
                "-fno-stack-protector",
                "-ffreestanding",
                "-mno-outline-atomics",
                "-fno-math-errno",
            ];
            let programs = ["arith", "simd", "fp", "flags", "mem"];
            let build = |name: &&str| {
                let elf = dir.join(name);
                let source = format!("{tests}/../../recomp/tests/guest/{name}.c");
                support::ok(
                    support::aarch64("clang")
                        .args(base)
                        .arg(source)
                        .arg("-o")
                        .arg(&elf),
                )
                .unwrap();
                elf
            };
            programs.iter().map(build).collect()
        },
        |e| vec![e.into()],
    );
    // spread over the program: every form keeps the samples with the smallest hashes
    let mut forms: BTreeMap<String, BTreeMap<u32, u32>> = BTreeMap::new();
    for elf in elves {
        let data = fs::read(elf).unwrap();
        let p = Program::parse(&data).unwrap();
        for a in p
            .symbols
            .iter()
            .flat_map(|(&start, &end)| (start..end).step_by(4))
        {
            let Some(word) = p.word(a) else { continue };
            let Some(i) = arm::decode(word) else { continue };
            let form = format!("{i:?}").replace(|c: char| c.is_ascii_digit(), "");
            let samples = forms.entry(form).or_default();
            samples.insert(word.wrapping_mul(0x9e37_79b1), word);
            if samples.len() > SAMPLES {
                samples.pop_last();
            }
        }
    }
    let mut records = Vec::new();
    let (mut run, mut skipped) = (0usize, BTreeMap::<String, usize>::new());
    for (form, samples) in &forms {
        for &word in samples.values() {
            let i = arm::decode(word).unwrap();
            let f = arm::facts(0, &i);
            let name = form.split([' ', ',']).nth(2).unwrap_or(form).to_owned();
            // control flow and the kernel need more than registers, and a load near the code finds no data there
            // nor is there a fixed result for the running counter and for a switch to another vector unit
            let text = format!("{i:?}");
            if text.contains("SystemReg(24322)")
                || text.contains("PstateField(27)")
                || f.flow != Flow::Next
                || form.contains("SVC")
                || form.contains("PCOffset") && form.contains("LD")
            {
                *skipped.entry(name).or_default() += 1;
                continue;
            }
            run += 1;
            let (bases, indexes) = arm::address(&i);
            // and what it does by a register and constants
            let none = frame::Reach {
                by: 32,
                low: 0,
                high: 0,
                made: None,
                moves: [0; 2],
            };
            let reach = frame::reach(&i, f.writes).unwrap_or(none);
            let (made, offset) = reach.made.unwrap_or((32, 0));
            let bit = |m: u64| m.trailing_zeros();
            let [first, second] = reach.moves.map(bit);
            let (low, high) = (reach.low as u32, reach.high as u32);
            let (by, made, offset) = (reach.by as u32, made as u32, offset as u32);
            for w in [
                word, bases, indexes, by, low, high, made, offset, first, second, 0, 0,
            ] {
                records.extend_from_slice(&w.to_le_bytes());
            }
            records.extend_from_slice(&f.reads.to_le_bytes());
            records.extend_from_slice(&f.writes.to_le_bytes());
        }
    }
    println!(
        "{} forms, {run} samples run, skipped {skipped:?}",
        forms.len()
    );
    let harness = dir.join("harness");
    support::ok(
        support::aarch64("clang")
            .args(["-static", "-o"])
            .arg(&harness)
            .arg(format!("{tests}/roles.c")),
    )
    .unwrap();
    let parts: Vec<_> = records.chunks(80 * run.div_ceil(8)).collect();
    let outs: Vec<_> = parts
        .par_iter()
        .enumerate()
        .map(|(k, part)| {
            let list = dir.join(format!("records{k}"));
            fs::write(&list, part).unwrap();
            let mut qemu = Command::new("qemu-aarch64");
            qemu.args(["-cpu", "max,pauth=off"]).arg(&harness).arg(list);
            support::run(&mut qemu).unwrap()
        })
        .collect();
    let text: String = outs
        .iter()
        .map(|o| String::from_utf8_lossy(&o.stdout))
        .collect();
    for l in text
        .lines()
        .filter(|l| !l.ends_with(" ok") && !l.contains(" idle "))
    {
        let word = l
            .split(' ')
            .next()
            .and_then(|w| u32::from_str_radix(w, 16).ok());
        println!("{l} {:?}", word.and_then(arm::decode));
    }
    println!("{} idle", text.matches(" idle ").count());
    for out in outs {
        assert!(
            out.status.success(),
            "{:?} {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
