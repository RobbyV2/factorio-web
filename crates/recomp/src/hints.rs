use std::{collections::BTreeMap, fmt::Write, ops::Range};

use anyhow::{Context, Result, ensure};
use rayon::prelude::*;
use wasmparser::{ExternalKind, FunctionBody, Operator, Parser, Payload, TypeRef};

use crate::section;

// The export of branches.cpp that takes a condition and a branch index, counts and returns the condition.
const COUNTER: &str = "count_branch";
const NAME: &str = "metadata.code.branch_hint";
// The branches it has room for.
const CAPACITY: usize = 1 << 21;
// A side taken at most this often is unlikely: V8 moves it and the spills it needs out of the way of the other.
const RARE: u64 = 50;
const FNV_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x100_0000_01b3;

struct Module<F> {
    // the code section with its header
    code: Range<usize>,
    counter: Option<u32>,
    hinted: bool,
    functions: Vec<F>,
}

struct Function<'a> {
    index: u32,
    // Its name and a hash of its control flow, so a profile of other code, or of the other memory width, does not apply.
    key: String,
    body: &'a [u8],
    // offsets of its br_if and if instructions
    branches: Vec<usize>,
}

impl<F: Send> Module<F> {
    // Function names come from the linker's map: the page's module has none.
    fn inspect<'a>(
        bytes: &'a [u8],
        map: &str,
        visit: impl Fn(u32, &FunctionBody<'a>, &str, &str) -> Result<F> + Sync,
    ) -> Result<Self> {
        let (mut imports, mut end, mut code) = (0, 8, None);
        let (mut counter, mut bodies) = (None, Vec::new());
        let mut hinted = false;
        for payload in Parser::new(0).parse_all(bytes) {
            let payload = payload?;
            match &payload {
                Payload::ImportSection(r) => {
                    for i in r.clone().into_imports() {
                        imports += u32::from(matches!(i?.ty, TypeRef::Func(_)));
                    }
                }
                Payload::ExportSection(r) => {
                    for e in r.clone() {
                        let e = e?;
                        if e.kind == ExternalKind::Func && e.name == COUNTER {
                            counter = Some(e.index);
                        }
                    }
                }
                Payload::CodeSectionStart { range, .. } => {
                    code = Some(end..range.end);
                }
                Payload::CustomSection(s) if s.name() == NAME => hinted = true,
                Payload::CodeSectionEntry(body) => {
                    bodies.push(body.clone());
                    continue;
                }
                _ => {}
            }
            if let Some((_, range)) = payload.as_section() {
                end = range.end;
            }
        }
        let code = code.context("module without code")?;
        let names = symbols(map);
        ensure!(names.len() == bodies.len(), "the map is of another module");
        let functions = bodies
            .par_iter()
            .zip(names)
            .enumerate()
            .map(|(i, (body, (file, name)))| visit(imports + u32::try_from(i)?, body, file, name))
            .collect::<Result<_>>()?;
        Ok(Self {
            code,
            counter,
            hinted,
            functions,
        })
    }
}

impl<'a> Module<Function<'a>> {
    fn parse(bytes: &'a [u8], map: &str) -> Result<Self> {
        Self::inspect(bytes, map, |index, body, _, name| {
            let range = body.range();
            let start = range.start;
            let (mut branches, mut shape, mut before) = (Vec::new(), FNV_BASIS, 0);
            for o in body.get_operators_reader()?.into_iter_with_offsets() {
                let (o, at) = o?;
                if matches!(o, Operator::BrIf { .. } | Operator::If { .. }) {
                    branches.push(at - start);
                }
                // Opcodes below local.get are control flow. The one before a branch computes its condition.
                let code = u64::from(bytes[at]);
                if code < 0x20 {
                    shape = (shape ^ (before << 8 | code)).wrapping_mul(FNV_PRIME);
                }
                before = code;
            }
            Ok(Function {
                index,
                key: format!("{name} {shape:x}"),
                body: &bytes[start..range.end],
                branches,
            })
        })
    }
}

// Under its code section a wasm-ld map has a line per function, `file:(name)`, each followed by its symbols, further in.
pub(crate) fn symbols(map: &str) -> Vec<(&str, &str)> {
    const TEXT: usize = 27;
    map.lines()
        .map(|line| line.get(TEXT..).unwrap_or_default())
        .skip_while(|text| *text != "CODE")
        .skip(1)
        .take_while(|text| text.starts_with(' '))
        .filter(|text| !text.starts_with(&" ".repeat(16)))
        .map(|text| {
            text.trim()
                .split_once(":(")
                .map_or(("", ""), |(file, name)| (file, name.trim_end_matches(')')))
        })
        .collect()
}

pub(crate) fn leb(out: &mut Vec<u8>, value: usize) -> Result<()> {
    let mut value = u64::from(u32::try_from(value)?);
    loop {
        let byte = section::byte(value);
        out.push(byte as u8);
        if byte < 128 {
            return Ok(());
        }
        value = section::rest(value);
    }
}

pub(crate) fn section(out: &mut Vec<u8>, id: u8, body: &[u8]) -> Result<()> {
    out.push(id);
    leb(out, body.len())?;
    out.extend_from_slice(body);
    Ok(())
}

/// The module with each function body as `edit` makes it.
pub(crate) fn rewrite(
    bytes: &[u8],
    mut edit: impl FnMut(&FunctionBody) -> Result<Vec<u8>>,
) -> Result<Vec<u8>> {
    // the code section with its header
    let (mut end, mut old, mut code) = (8, 0..0, Vec::new());
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload?;
        match &payload {
            Payload::CodeSectionStart { count, range, .. } => {
                old = end..range.end;
                leb(&mut code, *count as usize)?;
            }
            Payload::CodeSectionEntry(body) => {
                let body = edit(body)?;
                leb(&mut code, body.len())?;
                code.extend(body);
            }
            _ => {}
        }
        if let Some((_, range)) = payload.as_section() {
            end = range.end;
        }
    }
    let mut out = bytes[..old.start].to_vec();
    section(&mut out, 10, &code)?;
    out.extend_from_slice(&bytes[old.end..]);
    Ok(out)
}

/// Pass the condition of every branch through the counter. Returns the module and, for `collect`, each function's
/// branches.
pub fn count(bytes: &[u8], map: &str) -> Result<(Vec<u8>, String)> {
    let m = Module::parse(bytes, map)?;
    let counter = m.counter.context("module without a branch counter")?;
    let (mut key, mut next, mut functions) = (String::new(), 0, m.functions.iter());
    let out = rewrite(bytes, |_| {
        let f = functions.next().context("more code than functions")?;
        let mut body = Vec::new();
        let mut from = 0;
        if f.index != counter {
            writeln!(key, "{}\t{}", f.branches.len(), f.key)?;
            for &at in &f.branches {
                body.extend_from_slice(&f.body[from..at]);
                // The immediate of i32.const is signed: a last group of zeros keeps the index positive.
                body.push(0x41);
                leb(&mut body, next)?;
                if let Some(last) = body.last_mut() {
                    *last |= 0x80;
                }
                body.extend([0, 0x10]);
                leb(&mut body, counter as usize)?;
                next += 1;
                from = at;
            }
        }
        body.extend_from_slice(&f.body[from..]);
        Ok(body)
    })?;
    ensure!(next <= CAPACITY, "{next} branches exceed the counter table");
    Ok((out, key))
}

/// A profile from the counts of a run: a line for each function that ran, with the times each branch was not taken and
/// taken.
pub fn collect(key: &str, counts: &[u8]) -> Result<String> {
    let (pairs, rest) = counts.as_chunks::<16>();
    ensure!(rest.is_empty(), "truncated branch counts");
    let (mut out, mut from) = (String::new(), 0);
    for line in key.lines() {
        let (n, function) = line.split_once('\t').context("invalid branch key")?;
        let to = from + n.parse::<usize>()?;
        let pairs = pairs.get(from..to).context("missing branch counts")?;
        from = to;
        if pairs.iter().all(|p| *p == [0; 16]) {
            continue;
        }
        write!(out, "{function}\t")?;
        for p in pairs {
            let both = u128::from_le_bytes(*p);
            write!(out, "{}/{} ", both as u64, (both >> 64) as u64)?;
        }
        out.push('\n');
    }
    Ok(out)
}

type Counts = Vec<[u64; 2]>;

// Profiles of the same function add up.
fn read(profile: &str) -> Result<BTreeMap<&str, Counts>> {
    let mut all: BTreeMap<_, Counts> = BTreeMap::new();
    for line in profile.lines() {
        let (function, counts) = line.split_once('\t').context("invalid branch profile")?;
        let sum = all.entry(function).or_default();
        for (i, count) in counts.split_whitespace().enumerate() {
            let (no, yes) = count.split_once('/').context("invalid branch count")?;
            if i == sum.len() {
                sum.push([0; 2]);
            }
            sum[i][0] += no.parse::<u64>()?;
            sum[i][1] += yes.parse::<u64>()?;
        }
    }
    Ok(all)
}

/// Add the branch hint section of the WebAssembly specification for the branches that nearly always go one way. A custom
/// section carries no meaning for execution.
pub fn hint(bytes: &[u8], map: &str, profile: &str) -> Result<(Vec<u8>, usize)> {
    let m = Module::parse(bytes, map)?;
    let counts = read(profile)?;
    let groups = m.functions.iter().filter_map(|f| {
        let counts = counts.get(f.key.as_str())?;
        let likely = f
            .branches
            .iter()
            .zip(counts)
            .filter_map(|(&at, &[no, yes])| {
                let rare = (no + yes) / RARE;
                match (no <= rare, yes <= rare) {
                    (true, false) => Some((at, true)),
                    (false, true) => Some((at, false)),
                    _ => None,
                }
            })
            .collect();
        Some((f.index, likely))
    });
    insert(bytes, m.code.start, groups)
}

type Directions = Vec<(usize, bool)>;

#[derive(Clone, Copy, PartialEq)]
enum Path {
    Trap,
    Exit,
    Repeat,
    Unknown,
}

enum Step {
    Open(bool),
    End(bool),
    Else,
    Jump(u32),
    Stop(Path),
    Test {
        at: usize,
        depth: Option<u32>,
        guard: Option<bool>,
    },
}

// Work backwards so the destination of a forward jump is already known.
fn directions(steps: Vec<Step>) -> Result<Directions> {
    use Path::*;
    let mut hints = Vec::new();
    // A branch to an if goes to its end, a false condition to its else.
    let mut labels: Vec<(Path, Path)> = Vec::new();
    let mut next = Exit;
    for step in steps.into_iter().rev() {
        let target = |depth: u32| labels.iter().rev().nth(depth as usize).context("no label");
        match step {
            Step::End(false) => labels.push((next, next)),
            Step::End(true) => {
                labels.push((Repeat, next));
                if next != Trap {
                    next = Exit;
                }
            }
            Step::Open(is_loop) => {
                labels.pop().context("no block")?;
                if is_loop {
                    next = Unknown;
                }
            }
            Step::Else => {
                let (end, other) = labels.last_mut().context("no if")?;
                *other = next;
                next = *end;
            }
            Step::Jump(depth) => next = target(depth)?.0,
            Step::Stop(path) => next = path,
            Step::Test { at, depth, guard } => {
                let (yes, no) = match depth {
                    Some(d) => (target(d)?.0, next),
                    None => (next, labels.pop().context("no if")?.1),
                };
                let likely = match (yes, no) {
                    (Trap, Trap) => None,
                    (Trap, _) | (Exit, Repeat) => Some(false),
                    (_, Trap) | (Repeat, Exit) => Some(true),
                    _ => guard,
                };
                if let Some(taken) = likely {
                    hints.push((at, taken));
                }
                next = if yes == no { yes } else { Unknown };
            }
        }
    }
    hints.reverse();
    Ok(hints)
}

fn predict(body: &FunctionBody) -> Result<Directions> {
    use Operator::*;
    let start = body.range().start;
    let (mut steps, mut loops) = (Vec::new(), vec![false]);
    let (mut last, mut same, mut guard, mut saved) = (None, false, None, None);
    for op in body.get_operators_reader()?.into_iter_with_offsets() {
        let (op, at) = op?;
        let mut get = None;
        let test = move |depth| Step::Test {
            at: at - start,
            depth,
            guard,
        };
        guard = match op {
            // rt.h's TESTED compares a local to itself and puts the result in another local.
            LocalGet { local_index } => {
                get = Some(local_index);
                saved.and_then(|(slot, value)| (slot == local_index).then_some(value))
            }
            LocalSet { local_index } | LocalTee { local_index } => {
                if guard.is_some() || saved.is_some_and(|(slot, _)| slot == local_index) {
                    saved = guard.map(|value| (local_index, value));
                }
                guard.filter(|_| matches!(op, LocalTee { .. }))
            }
            F32Eq | F64Eq if same => Some(true),
            F32Ne | F64Ne | F32x4Ne | F64x2Ne if same => Some(false),
            V128AnyTrue => guard,
            I32Eqz => guard.map(|value| !value),
            _ => None,
        };
        same = last.is_some() && last == get;
        last = get;
        let step = match op {
            Block { .. } | Loop { .. } | TryTable { .. } => {
                let is_loop = matches!(op, Loop { .. });
                if is_loop {
                    saved = None;
                }
                loops.push(is_loop);
                Step::Open(is_loop)
            }
            If { .. } => {
                loops.push(false);
                test(None)
            }
            Else => {
                saved = None;
                Step::Else
            }
            End => {
                saved = None;
                Step::End(loops.pop().context("no label")?)
            }
            BrIf { relative_depth } => test(Some(relative_depth)),
            Br { relative_depth } => Step::Jump(relative_depth),
            Unreachable | Throw { .. } | ThrowRef => Step::Stop(Path::Trap),
            Return | ReturnCall { .. } | ReturnCallIndirect { .. } => Step::Stop(Path::Exit),
            BrTable { .. } => Step::Stop(Path::Unknown),
            _ => continue,
        };
        steps.push(step);
    }
    directions(steps)
}

pub fn static_hints(bytes: &[u8], map: &str) -> Result<(Vec<u8>, usize)> {
    let m = Module::inspect(bytes, map, |index, body, file, _| {
        let likely = if file.ends_with(".c.o") {
            predict(body)?
        } else {
            Vec::new()
        };
        Ok((index, likely))
    })?;
    if m.hinted || m.functions.iter().all(|(_, hints)| hints.is_empty()) {
        return Ok((bytes.to_vec(), 0));
    }
    insert(bytes, m.code.start, m.functions)
}

fn insert(
    bytes: &[u8],
    start: usize,
    groups: impl IntoIterator<Item = (u32, Directions)>,
) -> Result<(Vec<u8>, usize)> {
    let (mut functions, mut hints, mut list) = (0, 0, Vec::new());
    for (index, likely) in groups {
        if likely.is_empty() {
            continue;
        }
        functions += 1;
        hints += likely.len();
        leb(&mut list, index as usize)?;
        leb(&mut list, likely.len())?;
        for (at, taken) in likely {
            leb(&mut list, at)?;
            list.extend([1, u8::from(taken)]);
        }
    }
    let mut body = Vec::new();
    leb(&mut body, NAME.len())?;
    body.extend_from_slice(NAME.as_bytes());
    leb(&mut body, functions)?;
    body.extend(list);
    let mut out = Vec::with_capacity(bytes.len() + body.len() + 6);
    out.extend_from_slice(&bytes[..start]);
    section(&mut out, 0, &body)?;
    out.extend_from_slice(&bytes[start..]);
    Ok((out, hints))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Two functions of type [i32] -> [i32]: a br_if and an if around nops, and the counter.
    const BRANCHES: &[u8] = &[
        0, 0x02, 0x40, 0x20, 0, 0x0d, 0, 0x01, 0x0b, 0x20, 0, 0x04, 0x40, 0x01, 0x0b, 0x20, 0, 0x0b,
    ];
    const RETURN: &[u8] = &[0, 0x20, 0, 0x0b];
    const MAP: &str = "    Addr      Off     Size Out     In      Symbol
       -       10        6 FUNCTION
       -       36       2a CODE
       -       37       18         a.o:(f)
       -       37       18                 f
       -       4f        8         a.o:(count_branch)
       -       4f        8                 count_branch
       -       60       1e CUSTOM(producers)";

    fn module() -> Vec<u8> {
        let mut code = vec![2];
        for body in [BRANCHES, RETURN] {
            leb(&mut code, body.len()).unwrap();
            code.extend(body);
        }
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        section(&mut out, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]).unwrap();
        section(&mut out, 3, &[2, 0, 0]).unwrap();
        section(
            &mut out,
            7,
            &[&[1, 12], COUNTER.as_bytes(), &[0, 1]].concat(),
        )
        .unwrap();
        section(&mut out, 10, &code).unwrap();
        section(&mut out, 0, b"\x04tail").unwrap();
        out
    }

    #[test]
    fn hints_are_one_section_before_the_code() {
        let module = module();
        let m = Module::parse(&module, MAP).unwrap();
        let (start, f) = (m.code.start, &m.functions[0].key);
        let (out, hints) = hint(&module, MAP, &format!("{f}\t0/200 99/1 \ng\t5/0 \n")).unwrap();
        assert_eq!(hints, 2);
        let mut added = vec![25];
        added.extend(b"metadata.code.branch_hint");
        // one function with index 0, the br_if at 5 taken, the if at 11 not
        added.extend([1, 0, 2, 5, 1, 1, 11, 1, 0]);
        let mut expected = module[..start].to_vec();
        section(&mut expected, 0, &added).unwrap();
        expected.extend(&module[start..]);
        assert_eq!(out, expected);
        // even branches, other code and functions that did not run
        for profile in [
            format!("{f}\t60/40 50/50 \n"),
            format!("{f}0\t0/9 0/9 \n"),
            format!("{f}\t0/0 0/0 \n"),
        ] {
            assert_eq!(hint(&module, MAP, &profile).unwrap().1, 0);
        }
    }

    #[test]
    fn predictions_only_add_hints_to_translated_branches() {
        let map = MAP.replace("a.o:(f)", "f0000.c.o:(f)");
        for width in ["i32", "i64"] {
            let bytes = wat::parse_str(format!(
                "(module (import \"a\" \"b\" (func)) (memory {width} 1) (tag $t)
                   (func (param i32 f64 f64 v128) (local i32)
                     local.get 1 local.get 1 f64.eq local.set 4
                     block local.get 4 br_if 0 nop end
                     local.get 3 local.get 3 f32x4.ne v128.any_true local.set 4
                     block local.get 4 i32.eqz br_if 0 nop end
                     local.get 1 local.get 1 f64.ne if nop end
                     local.get 1 local.get 2 f64.eq if nop end
                     local.get 1 local.get 1 f64.eq local.set 4
                     local.get 0 local.set 4 local.get 4 if nop end
                     {}
                     block block local.get 0 br_if 1 end unreachable end
                     block try_table (catch_all 0) local.get 0 if throw $t else nop end end end
                     local.get 0 if nop else unreachable end
                     loop local.get 0 br_if 0 end
                     block loop local.get 0 br_if 1 br 0 end end)
                   (func (param i32) loop local.get 0 br_if 0 end))",
                "nop ".repeat(130)
            ))
            .unwrap();
            let m = Module::parse(&bytes, &map).unwrap();
            let (out, count) = static_hints(&bytes, &map).unwrap();
            wasmparser::Validator::new().validate_all(&out).unwrap();
            let start = m.code.start;
            let end = start + out.len() - bytes.len();
            assert_eq!([&out[..start], &out[end..]].concat(), bytes);
            assert_eq!(static_hints(&out, &map).unwrap(), (out.clone(), 0));
            assert_eq!(static_hints(&bytes, MAP).unwrap(), (bytes.clone(), 0));
            let profile = format!("{}\t100/0", m.functions[0].key);
            let (measured, n) = hint(&bytes, &map, &profile).unwrap();
            assert_eq!(n, 1);
            assert_eq!(static_hints(&measured, &map).unwrap(), (measured, 0));
            let mut got = Vec::new();
            for p in Parser::new(0).parse_all(&out) {
                if let Payload::CustomSection(s) = p.unwrap()
                    && let wasmparser::KnownCustom::BranchHints(groups) = s.as_known()
                {
                    for f in groups {
                        let f = f.unwrap();
                        assert_eq!(f.func, 1);
                        for h in f.hints {
                            let h = h.unwrap();
                            got.push((h.func_offset as usize, h.taken));
                        }
                    }
                }
            }
            let at = &m.functions[0].branches;
            assert_eq!(count, 8);
            assert_eq!(
                got,
                [
                    (at[0], true),
                    (at[1], true),
                    (at[2], false),
                    (at[5], true),
                    (at[6], false),
                    (at[7], true),
                    (at[8], true),
                    (at[9], false)
                ]
            );
        }
    }

    #[test]
    fn counts_become_a_profile() {
        let (counted, key) = count(&module(), MAP).unwrap();
        let module = module();
        let f = &Module::parse(&module, MAP).unwrap().functions[0].key;
        assert_eq!(key, format!("2\t{f}\n"));
        let m = Module::parse(&counted, MAP).unwrap();
        let call = |i| [&[0x41, 0x80 | i, 0, 0x10, 1][..]].concat();
        for (i, &at) in m.functions[0].branches.iter().enumerate() {
            assert!(m.functions[0].body[..at].ends_with(&call(i as u8)));
        }
        assert_eq!(m.functions[1].body, RETURN);
        let counts: Vec<u8> = [3u64, 4, 5, 6]
            .iter()
            .flat_map(|n| n.to_le_bytes())
            .collect();
        assert_eq!(collect(&key, &counts).unwrap(), format!("{f}\t3/4 5/6 \n"));
        assert_eq!(collect(&key, &[0; 32]).unwrap(), "");
        assert!(collect(&key, &[0; 16]).is_err());
    }

    #[test]
    fn section_lengths_are_leb128() {
        for (value, bytes) in [
            (0, &[0][..]),
            (127, &[0x7f]),
            (128, &[0x80, 1]),
            (16384, &[0x80, 0x80, 1]),
            (u32::MAX as usize, &[0xff, 0xff, 0xff, 0xff, 0x0f]),
        ] {
            let mut out = Vec::new();
            leb(&mut out, value).unwrap();
            assert_eq!(out, bytes);
        }
    }
}
