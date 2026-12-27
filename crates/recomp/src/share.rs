use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

use anyhow::{Context, Result, ensure};
use wasmparser::{
    BinaryReader, FuncType, FunctionBody, KnownCustom, Operator as Op, Parser, Payload, TypeRef,
    ValType::{self, I32, I64},
};

use crate::hints::{leb, section, symbols};

type Groups = BTreeMap<(u32, Vec<u8>), Vec<Copy>>;

#[derive(Default)]
struct Module<'a> {
    bytes: &'a [u8],
    sections: Vec<(u8, &'a [u8])>,
    types: Vec<FuncType>,
    functions: Vec<u32>,
    imports: usize,
    bodies: Vec<FunctionBody<'a>>,
    hinted: BTreeSet<usize>,
}

impl<'a> Module<'a> {
    fn parse(bytes: &'a [u8]) -> Result<Self> {
        let mut m = Self {
            bytes,
            ..Self::default()
        };
        for p in Parser::new(0).parse_all(bytes) {
            let p = p?;
            if let Some((id, range)) = p.as_section() {
                m.sections.push((id, &bytes[range]));
            }
            match p {
                Payload::TypeSection(r) => {
                    m.types = r.into_iter_err_on_gc_types().collect::<Result<_, _>>()?
                }
                Payload::ImportSection(r) => {
                    for i in r.into_imports() {
                        m.imports += usize::from(matches!(i?.ty, TypeRef::Func(_)));
                    }
                }
                Payload::FunctionSection(r) => {
                    m.functions = r.into_iter().collect::<Result<_, _>>()?
                }
                Payload::CustomSection(r) => {
                    if let KnownCustom::BranchHints(hints) = r.as_known() {
                        for f in hints {
                            m.hinted.insert(f?.func as usize);
                        }
                    }
                }
                Payload::CodeSectionEntry(b) => m.bodies.push(b),
                _ => {}
            }
        }
        ensure!(
            m.functions.len() == m.bodies.len(),
            "function and code counts differ"
        );
        Ok(m)
    }

    fn signature(&self, k: usize) -> Result<&FuncType> {
        let ty = *self.functions.get(k).context("unknown function")?;
        self.types.get(ty as usize).context("unknown function type")
    }

    fn groups(&self, map: &str, profile: &str) -> Result<Groups> {
        let names = symbols(map);
        ensure!(
            names.len() == self.bodies.len(),
            "the map is of another module"
        );
        // A stale control-flow hash still means the function ran.
        let hot: BTreeSet<_> = profile
            .lines()
            .filter_map(|s| s.split_once(' ').map(|p| p.0))
            .collect();
        let mut groups = Groups::new();
        for (k, (_, name)) in names.into_iter().enumerate() {
            if !name.starts_with("f_")
                || hot.contains(name)
                || self.hinted.contains(&(self.imports + k))
            {
                continue;
            }
            let ty = self.signature(k)?;
            if !matches!(ty.params(), [I32 | I64]) || !ty.results().is_empty() {
                continue;
            }
            let body = &self.bodies[k];
            let mut ops = body.get_operators_reader()?;
            let (mut shape, mut values, mut branch) = (Vec::new(), Vec::new(), false);
            let mut from = body.range().start;
            while !ops.eof() {
                let at = ops.original_position();
                let op = ops.read()?;
                branch |= matches!(op, Op::BrIf { .. } | Op::If { .. });
                if let Some(c) = value(&op) {
                    shape.extend_from_slice(&self.bytes[from..=at]);
                    values.push(c);
                    from = ops.original_position();
                }
            }
            // The branch profile cannot see straight-line functions.
            if branch {
                shape.extend_from_slice(&self.bytes[from..body.range().end]);
                groups
                    .entry((self.functions[k], shape))
                    .or_default()
                    .push(Copy { k, values });
            }
        }
        Ok(groups)
    }

    fn write(
        &self,
        code: &[Cow<[u8]>],
        types: &[Vec<ValType>],
        functions: &[usize],
    ) -> Result<Vec<u8>> {
        let mut out = Vec::with_capacity(self.bytes.len());
        out.extend_from_slice(&self.bytes[..8]);
        for &(id, old) in &self.sections {
            let mut body = Vec::new();
            match id {
                1 | 3 if !functions.is_empty() => {
                    let mut r = BinaryReader::new(old, 0);
                    let count = r.read_var_u32()? as usize;
                    let added = if id == 1 {
                        types.len()
                    } else {
                        functions.len()
                    };
                    leb(&mut body, count + added)?;
                    body.extend_from_slice(&old[r.original_position()..]);
                    if id == 1 {
                        for params in types {
                            body.push(0x60);
                            leb(&mut body, params.len())?;
                            body.extend(params.iter().map(|&t| if t == I32 { 0x7f } else { 0x7e }));
                            body.push(0);
                        }
                    } else {
                        for &ty in functions {
                            leb(&mut body, ty)?;
                        }
                    }
                }
                10 => {
                    body.reserve(old.len());
                    leb(&mut body, code.len())?;
                    for b in code {
                        leb(&mut body, b.len())?;
                        body.extend_from_slice(b);
                    }
                }
                _ => {
                    section(&mut out, id, old)?;
                    continue;
                }
            }
            section(&mut out, id, &body)?;
        }
        Ok(out)
    }
}

struct Copy {
    k: usize,
    values: Vec<Int>,
}

#[derive(Clone, Copy, PartialEq)]
struct Int(ValType, i64);

fn value(op: &Op) -> Option<Int> {
    match *op {
        Op::I32Const { value } => Some(Int(I32, value.into())),
        Op::I64Const { value } => Some(Int(I64, value)),
        _ => None,
    }
}

impl Int {
    fn minus(self, other: Self) -> Self {
        let d = self.1.wrapping_sub(other.1);
        Self(self.0, if self.0 == I32 { d as i32 as i64 } else { d })
    }

    fn size(self) -> usize {
        let bits = 65 - self.1.leading_zeros().max(self.1.leading_ones());
        1 + bits.div_ceil(7) as usize
    }

    fn put(self, out: &mut Vec<u8>) {
        out.push(if self.0 == I32 { 0x41 } else { 0x42 });
        let mut n = self.1;
        while !(-64..64).contains(&n) {
            out.push(n as u8 | 0x80);
            n >>= 7;
        }
        out.push(n as u8 & 0x7f);
    }
}

struct Parameter {
    column: usize,
    bias: Int,
}

struct Plan {
    params: Vec<Parameter>,
    uses: Vec<Option<(usize, Int)>>,
}

impl Plan {
    fn new(group: &[Copy]) -> Option<Self> {
        let first = &group[0].values;
        let mut columns = Vec::<Vec<usize>>::new();
        for (k, &c) in first.iter().enumerate() {
            if group.iter().all(|f| f.values[k] == c) {
                continue;
            }
            // Return addresses in each copy are often a fixed distance apart.
            let same = columns.iter().position(|cols| {
                let j = cols[0];
                let by = c.minus(first[j]);
                c.0 == first[j].0 && group.iter().all(|f| f.values[k].minus(f.values[j]) == by)
            });
            match same {
                Some(i) => columns[i].push(k),
                None if columns.len() == 12 => return None,
                None => columns.push(vec![k]),
            }
        }
        let (mut params, mut uses) = (Vec::new(), vec![None; first.len()]);
        for cols in columns {
            let column = cols[0];
            // Pay for a common address once if it makes the arguments shorter.
            let cost = |bias: Int| {
                let base = first[column].minus(bias);
                let args: usize = group
                    .iter()
                    .map(|f| f.values[column].minus(bias).size())
                    .sum();
                let adds: usize = cols
                    .iter()
                    .map(|&j| first[j].minus(base))
                    .filter(|d| d.1 != 0)
                    .map(|d| d.size() + 1)
                    .sum();
                args + adds
            };
            let c = first[column];
            let zero = Int(c.0, 0);
            let bias = if cost(c) < cost(zero) { c } else { zero };
            for j in cols {
                uses[j] = Some((params.len(), first[j].minus(c.minus(bias))));
            }
            params.push(Parameter { column, bias });
        }
        Some(Self { params, uses })
    }

    fn forward(&self, f: &Copy, target: usize) -> Result<Vec<u8>> {
        let mut out = vec![0, 0x20, 0];
        for p in &self.params {
            f.values[p.column].minus(p.bias).put(&mut out);
        }
        out.push(0x12);
        leb(&mut out, target)?;
        out.push(0x0b);
        Ok(out)
    }

    fn body(&self, m: &Module, k: usize) -> Result<Vec<u8>> {
        let first = &m.bodies[k];
        let mut ops = first.get_operators_reader()?;
        let mut uses = self.uses.iter();
        let mut from = first.range().start;
        let mut out = Vec::new();
        while !ops.eof() {
            let at = ops.original_position();
            let op = ops.read()?;
            match op {
                Op::LocalGet { local_index }
                | Op::LocalSet { local_index }
                | Op::LocalTee { local_index }
                    if local_index > 0 =>
                {
                    out.extend_from_slice(&m.bytes[from..=at]);
                    leb(&mut out, local_index as usize + self.params.len())?;
                }
                Op::I32Const { .. } | Op::I64Const { .. } => {
                    let Some(&(i, by)) = uses.next().context("missing constant")?.as_ref() else {
                        continue;
                    };
                    out.extend_from_slice(&m.bytes[from..at]);
                    out.push(0x20);
                    leb(&mut out, i + 1)?;
                    if by.1 != 0 {
                        by.put(&mut out);
                        out.push(if by.0 == I32 { 0x6a } else { 0x7c });
                    }
                }
                _ => continue,
            }
            from = ops.original_position();
        }
        out.extend_from_slice(&m.bytes[from..first.range().end]);
        Ok(out)
    }
}

// Read the emitted instructions back independently of the grouping and cost decisions.
fn check_copy(before: &Module, after: &Module, k: usize) -> Result<()> {
    let old = &before.bodies[k];
    let wrapper = &after.bodies[k];
    let mut r = wrapper.get_operators_reader()?;
    ensure!(wrapper.get_locals_reader()?.get_count() == 0);
    ensure!(matches!(r.read()?, Op::LocalGet { local_index: 0 }));
    let mut args = Vec::new();
    let target = loop {
        let op = r.read()?;
        if let Op::ReturnCall { function_index } = op {
            break (function_index as usize)
                .checked_sub(before.imports)
                .context("forward to import")?;
        }
        args.push(value(&op).context("expected a constant argument")?);
    };
    ensure!(matches!(r.read()?, Op::End) && r.eof());
    let ty = before.signature(k)?;
    let shared = after.signature(target)?;
    ensure!(ty.params().len() == 1 && ty.results() == shared.results());
    ensure!(
        shared.params().iter().copied().eq(ty
            .params()
            .iter()
            .copied()
            .chain(args.iter().map(|a| a.0)))
    );
    let body = &after.bodies[target];
    if target < before.bodies.len() {
        ensure!(target != k && args.is_empty() && old.as_bytes() == body.as_bytes());
        ensure!(before.bodies[target].as_bytes() == body.as_bytes());
        return Ok(());
    }
    let (mut p, mut q) = (old.get_operators_reader()?, body.get_operators_reader()?);
    ensure!(
        before.bytes[old.range().start..p.original_position()]
            == after.bytes[body.range().start..q.original_position()]
    );
    while !p.eof() {
        let (i, j) = (p.original_position(), q.original_position());
        let (u, v) = (p.read()?, q.read()?);
        match (u, v) {
            (Op::LocalGet { local_index: l }, Op::LocalGet { local_index: m })
            | (Op::LocalSet { local_index: l }, Op::LocalSet { local_index: m })
            | (Op::LocalTee { local_index: l }, Op::LocalTee { local_index: m }) => {
                ensure!(m as usize == if l == 0 { 0 } else { l as usize + args.len() });
            }
            (op, Op::LocalGet { local_index }) if local_index > 0 => {
                let want = value(&op).context("expected original constant")?;
                let &have = args
                    .get(local_index as usize - 1)
                    .context("unknown argument")?;
                ensure!(have.0 == want.0);
                if have != want {
                    let by = value(&q.read()?).context("expected distance")?;
                    ensure!(by.0 == have.0);
                    let sum = match (by.0, q.read()?) {
                        (I32, Op::I32Add) => (have.1 as i32).wrapping_add(by.1 as i32) as i64,
                        (I64, Op::I64Add) => have.1.wrapping_add(by.1),
                        _ => anyhow::bail!("wrong addition"),
                    };
                    ensure!(sum == want.1, "wrong constant");
                }
            }
            (u, v) if value(&u).is_some() => ensure!(value(&u) == value(&v)),
            _ => ensure!(
                before.bytes[i..p.original_position()] == after.bytes[j..q.original_position()]
            ),
        }
    }
    ensure!(q.eof());
    Ok(())
}

fn check(before: &Module, bytes: &[u8]) -> Result<()> {
    let after = Module::parse(bytes)?;
    let untouched = |(id, _): &&(u8, &[u8])| !matches!(id, 1 | 3 | 10);
    ensure!(
        before
            .sections
            .iter()
            .filter(untouched)
            .eq(after.sections.iter().filter(untouched))
    );
    ensure!(
        after.types.starts_with(&before.types) && after.functions.starts_with(&before.functions)
    );
    for (k, (old, new)) in before.bodies.iter().zip(&after.bodies).enumerate() {
        if old.as_bytes() != new.as_bytes() {
            ensure!(!before.hinted.contains(&(before.imports + k)));
            check_copy(before, &after, k).with_context(|| format!("sharing function {k}"))?;
        }
    }
    Ok(())
}

fn leb_size(n: usize) -> usize {
    (usize::BITS - (n | 1).leading_zeros()).div_ceil(7) as usize
}

fn body_size(b: &[u8]) -> usize {
    leb_size(b.len()) + b.len()
}

pub fn cold(bytes: Vec<u8>, map: &str, profile: &str) -> Result<(Vec<u8>, usize, usize)> {
    if profile.trim().is_empty() {
        return Ok((bytes, 0, 0));
    }
    let m = Module::parse(&bytes)?;
    let mut code: Vec<_> = m
        .bodies
        .iter()
        .map(|b| Cow::Borrowed(b.as_bytes()))
        .collect();
    let (mut types, mut functions) = (Vec::new(), Vec::new());
    let mut signatures: BTreeMap<_, _> = m
        .types
        .iter()
        .enumerate()
        .filter(|(_, t)| t.results().is_empty())
        .map(|(i, t)| (t.params().to_vec(), i))
        .collect();
    let (mut copies, mut bodies) = (0, 0);
    for (_, group) in m
        .groups(map, profile)?
        .into_iter()
        .filter(|(_, group)| group.len() > 1)
    {
        let Some(plan) = Plan::new(&group) else {
            continue;
        };
        let first = group[0].k;
        let exact = plan.params.is_empty();
        let target = m.imports + if exact { first } else { code.len() };
        let replace = &group[usize::from(exact)..];
        let forwards = replace
            .iter()
            .map(|f| plan.forward(f, target))
            .collect::<Result<Vec<_>>>()?;
        let old: usize = replace.iter().map(|f| body_size(&code[f.k])).sum();
        let new: usize = forwards.iter().map(|b| body_size(b)).sum();
        if new >= old || (exact && replace.iter().any(|f| code[f.k] != code[first])) {
            continue;
        }
        if !exact {
            let body = plan.body(&m, first)?;
            let mut params = m.signature(first)?.params().to_vec();
            params.extend(plan.params.iter().map(|p| group[0].values[p.column].0));
            let next = m.types.len() + types.len();
            let (ty, extra) = match signatures.get(&params) {
                Some(&ty) => (ty, 0),
                None => (next, params.len() + 3),
            };
            if new + body_size(&body) + extra + leb_size(ty) >= old {
                continue;
            }
            if ty == next {
                signatures.insert(params.clone(), ty);
                types.push(params);
            }
            functions.push(ty);
            code.push(Cow::Owned(body));
        }
        for (f, wrapper) in replace.iter().zip(forwards) {
            code[f.k] = Cow::Owned(wrapper);
        }
        copies += group.len();
        bodies += 1;
    }
    if bodies == 0 {
        return Ok((bytes, 0, 0));
    }
    let out = m.write(&code, &types, &functions)?;
    if out.len() >= bytes.len() {
        return Ok((bytes, 0, 0));
    }
    check(&m, &out)?;
    Ok((out, copies, bodies))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hints;
    use wasmparser::Validator;

    fn map(names: &[&str]) -> String {
        let pad = " ".repeat(27);
        let mut map = format!("{pad}CODE\n");
        for name in names {
            map.push_str(&format!("{pad}        f.c.o:({name})\n"));
        }
        map
    }

    fn sample(width: &str) -> (Vec<u8>, String) {
        let mut text = format!(
            r#"(module
            (import "env" "sink" (func (param i32 i64)))
            (memory (export "mem") {width} 1)
            (table 10 funcref)
            (elem (i32.const 0) func 1 2 3 4 5 6 7 8 9 10)
            (data ({width}.const 0) "data")"#
        );
        let mut names = vec!["f_hint", "f_hot"];
        names.extend(["f_cold"; 8]);
        for i in 0..10i32 {
            let a = (i32::MAX - 5).wrapping_add(i);
            let b = (i64::MAX - 500).wrapping_add(i as i64 * 101);
            text.push_str(&format!(
                r#"(func (export "f{i}") (param {width}) (local i32 i64)
                local.get 0 {width}.eqz if return end
                i32.const {a} local.tee 1 i64.const {b} call 0
                i64.const {} local.set 2
                local.get 0 local.get 2 i64.store
                local.get 0 local.get 1 i32.store offset=8
                i32.const {} i64.const 1234 call 0)"#,
                b.wrapping_add(111),
                a.wrapping_sub(33)
            ));
        }
        names.push("count_branch");
        text.push_str(
            r#"(func (export "count_branch") (param i32 i32) (result i32) local.get 0))"#,
        );
        let wasm = wat::parse_str(text).unwrap();
        let map = map(&names);
        let key = hints::count(&wasm, &map).unwrap().1;
        let hint = key.lines().next().unwrap().split_once('\t').unwrap().1;
        let (wasm, count) = hints::hint(&wasm, &map, &format!("{hint}\t0/200")).unwrap();
        assert_eq!(count, 1);
        (wasm, map)
    }

    #[test]
    fn signed_arguments_and_distances() {
        for n in [
            i64::MIN,
            i32::MIN as i64,
            -8193,
            -8192,
            -65,
            -64,
            -1,
            0,
            63,
            64,
            8191,
            8192,
            i32::MAX as i64,
            i64::MAX,
        ] {
            for ty in [I32, I64] {
                let c = Int(ty, if ty == I32 { n as i32 as i64 } else { n });
                let mut encoded = Vec::new();
                c.put(&mut encoded);
                assert_eq!(encoded.len(), c.size());
                let mut r = BinaryReader::new(&encoded[1..], 0);
                let v = if ty == I32 {
                    i64::from(r.read_var_i32().unwrap())
                } else {
                    r.read_var_i64().unwrap()
                };
                assert!(r.eof() && v == c.1);
            }
        }
    }

    #[test]
    fn keeps_hints_and_hot_bodies_and_checks_the_encoded_module() {
        for width in ["i32", "i64"] {
            let (input, map) = sample(width);
            let (mut out, copies, bodies) = cold(input.clone(), &map, "f_hot stale\t1/2").unwrap();
            assert_eq!((copies, bodies), (8, 1));
            assert!(out.len() < input.len());
            Validator::new().validate_all(&out).unwrap();
            let before = Module::parse(&input).unwrap();
            let after = Module::parse(&out).unwrap();
            assert!(after.hinted.contains(&1));
            for k in [0, 1, 10] {
                assert_eq!(before.bodies[k].as_bytes(), after.bodies[k].as_bytes());
            }
            assert_eq!(after.signature(11).unwrap().params().len(), 3);
            let mut wrapper = after.bodies[2].get_operators_reader().unwrap();
            wrapper.read().unwrap();
            let argument = wrapper.original_position() + 1;
            assert!(matches!(wrapper.read().unwrap(), Op::I32Const { value: 0 }));
            let mut shared = after.bodies[11].get_operators_reader().unwrap();
            let (mut distance, mut local) = (None, None);
            while !shared.eof() {
                let at = shared.original_position() + 1;
                match shared.read().unwrap() {
                    Op::I64Const { .. } if distance.is_none() => distance = Some(at),
                    Op::LocalTee { .. } => local = Some(at),
                    _ => {}
                }
            }
            for at in [argument, distance.unwrap(), local.unwrap()] {
                out[at] ^= 1;
                assert!(check(&before, &out).is_err());
                out[at] ^= 1;
            }
        }
    }

    #[test]
    fn padded_linker_constants_and_existing_type() {
        let f = |n| {
            format!(
                "(func (param i32) local.get 0 if i32.const {n} drop i32.const 0 drop {} end)",
                "nop ".repeat(30)
            )
        };
        let input = wat::parse_str(format!(
            "(module (type (func (param i32 i32))) {} {})",
            f(1),
            f(2)
        ))
        .unwrap();
        let input = hints::rewrite(&input, |b| {
            let mut code = b.as_bytes().to_vec();
            if let Some(i) = code.windows(5).position(|w| w == [0x41, 2, 0x1a, 0x41, 0]) {
                code.splice(i + 4..i + 5, [0x80, 0x80, 0x80, 0x80, 0]);
            }
            Ok(code)
        })
        .unwrap();
        let (out, copies, bodies) = cold(input, &map(&["f_a", "f_b"]), "f_hot a\t0/1").unwrap();
        assert_eq!((copies, bodies), (2, 1));
        Validator::new().validate_all(&out).unwrap();
        assert_eq!(Module::parse(&out).unwrap().functions, [1, 1, 0]);
    }

    #[test]
    fn exact_copies_keep_one_body_and_skip_unobservable_or_unprofitable_groups() {
        let exact = format!(
            "(func (param i32) local.get 0 if {} end)",
            "nop ".repeat(40)
        );
        let straight = format!("(func (param i32) {})", "nop ".repeat(40));
        let small = "(func (param i32) local.get 0 br_if 0)";
        let input = wat::parse_str(format!(
            "(module {exact} {exact} {straight} {straight} {small} {small})"
        ))
        .unwrap();
        let map = map(&["f_a", "f_b", "f_c", "f_d", "f_e", "f_f"]);
        assert_eq!(cold(input.clone(), &map, "").unwrap().0, input);
        assert!(cold(input.clone(), "", "f_hot a\t0/1").is_err());
        let (out, copies, bodies) = cold(input.clone(), &map, "f_hot a\t0/1").unwrap();
        assert_eq!((copies, bodies), (2, 1));
        Validator::new().validate_all(&out).unwrap();
        let before = Module::parse(&input).unwrap();
        let after = Module::parse(&out).unwrap();
        assert_eq!(after.bodies.len(), 6);
        assert_eq!(after.types, before.types);
        for k in [0, 2, 3, 4, 5] {
            assert_eq!(before.bodies[k].as_bytes(), after.bodies[k].as_bytes());
        }
    }
}
