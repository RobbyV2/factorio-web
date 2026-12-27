//! Whether anything outside a linked module can see a result that the WebAssembly specification leaves to the engine:
//! the bits of a NaN, relaxed SIMD, memory that may not grow. `proof/open` proves what the decisions of
//! src/proof/open.rs guarantee for the rows of a module. That `lower` makes the right rows, that `numbers` takes for exact
//! only arithmetic that makes no NaN, and that `seen` applies the decisions as the proof has it, is tested.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Bound,
};

use anyhow::{Context, Result, bail, ensure};
use rayon::prelude::*;
use wasmparser::{
    BinaryReader, Catch, FuncValidator, FunctionBody, ModuleArity, Operator, OperatorsReader,
    Parser, ValidPayload, Validator, ValidatorResources, WasmFeatures,
};

use crate::{
    hints::{leb, rewrite, symbols},
    proof::open::*,
};

// Not among them, and refused: relaxed SIMD, legacy exceptions, typed references.
const FEATURES: WasmFeatures = WasmFeatures::WASM2
    .union(WasmFeatures::EXCEPTIONS)
    .union(WasmFeatures::EXTENDED_CONST)
    .union(WasmFeatures::MEMORY64)
    .union(WasmFeatures::TAIL_CALL)
    .union(WasmFeatures::THREADS);

// One step of a function, as proof/open/Spec.lean defines it. Slots number the locals, then the operand stack.
#[derive(Clone, Copy, Default)]
struct Row {
    kind: u64,
    // the row after it, and where a taken branch or an exception goes (0: nowhere)
    next: u64,
    other: u64,
    // its first operand, from which it drops the stack, what a move copies, where the result goes, its last operand
    base: u64,
    src: u64,
    out: u64,
    last: u64,
    // the claim about an operand that tells one about the result, and that one
    from: u64,
    says: u64,
    // the format of an open result
    into: u64,
}

// A claim, and the slot it is about.
type Fact = (u64, u64);
// A row, a slot that may hold a NaN there whose bits the engine chose, and its format.
type Place = (u64, u64, u64);

impl Row {
    fn new(kind: u64, base: u64) -> Self {
        Self {
            kind,
            base,
            out: base,
            ..Self::default()
        }
    }

    // The places it brings the NaN to, and what is known there.
    fn step(&self, slot: u64, format: u64, facts: &[Fact]) -> Vec<(Place, Vec<Fact>)> {
        let known = [facts, &[(format, slot)]].concat();
        let holds = |&(claim, mark): &Fact| {
            known.iter().any(|a| {
                bears(
                    self.kind, self.base, self.src, self.out, self.last, self.from, self.says, a.0,
                    a.1, claim, mark,
                )
            })
        };
        let result = [ZERO, NONZERO, NAN32, NAN64].map(|claim| (claim, self.out));
        let mut after = [&known[..], &result].concat();
        after.retain(holds);
        after.sort_unstable();
        after.dedup();
        let open = |taken| {
            let bars = |f: &Fact| bars(self.kind, self.base, f.0, f.1, taken);
            !known.iter().any(bars)
        };
        let stays = stays(self.base, self.out, slot);
        let passes = passes(self.kind, self.base, self.src, slot);
        [
            (stays && open(0), (self.next, slot, format)),
            (stays && open(1), (self.other, slot, format)),
            (passes, (self.next, self.out, format)),
        ]
        .into_iter()
        .filter(|(goes, to)| *goes && to.0 != 0)
        .map(|(_, to)| (to, after.clone()))
        .collect()
    }
}

// The row that sees the bits of a NaN `origin` may make, if one does. If none does, the places it reaches are closed: a
// pass over all of them added none and took no fact away, which is what the proof asks for.
fn seen(rows: &[Row], origin: &Row) -> Option<u64> {
    let first = (origin.next, origin.out, origin.into);
    let mut places: BTreeMap<Place, Vec<Fact>> = BTreeMap::from([(first, Vec::new())]);
    loop {
        let (mut closed, mut from) = (true, Bound::Unbounded);
        while let Some((&at, facts)) = places.range((from, Bound::Unbounded)).next() {
            let (row, slot, format) = at;
            let r = &rows[row as usize];
            if reads(r.kind, r.base, r.from, slot, format) {
                return Some(row);
            }
            for (to, after) in r.step(slot, format, facts) {
                if let Some(facts) = places.get_mut(&to) {
                    let before = facts.len();
                    facts.retain(|f| after.contains(f));
                    closed &= facts.len() == before;
                } else {
                    places.insert(to, after);
                    closed = false;
                }
            }
            from = Bound::Excluded(at);
        }
        if closed {
            return None;
        }
    }
}

// The byte of an instruction, or its prefix and number.
fn opcode(bytes: &[u8]) -> Result<u32> {
    Ok(match bytes[0] {
        prefix @ 0xfb..=0xfe => {
            u32::from(prefix) << 12 | BinaryReader::new(&bytes[1..], 0).read_var_u32()?
        }
        byte => byte.into(),
    })
}

// An instruction by its opcode: kind, claim about an operand, claim about the result, format of an open result. What is
// not listed is exact: it may see every bit of its operands.
fn class(code: u32, o: &Operator) -> (u64, u64, u64, u64) {
    let lanes = |bytes: usize| {
        let Operator::I8x16Shuffle { lanes } = o else {
            return false;
        };
        let whole = |lane: &[u8]| lane.iter().zip(lane[0]..).all(|(a, b)| *a == b);
        let mut lanes = lanes.chunks(bytes);
        lanes.all(|lane| whole(lane) && usize::from(lane[0]).is_multiple_of(bytes))
    };
    match code {
        // abs, neg
        0x8b | 0x8c | 0xfd0e0 | 0xfd0e1 => (KEEP, NAN32, NAN32, 0),
        0x99 | 0x9a | 0xfd0ec | 0xfd0ed => (KEEP, NAN64, NAN64, 0),
        // lanes taken, put, spread and moved: the NaN may be in one that is left out
        0xfd011 | 0xfd013 | 0xfd01b | 0xfd01c | 0xfd01f | 0xfd020 => (KEEP, NAN32, NOTHING, 0),
        0xfd012 | 0xfd014 | 0xfd01d | 0xfd01e | 0xfd021 | 0xfd022 => (KEEP, NAN64, NOTHING, 0),
        0xfd00d if lanes(8) => (KEEP, NAN64, NOTHING, 0),
        0xfd00d if lanes(4) => (KEEP, NAN32, NOTHING, 0),
        // arithmetic, rounding, square root, min, max
        0x8d..=0x97 | 0xfd067..=0xfd06a | 0xfd0e3..=0xfd0e9 => (ARITH, NAN32, NAN32, NAN32),
        0x9b..=0xa5 | 0xfd074 | 0xfd075 | 0xfd07a | 0xfd094 | 0xfd0ef..=0xfd0f5 => {
            (ARITH, NAN64, NAN64, NAN64)
        }
        // demote, promote
        0xb6 | 0xfd05e => (ARITH, NAN64, NAN32, NAN32),
        0xbb => (ARITH, NAN32, NAN64, NAN64),
        0xfd05f => (ARITH, NAN32, NOTHING, NAN64),
        // comparisons that a NaN makes false, conversions to an integer that make it 0
        0x5b | 0x5d..=0x60 | 0xa8 | 0xa9 | 0xae | 0xaf => (TEST, NAN32, ZERO, 0),
        0xfc000 | 0xfc001 | 0xfc004 | 0xfc005 => (TEST, NAN32, ZERO, 0),
        0x61 | 0x63..=0x66 | 0xaa | 0xab | 0xb0 | 0xb1 => (TEST, NAN64, ZERO, 0),
        0xfc002 | 0xfc003 | 0xfc006 | 0xfc007 => (TEST, NAN64, ZERO, 0),
        // ne
        0x5c | 0xfd042 => (TEST, NAN32, NONZERO, 0),
        0x62 | 0xfd048 => (TEST, NAN64, NONZERO, 0),
        // the same of vectors, whose other lanes hide it
        0xfd041 | 0xfd043..=0xfd046 | 0xfd0f8 | 0xfd0f9 => (TEST, NAN32, NOTHING, 0),
        0xfd047 | 0xfd049..=0xfd04c | 0xfd0fc | 0xfd0fd => (TEST, NAN64, NOTHING, 0),
        // eqz; and; or, any_true
        0x45 => (EQZ, NOTHING, NOTHING, 0),
        0x71 => (TEST, ZERO, ZERO, 0),
        0x72 | 0xfd053 => (TEST, NONZERO, NONZERO, 0),
        _ => (EXACT, NOTHING, NOTHING, 0),
    }
}

#[derive(Default)]
struct Label {
    // slot of the first value that a branch to it brings, and how many it brings
    height: u64,
    keep: u64,
    // a loop's first row, else 0 and the rows that go on at its end
    head: u64,
    exits: Vec<usize>,
    // the row of an if without an else so far
    arm: Option<usize>,
    // where exceptions go outside it
    handler: u64,
    // whether nothing reaches it
    dead: bool,
}

// A function as rows, numbered from 1.
struct Code {
    rows: Vec<Row>,
    // the file offset of each row's instruction, and of the one at hand
    offsets: Vec<usize>,
    at: usize,
    labels: Vec<Label>,
    // where an exception goes, 0 if out of the function
    handler: u64,
}

impl Code {
    fn here(&self) -> u64 {
        self.rows.len() as u64
    }

    fn row(&mut self, row: Row) -> &mut Row {
        let next = self.here() + 1;
        self.offsets.push(self.at);
        self.rows.push(Row { next, ..row });
        &mut self.rows[next as usize - 1]
    }

    // Copies a slot and drops the stack from `base` on. With src and out where nothing is, it only drops.
    fn copy(&mut self, src: u64, out: u64, base: u64) {
        let row = Row::new(MOVE, base);
        self.row(Row { src, out, ..row });
    }

    // Leads the last row to a label.
    fn lead(&mut self, depth: u32) {
        let row = self.rows.len() - 1;
        let label = self.labels.len() - 1 - depth as usize;
        match self.labels[label].head {
            0 => self.labels[label].exits.push(row),
            head => self.rows[row].next = head,
        }
    }

    // Brings the values of a branch from a stack of height h to a label.
    fn jump(&mut self, h: u64, depth: u32) {
        let label = &self.labels[self.labels.len() - 1 - depth as usize];
        let (height, keep) = (label.height, label.keep);
        for i in 0..keep {
            self.copy(h - keep + i, height + i, h);
        }
        self.copy(h, h, height + keep);
        self.lead(depth);
    }

    // A row that does so or goes on.
    fn detour(&mut self, row: Row, depth: u32) {
        let k = self.rows.len();
        self.row(row).other = k as u64 + 1;
        self.jump(row.base, depth);
        self.rows[k].next = self.here();
    }

    // Where the exceptions of a block that starts at height h go: a row per clause, which takes it or hands it on.
    fn catches(&mut self, h: u64, clauses: &[Catch]) {
        let around = self.rows.len();
        self.copy(h, h, h);
        let first = self.here();
        self.copy(h, h, h);
        for clause in clauses {
            let (Catch::One { label, .. }
            | Catch::OneRef { label, .. }
            | Catch::All { label }
            | Catch::AllRef { label }) = *clause;
            let height = self.labels[self.labels.len() - 1 - label as usize].height;
            let k = self.rows.len();
            self.row(Row::new(EXACT, h));
            self.copy(h, h, height);
            // the values it carries
            self.row(Row::new(EXACT, height));
            self.lead(label);
            self.rows[k].other = self.here();
        }
        self.row(Row::new(EXACT, h)).next = self.handler;
        self.handler = first;
        self.rows[around].next = self.here();
    }
}

// A trap cannot transfer control to a Wasm exception handler.
fn nonthrowing_leaf(body: &FunctionBody) -> Result<bool> {
    use Operator::*;
    for op in body.get_operators_reader()? {
        match op? {
            Throw { .. }
            | ThrowRef
            | Rethrow { .. }
            | Call { .. }
            | CallIndirect { .. }
            | CallRef { .. }
            | ReturnCall { .. }
            | ReturnCallIndirect { .. }
            | ReturnCallRef { .. } => return Ok(false),
            _ => {}
        }
    }
    Ok(true)
}

fn lower(
    v: &mut FuncValidator<ValidatorResources>,
    body: &FunctionBody,
    bytes: &[u8],
    leaves: &BTreeSet<u32>,
) -> Result<Code> {
    use Operator::*;
    let mut reader = body.get_binary_reader();
    v.read_locals(&mut reader)?;
    let locals = u64::from(v.len_locals());
    let (results, _) = Return.operator_arity(v).context("no results")?;
    let mut c = Code {
        rows: vec![Row::default()],
        offsets: vec![0],
        at: 0,
        labels: vec![Label {
            height: locals,
            keep: results.into(),
            ..Label::default()
        }],
        handler: 0,
    };
    for o in OperatorsReader::new(reader).into_iter_with_offsets() {
        let (o, at) = o?;
        let label = c.labels.last().context("code after the end")?;
        let dead = label.dead || v.get_control_frame(0).is_none_or(|f| f.unreachable);
        let (takes, _) = o.operator_arity(v).with_context(|| format!("{o:?}"))?;
        let h = locals + u64::from(v.operand_stack_height());
        let base = h.saturating_sub(takes.into());
        v.op(at, &o)?;
        c.at = at;
        match &o {
            Block { blockty: ty } | Loop { blockty: ty } | If { blockty: ty } => {
                let (params, results) = v.block_type_arity(*ty).context("no type")?;
                let head = matches!(o, Loop { .. });
                let arm = matches!(o, If { .. }) && !dead;
                c.labels.push(Label {
                    height: base,
                    keep: if head { params } else { results }.into(),
                    head: if head { c.here() } else { 0 },
                    exits: Vec::new(),
                    arm: arm.then_some(c.rows.len()),
                    handler: c.handler,
                    dead,
                });
                if arm {
                    let then = c.here() + 1;
                    c.row(Row::new(BRANCH, h - 1)).other = then;
                }
            }
            TryTable { try_table } => {
                let (_, results) = v.block_type_arity(try_table.ty).context("no type")?;
                let label = Label {
                    height: base,
                    keep: results.into(),
                    handler: c.handler,
                    dead,
                    ..Label::default()
                };
                if !dead {
                    c.catches(base, &try_table.catches);
                }
                c.labels.push(label);
            }
            Else => {
                if !dead {
                    c.jump(h, 0);
                }
                let here = c.here();
                if let Some(arm) = c.labels.last_mut().and_then(|l| l.arm.take()) {
                    c.rows[arm].next = here;
                }
            }
            End => {
                let label = c.labels.pop().context("no block")?;
                let here = c.here();
                for row in label.exits.into_iter().chain(label.arm) {
                    c.rows[row].next = here;
                }
                c.handler = label.handler;
                if c.labels.is_empty() {
                    c.row(Row::new(EXACT, label.height)).next = 0;
                }
            }
            _ if dead => {}
            Nop | I32ReinterpretF32 | I64ReinterpretF64 | F32ReinterpretI32 | F64ReinterpretI64 => {
            }
            Br { relative_depth } => c.jump(h, *relative_depth),
            BrIf { relative_depth } => c.detour(Row::new(BRANCH, h - 1), *relative_depth),
            BrTable { targets } => {
                let mut depths = targets.targets().collect::<Result<BTreeSet<_>, _>>()?;
                depths.insert(targets.default());
                for depth in depths {
                    c.detour(Row::new(EXACT, h - 1), depth);
                }
                // one of them is taken
                c.row(Row::new(EXACT, h)).next = 0;
            }
            Return | Unreachable | ReturnCall { .. } | ReturnCallIndirect { .. } => {
                c.row(Row::new(EXACT, base)).next = 0;
            }
            Throw { .. } | ThrowRef => c.row(Row::new(EXACT, base)).next = c.handler,
            Call { function_index } if c.handler != 0 && leaves.contains(function_index) => {
                c.row(Row::new(EXACT, base));
            }
            Call { .. } | CallIndirect { .. } => c.row(Row::new(EXACT, base)).other = c.handler,
            LocalGet { local_index } => c.copy((*local_index).into(), h, h + 1),
            LocalSet { local_index } => c.copy(base, (*local_index).into(), base),
            LocalTee { local_index } => c.copy(base, (*local_index).into(), h),
            Drop => c.copy(h, h, base),
            Select | TypedSelect { .. } => {
                let second = c.here() + 2;
                c.row(Row::new(BRANCH, h - 1)).other = second;
                c.copy(h - 2, h - 3, h - 2);
                c.copy(h, h, h - 2);
            }
            MemoryGrow { .. } | TableGrow { .. } => bail!("memory that may not grow"),
            _ => {
                let mut last = h.saturating_sub(1);
                // a shuffle does not read an operand it takes no lane of
                if let I8x16Shuffle { lanes } = &o {
                    let first = lanes.iter().filter(|lane| **lane < 16).count();
                    match first {
                        0 => c.copy(base + 1, base, base + 1),
                        16 => c.copy(h, h, base + 1),
                        _ => {}
                    }
                    if first % 16 == 0 {
                        last = base;
                    }
                }
                let (kind, from, says, into) = class(opcode(&bytes[at..])?, &o);
                c.row(Row {
                    last,
                    from,
                    says,
                    into,
                    ..Row::new(kind, base)
                });
            }
        }
    }
    ensure!(c.labels.is_empty(), "code without an end");
    numbers(&mut c, bytes)?;
    Ok(c)
}

// What is known of a value whatever the engine: its bits, those of a scalar repeated, or that no lane of a format is NaN.
#[derive(Clone, Copy, PartialEq)]
enum Known {
    Bits(u128),
    Number(u64),
}

impl Known {
    fn lanes(self, format: u64, ok: fn(u128, u128) -> bool) -> bool {
        let Known::Bits(bits) = self else {
            return false;
        };
        let (width, infinity) = match format {
            NAN32 => (32, 0xff << 23),
            _ => (64, 0x7ff << 52),
        };
        (0..128 / width).all(|i| ok(bits >> (i * width) & ((1 << (width - 1)) - 1), infinity))
    }

    fn number(self, format: u64) -> bool {
        self == Known::Number(format) || self.lanes(format, |x, infinity| x <= infinity)
    }

    // neither zero nor infinite
    fn factor(self, format: u64) -> bool {
        self.lanes(format, |x, infinity| x != 0 && x < infinity)
    }

    fn both(self, other: Known) -> Option<Known> {
        let number = |f: &u64| self.number(*f) && other.number(*f);
        let number = || [NAN64, NAN32].into_iter().find(number).map(Known::Number);
        (self == other).then_some(self).or_else(number)
    }
}

// Whether arithmetic makes a number of such operands. A number and a factor add, subtract, multiply and divide to one;
// rounding, conversion, min and max keep it.
fn certain(code: u32, format: u64, x: &[Option<Known>]) -> bool {
    let number = |i: usize| x[i].is_some_and(|x| x.number(format));
    let factor = |i: usize| x[i].is_some_and(|x| x.factor(format));
    match code {
        0x91 | 0x9f | 0xfd0e3 | 0xfd0ef => false,
        0x92..=0x95 | 0xa0..=0xa3 | 0xfd0e4..=0xfd0e7 | 0xfd0f0..=0xfd0f3 => {
            number(0) && factor(1) || factor(0) && number(1)
        }
        _ => (0..x.len()).all(number),
    }
}

// Makes the arithmetic exact that cannot make a NaN. The rows stand in the order of the code, so one pass meets all ways
// to a row but those from below, to loops and handlers, where nothing is known.
fn numbers(c: &mut Code, bytes: &[u8]) -> Result<()> {
    let mut below = BTreeSet::new();
    for (k, r) in (0..).zip(&c.rows) {
        below.extend([r.next, r.other].into_iter().filter(|to| *to <= k));
    }
    let mut arriving = BTreeMap::from([(1, BTreeMap::new())]);
    for (k, (r, &at)) in (0..).zip(c.rows.iter_mut().zip(&c.offsets)).skip(1) {
        let mut slots: BTreeMap<u64, Known> = match arriving.remove(&k) {
            _ if below.contains(&k) => BTreeMap::new(),
            Some(slots) => slots,
            None => continue,
        };
        let operands = || (r.base..=r.last).map(|s| slots.get(&s).copied());
        let known = match r.kind {
            MOVE => slots.get(&r.src).copied(),
            KEEP => operands()
                .all(|x| x.is_some_and(|x| x.number(r.from)))
                .then_some(Known::Number(r.from)),
            ARITH
                if certain(
                    opcode(&bytes[at..])?,
                    r.from,
                    &operands().collect::<Vec<_>>(),
                ) =>
            {
                r.kind = EXACT;
                Some(Known::Number(r.into))
            }
            EXACT => match OperatorsReader::new(BinaryReader::new(&bytes[at..], at)).read()? {
                Operator::F32Const { value } => Some(Known::Bits(
                    u128::from(value.bits()) * (u128::MAX / 0xffff_ffff),
                )),
                Operator::F64Const { value } => {
                    Some(Known::Bits(u128::from(value.bits()) * (1 << 64 | 1)))
                }
                Operator::V128Const { value } => Some(Known::Bits(value.i128() as u128)),
                _ => match opcode(&bytes[at..])? {
                    0xb2..=0xb5 | 0xfd0fa | 0xfd0fb => Some(Known::Number(NAN32)),
                    0xb7..=0xba | 0xfd0fe | 0xfd0ff => Some(Known::Number(NAN64)),
                    _ => None,
                },
            },
            _ => None,
        };
        slots.split_off(&r.base);
        slots.remove(&r.out);
        slots.extend(known.map(|known| (r.out, known)));
        let mut arrive = |to, slots: BTreeMap<u64, Known>| {
            let met = match arriving.remove(&to) {
                None => slots,
                Some(others) => {
                    let both = |(s, x): (u64, Known)| Some((s, x.both(*others.get(&s)?)?));
                    slots.into_iter().filter_map(both).collect()
                }
            };
            arriving.insert(to, met);
        };
        if r.other > k {
            arrive(r.other, slots.clone());
        }
        if r.next > k {
            arrive(r.next, slots);
        }
    }
    Ok(())
}

/// A result that may be a NaN with bits of the engine's choice.
pub struct Open {
    pub function: String,
    /// whether that is translated code, where every NaN is the one Arm makes
    pub translated: bool,
    /// the file offset of its instruction, and of the one that sees the bits, if one does
    pub at: usize,
    pub seen: Option<usize>,
    format: u64,
    // of its function
    locals: usize,
}

/// The open results of a module with the given linker map.
pub fn check(bytes: &[u8], map: &str) -> Result<Vec<Open>> {
    let mut validator = Validator::new_with_features(FEATURES);
    let mut bodies = Vec::new();
    let mut leaves = BTreeSet::new();
    for payload in Parser::new(0).parse_all(bytes) {
        if let ValidPayload::Func(function, body) = validator.payload(&payload?)? {
            if nonthrowing_leaf(&body)? {
                leaves.insert(function.index);
            }
            bodies.push((function, body));
        }
    }
    let names = symbols(map);
    ensure!(names.len() == bodies.len(), "the map is of another module");
    let open: Result<Vec<Vec<Open>>> = bodies
        .into_par_iter()
        .zip(names)
        .map(|((function, body), (file, name))| {
            let mut v = function.into_validator(Default::default());
            let code = lower(&mut v, &body, bytes, &leaves).with_context(|| name.to_owned())?;
            let made = code.rows.iter().zip(&code.offsets);
            let made = made.filter(|(row, _)| row.kind == ARITH);
            let open = made.map(|(row, &at)| Open {
                function: name.to_owned(),
                translated: file.ends_with(".c.o"),
                at,
                seen: seen(&code.rows, row).map(|k| code.offsets[k as usize]),
                format: row.into,
                locals: v.len_locals() as usize,
            });
            Ok(open.collect())
        })
        .collect();
    Ok(open?.into_iter().flatten().collect())
}

// Code that replaces the NaN on top of the stack, or those in the lanes of a vector, by one: x == x ? x : NaN.
fn one_nan(out: &mut Vec<u8>, open: &Open, vector: bool) -> Result<()> {
    // f32 or f64: the constant, eq, the lanes, and to take, spread and put one
    let (local, nan, eq, lanes, [take, spread, put]): (_, &[u8], _, _, _) = match open.format {
        NAN32 => (0, &[0x43, 0, 0, 0xc0, 0x7f], 0x5b, 4, [0x1f, 0x13, 0x20]),
        _ => (
            1,
            &[0x44, 0, 0, 0, 0, 0, 0, 0xf8, 0x7f],
            0x61,
            2,
            [0x21, 0x14, 0x22],
        ),
    };
    let access = |op: u8, local: usize| {
        let mut code = vec![op];
        leb(&mut code, open.locals + local).map(|()| code)
    };
    let get = access(0x20, local)?;
    let one = [&access(0x22, local)?, nan, &get, &get, &[eq, 0x1b]].concat();
    if !vector {
        out.extend(one);
        return Ok(());
    }
    let whole = access(0x20, 2)?;
    out.extend(access(0x21, 2)?);
    for lane in 0..lanes {
        out.extend([&whole, &[0xfd, take, lane][..], &one].concat());
        out.extend(match lane {
            0 => vec![0xfd, spread],
            _ => vec![0xfd, put, lane],
        });
    }
    Ok(())
}

/// Gives the open results listed one fixed NaN each.
pub fn fix(bytes: &[u8], open: &[&Open]) -> Result<Vec<u8>> {
    let open: BTreeMap<usize, &Open> = open.iter().map(|o| (o.at, *o)).collect();
    rewrite(bytes, |body| {
        let range = body.range();
        if open.range(range.clone()).next().is_none() {
            return Ok(bytes[range].to_vec());
        }
        // three more locals: an f32, an f64 and a v128
        let locals = body.get_locals_reader()?;
        let ops = body.get_operators_reader()?;
        let (mut out, mut from) = (Vec::new(), ops.original_position());
        leb(&mut out, locals.get_count() as usize + 3)?;
        out.extend_from_slice(&bytes[locals.original_position()..from]);
        out.extend([1, 0x7d, 1, 0x7c, 1, 0x7b]);
        let mut before = None;
        for o in ops.into_iter_with_offsets() {
            let (_, at) = o?;
            if let Some(open) = before {
                out.extend_from_slice(&bytes[from..at]);
                one_nan(&mut out, open, opcode(&bytes[open.at..])? >= 0xfd000)?;
                from = at;
            }
            before = open.get(&at).copied();
        }
        out.extend_from_slice(&bytes[from..range.end]);
        Ok(out)
    })
}

/// Fixes the open results of a linked module that anything sees, and returns how many. In translated code there are
/// none: every one there is guarded or unseen, or the translator is wrong.
pub fn settle(bytes: &[u8], map: &str) -> Result<(Vec<u8>, usize)> {
    let (mut bytes, mut fixed) = (bytes.to_vec(), 0);
    loop {
        let open = check(&bytes, map)?;
        let seen: Vec<_> = open.iter().filter(|o| o.seen.is_some()).collect();
        let wrong = seen.iter().filter(|o| o.translated);
        let wrong = wrong.map(|o| format!("{} at {:x}", o.function, o.at));
        let wrong = wrong.collect::<Vec<_>>().join(", ");
        ensure!(
            wrong.is_empty(),
            "translated code shows a NaN of the engine: {wrong}"
        );
        if seen.is_empty() {
            return Ok((bytes, fixed));
        }
        // a test of a value that is fixed no longer speaks for those it was made of
        fixed += seen.len();
        bytes = fix(&bytes, &seen)?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // One function in the text format. SUM is an open result, KEEP stores $r, NAN tests $r and SOME anything else.
    fn module(body: &str, file: &str) -> (Vec<u8>, String) {
        let mut body = body.to_owned();
        for (name, text) in [
            ("ONE", "(then (local.set $r (f64.const 1)))"),
            ("KEEPV", "(v128.store (i32.const 0) (local.get $v))"),
            ("KEEP", "(f64.store (i32.const 0) (local.get $r))"),
            ("SUM", "(f64.add (local.get $a) (local.get $b))"),
            ("NAN", "(f64.ne (local.get $r) (local.get $r))"),
            ("SOME", "(i32.load (i32.const 0))"),
            ("INT", "(f64.convert_i32_s (i32.load (i32.const 0)))"),
            (
                "TWICE",
                "(local.set $r (f64.mul (local.get $r) (f64.const 2))) (f64.store (i32.const 0) (local.get $r))",
            ),
            ("ZEROV", "(then (local.set $v (v128.const i64x2 0 0)))"),
        ] {
            body = body.replace(name, text);
        }
        let text = format!(
            "(module (memory 1) (table 1 funcref) (tag $t (param f64)) (tag $u) (global $g (mut f64) (f64.const 0))
             (func $may_throw (throw $u)) (func $f (param $i i32) (param $a f64) (param $b f64) (result f64)
             (local $j i32) (local $r f64) (local $s f64) (local $x f32) (local $v v128) (local $w v128) {body} (f64.const 0)))"
        );
        let pad = " ".repeat(27);
        let map = format!("{pad}CODE\n{pad}        {file}:(may_throw)\n{pad}        {file}:(f)\n");
        let bytes = wat::parse_str(&text);
        (bytes.unwrap_or_else(|e| panic!("{e}")), map)
    }

    fn assert_seen(seen: bool, body: &str) {
        let (bytes, map) = module(body, "a.o");
        let open = check(&bytes, &map).unwrap();
        assert!(!open.is_empty(), "{body}");
        assert_eq!(open.iter().any(|o| o.seen.is_some()), seen, "{body}");
    }

    #[test]
    fn what_a_test_keeps_from_sight_is_unseen() {
        for body in [
            // the test may lead to the replacement or past it
            "(local.set $r SUM) (if NAN ONE) KEEP",
            "(local.set $r SUM) (block (br_if 0 (i32.eqz NAN)) (local.set $r (f64.const 1))) KEEP",
            "(local.set $r SUM) (local.set $r (select (local.get $r) (f64.const 1) (f64.le (local.get $r) (local.get $r)))) KEEP",
            // and be one of a copy, of what was made of it, kept in a local, or one of several
            "(local.set $s (local.tee $r SUM)) (if (f64.ne (local.get $s) (local.get $s)) ONE) KEEP",
            "(local.set $r SUM) (if (f64.ne (local.tee $s (f64.neg (local.get $r))) (local.get $s)) ONE) KEEP",
            "(local.set $r SUM) (if (f64.ne (local.tee $s (f64.sqrt (local.get $r))) (local.get $s)) ONE) KEEP",
            "(local.set $r SUM) (local.set $i NAN) (if SOME (then KEEPV)) (if (local.get $i) ONE) KEEP",
            "(local.set $r SUM) (if (i32.or SOME NAN) ONE) KEEP",
            "(local.set $r SUM) (if (i32.eqz (i32.and (i32.eqz NAN) SOME)) ONE) KEEP",
            "(local.set $v (f64x2.add (local.get $v) (local.get $v))) (if (v128.any_true (f64x2.ne (local.get $v) (local.get $v))) ZEROV) KEEPV",
            // nothing reads it, or only what takes every NaN alike
            "(drop SUM)",
            "(i32.store (i32.const 0) (f64.lt SUM (f64.const 1)))",
            "(i32.store (i32.const 0) (i32.trunc_sat_f64_s SUM))",
            "(v128.store (i32.const 0) (f64x2.gt (f64x2.splat SUM) (local.get $v)))",
            "(v128.store (i32.const 0) (i8x16.shuffle 16 17 18 19 20 21 22 23 16 17 18 19 20 21 22 23 (f64x2.splat SUM) (local.get $v)))",
            "(v128.store (i32.const 0) (i8x16.shuffle 0 1 2 3 4 5 6 7 0 1 2 3 4 5 6 7 (local.get $v) (f64x2.splat SUM)))",
            // it is gone before the store
            "(block (local.set $r SUM) (br 0)) (local.set $r (f64.const 0)) KEEP",
            "(block (try_table (catch $u 0) (call $may_throw) (local.set $r SUM) (local.set $r (f64.const 0)))) KEEP",
        ] {
            assert_seen(false, body);
        }
    }

    #[test]
    fn every_way_out_is_seen() {
        for body in [
            "(i64.store (i32.const 0) (i64.reinterpret_f64 (f64.neg SUM)))",
            "(global.set $g SUM)",
            "(return SUM)",
            "(throw $t SUM)",
            "(drop (i32.load8_u (i32.wrap_i64 (i64.reinterpret_f64 SUM))))",
            "(v128.store (i32.const 0) (f64x2.replace_lane 1 (local.get $v) SUM))",
            "(f64.store (i32.const 0) (f64x2.extract_lane 0 (f64x2.splat SUM)))",
            "(v128.store (i32.const 0) (i8x16.shuffle 0 1 2 3 4 5 6 7 16 17 18 19 20 21 22 23 (f64x2.splat SUM) (local.get $v)))",
            // lanes of 32 bits show the bits of one of 64
            "(v128.store (i32.const 0) (f32x4.eq (f64x2.splat SUM) (local.get $v)))",
            // the test is of another value, turned round, or not the only condition
            "(local.set $r SUM) (if (f64.ne (local.get $a) (local.get $a)) ONE) KEEP",
            "(local.set $s (local.tee $r SUM)) (local.set $s (local.get $a)) (if (f64.ne (local.get $s) (local.get $s)) ONE) KEEP",
            "(local.set $r (f64.copysign (f64.const 1) SUM)) (if NAN ONE) KEEP",
            "(local.set $r SUM) (local.set $i NAN) (if (i32.eqz (local.get $i)) ONE) KEEP",
            "(local.set $r SUM) (local.set $i NAN) (if SOME ONE) KEEP",
            "(local.set $r SUM) (if (i32.and SOME NAN) ONE) KEEP",
            "(local.set $r SUM) (if (i32.eqz (i32.and SOME NAN)) ONE) KEEP",
            "(local.set $r SUM) (if (i32.eqz (i32.or (i32.eqz NAN) SOME)) ONE) KEEP",
            "(local.set $r SUM) (if (i32.xor SOME NAN) ONE) KEEP",
            "(local.set $r SUM) (local.set $r (select (f64.const 1) (local.get $r) (f64.eq (local.get $r) (local.get $r)))) KEEP",
            // or misses a lane
            "(local.set $v (f64x2.add (local.get $v) (local.get $v))) (if (v128.any_true (f64x2.eq (local.get $v) (local.get $v))) ZEROV) KEEPV",
            "(local.set $v (f32x4.add (local.get $v) (local.get $v))) (if (v128.any_true (f32x4.eq (local.get $v) (local.get $v))) ZEROV) KEEPV",
            "(local.set $v (f64x2.add (local.get $v) (local.get $v))) (if (i32x4.all_true (f64x2.ne (local.get $v) (local.get $v))) ZEROV) KEEPV",
            "(local.set $v (f64x2.add (local.get $v) (local.get $v))) (if (f64.ne (local.tee $r (f64x2.extract_lane 0 (local.get $v))) (local.get $r)) ZEROV) KEEPV",
            "(local.set $v (f32x4.add (local.get $v) (local.get $v)))
             (if (v128.any_true (f64x2.ne (local.tee $w (f64x2.promote_low_f32x4 (local.get $v))) (local.get $w))) ZEROV) KEEPV",
            "(local.set $v (i8x16.shuffle 0 1 2 3 4 5 6 8 8 9 10 11 12 13 14 15 (f64x2.splat SUM) (local.get $w)))
             (if (v128.any_true (f64x2.ne (local.get $v) (local.get $v))) ZEROV) KEEPV",
            // what it says is known on one way only, or in the first turns of a loop
            "(local.set $r SUM) (local.set $i NAN) (block (br_if 0 SOME) (local.set $i (i32.const 0))) (if (local.get $i) ONE) KEEP",
            "(local.set $r SUM) (local.set $i NAN) (local.set $j NAN) (loop (if SOME (then (if (local.get $j) ONE) KEEP)
             (else (local.set $j (local.get $i)) (local.set $i (i32.const 0)) (br 1))))",
            // there is a way around the replacement
            "(local.set $r SUM) (block (block (br_table 0 1 SOME)) (local.set $r (f64.const 1))) KEEP",
            "(block (try_table (catch $u 0) (local.set $r SUM) (call $may_throw) (local.set $r (f64.const 0)))) KEEP",
            "(block (try_table (catch $u 0) (local.set $r SUM) (throw $u))) KEEP",
            "(block (try_table (catch_all 0) (try_table (local.set $r SUM) (call $may_throw)) (local.set $r (f64.const 0)))) KEEP",
            "(loop KEEP (local.set $r SUM) (br_if 0 SOME))",
            "(local.set $r (block (result f64) (i32.const 0) SUM (br 0))) KEEP",
            "(local.set $r (if (result f64) SOME (then SUM) (else (f64.const 0)))) KEEP",
        ] {
            assert_seen(true, body);
        }
    }

    #[test]
    fn only_direct_nonthrowing_leaves_skip_the_handler() -> Result<()> {
        let pad = " ".repeat(27);
        let map = format!("{pad}CODE\n{pad}        a.c.o:(helper)\n{pad}        a.c.o:(f)\n");
        for (helper, call, observed) in [
            ("nop", "call $helper", false),
            ("throw $tag", "call $helper", true),
            ("call $import", "call $helper", true),
            ("return_call $import", "call $helper", true),
            ("nop", "call $import", true),
            ("nop", "i32.const 0 call_indirect (type $void)", true),
            ("(param v128)", "local.get $v call $helper", true),
        ] {
            let bytes = wat::parse_str(format!(
                "(module (type $void (func)) (import \"env\" \"f\" (func $import))
                   (memory 1) (table 1 funcref) (tag $tag) (func $helper {helper})
                   (func (param $v v128)
                     (block (try_table (catch_all 0)
                       local.get $v local.get $v f64x2.add local.set $v
                       local.get $v local.get $v f64x2.ne v128.any_true
                       if {call} v128.const i64x2 0 0 local.set $v end))
                     i32.const 0 local.get $v v128.store))"
            ))?;
            let open = check(&bytes, &map)?;
            assert_eq!(open.len(), 1);
            assert_eq!(open[0].seen.is_some(), observed, "{helper}: {call}");
        }
        Ok(())
    }

    #[test]
    fn arithmetic_of_every_width_is_open() {
        let mut bodies = vec![
            "(f32.store (i32.const 0) (f32.demote_f64 (local.get $a)))".to_owned(),
            "(f64.store (i32.const 0) (f64.promote_f32 (local.get $x)))".to_owned(),
            "(v128.store (i32.const 0) (f32x4.demote_f64x2_zero (local.get $v)))".to_owned(),
            "(v128.store (i32.const 0) (f64x2.promote_low_f32x4 (local.get $v)))".to_owned(),
        ];
        for (ty, store, x) in [
            ("f32", "f32", "(local.get $x)"),
            ("f64", "f64", "(local.get $a)"),
            ("f32x4", "v128", "(local.get $v)"),
            ("f64x2", "v128", "(local.get $v)"),
        ] {
            for op in ["ceil", "floor", "trunc", "nearest", "sqrt"] {
                bodies.push(format!("({store}.store (i32.const 0) ({ty}.{op} {x}))"));
            }
            for op in ["add", "sub", "mul", "div", "min", "max"] {
                bodies.push(format!("({store}.store (i32.const 0) ({ty}.{op} {x} {x}))"));
            }
        }
        for body in &bodies {
            assert_seen(true, body);
        }
        // in a library all of them are given one NaN
        let (bytes, map) = module(&bodies.concat(), "a.o");
        let (bytes, settled) = settle(&bytes, &map).unwrap();
        assert_eq!(settled, bodies.len());
        assert_eq!(settle(&bytes, &map).unwrap().1, 0);
        // the test of $s speaks for $r until the stored $s is fixed
        let body =
            "(local.set $s (f64.sqrt (local.tee $r SUM))) (f64.store (i32.const 0) (local.get $s))
                    (if (f64.ne (local.get $s) (local.get $s)) ONE) KEEP";
        let (bytes, map) = module(body, "a.o");
        assert_eq!(settle(&bytes, &map).unwrap().1, 2);
        // translated code guards its own
        let (bytes, map) = module(&bodies[0], "f0.c.o");
        assert!(
            settle(&bytes, &map)
                .unwrap_err()
                .to_string()
                .contains("f at")
        );
    }

    #[test]
    fn arithmetic_that_makes_a_number_is_not_open() {
        for (open, body) in [
            (0, "(local.set $r (f64.div INT (f64.const 256))) KEEP"),
            (0, "(local.set $r (f64.sub (f64.const 0.5) (f64.abs (f64.add INT (f64.const -0.5))))) KEEP"),
            (0, "(local.set $r (f64.promote_f32 (f32.mul (f32.convert_i32_u SOME) (f32.const 0x1p-32)))) TWICE"),
            (0, "(local.set $r INT) (if SOME (then (local.set $r (f64.const 3)))) TWICE"),
            (0, "(local.set $r (select INT (f64.const 3) SOME)) TWICE"),
            (0, "(local.set $v (f64x2.mul (f64x2.replace_lane 1 (f64x2.splat INT) INT) (v128.const f64x2 2 2))) KEEPV"),
            (0, "(local.set $v (f32x4.mul (f32x4.convert_i32x4_s (local.get $v)) (v128.const f32x4 1 2 3 4))) KEEPV"),
            (0, "(local.set $v (f64x2.mul (i8x16.shuffle 0 1 2 3 4 5 6 7 0 1 2 3 4 5 6 7 (f64x2.splat INT) (local.get $v))
                 (v128.const f64x2 2 2))) KEEPV"),
            // no factor: zero, infinite, one lane zero or not a constant; or a NaN
            (1, "(local.set $r (f64.mul INT (f64.const 0))) KEEP"),
            (1, "(local.set $r (f64.mul INT (f64.const -0))) KEEP"),
            (1, "(local.set $r (f64.sub INT (f64.const inf))) KEEP"),
            (1, "(local.set $r (f64.add INT (f64.const nan))) KEEP"),
            (1, "(local.set $r (f64.mul (f64.const nan) (f64.const 2))) KEEP"),
            (1, "(local.set $v (f64x2.mul (f64x2.splat INT) (v128.const f64x2 2 0))) KEEPV"),
            (1, "(local.set $r (f64.mul INT INT)) KEEP"),
            (1, "(local.set $r (f64.sqrt INT)) KEEP"),
            // numbers, but both may be infinite
            (1, "(local.set $r (f64.sub (f64.mul INT (f64.const 1e300)) (f64.mul INT (f64.const 1e300)))) KEEP"),
            // a number in lanes of 64 bits need not be one in those of 32, nor in a lane put since
            (1, "(local.set $v (f32x4.mul (f64x2.splat INT) (v128.const f32x4 1 2 3 4))) KEEPV"),
            (1, "(local.set $v (f64x2.mul (f64x2.replace_lane 1 (f64x2.splat INT) (local.get $a)) (v128.const f64x2 2 2))) KEEPV"),
            // not on every way
            (1, "(local.set $r (local.get $a)) (if SOME (then (local.set $r INT))) TWICE"),
            (1, "(local.set $r (local.get $a)) (if SOME (then (local.set $r INT)) (else TWICE))"),
            (1, "(local.set $r (select INT (local.get $a) SOME)) TWICE"),
            (1, "(local.set $r INT) (local.set $r (local.get $a)) TWICE"),
            (1, "(local.set $r (local.get $a)) (block (br_if 0 SOME) (local.set $r INT) (br_if 0 SOME) (local.set $r INT)) TWICE"),
            (1, "(local.set $r INT) (loop (local.set $s (f64.mul (local.get $r) (f64.const 2))) (f64.store (i32.const 0) (local.get $s))
                 (local.set $r (local.get $a)) (br_if 0 SOME))"),
            (1, "(local.set $r INT) (block (try_table (catch $u 0) (local.set $r (local.get $a)) (call $may_throw) (local.set $r INT))) TWICE"),
        ] {
            let (bytes, map) = module(body, "a.o");
            assert_eq!(check(&bytes, &map).unwrap().len(), open, "{body}");
        }
    }

    #[test]
    fn what_may_differ_in_more_than_a_nan_is_refused() {
        for body in [
            "(drop (memory.grow (i32.const 1)))",
            "(drop (table.grow (ref.null func) (i32.const 1)))",
            "(drop (f64x2.relaxed_madd (local.get $v) (local.get $v) (local.get $v)))",
        ] {
            let (bytes, map) = module(body, "a.o");
            assert!(check(&bytes, &map).is_err(), "{body}");
        }
    }
}
