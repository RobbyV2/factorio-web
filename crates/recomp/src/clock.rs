// Register effects of the clock in the actual Wasm runtime archive.
use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use object::read::archive::ArchiveFile;
use wasmparser::{
    BlockType, FunctionBody, KnownCustom, Linking, Operator, Parser, Payload, RelocationType,
    SymbolFlags, SymbolInfo, TypeRef,
    ValType::{F64, I32},
    Validator,
};

const CLOCK: &str = "imp_clock_gettime";
const SWITCH: &str = "off_clock-read-directly";

pub fn check(archive: &[u8]) -> Result<()> {
    let file = ArchiveFile::parse(archive)?;
    let mut member = None;
    for symbol in file.symbols()?.context("archive without an index")? {
        let symbol = symbol?;
        if symbol.name() == CLOCK.as_bytes() {
            ensure!(
                member.replace(symbol.offset()).is_none(),
                "duplicate {CLOCK}"
            );
        }
    }
    let data = file.member(member.context(CLOCK)?)?.data(archive)?;
    object(data).with_context(|| format!("cannot establish register writes of {CLOCK}"))
}

fn object(bytes: &[u8]) -> Result<()> {
    let types = Validator::new().validate_all(bytes)?;
    let types = types.as_ref();
    ensure!(types.memory_count() == 1, "clock memory");
    let ptr = types.memory_at(0).index_type();
    let signature = |k| types[types.core_function_at(k)].unwrap_func();
    let (mut funcs, mut globals, mut code) = (vec![], vec![], vec![]);
    let (mut symbols, mut relocs) = (None, None);
    let (mut section, mut start) = (0, None);
    for part in Parser::new(0).parse_all(bytes) {
        let part = part?;
        let n = section;
        section += u32::from(part.as_section().is_some());
        match part {
            Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i?;
                    match i.ty {
                        TypeRef::Func(_) => funcs.push((i.module, i.name)),
                        TypeRef::Global(_) => globals.push((i.module, i.name)),
                        _ => {}
                    }
                }
            }
            Payload::CodeSectionStart { range, .. } => start = Some((n, range.start)),
            Payload::CodeSectionEntry(f) => code.push(f),
            Payload::CustomSection(section) => match section.as_known() {
                KnownCustom::Linking(r) => {
                    for info in r.subsections() {
                        if let Linking::SymbolTable(table) = info? {
                            ensure!(symbols.replace(table).is_none(), "duplicate symbols");
                        }
                    }
                }
                KnownCustom::Reloc(r) if section.name() == "reloc.CODE" => {
                    ensure!(relocs.replace(r).is_none(), "duplicate code relocations");
                }
                _ => {}
            },
            _ => {}
        }
    }
    let symbols = symbols
        .context("clock symbols")?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let mut index = None;
    for sym in &symbols {
        if let SymbolInfo::Func {
            name: Some(CLOCK),
            index: k,
            flags,
        } = sym
        {
            ensure!(
                !flags.intersects(
                    SymbolFlags::UNDEFINED | SymbolFlags::BINDING_WEAK | SymbolFlags::BINDING_LOCAL
                ) && index.replace(*k).is_none(),
                "ambiguous clock"
            );
        }
    }
    let k = index.context("no clock definition")?;
    let id = (k as usize)
        .checked_sub(funcs.len())
        .context("imported clock")?;
    let body = code.get(id).context("no clock code")?;
    ensure!(
        signature(k).params() == [ptr] && signature(k).results().is_empty(),
        "clock signature"
    );
    let (n, start) = start.context("no code")?;
    let relocs = relocs.context("clock relocations")?;
    ensure!(relocs.section_index() == n, "clock relocation section");
    let mut names = BTreeMap::new();
    for e in relocs.entries() {
        let e = e?;
        let pos = start
            .checked_add(e.offset as usize)
            .context("clock relocation")?;
        if !body.range().contains(&pos) {
            continue;
        }
        let sym = symbols
            .get(e.index as usize)
            .context("missing clock symbol")?;
        let name = match (e.ty, sym) {
            (
                RelocationType::FunctionIndexLeb,
                SymbolInfo::Func {
                    flags,
                    index,
                    name: None,
                },
            ) if flags.contains(SymbolFlags::UNDEFINED) => {
                let &("env", name) = funcs.get(*index as usize).context("clock import")? else {
                    bail!("clock import")
                };
                let f = signature(*index);
                match (name, f.params(), f.results()) {
                    ("emscripten_date_now", [], [F64]) => name,
                    ("clock_gettime", [I32, p], [I32]) if *p == ptr => name,
                    _ => bail!("clock call {name}"),
                }
            }
            (
                RelocationType::GlobalIndexLeb,
                SymbolInfo::Global {
                    flags,
                    index,
                    name: None,
                },
            ) if flags.contains(SymbolFlags::UNDEFINED)
                && globals.get(*index as usize) == Some(&("env", "__stack_pointer"))
                && types.global_at(*index).content_type == ptr =>
            {
                "__stack_pointer"
            }
            (
                ty,
                SymbolInfo::Data {
                    flags,
                    name: SWITCH,
                    symbol: None,
                },
            ) if *flags == SymbolFlags::UNDEFINED
                && e.addend == 0
                && ty
                    == if ptr == I32 {
                        RelocationType::MemoryAddrLeb
                    } else {
                        RelocationType::MemoryAddrLeb64
                    } =>
            {
                SWITCH
            }
            _ => bail!("unexpected clock relocation {sym:?}"),
        };
        ensure!(
            names.insert(pos, name).is_none(),
            "duplicate clock relocation"
        );
    }
    effects(body, names)
}

// Only a known address can be stored through. At a branch target keep origins common to every path.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Origin {
    Ctx,
    Stack,
    Frame,
    ThreadSlot,
    Thread,
    Errno,
    Output,
    Constant(i64),
    Value,
}

fn merge(dst: &mut [Origin], src: &[Origin]) {
    for (d, s) in dst.iter_mut().zip(src) {
        if *d != *s {
            *d = Origin::Value;
        }
    }
}

fn effects(f: &FunctionBody, mut names: BTreeMap<usize, &str>) -> Result<()> {
    use Operator::*;
    use Origin::*;
    let mut vars = vec![Ctx];
    for group in f.get_locals_reader()? {
        let (n, _) = group?;
        ensure!(n < 64, "unexpected clock locals");
        vars.extend(std::iter::repeat_n(Value, n as usize));
    }
    let mut targets: Vec<Option<Vec<Origin>>> = vec![];
    let mut writes = vec![];
    let mut sp = 0;
    let mut live = true;
    let mut stack = vec![];
    let pop = |s: &mut Vec<Origin>| s.pop().context("missing operand");
    for op in f.get_operators_reader()?.into_iter_with_offsets() {
        let (op, pos) = op?;
        let name = names.remove(&(pos + 1));
        ensure!(live || matches!(op, End), "unexpected unreachable code");
        match (op, name) {
            (Nop, None) => {}
            (
                Block {
                    blockty: BlockType::Empty,
                },
                None,
            ) if stack.is_empty() => targets.push(None),
            (End, None) if stack.is_empty() => {
                if let Some(Some(other)) = targets.pop() {
                    if live {
                        merge(&mut vars, &other);
                    } else {
                        vars = other;
                    }
                    live = true;
                }
            }
            (op @ (Br { relative_depth } | BrIf { relative_depth }), None) => {
                let dest = targets
                    .iter_mut()
                    .rev()
                    .nth(relative_depth as usize)
                    .context("branch outside clock")?;
                merge(dest.get_or_insert_with(|| vars.clone()), &vars);
                live = matches!(op, BrIf { .. });
                ensure!(stack.len() == usize::from(live), "branch values");
                stack.clear();
            }
            (LocalGet { local_index }, None) => {
                stack.push(*vars.get(local_index as usize).context("clock local")?)
            }
            (op @ (LocalSet { local_index } | LocalTee { local_index }), None) => {
                let v = pop(&mut stack)?;
                *vars.get_mut(local_index as usize).context("clock local")? = v;
                if matches!(op, LocalTee { .. }) {
                    stack.push(v);
                }
            }
            (GlobalGet { .. }, Some("__stack_pointer")) if sp == 0 => {
                sp = 1;
                stack.push(Stack);
            }
            (GlobalSet { .. }, Some("__stack_pointer")) => {
                ensure!(
                    matches!((sp, pop(&mut stack)?), (1, Frame) | (2, Stack)),
                    "stack pointer"
                );
                sp += 1;
            }
            (I32AtomicLoad { memarg }, None) => {
                // fe 10 02 precedes the relocated offset of the switch.
                ensure!(
                    memarg.offset == 0
                        && pop(&mut stack)? == Constant(0)
                        && names.remove(&(pos + 3)) == Some(SWITCH),
                    "clock switch"
                );
                stack.push(Value);
            }
            (Call { .. }, Some("emscripten_date_now")) => stack.push(Value),
            (Call { .. }, Some("clock_gettime")) => {
                ensure!(
                    pop(&mut stack)? == Frame && pop(&mut stack)? == Value,
                    "OS clock arguments"
                );
                stack.push(Value);
            }
            (I32Const { value }, None) => stack.push(Constant(value.into())),
            (I64Const { value }, None) => stack.push(Constant(value)),
            (F64Const { .. }, None) => stack.push(Value),
            (I32Add | I64Add, None) => {
                let b = pop(&mut stack)?;
                let a = pop(&mut stack)?;
                stack.push(match (a, b) {
                    (Ctx, Constant(264)) => ThreadSlot,
                    (Thread, Constant(-56)) => Errno,
                    (Frame, Constant(16)) => Stack,
                    _ => Value,
                });
            }
            (I32Sub | I64Sub, None) => {
                let b = pop(&mut stack)?;
                let a = pop(&mut stack)?;
                stack.push(if (a, b) == (Stack, Constant(16)) {
                    Frame
                } else {
                    Value
                });
            }
            (I32WrapI64, None) => ensure!(
                matches!(stack.last(), Some(Output | Thread)),
                "clock pointer conversion"
            ),
            (I32Eqz | I64TruncSatF64S, None) => {
                pop(&mut stack)?;
                stack.push(Value);
            }
            (
                I32GtU | I32Shl | I32And | F64Mul | I64Mul | I64DivS | I64ShrS | I64And | I64Ne,
                None,
            ) => {
                pop(&mut stack)?;
                pop(&mut stack)?;
                stack.push(Value);
            }
            (op @ (I32Load { memarg } | I64Load { memarg } | I64Load32S { memarg }), None) => {
                let a = pop(&mut stack)?;
                stack.push(match (a, memarg.offset, op) {
                    (ThreadSlot, 0, I64Load { .. }) => Thread,
                    (Ctx, 8, I64Load { .. }) => Output,
                    (Ctx, 0, I32Load { .. }) | (Ctx, 240, I64Load { .. }) | (Frame, 0 | 8, _) => {
                        Value
                    }
                    _ => bail!("clock read at {pos}"),
                });
            }
            (op @ (I32Store { memarg } | I64Store { memarg }), None) => {
                pop(&mut stack)?;
                let a = pop(&mut stack)?;
                writes.push((a, memarg.offset, matches!(op, I64Store { .. })));
            }
            (op, name) => bail!("unsupported clock instruction {op:?} {name:?} at {pos}"),
        }
    }
    ensure!(
        sp == 3 && names.is_empty() && targets.is_empty() && stack.is_empty(),
        "incomplete clock"
    );
    ensure!(
        matches!(
            writes.as_slice(),
            [
                (Frame, 8, _),
                (Frame, 0, true),
                (Errno, 0, false),
                (Output, 0, true),
                (Output, 8, true),
                (Ctx, 0, true)
            ]
        ),
        "clock writes {writes:?}"
    );
    Ok(())
}

#[test]
fn clock_paths() -> Result<()> {
    let check = |base: i32, extra: &str| -> Result<()> {
        let wasm = wat::parse_str(format!(
            r#"(module (memory 1) (global (mut i32) (i32.const 0))
          (func (param i32) (local i32 i32)
            global.get 0 i32.const 16 i32.sub local.tee 1 global.set 0
            local.get 1 i32.const 0 i32.store offset=8
            local.get 1 i64.const 0 i64.store
            local.get 0 i64.load offset=8 i32.wrap_i64 local.set 2
            block block
              local.get 0 i32.load br_if 0
              i32.const {base} i32.atomic.load br_if 0
              local.get 0 i32.const 264 i32.add i64.load i32.wrap_i64 i32.const -56 i32.add
              i32.const 22 i32.store
              {extra}
              br 1
            end
              local.get 2 i64.const 0 i64.store
              local.get 2 i64.const 0 i64.store offset=8
            end
            local.get 0 i64.const 0 i64.store
            local.get 1 i32.const 16 i32.add global.set 0))"#
        ))?;
        Validator::new().validate_all(&wasm)?;
        for item in Parser::new(0).parse_all(&wasm) {
            if let Payload::CodeSectionEntry(f) = item? {
                let mut names = BTreeMap::new();
                for op in f.get_operators_reader()?.into_iter_with_offsets() {
                    let (op, pos) = op?;
                    if matches!(op, Operator::GlobalGet { .. } | Operator::GlobalSet { .. }) {
                        names.insert(pos + 1, "__stack_pointer");
                    } else if matches!(op, Operator::I32AtomicLoad { .. }) {
                        names.insert(pos + 3, SWITCH);
                    }
                }
                return effects(&f, names);
            }
        }
        bail!("missing test function")
    };
    check(0, "")?;
    assert!(check(4, "").is_err());
    assert!(check(0, "local.get 0 i64.const 0 i64.store offset=72").is_err());
    assert!(check(0, "local.get 2 local.set 0").is_err());
    Ok(())
}
