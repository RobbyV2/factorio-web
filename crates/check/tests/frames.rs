// The table of a function that saves x19, calls itself and restores it, and tables that are wrong in one thing.
use check::proof::rows::{
    ARGUMENTS, CALL, Contract, ENTRY, FLOW, HANDLER, LOCALS, PAIR, PASSED, PLACE, RET, Row, SAVED,
    TAIL, TOP, TRAP, check,
};

const X19: u64 = 1 << 19;
const X20: u64 = 1 << 20;
const X1: u128 = 1 << 1;
const X10: u128 = 1 << 10;
const HOME: u64 = TOP - 16;

fn sp(place: u64) -> u64 {
    1 << 31 | place << PLACE
}

const BLANK: Row = Row {
    kind: FLOW,
    next: 0,
    other: 0,
    callee: 0,
    owner: 1,
    address: 0,
    names: 0,
    sets: 0,
    reads: 0,
    writes: 0,
    load: 0,
    store: 0,
    spoil: 0,
    direct: 0,
    to_local: 0,
    to_slot: 0,
    local: 0,
    slot: 0,
    kept: 0,
    old: 0,
    base: 0,
    made: 0,
    low: 0,
    high: 0,
    moves: 0,
    a: 0,
    b: 0,
    c: 0,
    d: 0,
    bank: 0,
};

fn function() -> (Vec<Row>, Vec<Contract>) {
    let outside = Contract {
        entry: 0,
        kind: 2,
        never: 0,
        early: 0,
        inn: ARGUMENTS,
        out: PASSED,
        args: 0,
        ret: 0,
        keeps: SAVED,
        fresh: 0,
        saves: 0,
        part: 0,
        lands: 0,
        quiet: 0,
        x19: 0,
        x20: 0,
        x21: 0,
        x22: 0,
        x23: 0,
        x24: 0,
        x25: 0,
        x26: 0,
        x27: 0,
        x28: 0,
        d8: 0,
        d9: 0,
        d10: 0,
        d11: 0,
        d12: 0,
        d13: 0,
        d14: 0,
        d15: 0,
    };
    let own = Contract {
        entry: 1,
        kind: 0,
        out: 0,
        inn: 0,
        saves: X19,
        x19: HOME,
        ..outside
    };
    let frame = sp(TOP - 32);
    let copy = 1 << 9 | (TOP - 32) << PLACE;
    let (held, saved) = (LOCALS, LOCALS & !X19 | X19 << PAIR);
    let step = |a, c, bank| Row {
        a,
        c,
        bank,
        ..BLANK
    };
    let mut rows = vec![
        Row {
            kind: TRAP,
            owner: 0,
            ..BLANK
        },
        step(ENTRY, 0, held),
        // stp x29, x30, [sp, #-32]!
        Row {
            writes: 1 << 31,
            base: ENTRY,
            made: frame,
            low: TOP - 32,
            high: TOP - 16,
            ..step(ENTRY, 0, held)
        },
        // str x19, [sp, #16]
        Row {
            base: frame,
            low: HOME,
            high: HOME + 8,
            moves: X19,
            ..step(frame, 0, held)
        },
        // mov x9, sp; str x0, [x9, #24]; mov x19, x0
        Row {
            writes: 1 << 9,
            base: frame,
            made: copy,
            ..step(frame, 0, held | X19 << PAIR)
        },
        Row {
            base: copy,
            low: HOME + 8,
            high: HOME + 16,
            ..step(frame, copy, held | X19 << PAIR)
        },
        Row {
            writes: X19.into(),
            ..step(frame, copy, held | X19 << PAIR)
        },
        Row {
            kind: CALL,
            callee: 1,
            writes: 1 << 30,
            base: frame,
            high: TOP - 32,
            ..step(frame, 0, saved)
        },
        // ldr x19, [sp, #16]
        Row {
            writes: X19.into(),
            base: frame,
            low: HOME,
            high: HOME,
            moves: X19,
            ..step(frame, 0, saved)
        },
        // ldp x29, x30, [sp], #32
        Row {
            writes: 0b111 << 29,
            base: frame,
            made: ENTRY,
            ..step(frame, 0, held)
        },
        Row {
            kind: RET,
            base: ENTRY,
            ..step(ENTRY, 0, held)
        },
        // the call's landing pad
        Row {
            kind: HANDLER,
            to_local: LOCALS.into(),
            ..step(frame, 0, saved)
        },
        Row {
            kind: TRAP,
            ..step(frame, 0, saved)
        },
    ];
    for k in (1..10).chain([11]) {
        (rows[k].next, rows[k].other) = (k as u64 + 1, k as u64 + 1);
    }
    (rows[7].other, rows[11].other) = (11, 0);
    (rows, vec![outside, own])
}

#[test]
fn follows_saves() {
    let (rows, contracts) = function();
    assert!(check(&rows, &contracts));
    type Edit = fn(&mut [Row], &mut [Contract]);
    let wrong: [(&str, Edit); 28] = [
        ("a store over the save", |r, _| r[5].low -= 1),
        ("a restore from beside the save", |r, _| {
            (r[8].low, r[8].high) = (HOME + 8, HOME + 8);
        }),
        ("no restore", |r, _| r[8].moves = 0),
        ("a save elsewhere", |r, _| {
            (r[3].low, r[3].high) = (HOME + 8, HOME + 16);
        }),
        ("a save of a changed register", |r, _| {
            r[2].writes |= u128::from(X19);
        }),
        ("a home that is none", |_, c| c[1].x19 += 8),
        ("a restore into another register", |r, _| r[8].moves = X20),
        ("two registers in one operand", |r, c| {
            (r[3].moves, c[1].saves, c[1].x20) = (X19 | X20, X19 | X20, HOME);
        }),
        ("a register that is not named as saved", |_, c| {
            c[1].saves = 0
        }),
        ("a pointer that is not there", |r, _| {
            r[5].base += 8 << PLACE
        }),
        ("a pointer the certificate moves", |r, _| {
            r[6].c += 8 << PLACE
        }),
        ("a pointer that a call loses", |r, _| {
            (r[8].c, r[7].c) = (r[6].c, r[6].c);
        }),
        ("a way around the save", |r, _| r[2].other = 4),
        ("a register changed after its restore", |r, _| {
            r[9].writes |= u128::from(X19);
        }),
        ("a call with the save below sp", |r, _| {
            for r in &mut r[7..10] {
                (r.a, r.base) = (sp(HOME + 8), sp(HOME + 8));
            }
            r[7].high = HOME + 8;
        }),
        ("a callee that does not keep sp", |_, c| {
            c[1].keeps &= !(1 << 31)
        }),
        ("a jump away before the restore", |r, _| {
            (r[7].kind, r[7].next) = (TAIL, 0);
        }),
        ("a save the entry has", |r, _| r[1].bank |= X19 << PAIR),
        ("a local for what a restore loads", |r, _| {
            (r[8].sets, r[9].local) = (X19.into(), X19.into());
        }),
        ("a store above the entry's sp", |r, _| r[5].high = TOP + 8),
        (
            "a landing pad with a register the function has changed",
            |r, _| {
                r[11].bank |= X19;
            },
        ),
        ("a landing pad with a pointer the callee loses", |r, _| {
            (r[7].c, r[11].c) = (r[6].c, r[6].c);
        }),
        ("a return without the place of sp", |r, _| r[10].base = 0),
        ("a return above where sp was", |r, _| {
            (r[9].made, r[10].a, r[10].base) = (sp(TOP - 16), sp(TOP - 16), sp(TOP - 16));
        }),
        ("a return that changes sp", |r, _| r[10].writes = 1 << 31),
        ("a kept register that a row writes", |_, c| {
            c[1].keeps |= 1 << 9;
        }),
        ("a register that is not set and not named", |r, _| {
            (r[2].names, r[2].reads) = (X10, X10);
        }),
        ("a slot right on return that nothing stores to", |_, c| {
            (c[1].out, c[1].fresh) = (X1, X1);
        }),
    ];
    for (what, edit) in wrong {
        let (mut rows, mut contracts) = function();
        edit(&mut rows, &mut contracts);
        assert!(!check(&rows, &contracts), "{what}");
    }
}

#[test]
fn checks_entry_copies() {
    let (mut rows, mut contracts) = function();
    let x = u128::from(X19);
    contracts[1].inn = x;
    rows[6].sets = x;
    rows[7].local = x;
    rows[7].store = x;
    rows[8].sets = x;
    rows[8].direct = x;
    rows[9].local = x;
    assert!(check(&rows, &contracts));
    rows[8].direct = 0;
    assert!(!check(&rows, &contracts));
    rows[8].direct = x;
    contracts[1].inn = 0;
    assert!(!check(&rows, &contracts));
    contracts[1].inn = x;
    rows[7].kind = FLOW;
    rows[7].other = rows[7].next;
    assert!(check(&rows, &contracts));
    contracts[1].part = 1;
    assert!(!check(&rows, &contracts));
    contracts[1].part = 0;
    rows[6].direct = x;
    assert!(!check(&rows, &contracts));
}

// A register read after a pointer call must be available along both sides of the call.
#[test]
fn pointer_result() {
    let (mut rows, mut contracts) = function();
    let mask = X1 | 7 << 32;
    let input = ARGUMENTS & !mask;
    rows.truncate(1);
    let at = Row {
        base: ENTRY,
        a: ENTRY,
        bank: LOCALS,
        ..BLANK
    };
    rows.extend([
        Row {
            kind: CALL,
            next: 2,
            high: TOP,
            sets: mask,
            writes: mask,
            store: mask,
            slot: input,
            ..at
        },
        Row {
            kind: RET,
            reads: mask,
            names: mask,
            load: mask,
            slot: mask,
            ..at
        },
    ]);
    contracts[1] = Contract {
        entry: 1,
        kind: 0,
        inn: input,
        out: 0,
        ..contracts[0]
    };
    assert!(check(&rows, &contracts));
    for bit in [X1, 1 << 32, 1 << 33, 1 << 34] {
        rows[1].store = mask ^ bit;
        assert!(!check(&rows, &contracts));
    }
}
