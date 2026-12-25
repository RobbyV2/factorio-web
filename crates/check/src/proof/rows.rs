// One step of a translated function: load registers from Ctx, run one Arm instruction and its C statement, store
// registers to Ctx, then transfer control. Masks have one bit per register (see `arm`). Row 0 stands for no row and
// contract 0 for whatever a register points to.
#[derive(Clone, Copy)]
pub struct Row {
    pub kind: u64,
    pub next: u64,
    pub other: u64,
    pub callee: u64,
    pub owner: u64,
    // of a handler, its landing pad; of a row of a rule's block, where that is
    pub address: u64,
    // what the C statement names and assigns, but for what it saves wrong, and what the Arm instruction reads and writes
    pub names: u128,
    pub sets: u128,
    pub reads: u128,
    pub writes: u128,
    pub load: u128,
    pub store: u128,
    // slots the statement itself assigns, to values that need not be the Arm ones
    pub spoil: u128,
    // a call's arguments passed from locals, and where its direct result goes; to_local of a landing pad: the registers the
    // unwinder gives back as they were at the call, which the locals still hold
    pub direct: u128,
    pub to_local: u128,
    pub to_slot: u128,
    // certificate: locals and Ctx slots that hold the Arm value or that of an unset register, slots that do if they did at
    // entry, and slots nothing has stored to since then
    pub local: u128,
    pub slot: u128,
    pub kept: u128,
    pub old: u128,
    // registers a call leaves unset that are read all the same
    pub unset: u128,
    // the pointer into the frame it goes by, and the one it makes: a register's bit and, from PLACE on, a place, which is the
    // bytes from sp at the entry plus TOP
    pub base: u64,
    pub made: u64,
    // the place of its operand and up to where it may store there; of a call or jump, what is free below sp
    pub low: u64,
    pub high: u64,
    // registers of BANK its first operand moves whole from or to `low`, and its second 8 bytes on (see PAIR)
    pub moves: u64,
    // certificate: pointers into the frame
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub d: u64,
    // registers of BANK that hold what they did at the entry, and those whose home does (see PAIR)
    pub bank: u64,
}

// What a function reads from Ctx at entry, the slots it keeps valid, its typed arguments and its typed result.
#[derive(Clone, Copy)]
pub struct Contract {
    pub entry: u64,
    // 0 only called directly, 1 also through a pointer, 2 outside the translation
    pub kind: u64,
    // 1 if it never returns
    pub never: u64,
    // 1 if a return of it skips the reloads of its epilogue
    pub early: u64,
    pub inn: u128,
    pub out: u128,
    pub args: u128,
    pub ret: u128,
    // registers it leaves as it found them
    pub keeps: u128,
    // registers that nothing has set where it is entered and that it reads all the same, but for BANK
    pub unset: u128,
    // registers of BANK that it reads though its caller gives them no meaning
    pub undef: u64,
    // registers of BANK it saves
    pub saves: u64,
    // 1 if it is entered with the frame of who jumps to it
    pub part: u64,
    // 1 if its jumps through registers lead to landing pads
    pub lands: u64,
    // 1 if no exception leaves it; outside code of this kind calls nothing back either
    pub quiet: u64,
    // homes: the places where it saves the registers of BANK
    pub x19: u64,
    pub x20: u64,
    pub x21: u64,
    pub x22: u64,
    pub x23: u64,
    pub x24: u64,
    pub x25: u64,
    pub x26: u64,
    pub x27: u64,
    pub x28: u64,
    pub d8: u64,
    pub d9: u64,
    pub d10: u64,
    pub d11: u64,
    pub d12: u64,
    pub d13: u64,
    pub d14: u64,
    pub d15: u64,
}

pub const FLOW: u64 = 0;
pub const CALL: u64 = 1;
pub const RET: u64 = 2;
pub const TAIL: u64 = 3;
pub const TRAP: u64 = 4;
pub const HANDLER: u64 = 5;

// x19-x29, sp and the low halves of v8-v15, which AAPCS64 makes a callee restore
pub const SAVED: u128 = 0xff00_bff8_0000;
// x19-x28 and the low halves of v8-v15, which stay in the locals of the function that set them
pub const BANK: u128 = 0xff00_1ff8_0000;
// x0-x8, v0-v7, x29, x30 and sp: what AAPCS64 defines for a function called through a pointer, but for BANK
pub const ARGUMENTS: u128 = 0xff_0000_00ff_e000_01ff;
// x0, x1, v0-v3, x29 and sp: what its caller may read from Ctx afterwards
pub const RESULTS: u128 = 0xf_0000_000f_a000_0003;
// RESULTS, and the other argument registers: AAPCS64 leaves them unset after a call, and a caller may pass on what is in them
pub const PASSED: u128 = 0xff_0000_00ff_a000_01ff;
// what an activation's setjmp calls saved, which stays with it
pub const FRAME: u128 = 0b11 << 126;

pub const TOP: u64 = 1 << 31;
pub const GPR: u64 = 0xffff_ffff;
pub const SP: u64 = 1 << 31;
pub const FP: u64 = 1 << 29;
// sp at the entry
pub const ENTRY: u64 = 0x8000_0000_8000_0000;
// BANK as a word, and how far the second of two such sets in a word is shifted
pub const LOCALS: u64 = 0xff00_1ff8_0000;
pub const PAIR: u64 = 10;
// where the place of a pointer begins
pub const PLACE: u64 = 32;

macro_rules! within {
    ($a:expr, $b:expr) => {
        ($a) & !($b) == 0
    };
}

macro_rules! follows {
    ($r:ident, $own:ident, $next:ident, $local:expr, $slot:expr, $kept:expr, $old:expr) => {{
        let idle = idle!($next, $own);
        ($next.owner == $r.owner)
            & within!($next.local, $local | idle)
            & within!($next.slot, $slot | idle)
            & within!($next.kept, $kept)
            & within!($next.old, $old)
    }};
}

macro_rules! first {
    ($m:expr) => {
        $m & LOCALS
    };
}

macro_rules! second {
    ($m:expr) => {
        $m >> PAIR & LOCALS
    };
}

macro_rules! homes {
    ($ok:ident, $a:tt) => {
        homes!($ok, $a, 1) & homes!($ok, $a, 2) & homes!($ok, $a, 3)
    };
    ($ok:ident, $a:tt, 1) => {
        $ok!($a, x19, 0x8_0000)
            & $ok!($a, x20, 0x10_0000)
            & $ok!($a, x21, 0x20_0000)
            & $ok!($a, x22, 0x40_0000)
            & $ok!($a, x23, 0x80_0000)
            & $ok!($a, x24, 0x100_0000)
    };
    ($ok:ident, $a:tt, 2) => {
        $ok!($a, x25, 0x200_0000)
            & $ok!($a, x26, 0x400_0000)
            & $ok!($a, x27, 0x800_0000)
            & $ok!($a, x28, 0x1000_0000)
            & $ok!($a, d8, 0x100_0000_0000)
            & $ok!($a, d9, 0x200_0000_0000)
    };
    ($ok:ident, $a:tt, 3) => {
        $ok!($a, d10, 0x400_0000_0000)
            & $ok!($a, d11, 0x800_0000_0000)
            & $ok!($a, d12, 0x1000_0000_0000)
            & $ok!($a, d13, 0x2000_0000_0000)
            & $ok!($a, d14, 0x4000_0000_0000)
            & $ok!($a, d15, 0x8000_0000_0000)
    };
}

// a register is moved from or to its home, and nothing else is stored to a home that counts
macro_rules! home {
    (($r:ident, $c:ident, $one:ident, $two:ident, $rest:ident, $second:ident), $home:ident, $bit:literal) => {
        (($one & $bit == 0) | ($one == $bit) & ($c.$home == $r.low))
            & (($two & $bit == 0) | ($two == $bit) & ($c.$home == $second))
            & (($rest & $bit == 0)
                | ($c.$home <= $r.low) & ($c.$home + 8 <= $r.low)
                | ($r.high <= $c.$home))
    };
}

macro_rules! same_home {
    (($a:ident, $b:ident), $home:ident, $bit:literal) => {
        $a.$home == $b.$home
    };
}

macro_rules! pointer {
    ($r:ident, $next:ident, $p:ident, $to:ident, $lost:ident) => {
        ($next.$p == 0) | ($next.$p == $to) | ($next.$p == $r.$p) & ($r.$p & $lost == 0)
    };
}

// whether the certificate of the next row follows for the frame, once pointers in the registers $lost are gone
macro_rules! leads {
    ($r:ident, $next:ident, $to:expr, $lost:expr, $held:expr, $saved:expr) => {{
        let to = $to;
        let lost = GPR & $lost;
        within!(first!($next.bank), $held)
            & within!(second!($next.bank), $saved)
            & (pointer!($r, $next, a, to, lost))
            & (pointer!($r, $next, b, to, lost))
            & (pointer!($r, $next, c, to, lost))
            & (pointer!($r, $next, d, to, lost))
    }};
}

// whether r's landing pads read only what the locals hold
macro_rules! handled {
    ($r:ident, $own:ident, $other:ident, $local:expr) => {
        ($r.other == 0)
            | ($other.kind == HANDLER)
                & ($other.owner == $r.owner)
                & within!($other.local, $local | idle!($other, $own))
    };
}

// The registers that are the caller's still and mean nothing to the function: neither local nor slot has to be right.
macro_rules! idle {
    ($r:ident, $c:ident) => {
        first!($c.undef & $r.bank) as u128
    };
}

macro_rules! moves {
    ($r:ident) => {
        (first!($r.moves) | second!($r.moves))
    };
}

// What the locals hold during the step, and what the locals and slots hold after it.
macro_rules! after {
    ($r:ident, $own:ident, $loaded:ident, $local:ident, $slot:ident, $kept:ident, $old:ident) => {
        let $loaded = $r.local & !$r.load | $r.load & $r.slot;
        let $local = $loaded & !$r.writes | $r.sets & !(moves!($r) as u128);
        let stored = $r.store & $local;
        let lost = $r.writes | $r.store | $r.spoil;
        let $slot = $r.slot & !lost | stored;
        let $kept = $r.kept & !lost | stored & !($own.undef as u128);
        let $old = $r.old & !($r.store | $r.spoil);
    };
}

// The conditions are macros so that `check` is one function without calls, and use no short-circuit operators so that
// each is one path, done with before the next. That keeps the proof small.
macro_rules! need {
    ($($ok:expr),+ $(,)?) => {
        $(if !($ok) {
            return false;
        })+
    };
}

// Lean compiles the code by 16 blocks at a time, so `frame` spreads these.
macro_rules! need_home {
    ($a:tt, $home:ident, $bit:literal) => {{
        need!(home!($a, $home, $bit));
        true
    }};
}

// Rejects unless every step of r leaves the frame as the certificate says and restores BANK where it has to.
macro_rules! frame {
    ($r:ident, $next:ident, $other:ident, $own:ident, $callee:ident) => {
        let writes = $r.writes as u64;
        let one = first!($r.moves);
        let two = second!($r.moves);
        let moves = one | two;
        let gets = moves & writes;
        let puts = moves & !writes;
        let held = first!($r.bank) & !writes | gets;
        let saved = second!($r.bank) | puts;
        let rest = second!($r.bank) & !puts;
        let second = $r.low + 8;
        let known = ($r.base & GPR != 0)
            & (($r.base == $r.a) | ($r.base == $r.b) | ($r.base == $r.c) | ($r.base == $r.d))
            & ($r.low <= $r.high)
            & ($r.high <= TOP);
        need!(
            ($r.base == 0) & ($r.made | $r.moves == 0) | known,
            within!(moves, first!($own.saves))
                & within!($r.made & GPR, writes & !moves)
                & within!(gets, second!($r.bank))
                & within!(puts, first!($r.bank))
                & ((one & !writes == 0) | (second <= $r.high))
                & ((two & !writes == 0) | ($r.low + 16 <= $r.high)),
            $own.keeps & !SAVED & $r.writes == 0,
        );
        let _ = homes!(need_home, ($r, $own, one, two, rest, second), 1);
        // all below sp is free for who is entered
        let below = ($r.base == 0)
            | ($r.base & GPR == SP)
                & (writes & SP == 0)
                & ($r.moves == 0)
                & ($r.low == 0)
                & ($r.base >> PLACE == $r.high);
        let keeps = $callee.keeps as u64;
        let restored = within!(first!($own.keeps as u64), held);
        let quiet = ($own.quiet == 0) | ($callee.quiet == 1);
        let on = leads!($r, $next, $r.made, writes, held, saved);
        need!(
            ($r.kind != FLOW) | on,
            ($r.kind != FLOW) | leads!($r, $other, $r.made, writes, held, saved),
            ($r.kind != CALL)
                | below
                    & quiet
                    & ($callee.part == 0)
                    & (keeps & SP != 0)
                    & (($callee.never == 1) | within!($own.keeps & !SAVED, $callee.keeps)),
        );
        let _ = homes!(need_home, ($r, $own, one, two, rest, second), 2);
        let lost = writes | !(keeps & SAVED as u64);
        need!(
            ($r.kind != CALL)
                | ($callee.never == 1)
                | leads!($r, $next, 0, lost, held & keeps, saved),
            ($r.kind != CALL)
                | ($r.other == 0)
                | ($callee.quiet == 1)
                | leads!($r, $other, 0, lost, held & keeps, saved),
            ($r.kind != RET) | restored & ($r.base == ENTRY) & (writes & SP == 0),
        );
        let shared = ($callee.part == 1)
            & ($r.next == $callee.entry)
            & within!($own.saves, first!($callee.saves))
            & homes!(same_home, ($own, $callee))
            & on;
        // the unwinder gives back what the call has to, longjmp only x29 and sp as they were
        let pad = ($r.to_local == BANK) | ($r.to_local == 0);
        let same = first!($r.bank);
        let home = second!($r.bank);
        need!(
            ($r.kind != TAIL)
                | quiet
                    & (below
                        & within!($own.keeps, $callee.keeps)
                        & (($callee.part == 0) & restored & ($r.base == ENTRY) | shared)
                        | ($r.callee == 0) & ($own.lands == 1)),
            ($r.kind != HANDLER)
                | pad
                    & within!($own.keeps, SAVED)
                    & (($r.other == 0) | leads!($r, $other, 0, 0, same, home)),
            ($r.kind != HANDLER)
                | ($r.to_local == BANK)
                | leads!($r, $next, 0, !(SP | FP), same & !(first!($own.saves)), home),
            ($r.kind != HANDLER)
                | ($r.to_local == 0)
                | leads!($r, $next, 0, !(SAVED as u64), same, home),
        );
        let _ = homes!(need_home, ($r, $own, one, two, rest, second), 3);
    };
}

// Rejects unless every step of r finds and leaves what the certificate says, given the rows and contracts it refers to.
macro_rules! row {
    ($r:ident, $next:ident, $other:ident, $own:ident, $callee:ident) => {
        {
            frame!($r, $next, $other, $own, $callee);
        }
        after!($r, $own, loaded, local, slot, kept, old);
        // what means nothing here may mean something to the callee
        let passed = slot & !(($own.undef & !(first!($callee.undef))) as u128);
        // what a function does not keep it leaves right in every slot of its `out`, whatever was there
        let given = BANK & !$own.keeps;
        let gives = BANK & !$callee.keeps;
        need!(
            ($own.kind <= 1)
                & within!($r.names, loaded & $r.reads)
                & within!($r.sets, $r.writes)
                & ($r.kind <= HANDLER),
            ($r.kind != FLOW)
                | follows!($r, $own, $next, local, slot, kept, old)
                    & follows!($r, $own, $other, local, slot, kept, old),
            ($r.kind != CALL)
                | handled!($r, $own, $other, local & ($callee.keeps | !BANK))
                    & within!($callee.inn | $callee.args & !$r.direct, passed)
                    & within!($callee.args & $r.direct, local)
                    & within!($r.to_local | $r.to_slot, $callee.ret)
                    & ($r.unset & (SAVED | FRAME | RESULTS) == 0)
                    & (($callee.never == 1)
                        | follows!(
                            $r,
                            $own,
                            $next,
                            local & ($callee.keeps | FRAME) | $r.to_local | $r.unset,
                            (slot | gives) & $callee.out | $r.to_slot | $r.unset,
                            (kept | gives) & $callee.out | $r.to_slot,
                            0
                        )),
            ($r.kind != RET)
                | ($own.never == 0)
                    & within!(
                        $own.out,
                        (kept | old & $own.keeps & SAVED & !BANK) & !given | slot & given
                    )
                    & within!($own.ret, local & RESULTS),
            ($r.kind != TAIL)
                | within!($callee.inn, passed)
                    & ($callee.args == 0)
                    & ($own.ret == 0)
                    & within!(
                        $own.out,
                        (kept & !given | (slot | gives) & given) & $callee.out
                    )
                    & (($own.never == 0) | ($callee.never == 1) | ($r.callee == 0)),
            // what the unwinder or longjmp restored is in Ctx, and the other argument registers are unset
            ($r.kind != HANDLER)
                | within!($r.names, $r.local & (FRAME | SAVED & !BANK))
                    & within!($r.to_local, BANK)
                    & handled!($r, $own, $other, $r.local)
                    & follows!(
                        $r,
                        $own,
                        $next,
                        $r.local & (FRAME | $r.to_local),
                        (PASSED | BANK) & !$r.to_local,
                        (PASSED | BANK) & !$r.to_local,
                        0
                    ),
        );
    };
}

macro_rules! contract {
    ($c:ident, $k:expr, $entry:ident) => {{
        let fresh = ($c.part == 0)
            & (second!($entry.bank) == 0)
            & (($entry.a == 0) | ($entry.a == ENTRY))
            & (($entry.b == 0) | ($entry.b == ENTRY))
            & (($entry.c == 0) | ($entry.c == ENTRY))
            & (($entry.d == 0) | ($entry.d == ENTRY));
        let body = ($entry.owner == $k)
            & within!($entry.local, $c.args | idle!($entry, $c) | $c.unset)
            & within!($entry.slot, $c.inn | idle!($entry, $c) | $c.unset)
            & ($c.unset & (SAVED | FRAME | ARGUMENTS | $c.inn | $c.args) == 0)
            & (($entry.a | $entry.b | $entry.c | $entry.d) & GPR & $c.unset as u64 == 0)
            & (($c.early == 1) & ($c.part == 0) | ($entry.old == 0))
            & within!($c.undef, first!($c.keeps as u64))
            & (fresh | ($c.part == 1) & ($c.kind == 0));
        // whoever calls through the pointer goes by AAPCS64, and so does outside code
        let plain = within!($c.inn, ARGUMENTS) & ($c.args == 0) & ($c.ret == 0);
        let pointed =
            plain & within!(RESULTS, $c.out) & (($c.never == 1) | within!(SAVED, $c.keeps));
        let outside = plain
            & within!(SAVED & !BANK, $c.inn)
            & within!($c.out, PASSED)
            & within!($c.keeps, SAVED)
            & ($c.part == 0);
        within!($c.out | $c.ret, !FRAME)
            & within!($c.args | $c.ret, !BANK)
            & (($c.kind == 0) & body | ($c.kind == 1) & body & pointed | ($c.kind == 2) & outside)
    }};
}

// Accepts a table only if the emitted code it describes behaves like the Arm code it describes.
pub fn check(rows: &[Row], contracts: &[Contract]) -> bool {
    let n = rows.len();
    let m = contracts.len();
    // with a function in it, the loop over the rows begins in one state
    if (n == 0) | (m < 2) {
        return false;
    }
    let r = rows[0];
    let c = contracts[0];
    if !((r.owner == 0)
        & (c.kind == 2)
        & (c.never == 0)
        & (c.early == 0)
        & (c.inn == ARGUMENTS)
        & (c.out == PASSED)
        & (c.args == 0)
        & (c.ret == 0)
        & (c.keeps == SAVED)
        & (c.part == 0)
        & (c.quiet == 0))
    {
        return false;
    }
    let mut k = 1;
    while k < m {
        let c = contracts[k];
        if c.entry >= n as u64 {
            return false;
        }
        let entry = rows[c.entry as usize];
        if !contract!(c, k as u64, entry) {
            return false;
        }
        k += 1;
    }
    let mut j = 1;
    while j < n {
        let r = rows[j];
        if !((r.next < n as u64)
            & (r.other < n as u64)
            & (r.owner < m as u64)
            & (r.callee < m as u64))
        {
            return false;
        }
        let next = rows[r.next as usize];
        let other = rows[r.other as usize];
        let own = contracts[r.owner as usize];
        let callee = contracts[r.callee as usize];
        row!(r, next, other, own, callee);
        j += 1;
    }
    true
}
