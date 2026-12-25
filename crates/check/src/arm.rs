// The registers each Arm instruction reads and writes, and where control goes next, from the decoded operands alone.
use yaxpeax_arch::{Decoder, U8Reader};
use yaxpeax_arm::armv8::a64::{
    InstDecoder, Instruction, Opcode, Operand, SIMDSizeCode as Size, ShiftStyle, SizeCode,
};

// Register bits: 0-30 x0-x30, 31 sp, 32-63 and 64-95 the low and high halves of v0-v31, 96 NZCV, 97 the exclusive
// monitor. Bits from 98 name other forms in which the C keeps NZCV or a register (see `text`).
pub const SP: u128 = 1 << 31;
pub const NZCV: u128 = 1 << 96;
pub const MONITOR: u128 = 1 << 97;
pub const FORMS: u32 = 98;
pub const LINK: u128 = 1 << 30;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Flow {
    Next,
    Jump(u64),
    Branch(u64),
    Call(Option<u64>),
    Ret,
    Indirect,
    Stop,
}

#[derive(Clone, Copy, Debug)]
pub struct Facts {
    pub reads: u128,
    pub writes: u128,
    // the high halves of vector registers it may leave other than 0
    pub high: u128,
    pub flow: Flow,
}

pub fn low(n: u16) -> u128 {
    1 << (32 + u32::from(n & 31))
}

pub fn vector(n: u16) -> u128 {
    low(n) | low(n) << 32
}

fn general(n: u16) -> u128 {
    1 << n
}

fn sized(size: Size, n: u16) -> u128 {
    if size == Size::Q { vector(n) } else { low(n) }
}

pub fn reads(o: &Operand) -> u128 {
    use Operand::*;
    match *o {
        Register(_, 31) | RegShift(_, _, _, 31) => 0,
        Register(_, n) | RegisterOrSP(_, n) | RegShift(_, _, _, n) => general(n),
        RegisterPair(_, n) => general(n) | general(n + 1),
        SIMDRegister(s, n) | SIMDRegisterElements(s, n, _) => sized(s, n),
        SIMDRegisterElementsLane(_, n, ..) | SIMDRegisterElementsMultipleLane(_, n, ..) => {
            vector(n)
        }
        SIMDRegisterGroup(s, n, _, k) => {
            (0..u16::from(k)).fold(0, |m, j| m | sized(s, (n + j) & 31))
        }
        SIMDRegisterGroupLane(n, _, k, _) => {
            (0..u16::from(k)).fold(0, |m, j| m | vector((n + j) & 31))
        }
        RegRegOffset(n, m, ..) => general(n) | if m == 31 { 0 } else { general(m) },
        RegPreIndex(n, ..) | RegPostIndex(n, _) => general(n),
        RegPostIndexReg(n, m) => general(n) | general(m),
        _ => 0,
    }
}

// A write to any part of a vector register sets all 128 bits.
fn writes(o: &Operand) -> u128 {
    let m = reads(o);
    let v = m >> 32 & 0xffff_ffff | m >> 64 & 0xffff_ffff;
    m & 0xffff_ffff | v << 32 | v << 64
}

fn written_base(o: &Operand) -> u128 {
    use Operand::*;
    match *o {
        RegPreIndex(n, _, true) | RegPostIndex(n, _) | RegPostIndexReg(n, _) => general(n),
        _ => 0,
    }
}

pub fn decode(word: u32) -> Option<Instruction> {
    let mut i = InstDecoder::default()
        .decode(&mut U8Reader::new(&word.to_le_bytes()[..]))
        .ok()?;
    if i.opcode == Opcode::MSR && matches!(i.operands[1], Operand::Register(..)) {
        // yaxpeax-arm 0.5 masks this register to four bits
        i.operands[1] = Operand::Register(SizeCode::X, (word & 31) as u16);
    }
    // yaxpeax calls the zero extension of w<m> in a 64-bit sum a left shift, which keeps 32 bits
    if let [
        _,
        Operand::RegisterOrSP(SizeCode::X, _),
        Operand::RegShift(style @ ShiftStyle::LSL, _, SizeCode::W, _),
        _,
    ] = &mut i.operands
    {
        *style = ShiftStyle::UXTW;
    }
    (i.opcode != Opcode::Invalid).then_some(i)
}

pub fn facts(a: u64, i: &Instruction) -> Facts {
    use Opcode::*;
    let o = &i.operands;
    let target = |k: usize| match o[k] {
        Operand::PCOffset(off) => Some(a.wrapping_add_signed(off)),
        _ => None,
    };
    let name = format!("{:?}", i.opcode);
    let is = |p: &str| name.starts_with(p);
    let all = o.iter().fold(0, |m, o| m | reads(o));
    let base = o.iter().fold(0, |m, o| m | written_base(o));
    let flow = match i.opcode {
        B => Flow::Jump(target(0).unwrap_or(0)),
        Bcc(_) => Flow::Branch(target(0).unwrap_or(0)),
        CBZ | CBNZ => Flow::Branch(target(1).unwrap_or(0)),
        TBZ | TBNZ => Flow::Branch(target(2).unwrap_or(0)),
        BL => Flow::Call(target(0)),
        BLR => Flow::Call(None),
        RET if o[0] == Operand::Register(SizeCode::X, 30) => Flow::Ret,
        RET | BR => Flow::Indirect,
        BRK | UDF | HLT => Flow::Stop,
        _ => Flow::Next,
    };
    let flags_read = matches!(
        i.opcode,
        Bcc(_)
            | CSEL
            | CSINC
            | CSINV
            | CSNEG
            | CCMP
            | CCMN
            | FCCMP
            | FCCMPE
            | FCSEL
            | ADC
            | ADCS
            | SBC
            | SBCS
    ) || i.opcode == MRS && o[1] == Operand::SystemReg(0x5a10);
    let flags_written = matches!(
        i.opcode,
        ADDS | SUBS | ANDS | BICS | ADCS | SBCS | CCMP | CCMN | FCMP | FCMPE | FCCMP | FCCMPE
    ) || i.opcode == MSR && o[0] == Operand::SystemReg(0x5a10);
    let exclusive_load = is("LDXR") || is("LDAXR") || is("LDXP") || is("LDAXP");
    let exclusive_store = is("STXR") || is("STLXR") || is("STXP") || is("STLXP");
    let plain_store = is("ST") && !exclusive_store;
    let none = plain_store
        || matches!(
            flow,
            Flow::Jump(_) | Flow::Branch(_) | Flow::Ret | Flow::Indirect | Flow::Stop
        )
        || matches!(
            i.opcode,
            BLR | CCMP | CCMN | FCMP | FCMPE | FCCMP | FCCMPE | PRFM | PRFUM | MSR | SVC
        );
    // the destination's old value is an input
    let merged = matches!(
        i.opcode,
        MOVK | BFM
            | INS
            | SLI
            | SRI
            | MLA
            | MLS
            | FMLA
            | FMLS
            | BSL
            | BIT
            | BIF
            | TBX
            | SSRA
            | USRA
            | SRSRA
            | URSRA
            | SADALP
            | UADALP
            | SABA
            | UABA
            | AESE
            | AESD
    ) || [
        "SHA1", "SHA256", "SHA512", "SMLAL", "UMLAL", "SMLSL", "UMLSL", "SQDMLAL", "SQDMLSL",
        "SABAL", "UABAL", "SDOT", "UDOT",
    ]
    .iter()
    .any(|p| is(p) && i.opcode != SHA1H)
        // the narrowing instructions that fill the high half
        || name.ends_with("N2") && i.opcode != TRN2
        || matches!(
            o[0],
            Operand::SIMDRegisterElementsLane(..) | Operand::SIMDRegisterGroupLane(..)
        )
        || matches!(i.opcode, ORR | BIC)
            && matches!(o[0], Operand::SIMDRegisterElements(..))
            && !matches!(o[1], Operand::SIMDRegisterElements(..));
    let atomic = [
        "LDADD", "LDCLR", "LDEOR", "LDSET", "LDSMAX", "LDSMIN", "LDUMAX", "LDUMIN", "SWP",
    ]
    .iter()
    .any(|p| is(p));
    let pair = matches!(i.opcode, LDP | LDPSW | LDNP) || is("LDXP") || is("LDAXP");
    let results = match i.opcode {
        BL => 0..0,
        _ if none => 0..0,
        _ if pair => 0..2,
        _ if atomic => 1..2,
        _ => 0..1,
    };
    let results = &o[results];
    let written = results.iter().fold(0, |m, o| m | writes(o));
    let high = results.iter().fold(0, |m, o| m | reads(o)) >> 64 << 64;
    let mut read = match i.opcode {
        _ if none || merged || is("CAS") => all,
        BL => 0,
        _ if pair => reads(&o[2]) | reads(&o[3]),
        _ if atomic => reads(&o[0]) | reads(&o[2]),
        _ => o[1..].iter().fold(0, |m, o| m | reads(o)),
    };
    let mut written = written | base;
    match i.opcode {
        BL | BLR => written |= LINK,
        SVC => (read, written) = (0x1ff, 0x1ff),
        _ => {}
    }
    if flags_read {
        read |= NZCV;
    }
    if flags_written {
        written |= NZCV;
    }
    if exclusive_store {
        read |= MONITOR;
    }
    if exclusive_load || exclusive_store || i.opcode == CLREX {
        written |= MONITOR;
    }
    Facts {
        reads: read,
        writes: written,
        high,
        flow,
    }
}

// Whether an instruction changes memory or a control register.
pub fn stores(i: &Instruction) -> bool {
    let name = format!("{:?}", i.opcode);
    [
        "ST", "SWP", "CAS", "LDADD", "LDCLR", "LDEOR", "LDSET", "LDSMAX", "LDSMIN", "LDUMAX",
        "LDUMIN", "MSR", "SYS(",
    ]
    .iter()
    .any(|p| name.starts_with(p))
}

// Whether an instruction reads memory.
pub fn loads(i: &Instruction) -> bool {
    let name = format!("{:?}", i.opcode);
    ["LD", "SWP", "CAS"].iter().any(|p| name.starts_with(p))
}

// Whether an instruction orders memory accesses or makes one that is atomic by itself.
pub fn ordered(i: &Instruction) -> bool {
    let name = format!("{:?}", i.opcode);
    [
        "DMB", "DSB", "LDA", "LDX", "LDCLR", "LDEOR", "LDS", "LDUM", "STL", "STX", "CAS", "SWP",
    ]
    .iter()
    .any(|p| name.starts_with(p))
}

// Whether an instruction of an epilogue leaves memory and everything but registers as it is.
pub fn only_registers(i: &Instruction) -> bool {
    use Opcode::*;
    matches!(
        i.opcode,
        LDP | LDR | LDUR | ADD | SUB | ORR | MOVZ | MOVN | HINT
    )
}

// The condition form the C uses for flags this instruction sets from two operands, such as csub64.
pub fn form(i: &Instruction) -> Option<&'static str> {
    use Opcode::*;
    let wide = i.operands.iter().any(|o| {
        matches!(
            o,
            Operand::Register(SizeCode::X, _)
                | Operand::RegisterOrSP(SizeCode::X, _)
                | Operand::SIMDRegister(Size::D, _)
        )
    });
    Some(match (i.opcode, wide) {
        (SUBS | CCMP, false) => "csub32",
        (SUBS | CCMP, true) => "csub64",
        (ADDS | CCMN, false) => "cadd32",
        (ADDS | CCMN, true) => "cadd64",
        (ANDS | BICS, false) => "cand32",
        (ANDS | BICS, true) => "cand64",
        (FCMP | FCMPE | FCCMP | FCCMPE, false) => "cfcmp32",
        (FCMP | FCMPE | FCCMP | FCCMPE, true) => "cfcmp64",
        _ => return None,
    })
}

// The scalars of which an instruction sees only what number they are, or that they are none, and their widths.
pub fn numeric(i: &Instruction) -> Vec<(u16, u32)> {
    use Opcode::*;
    let o = &i.operands;
    let from = match i.opcode {
        FCMP | FCMPE | FCCMP | FCCMPE => &o[..2],
        // without another rounding first
        FCVTZS | FCVTZU => &o[1..2],
        _ => &[],
    };
    let scalar = |o: &Operand| match *o {
        Operand::SIMDRegister(Size::D, n) => Some((n, 64)),
        Operand::SIMDRegister(Size::S, n) => Some((n, 32)),
        _ => None,
    };
    from.iter().filter_map(scalar).collect()
}

// The general registers an instruction adds up to an address: bases and indexes.
pub fn address(i: &Instruction) -> (u32, u32) {
    use Operand::*;
    i.operands.iter().fold((0, 0), |(base, index), o| match *o {
        RegRegOffset(n, m, ..) | RegPostIndexReg(n, m) => (base | 1 << n, index | 1 << m),
        RegPreIndex(n, ..) | RegPostIndex(n, _) => (base | 1 << n, index),
        Register(_, n) if matches!(i.opcode, Opcode::SYS(_)) => (base | 1 << n, index),
        _ => (base, index),
    })
}
