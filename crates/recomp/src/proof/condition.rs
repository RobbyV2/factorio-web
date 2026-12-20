// Bit k is ARM condition k on the literal flags supplied by a skipped conditional compare.
// Odd conditions invert their even partner except AL and NV, which both always hold.
pub fn predicates(n: bool, z: bool, c: bool, v: bool) -> u16 {
    let ge = n == v;
    let even = z as u16
        | (c as u16) << 2
        | (n as u16) << 4
        | (v as u16) << 6
        | ((c & !z) as u16) << 8
        | (ge as u16) << 10
        | ((ge & !z) as u16) << 12;
    even | ((even ^ 0x1555) << 1) | 0xc000
}
