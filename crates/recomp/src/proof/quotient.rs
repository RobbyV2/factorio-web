// Rounding the scaled reciprocal up cannot carry into the next quotient.
pub fn exact(multiplier: u64, divisor: u64, shift: u32) -> bool {
    if shift >= 64 {
        return false;
    }
    let unit = 1u128 << shift;
    let scale = unit << 64;
    let product = multiplier as u128 * divisor as u128;
    scale <= product && product <= scale + unit
}
