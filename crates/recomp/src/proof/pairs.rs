// Pair x0..x17 from the first argument, x19..x28 from the first saved register.
// Both lanes must be requested and allowed.
pub fn pairs(requested: u64, allowed: u64) -> u64 {
    requested & (requested >> 1) & allowed & (allowed >> 1) & 0x2aa9_5555
}
