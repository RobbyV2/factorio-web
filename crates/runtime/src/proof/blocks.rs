// Whole blocks for a power-of-two stream buffer. The unaligned tail stays buffered.
pub fn direct(bytes: u64, low: u64) -> u64 {
    bytes & !low
}
