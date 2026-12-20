// An inverse epilogue restores the entry values. Only changed live outputs need publishing.
pub fn residual(written: u64, restored: u64, observed: u64) -> u64 {
    written & !restored & observed
}
