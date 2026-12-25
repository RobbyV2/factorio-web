// A Wasm access adds its offset without wrapping. Guest memory starts at 0x1000000, so an offset up to there cannot have
// carried a base below zero past the end of the address space.
pub const fn folds(offset: u64) -> bool {
    offset <= 0x100_0000
}
