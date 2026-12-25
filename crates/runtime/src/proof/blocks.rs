pub fn direct(bytes: u64, low: u64) -> u64 {
    bytes & !low
}
