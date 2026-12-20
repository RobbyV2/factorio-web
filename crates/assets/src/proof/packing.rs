// Greedily extend the longest admissible prefix without overflowing the sum.
pub fn fits(used: u64, size: u64, limit: u64) -> bool {
    used <= limit && size <= limit - used
}
