// An argument passed directly or a register unused by the leaf needs a store only for later observers.
pub fn leaf_stores(kept: u64, bypass: u64, later: u64) -> u64 {
    kept & (!bypass | later)
}

// Registers missing from a proposed liveness solution on one control-flow edge.
pub fn missing(read: u64, killed: u64, successor: u64, live: u64) -> u64 {
    (read | (successor & !killed)) & !live
}
