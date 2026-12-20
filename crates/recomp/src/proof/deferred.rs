// Zero selects the packed NZCV. Deferred tags retain the width and operation.
pub fn tag(wide: bool, subtract: bool) -> u8 {
    4 | ((wide as u8) << 1) | subtract as u8
}
