// The repeated first ID encodes an unoccupied second slot.
pub fn slot(first: u32, second: u32, texture: u32, cut: bool) -> u32 {
    if cut {
        2
    } else if texture == first {
        0
    } else if first == second || texture == second {
        1
    } else {
        2
    }
}

pub fn tag(flags: u8, slot: u8) -> u8 {
    (flags & !0x40) | (slot << 6)
}
