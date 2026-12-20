// Each slab has 512 prefixes, then the corresponding 512 suffixes.
pub fn offset(index: u32) -> u32 {
    ((index >> 9) << 18) | ((index & 511) << 8)
}

pub fn index(offset: u32) -> u32 {
    ((offset >> 18) << 9) | ((offset & 0x1ffff) >> 8)
}
