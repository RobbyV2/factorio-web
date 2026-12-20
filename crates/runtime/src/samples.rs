use crate::{Lock, addr, slots};
use core::mem::MaybeUninit;

const COUNT: usize = 4096;
const BLOCK: usize = 256;
pub(crate) const RING: u64 = 128 << 10;
const BYTES: usize = COUNT * 2 * BLOCK;

// Memory-backed adapters never access the streaming ring. Interleave their
// two live ends at the original displacement, including padding and locks.
#[repr(C, align(16))]
struct Arena([u8; BYTES]);
static mut ARENA: MaybeUninit<Arena> = MaybeUninit::uninit();
static AVAILABLE: Lock<[u64; COUNT / 64]> = Lock::new([!0; COUNT / 64]);

fn base() -> u64 {
    addr(&raw const ARENA)
}

pub(crate) fn pack(old: u64) -> Option<u64> {
    let index = AVAILABLE.with(|bits| {
        let i = bits.iter().position(|&word| word != 0)?;
        let bit = bits[i].trailing_zeros();
        bits[i] &= bits[i] - 1;
        Some(i as u32 * 64 + bit)
    })?;
    let new = base() + u64::from(slots::offset(index));
    for delta in [0, RING] {
        let src = (old + delta) as usize as *const MaybeUninit<u8>;
        let dst = (new + delta) as usize as *mut MaybeUninit<u8>;
        unsafe { src.copy_to_nonoverlapping(dst, BLOCK) };
    }
    Some(new)
}

pub(crate) fn release(p: u64) -> bool {
    let offset = p.wrapping_sub(base());
    if offset >= BYTES as u64 {
        return false;
    }
    assert!(offset.is_multiple_of(BLOCK as u64) && offset & RING == 0);
    let i = slots::index(offset as u32) as usize;
    AVAILABLE.with(|bits| {
        let mask = 1 << (i % 64);
        assert_eq!(bits[i / 64] & mask, 0);
        bits[i / 64] |= mask;
    });
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{rd, wr};
    use std::vec;

    #[test]
    fn independent_ends_and_reuse() {
        let mut source = vec![0u8; RING as usize + BLOCK];
        let old = addr(source.as_mut_ptr());
        assert!(!release(old));
        let mut records = vec![];
        for i in 0..COUNT {
            wr(old, i);
            wr(old + RING + 248, !i);
            let p = pack(old).unwrap();
            assert!(p.is_multiple_of(16));
            records.push(p);
        }
        assert_eq!(pack(old), None);
        for (i, &p) in records.iter().enumerate().rev() {
            assert_eq!(rd::<usize>(p), i);
            assert_eq!(rd::<usize>(p + RING + 248), !i);
            assert!(release(p));
            assert_eq!(pack(old), Some(p));
        }
        for p in records {
            assert!(release(p));
        }
    }
}
