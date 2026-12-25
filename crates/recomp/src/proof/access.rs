// The access kind an A64 load, store or barrier takes in the emitted C: a sequentially consistent atomic, a fence, or
// a plain access. The masks are encoding groups: exclusive and ordered, LSE with LDAPR, LDAPUR with STLUR. `named`
// marks a plain access the source makes through std::atomic.
pub fn atomic(word: u64, named: bool) -> bool {
    (word & 0x3f00_0000 == 0x0800_0000)
        | (word & 0x3f20_0c00 == 0x3820_0000)
        | (word & 0x3f20_0c00 == 0x1900_0000)
        | named
}

// DMB and DSB
pub fn fence(word: u64) -> bool {
    word & 0xffff_f0df == 0xd503_309f
}
