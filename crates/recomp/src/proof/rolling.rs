// The profiler and the generated allocator use one unsigned expression.
macro_rules! history {
    ($old:ident, $outgoing:ident, $incoming:ident, $next:expr) => {
        #[expect(clippy::manual_rotate, reason = "shared with emitted C++")]
        pub fn roll($old: u64, $outgoing: u64, $incoming: u64) -> u64 {
            $next
        }
        macro_rules! condition {
            () => {
                stringify!($next)
            };
        }
        pub(crate) use condition;
    };
}

// The oldest of 32 events rotates by 160 bits, or 32 modulo 64.
history!(
    old,
    outgoing,
    incoming,
    ((old << 5) | (old >> 59)) ^ ((outgoing << 32) | (outgoing >> 32)) ^ incoming
);
