// The two operands are biased signed coordinates, zero-extended to u64.
macro_rules! guard {
    ($x:ident, $end:ident, $test:expr) => {
        pub fn advance($x: u64, $end: u64) -> bool {
            $test
        }
        macro_rules! condition {
            () => {
                stringify!($test)
            };
        }
        pub(crate) use condition;
    };
}

guard!(axis_, bound_, axis_ < bound_ && (axis_ & 31) < 31);
