// The unsigned reinterpretation includes a pair of saturated -32768 lanes.
macro_rules! guard {
    ($threshold:ident, $sum:ident, $test:expr) => {
        pub fn reject($threshold: u64, $sum: u64) -> bool {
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

guard!(bound2_, sum_, bound2_ <= sum_);
