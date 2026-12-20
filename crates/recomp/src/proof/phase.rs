// The caller compares the signed fixed-point positions.
macro_rules! guard {
    ($x:ident, $end:ident, $test:expr) => {
        pub fn second_axis($x: i32, $end: i32) -> bool {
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

guard!(minimum_, current_, minimum_ <= current_);
