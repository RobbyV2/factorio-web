// The C caller passes (i64)(i32)x11 + 64 and (i32)x2.
macro_rules! guard {
    ($x:ident, $end:ident, $test:expr) => {
        pub fn advance($x: i64, $end: i64) -> bool {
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

guard!(axis_, bound_, axis_ <= bound_);
