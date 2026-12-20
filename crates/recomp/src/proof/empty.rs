// Apply only after validating the private frame and the 24-byte records.
macro_rules! guard {
    ($name:ident, $condition:ident, ($($arg:ident),+), $test:expr) => {
        pub fn $name($($arg: u64),+) -> bool {
            $test
        }
        macro_rules! $condition {
            () => {
                stringify!($test)
            };
        }
        pub(crate) use $condition;
    };
}

guard!(
    pair,
    pair_condition,
    (pivot_, lbits_, lptr_, rbits_, rptr_),
    (pivot_ | lbits_ | lptr_ | rbits_ | rptr_) == 0
);
guard!(insert, insert_condition, (id_, owner_), (id_ | owner_) == 0);
