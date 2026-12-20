// Share the unsigned expressions with the generated memory hints.
macro_rules! guard {
    ($name:ident($($arg:ident),+), $emit:ident, $test:expr) => {
        pub fn $name($($arg: u64),+) -> bool {
            $test
        }
        macro_rules! expression {
            () => {
                stringify!($test)
            };
        }
        pub(crate) use expression as $emit;
    };
}

// A strict lower bound excludes null and wrapping runs. Count pages to
// represent the upper bound even for a full memory64.
guard!(
    readable(last_, span_, pages_),
    condition,
    span_ < last_ && (last_ >> 16) < pages_
);

// Wasm atomics also require natural alignment.
guard!(aligned(base_), aligned, (base_ & 7) == 0);
