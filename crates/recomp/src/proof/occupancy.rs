// The generated C++ uses the same expressions as the verified Rust functions.
macro_rules! formula {
    ($name:ident($($arg:ident: $ty:ty),+) -> $result:ty, $expr:expr) => {
        pub fn $name($($arg: $ty),+) -> $result {
            $expr
        }
        macro_rules! calculation {
            () => {
                stringify!($expr)
            };
        }
        pub(crate) use calculation as $name;
    };
}

// Both compilers fold (0xffffffff >> 31) to unsigned one. Slot 31 stays unsigned.
formula!(
    attempted(mask: u32, slot: u32) -> bool,
    (mask & ((0xffffffff >> 31) << slot)) != 0
);
formula!(
    mark(mask: u32, slot: u32) -> u32,
    mask | ((0xffffffff >> 31) << slot)
);
formula!(
    admit(charge: u64, available: u64) -> bool,
    charge <= available
);
