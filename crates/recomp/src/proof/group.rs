// Every live register bank starts at a multiple of SIZE.
macro_rules! formula {
    ($name:ident($n:ident), $expr:expr) => {
        pub fn $name($n: u64) -> u64 {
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

macro_rules! group {
    ($bits:literal, $mask:literal) => {
        pub const SIZE: usize = 1 << $bits;
        const _: () = assert!($mask + 1 == SIZE);

        pub fn block(n: u64) -> u64 {
            n >> $bits
        }

        formula!(slot(n), n & $mask);
        formula!(base(n), n >> $bits << $bits);
    };
}

group!(8, 255);
