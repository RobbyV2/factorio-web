// Share the unsigned expressions with the generated lookup. The Rust
// builder widens the product before taking the low 32 bits.
macro_rules! formula {
    ($name:ident($($arg:ident),+): $input:ty => $output:ty, $expr:expr $(, widen $wide:ident)?) => {
        pub fn $name($($arg: $input),+) -> $output {
            $(let $wide = $wide as u64;)?
            $expr as $output
        }
        macro_rules! calculation {
            () => {
                stringify!($expr)
            };
        }
        pub(crate) use calculation as $name;
    };
}

// The odd multiplier preserves the complete guest word address.
formula!(hash(address): u32 => u32, (address >> 2) * 0x9e3779b1, widen address);
formula!(slot(mixed, mask): u32 => u32, mixed & mask);
formula!(tag(mixed, shift): u32 => u32, mixed >> shift);

// Compare before narrowing. A callback can share the guest address's low word.
formula!(selects(target, address): u64 => bool, target == address);
