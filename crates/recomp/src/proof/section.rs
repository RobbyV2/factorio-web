// The length prefix of a WebAssembly section, seven bits a byte. The top bit says that another byte follows.
pub fn byte(value: u64) -> u64 {
    if value < 128 {
        value
    } else {
        value & 127 | 128
    }
}

pub fn rest(value: u64) -> u64 {
    value >> 7
}
