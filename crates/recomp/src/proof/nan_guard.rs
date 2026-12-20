// Each bit names a scalar arithmetic result, even when a register is reused.
// A NaN in either input propagates to the result, so one check covers both.
pub fn sinks(pending: u64, inputs: u64, result: u64) -> u64 {
    (pending & !inputs) | result
}
