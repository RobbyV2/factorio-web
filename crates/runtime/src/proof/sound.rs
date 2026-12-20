// 16 MiB per stream. A complete stereo f32 frame occupies eight bytes.
pub fn cacheable(length: u64, pcm: u64, copied: u64) -> bool {
    (length > 0)
        & (length <= 1 << 24)
        & (pcm > 0)
        & (pcm <= 1 << 24)
        & (pcm & 7 == 0)
        & (copied == pcm)
}
