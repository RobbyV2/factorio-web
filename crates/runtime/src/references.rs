// A save stores the references to active entities after their constructors.
// Read only the trailing level blocks, on a separate descriptor. This is an
// allocation hint. The regular loader remains responsible for the save.
use crate::fs;
use alloc::vec::Vec;
use core::ffi::c_char;
use miniz_oxide::inflate::decompress_slice_iter_to_slice;

const BLOCK: usize = 1 << 20;
const MAX_BLOCKS: usize = 16;

fn word(bytes: &[u8], i: usize) -> usize {
    u16::from_le_bytes(bytes[i..i + 2].try_into().unwrap()) as usize
}

fn dword(bytes: &[u8], i: usize) -> usize {
    u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()) as usize
}

fn buffer<T: Default + Copy>(len: usize) -> Option<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(len).ok()?;
    v.resize(len, T::default());
    Some(v)
}

struct Archive {
    fd: i32,
    size: usize,
}

struct Block {
    number: usize,
    offset: usize,
    length: usize,
    name: core::ops::Range<usize>,
}

impl Archive {
    fn read(&self, mut at: usize, mut dst: &mut [u8]) -> Option<()> {
        if at.checked_add(dst.len())? > self.size {
            return None;
        }
        while !dst.is_empty() {
            let n = fs::read(self.fd, dst, Some(at as i64)).ok()?;
            if n == 0 {
                return None;
            }
            at += n;
            dst = &mut dst[n..];
        }
        Some(())
    }

    // Only single-disk ZIPs with stored, numbered level.datN members.
    // The order of members in the central directory can differ from N.
    fn blocks(&self) -> Option<(Vec<u8>, Vec<Block>)> {
        if !(22..=u32::MAX as usize).contains(&self.size) {
            return None;
        }
        let mut tail = buffer(self.size.min(65535 + 22))?;
        let base = self.size - tail.len();
        self.read(base, &mut tail)?;
        let end = (0..=tail.len() - 22).rev().find(|&i| {
            dword(&tail, i) == 0x06054b50 && i + 22 + word(&tail, i + 20) == tail.len()
        })?;
        let count = word(&tail, end + 10);
        let size = dword(&tail, end + 12);
        let start = dword(&tail, end + 16);
        if count > 16384
            || count != word(&tail, end + 8)
            || dword(&tail, end + 4) != 0
            || start.checked_add(size)? != base + end
            || size > 4 * BLOCK
        {
            return None;
        }
        let mut directory = buffer(size)?;
        self.read(start, &mut directory)?;
        let mut dir = directory.as_slice();
        let mut blocks = Vec::new();
        blocks.try_reserve_exact(count).ok()?;
        let mut root = None;
        for _ in 0..count {
            let h = dir.get(..46)?;
            if dword(h, 0) != 0x02014b50 || word(h, 34) != 0 {
                return None;
            }
            let last = 46 + word(h, 28);
            let at = size - dir.len();
            let name = dir.get(46..last)?;
            dir = dir.get(last + word(h, 30) + word(h, 32)..)?;
            let (folder, file) =
                name.split_at(name.iter().rposition(|&x| x == b'/').map_or(0, |i| i + 1));
            let Some(s) = file.strip_prefix(b"level.dat") else {
                continue;
            };
            if s.is_empty() || !s.iter().all(u8::is_ascii_digit) {
                continue;
            }
            if s.len() > 5 || *root.get_or_insert(folder) != folder {
                return None;
            }
            let i = s
                .iter()
                .fold(0usize, |x, &b| x * 10 + usize::from(b - b'0'));
            let len = dword(h, 20);
            if i >= count
                || word(h, 8) & 1 != 0
                || word(h, 10) != 0
                || len != dword(h, 24)
                || !(1..=2 * BLOCK).contains(&len)
            {
                return None;
            }
            blocks.push(Block {
                number: i,
                offset: dword(h, 42),
                length: len,
                name: at + 46..at + last,
            });
        }
        blocks.sort_unstable_by_key(|b| b.number);
        if !dir.is_empty() || blocks.iter().enumerate().any(|(i, b)| b.number != i) {
            return None;
        }
        Some((directory, blocks))
    }

    fn references(&self) -> Option<Vec<u32>> {
        let (directory, blocks) = self.blocks()?;
        let mut src = buffer(blocks.iter().map(|b| b.length.max(b.name.len())).max()?)?;
        let mut parts: Vec<Vec<u8>> = Vec::new();
        parts.try_reserve_exact(MAX_BLOCKS).ok()?;
        let mut total = 0;
        for block in blocks.iter().rev().take(MAX_BLOCKS) {
            let (pos, len) = (block.offset, block.length);
            let mut header = [0; 30];
            self.read(pos, &mut header)?;
            let flags = word(&header, 6);
            if dword(&header, 0) != 0x04034b50
                || word(&header, 8) != 0
                || flags & 1 != 0
                || word(&header, 26) != block.name.len()
                || (flags & 8 == 0 && (dword(&header, 18) != len || dword(&header, 22) != len))
            {
                return None;
            }
            let name = &mut src[..block.name.len()];
            self.read(pos + 30, name)?;
            if name != &directory[block.name.clone()] {
                return None;
            }
            let offset = pos.checked_add(30 + word(&header, 26) + word(&header, 28))?;
            self.read(offset, &mut src[..len])?;
            let mut data = buffer(BLOCK + 9)?;
            let n = decompress_slice_iter_to_slice(
                &mut data[..BLOCK],
                core::iter::once(&src[..len]),
                true,
                false,
            )
            .ok()?;
            if n == 0 || (!parts.is_empty() && n != BLOCK) {
                return None;
            }
            total += n;
            // Two five-byte counts can straddle a block boundary.
            let overlap = parts.last().map_or(0, |p| p.len().min(9));
            if let Some(next) = parts.last() {
                data[n..n + overlap].copy_from_slice(&next[..overlap]);
            }
            let header = data[..n + overlap]
                .windows(10)
                .enumerate()
                .find_map(|(i, b)| {
                    if b[0] != 255 || b[5] != 255 {
                        return None;
                    }
                    let max = dword(b, 1);
                    let words = dword(b, 6);
                    ((255..=32 * BLOCK).contains(&max)
                        && (255..=MAX_BLOCKS * BLOCK / 4).contains(&words)
                        && total - i - 10 == 4 * words)
                        .then_some((i + 10, max, words))
                });
            data.truncate(n);
            parts.push(data);
            if let Some((skip, max, words)) = header {
                return decode(&parts, skip, max, words);
            }
        }
        None
    }
}

fn decode(parts: &[Vec<u8>], mut skip: usize, max: usize, words: usize) -> Option<Vec<u32>> {
    let mut result = buffer::<u32>(words + 2)?;
    result[0] = max as u32;
    result[1] = words as u32;
    // Stored u32 IDs are little endian and often split across blocks.
    let mut out = unsafe {
        core::slice::from_raw_parts_mut(result.as_mut_ptr().add(2).cast::<u8>(), words * 4)
    };
    for part in parts.iter().rev() {
        if skip >= part.len() {
            skip -= part.len();
            continue;
        }
        let data = &part[skip..];
        skip = 0;
        let (dst, rest) = out.split_at_mut_checked(data.len())?;
        dst.copy_from_slice(data);
        out = rest;
    }
    if !out.is_empty() || !result[2..].iter().all(|&id| id != 0 && id <= max as u32) {
        return None;
    }
    Some(result)
}

// The caller owns the result. Heap uses the same aligned allocator and
// free as the placement code, so no extra copy of the table is necessary.
#[unsafe(no_mangle)]
unsafe extern "C" fn entity_references(path: *const c_char) -> *mut u32 {
    let fd = unsafe { fs::sys::open(path, 0, 0) };
    if fd < 0 {
        return core::ptr::null_mut();
    }
    let size = unsafe { fs::sys::lseek(fd, 0, 2) };
    let result = usize::try_from(size)
        .ok()
        .and_then(|size| Archive { fd, size }.references());
    unsafe { fs::sys::close(fd) };
    match result {
        Some(mut v) => {
            let p = v.as_mut_ptr();
            core::mem::forget(v);
            p
        }
        None => core::ptr::null_mut(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, vec};
    use miniz_oxide::deflate::compress_to_vec_zlib;
    use std::{fs::File, io::Write, os::fd::AsRawFd};

    // Store the zlib blocks in reverse order to exercise the numbered lookup.
    fn zip(parts: &[&[u8]]) -> Vec<u8> {
        let mut file = Vec::new();
        let mut dir = Vec::new();
        for (i, part) in parts.iter().enumerate().rev() {
            let data = compress_to_vec_zlib(part, 1);
            let name = format!("world/level.dat{i}");
            let size = (data.len() as u32).to_le_bytes();
            let mut crc = !0u32;
            for &byte in &data {
                crc ^= u32::from(byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb88320 * (crc & 1));
                }
            }
            let mut local = [0; 30];
            local[..5].copy_from_slice(b"PK\x03\x04\x14");
            local[14..18].copy_from_slice(&(!crc).to_le_bytes());
            local[18..22].copy_from_slice(&size);
            local[22..26].copy_from_slice(&size);
            local[26] = name.len() as u8;
            let mut entry = [0; 46];
            entry[..5].copy_from_slice(b"PK\x01\x02\x14");
            entry[6..30].copy_from_slice(&local[4..28]);
            entry[42..].copy_from_slice(&(file.len() as u32).to_le_bytes());
            dir.extend(entry);
            dir.extend(name.bytes());
            file.extend(local);
            file.extend(name.bytes());
            file.extend(data);
        }
        let mut end = [0; 22];
        end[..4].copy_from_slice(b"PK\x05\x06");
        end[8] = parts.len() as u8;
        end[10] = end[8];
        end[12..16].copy_from_slice(&(dir.len() as u32).to_le_bytes());
        end[16..20].copy_from_slice(&(file.len() as u32).to_le_bytes());
        file.extend(dir);
        file.extend(end);
        file
    }

    fn read(bytes: &[u8]) -> Option<Vec<u32>> {
        let pid = std::process::id();
        let tid = std::thread::current().id();
        let path = std::env::temp_dir().join(format!("runtime-refs-{pid}-{tid:?}"));
        let mut file = File::create_new(&path).unwrap();
        std::fs::remove_file(path).unwrap();
        file.write_all(bytes).unwrap();
        let fd = file.as_raw_fd();
        let size = bytes.len();
        Archive { fd, size }.references()
    }

    fn table() -> Vec<u8> {
        let mut bytes = vec![255, 254, 1, 0, 0, 255, 255, 0, 0, 0];
        bytes.extend((2u32..=510).step_by(2).flat_map(u32::to_le_bytes));
        bytes
    }

    #[test]
    fn counts_and_ids_cross_blocks() {
        let bytes = table();
        let mut expected = vec![510, 255];
        expected.extend((2..=510).step_by(2));
        for split in [1, 9, 11, 513] {
            let mut first = vec![0; BLOCK];
            first[BLOCK - split..].copy_from_slice(&bytes[..split]);
            assert_eq!(read(&zip(&[&first, &bytes[split..]])).unwrap(), expected);
        }
    }

    #[test]
    fn invalid_zip_or_table() {
        let mut bytes = zip(&[&table()]);
        assert!(read(&bytes).is_some());
        let end = bytes.len() - 22;
        let dir = dword(&bytes, end + 16);
        for i in [
            0,
            6,
            8,
            18,
            22,
            26,
            30,
            dir,
            dir + 10,
            dir + 24,
            dir + 34,
            end + 8,
            end + 16,
        ] {
            bytes[i] ^= 1;
            assert_eq!(read(&bytes), None, "offset {i}");
            bytes[i] ^= 1;
        }
        assert_eq!(read(&bytes[..end + 21]), None);
        assert_eq!(read(&zip(&[&table()[..1029]])), None);
    }

    #[test]
    fn rejects_invalid_ids_and_lengths() {
        assert_eq!(decode(&[vec![0; 4]], 0, 1, 1), None);
        assert_eq!(decode(&[vec![2, 0, 0, 0]], 0, 1, 1), None);
        assert_eq!(decode(&[vec![1, 0, 0, 0]], 0, 1, 1), Some(vec![1, 1, 1]));
        assert_eq!(decode(&[vec![1, 0, 0]], 0, 1, 1), None);
        assert_eq!(decode(&[vec![1, 0, 0, 0, 0]], 0, 1, 1), None);
    }
}
