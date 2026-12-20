use alloc::vec::Vec;
use core::ops::Range;

use crate::proof::{batch, quads::vertex_boundary};

// Each complete group of six u32 indices spans four consecutive vertices. Check the
// buffer once at upload. A write invalidates the prefix from its first changed byte.
#[derive(Clone, Copy, Default)]
pub(crate) struct Quads(usize);

impl Quads {
    pub fn uploaded(bytes: &[u8]) -> Self {
        let mut end = 0;
        for (i, group) in bytes.as_chunks::<24>().0.iter().enumerate() {
            let Ok(v) = u32::try_from(4 * i) else { break };
            let expected = [v, v + 1, v + 2, v + 2, v + 1, v + 3].map(u32::to_le_bytes);
            if group != expected.as_flattened() {
                break;
            }
            end += 24;
        }
        Self(end)
    }

    pub fn invalidate(&mut self, at: usize) {
        self.0 = self.0.min(at);
    }

    // Only a verified quad prefix permits concatenating the original indices.
    pub fn range(&self, at: usize, count: usize) -> Option<Range<usize>> {
        let end = count.checked_mul(4)?.checked_add(at)?;
        if count == 0 || end > self.0 || !at.is_multiple_of(24) || !count.is_multiple_of(6) {
            return None;
        }
        Some(vertex_boundary(at as u64) as usize..vertex_boundary(end as u64) as usize)
    }

    pub fn vertices(
        &self,
        data: &[u8],
        width: usize,
        at: usize,
        count: usize,
    ) -> Option<Range<usize>> {
        let end = count.checked_mul(width)?.checked_add(at)?;
        let bytes = data.get(at..end)?;
        if count == 0 {
            return Some(0..0);
        }
        if width == 4
            && let Some(span) = self.range(at, count)
        {
            return Some(span);
        }
        let bounds = |(lo, hi): (usize, usize), i: usize| (lo.min(i), hi.max(i));
        let init = (usize::MAX, 0);
        let (lo, hi) = match width {
            1 => bytes.iter().map(|&b| b as usize).fold(init, bounds),
            2 => bytes
                .as_chunks::<2>()
                .0
                .iter()
                .map(|b| u16::from_le_bytes(*b) as usize)
                .fold(init, bounds),
            4 => bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|b| u32::from_le_bytes(*b) as usize)
                .fold(init, bounds),
            _ => return None,
        };
        Some(lo..hi.saturating_add(1))
    }
}

#[derive(Default)]
pub(crate) struct SpriteRun {
    pub textures: [u32; 2],
    pub vertices: Range<usize>,
    pub slots: Vec<u8>,
}

impl SpriteRun {
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn clear(&mut self) {
        self.slots.clear();
        self.vertices = 0..0;
        self.textures = [0; 2];
    }

    pub fn push(&mut self, texture: u32, vertices: Range<usize>) -> bool {
        if vertices.is_empty()
            || !vertices.start.is_multiple_of(4)
            || !vertices.end.is_multiple_of(4)
            || vertices.end > i32::MAX as usize
        {
            return false;
        }
        let quads = vertices.len() / 4;
        let count = self.slots.len() + quads;
        if count > i32::MAX as usize / 6 || self.slots.try_reserve(quads).is_err() {
            return false;
        }
        let slot = if self.is_empty() {
            self.vertices.start = vertices.start;
            self.textures = [texture; 2];
            0
        } else {
            let [a, b] = self.textures;
            let pick = batch::slot(a, b, texture, self.vertices.end != vertices.start);
            if pick == 2 {
                return false;
            }
            self.textures[pick as usize] = texture;
            pick as u8
        };
        self.vertices.end = vertices.end;
        self.slots.resize(count, slot);
        true
    }

    // Tag only the upload copy. The game's shadow retains the original flags.
    pub fn tag(&self, bytes: &mut [u8]) {
        let (quads, tail) = bytes.as_chunks_mut::<96>();
        assert!(tail.is_empty() && quads.len() == self.slots.len());
        for (q, &slot) in quads.iter_mut().zip(&self.slots) {
            for i in [20, 44, 68, 92] {
                q[i] = batch::tag(q[i], slot);
            }
        }
    }
}

// Disjoint dirty intervals. A draw may consume just the middle of a mapped buffer.
#[derive(Default)]
pub(crate) struct Pending(Vec<Range<usize>>);

impl Pending {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn mark(&mut self, range: Range<usize>) {
        if range.is_empty() {
            return;
        }
        let i = self.0.partition_point(|r| r.end < range.start);
        let j = self.0.partition_point(|r| r.start <= range.end);
        if i == j {
            self.0.insert(i, range);
        } else {
            self.0[i] = self.0[i].start.min(range.start)..self.0[j - 1].end.max(range.end);
            self.0.drain(i + 1..j);
        }
    }

    // Send all dirty bytes a draw needs in one upload. Gaps inside that span already match the shadow.
    pub fn take(&mut self, range: Range<usize>) -> Option<Range<usize>> {
        let i = self.0.partition_point(|r| r.end <= range.start);
        let j = self.0.partition_point(|r| r.start < range.end);
        if i >= j || range.is_empty() {
            return None;
        }
        let start = self.0[i].start;
        let end = self.0[j - 1].end;
        let from = start.max(range.start);
        let to = end.min(range.end);
        if start == from && to == end {
            self.0.drain(i..j);
        } else {
            self.0.drain(i + 1..j);
            self.0[i] = if start < from { start..from } else { to..end };
            if start < from && to < end {
                self.0.insert(i + 1, to..end);
            }
        }
        Some(from..to)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_draws_match_full_scan() {
        let mut data: Vec<u8> = (0..8u32)
            .flat_map(|q| [0, 1, 2, 2, 1, 3].map(|i| (q * 4 + i).to_le_bytes()))
            .flatten()
            .collect();
        let mut quads = Quads::uploaded(&data);
        assert_eq!(quads.0, data.len());
        for change in [None, Some(97), Some(0)] {
            if let Some(i) = change {
                data[i] = 99;
                quads.invalidate(i);
            }
            for width in [1, 2, 4] {
                for at in (0..data.len()).step_by(width) {
                    for count in 0..=(data.len() - at) / width {
                        let indices = data[at..at + width * count]
                            .chunks_exact(width)
                            .map(|b| b.iter().rev().fold(0usize, |v, &b| v << 8 | b as usize));
                        let want = match (indices.clone().min(), indices.max()) {
                            (Some(lo), Some(hi)) => lo..hi + 1,
                            _ => 0..0,
                        };
                        assert_eq!(quads.vertices(&data, width, at, count), Some(want));
                    }
                }
            }
        }
        assert_eq!(Quads::uploaded(&data).0, 0);
        assert_eq!(quads.vertices(&data, 4, 24, usize::MAX), None);
        assert_eq!(quads.vertices(&data, 4, data.len(), 1), None);
    }

    #[test]
    fn only_whole_verified_quads_can_merge() {
        let mut q = Quads(96);
        assert_eq!(q.range(24, 18), Some(4..16));
        for (at, count) in [
            (0, 0),
            (4, 6),
            (0, 7),
            (72, 12),
            (0, usize::MAX),
            (usize::MAX, 6),
        ] {
            assert_eq!(q.range(at, count), None);
        }
        q.invalidate(95);
        assert_eq!(q.range(72, 6), None);
        assert_eq!(q.range(24, 12), Some(4..12));
    }

    #[test]
    fn sprite_cuts_preserve_the_previous_run() {
        let mut run = SpriteRun::default();
        assert!(run.is_empty());
        for vertices in [4..4, 1..5, 4..9, 0..(i32::MAX as usize / 6 + 1) * 4] {
            assert!(!run.push(2, vertices));
        }
        assert!(run.push(0, 8..16));
        assert_eq!(run.textures, [0, 0]);
        assert!(!run.push(8, 12..16));
        assert!(!run.push(8, 20..24));
        assert!(run.push(u32::MAX, 16..20));
        assert!(!run.push(8, 20..24));
        assert!(run.push(0, 20..24));
        assert_eq!(run.vertices, 8..24);
        assert_eq!(run.textures, [0, u32::MAX]);
        assert_eq!(run.slots, [0, 0, 1, 0]);
        run.clear();
        assert!(run.is_empty());
        assert!(run.push(8, 0..4));
        assert_eq!(run.textures, [8, 8]);
        assert_eq!(run.vertices, 0..4);
        assert_eq!(run.slots, [0]);
    }

    #[test]
    fn sprite_upload_only_changes_the_selector_bit() {
        let mut run = SpriteRun::default();
        assert!(run.push(1, 4..8));
        assert!(run.push(2, 8..16));
        assert!(run.push(1, 16..20));
        let mut bytes = [0; 4 * 96];
        for flags in 0..=u8::MAX {
            bytes.fill(flags);
            run.tag(&mut bytes);
            for (i, &byte) in bytes.iter().enumerate() {
                let expected = match (i % 24, i / 96) {
                    (20, 1 | 2) => flags | 0x40,
                    (20, _) => flags & !0x40,
                    _ => flags,
                };
                assert_eq!(byte, expected);
            }
        }
    }

    #[test]
    fn partial_uploads_match_dirty_bytes() {
        let mut dirty = [false; 128];
        let mut pending = Pending::default();
        let mut rng = crate::test::Rng(37);
        for _ in 0..10000 {
            let [a, b] = [(); 2].map(|_| rng.next() as usize % 129);
            let range = a.min(b)..a.max(b);
            if rng.next() & 1 == 0 {
                pending.mark(range.clone());
                dirty[range].fill(true);
            } else {
                let mut want = range.clone().filter(|&i| dirty[i]);
                let span = want
                    .next()
                    .map(|first| first..want.next_back().unwrap_or(first) + 1);
                assert_eq!(pending.take(range.clone()), span);
                dirty[range].fill(false);
            }
            assert_eq!(pending.is_empty(), !dirty.contains(&true));
        }
        pending.clear();
        assert!(pending.is_empty());
    }
}
