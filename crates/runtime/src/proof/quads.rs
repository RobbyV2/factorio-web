// Six u32 indices cover four vertices. At a quad boundary each vertex accounts for six bytes.
pub fn vertex_boundary(bytes: u64) -> u64 {
    bytes / 6
}
