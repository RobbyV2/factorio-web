use super::*;

// Wasm lacks non-faulting prefetch. Check the entire range before issuing
// independent loads. Memory can grow after the page count is sampled.
pub(super) fn lower(f: &F, addrs: &[u64], code: &mut [Site]) {
    let hint = |a| match f.insts[&a]? {
        Instruction {
            opcode: PRFM | PRFUM,
            operands: [PrefetchOp(0), RegPreIndex(base, offset, false), ..],
        } => Some((base, offset)),
        _ => None,
    };
    let mut start = 0;
    while start < addrs.len() {
        let Some((base, lo)) = hint(addrs[start]) else {
            start += 1;
            continue;
        };
        let mut end = start + 1;
        let mut hi = lo;
        while end < addrs.len()
            && addrs[end] == addrs[end - 1] + 4
            && !f.labels.contains(&addrs[end])
            && hint(addrs[end]) == Some((base, hi + 64))
        {
            end += 1;
            hi += 64;
        }
        if end == start + 1 && !f.hot {
            start = end;
            continue;
        }
        let site = &mut code[start];
        site.used |= 1 << base;
        let reg = local(base.into());
        let span = hi - lo;
        let guard = crate::prefetch::condition!().replace("span_", &span.to_string());
        write!(
            site.main,
            "{{ u64 last_ = {reg} + {hi}; if (__builtin_expect({guard}, 1)) {{ u64 first_ = last_ - {span};"
        )
        .unwrap();
        for offset in (0..=span).step_by(64) {
            write!(
                site.main,
                " (void)__atomic_load_n((volatile u8 *)M(first_) + {offset}, __ATOMIC_RELAXED);"
            )
            .unwrap();
        }
        site.main.push_str(" } }");
        start = end;
    }
}
