use super::*;

// Offsets from the start of a prefetched object, an optional second
// pointer, and the bytes to warm in the final allocation.
type Path = (u32, Option<u32>, &'static [u32]);

fn paths(f: &F, next: u64, lo: i32, span: u32) -> &'static [Path] {
    if f.env.trace || !f.hot {
        return &[];
    }
    // Match the back edge to "sub x0, node, #link; bl update".
    let callee = || {
        let Flow::Jump(top) = flow(next, f.insts.get(&next)?.as_ref()?) else {
            return None;
        };
        let sub = f.insts.get(&top)?.as_ref()?;
        if sub.opcode != SUB
            || !matches!(sub.operands[0], RegisterOrSP(SizeCode::X, 0))
            || imm(&sub.operands[2])? as i64 != -i64::from(lo)
        {
            return None;
        }
        let call = f.insts.get(&(top + 4))?.as_ref()?;
        match (call.opcode, call.operands[0]) {
            (BL, PCOffset(off)) => Some((top + 4).wrapping_add_signed(off)),
            _ => None,
        }
    };
    let Some(entry) = callee() else { return &[] };
    let target = |name: &str| {
        f.env
            .p
            .names
            .get(name)
            .is_some_and(|set| set.contains(&entry))
    };
    match span {
        768 if target("_ZN6Boiler6updateEv") => &[(744, Some(32), &[24, 96])],
        512 if target("_ZN9Generator6updateEv") => &[(384, None, &[24]), (480, Some(168), &[24])],
        896 if target("_ZN4Pump6updateEv") => &[
            (504, None, &[0]),
            (520, None, &[0, 152, 288]),
            (600, None, &[408]),
        ],
        _ => &[],
    }
}

// A hint may be stale even when its source was in bounds. Each pointer
// is used only for further guarded reads. No value reaches the callback.
fn follow(out: &mut String, base: &str, link: Option<u32>, bytes: &[u32]) {
    let span = link.map_or_else(|| *bytes.iter().max().unwrap(), |off| off + 7);
    let range = crate::prefetch::condition!();
    let aligned = crate::prefetch::aligned!();
    write!(out, " {{ u64 base_ = {base}, span_ = {span}, last_ = base_ + span_; if ({range} && {aligned}) {{").unwrap();
    if let Some(off) = link {
        assert_eq!(off % 8, 0);
        write!(
            out,
            " u64 inner_ = __atomic_load_n((volatile u64 *)M(base_ + {off}), __ATOMIC_RELAXED);"
        )
        .unwrap();
        follow(out, "inner_", None, bytes);
    } else {
        for off in bytes {
            write!(
                out,
                " (void)__atomic_load_n((volatile u8 *)M(base_) + {off}, __ATOMIC_RELAXED);"
            )
            .unwrap();
        }
    }
    out.push_str(" } }");
}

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
        let refs = paths(f, addrs[end - 1] + 4, lo, span as u32);
        if !refs.is_empty() {
            site.main.push_str(" u64 base_ = first_;");
        }
        for (i, &(off, _, _)) in refs.iter().enumerate() {
            assert!(off.is_multiple_of(8) && off + 7 <= span as u32);
            let aligned = crate::prefetch::aligned!();
            write!(site.main, " u64 ref{i}_ = {aligned} ? __atomic_load_n((volatile u64 *)M(base_ + {off}), __ATOMIC_RELAXED) : 0;").unwrap();
        }
        for offset in (0..=span).step_by(64) {
            write!(
                site.main,
                " (void)__atomic_load_n((volatile u8 *)M(first_) + {offset}, __ATOMIC_RELAXED);"
            )
            .unwrap();
        }
        for (i, &(_, link, bytes)) in refs.iter().enumerate() {
            follow(&mut site.main, &format!("ref{i}_"), link, bytes);
        }
        site.main.push_str(" } }");
        start = end;
    }
}
