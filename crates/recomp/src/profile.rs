use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use yaxpeax_arm::armv8::a64::{Opcode, Operand, SizeCode};

use crate::lift::{Env, Flow, LOAD_BASE, Lifted, flow};

#[derive(Deserialize)]
struct CpuProfile {
    nodes: Vec<Node>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Node {
    id: usize,
    call_frame: Frame,
    hit_count: u32,
    #[serde(default)]
    children: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Frame {
    function_name: String,
    url: String,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Inline<'a> {
    pub body: &'a str,
    pub signature: Option<&'a str>,
}

impl<'a> Inline<'a> {
    fn parse(entry: u64, text: &'a str) -> Option<Self> {
        let header = text.lines().find(|l| !l.starts_with('#'))?;
        if header.starts_with("void f_") {
            return Some(Self {
                body: text,
                signature: None,
            });
        }
        // The public entry following the typed leaf stays in its original unit.
        let signature = header.strip_suffix(" {")?;
        let (body, wrapper) = text.split_at(text.find("\nvoid f_")? + 1);
        let ok_sig = signature.starts_with(&format!("u64 leaf_{entry:x}(Ctx *c"))
            && wrapper.starts_with(&format!(
                "void f_{entry:x}(Ctx *c) {{ c->x[0] = leaf_{entry:x}("
            ))
            || signature.starts_with(&format!("void leaf_{entry:x}(Ctx *c"))
                && wrapper.starts_with(&format!("void f_{entry:x}(Ctx *c) {{ leaf_{entry:x}("));
        (ok_sig && body.ends_with("#undef RA\n")).then_some(Self {
            body,
            signature: Some(signature),
        })
    }

    fn sites(self, caller: &str, entry: u64) -> usize {
        let Some(signature) = self.signature else {
            return caller.matches(&format!(" f_{entry:x}(c);")).count();
        };
        let sites = caller.matches(&format!("extern {signature}; ")).count();
        // Only redirect matching local declarations and their direct calls.
        if caller.matches(&format!(" leaf_{entry:x}(")).count() == 2 * sites {
            sites
        } else {
            0
        }
    }
}

#[derive(Default)]
pub(crate) struct Profile {
    pub samples: u64,
    roots: Vec<u64>,
    simulation: BTreeMap<u64, u64>,
    hits: BTreeMap<u64, u64>,
    calls: BTreeMap<u64, BTreeMap<u64, u64>>,
    lookups: BTreeMap<(u64, u64), u64>,
}

impl Profile {
    pub fn read(dir: &Path, roots: Vec<u64>) -> Result<Self> {
        let mut profile = Self {
            roots,
            ..Self::default()
        };
        for entry in fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))? {
            let path = entry?.path();
            let parse = match path.extension().and_then(|s| s.to_str()) {
                Some("cpuprofile") => Self::add,
                Some("calls") => Self::add_lookups,
                _ => continue,
            };
            parse(&mut profile, &fs::read(&path)?)
                .with_context(|| format!("reading {}", path.display()))?;
        }
        ensure!(
            profile.samples > 0,
            "no translated WebAssembly samples in {}",
            dir.display()
        );
        Ok(profile)
    }

    // calls.cpp records only the fallback. A later profile may already bypass
    // a frequent target, so retain its peak calls per tick across recordings.
    fn add_lookups(&mut self, bytes: &[u8]) -> Result<()> {
        let (head, body) = bytes
            .split_first_chunk::<8>()
            .context("missing tick count")?;
        let ticks = u64::from_le_bytes(*head);
        let (rows, tail) = body.as_chunks::<16>();
        ensure!(
            ticks != 0 && tail.is_empty() && rows.len() <= 65536,
            "invalid call profile"
        );
        for row in rows {
            let target = u64::from_le_bytes(row[..8].try_into()?);
            let pc = u64::from(u32::from_le_bytes(row[8..12].try_into()?));
            let hits = u64::from(u32::from_le_bytes(row[12..].try_into()?));
            ensure!(hits > 0, "empty call profile row");
            let Some(site) = pc.checked_sub(LOAD_BASE + 4) else {
                continue;
            };
            let Some(entry) = target.checked_sub(LOAD_BASE) else {
                continue;
            };
            let rate = hits / ticks;
            if rate >= 10 && target <= u64::from(u32::MAX) {
                let best = self.lookups.entry((site, entry)).or_default();
                *best = (*best).max(rate);
            }
        }
        Ok(())
    }

    // A direct call to the public entry saves the lookup even when the
    // target is too large to inline. Bound guard code independently of clones.
    pub fn frequent_targets(&self, env: &Env, starts: &BTreeSet<u64>) -> BTreeMap<u64, Vec<u64>> {
        let mut ranked: Vec<_> = self
            .lookups
            .iter()
            .map(|(&(site, entry), &rate)| (Reverse(rate), site, entry))
            .collect();
        ranked.sort_unstable();
        let mut targets = BTreeMap::<u64, Vec<u64>>::new();
        // Both simulation ticks and frame preparation contribute hot sites.
        let mut remaining = 1024;
        for (_, site, t) in ranked {
            // Targets passed through memory need not appear in an ELF relocation.
            // Use the entries known before cutting giant functions into pieces.
            let sampled = env.guards.get(&site);
            if sampled == Some(&t)
                || !starts.contains(&t)
                || env.imports.contains_key(&t)
                || env.decode(site).is_none_or(|i| i.opcode != Opcode::BLR)
            {
                continue;
            }
            let group = targets.entry(site).or_default();
            if group.len() + usize::from(sampled.is_some()) < 3 {
                group.push(t);
                remaining -= 1;
                if remaining == 0 {
                    break;
                }
            }
        }
        targets
    }

    // V8 numbers children after parents. Count only time spent in translated code, so time
    // parked in a worker or host function never makes its caller hot.
    fn add(&mut self, bytes: &[u8]) -> Result<()> {
        let CpuProfile { mut nodes } = serde_json::from_slice(bytes)?;
        nodes.sort_unstable_by_key(|n| Reverse(n.id));
        let mut active = BTreeSet::<usize>::new();
        if !self.roots.is_empty() {
            // Instrumented entries can have a different prefix.
            let suffixes: Vec<String> = self.roots.iter().map(|r| format!("_{r:x}")).collect();
            for n in nodes.iter().rev() {
                if suffixes
                    .iter()
                    .any(|s| n.call_frame.function_name.ends_with(s))
                    || active.contains(&n.id)
                {
                    active.extend(&n.children);
                }
            }
        }
        let mut pending = BTreeMap::new();
        for n in nodes {
            let Frame { function_name, url } = n.call_frame;
            // compileStreaming retains the response URL in browser profiles.
            let wasm = url.starts_with("wasm://")
                || url
                    .split(['?', '#'])
                    .next()
                    .is_some_and(|p| p.ends_with(".wasm"));
            let addr = function_name
                .strip_prefix("f_")
                .or_else(|| function_name.strip_prefix("leaf_"))
                .filter(|_| wasm)
                .and_then(|name| u64::from_str_radix(name, 16).ok());
            let mut inclusive = 0;
            if let Some(a) = addr {
                inclusive = u64::from(n.hit_count);
                self.samples += inclusive;
                *self.hits.entry(a).or_default() += inclusive;
                if active.contains(&n.id) {
                    *self.simulation.entry(a).or_default() += inclusive;
                }
            }
            for id in n.children {
                let (callee, count) = pending.remove(&id).context("invalid CPU profile tree")?;
                inclusive += count;
                if let (Some(a), Some(t)) = (addr, callee)
                    && a != t
                {
                    *self.calls.entry(a).or_default().entry(t).or_default() += count;
                }
            }
            ensure!(
                pending.insert(n.id, (addr, inclusive)).is_none(),
                "duplicate CPU profile node"
            );
        }
        Ok(())
    }

    // Group the most heavily sampled edges into the same C units for clang's inliner.
    pub fn order(&self, funcs: &BTreeMap<u64, Lifted>, env: &Env) -> Result<BTreeMap<u64, usize>> {
        let mut weights = Vec::new();
        for (&a, &hits) in &self.hits {
            ensure!(
                funcs.contains_key(&a) || env.imports.contains_key(&a),
                "profile contains unknown function f_{a:x}, retrain with this executable"
            );
            weights.push((hits, a, a));
        }
        for (&a, targets) in &self.calls {
            weights.extend(targets.iter().map(|(&b, &count)| (count, a, b)));
        }
        let mut order = BTreeMap::new();
        weights.sort_unstable_by_key(|&(n, a, b)| (Reverse(n), a, b));
        for (count, a, b) in weights {
            if count < self.threshold() {
                break;
            }
            for addr in [a, b] {
                if funcs.contains_key(&addr) {
                    let next = order.len();
                    order.entry(addr).or_insert(next);
                }
            }
        }
        // A tail call can hide the guarded entry from the profile. Keep the entry
        // beside the caller so the inliner still sees both.
        for (&site, &target) in &env.guards {
            if let Some((caller, _)) = env.entries.range(..=site).next_back()
                && let Some(&rank) = order.get(caller)
            {
                order.entry(target).or_insert(rank);
            }
        }
        Ok(order)
    }

    fn threshold(&self) -> u64 {
        (self.samples / 2000).max(8)
    }

    pub fn hot(&self, entry: u64) -> bool {
        self.hits
            .get(&entry)
            .is_some_and(|&hits| hits >= self.threshold())
    }

    // Specialize the busiest register users reached from the tick. Keep
    // one ordinary copy for all other threads and unpinned calls.
    pub fn registers(&self, bodies: impl Iterator<Item = (u64, usize)>) -> BTreeSet<u64> {
        let mut choices = Vec::new();
        for (a, size) in bodies {
            if let Some(&hits) = self.simulation.get(&a)
                && hits >= self.threshold()
                && size <= 256 << 10
            {
                choices.push((Reverse(hits), a, size));
            }
        }
        choices.sort_unstable();
        let mut budget = 6 << 20;
        let mut selected = BTreeSet::new();
        for (_, a, size) in choices {
            if size <= budget {
                selected.insert(a);
                budget -= size;
            }
        }
        selected
    }

    // Make the busiest direct edges visible to clang even across unit boundaries.
    // Charge every call site against the generated C budget. Clones always use
    // the original bodies, so a chain or cycle cannot expand recursively.
    pub fn inlines<'a>(
        &self,
        bodies: impl Iterator<Item = (u64, &'a str)>,
        counted: impl Iterator<Item = (u64, u64)>,
    ) -> BTreeMap<u64, Vec<(u64, Inline<'a>)>> {
        let mut counted: BTreeSet<_> = counted.collect();
        let reachable: BTreeSet<_> = counted.iter().flat_map(|&(a, b)| [a, b]).collect();
        let hot: BTreeMap<_, _> = bodies
            .filter(|(a, _)| self.hot(*a) || reachable.contains(a))
            .filter_map(|(a, body)| Some((a, Inline::parse(a, body)?)))
            .collect();
        let mut edges = Vec::new();
        for (&a, targets) in &self.calls {
            for (&b, &hits) in targets {
                let Some(callee) = hot.get(&b) else { continue };
                // Small typed helpers can run many times per sample.
                let minimum = if callee.signature.is_some() {
                    self.threshold()
                } else {
                    (self.samples / 100).max(8)
                };
                if hits >= minimum && self.hot(a) && self.hot(b) && hot.contains_key(&a) {
                    edges.push((Reverse(hits), a, b));
                    counted.remove(&(a, b));
                }
            }
        }
        for (a, b) in counted {
            if hot.contains_key(&a)
                && hot
                    .get(&b)
                    .is_some_and(|f| f.signature.is_none() && f.body.len() <= 1024)
            {
                edges.push((Reverse(0), a, b));
            }
        }
        edges.sort_unstable();
        let mut plan = BTreeMap::new();
        let mut added = BTreeMap::new();
        let mut budget = 192 << 10;
        for (_, a, b) in edges {
            if a == b || hot[&a].signature.is_some() {
                continue;
            }
            let sites = hot[&b].sites(hot[&a].body, b);
            // Include the private definition's attributes and longer call name.
            let cost = sites * (hot[&b].body.len() + 64);
            let used = added.entry(a).or_insert(0);
            if cost > 0
                && cost <= budget
                && *used + cost <= 24 << 10
                && hot[&a].body.len() + *used + cost <= 64 << 10
            {
                plan.entry(a).or_insert_with(Vec::new).push((b, hot[&b]));
                *used += cost;
                budget -= cost;
            }
        }
        plan
    }

    // A Wasm tail call replaces its caller's frame. A straight-line thunk can thus
    // appear as its destination even when it adjusts arguments before the jump.
    fn tails(&self, env: &Env) -> BTreeMap<u64, u64> {
        env.entries
            .iter()
            .filter_map(|(&entry, &end)| {
                let last = end.checked_sub(4)?;
                let Flow::Jump(to) = flow(last, &env.decode(last)?) else {
                    return None;
                };
                (self.hits.contains_key(&to)
                    && !(entry..end).contains(&to)
                    && (entry..last).step_by(4).all(|a| {
                        env.decode(a).is_some_and(|i| {
                            matches!(flow(a, &i), Flow::Next)
                                && !matches!(i.opcode, Opcode::BLR | Opcode::SVC)
                        })
                    }))
                .then_some((entry, to))
            })
            .collect()
    }

    // Look up the actual vtable entry by sampled child and Itanium ABI slot offset.
    // None records a collision, including two different thunks to the same child.
    fn slots(&self, env: &Env, tails: &BTreeMap<u64, u64>) -> BTreeMap<(u64, u64), Option<u64>> {
        let mut slots = BTreeMap::new();
        for &(at, t) in &env.p.relative {
            if !env.p.code_pointers.contains(&t) || env.imports.contains_key(&t) {
                continue;
            }
            let Some((&base, &end)) = env.p.vtables.range(..=at).next_back() else {
                continue;
            };
            if end.saturating_sub(at) < 8 {
                continue;
            };
            for child in [Some(t), tails.get(&t).copied()].into_iter().flatten() {
                if self.hits.contains_key(&child) {
                    let entry = slots.entry((child, at - base)).or_insert(Some(t));
                    if *entry != Some(t) {
                        *entry = None;
                    }
                }
            }
        }
        slots
    }

    // A CPU profile identifies the caller, not the BLR. For callers with several BLRs,
    // distinguish virtual calls by the slot offset in the ELF's Itanium ABI vtables.
    pub fn promotions(&self, env: &Env) -> BTreeMap<u64, u64> {
        let mut guards = BTreeMap::new();
        if self.calls.is_empty() {
            return guards;
        }
        let tails = self.tails(env);
        let slots = self.slots(env, &tails);
        for (&start, targets) in &self.calls {
            let Some(&end) = env.entries.get(&start) else {
                continue;
            };
            if targets.values().sum::<u64>() < self.threshold() {
                continue;
            }
            let mut candidates = targets.clone();
            let mut sites = Vec::new();
            let mut occurrences = BTreeMap::new();
            for a in (start..end).step_by(4) {
                let Some(i) = env.decode(a) else { continue };
                match (i.opcode, i.operands[0]) {
                    (Opcode::BL, Operand::PCOffset(off)) => {
                        let direct = a.wrapping_add_signed(off);
                        candidates.remove(&direct);
                        if let Some(to) = tails.get(&direct) {
                            candidates.remove(to);
                        }
                    }
                    (Opcode::BLR, reg) => {
                        let offset = slot(env, start, a, reg);
                        *occurrences.entry(offset).or_insert(0) += 1;
                        sites.push((a, offset));
                    }
                    _ => {}
                }
            }
            for &(site, offset) in &sites {
                if occurrences[&offset] != 1 {
                    continue;
                }
                let mut total = 0;
                let mut weights = BTreeMap::new();
                for (&t, &count) in &candidates {
                    let target = if let Some(&entry) = offset.and_then(|k| slots.get(&(t, k))) {
                        entry
                    } else if sites.len() == 1
                        && env.p.code_pointers.contains(&t)
                        && !env.imports.contains_key(&t)
                    {
                        Some(t)
                    } else {
                        continue;
                    };
                    total += count;
                    if let Some(target) = target {
                        *weights.entry(target).or_insert(0) += count;
                    }
                }
                if let Some((hits, entry)) = weights.into_iter().map(|(t, n)| (n, t)).max()
                    && hits >= self.threshold()
                    && hits * 4 >= total * 3
                {
                    guards.insert(site, entry);
                }
            }
        }
        guards
    }
}

fn slot(env: &Env, start: u64, site: u64, reg: Operand) -> Option<u64> {
    for step in 1..=8.min((site - start) / 4) {
        let a = site - 4 * step;
        let i = env.decode(a)?;
        if i.operands[0] == reg {
            return match (i.opcode, i.operands[1], reg) {
                (
                    Opcode::LDR,
                    Operand::RegPreIndex(_, offset, false),
                    Operand::Register(SizeCode::X, _),
                ) => u64::try_from(offset).ok(),
                _ => None,
            };
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lookup_profiles_keep_peak_rates_and_full_targets() {
        let mut p = Profile::default();
        let ticks = 4u64.to_le_bytes();
        let row = |target: u64, hits: u32| {
            let mut bytes = ticks.to_vec();
            bytes.extend(target.to_le_bytes());
            bytes.extend((LOAD_BASE as u32 + 20).to_le_bytes());
            bytes.extend(hits.to_le_bytes());
            bytes
        };
        p.add_lookups(&row(LOAD_BASE + 32, 800)).unwrap();
        p.add_lookups(&row(LOAD_BASE + 32, 40)).unwrap();
        p.add_lookups(&row(LOAD_BASE + 36, 39)).unwrap();
        p.add_lookups(&row(LOAD_BASE + 40, 40)).unwrap();
        p.add_lookups(&row(0xffff_ffff_0100_0020, 1000)).unwrap();
        p.add_lookups(&ticks).unwrap();
        assert_eq!(p.lookups, [((16, 32), 200), ((16, 40), 10)].into());
        assert!(p.add_lookups(&[]).is_err());
        assert!(p.add_lookups(&[0; 8]).is_err());
        assert!(p.add_lookups(&row(LOAD_BASE, 0)).is_err());
        assert!(p.add_lookups(&row(LOAD_BASE, 4)[..23]).is_err());
    }

    #[test]
    fn inlining_charges_every_site_and_leaves_cold_edges_untouched() {
        let profile = Profile {
            samples: 1000,
            hits: (1..=4).map(|id| (id, 100)).collect(),
            calls: [(1, [(2, 30), (3, 20), (4, 9)].into())].into(),
            ..Profile::default()
        };
        let caller = "#define RA\nvoid f_1(Ctx *c) { f_2(c); f_2(c); f_3(c); f_4(c); }";
        let large = format!(
            "#define RA\nvoid f_2(Ctx *c) {{ {} }}",
            " ".repeat(13 << 10)
        );
        let small = "#define RA\nvoid f_3(Ctx *c) {}";
        let cold = "#define RA\nvoid f_4(Ctx *c) {}";
        let bodies = [(1, caller), (2, large.as_str()), (3, small), (4, cold)];
        assert_eq!(
            profile.inlines(bodies.into_iter(), std::iter::empty())[&1],
            [(3, Inline::parse(3, small).unwrap())]
        );
    }

    #[test]
    fn typed_inlining_requires_the_matching_wrapper_and_direct_calls() {
        let definition = "#define RA\nu64 leaf_2(Ctx *c) {\nreturn 0;\n}\n#undef RA\n";
        let wrapper = "void f_2(Ctx *c) { c->x[0] = leaf_2(c); }";
        let source = format!("{definition}{wrapper}");
        let leaf = Inline::parse(2, &source).unwrap();
        assert_eq!(leaf.body, definition);
        assert!(Inline::parse(2, definition).is_none());
        assert!(Inline::parse(3, &source).is_none());
        let call = "{ extern u64 leaf_2(Ctx *c); x0 = leaf_2(c); }";
        assert_eq!(leaf.sites(&call.repeat(2), 2), 2);
        assert_eq!(leaf.sites(&format!("{call} {wrapper}"), 2), 0);
        assert_eq!(leaf.sites(" f_2(c); TAIL(f_2);", 2), 0);
    }

    #[test]
    fn specializes_only_sampled_descendants_of_an_update() {
        let trace = br#"{"nodes":[
            {"id":1,"callFrame":{"functionName":"f_10","url":"wasm://game"},"hitCount":50,"children":[2,4]},
            {"id":2,"callFrame":{"functionName":"wrapped_20","url":"wasm://game"},"hitCount":1,"children":[3]},
            {"id":3,"callFrame":{"functionName":"f_30","url":"wasm://game"},"hitCount":15,"children":[5]},
            {"id":4,"callFrame":{"functionName":"f_40","url":"wasm://game"},"hitCount":100},
            {"id":5,"callFrame":{"functionName":"f_50","url":"wasm://game"},"hitCount":20}
        ]}"#;
        let mut profile = Profile {
            roots: vec![0x20],
            ..Profile::default()
        };
        profile.add(trace).unwrap();
        let bodies = [(0x10, 500), (0x30, 512), (0x40, 100), (0x50, 300 << 10)];
        assert_eq!(profile.registers(bodies.into_iter()), [0x30].into());
        assert_eq!(profile.simulation, [(0x30, 15), (0x50, 20)].into());
    }

    #[test]
    fn sums_workers_without_charging_waits_to_callers() {
        let trace = br#"{"nodes":[
            {"id":1,"callFrame":{"functionName":"f_10","url":"wasm://wasm/one"},"hitCount":3,"children":[2,3]},
            {"id":3,"callFrame":{"functionName":"f_55","url":"file:///app.js?v=a.wasm"},"hitCount":1000},
            {"id":2,"callFrame":{"functionName":"leaf_20","url":"https://example.org/game.wasm?v=1"},"hitCount":7,"children":[4]},
            {"id":4,"callFrame":{"functionName":"wait","url":"wasm://wasm/one"},"hitCount":2000}
        ]}"#;
        let mut profile = Profile::default();
        profile.add(trace).unwrap();
        profile.add(trace).unwrap();
        assert_eq!(profile.samples, 20);
        assert_eq!(profile.hits.len(), 2);
        assert_eq!(profile.calls[&0x10][&0x20], 14);
    }
}
