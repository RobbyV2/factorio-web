use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt::Write,
    fs,
    hash::Hash,
    path::Path,
};

use anyhow::{Result, ensure};

use crate::lift::{Env, LOAD_BASE, Out};

// A small mimalloc page in the pinned Memory64 SDK. This estimate only
// decides whether a profile is worthwhile, never whether an object is live.
const PAGE: usize = 32 * 1024;
const SMALL: usize = PAGE / 8;

#[derive(Clone, Copy)]
struct Event {
    key: u64,
    live: bool,
}

type Trace = BTreeMap<usize, Vec<Event>>;

fn read(bytes: &[u8]) -> Result<Trace> {
    let (records, tail) = bytes.as_chunks::<16>();
    ensure!(tail.is_empty(), "truncated allocation profile");
    let mut trace = Trace::new();
    for b in records {
        let key = u64::from_le_bytes(b[..8].try_into()?);
        let size = u32::from_le_bytes(b[8..12].try_into()?) as usize;
        let live = u32::from_le_bytes(b[12..].try_into()?);
        ensure!(
            (1..=SMALL).contains(&size) && live <= 1,
            "invalid allocation profile"
        );
        trace.entry(size).or_default().push(Event {
            key,
            live: live == 1,
        });
    }
    Ok(trace)
}

#[derive(Default)]
struct Plan {
    keys: BTreeSet<u64>,
    size: usize,
    distance: usize,
    pairs: BTreeSet<(u64, u64)>,
}

fn counts<K: Eq + Hash>(events: impl Iterator<Item = (K, bool)>) -> HashMap<K, (usize, bool)> {
    let mut counts = HashMap::new();
    for (key, live) in events {
        let (dead, survives) = counts.entry(key).or_insert((0, false));
        *dead += usize::from(!live);
        *survives |= live;
    }
    counts
}

fn temporary<K: Ord + Copy + Default>(counts: &HashMap<K, (usize, bool)>) -> BTreeSet<K> {
    counts
        .iter()
        .filter_map(|(&k, &(dead, live))| (k != K::default() && dead >= 2 && !live).then_some(k))
        .collect()
}

// The same constructor can build both permanent and provisional objects.
// Pair its context with an earlier request of this size, ignoring other traffic.
fn pair(run: &[Event], i: usize, distance: usize) -> (u64, u64) {
    if i < distance || run[i - distance].key == 0 || run[i].key == 0 {
        return (0, 0);
    }
    (run[i - distance].key, run[i].key)
}

fn fit(runs: &[&[Event]], size: usize, slots: usize) -> Plan {
    let mut by_key = counts(runs.iter().flat_map(|r| r.iter().map(|e| (e.key, e.live))));
    let mut plan = Plan {
        keys: temporary(&by_key),
        size,
        ..Plan::default()
    };
    by_key.retain(|&k, &mut (dead, live)| k != 0 && live && dead > slots);
    if by_key.is_empty() {
        return plan;
    }
    let mixed: Vec<Vec<_>> = runs
        .iter()
        .map(|r| {
            r.iter()
                .enumerate()
                .filter_map(|(i, e)| by_key.contains_key(&e.key).then_some(i))
                .collect()
        })
        .collect();
    drop(by_key);
    let mut best = 0;
    for distance in 1..=64 {
        let pairs = counts(runs.iter().zip(&mixed).flat_map(|(&run, indices)| {
            indices
                .iter()
                .map(move |&i| (pair(run, i, distance), run[i].live))
        }));
        let keys = temporary(&pairs);
        let covered = keys.iter().map(|k| pairs[k].0).sum::<usize>();
        let gain = (covered as u64 * size as u64).saturating_sub(keys.len() as u64 * 64);
        if gain > best {
            best = gain;
            plan.distance = distance;
            plan.pairs = keys;
        }
    }
    plan
}

fn pinned(run: &[Event], slots: usize, plan: &Plan) -> [usize; 3] {
    let mut used = [[0; 2]; 3];
    let mut pages = [[None; 2]; 3];
    let mut pinned = [0; 3];
    for (i, e) in run.iter().enumerate() {
        let known = plan.keys.contains(&e.key);
        let paired = plan.distance != 0 && plan.pairs.contains(&pair(run, i, plan.distance));
        for (mode, split) in [false, known, known || paired].into_iter().enumerate() {
            let bin = usize::from(split);
            let page = used[mode][bin] / slots;
            if e.live && pages[mode][bin] != Some(page) {
                pages[mode][bin] = Some(page);
                pinned[mode] += 1;
            }
            used[mode][bin] += 1;
        }
    }
    pinned
}

// Replay each size in allocation order. A single survivor pins its page.
// Score each trace using only the other saves for prediction.
fn train(samples: &[Trace]) -> Plan {
    let mut plan = Plan::default();
    let mut keys = BTreeSet::new();
    let mut best = 0;
    let sizes: BTreeSet<_> = samples.iter().flat_map(|t| t.keys().copied()).collect();
    for size in sizes {
        let slots = PAGE / size.next_multiple_of(16);
        let runs: Vec<_> = samples
            .iter()
            .filter_map(|t| t.get(&size).map(Vec::as_slice))
            .collect();
        if runs.len() < 2 || runs.iter().any(|r| r.len() <= slots) {
            continue;
        }
        let candidate = fit(&runs, size, slots);
        if candidate.keys.is_empty() && candidate.pairs.is_empty() {
            continue;
        }
        let cost = candidate.keys.len() * 32 / PAGE;
        let mut profitable = true;
        let mut extra = usize::MAX;
        for (i, run) in runs.iter().enumerate() {
            let mut others = runs.clone();
            others.remove(i);
            let held = fit(&others, size, slots);
            let [plain, split, paired] = pinned(run, slots, &held);
            profitable &= plain > split + 1 + cost;
            extra = extra.min(plain.min(split).saturating_sub(paired));
            if extra > 0 && !candidate.pairs.is_empty() {
                let [plain, split, paired] = pinned(run, slots, &candidate);
                extra = extra.min(plain.min(split).saturating_sub(paired));
            }
        }
        if profitable {
            keys.extend(candidate.keys.iter().copied());
        }
        // Bound the loader's extra history to one ring. Charge for two
        // partially filled pages and both tables on every save.
        let gain = extra.saturating_sub(2 + cost + candidate.pairs.len() * 64 / PAGE);
        if gain > best && !candidate.pairs.is_empty() {
            best = gain;
            plan = candidate;
        }
    }
    plan.keys.extend(keys);
    plan
}

fn table<T: Default + Copy + Eq>(entries: impl ExactSizeIterator<Item = (u64, T)>) -> Vec<T> {
    let mut slots = vec![T::default(); (2 * entries.len()).next_power_of_two()];
    let mask = slots.len() - 1;
    for (hash, key) in entries {
        let mut i = hash as usize & mask;
        while slots[i] != T::default() {
            i = (i + 1) & mask;
        }
        slots[i] = key;
    }
    slots
}

pub(crate) const TICK: &str = "_ZN3Map13runUpdateTickEP10LuaContext";
const NEW: &str = "_Znwm";
const LOAD: &str =
    "_ZN3Map4loadE12MapInterfaceR15MapDeserialiserRK17GlobalModSettingsP16ProgressObserver";
const FACTORY: &str = "_ZN8Scenario11loadFactoryE12MapInterfacePKN10Filesystem4PathERS3_24ScenarioExecutionContext8LoadTypeP15MapDeserialiser9InputTypeP11InputSourceP22MultiplayerManagerBaseP16ProgressObserverbP13InputListener";
const PACKAGE: &str = "_ZN7Package11openPackageERKN10Filesystem4PathE9NamedBoolI15OpenInfoJsonTagE";
const CHUNKED: &str = "_ZNK10ZipPackage19openThreadedChunkedERKN10Filesystem4PathE";
const ACTIVE: &str = "_ZN18DeserialiserHelperI15MapDeserialiserE10loadVectorISt6vectorI14SavablePointerI6EntityESaIS6_EELNS1_12ZeroHandlingE0EJEEEvRS0_RT_DpOT1_";
const SURFACE: &str = "_ZN7Surface4loadER15MapDeserialiserPjjP16ProgressObserver";
// the functions the entity layout interposes on
pub(crate) const HOOKS: [&str; 8] = [TICK, NEW, LOAD, FACTORY, PACKAGE, CHUNKED, ACTIVE, SURFACE];
pub(crate) const PREPARE: &str = "_ZN8MainLoop7prepareEv";

fn entry(env: &Env, name: &str) -> Option<u64> {
    let a = env.p.unique(name)?;
    (env.entries.contains_key(&a)
        // Recording interposes on the original under the runtime's tick wrapper.
        && (!env.imports.contains_key(&a) || (name == TICK && env.wraps.contains(&a))))
    .then_some(a)
}

fn instructions(env: &Env, a: u64) -> Option<Vec<u32>> {
    let n = env.entries.get(&a)?.checked_sub(a)?;
    let (words, tail) = env.p.bytes(a, n)?.as_chunks::<4>();
    tail.is_empty()
        .then(|| words.iter().copied().map(u32::from_le_bytes).collect())
}

// AArch64 BL, with a signed 26-bit offset in instructions.
fn calls(pc: u64, w: u32, target: u64) -> bool {
    w >> 26 == 0b100101 && pc.checked_add_signed(((w << 6) as i32 >> 4) as i64) == Some(target)
}

fn unique_call(base: u64, code: &[u32], target: u64) -> Option<usize> {
    let mut hits = code
        .iter()
        .enumerate()
        .filter(|&(i, &w)| calls(base + i as u64 * 4, w, target));
    let (i, _) = hits.next()?;
    hits.next().is_none().then_some(i)
}

fn return_pc(base: u64, i: usize) -> Option<u64> {
    let pc = LOAD_BASE
        .checked_add(base)?
        .checked_add(4 * (i as u64 + 1))?;
    (pc <= u32::MAX as u64).then_some(pc)
}

// Only the leading allocation of an entity thunk is the entity itself. The
// other allocations can be components, even when they have the same size.
fn allocation(base: u64, code: &[u32], new: u64) -> Option<(u64, u64)> {
    let mut bytes = None;
    for (i, &w) in code.iter().take(40).enumerate() {
        if calls(base + i as u64 * 4, w, new) {
            return Some((return_pc(base, i)?, bytes?));
        }
        if w & 0xffe0_001f == 0x5280_0000 {
            // movz w0, #size
            let size = (w >> 5) & 0xffff;
            if size == 0 || size > SMALL as u32 || bytes.replace(u64::from(size)).is_some() {
                return None;
            }
        } else if bytes.is_some() {
            // Only register copies and immediate moves preserving x0.
            if w & 31 == 0
                || !(w & !31 == 0xaa01_03e0
                    || w & 0xff80_0000 == 0xf280_0000
                    || w & 0xffe0_0000 == 0x5280_0000)
            {
                return None;
            }
        } else if w & 0x1c00_0000 == 0x1400_0000 {
            // Reject branch and system instructions before the size is set.
            return None;
        }
    }
    None
}

fn site(pc: u64, size: u64) -> (u64, u64) {
    ((pc >> 2) ^ (pc >> 13), (pc << 16) | size)
}

fn target_layout(setup: &[u32], lookup: usize) -> bool {
    // The reference loop steps by 24, then reads the two vector bases
    // and looks up the target by a 32-bit index.
    setup.contains(&0xa943_a269) // ldp x9, x8, [x19, #56]
        && setup.contains(&0xa945_2668) // ldp x8, x9, [x19, #80]
        && (7..=setup.len()).contains(&lookup)
        && setup[lookup - 7] == 0x9100_62b5 // add x21, x21, #24
        && setup[lookup - 4..lookup] == [
            0xf940_3668, // ldr x8, [x19, #104]
            0xf940_2a78, // ldr x24, [x19, #80]
            0xaa13_03e0, // mov x0, x19
            0xb876_7901, // ldr w1, [x8, x22, lsl #2]
        ]
}

fn entity_layout(env: &Env, new: u64) -> Option<(String, String)> {
    let get = |name| entry(env, name);
    let factory = get(FACTORY)?;
    let package = get(PACKAGE)?;
    let chunked = get(CHUNKED)?;
    let active = get(ACTIVE)?;
    let surface = get(SURFACE)?;
    let interposed = [factory, package, chunked, active, surface];
    if env.p.stand_in {
        return Some(definitions(interposed, [0; 2], BTreeMap::from([(4, 4)])));
    }
    let map = get("_ZN3Map8loadDataER15MapDeserialiserRK17GlobalModSettingsP16ProgressObserver")?;
    let resolve = get("_ZN18TargetDeserialiser21resolveTargetersToSetEv")?;
    let target = get("_ZNK18TargetDeserialiser9getTargetEj")?;
    let hooks = [
        new, factory, package, chunked, map, active, surface, resolve, target,
    ];
    if BTreeSet::from(hooks).len() != hooks.len() {
        return None;
    }
    let body = instructions(env, map)?;
    let list = unique_call(map, &body, active)?;
    let load = unique_call(map, &body, surface)?;
    let setup = instructions(env, resolve)?;
    let lookup = unique_call(resolve, &setup, target)?;

    // Both vector paths read MapDeserialiser::target at +40. The current
    // surface at +248 is captured by the 48-byte active-list setup helper.
    let vector = instructions(env, active)?;
    let chunk = instructions(env, chunked)?;
    let reads_path = chunk.contains(&0xaa08_03f3) // mov x19, x8 (stream result)
        && chunk.contains(&0xa940_0aa1); // ldp x1, x2, [x21] (path data and length)
    if !reads_path
        || vector.iter().filter(|&&w| w == 0xf940_1660).count() != 2 // ldr x0, [x19, #40]
        || !body.get(list..load)?.windows(3).enumerate().any(|(i, w)| {
            w[0] == 0xf940_7f36 && w[1] == 0x5280_0600 // ldr x22, [x25, #248]; mov w0, #48
                && calls(map + 4 * (list + i + 2) as u64, w[2], new)
        })
        || !instructions(env, target)?.contains(&0xa943_a808) // ldp x8, x10, [x0, #56]
        || !target_layout(&setup, lookup)
    {
        return None;
    }

    const PREFIX: &str = "_ZZN14InstanceLoaderI2IDI15EntityPrototypetEE14registerLoaderI";
    const SUFFIX: &str = "_8__invokeI23EntityLoadingParametersEEP6EntitySK_SM_";
    let mut sites = BTreeMap::new();
    for (&name, _) in env
        .p
        .names
        .range(PREFIX..)
        .take_while(|(s, _)| s.starts_with(PREFIX))
    {
        if name.ends_with(SUFFIX) {
            let a = get(name)?;
            let (pc, size) = allocation(a, &instructions(env, a)?, new)?;
            if sites.insert(pc, size).is_some() {
                return None;
            }
        }
    }
    if sites.is_empty() {
        return None;
    }
    let returns = [return_pc(map, list)?, return_pc(map, load)?];
    Some(definitions(interposed, returns, sites))
}

fn definitions(
    [factory, package, chunked, active, surface]: [u64; 5],
    returns: [u64; 2],
    sites: BTreeMap<u64, u64>,
) -> (String, String) {
    let mut header = format!(
        "#define ENTITY_LAYOUT 1\n\
         static inline bool attempted(uint32_t mask, uint32_t slot) {{ return {}; }}\n\
         static inline uint32_t mark(uint32_t mask, uint32_t slot) {{ return {}; }}\n\
         static inline bool admit(uint64_t charge, uint64_t available) {{ return {}; }}\n",
        crate::occupancy::attempted!(),
        crate::occupancy::mark!(),
        crate::occupancy::admit!()
    );
    let mut flags = String::new();
    for (label, a) in [
        ("factory", factory),
        ("package", package),
        ("chunked", chunked),
    ] {
        writeln!(header, "#define intercept_{label} __wrap_f_{a:x}").unwrap();
        writeln!(header, "#define delegate_{label} __real_f_{a:x}").unwrap();
        write!(flags, " -Wl,--wrap=f_{a:x}").unwrap();
    }
    for ((label, a), pc) in [("active", active), ("surface", surface)]
        .into_iter()
        .zip(returns)
    {
        writeln!(header, "#define real_{label} __real_f_{a:x}").unwrap();
        writeln!(header, "#define wrap_{label} __wrap_f_{a:x}").unwrap();
        writeln!(header, "constexpr uint64_t {label}_return = 0x{pc:x};").unwrap();
        write!(flags, " -Wl,--wrap=f_{a:x}").unwrap();
    }
    header.push_str("constexpr uint64_t sites[] = {");
    for site in table(sites.into_iter().map(|(pc, size)| site(pc, size))) {
        write!(header, "0x{site:x}ull,").unwrap();
    }
    header.push_str("};\n");
    (header, flags)
}

fn configure(
    header: &mut String,
    flags: &mut String,
    plan: &Plan,
    layout: Option<(String, String)>,
) {
    header.push_str("#ifndef RECORD\n");
    let trained = !plan.keys.is_empty() || !plan.pairs.is_empty();
    if trained {
        header.push_str("#define TEMPORARY_HEAP 1\nstatic constexpr uint64_t keys[] = {");
        for key in table(plan.keys.iter().map(|&k| (k, k))) {
            write!(header, "{key}ull,").unwrap();
        }
        header.push_str("};\n");
    }
    if !plan.pairs.is_empty() {
        writeln!(
            header,
            "#define PAIRED_CONTEXT 1\nconstexpr unsigned paired_size = {}, pair_distance = {};",
            plan.size, plan.distance
        )
        .unwrap();
        header.push_str("static constexpr uint64_t pairs[][2] = {");
        for (a, b) in table(plan.pairs.iter().map(|&(a, b)| (roll(a, 0, b), (a, b)))) {
            write!(header, "{{{a}ull,{b}ull}},").unwrap();
        }
        header.push_str("};\n");
    }
    if let Some((definitions, hooks)) = layout {
        header.push_str(&definitions);
        flags.push_str(&hooks);
    } else if !trained {
        flags.clear();
    }
    header.push_str("#endif\n");
}

// The hash of the last 32 allocation sites in one unsigned expression, for the profiler and the generated allocator. The
// oldest of them has turned by 160 bits, or 32 modulo 64.
macro_rules! history {
    ($old:ident, $outgoing:ident, $incoming:ident, $next:expr) => {
        #[expect(clippy::manual_rotate, reason = "shared with emitted C++")]
        fn roll($old: u64, $outgoing: u64, $incoming: u64) -> u64 {
            $next
        }
        macro_rules! roll_text {
            () => {
                stringify!($next)
            };
        }
    };
}
history!(
    old,
    outgoing,
    incoming,
    ((old << 5) | (old >> 59)) ^ ((outgoing << 32) | (outgoing >> 32)) ^ incoming
);

// Link-time interposition keeps ordinary translation units identical with
// or without profiles. All addresses come from this executable's symbols.
pub(crate) fn emit(env: &Env, out: &mut Out, dir: Option<&Path>) -> Result<()> {
    let targets = [("load", LOAD), ("new", NEW), ("tick", TICK)];
    let mut header = format!(
        "constexpr unsigned small = {SMALL};\nstatic inline uint64_t roll(uint64_t old, uint64_t outgoing, uint64_t incoming) {{ return {}; }}\n",
        roll_text!()
    );
    let mut flags = String::from("-Wl,--wrap=imp_malloc -Wl,--wrap=imp_free");
    let mut recorder = String::new();
    let mut calls = String::new();
    for (label, symbol) in targets {
        let Some(addr) = entry(env, symbol) else {
            // Call recording needs only the tick, even if heap hooks are absent.
            flags.clear();
            continue;
        };
        for prefix in ["wrap", "real"] {
            writeln!(header, "#define {prefix}_{label} __{prefix}_f_{addr:x}").unwrap();
        }
        if label == "tick" {
            calls = format!("-Wl,--wrap=guest_call,--wrap=f_{addr:x}\n");
            if !flags.is_empty() {
                recorder = format!("{flags} -Wl,--wrap=f_{addr:x} -DRECORD\n");
            }
        } else if !flags.is_empty() {
            write!(flags, " -Wl,--wrap=f_{addr:x}").unwrap();
        }
    }
    let mut samples = Vec::new();
    if let Some(dir) = dir.filter(|_| env.on.short_lived_blocks_apart && !flags.is_empty()) {
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            if path.extension().is_some_and(|s| s == "heap64") {
                samples.push(read(&fs::read(path)?)?);
            }
        }
    }
    let layout = if flags.is_empty() || !env.on.entities_in_update_order {
        None
    } else {
        entry(env, NEW).and_then(|new| entity_layout(env, new))
    };
    configure(&mut header, &mut flags, &train(&samples), layout);
    out("calls.rsp", calls.as_bytes())?;
    out("record.rsp", recorder.as_bytes())?;
    out("placement.rsp", flags.as_bytes())?;
    out("placement.h", header.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_calls_are_signed_and_unambiguous() {
        let forward = 0x9400_0004;
        assert_eq!(unique_call(16, &[forward], 32), Some(0));
        assert_eq!(unique_call(32, &[0x97ff_fffc], 16), Some(0));
        assert_eq!(unique_call(16, &[forward, 0x9400_0003], 32), None);
        assert_eq!(unique_call(16, &[0x1400_0004], 32), None);
        assert_eq!(return_pc(u32::MAX as u64, 0), None);
    }

    #[test]
    fn only_first_constant_sized_allocation_qualifies() {
        let size = 0x5280_0000 | (704 << 5);
        let copy = 0xaa01_03f6;
        let call = 0x9400_0002;
        assert_eq!(
            allocation(32, &[size, copy, call], 48),
            Some((LOAD_BASE + 44, 704))
        );
        for before in [
            [size, size],
            [size, 0xaa01_03e0],
            [0xd63f_0100, size],
            [0x5400_0021, size],
            [0x9400_0001, size],
            [copy, copy],
            [0x5280_0000, copy],
        ] {
            assert_eq!(allocation(32, &[before[0], before[1], call], 48), None);
        }
        let slots = table([site(4, 704), site(20, 776)].into_iter());
        assert_eq!(slots, [0, 4 << 16 | 704, 20 << 16 | 776, 0]);
    }

    #[test]
    fn changed_target_vectors_or_stride_disable_layout() {
        let mut code = [
            0xa943_a269,
            0xa945_2668,
            0x9100_62b5,
            0,
            0,
            0xf940_3668,
            0xf940_2a78,
            0xaa13_03e0,
            0xb876_7901,
        ];
        assert!(target_layout(&code, code.len()));
        for i in [0, 1, 2, 5, 6] {
            code[i] ^= 1 << 10;
            assert!(!target_layout(&code, code.len()));
            code[i] ^= 1 << 10;
        }
        assert!(!target_layout(&[], 0));
    }

    #[test]
    fn independent_options_stay_out_of_recordings() {
        for trained in [false, true] {
            for supported in [false, true] {
                let mut plan = Plan::default();
                if trained {
                    plan.keys.insert(1);
                }
                let mut flags = String::from("base");
                let mut header = String::new();
                let layout =
                    supported.then(|| ("#define ENTITY_LAYOUT 1\n".into(), " extra".into()));
                configure(&mut header, &mut flags, &plan, layout);
                assert_eq!(flags.contains("base"), trained || supported);
                assert_eq!(flags.contains("extra"), supported);
                assert_eq!(header.contains("ENTITY_LAYOUT"), supported);
                assert_eq!(header.contains("TEMPORARY_HEAP"), trained);
                assert_eq!(header.contains("keys[]"), trained);
                assert!(header.starts_with("#ifndef RECORD\n") && header.ends_with("#endif\n"));
            }
        }
    }

    fn sample(size: usize, dead: u64, n: usize) -> Trace {
        let events = (0..n)
            .map(|i| {
                let live = i % 2 == 0;
                Event {
                    live,
                    key: if live { 3 } else { dead },
                }
            })
            .collect();
        BTreeMap::from([(size, events)])
    }

    #[test]
    fn requires_transfer_on_other_saves() {
        let a = sample(128, 7, 2048);
        let b = sample(128, 7, 4096);
        let c = sample(128, 9, 4096);
        assert!(train(std::slice::from_ref(&a)).keys.is_empty());
        assert_eq!(train(&[a.clone(), b]).keys, BTreeSet::from([7]));
        assert!(train(&[a, c]).keys.is_empty());
        assert!(
            train(&[sample(256, 3, 2048), sample(256, 3, 4096)])
                .keys
                .is_empty()
        );
    }

    #[test]
    fn mixed_context_needs_the_earlier_request_to_transfer() {
        fn trace(marker: u64, reverse: bool, repeats: usize) -> Trace {
            let events = [(marker, true), (3, reverse), (2, false), (3, !reverse)]
                .map(|(key, live)| Event { key, live });
            BTreeMap::from([(1024, events.repeat(repeats))])
        }
        let a = trace(1, false, 256);
        let plan = train(&[a.clone(), trace(1, false, 512)]);
        assert_eq!(plan.keys, BTreeSet::from([2]));
        assert_eq!((plan.size, plan.distance), (1024, 1));
        assert_eq!(plan.pairs, BTreeSet::from([(1, 3)]));
        assert_eq!(pinned(&a[&1024], 32, &plan), [32, 24, 16]);
        assert_eq!(pair(&a[&1024], 0, 1), (0, 0));
        for other in [trace(1, true, 512), trace(4, false, 512)] {
            let rejected = train(&[a.clone(), other]);
            assert_eq!(rejected.keys, plan.keys);
            assert!(rejected.pairs.is_empty());
        }
    }

    #[test]
    fn mixed_keys_can_split_without_any_single_key() {
        let events =
            [(1, true), (2, false), (2, true), (1, false)].map(|(key, live)| Event { key, live });
        let a = BTreeMap::from([(512, events.repeat(256))]);
        let b = BTreeMap::from([(512, events.repeat(512))]);
        let plan = train(&[a, b]);
        assert!(plan.keys.is_empty());
        assert_eq!(plan.pairs, BTreeSet::from([(1, 2), (2, 1)]));
        let mut header = String::new();
        let mut flags = String::from("base");
        configure(&mut header, &mut flags, &plan, None);
        assert_eq!(flags, "base");
        assert!(header.contains("keys[] = {0ull,}"));
        assert!(header.contains("paired_size = 512, pair_distance = 1;"));
        assert!(header.contains("{1ull,2ull}"));
    }

    #[test]
    fn bounded_table_excludes_unknown_and_sentinel_keys() {
        let t = table([1, 9, 17].into_iter().map(|key| (key, key)));
        assert_eq!(&t[1..5], &[1, 9, 17, 0]);
        assert!(temporary(&counts([(0u64, false); 2].into_iter())).is_empty());
        assert!(read(&[1; 15]).is_err());
        assert!(read(&[0; 16]).is_err());
        assert!(read(&[1; 16]).is_err());
    }

    #[test]
    fn history_matches_a_fifo_rescan() {
        let mut q = [0; 32];
        let mut state = 0;
        for i in 0..130u64 {
            let next = i.wrapping_mul(0x9e3779b97f4a7c15);
            state = roll(state, q[0], next);
            q.rotate_left(1);
            q[31] = next;
            assert_eq!(state, q.iter().fold(0u64, |h, e| h.rotate_left(5) ^ e));
        }
    }
}
