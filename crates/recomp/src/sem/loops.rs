use std::collections::BTreeSet;

use sha2::{Digest, Sha256};

use super::{Env, Needs};

// The first body contains the loop. The others supply its callees.
// Check the lowered code after register publication and before inlining.
type Body = (&'static str, &'static [&'static str]);

struct Loop {
    bodies: &'static [Body],
    edits: &'static [(&'static str, &'static str)],
    guard: &'static str,
}

const LOOPS: &[Loop] = &[
    Loop {
        bodies: &[(
            "_ZN7Surface6updateEv",
            &["e3e0a3f78aeebead3e4aa4087b9654a6579c5e905454738f2a201ccc7dc6c362"],
        )],
        edits: &[(
            "x11 = x20 + 0x37u;\nx12 = (u32)(0x20ull);\n",
            include_str!("loops/absorption.h"),
        )],
        guard: crate::prefetch::condition!(),
    },
    Loop {
        bodies: &[(
            "_ZN8Inserter6updateEv",
            &["713554692d13e8492a75fbcfb0b2ec0dfd67825f10997e6b006fdaba6f5634ea"],
        )],
        edits: &[
            (
                "if (((u32)x8 >> 7 & 1)) goto L_1bbe8c8;\n",
                include_str!("loops/phase.h"),
            ),
            (
                "v0 = (v128)(f64x2){__builtin_fabs(fsub64(((f64x2)v0)[0], ((f64x2)v1)[0]))};\n",
                "phase_y: ",
            ),
        ],
        guard: crate::phase::condition!(),
    },
    Loop {
        bodies: &[
            (
                "_ZN7Surface21collideWithTileCommonERK11BoundingBoxS2_RK13CollisionMask",
                &["f262d5d2c4d1974cc9bdd2930c724b53bfd5799af825e4da8c1ce57d3d0cb62b"],
            ),
            (
                "_ZN9TileProxy7getTileE12TilePosition",
                &["0595cd865de860a919c506eca3415b7c2ae9afa5f24f843e74fccd207078c0c6"],
            ),
        ],
        edits: &[("x9 = v0[0];\n", include_str!("loops/tiles.h"))],
        guard: crate::tiles::condition!(),
    },
    Loop {
        bodies: &[
            (
                "_ZSt16__introsort_loopIP9ItemStacklN9__gnu_cxx5__ops15_Iter_less_iterEEvT_S5_T0_T1_",
                &["10fe2f08d462856b6433fe11085aef9b4874f61c46f4e8c7d02b23c7c99b38fa"],
            ),
            (
                "_ZSt4swapI9ItemStackENSt9enable_ifIXsr6__and_ISt6__not_ISt15__is_tuple_likeIT_EESt21is_move_constructibleIS4_ESt18is_move_assignableIS4_EEE5valueEvE4typeERS4_SD_",
                &["71224fade00e1f341db3e8a7cd434f361578a9ffde61f3dd03c1c1eb86aa6f84"],
            ),
        ],
        edits: &[("L_1705884:BARRIER; ", include_str!("loops/partition.h"))],
        guard: crate::empty::pair_condition!(),
    },
    Loop {
        bodies: &[
            (
                "_ZN9Inventory9sortRangeEtt",
                &["c5ddde5797e40a42441f69b473c41e892ebcb251dd130c95958d9a883cdf30b0"],
            ),
            (
                "_ZSt25__unguarded_linear_insertIP9ItemStackN9__gnu_cxx5__ops14_Val_less_iterEEvT_T0_",
                &["1584e2f86e53d503fed0fc7d5ee16fdde99b279573d2be96a8d57b59cfe137f5"],
            ),
        ],
        edits: &[("L_17051bc:BARRIER; ", include_str!("loops/insert.h"))],
        guard: crate::empty::insert_condition!(),
    },
    Loop {
        bodies: &[(
            "_ZN13TransportLine11tryToInsertE12ItemToInsert24FixedPointNumberTemplateIiLj8ELb0EES2_b",
            &["c59bf4ee56e299303609a5479810ba5f870fc2e719ad0139d2473ddf8b199510"],
        )],
        edits: &[("L_191aa70:", include_str!("loops/lane.h"))],
        guard: crate::lane::condition!(),
    },
    Loop {
        bodies: &[(
            "_ZN8Steering14calcSeparationER7SurfacePK11CommandabledddR15RandomGenerator",
            &["2e950700802a0699ee001975e56cfedd91f3aa2ad90a00734e83c4339e1d8456"],
        )],
        edits: &[
            (
                "if (cfcmp64(fa_, fb_, 9)) goto L_2f8e178;\n",
                "steer_position: ",
            ),
            ("v1 = MEM(V128, sp, 96);\n", "steer_norm: "),
            (
                "if (cfcmp64(fa_, fb_, 5)) {PX(24), PV(0), PV(1); ",
                include_str!("loops/steer.h"),
            ),
        ],
        guard: crate::steer::condition!(),
    },
];

#[derive(Default)]
pub(crate) struct Loops {
    pub hot: BTreeSet<u64>,
    matches: Vec<(&'static Loop, Vec<u64>)>,
}

impl Loops {
    pub fn find(env: &Env) -> Self {
        let mut found = Self::default();
        if env.trace {
            return found;
        }
        let entry = |&(name, _): &Body| {
            let addresses = env.p.names.get(name)?;
            let a = addresses.first()?;
            (addresses.len() == 1 && env.entries.contains_key(a) && !env.imports.contains_key(a))
                .then_some(*a)
        };
        for rule in LOOPS {
            if let Some(addrs) = rule.bodies.iter().map(entry).collect::<Option<Vec<_>>>() {
                // Use the same register layout even without a CPU profile.
                found.hot.extend(&addrs);
                found.matches.push((rule, addrs));
            }
        }
        found
    }

    pub fn emit(self, needs: &Needs, texts: &mut [String]) -> usize {
        let mut applied = 0;
        for (rule, addrs) in self.matches {
            if addrs.iter().zip(rule.bodies).any(|(a, (_, expected))| {
                let hash = format!("{:x}", Sha256::digest(&texts[needs.index[a]]));
                !expected.contains(&hash.as_str())
            }) {
                continue;
            }
            let body = &mut texts[needs.index[&addrs[0]]];
            let site = |&(after, code): &(&str, &'static str)| {
                Some((body.find(after)? + after.len(), code))
            };
            if let Some(mut edits) = rule.edits.iter().map(site).collect::<Option<Vec<_>>>() {
                // Resolve every anchor in the original body before editing it.
                edits.sort_by_key(|&(at, _)| std::cmp::Reverse(at));
                for (at, code) in edits {
                    body.insert_str(at, &code.replace("CAN_ADVANCE", rule.guard));
                }
                applied += 1;
            }
        }
        applied
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requires_unique_local_entries_for_every_body() -> anyhow::Result<()> {
        let data = std::fs::read(std::env::current_exe()?)?;
        let mut p = crate::Program::parse(&data)?;
        let rule = LOOPS.iter().find(|r| r.bodies.len() == 2).unwrap();
        let mut find = |helpers: &[u64], trace, replaced| {
            p.names = [(rule.bodies[0].0, [20].into())].into();
            if !helpers.is_empty() {
                p.names
                    .insert(rule.bodies[1].0, helpers.iter().copied().collect());
            }
            let mut env = Env {
                p: &p,
                trace,
                entries: [(10, 14), (20, 24)].into(),
                imports: Default::default(),
                wraps: Default::default(),
                noreturn: Default::default(),
                nothrow: Default::default(),
                guards: Default::default(),
                counted: Default::default(),
            };
            if replaced {
                env.imports.insert(10, "hook".into());
            }
            Loops::find(&env)
        };
        let found = find(&[10], false, false);
        assert_eq!(found.hot, [10, 20].into());
        assert_eq!(found.matches.len(), 1);
        assert_eq!(found.matches[0].1, [20, 10]);
        for rejected in [
            find(&[], false, false),
            find(&[10, 30], false, false),
            find(&[30], false, false),
            find(&[10], true, false),
            find(&[10], false, true),
        ] {
            assert!(rejected.hot.is_empty() && rejected.matches.is_empty());
        }
        Ok(())
    }

    const RULE: Loop = Loop {
        bodies: &[
            (
                "loop",
                &[
                    "a5fc6e8d9631a307fe3f03fd92ec68551ca9a3e7706223e9ae186cce61ec69c2",
                    "320699d9f3205464abf4a0dd89bb0d95debedb58a8d344b7e1494c8bc9a258d4",
                ],
            ),
            (
                "helper",
                &["ddf88b9983fca38dc5dbb258529e4d748543afe0e76ce8355f5a794e4ea240e2"],
            ),
        ],
        edits: &[("loop: ", "if (CAN_ADVANCE) scan; ")],
        guard: "ok",
    };

    fn check(rule: &'static Loop, body: &str, helper: &str, expected: &str) {
        let needs = Needs {
            index: [(10, 0), (20, 1)].into(),
            inn: vec![],
            out: vec![],
            leaves: vec![],
        };
        let mut texts = [helper.to_owned(), body.to_owned()];
        let applied = Loops {
            matches: vec![(rule, vec![20, 10])],
            ..Loops::default()
        }
        .emit(&needs, &mut texts);
        assert_eq!(applied, usize::from(body != expected));
        assert_eq!(texts, [helper, expected]);
    }

    #[test]
    fn inserts_guarded_scan_after_marker_for_each_accepted_body() {
        check(&RULE, "loop: next;", "read;", "loop: if (ok) scan; next;");
        check(
            &RULE,
            "loop: guarded;",
            "read;",
            "loop: if (ok) scan; guarded;",
        );
    }

    #[test]
    fn keeps_original_if_body_helper_or_marker_changes() {
        check(&RULE, "loop: other;", "read;", "loop: other;");
        check(&RULE, "loop: next;", "write;", "loop: next;");
        check(
            &Loop {
                edits: &[("loop: ", "partial"), ("missing", "tail")],
                ..RULE
            },
            "loop: next;",
            "read;",
            "loop: next;",
        );
    }
}
