//! Cycle-Safe Parallel-Copy Resolver (`r[LOWRA-CORE-01]`).
//!
//! Resolves simultaneous parallel assignments `(dst_i <- src_i)` — arising at CFG
//! block-parameter edges and ABI argument/return marshalling — into an ordered sequence
//! of elementary register/spill moves with ZERO lost-copy bugs, breaking arbitrary
//! 2-cycles and k-cycles deterministically using a dedicated scratch register.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::kit::PhysReg;
use super::SharedRaError;

/// Storage location participating in a parallel copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum CopyLoc {
    Reg(PhysReg),
    Spill(u32),
    Const(u64),
}

/// One simultaneous assignment `dst <- src` in a parallel copy bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ParallelMove {
    pub dst: CopyLoc,
    pub src: CopyLoc,
}

/// One sequentialized elementary move emitted by [`resolve_parallel_copies`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum ResolvedMove {
    /// Elementary copy `dst <- src` (guaranteed `dst != src` and non-clobbering).
    Copy { dst: CopyLoc, src: CopyLoc },
}

/// Deterministic cycle-safe parallel-copy sequentializer.
///
/// Guarantees:
/// - Rejects duplicate destinations (`E_LOWRA_PARCOPY_DUP_DST`).
/// - Rejects constant destinations (`E_LOWRA_PARCOPY_CONST_DST`).
/// - Rejects scratch-register collision with any active `dst` or `src`
///   (`E_LOWRA_PARCOPY_SCRATCH_COLLISION`).
/// - Eliminates no-op self-moves (`dst == src`).
/// - Emits all non-cyclic tree/chain moves first (in deterministic `BTreeMap` order),
///   then breaks every disjoint cycle (`a <- b, b <- a` or arbitrary k-cycles over
///   registers and/or spill slots) via `scratch_reg`.
pub fn resolve_parallel_copies(
    moves: &[ParallelMove],
    scratch_reg: PhysReg,
) -> Result<Vec<ResolvedMove>, SharedRaError> {
    let scratch = CopyLoc::Reg(scratch_reg);
    let mut pending: BTreeMap<CopyLoc, CopyLoc> = BTreeMap::new();

    for mv in moves {
        if matches!(mv.dst, CopyLoc::Const(_)) {
            return Err(SharedRaError::ParallelCopyInvalid {
                code: "E_LOWRA_PARCOPY_CONST_DST",
                detail: format!("cannot assign to constant location {:?}", mv.dst),
            });
        }
        if mv.dst == scratch || mv.src == scratch {
            return Err(SharedRaError::ParallelCopyInvalid {
                code: "E_LOWRA_PARCOPY_SCRATCH_COLLISION",
                detail: format!(
                    "scratch register {} collides with parallel move {:?} <- {:?}",
                    scratch_reg.name, mv.dst, mv.src
                ),
            });
        }
        if pending.insert(mv.dst, mv.src).is_some() {
            return Err(SharedRaError::ParallelCopyInvalid {
                code: "E_LOWRA_PARCOPY_DUP_DST",
                detail: format!("duplicate destination {:?} in parallel copy", mv.dst),
            });
        }
    }

    // Remove self-copies `x <- x`.
    pending.retain(|dst, src| dst != src);

    let mut out: Vec<ResolvedMove> = Vec::with_capacity(pending.len().saturating_add(4));

    while !pending.is_empty() {
        // Compute set of all currently-needed source locations.
        let active_srcs: BTreeSet<CopyLoc> = pending.values().copied().collect();

        // Find the lexicographically smallest destination not read by any remaining move.
        let ready_dst = pending
            .keys()
            .copied()
            .find(|dst| !active_srcs.contains(dst));

        if let Some(dst) = ready_dst {
            if let Some(src) = pending.remove(&dst) {
                out.push(ResolvedMove::Copy { dst, src });
            }
            continue;
        }

        // Every remaining destination is also a live source => remaining moves form disjoint cycles!
        // Break the lexicographically smallest cycle by saving `cycle_dst`'s current value into `scratch`.
        // Suppose cycle has: cycle_dst <- next_src, ..., prev_dst <- cycle_dst.
        // We save `scratch <- cycle_dst`, rewrite any move reading `cycle_dst` to read `scratch`,
        // and now `cycle_dst` is no longer in `active_srcs`, so the cycle peels cleanly as a chain!
        let Some((&cycle_dst, _)) = pending.iter().next() else {
            break;
        };
        out.push(ResolvedMove::Copy {
            dst: scratch,
            src: cycle_dst,
        });
        for src in pending.values_mut() {
            if *src == cycle_dst {
                *src = scratch;
            }
        }
    }

    Ok(out)
}

/// Pure executable verifier proving that `resolved` produces the exact same final state
/// as simultaneous parallel execution of `moves` over arbitrary distinct symbolic values.
pub fn verify_parallel_copy_semantics(
    moves: &[ParallelMove],
    resolved: &[ResolvedMove],
    scratch_reg: PhysReg,
) -> Result<(), SharedRaError> {
    let mut initial: BTreeMap<CopyLoc, u64> = BTreeMap::new();
    let mut next_sym: u64 = 0x1000_0001;
    let mut all_locs: BTreeSet<CopyLoc> = BTreeSet::new();
    for mv in moves {
        all_locs.insert(mv.dst);
        all_locs.insert(mv.src);
    }
    for loc in &all_locs {
        let val = match *loc {
            CopyLoc::Const(c) => c,
            CopyLoc::Reg(_) | CopyLoc::Spill(_) => {
                let v = next_sym;
                next_sym = next_sym.wrapping_add(0x9e37_79b9);
                v
            }
        };
        initial.insert(*loc, val);
    }

    // Expected simultaneous result.
    let mut expected = initial.clone();
    for mv in moves {
        let val = match mv.src {
            CopyLoc::Const(c) => c,
            other => *initial.get(&other).unwrap_or(&0),
        };
        expected.insert(mv.dst, val);
    }

    // Sequential simulation of `resolved`.
    let mut actual = initial;
    for step in resolved {
        match *step {
            ResolvedMove::Copy { dst, src } => {
                let val = match src {
                    CopyLoc::Const(c) => c,
                    other => *actual.get(&other).unwrap_or(&0),
                };
                actual.insert(dst, val);
            }
        }
    }

    let scratch = CopyLoc::Reg(scratch_reg);
    for (loc, exp_val) in &expected {
        if *loc == scratch {
            continue;
        }
        let got = actual.get(loc).copied();
        if got != Some(*exp_val) {
            return Err(SharedRaError::ParallelCopyInvalid {
                code: "E_LOWRA_PARCOPY_SEMANTIC_MISMATCH",
                detail: format!(
                    "location {loc:?} expected 0x{exp_val:x}, got {got:?} after sequentialization"
                ),
            });
        }
    }
    Ok(())
}
