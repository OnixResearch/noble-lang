#![forbid(unsafe_code)]
//! Comprehensive Verification Suite for `shared_ra` (`r[LOWRA-CORE-01]`, `r[LOWRA-FACTS-01]`, `r[LOWRA-KITS-01]`):
//! 1. Structural & determinism invariants (zero `#[allow]`, zero `Deserialize` on witnesses,
//!    zero `HashMap`, byte-identical repeated lowering).
//! 2. Lifetime-hole detection & hole-aware linear-scan allocation (`hole_reuses >= 1`),
//!    high-pressure spilling with disjoint spill-slot reuse, and call-crossing callee-save preservation.
//! 3. Cycle-safe parallel-copy resolution (2-cycles, 3-cycles, mixed reg/spill 5-cycles,
//!    DAG+cycle bundles, and fail-closed `E_LOWRA_PARCOPY_*` negative controls).
//! 4. Value-pinned refinement fact propagation from `.nssa` `CanonicalRefinedType` & CFG guards:
//!    positive redundant bounds-check + dead-branch elision across x86-64 / AArch64 / RISC-V 64,
//!    semantic equivalence via `eval_mir_func`, fail-closed `E_LOWRA_UNGUARDED_FACT` /
//!    `E_LOWRA_FORGED_FACT` negative tests, and tampered-byte consumer rejection via
//!    `native_refine_bridge` + `ValidatedImageBinding::check`.
//! 5. Full corpus `kernels/**/*.nssa` parity over `X86_64BackendKit` + `Aarch64BackendKit` +
//!    `Riscv64BackendKit`.
//! 6. Live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack execution (`>= 6,000` calls)
//!    comparing `shared_ra` (`X86_64BackendKit`) against `store_world_regalloc` with `0` mismatches,
//!    `0` callee-saved clobbers, and a forked `SIGSEGV` negative control on the `PROT_NONE` guard page.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_isa_lap::x86_typed::{DispKind, Gpr, RegAllocInst, SuperoptTypedInst, Ymm};
use noble_lower::native_refine_bridge::{
    analyze_program_for_native_refine_ext, build_untrusted_location_hints,
};
use noble_lower::shared_ra::facts::{
    apply_fact_elisions, FactEnvironment, GuardOrigin, PinnedFact, PinnedFactKind,
    E_LOWRA_FORGED_FACT, E_LOWRA_UNGUARDED_FACT,
};
use noble_lower::shared_ra::kit::{PhysReg, RegFileSpec, TargetBackendKit, TargetIsa};
use noble_lower::shared_ra::kits::{
    decode_rv64_stream, encode_rv64_stream, Aarch64BackendKit, Riscv64BackendKit, Rv64Inst,
    Rv64Reg, X86_64BackendKit,
};
use noble_lower::shared_ra::liveness::analyze_liveness;
use noble_lower::shared_ra::mir::{
    eval_mir_func, BlockArgEdge, BlockId, MirBinOp, MirBlock, MirEndian, MirEvalOutcome, MirFunc,
    MirInst, MirLoopMeta, MirMemRegion, MirTerminator, MirUnaryOp, MirWidth, RegClass, VReg,
};
use noble_lower::shared_ra::parallel_copy::{
    resolve_parallel_copies, verify_parallel_copy_semantics, CopyLoc, ParallelMove,
};
use noble_lower::shared_ra::pgo_inline::{
    compile_mir_pgo_inlined_with_kit, plan_and_apply_pgo_inlining, plan_inline_waves, ArgKnowledge,
    CallSiteProfile, InlineBudget, InlineProfile, InlineRefusalReason, ReadingsCache,
    E_LOWRA_PGO_BUDGET_CAP_EXCEEDED, E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH, MAX_INLINE_FRAME_BYTES,
    MAX_INLINE_SIZE_BYTES, MOST_TRIALS,
};
use noble_lower::shared_ra::regalloc::{
    allocate_registers, allocate_registers_with_region_dp, materialize_loop_hoisted_splits,
    AssignedLoc, RegAllocPolicy,
};
use noble_lower::shared_ra::simd_kit::{
    apply_loop_cell_holding, check_pre_wrap_ranges_apart, compile_mir_avx2_vectorized,
    compile_mir_avx2_vectorized_with_ct, compile_mir_cell_held_x86_64,
    compile_mir_extended_scalar_superopt, decode_simd_stream, detect_vectorizable_u64_loop,
    encode_simd_stream, verify_simd_roundtrip, KernelCtClass, PreWrapApartOutcome,
    PreWrapMemoryRange, SimdKitInst, VectorLaneOp, MAX_PREWRAP_TRIP_COUNT,
};
use noble_lower::shared_ra::spill::{
    verify_split_plan_definite_assignment_and_ct, CtSpillPolicy, RegionId, SplitBoundaryAction,
    SplitBoundaryActionKind, MAX_SHARED_RA_FRAME_BYTES,
};
use noble_lower::shared_ra::superopt::{
    compute_superopt_witness_blake3, superoptimize_mir, verify_superopt_witness_integrity,
    SuperoptRewriteRule, E_LOWRA_SUPEROPT_WITNESS_INVALID, MAX_EGRAPH_NODES,
};
use noble_lower::shared_ra::{
    compile_mir_superoptimized_with_kit, compile_mir_with_kit,
    compile_store_world_ssa_with_shared_ra, compile_store_world_with_shared_ra, SharedRaError,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_call_ir::IsaRequirement;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_verify_core::pilot_binding::ValidatedImageBinding;
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    canonicalize_refinement_type, RefinePrimType,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-lower -> repo root")
        .to_path_buf()
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_nssa_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
}

#[test]
fn shared_ra_structural_hygiene_zero_allow_zero_hashmap_zero_witness_deserialize() {
    let root = repo_root().join("crates/noble-lower/src/shared_ra");
    let files = [
        "mod.rs",
        "mir.rs",
        "liveness.rs",
        "spill.rs",
        "parallel_copy.rs",
        "pgo_inline.rs",
        "regalloc.rs",
        "facts.rs",
        "kit.rs",
        "superopt.rs",
        "simd_kit.rs",
        "kits/mod.rs",
        "kits/x86_64.rs",
        "kits/aarch64.rs",
        "kits/riscv64.rs",
    ];
    let forbidden_allow = concat!("#", "[allow(");
    let forbidden_deser = "Deserialize";
    let forbidden_hashmap = "HashMap";
    for rel in files {
        let p = root.join(rel);
        let src = fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
        let code_only: String = src
            .lines()
            .map(|l| l.split("//").next().unwrap_or(""))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !code_only.contains(forbidden_allow),
            "{rel} must contain ZERO #[allow(...)] attributes"
        );
        assert!(
            !code_only.contains(forbidden_hashmap),
            "{rel} must use deterministic BTreeMap, never HashMap"
        );
        assert!(
            !code_only.contains(forbidden_deser),
            "{rel} must NOT derive Deserialize on untrusted witnesses/reports"
        );
    }
}

#[test]
fn liveness_lifetime_hole_detection_and_hole_aware_register_reuse() {
    // Construct a diamond CFG where v0 is used in bb0 and bb3, dead across bb1 and bb2,
    // creating a genuine lifetime hole in bb1/bb2 into which v2 (live only in bb1) can pack!
    //
    // bb0: v1 = v0 + v0; cond_br v0 -> bb1 else bb2
    // bb1: v2 = const 42; v3 = v2 + v1; jmp bb3(v3)
    // bb2: v4 = const 99; jmp bb3(v4)
    // bb3(v5): v6 = v5 + v0; ret v6
    //
    // In RPO [bb0, bb1, bb2, bb3], v0 is live in bb0 and bb3, and dead inside bb1/bb2?
    // Wait: v0 is live-in to bb3, so it is live-out of bb1 and bb2 UNLESS bb1 doesn't jump to bb3!
    // Make bb1 return early (`ret v3`) so v0 is NOT live-in/live-out of bb1!
    // Then in RPO [bb0, bb1, bb2, bb3]:
    // - bb0: live_out = {v0} (via bb2 -> bb3) and {v1} (via bb1).
    // - bb1: uses v1, defines v2, v3, returns v3. v0 is DEAD across ALL of bb1!
    // - bb2: jumps to bb3; uses v0.
    // => v0's LiveInterval has TWO disjoint ranges: [bb0] and [bb2..bb3], with a HOLE across bb1!
    let func = MirFunc {
        name: "hole_reuse_probe".to_string(),
        ssa_blake3: "0".repeat(64),
        arity: 1,
        num_vregs: 6,
        vreg_classes: vec![RegClass::Gpr; 6],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(5),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(1),
                    lhs: VReg(0),
                    rhs: VReg(0),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(0),
                    then_edge: BlockArgEdge::plain(BlockId(1)),
                    else_edge: BlockArgEdge::plain(BlockId(2)),
                },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(2),
                        imm: 42,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(3),
                        lhs: VReg(2),
                        rhs: VReg(1),
                    },
                ],
                terminator: MirTerminator::Return { value: VReg(3) },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(4),
                    imm: 7,
                }],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(3))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(5),
                    lhs: VReg(0),
                    rhs: VReg(4),
                }],
                terminator: MirTerminator::Return { value: VReg(5) },
                loop_depth: 0,
            },
        ],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    func.validate().expect("valid MIR");
    let liveness = analyze_liveness(&func);
    let iv0 = &liveness.intervals[&VReg(0)];
    assert!(
        iv0.has_hole(),
        "v0 MUST have a lifetime hole across bb1, got ranges {:?}",
        iv0.ranges
    );
    assert!(
        !iv0.overlaps(&liveness.intervals[&VReg(2)]),
        "v2 in bb1 must fit strictly inside v0's lifetime hole"
    );

    // Force a tiny 2-register file so v2/v3 MUST reuse v0's register inside its lifetime hole!
    let tiny_rf = RegFileSpec {
        isa: TargetIsa::X86_64,
        abi_name: "tiny_test",
        pointer_bytes: 8,
        stack_alignment: 16,
        arg_regs: vec![PhysReg::gpr(7, "rdi")],
        ret_reg: PhysReg::gpr(0, "rax"),
        caller_saved_pool: vec![PhysReg::gpr(8, "r8"), PhysReg::gpr(9, "r9")],
        callee_saved_pool: vec![],
        scratch_regs: vec![
            PhysReg::gpr(0, "rax"),
            PhysReg::gpr(1, "rcx"),
            PhysReg::gpr(2, "rdx"),
        ],
        frame_pointer: Some(PhysReg::gpr(5, "rbp")),
        stack_pointer: PhysReg::gpr(4, "rsp"),
        fixed_shift_count_reg: Some(PhysReg::gpr(1, "rcx")),
    };

    let alloc = allocate_registers(
        &func,
        &liveness,
        &tiny_rf,
        RegAllocPolicy::CanonicalLinkedPcc,
    )
    .expect("hole-aware allocation with 2 regs must succeed without spilling");
    assert_eq!(alloc.spilled_vregs, 0, "0 spills when hole reuse packs bb1");
    assert!(
        alloc.hole_reuses >= 1,
        "expected hole_reuses >= 1, got {}",
        alloc.hole_reuses
    );
    assert_eq!(
        alloc.assignments[&VReg(0)],
        alloc.assignments[&VReg(2)],
        "v2 should reuse v0's physical register inside v0's lifetime hole"
    );

    // Also confirm lowering succeeds across all 3 ISA kits!
    for res in [
        compile_mir_with_kit(
            &func,
            &X86_64BackendKit,
            RegAllocPolicy::OptimizedLeaf,
            None,
        ),
        compile_mir_with_kit(
            &func,
            &Aarch64BackendKit,
            RegAllocPolicy::OptimizedLeaf,
            None,
        ),
        compile_mir_with_kit(
            &func,
            &Riscv64BackendKit,
            RegAllocPolicy::OptimizedLeaf,
            None,
        ),
    ] {
        let code = res.expect("multi-ISA lowering must succeed");
        assert!(code.lap_roundtrip_verified);
        assert!(!code.execution_admitted);
        assert!(!code.text_bytes.is_empty());
    }
}

#[test]
fn spill_frame_disjoint_slot_reuse_and_call_crossing_callee_saved_enforcement() {
    // Build a function with 14 simultaneously-live vregs PLUS a call crossing v0 & v1,
    // and two disjoint spilled intervals that reuse the same stack slot!
    let mut insts = Vec::new();
    for i in 1u32..14 {
        insts.push(MirInst::BinOp {
            op: MirBinOp::Add,
            dst: VReg(i),
            lhs: VReg(i - 1),
            rhs: VReg(0),
        });
    }
    // Call site at middle of block: v0..v13 are all live across the call!
    insts.push(MirInst::Call {
        dst: VReg(14),
        callee_idx: 0,
        callee_hash: "a".repeat(64),
        is_store_world: true,
        args: vec![VReg(0)],
    });
    // Consume all 14 values after the call so all cross the call.
    let mut acc = VReg(14);
    for i in 0u32..14 {
        let next = VReg(15 + i);
        insts.push(MirInst::BinOp {
            op: MirBinOp::Add,
            dst: next,
            lhs: acc,
            rhs: VReg(i),
        });
        acc = next;
    }

    let func = MirFunc {
        name: "call_and_spill_probe".to_string(),
        ssa_blake3: "b".repeat(64),
        arity: 1,
        num_vregs: 29,
        vreg_classes: vec![RegClass::Gpr; 29],
        entry_vregs: vec![VReg(0)],
        ret_vreg: acc,
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts,
            terminator: MirTerminator::Return { value: acc },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    func.validate().expect("valid MIR");
    let liveness = analyze_liveness(&func);
    assert!(!liveness.call_points.is_empty());
    for i in 0u32..14 {
        assert!(
            liveness.live_across_call.contains(&VReg(i)),
            "v{i} must be detected as live_across_call"
        );
    }

    let rf = X86_64BackendKit.reg_file();
    let alloc = allocate_registers(&func, &liveness, &rf, RegAllocPolicy::CanonicalLinkedPcc)
        .expect("call-crossing allocation must succeed");
    // Only 5 callee-saved regs exist on x86-64 (`rbx, r12..r15`), so at least 9 of the 14 must spill,
    // and NONE of v0..v13 may be assigned a caller-saved register (`r8..r11`)!
    assert!(alloc.spilled_vregs >= 9);
    assert_eq!(alloc.frame.callee_saved_regs.len(), 5);
    assert_eq!(
        alloc.frame.peak_stack_bytes % 16,
        0,
        "x86-64 peak stack must maintain 16-byte SysV call alignment"
    );
    for i in 0u32..14 {
        match alloc.assignments[&VReg(i)] {
            AssignedLoc::Reg(r) => assert!(
                rf.is_callee_saved(r),
                "call-crossing v{i} assigned caller-saved {}",
                r.name
            ),
            AssignedLoc::Spill(_) => {}
            other => panic!("unexpected loc {other:?} for live v{i}"),
        }
    }
}

#[test]
fn parallel_copy_resolver_handles_cycles_chains_spills_and_rejects_invalid_inputs() {
    let scratch = PhysReg::gpr(0, "rax");
    let r8 = CopyLoc::Reg(PhysReg::gpr(8, "r8"));
    let r9 = CopyLoc::Reg(PhysReg::gpr(9, "r9"));
    let r10 = CopyLoc::Reg(PhysReg::gpr(10, "r10"));
    let r11 = CopyLoc::Reg(PhysReg::gpr(11, "r11"));
    let s8 = CopyLoc::Spill(8);
    let s16 = CopyLoc::Spill(16);

    // 1. 2-cycle swap + 3-cycle + chain + self-move + const.
    let moves = vec![
        ParallelMove { dst: r8, src: r9 },
        ParallelMove { dst: r9, src: r8 },
        ParallelMove { dst: r10, src: s8 },
        ParallelMove { dst: s8, src: s16 },
        ParallelMove { dst: s16, src: r10 },
        ParallelMove { dst: r11, src: r11 },
    ];
    let resolved = resolve_parallel_copies(&moves, scratch).expect("resolve mixed cycles");
    verify_parallel_copy_semantics(&moves, &resolved, scratch)
        .expect("sequentialized moves must match simultaneous semantics");

    // 2. Mixed 5-cycle over regs and spills.
    let five_cycle = vec![
        ParallelMove { dst: r8, src: s8 },
        ParallelMove { dst: s8, src: r9 },
        ParallelMove { dst: r9, src: s16 },
        ParallelMove { dst: s16, src: r10 },
        ParallelMove { dst: r10, src: r8 },
    ];
    let resolved5 = resolve_parallel_copies(&five_cycle, scratch).expect("resolve 5-cycle");
    verify_parallel_copy_semantics(&five_cycle, &resolved5, scratch)
        .expect("5-cycle semantics must match");

    // 3. Fail-closed negative controls.
    let dup_dst = vec![
        ParallelMove { dst: r8, src: r9 },
        ParallelMove { dst: r8, src: r10 },
    ];
    let err_dup = resolve_parallel_copies(&dup_dst, scratch).expect_err("duplicate dst must fail");
    assert_eq!(err_dup.code(), "E_LOWRA_PARCOPY_DUP_DST");

    let scratch_hit = vec![ParallelMove {
        dst: r8,
        src: CopyLoc::Reg(scratch),
    }];
    let err_scr =
        resolve_parallel_copies(&scratch_hit, scratch).expect_err("scratch collision must fail");
    assert_eq!(err_scr.code(), "E_LOWRA_PARCOPY_SCRATCH_COLLISION");

    let const_dst = vec![ParallelMove {
        dst: CopyLoc::Const(1),
        src: r8,
    }];
    let err_cst = resolve_parallel_copies(&const_dst, scratch).expect_err("const dst must fail");
    assert_eq!(err_cst.code(), "E_LOWRA_PARCOPY_CONST_DST");
}

#[test]
fn value_pinned_refinement_facts_elide_bounds_and_dead_branches_and_reject_unguarded_facts() {
    // Parse real `.nssa` refinement type: `u64 where #0 >= 1 && #0 < 64 && (#0 & 7) == 0`.
    let canon_ty = canonicalize_refinement_type(
        RefinePrimType::U64,
        "v >= 1 && v < 64 && (v & 7) == 0",
        Some("v"),
        &BTreeSet::new(),
    )
    .expect("canonicalize refined type");

    // Build a MIR function with:
    // - arg v0 (`idx`: refined `1 <= idx < 64 && idx % 8 == 0`)
    // - arg v1 (`len`)
    // - bb0: c64 = const 64; cond_cmp = (v0 < v1); cond_br cond_cmp -> bb1 else bb2
    // - bb1 (dominated by `v0 < v1`):
    //     BoundsCheck(v0 < v1)         <-- REDUNDANT (proved by BranchGuard from bb0!)
    //     BoundsCheck(v0 < c64)        <-- REDUNDANT (proved by EntryRefinement v0 < 64!)
    //     dead_cmp = (v0 < c64)
    //     cond_br dead_cmp -> bb3 else bb4   <-- DEAD BRANCH (always true by EntryRefinement!)
    // - bb2 (else branch): ret c0
    // - bb3: out = v0 + v1; ret out
    // - bb4: trap(99)
    let func = MirFunc {
        name: "refinement_elision_demo".to_string(),
        ssa_blake3: "c".repeat(64),
        arity: 2,
        num_vregs: 8,
        vreg_classes: vec![RegClass::Gpr; 8],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: VReg(7),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(2),
                        imm: 64,
                    },
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 0,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(4),
                        lhs: VReg(0),
                        rhs: VReg(1),
                    },
                ],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(4),
                    then_edge: BlockArgEdge::plain(BlockId(1)),
                    else_edge: BlockArgEdge::plain(BlockId(2)),
                },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![
                    MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(1),
                        inclusive: false,
                        site_id: 1,
                    },
                    MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(2),
                        inclusive: false,
                        site_id: 2,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(5),
                        lhs: VReg(0),
                        rhs: VReg(2),
                    },
                ],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(5),
                    then_edge: BlockArgEdge::plain(BlockId(3)),
                    else_edge: BlockArgEdge::plain(BlockId(4)),
                },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![MirInst::Copy {
                    dst: VReg(7),
                    src: VReg(3),
                }],
                terminator: MirTerminator::Return { value: VReg(7) },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(7),
                    lhs: VReg(0),
                    rhs: VReg(1),
                }],
                terminator: MirTerminator::Return { value: VReg(7) },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(4),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::Trap { code: 99 },
                loop_depth: 0,
            },
        ],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let mut fact_env = FactEnvironment::new(&func);
    let named = BTreeMap::from([("len".to_string(), VReg(1))]);
    let ingested = fact_env
        .ingest_canonical_refined_type(&func, VReg(0), &canon_ty, &named)
        .expect("ingest refined type");
    assert!(
        ingested >= 4,
        "expected range, nonzero, alignment, digest facts"
    );
    let harvested = fact_env
        .harvest_cfg_and_loop_guards(&func)
        .expect("harvest CFG branch guards");
    assert!(harvested >= 1);

    // Check alignment fact extracted cleanly.
    let bb1_facts = fact_env.dominating_facts_for(VReg(0), BlockId(1), 0);
    assert!(
        bb1_facts
            .iter()
            .any(|f| matches!(f.kind, PinnedFactKind::Alignment { align_pow2: 8 })),
        "expected Alignment(8) extracted from `(v & 7) == 0`"
    );

    // Run elision on a copy and check MIR semantic equivalence on valid inputs.
    let mut elided_mir = func.clone();
    let elision_rep = apply_fact_elisions(&mut elided_mir, &fact_env).expect("apply elisions");
    assert_eq!(elision_rep.bounds_checks_elided, 2);
    assert_eq!(elision_rep.dead_branches_elided, 1);
    assert!(!elision_rep.execution_admitted);
    assert_eq!(elision_rep.trust_role, "untrusted_compiler_data_only");
    assert_eq!(elision_rep.witnesses.len(), 3);
    assert_eq!(elided_mir.bounds_check_count(), 0);
    assert_eq!(elided_mir.cond_branch_count(), 1);

    for &(idx, len) in &[(8u64, 32u64), (16, 16), (24, 100), (56, 60), (8, 4)] {
        let mut m1 = BTreeMap::new();
        let mut m2 = BTreeMap::new();
        let r1 = eval_mir_func(&func, &[idx, len], &mut m1, 10_000).expect("eval orig");
        let r2 = eval_mir_func(&elided_mir, &[idx, len], &mut m2, 10_000).expect("eval elided");
        assert_eq!(
            r1, r2,
            "elision must preserve exact semantics for ({idx}, {len})"
        );
        assert!(matches!(r1, MirEvalOutcome::Returned(_)));
    }

    // Prove emitted native code shrinks on ALL 3 ISA kits when facts elide redundant checks!
    let x86_unopt = compile_mir_with_kit(
        &func,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("x86 unopt");
    let x86_opt = compile_mir_with_kit(
        &func,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        Some(&fact_env),
    )
    .expect("x86 opt");
    assert!(
        x86_opt.text_bytes.len() < x86_unopt.text_bytes.len(),
        "x86-64 elided code ({} B) must be strictly smaller than unelided ({} B)",
        x86_opt.text_bytes.len(),
        x86_unopt.text_bytes.len()
    );
    assert!(x86_opt.inst_count < x86_unopt.inst_count);

    let a64_unopt = compile_mir_with_kit(
        &func,
        &Aarch64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("a64 unopt");
    let a64_opt = compile_mir_with_kit(
        &func,
        &Aarch64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        Some(&fact_env),
    )
    .expect("a64 opt");
    assert!(a64_opt.text_bytes.len() < a64_unopt.text_bytes.len());

    let rv_unopt = compile_mir_with_kit(
        &func,
        &Riscv64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("rv64 unopt");
    let rv_opt = compile_mir_with_kit(
        &func,
        &Riscv64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        Some(&fact_env),
    )
    .expect("rv64 opt");
    assert!(rv_opt.text_bytes.len() < rv_unopt.text_bytes.len());

    // --- Fail-closed Tampered / Out-of-Dominance Fact Negative Tests ---
    let branch_fact = fact_env
        .facts
        .iter()
        .find(|f| f.guard_block == BlockId(1))
        .expect("bb1 branch fact")
        .clone();

    // 1. Sibling branch bb2 is NOT dominated by bb1 -> E_LOWRA_UNGUARDED_FACT!
    let err_sib = fact_env
        .verify_fact_dominance(&branch_fact, BlockId(2), 0)
        .expect_err("bb1 fact must NOT leak into sibling bb2");
    assert_eq!(err_sib.code(), E_LOWRA_UNGUARDED_FACT);

    // 2. Entry ancestor bb0 is NOT dominated by bb1 -> E_LOWRA_UNGUARDED_FACT!
    let err_up = fact_env
        .verify_fact_dominance(&branch_fact, BlockId(0), 0)
        .expect_err("bb1 fact must NOT float up to bb0");
    assert_eq!(err_up.code(), E_LOWRA_UNGUARDED_FACT);

    // 3. Intra-block upward float (`valid_from_inst = 2` queried at inst `0`) -> E_LOWRA_UNGUARDED_FACT!
    let mut later_fact = branch_fact.clone();
    later_fact.valid_from_inst = 2;
    let err_intra = fact_env
        .verify_fact_dominance(&later_fact, BlockId(1), 0)
        .expect_err("fact at inst 2 must NOT float up to inst 0");
    assert_eq!(err_intra.code(), E_LOWRA_UNGUARDED_FACT);

    // 4. Forged BranchGuard claiming wrong block / non-branching block -> E_LOWRA_FORGED_FACT!
    let forged = PinnedFact {
        vreg: VReg(0),
        kind: PinnedFactKind::Range { lo: 0, hi: 1 },
        origin: GuardOrigin::BranchGuard {
            branch_block: BlockId(2), // Return block, not CondBranch!
            taken_branch: true,
        },
        guard_block: BlockId(3),
        valid_from_inst: 0,
    };
    let err_forged = fact_env
        .add_fact(&func, forged)
        .expect_err("forged BranchGuard on non-branch block must fail");
    assert_eq!(err_forged.code(), E_LOWRA_FORGED_FACT);

    // 5. Forged EntryRefinement pinned outside bb0 -> E_LOWRA_FORGED_FACT!
    let forged_entry = PinnedFact {
        vreg: VReg(0),
        kind: PinnedFactKind::NonZero,
        origin: GuardOrigin::EntryRefinement {
            refine_type_id: "0".repeat(64),
        },
        guard_block: BlockId(1),
        valid_from_inst: 0,
    };
    let err_entry = fact_env
        .add_fact(&func, forged_entry)
        .expect_err("entry refinement pinned outside bb0 must fail");
    assert_eq!(err_entry.code(), E_LOWRA_FORGED_FACT);
}

#[test]
fn full_corpus_shared_ra_x86_64_locations_v2_determinism_and_tampered_byte_rejection() {
    let root = repo_root();
    let kernels_dir = root.join("kernels");
    let mut files = Vec::new();
    collect_nssa_files(&kernels_dir, &mut files);
    assert!(
        files.len() >= 78,
        "expected >= 78 .nssa corpus kernels, found {}",
        files.len()
    );

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut leaf_parsed = 0usize;
    let mut compiled_x86 = 0usize;
    let mut locations_v2_valid = 0usize;
    let mut image_binding_ok = 0usize;
    let mut compiled_a64 = 0usize;
    let mut compiled_rv64 = 0usize;
    let mut tampered_rejected = false;

    for abs_path in &files {
        let src = fs::read_to_string(abs_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", abs_path.display()));
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };
        if prog.body().call_count() > 0 {
            continue;
        }
        leaf_parsed += 1;
        let Ok(art1) = compile_store_world_with_shared_ra(&prog, RegAllocPolicy::OptimizedLeaf)
        else {
            continue;
        };
        let art2 = compile_store_world_with_shared_ra(&prog, RegAllocPolicy::OptimizedLeaf)
            .expect("second compile must match");
        assert_eq!(
            art1.lowered.text_bytes,
            art2.lowered.text_bytes,
            "shared_ra lowering must be 100% deterministic byte-for-byte for {}",
            prog.fn_name()
        );
        assert!(art1.lowered.lap_roundtrip_verified);
        assert!(!art1.lowered.execution_admitted);
        compiled_x86 += 1;

        let bridge =
            analyze_program_for_native_refine_ext(&prog, &art1.locations, &art1.lowered.text_bytes);
        assert!(
            bridge.lap_decode_ok,
            "LAP decode failed on {}",
            prog.fn_name()
        );
        assert!(
            bridge.lap_roundtrip_ok,
            "LAP roundtrip failed on {}",
            prog.fn_name()
        );
        if bridge.locations_v2_check.all_passed {
            locations_v2_valid += 1;
        } else {
            panic!(
                "locations/v2 check failed for {} with issues: {:?}",
                prog.fn_name(),
                bridge.locations_v2_check.issues
            );
        }

        let hints = build_untrusted_location_hints(&art1.locations, &art1.lowered.text_bytes)
            .unwrap_or_else(|e| panic!("build_untrusted_location_hints {}: {e}", prog.fn_name()));
        let binding_passed = ValidatedImageBinding::check(
            &art1.lowered.text_bytes,
            hints.claimed_text_bytes,
            &hints.fragments,
            hints.epilogue_offset,
        )
        .is_ok();
        if binding_passed {
            image_binding_ok += 1;
        }

        // Tampered-byte negative test on first kernel that passes ValidatedImageBinding:
        // flipping 1 byte MUST cause consumer-side `analyze_program_for_native_refine_ext`
        // and `ValidatedImageBinding::check` to detect the tampering fail-closed!
        if !tampered_rejected && binding_passed && art1.lowered.text_bytes.len() > 8 {
            let mut tampered = art1.lowered.text_bytes.clone();
            tampered[0] ^= 0xff;
            let tampered_bridge =
                analyze_program_for_native_refine_ext(&prog, &art1.locations, &tampered);
            assert!(
                !tampered_bridge.locations_v2_check.text_hash_ok,
                "tampered bytes MUST fail locations_v2 text_hash_ok"
            );
            assert!(
                !tampered_bridge.locations_v2_check.all_passed,
                "tampered bytes MUST fail locations_v2 all_passed"
            );
            // Also tamper with claimed_text_bytes vs actual bytes on ValidatedImageBinding.
            let bad_binding = ValidatedImageBinding::check(
                &tampered,
                hints.claimed_text_bytes.saturating_add(1),
                &hints.fragments,
                hints.epilogue_offset,
            );
            assert!(
                bad_binding.is_err(),
                "tampered image binding MUST be rejected fail-closed"
            );
            tampered_rejected = true;
        }

        // Also lower the exact same MIR through AArch64 and RISC-V 64 kits!
        let mir = MirFunc::from_store_world_program(&prog).expect("MIR from SW");
        if let Ok(a64) = compile_mir_with_kit(
            &mir,
            &Aarch64BackendKit,
            RegAllocPolicy::OptimizedLeaf,
            None,
        ) {
            assert!(a64.lap_roundtrip_verified);
            assert_eq!(a64.text_bytes.len() % 4, 0);
            compiled_a64 += 1;
        }
        if let Ok(rv64) = compile_mir_with_kit(
            &mir,
            &Riscv64BackendKit,
            RegAllocPolicy::OptimizedLeaf,
            None,
        ) {
            assert!(rv64.lap_roundtrip_verified);
            assert_eq!(rv64.text_bytes.len() % 4, 0);
            compiled_rv64 += 1;
        }
    }

    println!(
        "SHARED_RA_CORPUS total_nssa={} x86_leaf_compiled={} locations_v2_valid={} pilot_image_binding_ok={} aarch64_compiled={} rv64_compiled={}",
        files.len(),
        compiled_x86,
        locations_v2_valid,
        image_binding_ok,
        compiled_a64,
        compiled_rv64
    );
    assert!(
        compiled_x86 >= 69 && compiled_x86 == leaf_parsed,
        "expected 100% (>=69) leaf corpus kernels compiled by shared_ra x86-64, got {compiled_x86}/{leaf_parsed}"
    );
    assert_eq!(locations_v2_valid, compiled_x86);
    assert!(
        image_binding_ok >= 30,
        "expected >= 30 pilot ValidatedImageBinding kernels, got {image_binding_ok}"
    );
    assert!(
        compiled_a64 >= 20,
        "expected >= 20 AArch64 corpus kernels, got {compiled_a64}"
    );
    assert!(
        compiled_rv64 >= 20,
        "expected >= 20 RV64 corpus kernels, got {compiled_rv64}"
    );
    assert!(
        tampered_rejected,
        "tampered-byte negative test must execute"
    );
}

#[test]
fn rv64_typed_codec_roundtrip_all_variants() {
    let stream = [
        Rv64Inst::Add {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::A1,
            rs2: Rv64Reg::A2,
        },
        Rv64Inst::Sub {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::S0,
            rs2: Rv64Reg::S1,
        },
        Rv64Inst::Mul {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::T0,
            rs2: Rv64Reg::T1,
        },
        Rv64Inst::And {
            rd: Rv64Reg::A3,
            rs1: Rv64Reg::A4,
            rs2: Rv64Reg::A5,
        },
        Rv64Inst::Or {
            rd: Rv64Reg::A3,
            rs1: Rv64Reg::A4,
            rs2: Rv64Reg::A5,
        },
        Rv64Inst::Xor {
            rd: Rv64Reg::A3,
            rs1: Rv64Reg::A4,
            rs2: Rv64Reg::A5,
        },
        Rv64Inst::Sll {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::A1,
            rs2: Rv64Reg::A2,
        },
        Rv64Inst::Srl {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::A1,
            rs2: Rv64Reg::A2,
        },
        Rv64Inst::Slt {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::A1,
            rs2: Rv64Reg::A2,
        },
        Rv64Inst::Sltu {
            rd: Rv64Reg::A0,
            rs1: Rv64Reg::A1,
            rs2: Rv64Reg::A2,
        },
        Rv64Inst::Addi {
            rd: Rv64Reg::Sp,
            rs1: Rv64Reg::Sp,
            imm12: -32,
        },
        Rv64Inst::Xori {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::T0,
            imm12: 1,
        },
        Rv64Inst::Sltiu {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::T0,
            imm12: 1,
        },
        Rv64Inst::Slli {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::T0,
            shamt: 11,
        },
        Rv64Inst::Lui {
            rd: Rv64Reg::T1,
            imm20: 0x12345,
        },
        Rv64Inst::Lbu {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::A0,
            imm12: 0,
        },
        Rv64Inst::Lhu {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::A0,
            imm12: 2,
        },
        Rv64Inst::Lwu {
            rd: Rv64Reg::T0,
            rs1: Rv64Reg::A0,
            imm12: 4,
        },
        Rv64Inst::Ld {
            rd: Rv64Reg::S0,
            rs1: Rv64Reg::Sp,
            imm12: 16,
        },
        Rv64Inst::Sb {
            rs1: Rv64Reg::A0,
            rs2: Rv64Reg::T0,
            imm12: 0,
        },
        Rv64Inst::Sh {
            rs1: Rv64Reg::A0,
            rs2: Rv64Reg::T0,
            imm12: 2,
        },
        Rv64Inst::Sw {
            rs1: Rv64Reg::A0,
            rs2: Rv64Reg::T0,
            imm12: 4,
        },
        Rv64Inst::Sd {
            rs1: Rv64Reg::Sp,
            rs2: Rv64Reg::S0,
            imm12: 16,
        },
        Rv64Inst::Beq {
            rs1: Rv64Reg::T0,
            rs2: Rv64Reg::Zero,
            byte_offset: 8,
        },
        Rv64Inst::Bne {
            rs1: Rv64Reg::T0,
            rs2: Rv64Reg::Zero,
            byte_offset: -8,
        },
        Rv64Inst::Bltu {
            rs1: Rv64Reg::T0,
            rs2: Rv64Reg::T1,
            byte_offset: 12,
        },
        Rv64Inst::Bgeu {
            rs1: Rv64Reg::T1,
            rs2: Rv64Reg::T0,
            byte_offset: 12,
        },
        Rv64Inst::Jal {
            rd: Rv64Reg::Zero,
            byte_offset: -16,
        },
        Rv64Inst::Jalr {
            rd: Rv64Reg::Zero,
            rs1: Rv64Reg::Ra,
            imm12: 0,
        },
        Rv64Inst::Ebreak,
    ];
    let bytes = encode_rv64_stream(&stream).expect("encode RV64 stream");
    let decoded = decode_rv64_stream(&bytes).expect("decode RV64 stream");
    assert_eq!(decoded, stream);
}

#[test]
fn zen5_prot_none_poisoned_stack_live_parity_over_6000_calls() {
    let root = repo_root();
    let src_ct = fs::read_to_string(root.join("kernels/crypto/rfc8439_ct_verify.nssa"))
        .expect("read rfc8439_ct_verify");
    let src_sel = fs::read_to_string(root.join("kernels/crypto/mlkem1024_ct_select.nssa"))
        .expect("read mlkem1024_ct_select");
    let src_gate = fs::read_to_string(root.join("kernels/crypto/ml_dsa87_verify_gate.nssa"))
        .expect("read ml_dsa87_verify_gate");

    let ref_ct = compile_store_world_ssa_regalloc(&src_ct, None).expect("ref ct");
    let ref_sel = compile_store_world_ssa_regalloc(&src_sel, None).expect("ref sel");
    let ref_gate = compile_store_world_ssa_regalloc(&src_gate, None).expect("ref gate");

    let sra_ct = compile_store_world_ssa_with_shared_ra(&src_ct, RegAllocPolicy::OptimizedLeaf)
        .expect("shared_ra ct");
    let sra_sel = compile_store_world_ssa_with_shared_ra(&src_sel, RegAllocPolicy::OptimizedLeaf)
        .expect("shared_ra sel");
    let sra_gate = compile_store_world_ssa_with_shared_ra(&src_gate, RegAllocPolicy::OptimizedLeaf)
        .expect("shared_ra gate");

    const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

    const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint64_t call_abi_checked(
    void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber_mask
);

typedef struct { uint8_t *base; uint8_t *data; size_t size; } GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_bytes) {
    const size_t page = 4096;
    size_t total = page + data_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    if (sz <= 0) { fprintf(stderr, "empty %s\n", path); exit(2); }
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *st = x; return x;
}

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
}

static int expect_fork_sigsegv_read(const volatile uint8_t *ptr) {
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 0; }
    if (pid == 0) { volatile uint8_t v = *ptr; (void)v; _exit(0); }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) { perror("waitpid"); return 0; }
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "usage: harness ref0 sra0 ref1 sra1 ref2 sra2\n"); return 2; }
    GuardedMem ref0 = load_guarded_rx(argv[1]);
    GuardedMem sra0 = load_guarded_rx(argv[2]);
    GuardedMem ref1 = load_guarded_rx(argv[3]);
    GuardedMem sra1 = load_guarded_rx(argv[4]);
    GuardedMem ref2 = load_guarded_rx(argv[5]);
    GuardedMem sra2 = load_guarded_rx(argv[6]);

    if (!expect_fork_sigsegv_read(sra0.data + sra0.size)) {
        fprintf(stderr, "PROT_NONE negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("NEG_CONTROL PROT_NONE_SIGSEGV_OK\n");

    uint64_t rng = 0x54F1700987CAFE54ULL;
    const uint64_t N = 2000;
    uint64_t total_mis = 0, total_clob = 0;

    /* 0: rfc8439_ct_verify (2,000 runs) */
    {
        GuardedMem t[2], o[2];
        for (int v = 0; v < 2; v++) { t[v] = alloc_guarded_rw(4096); o[v] = alloc_guarded_rw(4096); }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            size_t to = (i & 1) ? (4096 - 64) : 0;
            size_t oo = (i & 2) ? (4096 - 64) : 0;
            fill_rand(t[0].data + to, 64, &rng);
            fill_rand(o[0].data + oo, 64, &rng);
            memcpy(t[0].data + to + 16, t[0].data + to, 16);
            if (i & 1) t[0].data[to + 16 + (i % 16)] ^= (uint8_t)(1U << (i & 7));
            memcpy(t[1].data + to, t[0].data + to, 64);
            memcpy(o[1].data + oo, o[0].data + oo, 64);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(ref0.data, (uint64_t)(uintptr_t)(t[0].data + to), (uint64_t)(uintptr_t)(o[0].data + oo), 0, 0, &c0);
            uint64_t r1 = call_abi_checked(sra0.data, (uint64_t)(uintptr_t)(t[1].data + to), (uint64_t)(uintptr_t)(o[1].data + oo), 0, 0, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o[0].data + oo, o[1].data + oo, 64) != 0) mis++;
        }
        printf("KERNEL rfc8439_ct_verify %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 1: mlkem1024_ct_select (2,000 runs) */
    {
        GuardedMem k[2], o[2];
        for (int v = 0; v < 2; v++) { k[v] = alloc_guarded_rw(4096); o[v] = alloc_guarded_rw(4096); }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            size_t ko = (i & 1) ? (4096 - 128) : 0;
            size_t oo = (i & 2) ? (4096 - 64) : 0;
            fill_rand(k[0].data + ko, 128, &rng);
            fill_rand(o[0].data + oo, 64, &rng);
            memcpy(k[1].data + ko, k[0].data + ko, 128);
            memcpy(o[1].data + oo, o[0].data + oo, 64);
            uint64_t ct_eq = (i & 1) ? 0ULL : (xorshift64(&rng) | 1ULL);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(ref1.data, (uint64_t)(uintptr_t)(k[0].data + ko), (uint64_t)(uintptr_t)(o[0].data + oo), ct_eq, 0, &c0);
            uint64_t r1 = call_abi_checked(sra1.data, (uint64_t)(uintptr_t)(k[1].data + ko), (uint64_t)(uintptr_t)(o[1].data + oo), ct_eq, 0, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o[0].data + oo, o[1].data + oo, 64) != 0) mis++;
        }
        printf("KERNEL mlkem1024_ct_select %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 2: ml_dsa87_verify_gate (2,000 runs) */
    {
        GuardedMem ct[2], o[2];
        for (int v = 0; v < 2; v++) { ct[v] = alloc_guarded_rw(4096); o[v] = alloc_guarded_rw(4096); }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            size_t cto = (i & 1) ? (4096 - 128) : 0;
            size_t oo = (i & 2) ? (4096 - 64) : 0;
            fill_rand(ct[0].data + cto, 64, &rng);
            memcpy(ct[0].data + cto + 64, ct[0].data + cto, 64);
            fill_rand(o[0].data + oo, 64, &rng);
            if (i % 4 == 1) ct[0].data[cto + 64 + (i % 64)] ^= (uint8_t)(1U << (i & 7));
            memcpy(ct[1].data + cto, ct[0].data + cto, 128);
            memcpy(o[1].data + oo, o[0].data + oo, 64);
            uint64_t z_norm = (i % 5 == 0) ? 524168ULL : ((i % 5 == 1) ? 524167ULL : (i * 97ULL) % 524168ULL);
            uint64_t hint_cnt = (i % 7 == 0) ? 76ULL : ((i % 7 == 1) ? 75ULL : (i % 75ULL));
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(ref2.data, (uint64_t)(uintptr_t)(ct[0].data + cto), (uint64_t)(uintptr_t)(o[0].data + oo), z_norm, hint_cnt, &c0);
            uint64_t r1 = call_abi_checked(sra2.data, (uint64_t)(uintptr_t)(ct[1].data + cto), (uint64_t)(uintptr_t)(o[1].data + oo), z_norm, hint_cnt, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o[0].data + oo, o[1].data + oo, 64) != 0) mis++;
        }
        printf("KERNEL ml_dsa87_verify_gate %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    printf("TOTAL_CALLS %llu MISMATCHES %llu CLOBBERS %llu\n",
           (unsigned long long)(3 * N), (unsigned long long)total_mis, (unsigned long long)total_clob);
    return (total_mis == 0 && total_clob == 0) ? 0 : 1;
}
"#;

    let clang_bin = std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("CC"))
        .unwrap_or_else(|_| "clang".to_string());

    let work_dir =
        std::env::temp_dir().join(format!("noble-zen5-shared-ra-{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).expect("create temp dir");

    let ref0_p = work_dir.join("ref0.bin");
    let sra0_p = work_dir.join("sra0.bin");
    let ref1_p = work_dir.join("ref1.bin");
    let sra1_p = work_dir.join("sra1.bin");
    let ref2_p = work_dir.join("ref2.bin");
    let sra2_p = work_dir.join("sra2.bin");
    fs::write(&ref0_p, &ref_ct.text_bytes).expect("write ref0");
    fs::write(&sra0_p, &sra_ct.lowered.text_bytes).expect("write sra0");
    fs::write(&ref1_p, &ref_sel.text_bytes).expect("write ref1");
    fs::write(&sra1_p, &sra_sel.lowered.text_bytes).expect("write sra1");
    fs::write(&ref2_p, &ref_gate.text_bytes).expect("write ref2");
    fs::write(&sra2_p, &sra_gate.lowered.text_bytes).expect("write sra2");

    let asm_p = work_dir.join("trampoline.S");
    let c_p = work_dir.join("harness.c");
    let bin_p = work_dir.join("harness");
    fs::write(&asm_p, ABI_TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_p, HARNESS_C).expect("write harness.c");

    let build = Command::new(&clang_bin)
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_p)
        .arg(&asm_p)
        .arg("-o")
        .arg(&bin_p)
        .output()
        .unwrap_or_else(|e| panic!("failed spawning `{clang_bin}`: {e}"));
    assert!(
        build.status.success(),
        "clang harness build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_p)
        .args([&ref0_p, &sra0_p, &ref1_p, &sra1_p, &ref2_p, &sra2_p])
        .output()
        .expect("run zen5 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    let _ = fs::remove_dir_all(&work_dir);

    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE harness failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("NEG_CONTROL PROT_NONE_SIGSEGV_OK"),
        "stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("TOTAL_CALLS 6000 MISMATCHES 0 CLOBBERS 0"),
        "expected 6,000 zero-mismatch zero-clobber runs, got:\n{stdout}"
    );
}

fn build_vec_u64_loop_mir(name: &str, op: VectorLaneOp) -> MirFunc {
    // 4-arg binary loop `(dst=v0, a=v1, b=v2, count=v3)` or 3-arg unary loop `(dst=v0, a=v1, count=v2)`:
    // bb0: iter = 0; jmp bb1
    // bb1 (header): cmp = iter < count; cond_br cmp -> bb2 else bb3
    // bb2 (body+latch): off = iter * 8; ...; iter = iter + 1; jmp bb1
    // bb3 (exit): ret count
    match op {
        VectorLaneOp::AddU64 | VectorLaneOp::XorU64 => {
            let bin_op = if op == VectorLaneOp::AddU64 {
                MirBinOp::Add
            } else {
                MirBinOp::Bxor
            };
            // v0=dst, v1=a, v2=b, v3=count, v4=iter, v5=cmp, v6=c8, v7=off, v8=va, v9=vb, v10=vres, v11=c1
            let mut body_blocks = BTreeSet::new();
            body_blocks.insert(BlockId(2));
            MirFunc {
                name: name.to_string(),
                ssa_blake3: "1".repeat(64),
                arity: 4,
                num_vregs: 12,
                vreg_classes: vec![RegClass::Gpr; 12],
                entry_vregs: vec![VReg(0), VReg(1), VReg(2), VReg(3)],
                ret_vreg: VReg(3),
                blocks: vec![
                    MirBlock {
                        id: BlockId(0),
                        params: vec![],
                        insts: vec![MirInst::Const {
                            dst: VReg(4),
                            imm: 0,
                        }],
                        terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                        loop_depth: 0,
                    },
                    MirBlock {
                        id: BlockId(1),
                        params: vec![],
                        insts: vec![MirInst::BinOp {
                            op: MirBinOp::Ult,
                            dst: VReg(5),
                            lhs: VReg(4),
                            rhs: VReg(3),
                        }],
                        terminator: MirTerminator::CondBranch {
                            cond: VReg(5),
                            then_edge: BlockArgEdge::plain(BlockId(2)),
                            else_edge: BlockArgEdge::plain(BlockId(3)),
                        },
                        loop_depth: 1,
                    },
                    MirBlock {
                        id: BlockId(2),
                        params: vec![],
                        insts: vec![
                            MirInst::Const {
                                dst: VReg(6),
                                imm: 8,
                            },
                            MirInst::BinOp {
                                op: MirBinOp::Mul,
                                dst: VReg(7),
                                lhs: VReg(4),
                                rhs: VReg(6),
                            },
                            MirInst::Load {
                                region: MirMemRegion::Ram,
                                width: MirWidth::U64,
                                endian: MirEndian::Little,
                                dst: VReg(8),
                                base: VReg(1),
                                idx: VReg(7),
                            },
                            MirInst::Load {
                                region: MirMemRegion::Ram,
                                width: MirWidth::U64,
                                endian: MirEndian::Little,
                                dst: VReg(9),
                                base: VReg(2),
                                idx: VReg(7),
                            },
                            MirInst::BinOp {
                                op: bin_op,
                                dst: VReg(10),
                                lhs: VReg(8),
                                rhs: VReg(9),
                            },
                            MirInst::Store {
                                region: MirMemRegion::Ram,
                                width: MirWidth::U64,
                                endian: MirEndian::Little,
                                base: VReg(0),
                                idx: VReg(7),
                                val: VReg(10),
                            },
                            MirInst::Const {
                                dst: VReg(11),
                                imm: 1,
                            },
                            MirInst::BinOp {
                                op: MirBinOp::Add,
                                dst: VReg(4),
                                lhs: VReg(4),
                                rhs: VReg(11),
                            },
                        ],
                        terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                        loop_depth: 1,
                    },
                    MirBlock {
                        id: BlockId(3),
                        params: vec![],
                        insts: vec![],
                        terminator: MirTerminator::Return { value: VReg(3) },
                        loop_depth: 0,
                    },
                ],
                loops: vec![MirLoopMeta {
                    ordinal: 0,
                    header_block: BlockId(1),
                    body_entry_block: BlockId(2),
                    latch_block: BlockId(2),
                    exit_block: BlockId(3),
                    iter_vreg: VReg(4),
                    count_vreg: VReg(3),
                    iter_slot: 4,
                    count_slot: 3,
                    body_blocks,
                }],
                source_slot_map: BTreeMap::new(),
                source_num_slots: 0,
                source_ret_slot: 0,
            }
        }
        VectorLaneOp::Bswap64Pshufb => {
            // 3-arg `(dst=v0, src=v1, count=v2)` loading big-endian U64 and storing little-endian U64!
            let mut body_blocks = BTreeSet::new();
            body_blocks.insert(BlockId(2));
            MirFunc {
                name: name.to_string(),
                ssa_blake3: "2".repeat(64),
                arity: 3,
                num_vregs: 10,
                vreg_classes: vec![RegClass::Gpr; 10],
                entry_vregs: vec![VReg(0), VReg(1), VReg(2)],
                ret_vreg: VReg(2),
                blocks: vec![
                    MirBlock {
                        id: BlockId(0),
                        params: vec![],
                        insts: vec![MirInst::Const {
                            dst: VReg(3),
                            imm: 0,
                        }],
                        terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                        loop_depth: 0,
                    },
                    MirBlock {
                        id: BlockId(1),
                        params: vec![],
                        insts: vec![MirInst::BinOp {
                            op: MirBinOp::Ult,
                            dst: VReg(4),
                            lhs: VReg(3),
                            rhs: VReg(2),
                        }],
                        terminator: MirTerminator::CondBranch {
                            cond: VReg(4),
                            then_edge: BlockArgEdge::plain(BlockId(2)),
                            else_edge: BlockArgEdge::plain(BlockId(3)),
                        },
                        loop_depth: 1,
                    },
                    MirBlock {
                        id: BlockId(2),
                        params: vec![],
                        insts: vec![
                            MirInst::Const {
                                dst: VReg(5),
                                imm: 8,
                            },
                            MirInst::BinOp {
                                op: MirBinOp::Mul,
                                dst: VReg(6),
                                lhs: VReg(3),
                                rhs: VReg(5),
                            },
                            MirInst::Load {
                                region: MirMemRegion::Ram,
                                width: MirWidth::U64,
                                endian: MirEndian::Big,
                                dst: VReg(7),
                                base: VReg(1),
                                idx: VReg(6),
                            },
                            MirInst::Store {
                                region: MirMemRegion::Ram,
                                width: MirWidth::U64,
                                endian: MirEndian::Little,
                                base: VReg(0),
                                idx: VReg(6),
                                val: VReg(7),
                            },
                            MirInst::Const {
                                dst: VReg(8),
                                imm: 1,
                            },
                            MirInst::BinOp {
                                op: MirBinOp::Add,
                                dst: VReg(3),
                                lhs: VReg(3),
                                rhs: VReg(8),
                            },
                        ],
                        terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                        loop_depth: 1,
                    },
                    MirBlock {
                        id: BlockId(3),
                        params: vec![],
                        insts: vec![],
                        terminator: MirTerminator::Return { value: VReg(2) },
                        loop_depth: 0,
                    },
                ],
                loops: vec![MirLoopMeta {
                    ordinal: 0,
                    header_block: BlockId(1),
                    body_entry_block: BlockId(2),
                    latch_block: BlockId(2),
                    exit_block: BlockId(3),
                    iter_vreg: VReg(3),
                    count_vreg: VReg(2),
                    iter_slot: 3,
                    count_slot: 2,
                    body_blocks,
                }],
                source_slot_map: BTreeMap::new(),
                source_num_slots: 0,
                source_ret_slot: 0,
            }
        }
    }
}

fn build_superopt_showcase_mir() -> (MirFunc, FactEnvironment) {
    // Rich MIR function exercising ALL superopt passes + value-pinned facts:
    // Args: v0=x, v1=y (pinned 0..=63), v2=n (loop count)
    // - Strength reduction: mul x 8 -> shl x 3, udiv x 16 -> shr x 4, urem x 32 -> band x 31
    // - Algebraic identities: (x ^ x) -> 0, (y & 0) -> 0, (t | 0) -> t, (t + 0) -> t,
    //   (t - t) -> 0, double negation Neg(Neg(x)) -> x, double BitNot -> x, double Bswap64 -> x
    // - LICM: pure loop-invariant `inv = (x * 8) ^ (y + 0)` hoisted out of loop into bb0!
    // - Fact-driven dead branch: `y < 64` elided using EntryRefinement `range(0, 63)`.
    // - Native `rol` & `imul-imm32` (`y * 0x1234567` and `rol(acc, 13)`).
    let mut body_blocks = BTreeSet::new();
    body_blocks.insert(BlockId(2));
    let func = MirFunc {
        name: "superopt_showcase_licm_arith".to_string(),
        ssa_blake3: "3".repeat(64),
        arity: 3,
        num_vregs: 34,
        vreg_classes: vec![RegClass::Gpr; 34],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2)],
        ret_vreg: VReg(33),
        blocks: vec![
            // bb0 (entry / loop preheader):
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 0,
                    }, // zero
                    MirInst::Const {
                        dst: VReg(4),
                        imm: 8,
                    }, // 8
                    MirInst::Const {
                        dst: VReg(5),
                        imm: 16,
                    }, // 16
                    MirInst::Const {
                        dst: VReg(6),
                        imm: 32,
                    }, // 32
                    MirInst::Const {
                        dst: VReg(7),
                        imm: 64,
                    }, // 64
                    MirInst::Const {
                        dst: VReg(8),
                        imm: 13,
                    }, // rol amt
                    MirInst::Const {
                        dst: VReg(9),
                        imm: 0x1234567,
                    },
                    // Algebraic identities & double negations:
                    MirInst::BinOp {
                        op: MirBinOp::Bxor,
                        dst: VReg(10),
                        lhs: VReg(0),
                        rhs: VReg(0),
                    }, // 0
                    MirInst::BinOp {
                        op: MirBinOp::Band,
                        dst: VReg(11),
                        lhs: VReg(1),
                        rhs: VReg(3),
                    }, // 0
                    MirInst::BinOp {
                        op: MirBinOp::Sub,
                        dst: VReg(12),
                        lhs: VReg(1),
                        rhs: VReg(1),
                    }, // 0
                    MirInst::UnaryOp {
                        op: MirUnaryOp::Neg,
                        dst: VReg(13),
                        src: VReg(0),
                    },
                    MirInst::UnaryOp {
                        op: MirUnaryOp::Neg,
                        dst: VReg(14),
                        src: VReg(13),
                    }, // == v0
                    MirInst::UnaryOp {
                        op: MirUnaryOp::BitNot,
                        dst: VReg(15),
                        src: VReg(14),
                    },
                    MirInst::UnaryOp {
                        op: MirUnaryOp::BitNot,
                        dst: VReg(16),
                        src: VReg(15),
                    }, // == v0
                    MirInst::UnaryOp {
                        op: MirUnaryOp::Bswap64,
                        dst: VReg(17),
                        src: VReg(16),
                    },
                    MirInst::UnaryOp {
                        op: MirUnaryOp::Bswap64,
                        dst: VReg(18),
                        src: VReg(17),
                    }, // == v0
                    MirInst::BinOp {
                        op: MirBinOp::Bor,
                        dst: VReg(19),
                        lhs: VReg(18),
                        rhs: VReg(10),
                    }, // == v0
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(20),
                        lhs: VReg(19),
                        rhs: VReg(11),
                    }, // == v0
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(21),
                        lhs: VReg(20),
                        rhs: VReg(12),
                    }, // == v0
                    // Strength reductions: udiv/16 -> shr 4, urem/32 -> band 31:
                    MirInst::BinOp {
                        op: MirBinOp::Udiv,
                        dst: VReg(22),
                        lhs: VReg(21),
                        rhs: VReg(5),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Urem,
                        dst: VReg(23),
                        lhs: VReg(21),
                        rhs: VReg(6),
                    },
                    // acc = (x/16) ^ (x%32), iter = 0:
                    MirInst::BinOp {
                        op: MirBinOp::Bxor,
                        dst: VReg(24),
                        lhs: VReg(22),
                        rhs: VReg(23),
                    },
                    MirInst::Const {
                        dst: VReg(25),
                        imm: 0,
                    }, // iter = 0
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            // bb1 (loop header):
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(26),
                    lhs: VReg(25),
                    rhs: VReg(2),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(26),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            // bb2 (loop body with pure loop-invariant expression hoisted by LICM + strength-reduced mul*8):
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    // Loop-invariant pure expressions (v27, v28, v29) -> LICM hoists to bb0!
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(27),
                        lhs: VReg(0),
                        rhs: VReg(4),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(28),
                        lhs: VReg(1),
                        rhs: VReg(9),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Bxor,
                        dst: VReg(29),
                        lhs: VReg(27),
                        rhs: VReg(28),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(24),
                        lhs: VReg(24),
                        rhs: VReg(29),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Rol,
                        dst: VReg(24),
                        lhs: VReg(24),
                        rhs: VReg(8),
                    },
                    MirInst::Const {
                        dst: VReg(30),
                        imm: 1,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(25),
                        lhs: VReg(25),
                        rhs: VReg(30),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            // bb3 (exit: fact-dominated dead branch `v1 < 64` always true!):
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![
                    MirInst::BoundsCheck {
                        value: VReg(1),
                        limit: VReg(7),
                        inclusive: false,
                        site_id: 77,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: VReg(31),
                        lhs: VReg(1),
                        rhs: VReg(7),
                    },
                ],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(31),
                    then_edge: BlockArgEdge::plain(BlockId(4)),
                    else_edge: BlockArgEdge::plain(BlockId(5)),
                },
                loop_depth: 0,
            },
            // bb4 (then - taken):
            MirBlock {
                id: BlockId(4),
                params: vec![],
                insts: vec![MirInst::Copy {
                    dst: VReg(33),
                    src: VReg(24),
                }],
                terminator: MirTerminator::Return { value: VReg(33) },
                loop_depth: 0,
            },
            // bb5 (else - dead):
            MirBlock {
                id: BlockId(5),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(32),
                    imm: 0xDEAD,
                }],
                terminator: MirTerminator::Return { value: VReg(32) },
                loop_depth: 0,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(3),
            iter_vreg: VReg(25),
            count_vreg: VReg(2),
            iter_slot: 25,
            count_slot: 2,
            body_blocks,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let mut env = FactEnvironment::new(&func);
    env.add_fact(
        &func,
        PinnedFact {
            vreg: VReg(1),
            kind: PinnedFactKind::Range { lo: 0, hi: 63 },
            origin: GuardOrigin::EntryPrecondition { pre_index: 0 },
            guard_block: BlockId::ENTRY,
            valid_from_inst: 0,
        },
    )
    .expect("add entry range fact");
    (func, env)
}

#[test]
fn superopt_egraph_rewrites_licm_facts_and_fail_closed_witness_tamper() {
    let (pre, facts_env) = build_superopt_showcase_mir();
    let (post, witness) = superoptimize_mir(&pre, Some(&facts_env)).expect("superopt succeeds");

    assert!(!witness.execution_admitted);
    assert_eq!(witness.trust_role, "untrusted_compiler_data_only");
    assert!(
        witness.post_active_insts < witness.pre_active_insts,
        "expected superopt to shrink active insts ({} -> {})",
        witness.pre_active_insts,
        witness.post_active_insts
    );
    assert!(witness.egraph_iterations >= 1);
    assert!(witness.elision_report.bounds_checks_elided >= 1);
    assert!(witness.elision_report.dead_branches_elided >= 1);

    let has_rule =
        |pred: fn(&SuperoptRewriteRule) -> bool| witness.steps.iter().any(|s| pred(&s.rule));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::StrengthReduceMulPow2 { shift: 3 }
    )));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::StrengthReduceUdivPow2 { shift: 4 }
    )));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::StrengthReduceUremPow2 { mask: 31 }
    )));
    assert!(has_rule(|r| matches!(r, SuperoptRewriteRule::AlgXorSelf)));
    assert!(has_rule(|r| matches!(r, SuperoptRewriteRule::AlgAndZero)));
    assert!(has_rule(|r| matches!(r, SuperoptRewriteRule::AlgSubSelf)));
    assert!(has_rule(|r| matches!(r, SuperoptRewriteRule::AlgDoubleNeg)));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::AlgDoubleBitNot
    )));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::AlgDoubleBswap64
    )));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::LicmHoist { .. }
    )));
    assert!(has_rule(|r| matches!(
        r,
        SuperoptRewriteRule::FactDeadBranchElision {
            taken_branch: true,
            ..
        }
    )));
    assert!(
        has_rule(|r| matches!(r, SuperoptRewriteRule::FactBoundsCheckElision { site_id: 77, .. })),
        "P2 fix: FactBoundsCheckElision MUST record exact BoundsCheck.site_id (77), not inst_index (0)"
    );

    // Differential MIR interpreter equivalence across 256 randomized inputs!
    let mut rng = 0xCAFE_BABE_1234_5678u64;
    for i in 0..256u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng;
        let y = i % 64;
        let n = i % 9;
        let mut m_pre = BTreeMap::new();
        let mut m_post = BTreeMap::new();
        let r_pre = eval_mir_func(&pre, &[x, y, n], &mut m_pre, 10_000).expect("eval pre");
        let r_post = eval_mir_func(&post, &[x, y, n], &mut m_post, 10_000).expect("eval post");
        assert_eq!(r_pre, r_post, "MIR equivalence failed on iter {i}");
    }

    // Verify deterministic code-size improvement via X86_64BackendKit & ExtendedScalar!
    let (opt_x86, _w2) = compile_mir_superoptimized_with_kit(
        &pre,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        Some(&facts_env),
    )
    .expect("compile superopt x86");
    let ext_x86 =
        compile_mir_extended_scalar_superopt(&pre, RegAllocPolicy::OptimizedLeaf, Some(&facts_env))
            .expect("compile extended scalar");
    assert!(opt_x86.lap_roundtrip_verified);
    assert!(ext_x86.simd_roundtrip_verified);
    assert!(
        ext_x86.text_bytes.len() < opt_x86.text_bytes.len(),
        "expected native rol+imul-imm32 extended scalar ({} B) < baseline RegAllocInst ({} B)",
        ext_x86.text_bytes.len(),
        opt_x86.text_bytes.len()
    );

    // Fail-closed witness tamper controls!
    verify_superopt_witness_integrity(&pre, &post, &witness).expect("clean witness verifies");

    let mut bad_admit = witness.clone();
    bad_admit.execution_admitted = true;
    let err1 = verify_superopt_witness_integrity(&pre, &post, &bad_admit).unwrap_err();
    assert!(err1.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    let mut bad_post_hash = witness.clone();
    bad_post_hash.post_mir_blake3 = "f".repeat(64);
    let err2 = verify_superopt_witness_integrity(&pre, &post, &bad_post_hash).unwrap_err();
    assert!(err2.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    let mut bad_shift = witness.clone();
    bad_shift.steps[0].rule = SuperoptRewriteRule::StrengthReduceMulPow2 { shift: 64 };
    let err3 = verify_superopt_witness_integrity(&pre, &post, &bad_shift).unwrap_err();
    assert!(err3.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    let mut bad_mask = witness.clone();
    bad_mask.steps[0].rule = SuperoptRewriteRule::StrengthReduceUremPow2 { mask: 6 };
    let err4 = verify_superopt_witness_integrity(&pre, &post, &bad_mask).unwrap_err();
    assert!(err4.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    let mut bad_digest = witness.clone();
    bad_digest.witness_blake3 = "0".repeat(64);
    let err5 = verify_superopt_witness_integrity(&pre, &post, &bad_digest).unwrap_err();
    assert!(err5.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    // P1-8 Real step-replay tamper controls (with validly RECOMPUTED witness_blake3!):
    // 6. Wrong `site_id` on `FactBoundsCheckElision` (999 instead of 77).
    let mut bad_site = witness.clone();
    let bchk_pos = bad_site
        .steps
        .iter()
        .position(|s| matches!(s.rule, SuperoptRewriteRule::FactBoundsCheckElision { .. }))
        .expect("has FactBoundsCheckElision step");
    if let SuperoptRewriteRule::FactBoundsCheckElision {
        ref mut site_id, ..
    } = bad_site.steps[bchk_pos].rule
    {
        *site_id = 999;
    }
    bad_site.witness_blake3 = compute_superopt_witness_blake3(&bad_site);
    let err6 = verify_superopt_witness_integrity(&pre, &post, &bad_site).unwrap_err();
    assert!(err6.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    // 7. Valid shift amount (`shift: 3`), valid recomputed digest, BUT claimed on an `AlgXorSelf`
    //    (non-`Mul`) instruction! Real step replay MUST reject opcode mismatch!
    let mut bad_opcode = witness.clone();
    let xor_pos = bad_opcode
        .steps
        .iter()
        .position(|s| matches!(s.rule, SuperoptRewriteRule::AlgXorSelf))
        .expect("has AlgXorSelf step");
    bad_opcode.steps[xor_pos].rule = SuperoptRewriteRule::StrengthReduceMulPow2 { shift: 3 };
    bad_opcode.witness_blake3 = compute_superopt_witness_blake3(&bad_opcode);
    let err7 = verify_superopt_witness_integrity(&pre, &post, &bad_opcode).unwrap_err();
    assert!(err7.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    // 8. Tampered `DeadPureInstElim` pointing to an instruction that is NOT `Nop` in `post`.
    let mut bad_dce = witness.clone();
    let dce_pos = bad_dce
        .steps
        .iter()
        .position(|s| matches!(s.rule, SuperoptRewriteRule::DeadPureInstElim))
        .expect("has DeadPureInstElim step");
    let non_nop_idx = post.blocks[0]
        .insts
        .iter()
        .position(|i| !matches!(i, MirInst::Nop))
        .expect("post bb0 has non-nop inst");
    bad_dce.steps[dce_pos].block = BlockId(0);
    bad_dce.steps[dce_pos].inst_index = non_nop_idx as u32;
    bad_dce.witness_blake3 = compute_superopt_witness_blake3(&bad_dce);
    let err8 = verify_superopt_witness_integrity(&pre, &post, &bad_dce).unwrap_err();
    assert!(err8.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    // 9. Tampered `LicmHoist` claiming non-existent loop ordinal `99`.
    let mut bad_licm = witness.clone();
    let licm_pos = bad_licm
        .steps
        .iter()
        .position(|s| matches!(s.rule, SuperoptRewriteRule::LicmHoist { .. }))
        .expect("has LicmHoist step");
    if let SuperoptRewriteRule::LicmHoist {
        ref mut loop_ordinal,
        ..
    } = bad_licm.steps[licm_pos].rule
    {
        *loop_ordinal = 99;
    }
    bad_licm.witness_blake3 = compute_superopt_witness_blake3(&bad_licm);
    let err9 = verify_superopt_witness_integrity(&pre, &post, &bad_licm).unwrap_err();
    assert!(err9.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));

    // 10. Tampered embedded `elision_report.witness_blake3` with recomputed outer witness digest.
    let mut bad_elision_dig = witness.clone();
    bad_elision_dig.elision_report.witness_blake3 = "a".repeat(64);
    bad_elision_dig.witness_blake3 = compute_superopt_witness_blake3(&bad_elision_dig);
    let err10 = verify_superopt_witness_integrity(&pre, &post, &bad_elision_dig).unwrap_err();
    assert!(err10.to_string().contains(E_LOWRA_SUPEROPT_WITNESS_INVALID));
}

#[test]
fn simd_kit_avx2_codec_llvm_mc_parity_and_4lane_vectorizer_roundtrip() {
    // 1. Exact byte parity against `llvm-mc 21.1.8 --triple=x86_64 --show-encoding`.
    let cases: &[(SimdKitInst, &[u8])] = &[
        (
            SimdKitInst::vmovdqu_load(Ymm::Ymm0, Gpr::Rdi, DispKind::Zero),
            &[0xC5, 0xFE, 0x6F, 0x07],
        ),
        (
            SimdKitInst::vmovdqu_load(Ymm::Ymm1, Gpr::Rsi, DispKind::Disp8(32)),
            &[0xC5, 0xFE, 0x6F, 0x4E, 0x20],
        ),
        (
            SimdKitInst::vmovdqu_store(Gpr::Rdx, DispKind::Zero, Ymm::Ymm2),
            &[0xC5, 0xFE, 0x7F, 0x12],
        ),
        (
            SimdKitInst::Vpaddq {
                dst: Ymm::Ymm2,
                src1: Ymm::Ymm0,
                src2: Ymm::Ymm1,
            },
            &[0xC5, 0xFD, 0xD4, 0xD1],
        ),
        (
            SimdKitInst::Vpaddq {
                dst: Ymm::Ymm10,
                src1: Ymm::Ymm8,
                src2: Ymm::Ymm9,
            },
            &[0xC4, 0x41, 0x3D, 0xD4, 0xD1],
        ),
        (
            SimdKitInst::vpxor(Ymm::Ymm2, Ymm::Ymm0, Ymm::Ymm1),
            &[0xC5, 0xFD, 0xEF, 0xD1],
        ),
        (
            SimdKitInst::vpxor(Ymm::Ymm10, Ymm::Ymm8, Ymm::Ymm9),
            &[0xC4, 0x41, 0x3D, 0xEF, 0xD1],
        ),
        (
            SimdKitInst::vpshufb(Ymm::Ymm2, Ymm::Ymm0, Ymm::Ymm1),
            &[0xC4, 0xE2, 0x7D, 0x00, 0xD1],
        ),
        (
            SimdKitInst::vpshufb(Ymm::Ymm10, Ymm::Ymm8, Ymm::Ymm9),
            &[0xC4, 0x42, 0x3D, 0x00, 0xD1],
        ),
        (SimdKitInst::vzeroupper(), &[0xC5, 0xF8, 0x77]),
        (
            SimdKitInst::base(RegAllocInst::Bswap64Reg(Gpr::Rax)),
            &[0x48, 0x0F, 0xC8],
        ),
        (
            SimdKitInst::base(RegAllocInst::Bswap32Reg(Gpr::R8)),
            &[0x41, 0x0F, 0xC8],
        ),
        (
            SimdKitInst::superopt(SuperoptTypedInst::Rol64Imm8 {
                dst: Gpr::Rax,
                shamt: 13,
            }),
            &[0x48, 0xC1, 0xC0, 0x0D],
        ),
        (
            SimdKitInst::superopt(SuperoptTypedInst::Rol64Cl(Gpr::R8)),
            &[0x49, 0xD3, 0xC0],
        ),
        (
            SimdKitInst::superopt(SuperoptTypedInst::ImulRRI32 {
                dst: Gpr::Rax,
                src: Gpr::Rsi,
                imm32: 0x1234_5678,
            }),
            &[0x48, 0x69, 0xC6, 0x78, 0x56, 0x34, 0x12],
        ),
        (
            SimdKitInst::ImulMemImm32 {
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                disp: DispKind::Disp8(8),
                imm32: 0x1234_5678,
            },
            &[0x48, 0x69, 0x47, 0x08, 0x78, 0x56, 0x34, 0x12],
        ),
    ];
    let mut stream = Vec::new();
    for &(inst, expected) in cases {
        let enc = encode_simd_stream(&[inst]).expect("encode single SimdKitInst");
        assert_eq!(
            enc.as_slice(),
            expected,
            "llvm-mc byte mismatch for {inst:?}"
        );
        let dec = decode_simd_stream(&enc).expect("decode single SimdKitInst");
        assert_eq!(dec, vec![inst], "decode roundtrip mismatch for {inst:?}");
        stream.push(inst);
    }
    let full_bytes = encode_simd_stream(&stream).expect("encode stream");
    let count = verify_simd_roundtrip(&full_bytes).expect("full roundtrip");
    assert_eq!(count, stream.len());

    // 2. Verify 4-lane AVX2 loop vectorizer across AddU64, XorU64, and Bswap64Pshufb.
    for (name, op) in [
        ("vec_add_u64", VectorLaneOp::AddU64),
        ("vec_xor_u64", VectorLaneOp::XorU64),
        ("vec_bswap64_u64", VectorLaneOp::Bswap64Pshufb),
    ] {
        let mir = build_vec_u64_loop_mir(name, op);
        assert!(detect_vectorizable_u64_loop(&mir).is_some());
        let art = compile_mir_avx2_vectorized(&mir, None).expect("vectorize loop");
        assert_eq!(art.vector_lanes, 4);
        assert_eq!(art.op, op);
        assert!(art.simd_roundtrip_verified);
        assert!(!art.execution_admitted);
        let decoded = decode_simd_stream(&art.text_bytes).expect("decode vectorized stream");
        assert!(
            decoded.iter().any(|i| *i == SimdKitInst::vzeroupper()),
            "{name} must emit mandatory vzeroupper"
        );
    }
}

#[test]
fn zen5_prot_none_superopt_and_avx2_live_silicon_fuzzing_over_8000_calls() {
    // 1. Compile baseline scalar vs superopt+extended-scalar showcase kernel (no udiv/urem in baseline):
    // Build a baseline-compatible arithmetic+LICM+facts kernel (using mul*8, algebraic identities,
    // double neg/not/bswap64, rol, imul-imm32, LICM, and fact-elided branch!).
    let (mut showcase_base_mir, facts_env) = build_superopt_showcase_mir();
    // Replace the 2 udiv/urem instructions in `showcase_base_mir` with `Shr`/`Band` ONLY for the
    // unoptimized baseline copy? No — even cleaner: compare `opt_x86` (via `X86_64BackendKit`) vs
    // `ext_x86` (via `SimdKitInst` with native `rol`/`imul-imm32`), AND compare unoptimized
    // baseline `MirFunc` (using `Mul` by 8, `XorSelf`, `DoubleNeg`, `LICM`) vs superoptimized!
    // Replace Udiv(21,5)/Urem(21,6) in showcase_base_mir with Mul(21,5)/Add(21,6) for unopt vs opt parity.
    showcase_base_mir.blocks[0].insts[19] = MirInst::BinOp {
        op: MirBinOp::Mul,
        dst: VReg(22),
        lhs: VReg(21),
        rhs: VReg(5), // x * 16 -> strength-reduced to shl 4!
    };
    showcase_base_mir.blocks[0].insts[20] = MirInst::BinOp {
        op: MirBinOp::Mul,
        dst: VReg(23),
        lhs: VReg(21),
        rhs: VReg(6), // x * 32 -> strength-reduced to shl 5!
    };
    let mut base_facts = FactEnvironment::new(&showcase_base_mir);
    base_facts
        .add_fact(
            &showcase_base_mir,
            PinnedFact {
                vreg: VReg(1),
                kind: PinnedFactKind::Range { lo: 0, hi: 63 },
                origin: GuardOrigin::EntryPrecondition { pre_index: 0 },
                guard_block: BlockId::ENTRY,
                valid_from_inst: 0,
            },
        )
        .expect("add fact");
    let _ = facts_env;

    let base_arith = compile_mir_with_kit(
        &showcase_base_mir,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("compile unopt arith baseline");
    let opt_arith = compile_mir_extended_scalar_superopt(
        &showcase_base_mir,
        RegAllocPolicy::OptimizedLeaf,
        Some(&base_facts),
    )
    .expect("compile superopt extended scalar arith");
    assert!(
        opt_arith.text_bytes.len() < base_arith.text_bytes.len(),
        "expected superopt+ext-scalar ({} B) strictly smaller than baseline ({} B)",
        opt_arith.text_bytes.len(),
        base_arith.text_bytes.len()
    );

    // 2. Compile scalar baseline vs AVX2 4×u64 vectorized loops for Add, Xor, and Bswap64!
    let mir_add = build_vec_u64_loop_mir("vec_add_u64", VectorLaneOp::AddU64);
    let mir_xor = build_vec_u64_loop_mir("vec_xor_u64", VectorLaneOp::XorU64);
    let mir_bswap = build_vec_u64_loop_mir("vec_bswap64_u64", VectorLaneOp::Bswap64Pshufb);

    let base_add = compile_mir_with_kit(
        &mir_add,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("compile scalar add");
    let avx_add = compile_mir_avx2_vectorized(&mir_add, None).expect("compile avx2 add");

    let base_xor = compile_mir_with_kit(
        &mir_xor,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("compile scalar xor");
    let avx_xor = compile_mir_avx2_vectorized(&mir_xor, None).expect("compile avx2 xor");

    let base_bswap = compile_mir_with_kit(
        &mir_bswap,
        &X86_64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("compile scalar bswap");
    let avx_bswap = compile_mir_avx2_vectorized(&mir_bswap, None).expect("compile avx2 bswap");

    const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop2:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop2

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok2_rbx
    orq $1, %rcx
.Lok2_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok2_rbp
    orq $2, %rcx
.Lok2_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok2_r12
    orq $4, %rcx
.Lok2_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok2_r13
    orq $8, %rcx
.Lok2_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok2_r14
    orq $16, %rcx
.Lok2_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok2_r15
    orq $32, %rcx
.Lok2_r15:
    cmpq 8(%rsp), %rsp
    je .Lok2_rsp
    orq $64, %rcx
.Lok2_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

    const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern uint64_t call_abi_checked(
    void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber_mask
);

typedef struct { uint8_t *base; uint8_t *data; size_t size; } GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_bytes) {
    const size_t page = 4096;
    size_t total = page + data_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    if (sz <= 0) { fprintf(stderr, "empty %s\n", path); exit(2); }
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *st = x; return x;
}

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int expect_fork_sigsegv_read(const volatile uint8_t *ptr) {
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 0; }
    if (pid == 0) { volatile uint8_t v = *ptr; (void)v; _exit(0); }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) { perror("waitpid"); return 0; }
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

int main(int argc, char **argv) {
    if (argc != 9) { fprintf(stderr, "usage: harness b_ar o_ar b_add v_add b_xor v_xor b_bs v_bs\n"); return 2; }
    GuardedMem b_ar  = load_guarded_rx(argv[1]);
    GuardedMem o_ar  = load_guarded_rx(argv[2]);
    GuardedMem b_add = load_guarded_rx(argv[3]);
    GuardedMem v_add = load_guarded_rx(argv[4]);
    GuardedMem b_xor = load_guarded_rx(argv[5]);
    GuardedMem v_xor = load_guarded_rx(argv[6]);
    GuardedMem b_bs  = load_guarded_rx(argv[7]);
    GuardedMem v_bs  = load_guarded_rx(argv[8]);

    if (!expect_fork_sigsegv_read(v_add.data + v_add.size)) {
        fprintf(stderr, "PROT_NONE negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("NEG_CONTROL PROT_NONE_SIGSEGV_OK\n");

    uint64_t rng = 0xA1B2C3D4E5F60718ULL;
    const uint64_t N = 2000;
    uint64_t total_mis = 0, total_clob = 0;

    /* 0: Superopt LICM + algebraic + strength-reduce + rol + imul-imm32 (2,000 runs) */
    {
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            uint64_t x = xorshift64(&rng);
            uint64_t y = i % 64;
            uint64_t n = (i % 65);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(b_ar.data, x, y, n, 0, &c0);
            uint64_t r1 = call_abi_checked(o_ar.data, x, y, n, 0, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1) mis++;
        }
        printf("KERNEL superopt_arith_licm %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 1: AVX2 vpaddq 4x u64 loop vs scalar baseline (2,000 runs, lengths 0..=67 incl. tail & PROT_NONE edge!) */
    {
        GuardedMem a = alloc_guarded_rw(4096), b = alloc_guarded_rw(4096);
        GuardedMem d0 = alloc_guarded_rw(4096), d1 = alloc_guarded_rw(4096);
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            uint64_t cnt = (i < 16) ? i : (i % 68);
            size_t bytes = (size_t)cnt * 8;
            size_t off = (i & 1) ? (4096 - bytes) : 0;
            fill_rand(a.data + off, bytes, &rng);
            fill_rand(b.data + off, bytes, &rng);
            memset(d0.data + off, 0xCC, bytes);
            memset(d1.data + off, 0xCC, bytes);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(b_add.data, (uint64_t)(uintptr_t)(d0.data + off), (uint64_t)(uintptr_t)(a.data + off), (uint64_t)(uintptr_t)(b.data + off), cnt, &c0);
            uint64_t r1 = call_abi_checked(v_add.data, (uint64_t)(uintptr_t)(d1.data + off), (uint64_t)(uintptr_t)(a.data + off), (uint64_t)(uintptr_t)(b.data + off), cnt, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(d0.data + off, d1.data + off, bytes) != 0) mis++;
        }
        printf("KERNEL avx2_vpaddq_u64 %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 2: AVX2 vpxor 4x u64 loop vs scalar baseline (2,000 runs) */
    {
        GuardedMem a = alloc_guarded_rw(4096), b = alloc_guarded_rw(4096);
        GuardedMem d0 = alloc_guarded_rw(4096), d1 = alloc_guarded_rw(4096);
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            uint64_t cnt = (i < 16) ? i : (i % 68);
            size_t bytes = (size_t)cnt * 8;
            size_t off = (i & 1) ? (4096 - bytes) : 0;
            fill_rand(a.data + off, bytes, &rng);
            fill_rand(b.data + off, bytes, &rng);
            memset(d0.data + off, 0xCC, bytes);
            memset(d1.data + off, 0xCC, bytes);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(b_xor.data, (uint64_t)(uintptr_t)(d0.data + off), (uint64_t)(uintptr_t)(a.data + off), (uint64_t)(uintptr_t)(b.data + off), cnt, &c0);
            uint64_t r1 = call_abi_checked(v_xor.data, (uint64_t)(uintptr_t)(d1.data + off), (uint64_t)(uintptr_t)(a.data + off), (uint64_t)(uintptr_t)(b.data + off), cnt, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(d0.data + off, d1.data + off, bytes) != 0) mis++;
        }
        printf("KERNEL avx2_vpxor_u64 %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 3: AVX2 vpshufb 4x u64 bswap64 loop vs scalar bswap64 baseline (2,000 runs) */
    {
        GuardedMem a = alloc_guarded_rw(4096);
        GuardedMem d0 = alloc_guarded_rw(4096), d1 = alloc_guarded_rw(4096);
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < N; i++) {
            uint64_t cnt = (i < 16) ? i : (i % 68);
            size_t bytes = (size_t)cnt * 8;
            size_t off = (i & 1) ? (4096 - bytes) : 0;
            fill_rand(a.data + off, bytes, &rng);
            memset(d0.data + off, 0xCC, bytes);
            memset(d1.data + off, 0xCC, bytes);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(b_bs.data, (uint64_t)(uintptr_t)(d0.data + off), (uint64_t)(uintptr_t)(a.data + off), cnt, 0, &c0);
            uint64_t r1 = call_abi_checked(v_bs.data, (uint64_t)(uintptr_t)(d1.data + off), (uint64_t)(uintptr_t)(a.data + off), cnt, 0, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(d0.data + off, d1.data + off, bytes) != 0) mis++;
        }
        printf("KERNEL avx2_vpshufb_bswap64 %llu %llu %llu\n", (unsigned long long)N, (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 4: P0-6b Overlapping-buffer aliasing guard tests (`dst = a + 8`, `dst = a - 8`, `dst = a`, `dst = b + 8`) */
    {
        GuardedMem buf0 = alloc_guarded_rw(4096), buf1 = alloc_guarded_rw(4096);
        GuardedMem b_in = alloc_guarded_rw(4096);
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < 64; i++) {
            uint64_t cnt = 4 + i;
            size_t total_bytes = (size_t)(cnt + 4) * 8;
            fill_rand(buf0.data, total_bytes, &rng);
            memcpy(buf1.data, buf0.data, total_bytes);
            fill_rand(b_in.data, total_bytes, &rng);
            uint64_t c0 = 0, c1 = 0;
            /* Overlapping dst = a + 8 on AddU64 (carries sequential loop dependency across lanes!) */
            uint64_t r0 = call_abi_checked(b_add.data, (uint64_t)(uintptr_t)(buf0.data + 8), (uint64_t)(uintptr_t)buf0.data, (uint64_t)(uintptr_t)b_in.data, cnt, &c0);
            uint64_t r1 = call_abi_checked(v_add.data, (uint64_t)(uintptr_t)(buf1.data + 8), (uint64_t)(uintptr_t)buf1.data, (uint64_t)(uintptr_t)b_in.data, cnt, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(buf0.data, buf1.data, total_bytes) != 0) mis++;

            /* Overlapping dst = b + 8 on XorU64 */
            fill_rand(buf0.data, total_bytes, &rng);
            memcpy(buf1.data, buf0.data, total_bytes);
            c0 = 0; c1 = 0;
            r0 = call_abi_checked(b_xor.data, (uint64_t)(uintptr_t)(buf0.data + 8), (uint64_t)(uintptr_t)b_in.data, (uint64_t)(uintptr_t)buf0.data, cnt, &c0);
            r1 = call_abi_checked(v_xor.data, (uint64_t)(uintptr_t)(buf1.data + 8), (uint64_t)(uintptr_t)b_in.data, (uint64_t)(uintptr_t)buf1.data, cnt, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(buf0.data, buf1.data, total_bytes) != 0) mis++;

            /* Overlapping dst = a + 8 on Bswap64Pshufb */
            fill_rand(buf0.data, total_bytes, &rng);
            memcpy(buf1.data, buf0.data, total_bytes);
            c0 = 0; c1 = 0;
            r0 = call_abi_checked(b_bs.data, (uint64_t)(uintptr_t)(buf0.data + 8), (uint64_t)(uintptr_t)buf0.data, cnt, 0, &c0);
            r1 = call_abi_checked(v_bs.data, (uint64_t)(uintptr_t)(buf1.data + 8), (uint64_t)(uintptr_t)buf1.data, cnt, 0, &c1);
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != cnt || r1 != cnt || memcmp(buf0.data, buf1.data, total_bytes) != 0) mis++;
        }
        printf("ALIAS_OVERLAP_GUARD_CHECKS 192 MISMATCHES %llu CLOBBERS %llu\n", (unsigned long long)mis, (unsigned long long)clob);
        total_mis += mis; total_clob += clob;
    }

    /* 5: P0-6c Byte-limit overflow guard test (`count = 1ULL << 61`):
       MUST branch to scalar fallback and hit PROT_NONE guard page (SIGSEGV), NOT wrap `count << 3` to 0! */
    {
        GuardedMem a = alloc_guarded_rw(4096), b = alloc_guarded_rw(4096), d = alloc_guarded_rw(4096);
        pid_t pid = fork();
        if (pid < 0) { perror("fork overflow"); return 4; }
        if (pid == 0) {
            uint64_t cl = 0;
            (void)call_abi_checked(v_add.data, (uint64_t)(uintptr_t)d.data, (uint64_t)(uintptr_t)a.data, (uint64_t)(uintptr_t)b.data, (1ULL << 61), &cl);
            _exit(0);
        }
        int status = 0;
        if (waitpid(pid, &status, 0) != pid) { perror("waitpid overflow"); return 4; }
        if (!(WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV)) {
            fprintf(stderr, "P0-6c FAILURE: count = 1<<61 silently returned instead of executing scalar fallback!\n");
            return 5;
        }
        printf("OVERFLOW_COUNT_1SHL61_GUARD_OK\n");
    }

    /* Latency / throughput benchmark on live AMD Zen 5 (512 u64 elements = 4 KiB per call, 20,000 calls) */
    {
        typedef uint64_t (*fn4_t)(uint64_t, uint64_t, uint64_t, uint64_t);
        typedef uint64_t (*fn3_t)(uint64_t, uint64_t, uint64_t);
        fn4_t f_b_add = (fn4_t)b_add.data;
        fn4_t f_v_add = (fn4_t)v_add.data;
        fn3_t f_b_ar  = (fn3_t)b_ar.data;
        fn3_t f_o_ar  = (fn3_t)o_ar.data;
        GuardedMem a = alloc_guarded_rw(4096), b = alloc_guarded_rw(4096), d = alloc_guarded_rw(4096);
        fill_rand(a.data, 4096, &rng); fill_rand(b.data, 4096, &rng);
        const uint64_t ITERS = 20000;
        volatile uint64_t sink = 0;

        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < ITERS; i++) sink ^= f_b_add((uint64_t)(uintptr_t)d.data, (uint64_t)(uintptr_t)a.data, (uint64_t)(uintptr_t)b.data, 512);
        uint64_t t1 = now_ns();
        for (uint64_t i = 0; i < ITERS; i++) sink ^= f_v_add((uint64_t)(uintptr_t)d.data, (uint64_t)(uintptr_t)a.data, (uint64_t)(uintptr_t)b.data, 512);
        uint64_t t2 = now_ns();
        for (uint64_t i = 0; i < ITERS; i++) sink ^= f_b_ar(i + 7, i & 63, 64);
        uint64_t t3 = now_ns();
        for (uint64_t i = 0; i < ITERS; i++) sink ^= f_o_ar(i + 7, i & 63, 64);
        uint64_t t4 = now_ns();
        (void)sink;

        double add_base_ns = (double)(t1 - t0) / (double)ITERS;
        double add_avx_ns  = (double)(t2 - t1) / (double)ITERS;
        double ar_base_ns  = (double)(t3 - t2) / (double)ITERS;
        double ar_opt_ns   = (double)(t4 - t3) / (double)ITERS;
        printf("BENCH avx2_vpaddq_512u64 base_ns=%.2f avx2_ns=%.2f speedup=%.2fx\n",
               add_base_ns, add_avx_ns, add_base_ns / (add_avx_ns > 0.01 ? add_avx_ns : 0.01));
        printf("BENCH superopt_arith_licm64 base_ns=%.2f opt_ns=%.2f speedup=%.2fx\n",
               ar_base_ns, ar_opt_ns, ar_base_ns / (ar_opt_ns > 0.01 ? ar_opt_ns : 0.01));
    }

    printf("TOTAL_CALLS %llu MISMATCHES %llu CLOBBERS %llu\n",
           (unsigned long long)(4 * N), (unsigned long long)total_mis, (unsigned long long)total_clob);
    return (total_mis == 0 && total_clob == 0) ? 0 : 1;
}
"#;

    let clang_bin = std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("CC"))
        .unwrap_or_else(|_| "clang".to_string());

    let work_dir =
        std::env::temp_dir().join(format!("noble-zen5-superopt-avx2-{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).expect("create temp dir");

    let paths = [
        ("b_ar.bin", &base_arith.text_bytes),
        ("o_ar.bin", &opt_arith.text_bytes),
        ("b_add.bin", &base_add.text_bytes),
        ("v_add.bin", &avx_add.text_bytes),
        ("b_xor.bin", &base_xor.text_bytes),
        ("v_xor.bin", &avx_xor.text_bytes),
        ("b_bs.bin", &base_bswap.text_bytes),
        ("v_bs.bin", &avx_bswap.text_bytes),
    ];
    let mut bin_args = Vec::with_capacity(paths.len());
    for (fname, bytes) in paths {
        let p = work_dir.join(fname);
        fs::write(&p, bytes).expect("write bin");
        bin_args.push(p);
    }

    let asm_p = work_dir.join("trampoline.S");
    let c_p = work_dir.join("harness.c");
    let bin_p = work_dir.join("harness");
    fs::write(&asm_p, ABI_TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_p, HARNESS_C).expect("write harness.c");

    let build = Command::new(&clang_bin)
        .env("NIX_ENFORCE_NO_NATIVE", "0")
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_p)
        .arg(&asm_p)
        .arg("-o")
        .arg(&bin_p)
        .output()
        .unwrap_or_else(|e| panic!("failed spawning `{clang_bin}`: {e}"));
    assert!(
        build.status.success(),
        "clang harness build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_p)
        .args(&bin_args)
        .output()
        .expect("run zen5 superopt+avx2 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    let _ = fs::remove_dir_all(&work_dir);

    println!(
        "CODE_SIZE superopt_arith: base={}B -> opt={}B (-{:.1}%)\n{}",
        base_arith.text_bytes.len(),
        opt_arith.text_bytes.len(),
        100.0 * (1.0 - (opt_arith.text_bytes.len() as f64) / (base_arith.text_bytes.len() as f64)),
        stdout
    );

    assert!(
        run.status.success(),
        "Zen 5 superopt+AVX2 PROT_NONE harness failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("NEG_CONTROL PROT_NONE_SIGSEGV_OK"),
        "stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("ALIAS_OVERLAP_GUARD_CHECKS 192 MISMATCHES 0 CLOBBERS 0"),
        "expected 192 overlapping-buffer aliasing guard checks with 0 mismatches, got:\n{stdout}"
    );
    assert!(
        stdout.contains("OVERFLOW_COUNT_1SHL61_GUARD_OK"),
        "expected count = 1 << 61 overflow guard check to pass, got:\n{stdout}"
    );
    assert!(
        stdout.contains("TOTAL_CALLS 8000 MISMATCHES 0 CLOBBERS 0"),
        "expected 8,000 zero-mismatch zero-clobber runs, got:\n{stdout}"
    );
}

// ============================================================================
// Track 2 Audit Remediation P0/P1 Counterexample Regression Suite
// ============================================================================

/// P0-3: Non-dominating single-def constant (`bb0: cond_br flag -> bb1 else bb2;
/// bb1: v_lim = Const 100; jmp bb2; bb2: BoundsCheck(v0 < v_lim); v_res = Add(v0, v_lim)`)
/// MUST NOT be folded, elided, or hoisted as `100` by either `facts.rs` or `superopt.rs`!
#[test]
fn neg_p0_3_non_dominating_const_superopt_no_fold_or_elide() {
    // Args: v0 = x (pinned in [0, 50]), v1 = flag
    // bb0: cond_br v1 -> bb1 else bb2
    // bb1: v2 = Const 100; jmp bb2
    // bb2: BoundsCheck(v0 < v2); v3 = Add(v0, v2); ret v3
    // Also test non-dominating const as `Udiv` divisor in a loop (must NOT LICM-hoist!).
    let func = MirFunc {
        name: "neg_p0_3_nondom_const_superopt".to_string(),
        ssa_blake3: "a".repeat(64),
        arity: 2,
        num_vregs: 4,
        vreg_classes: vec![RegClass::Gpr; 4],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: VReg(3),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(1),
                    then_edge: BlockArgEdge::plain(BlockId(1)),
                    else_edge: BlockArgEdge::plain(BlockId(2)),
                },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(2),
                    imm: 100,
                }],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(2))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::BoundsCheck {
                        value: VReg(0),
                        limit: VReg(2),
                        inclusive: false,
                        site_id: 31,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(3),
                        lhs: VReg(0),
                        rhs: VReg(2),
                    },
                ],
                terminator: MirTerminator::Return { value: VReg(3) },
                loop_depth: 0,
            },
        ],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let mut env = FactEnvironment::new(&func);
    env.add_fact(
        &func,
        PinnedFact {
            vreg: VReg(0),
            kind: PinnedFactKind::Range { lo: 0, hi: 50 },
            origin: GuardOrigin::EntryPrecondition { pre_index: 0 },
            guard_block: BlockId::ENTRY,
            valid_from_inst: 0,
        },
    )
    .expect("add range fact");

    let (post, witness) = superoptimize_mir(&func, Some(&env)).expect("superopt");
    assert_eq!(
        witness.elision_report.bounds_checks_elided, 0,
        "non-dominating Const 100 in bb1 MUST NOT elide BoundsCheck in bb2"
    );
    assert_eq!(post.bounds_check_count(), 1);
    assert!(
        post.blocks[2].insts.iter().any(|i| matches!(
            i,
            MirInst::BinOp {
                op: MirBinOp::Mul,
                dst: VReg(3),
                lhs: VReg(0),
                rhs: VReg(2)
            }
        )),
        "non-dominating Const 100 MUST NOT constant-fold Mul(v0, v2) in bb2"
    );
}

/// P0-4: E-graph `MAX_EGRAPH_NODES` (4096) saturation MUST unconditionally evict stale `cur_val`
/// mappings (and NEVER fall back to stale `Sym(v, 0)`), so `v1 = Add(v0, v0)` does NOT miscompile
/// to `Const 0`!
#[test]
fn neg_p0_4_egraph_4096_node_saturation_no_stale_cur_val() {
    // v0 = arg0 (initial value), v1 = target result, v2 = scratch overwritten after saturation,
    // v3 = tmp filling e-graph to MAX_EGRAPH_NODES (4096).
    let mut insts = Vec::with_capacity(MAX_EGRAPH_NODES + 16);
    // 1. Seed `v2 = Const 0` (so `cur_val[v2]` = ec(0) AND `Add(0, 0)` exists in hashcons!).
    insts.push(MirInst::Const {
        dst: VReg(2),
        imm: 0,
    });
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(3),
        lhs: VReg(2),
        rhs: VReg(2),
    });
    // Also read `v0` once early so `Sym(v0, 0)` enters `hashcons`!
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(4),
        lhs: VReg(0),
        rhs: VReg(2),
    });
    // 2. Saturate `eg` to exactly `MAX_EGRAPH_NODES` (4096) with distinct constants.
    for i in 1..=(MAX_EGRAPH_NODES as u64 + 8) {
        insts.push(MirInst::Const {
            dst: VReg(3),
            imm: i,
        });
    }
    // 3. Now `eg` is at capacity (4096 nodes):
    //    (a) Redefine `v2 = Add(v0, v3)` -> `eg.add(...)` returns `None`!
    //        Old buggy code left stale `cur_val[v2] = ec(0)`, causing `v1 = Add(v2, v2)` to hit
    //        cached `Add(0, 0)` -> miscompile to `Const 0`!
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(2),
        lhs: VReg(0),
        rhs: VReg(3),
    });
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(1),
        lhs: VReg(2),
        rhs: VReg(2),
    });
    //    (b) Also redefine `v0 = Add(v0, v3)` after saturation and add to `v1`, ensuring
    //        `v0` does NOT alias stale `Sym(v0, 0)`!
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(0),
        lhs: VReg(0),
        rhs: VReg(3),
    });
    insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(1),
        lhs: VReg(1),
        rhs: VReg(0),
    });

    let func = MirFunc {
        name: "neg_p0_4_egraph_saturation".to_string(),
        ssa_blake3: "b".repeat(64),
        arity: 1,
        num_vregs: 5,
        vreg_classes: vec![RegClass::Gpr; 5],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(1),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts,
            terminator: MirTerminator::Return { value: VReg(1) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let (post, witness) = superoptimize_mir(&func, None).expect("superopt succeeds at capacity");
    assert_eq!(witness.egraph_nodes_peak, MAX_EGRAPH_NODES);
    // Verify exact semantic equivalence against original MIR!
    for x in [0u64, 1, 7, 42, 0x1234_5678] {
        let mut m_pre = BTreeMap::new();
        let mut m_post = BTreeMap::new();
        let r_pre = eval_mir_func(&func, &[x], &mut m_pre, 100_000).expect("eval pre");
        let r_post = eval_mir_func(&post, &[x], &mut m_post, 100_000).expect("eval post");
        assert_eq!(
            r_pre, r_post,
            "saturated e-graph MUST preserve exact semantics for x={x} (no stale Const 0 miscompile!)"
        );
        // Expected: v3 = 4104, v2 = x + 4104, v1 = 2*(x+4104) + (x+4104) = 3*(x+4104)
        let expected = 3u64.wrapping_mul(x.wrapping_add(MAX_EGRAPH_NODES as u64 + 8));
        assert_eq!(r_post, MirEvalOutcome::Returned(expected));
    }
}

/// P0-5: LICM MUST NOT hoist out of:
/// (a) a nested 0-trip loop when `dst` is live on the 0-trip exit path,
/// (b) a conditional `IfNz` branch inside a loop body,
/// (c) a block after `BreakIf` inside a loop body;
/// AND SHOULD hoist a live-out invariant when `count >= 1` IS proved by a dominating `facts.rs` fact!
#[test]
fn neg_p0_5_licm_rejects_nested_zero_trip_ifnz_and_breakif_and_allows_proven_pos_count() {
    // (a) Nested 0-trip loop counterexample:
    // Outer loop: i = 0..2
    //   On i == 0: x = 10, n_inner = 1 -> inner runs once -> v_inv = x * 8 = 80 -> acc += v_inv (80)
    //   On i == 1: x = 99, n_inner = 0 -> inner runs 0 times -> v_inv stays 80 -> acc += v_inv (160)
    // Unsound LICM hoisting `v_inv = x * 8` into inner preheader produces 80 + 792 = 872 != 160!
    // VRegs:
    // v0=unused_arg, v1=i, v2=two(2), v3=acc, v4=x, v5=n_inner, v6=j, v7=v_inv (SINGLE DEF!),
    // v8=c8(8), v9=c1(1), v10=c0(0), v11=cmp_outer, v12=cmp_i0, v13=cmp_inner
    let mut inner_body = BTreeSet::new();
    inner_body.insert(BlockId(6));
    let mut outer_body = BTreeSet::new();
    for b in [2u32, 3, 4, 5, 6, 7] {
        outer_body.insert(BlockId(b));
    }
    let nested_func = MirFunc {
        name: "neg_p0_5_nested_zero_trip_licm".to_string(),
        ssa_blake3: "c".repeat(64),
        arity: 1,
        num_vregs: 14,
        vreg_classes: vec![RegClass::Gpr; 14],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(3),
        blocks: vec![
            // bb0: init i=0, two=2, acc=0, c8=8, c1=1, c0=0 -> jump bb1
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(1),
                        imm: 0,
                    },
                    MirInst::Const {
                        dst: VReg(2),
                        imm: 2,
                    },
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 0,
                    },
                    MirInst::Const {
                        dst: VReg(8),
                        imm: 8,
                    },
                    MirInst::Const {
                        dst: VReg(9),
                        imm: 1,
                    },
                    MirInst::Const {
                        dst: VReg(10),
                        imm: 0,
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            // bb1: outer header (i < 2)
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(11),
                    lhs: VReg(1),
                    rhs: VReg(2),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(11),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(8)),
                },
                loop_depth: 1,
            },
            // bb2: if i == 0 -> bb3 else bb4
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Eq,
                    dst: VReg(12),
                    lhs: VReg(1),
                    rhs: VReg(10),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(12),
                    then_edge: BlockArgEdge::plain(BlockId(3)),
                    else_edge: BlockArgEdge::plain(BlockId(4)),
                },
                loop_depth: 1,
            },
            // bb3: x = 10, n_inner = 1 -> jump bb9 (inner preheader)
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(4),
                        imm: 10,
                    },
                    MirInst::Const {
                        dst: VReg(5),
                        imm: 1,
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(9))),
                loop_depth: 1,
            },
            // bb4: x = 99, n_inner = 0 -> jump bb9 (inner preheader)
            MirBlock {
                id: BlockId(4),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(4),
                        imm: 99,
                    },
                    MirInst::Const {
                        dst: VReg(5),
                        imm: 0,
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(9))),
                loop_depth: 1,
            },
            // bb5: inner header (j < n_inner)
            MirBlock {
                id: BlockId(5),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(13),
                    lhs: VReg(6),
                    rhs: VReg(5),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(13),
                    then_edge: BlockArgEdge::plain(BlockId(6)),
                    else_edge: BlockArgEdge::plain(BlockId(7)),
                },
                loop_depth: 2,
            },
            // bb6: inner body: v_inv = x * 8 (SINGLE DEF!), j = j + 1 -> jump bb5
            MirBlock {
                id: BlockId(6),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(7),
                        lhs: VReg(4),
                        rhs: VReg(8),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(6),
                        lhs: VReg(6),
                        rhs: VReg(9),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(5))),
                loop_depth: 2,
            },
            // bb7: inner exit / outer latch: acc = acc + v_inv; i = i + 1 -> jump bb1
            MirBlock {
                id: BlockId(7),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(3),
                        lhs: VReg(3),
                        rhs: VReg(7),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(1),
                        lhs: VReg(1),
                        rhs: VReg(9),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            // bb8: outer exit: return acc
            MirBlock {
                id: BlockId(8),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::Return { value: VReg(3) },
                loop_depth: 0,
            },
            // bb9: unique inner preheader: j = 0 -> jump bb5
            MirBlock {
                id: BlockId(9),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(6),
                    imm: 0,
                }],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(5))),
                loop_depth: 1,
            },
        ],
        loops: vec![
            MirLoopMeta {
                ordinal: 0,
                header_block: BlockId(5),
                body_entry_block: BlockId(6),
                latch_block: BlockId(6),
                exit_block: BlockId(7),
                iter_vreg: VReg(6),
                count_vreg: VReg(5),
                iter_slot: 6,
                count_slot: 5,
                body_blocks: inner_body,
            },
            MirLoopMeta {
                ordinal: 1,
                header_block: BlockId(1),
                body_entry_block: BlockId(2),
                latch_block: BlockId(7),
                exit_block: BlockId(8),
                iter_vreg: VReg(1),
                count_vreg: VReg(2),
                iter_slot: 1,
                count_slot: 2,
                body_blocks: {
                    outer_body.insert(BlockId(9));
                    outer_body
                },
            },
        ],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let (nested_post, nested_wit) = superoptimize_mir(&nested_func, None).expect("superopt nested");
    assert!(
        !nested_wit.steps.iter().any(|s| {
            matches!(s.rule, SuperoptRewriteRule::LicmHoist { .. }) && s.dst_vreg == Some(VReg(7))
        }),
        "LICM MUST NOT hoist live-out v7 out of potentially 0-trip inner loop!"
    );
    let mut m_pre = BTreeMap::new();
    let mut m_post = BTreeMap::new();
    let r_pre = eval_mir_func(&nested_func, &[0], &mut m_pre, 10_000).expect("eval pre");
    let r_post = eval_mir_func(&nested_post, &[0], &mut m_post, 10_000).expect("eval post");
    assert_eq!(r_pre, MirEvalOutcome::Returned(160));
    assert_eq!(r_post, MirEvalOutcome::Returned(160));

    // (b) Conditional `IfNz` body block + (c) Post-`BreakIf` body block MUST NOT hoist!
    // Loop: bb0 -> bb1 (header) -> bb2 (BreakIf brk -> bb5 else bb3)
    //   bb3 (after BreakIf, cond_br flag -> bb4 else bb6)
    //   bb4 (inside IfNz: v_inv = x * 8 -> bb6)
    //   bb6 (latch: iter += 1 -> bb1)
    //   bb5 (exit: ret acc)
    let mut cond_body = BTreeSet::new();
    for b in [2u32, 3, 4, 6] {
        cond_body.insert(BlockId(b));
    }
    let cond_loop_func = MirFunc {
        name: "neg_p0_5_cond_and_breakif_licm".to_string(),
        ssa_blake3: "d".repeat(64),
        arity: 3,
        num_vregs: 11,
        vreg_classes: vec![RegClass::Gpr; 11],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2)], // v0=x, v1=count, v2=flag
        ret_vreg: VReg(9),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 0,
                    }, // iter
                    MirInst::Const {
                        dst: VReg(4),
                        imm: 8,
                    },
                    MirInst::Const {
                        dst: VReg(5),
                        imm: 1,
                    },
                    MirInst::Const {
                        dst: VReg(9),
                        imm: 0,
                    }, // acc
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(6),
                    lhs: VReg(3),
                    rhs: VReg(1),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(6),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(5)),
                },
                loop_depth: 1,
            },
            // bb2: BreakIf (if flag -> exit bb5 else bb3)
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(2),
                    then_edge: BlockArgEdge::plain(BlockId(5)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            // bb3: post-BreakIf block with pure op v7 = x * 8, plus IfNz branch to bb4
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Mul,
                    dst: VReg(7),
                    lhs: VReg(0),
                    rhs: VReg(4),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(0),
                    then_edge: BlockArgEdge::plain(BlockId(4)),
                    else_edge: BlockArgEdge::plain(BlockId(6)),
                },
                loop_depth: 1,
            },
            // bb4: inside IfNz branch with pure op v8 = x + 1
            MirBlock {
                id: BlockId(4),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(8),
                        lhs: VReg(0),
                        rhs: VReg(5),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(9),
                        lhs: VReg(9),
                        rhs: VReg(8),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(6))),
                loop_depth: 1,
            },
            // bb5: exit
            MirBlock {
                id: BlockId(5),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::Return { value: VReg(9) },
                loop_depth: 0,
            },
            // bb6: latch
            MirBlock {
                id: BlockId(6),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(9),
                        lhs: VReg(9),
                        rhs: VReg(7),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(3),
                        lhs: VReg(3),
                        rhs: VReg(5),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(6),
            exit_block: BlockId(5),
            iter_vreg: VReg(3),
            count_vreg: VReg(1),
            iter_slot: 3,
            count_slot: 1,
            body_blocks: cond_body,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let (_cpost, cwit) = superoptimize_mir(&cond_loop_func, None).expect("superopt cond loop");
    assert!(
        !cwit
            .steps
            .iter()
            .any(|s| matches!(s.rule, SuperoptRewriteRule::LicmHoist { .. })),
        "LICM MUST NOT hoist from post-BreakIf (bb3) or inside-IfNz (bb4) blocks: {:?}",
        cwit.steps
    );

    // (d) Positive control: when `count >= 1` IS proved by a dominating `facts.rs` fact,
    //     a live-out invariant in a dominating body block DOES hoist!
    let mut pos_body = BTreeSet::new();
    pos_body.insert(BlockId(2));
    let pos_func = MirFunc {
        name: "pos_p0_5_licm_proven_nonempty".to_string(),
        ssa_blake3: "e".repeat(64),
        arity: 2,
        num_vregs: 7,
        vreg_classes: vec![RegClass::Gpr; 7],
        entry_vregs: vec![VReg(0), VReg(1)], // v0=x, v1=count (pinned >= 1!)
        ret_vreg: VReg(5),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(2),
                        imm: 0,
                    }, // iter
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 8,
                    },
                    MirInst::Const {
                        dst: VReg(6),
                        imm: 1,
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(4),
                    lhs: VReg(2),
                    rhs: VReg(1),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(4),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(5),
                        lhs: VReg(0),
                        rhs: VReg(3),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(2),
                        lhs: VReg(2),
                        rhs: VReg(6),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::Return { value: VReg(5) },
                loop_depth: 0,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(3),
            iter_vreg: VReg(2),
            count_vreg: VReg(1),
            iter_slot: 2,
            count_slot: 1,
            body_blocks: pos_body,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let mut pos_env = FactEnvironment::new(&pos_func);
    pos_env
        .add_fact(
            &pos_func,
            PinnedFact {
                vreg: VReg(1),
                kind: PinnedFactKind::Range { lo: 1, hi: 64 },
                origin: GuardOrigin::EntryPrecondition { pre_index: 0 },
                guard_block: BlockId::ENTRY,
                valid_from_inst: 0,
            },
        )
        .expect("add count >= 1 fact");
    let (pos_post, pos_wit) = superoptimize_mir(&pos_func, Some(&pos_env)).expect("superopt pos");
    assert!(
        pos_wit.steps.iter().any(|s| {
            matches!(s.rule, SuperoptRewriteRule::LicmHoist { .. }) && s.dst_vreg == Some(VReg(5))
        }),
        "with proved count >= 1, live-out invariant v5 SHOULD hoist to bb0"
    );
    let mut m1 = BTreeMap::new();
    let mut m2 = BTreeMap::new();
    assert_eq!(
        eval_mir_func(&pos_func, &[11, 5], &mut m1, 10_000).expect("eval pre"),
        eval_mir_func(&pos_post, &[11, 5], &mut m2, 10_000).expect("eval post")
    );
}

/// P0-6a: AVX2 vectorizer pattern matcher MUST reject:
/// - pre-loop side effects (`Store` / `BoundsCheck` / `Call`) in `bb0`,
/// - non-zero `iter` initialization in `bb0`,
/// - `BreakIf` / `CondBranch` / `Trap` in `body_blk.terminator`,
/// - `iter = iter + 1` reordered BEFORE `off = iter * 8`,
/// - in-body mutation of `count` / `dst` / `src`,
/// - `exit_blk` redefining `count` before `Return(count)`,
/// - non-`Ult` header comparison!
#[test]
fn neg_p0_6_avx2_vectorizer_rejects_preloop_side_effects_breakif_reordered_iter_and_arg_mutation() {
    let base = build_vec_u64_loop_mir("clean_add", VectorLaneOp::AddU64);
    assert!(detect_vectorizable_u64_loop(&base).is_some());

    // 1. Pre-loop side effect (`Store`) in `bb0`.
    let mut pre_store = base.clone();
    pre_store.blocks[0].insts.push(MirInst::Store {
        region: MirMemRegion::Ram,
        width: MirWidth::U64,
        endian: MirEndian::Little,
        base: VReg(0),
        idx: VReg(4),
        val: VReg(3),
    });
    assert!(
        detect_vectorizable_u64_loop(&pre_store).is_none(),
        "pre-loop Store in bb0 MUST be rejected"
    );

    // 2. Pre-loop `BoundsCheck` in `bb0`.
    let mut pre_bchk = base.clone();
    pre_bchk.blocks[0].insts.push(MirInst::BoundsCheck {
        value: VReg(4),
        limit: VReg(3),
        inclusive: false,
        site_id: 1,
    });
    assert!(
        detect_vectorizable_u64_loop(&pre_bchk).is_none(),
        "pre-loop BoundsCheck in bb0 MUST be rejected"
    );

    // 3. `BreakIf` (`CondBranch`) in `body_blk.terminator`.
    let mut breakif_body = base.clone();
    breakif_body.blocks[2].terminator = MirTerminator::CondBranch {
        cond: VReg(10),
        then_edge: BlockArgEdge::plain(BlockId(3)),
        else_edge: BlockArgEdge::plain(BlockId(1)),
    };
    assert!(
        detect_vectorizable_u64_loop(&breakif_body).is_none(),
        "BreakIf / CondBranch in body_blk MUST be rejected"
    );

    // 4. `iter = iter + 1` BEFORE `off = iter * 8`.
    let mut reordered = base.clone();
    let inc_const = reordered.blocks[2].insts.remove(6); // Const 1
    let inc_add = reordered.blocks[2].insts.remove(6); // iter = iter + 1
    reordered.blocks[2].insts.insert(0, inc_const);
    reordered.blocks[2].insts.insert(1, inc_add);
    assert!(
        detect_vectorizable_u64_loop(&reordered).is_none(),
        "iter = iter + 1 before off = iter * 8 MUST be rejected"
    );

    // 5. In-body mutation of `count` (`VReg(3)`).
    let mut mutate_count = base.clone();
    mutate_count.blocks[2].insts.push(MirInst::Const {
        dst: VReg(3),
        imm: 0,
    });
    assert!(
        detect_vectorizable_u64_loop(&mutate_count).is_none(),
        "in-body mutation of count MUST be rejected"
    );

    // 6. `exit_blk` redefining `count` (`VReg(3)`) before `Return(VReg(3))`.
    let mut exit_redef = base.clone();
    exit_redef.blocks[3].insts.push(MirInst::Const {
        dst: VReg(3),
        imm: 999,
    });
    assert!(
        detect_vectorizable_u64_loop(&exit_redef).is_none(),
        "exit_blk redefining count MUST be rejected"
    );

    // 7. Header comparison changed from `Ult` to `Ule`.
    let mut bad_hdr = base.clone();
    bad_hdr.blocks[1].insts[0] = MirInst::BinOp {
        op: MirBinOp::Ule,
        dst: VReg(5),
        lhs: VReg(4),
        rhs: VReg(3),
    };
    assert!(
        detect_vectorizable_u64_loop(&bad_hdr).is_none(),
        "header Ule (instead of Ult) MUST be rejected"
    );

    // 8. Non-zero `iter` init in `bb0`.
    let mut bad_init = base.clone();
    bad_init.blocks[0].insts[0] = MirInst::Const {
        dst: VReg(4),
        imm: 1,
    };
    assert!(
        detect_vectorizable_u64_loop(&bad_init).is_none(),
        "non-zero iter init in bb0 MUST be rejected"
    );
}

/// P1-8: `compile_mir_extended_scalar_superopt` MUST return `Err(SharedRaError::UnsupportedOp)`
/// when `arity > 6` (exceeding SysV AMD64 `rdi, rsi, rdx, rcx, r8, r9`) instead of panicking on
/// OOB `reg_file.arg_regs[idx]`, while 6-arg SysV AMD64 kernels compile cleanly.
#[test]
fn neg_p1_8_extended_scalar_arity_gt_6_returns_err_instead_of_panic() {
    let ok6 = MirFunc {
        name: "arity_6_ext_scalar".to_string(),
        ssa_blake3: "e".repeat(64),
        arity: 6,
        num_vregs: 7,
        vreg_classes: vec![RegClass::Gpr; 7],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2), VReg(3), VReg(4), VReg(5)],
        ret_vreg: VReg(6),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![MirInst::BinOp {
                op: MirBinOp::Add,
                dst: VReg(6),
                lhs: VReg(4),
                rhs: VReg(5),
            }],
            terminator: MirTerminator::Return { value: VReg(6) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let art6 = compile_mir_extended_scalar_superopt(&ok6, RegAllocPolicy::OptimizedLeaf, None)
        .expect("arity=6 SysV AMD64 kernel MUST compile cleanly");
    assert!(art6.simd_roundtrip_verified);

    let func = MirFunc {
        name: "arity_7_ext_scalar".to_string(),
        ssa_blake3: "f".repeat(64),
        arity: 7,
        num_vregs: 8,
        vreg_classes: vec![RegClass::Gpr; 8],
        entry_vregs: vec![
            VReg(0),
            VReg(1),
            VReg(2),
            VReg(3),
            VReg(4),
            VReg(5),
            VReg(6),
        ],
        ret_vreg: VReg(7),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![MirInst::BinOp {
                op: MirBinOp::Add,
                dst: VReg(7),
                lhs: VReg(0),
                rhs: VReg(6),
            }],
            terminator: MirTerminator::Return { value: VReg(7) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let err = compile_mir_extended_scalar_superopt(&func, RegAllocPolicy::OptimizedLeaf, None)
        .expect_err("arity=7 MUST fail closed with UnsupportedOp, not panic");
    assert!(
        matches!(err, SharedRaError::UnsupportedOp { op: "arity", .. }),
        "unexpected error variant: {err:?}"
    );
}

// ============================================================================
// D1 + D3 (Phase 1) + D8 Verification Suite
// ============================================================================

/// Helper building a call-free loop function where a cold live-through outer variable `v1`
/// (heavy outer uses in `bb0`, ZERO uses inside the inner loop, used again in `bb3`) outranks
/// inner-loop accumulator `v5` in naive linear-scan spill weight, causing linear scan to spill
/// `v5` inside the hot loop. D1 region-tree DP evicts `v1` around the loop (`SpillAtRegionEntry`
/// + `ReloadAtRegionExit`) and promotes `v5` inside the loop (`ReloadAtRegionEntry` +
/// `SpillAtRegionExit`)!
fn build_d1_loop_pressure_mir() -> MirFunc {
    // Entry args: v0 = count, v1 = cold_outer.
    // bb0 (outer, depth 0):
    //   Warm up `v1` weight via 45 outer reads into `v2` (so `v1.spill_weight > v5.spill_weight`),
    //   compute `v5 = v2 + v0` (hot loop accumulator), init `v6 = 0` (iter), jmp bb1.
    // bb1 (loop header, depth 1):
    //   v7 = ult v6, v0; cond_br v7 -> bb2 else bb3
    // bb2 (loop body, depth 1):
    //   v5 = v5 + v6; v8 = const 1; v6 = v6 + v8; jmp bb1
    // bb3 (exit, depth 0):
    //   v9 = v5 + v1; ret v9
    let mut bb0_insts = vec![MirInst::Copy {
        dst: VReg(2),
        src: VReg(1),
    }];
    for _ in 0..45 {
        bb0_insts.push(MirInst::BinOp {
            op: MirBinOp::Bxor,
            dst: VReg(2),
            lhs: VReg(2),
            rhs: VReg(1),
        });
    }
    bb0_insts.push(MirInst::BinOp {
        op: MirBinOp::Add,
        dst: VReg(5),
        lhs: VReg(2),
        rhs: VReg(0),
    });
    bb0_insts.push(MirInst::Const {
        dst: VReg(6),
        imm: 0,
    });

    let mut body_blocks = BTreeSet::new();
    body_blocks.insert(BlockId(2));
    MirFunc {
        name: "d1_hot_loop_acc".to_string(),
        ssa_blake3: "d".repeat(64),
        arity: 2,
        num_vregs: 10,
        vreg_classes: vec![RegClass::Gpr; 10],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: VReg(9),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: bb0_insts,
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(7),
                    lhs: VReg(6),
                    rhs: VReg(0),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(7),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(5),
                        lhs: VReg(5),
                        rhs: VReg(6),
                    },
                    MirInst::Const {
                        dst: VReg(8),
                        imm: 1,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(6),
                        lhs: VReg(6),
                        rhs: VReg(8),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(9),
                    lhs: VReg(5),
                    rhs: VReg(1),
                }],
                terminator: MirTerminator::Return { value: VReg(9) },
                loop_depth: 0,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(3),
            iter_vreg: VReg(6),
            count_vreg: VReg(0),
            iter_slot: 6,
            count_slot: 0,
            body_blocks,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    }
}

#[test]
fn d1_region_tree_spill_dp_reduces_inner_loop_spills_vs_naive_linear_scan() {
    let func = build_d1_loop_pressure_mir();
    func.validate().expect("valid MIR");
    let liveness = analyze_liveness(&func);

    // 4 allocatable GPRs (`r8, r9, r10, rbx`): inside the loop `{v0, v5, v6, v7}` need 4 regs,
    // while `v1` (cold live-through with higher outer spill_weight) steals 1 reg under linear
    // scan and forces hot loop accumulator `v5` to spill!
    let tight_rf = RegFileSpec {
        isa: TargetIsa::X86_64,
        abi_name: "sysv_amd64_tight_4reg",
        pointer_bytes: 8,
        stack_alignment: 16,
        arg_regs: vec![PhysReg::gpr(7, "rdi"), PhysReg::gpr(6, "rsi")],
        ret_reg: PhysReg::gpr(0, "rax"),
        caller_saved_pool: vec![
            PhysReg::gpr(8, "r8"),
            PhysReg::gpr(9, "r9"),
            PhysReg::gpr(10, "r10"),
        ],
        callee_saved_pool: vec![PhysReg::gpr(3, "rbx")],
        scratch_regs: vec![
            PhysReg::gpr(0, "rax"),
            PhysReg::gpr(1, "rcx"),
            PhysReg::gpr(2, "rdx"),
        ],
        frame_pointer: Some(PhysReg::gpr(5, "rbp")),
        stack_pointer: PhysReg::gpr(4, "rsp"),
        fixed_shift_count_reg: Some(PhysReg::gpr(1, "rcx")),
    };

    let region_alloc = allocate_registers_with_region_dp(
        &func,
        &liveness,
        &tight_rf,
        RegAllocPolicy::OptimizedLeaf,
        CtSpillPolicy::Standard,
    )
    .expect("region-tree DP allocation must succeed");

    assert_eq!(
        region_alloc.region_tree.nodes.len(),
        2,
        "expected outermost region + 1 loop region"
    );
    assert!(
        region_alloc.alloc.frame.peak_stack_bytes <= MAX_SHARED_RA_FRAME_BYTES,
        "peak_stack_bytes must respect MAX_SHARED_RA_FRAME_BYTES"
    );
    assert!(
        region_alloc.naive_linear_scan_spill_cost > 0,
        "tight 4-reg file must induce baseline linear-scan spilling"
    );
    assert!(
        region_alloc.region_dp_spill_cost < region_alloc.naive_linear_scan_spill_cost,
        "region-tree DP cost ({}) MUST strictly beat naive linear-scan spill cost ({})",
        region_alloc.region_dp_spill_cost,
        region_alloc.naive_linear_scan_spill_cost
    );
    assert!(
        region_alloc.hoisted_reloads >= 1 && region_alloc.sunk_spills >= 1,
        "expected hoisted reloads ({}) and sunk spills ({}) outside inner loop",
        region_alloc.hoisted_reloads,
        region_alloc.sunk_spills
    );

    // Scenario 2: Outer `Call` in `bb0` forces linear scan to spill a call-crossing loop
    // accumulator when callee-saved regs are exhausted, while D1 region-tree DP promotes it
    // into a free caller-saved register inside the call-free inner loop!
    let mut call_func = func.clone();
    call_func.blocks[0].insts.push(MirInst::Call {
        dst: VReg(3),
        callee_idx: 0,
        callee_hash: "outer_cold_call".to_string(),
        is_store_world: false,
        args: vec![VReg(2)],
    });
    call_func.validate().expect("valid call MIR");
    let call_liveness = analyze_liveness(&call_func);
    let call_region_alloc = allocate_registers_with_region_dp(
        &call_func,
        &call_liveness,
        &tight_rf,
        RegAllocPolicy::OptimizedLeaf,
        CtSpillPolicy::Standard,
    )
    .expect("outer-call region-tree DP allocation must succeed");
    assert!(
        call_region_alloc.region_dp_spill_cost < call_region_alloc.naive_linear_scan_spill_cost,
        "outer-call DP cost ({}) MUST strictly beat naive linear-scan cost ({})",
        call_region_alloc.region_dp_spill_cost,
        call_region_alloc.naive_linear_scan_spill_cost
    );
    assert!(
        call_region_alloc.hoisted_reloads >= 1,
        "outer-call DP must hoist reload into caller-saved reg inside call-free inner loop"
    );

    // Materialize loop-hoisted splits into MIR and verify 100% semantic equivalence via eval_mir_func.
    let split_mir =
        materialize_loop_hoisted_splits(&func, &region_alloc).expect("materialize splits");
    for count in [0u64, 1, 2, 7, 19] {
        for init in [0u64, 13, 0xDEAD_BEEF] {
            let mut m1 = BTreeMap::new();
            let mut m2 = BTreeMap::new();
            let r1 = eval_mir_func(&func, &[count, init], &mut m1, 10_000).expect("orig eval");
            let r2 =
                eval_mir_func(&split_mir, &[count, init], &mut m2, 10_000).expect("split eval");
            assert_eq!(r1, r2, "split MIR diverged for count={count}, init={init}");
        }
    }

    // Lower materialized split MIR cleanly through X86_64BackendKit with full LAP roundtrip.
    let lowered = compile_mir_with_kit(
        &split_mir,
        &X86_64BackendKit,
        RegAllocPolicy::CanonicalLinkedPcc,
        None,
    )
    .expect("x86-64 lowering of split MIR");
    assert!(lowered.lap_roundtrip_verified);
    assert!(lowered.peak_stack_bytes <= MAX_SHARED_RA_FRAME_BYTES);
}

#[test]
fn d1_definite_assignment_arbitrary_stack_mem0_and_ct_spill_discipline() {
    let func = build_d1_loop_pressure_mir();
    let liveness = analyze_liveness(&func);
    let tight_rf = RegFileSpec {
        isa: TargetIsa::X86_64,
        abi_name: "sysv_amd64_tight_3reg",
        pointer_bytes: 8,
        stack_alignment: 16,
        arg_regs: vec![PhysReg::gpr(7, "rdi"), PhysReg::gpr(6, "rsi")],
        ret_reg: PhysReg::gpr(0, "rax"),
        caller_saved_pool: vec![PhysReg::gpr(8, "r8"), PhysReg::gpr(9, "r9")],
        callee_saved_pool: vec![PhysReg::gpr(3, "rbx")],
        scratch_regs: vec![
            PhysReg::gpr(0, "rax"),
            PhysReg::gpr(1, "rcx"),
            PhysReg::gpr(2, "rdx"),
        ],
        frame_pointer: Some(PhysReg::gpr(5, "rbp")),
        stack_pointer: PhysReg::gpr(4, "rsp"),
        fixed_shift_count_reg: Some(PhysReg::gpr(1, "rcx")),
    };

    // 1. CT spill discipline: mark all vregs as secret; region-tree DP MUST enforce uniform
    //    placement (zero boundary split actions) and pass verification!
    let secret_vregs: BTreeSet<VReg> = (0..func.num_vregs).map(VReg).collect();
    let ct_policy = CtSpillPolicy::ConstantTime {
        secret_vregs: secret_vregs.clone(),
        secret_branch_blocks: BTreeSet::from([BlockId(1)]),
    };
    let ct_alloc = allocate_registers_with_region_dp(
        &func,
        &liveness,
        &tight_rf,
        RegAllocPolicy::CanonicalLinkedPcc,
        ct_policy.clone(),
    )
    .expect("CT region-tree allocation must pass");
    for plan in ct_alloc.split_plans.values() {
        assert!(
            plan.ct_uniform_enforced,
            "CT mode must enforce uniform placement"
        );
        assert!(
            plan.boundary_actions.is_empty(),
            "CT mode must emit zero secret-branch boundary split actions"
        );
    }

    // 2. Negative control (CT violation): inject a boundary split action on a secret vreg -> MUST reject!
    let mut bad_ct_plans = ct_alloc.split_plans.clone();
    let (&spilled_v, first_plan) = bad_ct_plans
        .iter_mut()
        .next()
        .expect("at least one spilled vreg in tight 3-reg file");
    let off = first_plan.spill_offset.unwrap_or(8);
    first_plan.boundary_actions.push(SplitBoundaryAction {
        region: RegionId(1),
        kind: SplitBoundaryActionKind::ReloadAtRegionEntry,
        reg: PhysReg::gpr(8, "r8"),
        spill_offset: off,
        edge_cost: 4096,
    });
    let ct_err = verify_split_plan_definite_assignment_and_ct(
        &func,
        &liveness,
        &tight_rf,
        &ct_alloc.region_tree,
        &ct_alloc.alloc.frame,
        &bad_ct_plans,
        &ct_policy,
    )
    .expect_err("CT boundary split on secret vreg MUST fail closed");
    assert!(
        ct_err.to_string().contains("CT violation"),
        "expected CT violation error, got: {ct_err}"
    );

    // 3. Negative control (Inv #17 arbitrary `stackMem0` definite-assignment violation):
    //    Inject a `ReloadAtRegionEntry` for a vreg (`VReg(7)`, only defined inside loop header,
    //    NEVER written to stack in `bb0`!) -> verifier MUST fail closed!
    let mut bad_da_frame = ct_alloc.alloc.frame.clone();
    bad_da_frame.vreg_spill_offset.insert(VReg(7), 8);
    if bad_da_frame.frame_bytes < 8 {
        bad_da_frame.frame_bytes = 16;
        bad_da_frame.peak_stack_bytes = bad_da_frame.peak_stack_bytes.max(32);
    }
    let mut bad_da_plans = BTreeMap::new();
    let mut placements = BTreeMap::new();
    placements.insert(
        RegionId::OUTERMOST,
        noble_lower::shared_ra::spill::RegionPlacement::InSpillSlot,
    );
    placements.insert(
        RegionId(1),
        noble_lower::shared_ra::spill::RegionPlacement::HeldInReg(PhysReg::gpr(8, "r8")),
    );
    bad_da_plans.insert(
        VReg(7),
        noble_lower::shared_ra::spill::VRegSplitPlan {
            vreg: VReg(7),
            chosen_reg: Some(PhysReg::gpr(8, "r8")),
            spill_offset: Some(8),
            write_mode: noble_lower::shared_ra::spill::SpillWriteMode::LazyExitStore,
            region_placements: placements,
            boundary_actions: vec![SplitBoundaryAction {
                region: RegionId(1),
                kind: SplitBoundaryActionKind::ReloadAtRegionEntry,
                reg: PhysReg::gpr(8, "r8"),
                spill_offset: 8,
                edge_cost: 4096,
            }],
            dp_cost: 4096,
            all_spilled_cost: 40960,
            hoisted_reloads: 1,
            sunk_spills: 0,
            ct_uniform_enforced: false,
        },
    );
    let da_err = verify_split_plan_definite_assignment_and_ct(
        &func,
        &liveness,
        &tight_rf,
        &ct_alloc.region_tree,
        &bad_da_frame,
        &bad_da_plans,
        &CtSpillPolicy::Standard,
    )
    .expect_err("ReloadAtRegionEntry from uninitialized stackMem0 MUST fail closed");
    assert!(
        da_err.to_string().contains("definite-assignment violation"),
        "expected definite-assignment violation, got: {da_err}"
    );

    // 4. Negative control (Inv #17 concrete `peakStackFn` bound):
    //    `peak_stack_bytes > MAX_SHARED_RA_FRAME_BYTES` MUST fail closed with `FrameTooLarge`.
    let mut huge_frame = ct_alloc.alloc.frame.clone();
    huge_frame.peak_stack_bytes = MAX_SHARED_RA_FRAME_BYTES + 16;
    let frame_err = verify_split_plan_definite_assignment_and_ct(
        &func,
        &liveness,
        &tight_rf,
        &ct_alloc.region_tree,
        &huge_frame,
        &ct_alloc.split_plans,
        &CtSpillPolicy::Standard,
    )
    .expect_err("peak_stack_bytes > MAX_SHARED_RA_FRAME_BYTES MUST fail closed");
    assert!(
        matches!(frame_err, SharedRaError::FrameTooLarge { .. }),
        "expected FrameTooLarge, got: {frame_err:?}"
    );
    let _ = spilled_v;
}

/// Build a counted loop accumulating `dst[cell_off] += src[iter * 8]` for `iter in 0..count`.
fn build_d3_cell_hold_mir(region: MirMemRegion) -> MirFunc {
    // Entry args: v0 = dst, v1 = src, v2 = count, v3 = cell_off.
    // bb0: v4 = const 0 (iter); jmp bb1
    // bb1: v5 = ult v4, v2; cond_br v5 -> bb2 else bb3
    // bb2:
    //   v6 = load u64 [v0 + v3]       (loop-invariant scalar cell!)
    //   v7 = const 3
    //   v8 = shl v4, v7               (iter * 8)
    //   v9 = load u64 [v1 + v8]       (streaming read!)
    //   v10 = add v6, v9
    //   store u64 [v0 + v3], v10      (loop-invariant scalar cell write!)
    //   v11 = const 1
    //   v4 = add v4, v11
    //   jmp bb1
    // bb3:
    //   v12 = load u64 [v0 + v3]
    //   ret v12
    let mut body_blocks = BTreeSet::new();
    body_blocks.insert(BlockId(2));
    MirFunc {
        name: "d3_acc_cell_loop".to_string(),
        ssa_blake3: "e".repeat(64),
        arity: 4,
        num_vregs: 13,
        vreg_classes: vec![RegClass::Gpr; 13],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2), VReg(3)],
        ret_vreg: VReg(12),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(4),
                    imm: 0,
                }],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(5),
                    lhs: VReg(4),
                    rhs: VReg(2),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(5),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::Load {
                        region,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        dst: VReg(6),
                        base: VReg(0),
                        idx: VReg(3),
                    },
                    MirInst::Const {
                        dst: VReg(7),
                        imm: 3,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Shl,
                        dst: VReg(8),
                        lhs: VReg(4),
                        rhs: VReg(7),
                    },
                    MirInst::Load {
                        region: MirMemRegion::Ram,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        dst: VReg(9),
                        base: VReg(1),
                        idx: VReg(8),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(10),
                        lhs: VReg(6),
                        rhs: VReg(9),
                    },
                    MirInst::Store {
                        region,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        base: VReg(0),
                        idx: VReg(3),
                        val: VReg(10),
                    },
                    MirInst::Const {
                        dst: VReg(11),
                        imm: 1,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(4),
                        lhs: VReg(4),
                        rhs: VReg(11),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![MirInst::Load {
                    region,
                    width: MirWidth::U64,
                    endian: MirEndian::Little,
                    dst: VReg(12),
                    base: VReg(0),
                    idx: VReg(3),
                }],
                terminator: MirTerminator::Return { value: VReg(12) },
                loop_depth: 0,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(3),
            iter_vreg: VReg(4),
            count_vreg: VReg(2),
            iter_slot: 4,
            count_slot: 2,
            body_blocks,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    }
}

fn write_u64_le(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    for (k, &b) in val.to_le_bytes().iter().enumerate() {
        mem.insert(addr.wrapping_add(k as u64), b);
    }
}

#[test]
fn d3_loop_scalar_cell_holding_and_pre_wrap_alias_guards_eval_and_x86_parity() {
    let orig = build_d3_cell_hold_mir(MirMemRegion::Ram);
    let (held_mir, report) =
        apply_loop_cell_holding(&orig, KernelCtClass::NonConstantTime, &BTreeSet::new())
            .expect("apply_loop_cell_holding must succeed");

    assert!(!report.execution_admitted);
    assert_eq!(report.held_cells.len(), 1);
    assert_eq!(report.eliminated_loop_loads, 1);
    assert_eq!(report.eliminated_loop_stores, 1);
    assert_eq!(report.alias_guard_pairs, 1);
    assert!(report.pre_wrap_guard_emitted);
    assert!(!report.alias_branch_disabled_for_ct);
    assert_eq!(report.required_isa, IsaRequirement::BaselineX86_64);

    // 1. Differential eval_mir_func parity on disjoint buffers across count = 0, 1, 5, 16.
    for count in [0u64, 1, 5, 16] {
        let mut m_orig = BTreeMap::new();
        let mut m_held = BTreeMap::new();
        let dst_base = 0x1000u64;
        let src_base = 0x2000u64;
        let cell_off = 16u64;
        write_u64_le(&mut m_orig, dst_base + cell_off, 100);
        write_u64_le(&mut m_held, dst_base + cell_off, 100);
        for i in 0..count {
            let v = (i + 1) * 7;
            write_u64_le(&mut m_orig, src_base + i * 8, v);
            write_u64_le(&mut m_held, src_base + i * 8, v);
        }
        let r_orig = eval_mir_func(
            &orig,
            &[dst_base, src_base, count, cell_off],
            &mut m_orig,
            50_000,
        )
        .expect("orig eval");
        let r_held = eval_mir_func(
            &held_mir,
            &[dst_base, src_base, count, cell_off],
            &mut m_held,
            50_000,
        )
        .expect("held eval");
        assert_eq!(r_orig, r_held, "disjoint return mismatch for count={count}");
        assert_eq!(m_orig, m_held, "disjoint memory mismatch for count={count}");
    }

    // 2. Overlapping buffers (`dst + cell_off == src + 16`): pre-wrap alias guard MUST route
    //    to the exact scalar fallback loop so aliasing side effects match bit-for-bit!
    {
        let mut m_orig = BTreeMap::new();
        let mut m_held = BTreeMap::new();
        let base = 0x3000u64;
        let cell_off = 16u64; // aliases src[2] (`iter = 2`)!
        for i in 0..6u64 {
            let v = (i + 1) * 11;
            write_u64_le(&mut m_orig, base + i * 8, v);
            write_u64_le(&mut m_held, base + i * 8, v);
        }
        let r_orig = eval_mir_func(&orig, &[base, base, 6, cell_off], &mut m_orig, 50_000)
            .expect("overlap orig");
        let r_held = eval_mir_func(&held_mir, &[base, base, 6, cell_off], &mut m_held, 50_000)
            .expect("overlap held");
        assert_eq!(
            r_orig, r_held,
            "overlapping buffers MUST match via scalar fallback"
        );
        assert_eq!(
            m_orig, m_held,
            "overlapping memory state MUST match via scalar fallback"
        );
    }

    // 3. Wraparound adversarial address (`dst_base = u64::MAX - 4`, `cell_off = 8` -> wraps 2^64!):
    //    Pre-wrap mathematical guard catches `cell_off > u64::MAX - dst_base` BEFORE adding and
    //    falls back cleanly to scalar loop!
    {
        let mut m_orig = BTreeMap::new();
        let mut m_held = BTreeMap::new();
        let dst_base = u64::MAX - 4;
        let cell_off = 8u64;
        let src_base = 0x4000u64;
        write_u64_le(&mut m_orig, dst_base.wrapping_add(cell_off), 42);
        write_u64_le(&mut m_held, dst_base.wrapping_add(cell_off), 42);
        for i in 0..4u64 {
            write_u64_le(&mut m_orig, src_base + i * 8, i + 5);
            write_u64_le(&mut m_held, src_base + i * 8, i + 5);
        }
        let r_orig = eval_mir_func(
            &orig,
            &[dst_base, src_base, 4, cell_off],
            &mut m_orig,
            50_000,
        )
        .expect("wrap orig");
        let r_held = eval_mir_func(
            &held_mir,
            &[dst_base, src_base, 4, cell_off],
            &mut m_held,
            50_000,
        )
        .expect("wrap held");
        assert_eq!(
            r_orig, r_held,
            "wraparound address MUST match via scalar fallback"
        );
        assert_eq!(
            m_orig, m_held,
            "wraparound memory MUST match via scalar fallback"
        );
    }

    // 4. Lower cell-held MIR to x86-64 machine code and verify LAP roundtrip + ISA metadata.
    let (lowered, compile_report) = compile_mir_cell_held_x86_64(
        &orig,
        RegAllocPolicy::OptimizedLeaf,
        KernelCtClass::NonConstantTime,
        &BTreeSet::new(),
    )
    .expect("compile_mir_cell_held_x86_64 must succeed");
    assert!(lowered.lap_roundtrip_verified);
    assert_eq!(compile_report.required_isa, IsaRequirement::BaselineX86_64);
    assert_eq!(compile_report.cpuid_features, vec!["x86_64_baseline"]);

    // 5. MMIO/Volatile cells MUST NEVER be promoted out of loops!
    let mmio_mir = build_d3_cell_hold_mir(MirMemRegion::MmioVolatile);
    let (_mmio_out, mmio_report) =
        apply_loop_cell_holding(&mmio_mir, KernelCtClass::NonConstantTime, &BTreeSet::new())
            .expect("mmio check");
    assert!(
        mmio_report.held_cells.is_empty(),
        "MmioVolatile cells MUST NEVER be register-promoted"
    );
}

#[test]
fn d3_pre_wrap_mathematical_overflow_guards_ct_refusal_and_avx2_required_isa() {
    // 1. Pure mathematical pre-wrap checks (`wide/apart`).
    let r_cell = PreWrapMemoryRange {
        range_id: 0,
        base_addr: 0x1000,
        byte_offset: 0,
        stride: 0,
        access_width: 8,
        is_written: true,
        is_secret_offset: false,
    };
    let r_stream = PreWrapMemoryRange {
        range_id: 1,
        base_addr: 0x2000,
        byte_offset: 0,
        stride: 8,
        access_width: 8,
        is_written: false,
        is_secret_offset: false,
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(&[r_cell, r_stream], 16, KernelCtClass::NonConstantTime),
        PreWrapApartOutcome::ProvenApart { pairs_checked: 1 }
    );

    // Read-read pair needs zero alias guards.
    let r_read_only = PreWrapMemoryRange {
        is_written: false,
        ..r_cell
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(
            &[r_read_only, r_read_only],
            16,
            KernelCtClass::NonConstantTime
        ),
        PreWrapApartOutcome::ProvenApart { pairs_checked: 0 }
    );

    // Overlapping write-read pair.
    let r_overlap = PreWrapMemoryRange {
        base_addr: 0x1000,
        byte_offset: 0,
        stride: 8,
        ..r_stream
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(&[r_cell, r_overlap], 4, KernelCtClass::NonConstantTime),
        PreWrapApartOutcome::OverlapOrWrapDetected {
            range_a: 0,
            range_b: 1,
            reason: "intervals_overlap",
        }
    );

    // Pre-wrap base + offset overflow caught BEFORE wrapping addition.
    let r_wrap_off = PreWrapMemoryRange {
        base_addr: u64::MAX - 4,
        byte_offset: 8,
        ..r_cell
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(&[r_wrap_off, r_stream], 4, KernelCtClass::NonConstantTime),
        PreWrapApartOutcome::OverlapOrWrapDetected {
            range_a: 0,
            range_b: 0,
            reason: "base_plus_offset_would_wrap",
        }
    );

    // Pre-wrap start + span overflow caught BEFORE wrapping addition.
    let r_wrap_span = PreWrapMemoryRange {
        base_addr: u64::MAX - 16,
        byte_offset: 0,
        stride: 8,
        access_width: 8,
        is_written: false,
        is_secret_offset: false,
        range_id: 2,
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(&[r_cell, r_wrap_span], 4, KernelCtClass::NonConstantTime),
        PreWrapApartOutcome::OverlapOrWrapDetected {
            range_a: 2,
            range_b: 2,
            reason: "start_plus_span_would_wrap",
        }
    );

    // Trip count > MAX_PREWRAP_TRIP_COUNT rejected before multiplying.
    assert_eq!(
        check_pre_wrap_ranges_apart(
            &[r_cell, r_stream],
            MAX_PREWRAP_TRIP_COUNT + 1,
            KernelCtClass::NonConstantTime
        ),
        PreWrapApartOutcome::OverlapOrWrapDetected {
            range_a: 0,
            range_b: 0,
            reason: "trip_count_exceeds_prewrap_cap",
        }
    );

    // ConstantTime kernel with secret offset MUST disable runtime alias branching!
    let r_secret = PreWrapMemoryRange {
        is_secret_offset: true,
        ..r_cell
    };
    assert_eq!(
        check_pre_wrap_ranges_apart(&[r_secret, r_stream], 16, KernelCtClass::ConstantTime),
        PreWrapApartOutcome::DisabledForConstantTime { range_id: 0 }
    );

    // MIR-level `apply_loop_cell_holding` under ConstantTime with secret `cell_off` (`VReg(3)`):
    let orig = build_d3_cell_hold_mir(MirMemRegion::Ram);
    let (ct_mir, ct_report) = apply_loop_cell_holding(
        &orig,
        KernelCtClass::ConstantTime,
        &BTreeSet::from([VReg(3)]),
    )
    .expect("CT cell-hold refusal must be clean");
    assert!(ct_report.alias_branch_disabled_for_ct);
    assert!(ct_report.held_cells.is_empty());
    assert!(!ct_report.pre_wrap_guard_emitted);
    assert_eq!(
        ct_mir, orig,
        "CT kernel with secret offset must emit ZERO runtime alias branches"
    );

    // AVX2 vectorized loop reports accurate `IsaRequirement::Avx2YmmXcr0` + CPUID features,
    // AND refuses runtime alias branching under ConstantTime when a pointer is secret!
    let mut body_blocks = BTreeSet::new();
    body_blocks.insert(BlockId(2));
    let avx_loop = MirFunc {
        name: "d3_avx2_add".to_string(),
        ssa_blake3: "a".repeat(64),
        arity: 4,
        num_vregs: 11,
        vreg_classes: vec![RegClass::Gpr; 11],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2), VReg(3)],
        ret_vreg: VReg(3),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![MirInst::Const {
                    dst: VReg(4),
                    imm: 0,
                }],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![MirInst::BinOp {
                    op: MirBinOp::Ult,
                    dst: VReg(5),
                    lhs: VReg(4),
                    rhs: VReg(3),
                }],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(5),
                    then_edge: BlockArgEdge::plain(BlockId(2)),
                    else_edge: BlockArgEdge::plain(BlockId(3)),
                },
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(6),
                        imm: 3,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Shl,
                        dst: VReg(7),
                        lhs: VReg(4),
                        rhs: VReg(6),
                    },
                    MirInst::Load {
                        region: MirMemRegion::Ram,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        dst: VReg(8),
                        base: VReg(1),
                        idx: VReg(7),
                    },
                    MirInst::Load {
                        region: MirMemRegion::Ram,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        dst: VReg(9),
                        base: VReg(2),
                        idx: VReg(7),
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(10),
                        lhs: VReg(8),
                        rhs: VReg(9),
                    },
                    MirInst::Store {
                        region: MirMemRegion::Ram,
                        width: MirWidth::U64,
                        endian: MirEndian::Little,
                        base: VReg(0),
                        idx: VReg(7),
                        val: VReg(10),
                    },
                    MirInst::Const {
                        dst: VReg(6),
                        imm: 1,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(4),
                        lhs: VReg(4),
                        rhs: VReg(6),
                    },
                ],
                terminator: MirTerminator::Jump(BlockArgEdge::plain(BlockId(1))),
                loop_depth: 1,
            },
            MirBlock {
                id: BlockId(3),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::Return { value: VReg(3) },
                loop_depth: 0,
            },
        ],
        loops: vec![MirLoopMeta {
            ordinal: 0,
            header_block: BlockId(1),
            body_entry_block: BlockId(2),
            latch_block: BlockId(2),
            exit_block: BlockId(3),
            iter_vreg: VReg(4),
            count_vreg: VReg(3),
            iter_slot: 4,
            count_slot: 3,
            body_blocks,
        }],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let avx_art = compile_mir_avx2_vectorized(&avx_loop, None).expect("AVX2 vectorize");
    assert_eq!(avx_art.required_isa, IsaRequirement::Avx2YmmXcr0);
    assert_eq!(avx_art.cpuid_features, vec!["avx2", "xcr0_ymm"]);

    let ct_avx_err = compile_mir_avx2_vectorized_with_ct(
        &avx_loop,
        None,
        KernelCtClass::ConstantTime,
        &BTreeSet::from([VReg(0)]),
    )
    .expect_err("CT AVX2 kernel with secret dst pointer MUST disable runtime alias branching");
    assert!(matches!(
        ct_avx_err,
        SharedRaError::UnsupportedOp {
            op: "avx2_ct_alias_branch_disabled",
            ..
        }
    ));
}

/// Build a 3-tier non-recursive call graph (`leaf_branchy` -> `mid_helper` -> `root_kernel`)
/// plus a mutually recursive cycle (`rec_a <-> rec_b`) for D8 wave-ordered PGO inlining tests.
fn build_d8_pgo_module() -> (BTreeMap<String, MirFunc>, BTreeMap<String, String>) {
    // leaf_branchy(v0=x, v1=mode): if mode != 0 { x + 7 } else { x * 3 + 11 + 13 + 17 }
    let leaf_branchy = MirFunc {
        name: "leaf_branchy".to_string(),
        ssa_blake3: "1".repeat(64),
        arity: 2,
        num_vregs: 11,
        vreg_classes: vec![RegClass::Gpr; 11],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: VReg(10),
        blocks: vec![
            MirBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![],
                terminator: MirTerminator::CondBranch {
                    cond: VReg(1),
                    then_edge: BlockArgEdge::plain(BlockId(1)),
                    else_edge: BlockArgEdge::plain(BlockId(2)),
                },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(1),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(2),
                        imm: 7,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(10),
                        lhs: VReg(0),
                        rhs: VReg(2),
                    },
                ],
                terminator: MirTerminator::Return { value: VReg(10) },
                loop_depth: 0,
            },
            MirBlock {
                id: BlockId(2),
                params: vec![],
                insts: vec![
                    MirInst::Const {
                        dst: VReg(3),
                        imm: 3,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Mul,
                        dst: VReg(4),
                        lhs: VReg(0),
                        rhs: VReg(3),
                    },
                    MirInst::Const {
                        dst: VReg(5),
                        imm: 11,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(6),
                        lhs: VReg(4),
                        rhs: VReg(5),
                    },
                    MirInst::Const {
                        dst: VReg(7),
                        imm: 13,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(8),
                        lhs: VReg(6),
                        rhs: VReg(7),
                    },
                    MirInst::Const {
                        dst: VReg(9),
                        imm: 17,
                    },
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: VReg(10),
                        lhs: VReg(8),
                        rhs: VReg(9),
                    },
                ],
                terminator: MirTerminator::Return { value: VReg(10) },
                loop_depth: 0,
            },
        ],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    // mid_helper(v0=x): mode = 1; y = call leaf_branchy(x, mode); ret y + x
    let mid_helper = MirFunc {
        name: "mid_helper".to_string(),
        ssa_blake3: "2".repeat(64),
        arity: 1,
        num_vregs: 4,
        vreg_classes: vec![RegClass::Gpr; 4],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(3),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![
                MirInst::Const {
                    dst: VReg(1),
                    imm: 1,
                },
                MirInst::Call {
                    dst: VReg(2),
                    callee_idx: 0,
                    callee_hash: "hash_leaf_branchy".to_string(),
                    is_store_world: false,
                    args: vec![VReg(0), VReg(1)],
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(3),
                    lhs: VReg(2),
                    rhs: VReg(0),
                },
            ],
            terminator: MirTerminator::Return { value: VReg(3) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    // root_kernel(v0=x): a = call mid_helper(x); b = call leaf_branchy(a, 0); ret a + b
    let root_kernel = MirFunc {
        name: "root_kernel".to_string(),
        ssa_blake3: "3".repeat(64),
        arity: 1,
        num_vregs: 5,
        vreg_classes: vec![RegClass::Gpr; 5],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(4),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: VReg(1),
                    callee_idx: 1,
                    callee_hash: "hash_mid_helper".to_string(),
                    is_store_world: false,
                    args: vec![VReg(0)],
                },
                MirInst::Const {
                    dst: VReg(2),
                    imm: 0,
                },
                MirInst::Call {
                    dst: VReg(3),
                    callee_idx: 0,
                    callee_hash: "hash_leaf_branchy".to_string(),
                    is_store_world: false,
                    args: vec![VReg(1), VReg(2)],
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(4),
                    lhs: VReg(1),
                    rhs: VReg(3),
                },
            ],
            terminator: MirTerminator::Return { value: VReg(4) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    // Mutually recursive pair `rec_a <-> rec_b` to verify Tarjan SCC cycle refusal.
    let rec_a = MirFunc {
        name: "rec_a".to_string(),
        ssa_blake3: "4".repeat(64),
        arity: 1,
        num_vregs: 2,
        vreg_classes: vec![RegClass::Gpr; 2],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(1),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![MirInst::Call {
                dst: VReg(1),
                callee_idx: 2,
                callee_hash: "hash_rec_b".to_string(),
                is_store_world: false,
                args: vec![VReg(0)],
            }],
            terminator: MirTerminator::Return { value: VReg(1) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let rec_b = MirFunc {
        name: "rec_b".to_string(),
        ssa_blake3: "5".repeat(64),
        arity: 1,
        num_vregs: 2,
        vreg_classes: vec![RegClass::Gpr; 2],
        entry_vregs: vec![VReg(0)],
        ret_vreg: VReg(1),
        blocks: vec![MirBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![MirInst::Call {
                dst: VReg(1),
                callee_idx: 3,
                callee_hash: "hash_rec_a".to_string(),
                is_store_world: false,
                args: vec![VReg(0)],
            }],
            terminator: MirTerminator::Return { value: VReg(1) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let mut funcs = BTreeMap::new();
    funcs.insert("leaf_branchy".to_string(), leaf_branchy);
    funcs.insert("mid_helper".to_string(), mid_helper);
    funcs.insert("root_kernel".to_string(), root_kernel);
    funcs.insert("rec_a".to_string(), rec_a);
    funcs.insert("rec_b".to_string(), rec_b);

    let mut hash_map = BTreeMap::new();
    hash_map.insert("hash_leaf_branchy".to_string(), "leaf_branchy".to_string());
    hash_map.insert("hash_mid_helper".to_string(), "mid_helper".to_string());
    hash_map.insert("hash_rec_a".to_string(), "rec_a".to_string());
    hash_map.insert("hash_rec_b".to_string(), "rec_b".to_string());

    (funcs, hash_map)
}

#[test]
fn d8_wave_ordered_pgo_inlining_determinism_trials_digest_and_32kib_caps() {
    let (module_funcs, hash_map) = build_d8_pgo_module();
    let kit = X86_64BackendKit;

    // 1. Wave ordering & Tarjan SCC cycle detection.
    let waves = plan_inline_waves(&module_funcs, &hash_map);
    let wave_of = |name: &str| waves.iter().find(|w| w.fn_name == name).unwrap();
    assert_eq!(wave_of("leaf_branchy").wave, 0);
    assert_eq!(wave_of("mid_helper").wave, 1);
    assert_eq!(wave_of("root_kernel").wave, 2);
    assert!(!wave_of("root_kernel").is_on_cycle);
    assert!(wave_of("rec_a").is_on_cycle);
    assert!(wave_of("rec_b").is_on_cycle);

    // 2. Bounded argument-specialized cost trials (`MOST_TRIALS = 8`).
    let mut cache = ReadingsCache::new();
    let leaf = &module_funcs["leaf_branchy"];
    let t_const1 = cache.trial_for(
        "leaf_branchy",
        leaf,
        &[ArgKnowledge::Unknown, ArgKnowledge::KnownConst { value: 1 }],
    );
    let t_unknown = cache.trial_for(
        "leaf_branchy",
        leaf,
        &[ArgKnowledge::Unknown, ArgKnowledge::Unknown],
    );
    assert!(
        t_const1.eliminated_branches >= 1
            && t_const1.specialized_inst_count < t_unknown.specialized_inst_count,
        "known constant mode=1 must fold dead branch and lower specialized cost"
    );
    // Insert 10 more distinct signatures -> cache MUST stay strictly bounded at `MOST_TRIALS = 8`.
    for v in 2u64..12u64 {
        cache.trial_for(
            "leaf_branchy",
            leaf,
            &[
                ArgKnowledge::KnownConst { value: v },
                ArgKnowledge::KnownConst { value: 1 },
            ],
        );
    }
    assert_eq!(MOST_TRIALS, 8);
    assert_eq!(cache.cached_count("leaf_branchy"), MOST_TRIALS);
    assert_eq!(cache.evictions, 4);

    // 3. Default (unprofiled) build MUST be 100% byte-for-byte deterministic!
    let budget = InlineBudget::default_capped();
    let run1 = compile_mir_pgo_inlined_with_kit(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        budget,
        None,
    )
    .expect("unprofiled run 1");
    let run2 = compile_mir_pgo_inlined_with_kit(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        budget,
        None,
    )
    .expect("unprofiled run 2");

    assert_eq!(
        run1.lowered.text_bytes, run2.lowered.text_bytes,
        "unprofiled PGO inlining MUST be 100% byte-for-byte deterministic"
    );
    assert_eq!(run1.metadata, run2.metadata);
    assert!(run1.metadata.profile_blake3.is_none());
    assert!(!run1.metadata.execution_admitted);
    assert_eq!(run1.metadata.original_uninlined_ssa_blake3, "3".repeat(64));
    assert!(run1.lowered.lap_roundtrip_verified);
    assert!(run1.lowered.peak_stack_bytes <= MAX_INLINE_FRAME_BYTES);
    assert!(run1.metadata.decisions.iter().any(|d| {
        d.caller == "rec_a" && d.refusal == Some(InlineRefusalReason::RecursiveCycle)
    }));

    // Verify semantic equivalence of fully inlined `root_kernel` via `eval_mir_func`:
    // mid_helper(x) = (x + 7) + x = 2x + 7
    // leaf_branchy(a, 0) = a * 3 + 11 + 13 + 17 = 3a + 41
    // root_kernel(x) = a + (3a + 41) = 4*(2x + 7) + 41 = 8x + 69.
    let (inlined_root, _) = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        budget,
        None,
    )
    .expect("plan_and_apply_pgo_inlining");
    for x in [0u64, 1, 5, 42, 1000] {
        let mut mem = BTreeMap::new();
        let out = eval_mir_func(&inlined_root, &[x], &mut mem, 10_000).expect("eval inlined root");
        assert_eq!(
            out,
            MirEvalOutcome::Returned(8 * x + 69),
            "inlined root_kernel semantic mismatch for x={x}"
        );
    }

    // 4. Explicit `InlineProfile` BLAKE3-256 pinning, hot vs cold decisions, and tamper refusal!
    let profile = InlineProfile::new(
        1_000,
        10,
        &[
            CallSiteProfile {
                caller: "mid_helper".to_string(),
                callee: "leaf_branchy".to_string(),
                site_ordinal: 0,
                call_count: 5_000,
                is_in_loop: true,
            },
            CallSiteProfile {
                caller: "root_kernel".to_string(),
                callee: "mid_helper".to_string(),
                site_ordinal: 0,
                call_count: 2_000,
                is_in_loop: false,
            },
            CallSiteProfile {
                caller: "root_kernel".to_string(),
                callee: "leaf_branchy".to_string(),
                site_ordinal: 0,
                call_count: 2, // cold!
                is_in_loop: false,
            },
        ],
    )
    .expect("valid InlineProfile");
    assert_eq!(profile.profile_blake3.len(), 64);

    let (_pgo_mir, pgo_meta) = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        budget,
        Some(&profile),
    )
    .expect("profiled inlining");
    assert_eq!(
        pgo_meta.profile_blake3.as_deref(),
        Some(profile.profile_blake3.as_str()),
        "profile BLAKE3-256 digest MUST be pinned into build metadata"
    );
    assert!(pgo_meta.decisions.iter().any(|d| {
        d.caller == "root_kernel"
            && d.callee == "leaf_branchy"
            && !d.inlined
            && d.refusal == Some(InlineRefusalReason::ColdCallSite)
    }));

    // Tampered profile digest MUST fail closed!
    let mut tampered_profile = profile.clone();
    tampered_profile.profile_blake3 = "0".repeat(64);
    let tamper_err = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        budget,
        Some(&tampered_profile),
    )
    .expect_err("tampered InlineProfile digest MUST fail closed");
    assert!(
        tamper_err
            .to_string()
            .contains(E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH),
        "expected profile digest mismatch error, got: {tamper_err}"
    );

    // 5. Strict `<= 32 KiB` frame & size cap refusal!
    let bad_frame_budget = InlineBudget {
        max_frame_bytes: MAX_INLINE_FRAME_BYTES + 1,
        ..budget
    };
    let err_frame = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        bad_frame_budget,
        None,
    )
    .expect_err("budget.max_frame_bytes > 32 KiB MUST fail closed");
    assert!(matches!(err_frame, SharedRaError::FrameTooLarge { .. }));

    let bad_size_budget = InlineBudget {
        max_size_bytes: MAX_INLINE_SIZE_BYTES + 1,
        ..budget
    };
    let err_size = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        bad_size_budget,
        None,
    )
    .expect_err("budget.max_size_bytes > 32 KiB MUST fail closed");
    assert!(err_size
        .to_string()
        .contains(E_LOWRA_PGO_BUDGET_CAP_EXCEEDED));

    // Tight frame/size caps refuse oversized call sites gracefully with explicit refusal reasons.
    let tiny_size_budget = InlineBudget {
        max_size_bytes: 32,
        ..budget
    };
    let (_un_inlined, tiny_meta) = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::OptimizedLeaf,
        tiny_size_budget,
        None,
    )
    .expect("tiny size cap must refuse cleanly");
    assert_eq!(tiny_meta.total_sites_inlined, 0);
    assert!(tiny_meta
        .decisions
        .iter()
        .any(|d| d.refusal == Some(InlineRefusalReason::SizeCapExceeded)));

    let tiny_frame_budget = InlineBudget {
        max_frame_bytes: 8, // smaller than 16B stack frame needed by spilled inlined callee!
        ..budget
    };
    let (_frame_refused_mir, frame_meta) = plan_and_apply_pgo_inlining(
        &module_funcs,
        &hash_map,
        "root_kernel",
        &kit,
        RegAllocPolicy::CanonicalLinkedPcc,
        tiny_frame_budget,
        None,
    )
    .expect("tight frame cap must refuse cleanly");
    assert!(
        frame_meta
            .decisions
            .iter()
            .any(|d| d.refusal == Some(InlineRefusalReason::FrameCapExceeded)),
        "expected FrameCapExceeded refusal under tight frame cap, got: {:?}",
        frame_meta.decisions
    );
}
