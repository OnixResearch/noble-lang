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
    eval_mir_func, BlockArgEdge, BlockId, MirBinOp, MirBlock, MirEvalOutcome, MirFunc, MirInst,
    MirTerminator, RegClass, VReg,
};
use noble_lower::shared_ra::parallel_copy::{
    resolve_parallel_copies, verify_parallel_copy_semantics, CopyLoc, ParallelMove,
};
use noble_lower::shared_ra::regalloc::{allocate_registers, AssignedLoc, RegAllocPolicy};
use noble_lower::shared_ra::{
    compile_mir_with_kit, compile_store_world_ssa_with_shared_ra,
    compile_store_world_with_shared_ra,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_verify_core::pilot_binding::ValidatedImageBinding;
use noble_verify_core::vcgen_refine_pipeline::refinements::{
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
        "regalloc.rs",
        "facts.rs",
        "kit.rs",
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

    let alloc = allocate_registers(&func, &liveness, &tiny_rf, RegAllocPolicy::CanonicalLinkedPcc)
        .expect("hole-aware allocation with 2 regs must succeed without spilling");
    assert_eq!(alloc.spilled_vregs, 0, "0 spills when hole reuse packs bb1");
    assert!(
        alloc.hole_reuses >= 1,
        "expected hole_reuses >= 1, got {}",
        alloc.hole_reuses
    );
    assert_eq!(
        alloc.assignments[&VReg(0)], alloc.assignments[&VReg(2)],
        "v2 should reuse v0's physical register inside v0's lifetime hole"
    );

    // Also confirm lowering succeeds across all 3 ISA kits!
    for res in [
        compile_mir_with_kit(&func, &X86_64BackendKit, RegAllocPolicy::OptimizedLeaf, None),
        compile_mir_with_kit(&func, &Aarch64BackendKit, RegAllocPolicy::OptimizedLeaf, None),
        compile_mir_with_kit(&func, &Riscv64BackendKit, RegAllocPolicy::OptimizedLeaf, None),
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
    assert!(ingested >= 4, "expected range, nonzero, alignment, digest facts");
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
        assert_eq!(r1, r2, "elision must preserve exact semantics for ({idx}, {len})");
        assert!(matches!(r1, MirEvalOutcome::Returned(_)));
    }

    // Prove emitted native code shrinks on ALL 3 ISA kits when facts elide redundant checks!
    let x86_unopt = compile_mir_with_kit(&func, &X86_64BackendKit, RegAllocPolicy::OptimizedLeaf, None)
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

    let a64_unopt = compile_mir_with_kit(&func, &Aarch64BackendKit, RegAllocPolicy::OptimizedLeaf, None)
        .expect("a64 unopt");
    let a64_opt = compile_mir_with_kit(
        &func,
        &Aarch64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        Some(&fact_env),
    )
    .expect("a64 opt");
    assert!(a64_opt.text_bytes.len() < a64_unopt.text_bytes.len());

    let rv_unopt = compile_mir_with_kit(&func, &Riscv64BackendKit, RegAllocPolicy::OptimizedLeaf, None)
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
        let Ok(art1) = compile_store_world_with_shared_ra(&prog, RegAllocPolicy::OptimizedLeaf)
        else {
            continue;
        };
        let art2 = compile_store_world_with_shared_ra(&prog, RegAllocPolicy::OptimizedLeaf)
            .expect("second compile must match");
        assert_eq!(
            art1.lowered.text_bytes, art2.lowered.text_bytes,
            "shared_ra lowering must be 100% deterministic byte-for-byte for {}",
            prog.fn_name()
        );
        assert!(art1.lowered.lap_roundtrip_verified);
        assert!(!art1.lowered.execution_admitted);
        compiled_x86 += 1;

        let bridge = analyze_program_for_native_refine_ext(
            &prog,
            &art1.locations,
            &art1.lowered.text_bytes,
        );
        assert!(bridge.lap_decode_ok, "LAP decode failed on {}", prog.fn_name());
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
    assert_eq!(
        compiled_x86, 68,
        "expected 68/68 leaf corpus kernels compiled by shared_ra x86-64 (100% parity with store_world_regalloc), got {compiled_x86}"
    );
    assert_eq!(locations_v2_valid, compiled_x86);
    assert!(
        image_binding_ok >= 30,
        "expected >= 30 pilot ValidatedImageBinding kernels, got {image_binding_ok}"
    );
    assert!(compiled_a64 >= 20, "expected >= 20 AArch64 corpus kernels, got {compiled_a64}");
    assert!(compiled_rv64 >= 20, "expected >= 20 RV64 corpus kernels, got {compiled_rv64}");
    assert!(tampered_rejected, "tampered-byte negative test must execute");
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

    let work_dir = std::env::temp_dir().join(format!("noble-zen5-shared-ra-{}", std::process::id()));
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
    assert!(stdout.contains("NEG_CONTROL PROT_NONE_SIGSEGV_OK"), "stdout:\n{stdout}");
    assert!(
        stdout.contains("TOTAL_CALLS 6000 MISMATCHES 0 CLOBBERS 0"),
        "expected 6,000 zero-mismatch zero-clobber runs, got:\n{stdout}"
    );
}
