#![forbid(unsafe_code)]
//! Live E2E Suite for HoTT Ideas #1 & #2 in `noble-lower`:
//!
//! - **Idea #2 (`opt_path_groupoid.rs`):** Proof-relevant `OptPath` groupoid vs.
//!   mere-proposition `SpecRefinementPropReceipt` truncation, gated by Noble's
//!   self-hosted `kernels/verify/tv_*.nssa` validators AND `RepEquivWitness`.
//! - **Idea #1 (`rep_transport_rsi.rs`):** Representation-changing RSI across
//!   3 real equivalences (`AoS <-> SoA`, `Unpacked2xU32 <-> PackedU64`,
//!   `Plain <-> XorMasked64`), compiled via real `noble-lower` backends and
//!   verified with `>= 6,000` live AMD Zen 5 `PROT_NONE` guard-page +
//!   `0xA5A5A5A5DEADBEEF` poisoned-stack hardware univalent commutation calls
//!   (`inv_fun(exec_B(to_fun(x))) == exec_A(x)`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_lower::nssa_fast_codegen::compile_store_world_fast_with_tv;
use noble_lower::opt_path_groupoid::{
    ArchiveIngestOutcome, HomotopyPathArchive, OptNodeId, OptPath, OptStepKind, PathCost,
    VerifiedOptEdge, E_OPT_PATH_CT_REGRESSION, E_OPT_PATH_EMPTY_ARCHIVE,
    E_OPT_PATH_ENDPOINT_MISMATCH, E_OPT_PATH_REPR_MISMATCH, E_OPT_PATH_SPEC_MISMATCH,
    OPT_PATH_GROUPOID_SCHEMA, OPT_PATH_GROUPOID_TRUST_ROLE, SPEC_REFINEMENT_PROP_SCHEMA,
};
use noble_lower::rep_transport_rsi::{
    compile_and_verify_rep_transport_pair, run_all_rep_transport_rsi_pairs, RepEquivWitness,
    RepKind, RepTransformCandidate, E_REP_EQUIV_INSUFFICIENT_VECTORS, E_REP_EQUIV_NOT_BIJECTIVE,
    REP_TRANSPORT_RSI_SCHEMA, REP_TRANSPORT_RSI_TRUST_ROLE,
};
use noble_lower::self_evolving_passes::{
    validate_candidate_with_self_tv, validate_fast_tv_bundle_with_self_tv, CompilerPassCandidate,
    CompilerPassSpec, DagLinkStrategy, PeepholePassRule, RegAllocStrategy, SelfTvValidatorSuite,
    E_SELF_TV_REJECTED,
};
use noble_lower::store_world_regalloc::{
    compile_store_world_regalloc, optimize_regalloc_text_with_rewrite_trace,
};
use noble_lower::store_world_superopt::compile_store_world_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_clang_binary() -> String {
    for var in ["NOBLE_CLANG", "CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).is_file() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn artifact_work_dir(subdir: &str) -> PathBuf {
    let dir = std::env::temp_dir()
        .join(format!("noble-hott-w2-{}", std::process::id()))
        .join(subdir);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create hott-w2 work dir");
    dir
}

fn count_insts(bytes: &[u8]) -> usize {
    decode_stream_regalloc(bytes)
        .map(|v| v.len())
        .unwrap_or_else(|_| (bytes.len() / 4).max(1))
}

#[test]
fn opt_path_groupoid_composes_inverts_deduplicates_homotopic_trajectories_and_fails_closed() {
    let root = repo_root();
    let suite = SelfTvValidatorSuite::load_from_repo_root(&root)
        .expect("load all 4 self-hosted tv_*.nssa validators");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // ------------------------------------------------------------------------
    // 1. Real self-hosted TV pass verdicts (sound passes) & fail-closed mutants
    // ------------------------------------------------------------------------
    let cand_ra_lin = CompilerPassCandidate::new(
        "hott_ra_linear",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::LinearScanCallerFirst),
        "9-GPR linear scan regalloc",
    );
    let verdict_ra_lin = validate_candidate_with_self_tv(&suite, &cand_ra_lin)
        .expect("sound LinearScanCallerFirst must pass tv_cfg_regalloc.nssa");

    let cand_ra_sup = CompilerPassCandidate::new(
        "hott_ra_superopt",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::SuperoptPool11Gpr),
        "11-GPR leaf superopt pool",
    );
    let verdict_ra_sup = validate_candidate_with_self_tv(&suite, &cand_ra_sup)
        .expect("sound SuperoptPool11Gpr must pass tv_cfg_regalloc.nssa");

    let cand_peep = CompilerPassCandidate::new(
        "hott_peep_alg",
        1,
        None,
        CompilerPassSpec::Peephole(PeepholePassRule::AlgebraicIdentityAndStrengthReduce),
        "LAP peephole rewrite trace",
    );
    let verdict_peep = validate_candidate_with_self_tv(&suite, &cand_peep)
        .expect("sound AlgebraicIdentityAndStrengthReduce must pass tv_peephole_equiv.nssa");

    // Adversarial mutants MUST fail closed with E_SELF_TV_REJECTED (cannot mint VerifiedOptEdge!).
    let bad_mutants = [
        CompilerPassCandidate::new(
            "bad_peep",
            1,
            None,
            CompilerPassSpec::Peephole(PeepholePassRule::MutantMovNonZeroToXor),
            "unsound mov 1 -> xor 0",
        ),
        CompilerPassCandidate::new(
            "bad_ra",
            1,
            None,
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedCalleeSavedRestore),
            "drops callee-saved restore",
        ),
        CompilerPassCandidate::new(
            "bad_dag_ct",
            1,
            None,
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCtPolicyDowngrade),
            "CT policy downgrade",
        ),
    ];
    for mutant in &bad_mutants {
        let err = validate_candidate_with_self_tv(&suite, mutant)
            .expect_err("adversarial mutant MUST be rejected by self-hosted TV");
        assert_eq!(err.code, E_SELF_TV_REJECTED);
    }

    // ------------------------------------------------------------------------
    // 2. Homotopy Class 1 on real `kernels/nssa2/kv_slot_commit.nssa`
    //    Three parallel trajectories from the same `canonical` node:
    //    - Route 1A: canonical -> regalloc -> peephole
    //    - Route 1B: canonical -> superopt
    //    - Route 1C: canonical -> fast_tv_bundle (live FastTvWitnessBundle!)
    // ------------------------------------------------------------------------
    let kv_src = std::fs::read_to_string(root.join("kernels/nssa2/kv_slot_commit.nssa"))
        .expect("read kv_slot_commit.nssa");
    let kv_prog = parse_store_world_ssa(&kv_src, &reg).expect("parse kv_slot_commit.nssa");
    let kv_spec_id = format!("spec:kv_slot_commit:{}", kv_prog.ssa_blake3());

    let kv_ra = compile_store_world_regalloc(&kv_prog).expect("compile kv regalloc");
    let kv_ra_insts = count_insts(&kv_ra.text_bytes);
    let kv_peep = optimize_regalloc_text_with_rewrite_trace(&kv_ra.text_bytes, None)
        .expect("peephole rewrite trace on kv_slot_commit");
    let kv_peep_blake3 = blake3::hash(&kv_peep.bytes).to_hex().to_string();
    let kv_sup = compile_store_world_superopt(&kv_prog).expect("compile kv superopt");
    let kv_sup_insts = count_insts(&kv_sup.text_bytes);
    let (kv_fast, kv_fast_bundle) =
        compile_store_world_fast_with_tv(&kv_prog).expect("compile kv fast with TV");
    let kv_fast_insts = count_insts(&kv_fast.text_bytes);
    let kv_fast_verdict =
        validate_fast_tv_bundle_with_self_tv(&suite, &kv_fast_bundle, &kv_fast.text_bytes)
            .expect("kv_slot_commit live FastTvWitnessBundle must pass self-hosted TV");

    let kv_node_canon = OptNodeId::new(&kv_spec_id, "canonical_ssa", kv_prog.ssa_blake3());
    let kv_cost_canon = PathCost::new(
        kv_ra.text_len + 32,
        kv_ra.static_stack_bound_bytes + 16,
        kv_ra_insts + 8,
        true,
    );

    let kv_node_ra = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_ra.text_blake3);
    let kv_cost_ra = PathCost::new(
        kv_ra.text_len,
        kv_ra.static_stack_bound_bytes,
        kv_ra_insts,
        true,
    );

    let kv_node_peep = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_peep_blake3);
    let kv_cost_peep = PathCost::new(
        kv_peep.bytes.len(),
        kv_ra.static_stack_bound_bytes,
        kv_peep.insts.len(),
        true,
    );

    let kv_node_sup = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_sup.text_blake3);
    let kv_cost_sup = PathCost::new(
        kv_sup.text_len,
        kv_sup.static_stack_bound_bytes,
        kv_sup_insts,
        true,
    );

    let kv_node_fast = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_fast.text_blake3);
    let kv_cost_fast = PathCost::new(
        kv_fast.text_len,
        kv_fast.static_stack_bound_bytes,
        kv_fast_insts,
        true,
    );

    // Route 1A: canonical -> regalloc -> peephole
    let e_kv_ra = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:regalloc_linear",
        kv_node_canon.clone(),
        kv_node_ra.clone(),
        kv_cost_canon,
        kv_cost_ra,
        &verdict_ra_lin,
    )
    .expect("mint kv regalloc edge");
    let e_kv_peep = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:peephole_trace",
        kv_node_ra.clone(),
        kv_node_peep.clone(),
        kv_cost_ra,
        kv_cost_peep,
        &verdict_peep,
    )
    .expect("mint kv peephole edge");
    let p_kv_ra = OptPath::from_edge(e_kv_ra);
    let p_kv_peep = OptPath::from_edge(e_kv_peep);
    let path_kv_1a = p_kv_ra
        .compose(&p_kv_peep)
        .expect("compose canonical -> regalloc -> peephole");

    // Route 1B: canonical -> superopt
    let e_kv_sup = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:superopt_11gpr",
        kv_node_canon.clone(),
        kv_node_sup.clone(),
        kv_cost_canon,
        kv_cost_sup,
        &verdict_ra_sup,
    )
    .expect("mint kv superopt edge");
    let path_kv_1b = OptPath::from_edge(e_kv_sup);

    // Route 1C: canonical -> fast_tv_bundle
    let e_kv_fast = VerifiedOptEdge::from_self_tv_bundle_verdict(
        "kv:fast_codegen_tv",
        OptStepKind::RegAllocHeuristic,
        kv_node_canon.clone(),
        kv_node_fast.clone(),
        kv_cost_canon,
        kv_cost_fast,
        &kv_fast_verdict,
    )
    .expect("mint kv fast TV bundle edge");
    let path_kv_1c = OptPath::from_edge(e_kv_fast);

    // Proof relevance: all 3 trajectories have DISTINCT canonical_path_blake3!
    assert_ne!(
        path_kv_1a.canonical_path_blake3(),
        path_kv_1b.canonical_path_blake3()
    );
    assert_ne!(
        path_kv_1a.canonical_path_blake3(),
        path_kv_1c.canonical_path_blake3()
    );
    assert_ne!(
        path_kv_1b.canonical_path_blake3(),
        path_kv_1c.canonical_path_blake3()
    );

    // 2-cell homotopy grouping: all 3 trajectories share IDENTICAL homotopy_class_key_blake3!
    assert_eq!(
        path_kv_1a.homotopy_class_key_blake3(),
        path_kv_1b.homotopy_class_key_blake3()
    );
    assert_eq!(
        path_kv_1a.homotopy_class_key_blake3(),
        path_kv_1c.homotopy_class_key_blake3()
    );

    // Mere-proposition truncation: ALL 3 collapse to the EXACT SAME SpecRefinementPropReceipt!
    let prop_1a = path_kv_1a.collapse_to_spec_receipt();
    let prop_1b = path_kv_1b.collapse_to_spec_receipt();
    let prop_1c = path_kv_1c.collapse_to_spec_receipt();
    prop_1a.verify_prop_blake3().expect("prop_1a digest");
    assert_eq!(prop_1a.schema, SPEC_REFINEMENT_PROP_SCHEMA);
    assert_eq!(prop_1a.trust_role, OPT_PATH_GROUPOID_TRUST_ROLE);
    assert!(!prop_1a.execution_admitted);
    assert_eq!(prop_1a, prop_1b);
    assert_eq!(prop_1a, prop_1c);

    // ------------------------------------------------------------------------
    // 3. Groupoid Laws: Identity, Associativity, Involutive Inversion, Round-Trip Loop
    // ------------------------------------------------------------------------
    let refl_src = OptPath::refl(kv_node_canon.clone(), kv_cost_canon);
    let refl_dst = OptPath::refl(kv_node_peep.clone(), kv_cost_peep);
    assert_eq!(
        refl_src.compose(&path_kv_1a).expect("left identity"),
        path_kv_1a
    );
    assert_eq!(
        path_kv_1a.compose(&refl_dst).expect("right identity"),
        path_kv_1a
    );

    // Associativity across 3 steps: (p_kv_ra ; p_kv_peep) ; p_kv_peep^-1 == p_kv_ra ; (p_kv_peep ; p_kv_peep^-1)
    let p_kv_peep_inv = p_kv_peep.invert();
    let assoc_lhs = p_kv_ra
        .compose(&p_kv_peep)
        .expect("assoc lhs1")
        .compose(&p_kv_peep_inv)
        .expect("assoc lhs2");
    let assoc_rhs = p_kv_ra
        .compose(&p_kv_peep.compose(&p_kv_peep_inv).expect("assoc rhs1"))
        .expect("assoc rhs2");
    assert_eq!(assoc_lhs, assoc_rhs);

    // Involutive inversion: (p^-1)^-1 == p
    let inv_1a = path_kv_1a.invert();
    assert_eq!(inv_1a.src(), path_kv_1a.dst());
    assert_eq!(inv_1a.dst(), path_kv_1a.src());
    assert_eq!(inv_1a.invert(), path_kv_1a);

    // Round-trip loop p ; p^-1 is homotopic to refl_src yet proof-relevantly distinct!
    let roundtrip_loop = path_kv_1a
        .compose(&inv_1a)
        .expect("round-trip loop composition");
    assert_eq!(roundtrip_loop.src(), &kv_node_canon);
    assert_eq!(roundtrip_loop.dst(), &kv_node_canon);
    assert_eq!(roundtrip_loop.step_count(), 4);
    assert_eq!(
        roundtrip_loop.homotopy_class_key_blake3(),
        refl_src.homotopy_class_key_blake3()
    );
    assert_eq!(
        roundtrip_loop.collapse_to_spec_receipt(),
        refl_src.collapse_to_spec_receipt()
    );
    assert_ne!(
        roundtrip_loop.canonical_path_blake3(),
        refl_src.canonical_path_blake3()
    );

    // ------------------------------------------------------------------------
    // 4. Homotopy Class 2 combining Idea #1 (RepTransform) + Idea #2 (OptPath Groupoid):
    //    `Unpacked2xU32ToPackedU64` — parallel trajectories:
    //    - Route 2A: canonical -> regalloc -> peephole (stays unpacked)
    //    - Route 2B: canonical -> superopt (stays unpacked)
    //    - Route 2C: canonical -> rep_transport -> regalloc/superopt (packed u64 SWAR!)
    // ------------------------------------------------------------------------
    let rep_kind = RepKind::Unpacked2xU32ToPackedU64;
    let rep_witness = RepEquivWitness::verify_bijection(rep_kind, 1_024, 0xCAFE_BABE_1234_5678)
        .expect("mint Unpacked2xU32ToPackedU64 bijectivity witness");
    let rep_pair =
        compile_and_verify_rep_transport_pair(rep_kind, &rep_witness, 64, 0xCAFE_BABE_1234_5678)
            .expect("compile Unpacked2xU32ToPackedU64 kernel pair");
    let rep_spec = rep_kind.spec_id();

    let unpacked_prog =
        parse_store_world_ssa(rep_kind.source_nssa(), &reg).expect("parse unpacked kernel");
    let unpacked_sup =
        compile_store_world_superopt(&unpacked_prog).expect("compile unpacked superopt");
    let unpacked_sup_insts = count_insts(&unpacked_sup.text_bytes);
    let unpacked_peep =
        optimize_regalloc_text_with_rewrite_trace(&rep_pair.baseline_text_bytes, None)
            .expect("peephole unpacked kernel");
    let unpacked_peep_blake3 = blake3::hash(&unpacked_peep.bytes).to_hex().to_string();

    let rep_node_src = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.source_ssa_blake3,
    );
    let rep_cost_src = PathCost::new(
        rep_pair.summary.baseline_code_bytes + 48,
        rep_pair.summary.baseline_stack_bytes + 16,
        rep_pair.summary.baseline_insn_count + 10,
        true,
    );

    let rep_node_ra = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.baseline_text_blake3,
    );
    let rep_cost_ra = PathCost::new(
        rep_pair.summary.baseline_code_bytes,
        rep_pair.summary.baseline_stack_bytes,
        rep_pair.summary.baseline_insn_count,
        true,
    );

    let rep_node_peep = OptNodeId::new(rep_spec, rep_kind.source_repr_tag(), &unpacked_peep_blake3);
    let rep_cost_peep = PathCost::new(
        unpacked_peep.bytes.len(),
        rep_pair.summary.baseline_stack_bytes,
        unpacked_peep.insts.len(),
        true,
    );

    let rep_node_sup = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &unpacked_sup.text_blake3,
    );
    let rep_cost_sup = PathCost::new(
        unpacked_sup.text_len,
        unpacked_sup.static_stack_bound_bytes,
        unpacked_sup_insts,
        true,
    );

    let rep_node_packed_ssa = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.target_ssa_blake3,
    );
    let rep_cost_packed_ssa = PathCost::new(
        rep_pair.summary.transformed_regalloc_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_regalloc_insn_count,
        true,
    );

    let rep_node_packed_opt = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.transformed_text_blake3,
    );
    let rep_cost_packed_opt = PathCost::new(
        rep_pair.summary.transformed_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_insn_count,
        true,
    );

    // Route 2A: canonical -> regalloc -> peephole
    let path_rep_2a = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_regalloc",
            rep_node_src.clone(),
            rep_node_ra.clone(),
            rep_cost_src,
            rep_cost_ra,
            &verdict_ra_lin,
        )
        .expect("mint unpacked regalloc"),
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_peephole",
            rep_node_ra.clone(),
            rep_node_peep.clone(),
            rep_cost_ra,
            rep_cost_peep,
            &verdict_peep,
        )
        .expect("mint unpacked peephole"),
    ))
    .expect("compose route 2A");

    // Route 2B: canonical -> superopt (still unpacked)
    let path_rep_2b = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_superopt",
            rep_node_src.clone(),
            rep_node_sup.clone(),
            rep_cost_src,
            rep_cost_sup,
            &verdict_ra_sup,
        )
        .expect("mint unpacked superopt"),
    );

    // Route 2C: canonical -> rep_transport -> regalloc/superopt (packed SWAR u64!)
    let path_rep_2c = OptPath::from_edge(
        VerifiedOptEdge::from_rep_equiv_witness(
            "rep:unpacked2xu32_to_packed_u64",
            rep_node_src.clone(),
            rep_node_packed_ssa.clone(),
            rep_cost_src,
            rep_cost_packed_ssa,
            &rep_witness,
        )
        .expect("mint RepTransform edge from RepEquivWitness"),
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:packed_superopt",
            rep_node_packed_ssa.clone(),
            rep_node_packed_opt.clone(),
            rep_cost_packed_ssa,
            rep_cost_packed_opt,
            &verdict_ra_sup,
        )
        .expect("mint packed superopt edge"),
    ))
    .expect("compose route 2C");

    // All 3 trajectories (even crossing a representation boundary!) share ONE homotopy class!
    assert_eq!(
        path_rep_2a.homotopy_class_key_blake3(),
        path_rep_2b.homotopy_class_key_blake3()
    );
    assert_eq!(
        path_rep_2a.homotopy_class_key_blake3(),
        path_rep_2c.homotopy_class_key_blake3()
    );
    assert_eq!(
        path_rep_2a.collapse_to_spec_receipt(),
        path_rep_2c.collapse_to_spec_receipt()
    );
    assert_ne!(
        path_rep_2a.canonical_path_blake3(),
        path_rep_2c.canonical_path_blake3()
    );
    // And they sit in a DISTINCT homotopy class from kv_slot_commit!
    assert_ne!(
        path_rep_2a.homotopy_class_key_blake3(),
        path_kv_1a.homotopy_class_key_blake3()
    );

    // ------------------------------------------------------------------------
    // 5. HomotopyPathArchive ingestion, dedup, Pareto selection & receipt
    // ------------------------------------------------------------------------
    let mut archive = HomotopyPathArchive::new();
    let empty_err = archive
        .emit_receipt()
        .expect_err("empty archive must fail closed");
    assert_eq!(empty_err.code, E_OPT_PATH_EMPTY_ARCHIVE);

    assert_eq!(
        archive.ingest_path(path_kv_1a.clone()).expect("ingest 1A"),
        ArchiveIngestOutcome::NewHomotopyClassWinner
    );
    let _out_1b = archive.ingest_path(path_kv_1b.clone()).expect("ingest 1B");
    let _out_1c = archive.ingest_path(path_kv_1c.clone()).expect("ingest 1C");
    // Re-ingesting identical canonical path is an idempotent duplicate.
    assert_eq!(
        archive.ingest_path(path_kv_1a.clone()).expect("dup 1A"),
        ArchiveIngestOutcome::DuplicateCanonicalPath
    );

    assert_eq!(
        archive.ingest_path(path_rep_2a.clone()).expect("ingest 2A"),
        ArchiveIngestOutcome::NewHomotopyClassWinner
    );
    let _out_2b = archive.ingest_path(path_rep_2b.clone()).expect("ingest 2B");
    assert_eq!(
        archive.ingest_path(path_rep_2c.clone()).expect("ingest 2C"),
        ArchiveIngestOutcome::PromotedParetoWinner,
        "representation-changed packed u64 route MUST strictly Pareto-dominate unpacked routes"
    );

    let receipt = archive
        .emit_receipt()
        .expect("emit OptPathGroupoidReceipt");
    receipt
        .verify_receipt_blake3()
        .expect("OptPathGroupoidReceipt digest must verify");
    assert_eq!(receipt.schema, OPT_PATH_GROUPOID_SCHEMA);
    assert_eq!(receipt.trust_role, OPT_PATH_GROUPOID_TRUST_ROLE);
    assert!(!receipt.execution_admitted);
    assert_eq!(receipt.homotopy_class_count, 2);
    assert_eq!(receipt.total_paths_ingested, 7);
    assert_eq!(receipt.unique_canonical_paths, 6);
    assert_eq!(receipt.homotopic_paths_deduplicated, 4);

    let rep_class = receipt
        .classes
        .iter()
        .find(|c| c.spec_id == rep_spec)
        .expect("rep class summary");
    assert_eq!(rep_class.trajectory_count, 3);
    assert_eq!(rep_class.homotopic_dedup_count, 2);
    assert_eq!(
        rep_class.winner.canonical_path_blake3,
        path_rep_2c.canonical_path_blake3()
    );
    assert_eq!(rep_class.winner.dst_repr_tag, rep_kind.target_repr_tag());
    assert!(
        rep_class.winner.cost.code_bytes < path_rep_2a.dst_cost().code_bytes
            && rep_class.winner.cost.code_bytes < path_rep_2b.dst_cost().code_bytes,
        "packed winner ({}B) must beat both unpacked routes ({}B, {}B)",
        rep_class.winner.cost.code_bytes,
        path_rep_2a.dst_cost().code_bytes,
        path_rep_2b.dst_cost().code_bytes
    );

    let receipt_json = serde_json::to_string_pretty(&receipt).expect("serialize groupoid receipt");
    assert!(
        !receipt_json.contains("independent_kernel_verified"),
        "untrusted groupoid receipt must NEVER claim independent kernel verification"
    );

    // ------------------------------------------------------------------------
    // 6. Fail-Closed Negative Controls on OptPath Groupoid
    // ------------------------------------------------------------------------
    // 6a. Endpoint mismatch: p_kv_peep (ra -> peep) cannot compose with path_kv_1b (canon -> sup).
    let err_ep = p_kv_peep
        .compose(&path_kv_1b)
        .expect_err("mismatched endpoints MUST fail closed");
    assert_eq!(err_ep.code, E_OPT_PATH_ENDPOINT_MISMATCH);

    // 6b. CT regression on edge minting (`ct_preserved: true -> false`).
    let bad_ct_cost = PathCost::new(kv_cost_sup.code_bytes, kv_cost_sup.stack_bytes, kv_cost_sup.insn_count, false);
    let err_ct_edge = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:ct_regress",
        kv_node_canon.clone(),
        kv_node_sup.clone(),
        kv_cost_canon,
        bad_ct_cost,
        &verdict_ra_sup,
    )
    .expect_err("CT-regressing edge MUST fail closed");
    assert_eq!(err_ct_edge.code, E_OPT_PATH_CT_REGRESSION);

    // 6c. CT regression on composition (inverting a `false -> true` CT-upgrade edge yields `true -> false`,
    //     so composing `upgrade ; upgrade^-1` MUST fail closed with E_OPT_PATH_CT_REGRESSION!).
    let non_ct_cost = PathCost::new(kv_cost_canon.code_bytes, kv_cost_canon.stack_bytes, kv_cost_canon.insn_count, false);
    let ct_upgrade_edge = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:ct_upgrade",
        kv_node_canon.clone(),
        kv_node_sup.clone(),
        non_ct_cost,
        kv_cost_sup,
        &verdict_ra_sup,
    )
    .expect("CT upgrade false -> true is permitted");
    let ct_upgrade_path = OptPath::from_edge(ct_upgrade_edge);
    let ct_downgrade_inv = ct_upgrade_path.invert();
    let err_ct_compose = ct_upgrade_path
        .compose(&ct_downgrade_inv)
        .expect_err("composing across CT downgrade MUST fail closed");
    assert_eq!(err_ct_compose.code, E_OPT_PATH_CT_REGRESSION);

    // 6d. Cross-spec edge / composition mismatch.
    let err_spec_edge = VerifiedOptEdge::from_self_tv_pass_verdict(
        "cross_spec",
        kv_node_canon.clone(),
        rep_node_ra.clone(),
        kv_cost_canon,
        rep_cost_ra,
        &verdict_ra_lin,
    )
    .expect_err("cross-spec edge MUST fail closed");
    assert_eq!(err_spec_edge.code, E_OPT_PATH_SPEC_MISMATCH);

    let err_spec_compose = path_kv_1a
        .compose(&path_rep_2a)
        .expect_err("cross-spec composition MUST fail closed");
    assert_eq!(err_spec_compose.code, E_OPT_PATH_SPEC_MISMATCH);

    // 6e. RepEquivWitness applied to mismatched repr_tag endpoints.
    let err_repr = VerifiedOptEdge::from_rep_equiv_witness(
        "wrong_repr",
        rep_node_packed_ssa.clone(),
        rep_node_ra.clone(),
        rep_cost_packed_ssa,
        rep_cost_ra,
        &rep_witness,
    )
    .expect_err("mismatched repr_tag MUST fail closed");
    assert_eq!(err_repr.code, E_OPT_PATH_REPR_MISMATCH);

    eprintln!(
        "HOTT_OPT_PATH_GROUPOID_OK: classes={} ingested={} unique_paths={} homotopic_dedup={} rep_winner={} ({}B vs unpacked {}B/{}B)",
        receipt.homotopy_class_count,
        receipt.total_paths_ingested,
        receipt.unique_canonical_paths,
        receipt.homotopic_paths_deduplicated,
        rep_class.winner.dst_repr_tag,
        rep_class.winner.cost.code_bytes,
        path_rep_2a.dst_cost().code_bytes,
        path_rep_2b.dst_cost().code_bytes
    );
}

// ============================================================================
// Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Univalent Commutation Harness
// ============================================================================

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

const ZEN5_REP_COMMUTATION_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    rewind(f);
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
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static uint64_t rd_u64(const uint8_t *p, size_t off) {
    uint64_t v = 0;
    memcpy(&v, p + off, 8);
    return v;
}

static void wr_u64(uint8_t *p, size_t off, uint64_t v) {
    memcpy(p + off, &v, 8);
}

static const uint64_t XOR_MASK = 0xA5A55A5AC3C33C3CULL;

static void rep_to_fun(int kid, const uint8_t src[32], uint8_t dst[32]) {
    memset(dst, 0, 32);
    if (kid == 0) {
        /* AoS [x0,y0,x1,y1] -> SoA [x0,x1,y0,y1] */
        memcpy(dst + 0,  src + 0,  8);
        memcpy(dst + 8,  src + 16, 8);
        memcpy(dst + 16, src + 8,  8);
        memcpy(dst + 24, src + 24, 8);
    } else if (kid == 1) {
        /* Unpacked [lo, hi] -> Packed [lo | (hi << 32), 0] */
        uint64_t lo = rd_u64(src, 0) & 0xFFFFFFFFULL;
        uint64_t hi = rd_u64(src, 8) & 0xFFFFFFFFULL;
        wr_u64(dst, 0, lo | (hi << 32));
    } else {
        /* Plain [a, b] -> XorMasked [a ^ M, b ^ M] */
        wr_u64(dst, 0, rd_u64(src, 0) ^ XOR_MASK);
        wr_u64(dst, 8, rd_u64(src, 8) ^ XOR_MASK);
    }
}

static void rep_inv_fun(int kid, const uint8_t src[32], uint8_t dst[32]) {
    memset(dst, 0, 32);
    if (kid == 0) {
        rep_to_fun(0, src, dst);
    } else if (kid == 1) {
        uint64_t p = rd_u64(src, 0);
        wr_u64(dst, 0, p & 0xFFFFFFFFULL);
        wr_u64(dst, 8, (p >> 32) & 0xFFFFFFFFULL);
    } else {
        rep_to_fun(2, src, dst);
    }
}

static size_t rep_buf_len(int kid) {
    return (kid == 0) ? 32 : 16;
}

int main(int argc, char **argv) {
    /* argv[1..6]: 3 pairs of (src_A.bin, dst_B.bin) for:
       0: AosToSoaPair64
       1: Unpacked2xU32ToPackedU64
       2: PlainToXorMasked64
       argv[7]: refs.bin (deterministic StoreWorld interpreter golden checks) */
    if (argc != 8) {
        fprintf(stderr, "usage: harness a0 b0 a1 b1 a2 b2 refs.bin\n");
        return 2;
    }

    GuardedMem bins[3][2];
    for (int k = 0; k < 3; k++) {
        bins[k][0] = load_guarded_rx(argv[1 + k * 2]);
        bins[k][1] = load_guarded_rx(argv[1 + k * 2 + 1]);
    }

    GuardedMem buf_a = alloc_guarded_rw(4096);
    GuardedMem buf_b = alloc_guarded_rw(4096);

    uint64_t total_calls = 0;
    uint64_t total_mismatches = 0;
    uint64_t total_clobbers = 0;
    uint64_t calls_per_kind[3] = {0, 0, 0};

    /* 1. Verify deterministic interpreter golden vectors first */
    FILE *rf = fopen(argv[7], "rb");
    if (!rf) { perror(argv[7]); return 2; }
    uint32_t num_refs = 0;
    if (fread(&num_refs, 4, 1, rf) != 1) { perror("read num_refs"); return 2; }
    for (uint32_t i = 0; i < num_refs; i++) {
        uint32_t kid = 0;
        uint64_t a1 = 0, a2 = 0, a3 = 0;
        int64_t exp_rc = 0;
        uint8_t in_a[32];
        uint8_t exp_out_a[32];
        if (fread(&kid, 4, 1, rf) != 1 ||
            fread(&a1, 8, 1, rf) != 1 || fread(&a2, 8, 1, rf) != 1 ||
            fread(&a3, 8, 1, rf) != 1 || fread(&exp_rc, 8, 1, rf) != 1 ||
            fread(in_a, 1, 32, rf) != 32 || fread(exp_out_a, 1, 32, rf) != 32) {
            perror("read ref record");
            return 2;
        }
        uint8_t in_b[32];
        rep_to_fun((int)kid, in_a, in_b);

        /* Place buffer right at the END of the 4 KiB page adjacent to PROT_NONE hi-guard! */
        size_t blen = rep_buf_len((int)kid);
        uint8_t *ptr_a = buf_a.data + (4096 - blen);
        uint8_t *ptr_b = buf_b.data + (4096 - blen);
        memset(buf_a.data, 0xCC, 4096);
        memset(buf_b.data, 0xCC, 4096);
        memcpy(ptr_a, in_a, blen);
        memcpy(ptr_b, in_b, blen);

        uint64_t clob_a = 0, clob_b = 0;
        int64_t rc_a = call_abi_checked(bins[kid][0].data, (uint64_t)(uintptr_t)ptr_a, a1, a2, a3, &clob_a);
        int64_t rc_b = call_abi_checked(bins[kid][1].data, (uint64_t)(uintptr_t)ptr_b, a1, a2, a3, &clob_b);
        total_calls += 2;
        calls_per_kind[kid] += 2;
        if (clob_a != 0 || clob_b != 0) total_clobbers++;

        uint8_t out_a[32] = {0};
        uint8_t out_b[32] = {0};
        uint8_t transported_a[32] = {0};
        memcpy(out_a, ptr_a, blen);
        memcpy(out_b, ptr_b, blen);
        rep_inv_fun((int)kid, out_b, transported_a);

        if (rc_a != exp_rc || rc_b != exp_rc ||
            memcmp(out_a, exp_out_a, blen) != 0 ||
            memcmp(transported_a, out_a, blen) != 0) {
            fprintf(stderr, "REF_COMMUTATION_MISMATCH idx=%u kid=%u exp=%lld a=%lld b=%lld\n",
                i, kid, (long long)exp_rc, (long long)rc_a, (long long)rc_b);
            total_mismatches++;
        }
    }
    fclose(rf);

    /* 2. 6,000 live Zen 5 PROT_NONE + poisoned-stack randomized univalent commutation calls
          (1,000 iterations x 2 binaries (exec_A + exec_B) x 3 RepKinds = 6,000 calls;
           2,000 live hardware calls per RepKind!) */
    uint64_t rng = 0xD1B54A32D192ED03ULL;
    for (int iter = 0; iter < 1000; iter++) {
        for (int kid = 0; kid < 3; kid++) {
            uint8_t in_a[32] = {0};
            if (kid == 0) {
                wr_u64(in_a, 0,  xorshift64(&rng));
                wr_u64(in_a, 8,  xorshift64(&rng));
                wr_u64(in_a, 16, xorshift64(&rng));
                wr_u64(in_a, 24, xorshift64(&rng));
            } else if (kid == 1) {
                wr_u64(in_a, 0, xorshift64(&rng) & 0xFFFFFFFFULL);
                wr_u64(in_a, 8, xorshift64(&rng) & 0xFFFFFFFFULL);
            } else {
                wr_u64(in_a, 0, xorshift64(&rng));
                wr_u64(in_a, 8, xorshift64(&rng));
            }
            uint8_t in_b[32] = {0};
            rep_to_fun(kid, in_a, in_b);

            uint64_t a1 = xorshift64(&rng);
            uint64_t a2 = xorshift64(&rng);
            uint64_t a3 = xorshift64(&rng);

            /* Alternate between page start (lo PROT_NONE guard) and page end (hi PROT_NONE guard) */
            size_t blen = rep_buf_len(kid);
            size_t offset = ((iter & 1) == 0) ? 0 : (4096 - blen);
            uint8_t *ptr_a = buf_a.data + offset;
            uint8_t *ptr_b = buf_b.data + offset;
            memset(buf_a.data, 0xCC, 4096);
            memset(buf_b.data, 0xCC, 4096);
            memcpy(ptr_a, in_a, blen);
            memcpy(ptr_b, in_b, blen);

            uint64_t clob_a = 0, clob_b = 0;
            int64_t rc_a = call_abi_checked(bins[kid][0].data, (uint64_t)(uintptr_t)ptr_a, a1, a2, a3, &clob_a);
            int64_t rc_b = call_abi_checked(bins[kid][1].data, (uint64_t)(uintptr_t)ptr_b, a1, a2, a3, &clob_b);
            total_calls += 2;
            calls_per_kind[kid] += 2;
            if (clob_a != 0 || clob_b != 0) total_clobbers++;

            uint8_t out_a[32] = {0};
            uint8_t out_b[32] = {0};
            uint8_t transported_a[32] = {0};
            memcpy(out_a, ptr_a, blen);
            memcpy(out_b, ptr_b, blen);
            rep_inv_fun(kid, out_b, transported_a);

            if (rc_a != rc_b || memcmp(transported_a, out_a, blen) != 0) {
                fprintf(stderr, "FUZZ_COMMUTATION_MISMATCH kid=%d iter=%d a=%lld b=%lld\n",
                    kid, iter, (long long)rc_a, (long long)rc_b);
                total_mismatches++;
            }
        }
    }

    printf("ZEN5_REP_COMMUTATION_SUMMARY %llu %llu %llu %llu %llu %llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)total_mismatches,
        (unsigned long long)total_clobbers,
        (unsigned long long)calls_per_kind[0],
        (unsigned long long)calls_per_kind[1],
        (unsigned long long)calls_per_kind[2]);
    return (total_mismatches == 0 && total_clobbers == 0) ? 0 : 1;
}
"#;

#[test]
fn rep_transport_rsi_live_zen5_prot_none_univalent_commutation_5000_calls() {
    // 1. Fail-closed negative controls: lossy / asymmetric mutants MUST fail with E_REP_EQUIV_NOT_BIJECTIVE!
    for bad in [
        RepTransformCandidate::MutantLossyTruncateHi16,
        RepTransformCandidate::MutantAosDropLaneY1,
        RepTransformCandidate::MutantXorMaskMismatch,
    ] {
        let err = RepEquivWitness::verify_candidate(bad, 1_024, 0x1337_BEEF)
            .expect_err(&format!("lossy mutant `{}` MUST fail bijectivity", bad.as_str()));
        assert_eq!(err.code, E_REP_EQUIV_NOT_BIJECTIVE);
    }

    let err_small = RepEquivWitness::verify_bijection(RepKind::AosToSoaPair64, 512, 0x1234)
        .expect_err("vector_count < 1024 must fail closed");
    assert_eq!(err_small.code, E_REP_EQUIV_INSUFFICIENT_VECTORS);

    // 2. Compile & verify all 3 sound RepKind pairs via real noble-lower backends!
    let (receipt, compiled_pairs) =
        run_all_rep_transport_rsi_pairs(2_048, 128, 0x517C_C1B7_2722_0A95)
            .expect("all 3 RepKind pairs must compile and pass SSA univalent commutation");

    receipt
        .verify_receipt_blake3()
        .expect("RepTransportRsiReceipt digest must verify");
    assert_eq!(receipt.schema, REP_TRANSPORT_RSI_SCHEMA);
    assert_eq!(receipt.trust_role, REP_TRANSPORT_RSI_TRUST_ROLE);
    assert!(!receipt.execution_admitted);
    assert_eq!(receipt.pairs.len(), 3);
    assert!(receipt.total_bijectivity_vectors_checked >= 6_144);
    assert!(
        receipt.total_code_bytes_saved > 0,
        "expected strict positive code-size savings across all 3 RepKinds, got {}",
        receipt.total_code_bytes_saved
    );
    assert!(
        receipt.total_insn_count_saved > 0,
        "expected strict positive instruction-count savings across all 3 RepKinds, got {}",
        receipt.total_insn_count_saved
    );

    let receipt_json = serde_json::to_string_pretty(&receipt).expect("serialize rep receipt");
    assert!(
        !receipt_json.contains("independent_kernel_verified"),
        "untrusted rep-transport receipt must NEVER claim independent kernel verification"
    );

    for pair in &receipt.pairs {
        eprintln!(
            "  rep={:<28} base={}B/{}i -> opt={}B/{}i (saved={:+}B/{:+}i) stack={}B->{}B",
            pair.rep_kind.as_str(),
            pair.baseline_code_bytes,
            pair.baseline_insn_count,
            pair.transformed_code_bytes,
            pair.transformed_insn_count,
            pair.code_bytes_saved,
            pair.insn_count_saved,
            pair.baseline_stack_bytes,
            pair.transformed_stack_bytes
        );
    }

    // 3. Build deterministic interpreter golden vectors for all 3 RepKinds
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut refs_bin = Vec::new();
    let mut ref_records: Vec<(u32, u64, u64, u64, i64, [u8; 32], [u8; 32])> = Vec::new();
    const BUF_BASE: u64 = 0x10_0000;

    let sample_inputs: &[(u32, RepKind, [u64; 4], u64, u64, u64)] = &[
        (
            0,
            RepKind::AosToSoaPair64,
            [0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0001],
            0x0102_0304_0506_0708,
            0xF0E0_D0C0_B0A0_9080,
            0x1357_9BDF_2468_ACE0,
        ),
        (
            1,
            RepKind::Unpacked2xU32ToPackedU64,
            [0x0000_0000_DEAD_BEEF, 0x0000_0000_CAFE_BABE, 0, 0],
            0x1234_5678_9ABC_DEF0,
            0xFFFF_00FF_00FF_FFFF,
            0xA5A5_5A5A_1122_3344,
        ),
        (
            2,
            RepKind::PlainToXorMasked64,
            [0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 0, 0],
            0x0F0F_F0F0_3333_CCCC,
            0x5555_AAAA_1234_5678,
            0x9988_7766_5544_3322,
        ),
    ];

    for &(kid, kind, words, a1, a2, a3) in sample_inputs {
        let mut in_a = [0u8; 32];
        for (i, w) in words.iter().enumerate() {
            in_a[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
        }
        let prog_a = parse_store_world_ssa(kind.source_nssa(), &reg).expect("parse golden A");
        let blen = kind.buf_len_bytes();
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        for (i, &b) in in_a.iter().take(blen).enumerate() {
            mem.insert(BUF_BASE + i as u64, b);
        }
        let rc = eval_store_world_ssa(&prog_a, [BUF_BASE, a1, a2, a3], &mut mem)
            .expect("eval golden A") as i64;
        let mut out_a = [0u8; 32];
        for (i, slot) in out_a.iter_mut().take(blen).enumerate() {
            *slot = mem.get(&(BUF_BASE + i as u64)).copied().unwrap_or(0);
        }
        ref_records.push((kid, a1, a2, a3, rc, in_a, out_a));
    }

    refs_bin.extend_from_slice(&(ref_records.len() as u32).to_le_bytes());
    for (kid, a1, a2, a3, exp_rc, in_a, exp_out_a) in ref_records {
        refs_bin.extend_from_slice(&kid.to_le_bytes());
        refs_bin.extend_from_slice(&a1.to_le_bytes());
        refs_bin.extend_from_slice(&a2.to_le_bytes());
        refs_bin.extend_from_slice(&a3.to_le_bytes());
        refs_bin.extend_from_slice(&exp_rc.to_le_bytes());
        refs_bin.extend_from_slice(&in_a);
        refs_bin.extend_from_slice(&exp_out_a);
    }

    // 4. Write binaries + C/ASM PROT_NONE harness and execute LIVE on AMD Zen 5!
    let work_dir = artifact_work_dir("zen5-rep-commutation");
    let mut bin_args: Vec<PathBuf> = Vec::with_capacity(6);
    for compiled in &compiled_pairs {
        let name = compiled.summary.rep_kind.as_str();
        let a_path = work_dir.join(format!("{name}.src_a.bin"));
        let b_path = work_dir.join(format!("{name}.dst_b.bin"));
        std::fs::write(&a_path, &compiled.baseline_text_bytes).expect("write src_a bin");
        std::fs::write(&b_path, &compiled.transformed_text_bytes).expect("write dst_b bin");
        bin_args.push(a_path);
        bin_args.push(b_path);
    }

    let refs_path = work_dir.join("refs.bin");
    let tramp_path = work_dir.join("tramp.S");
    let c_path = work_dir.join("harness.c");
    let exe_path = work_dir.join("zen5_hott_rep_commutation");
    std::fs::write(&refs_path, &refs_bin).expect("write refs.bin");
    std::fs::write(&tramp_path, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    std::fs::write(&c_path, ZEN5_REP_COMMUTATION_HARNESS_C).expect("write harness.c");

    let clang = find_clang_binary();
    let cc = Command::new(&clang)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&tramp_path)
        .output()
        .expect("invoke clang for Zen 5 PROT_NONE univalent commutation harness");
    assert!(
        cc.status.success(),
        "clang build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );

    let mut run_cmd = Command::new(&exe_path);
    for p in &bin_args {
        run_cmd.arg(p);
    }
    run_cmd.arg(&refs_path);
    let out = run_cmd
        .output()
        .expect("execute Zen 5 PROT_NONE univalent commutation harness");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Zen 5 PROT_NONE univalent commutation harness failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let summary_line = stdout
        .lines()
        .find(|l| l.starts_with("ZEN5_REP_COMMUTATION_SUMMARY "))
        .unwrap_or_else(|| panic!("missing ZEN5_REP_COMMUTATION_SUMMARY in stdout:\n{stdout}"));
    let parts: Vec<&str> = summary_line.split_whitespace().collect();
    assert_eq!(parts.len(), 7);
    let calls: u64 = parts[1].parse().expect("parse calls");
    let mismatches: u64 = parts[2].parse().expect("parse mismatches");
    let clobbers: u64 = parts[3].parse().expect("parse clobbers");
    let c0: u64 = parts[4].parse().expect("parse c0");
    let c1: u64 = parts[5].parse().expect("parse c1");
    let c2: u64 = parts[6].parse().expect("parse c2");

    assert!(calls >= 6_000, "expected >= 6,000 guarded calls, got {calls}");
    assert!(c0 >= 2_000 && c1 >= 2_000 && c2 >= 2_000);
    assert_eq!(mismatches, 0, "expected 0 univalent commutation mismatches");
    assert_eq!(clobbers, 0, "expected 0 callee-saved/RSP clobbers");

    eprintln!(
        "HOTT_REP_TRANSPORT_ZEN5_OK: calls={calls} (aos_soa={c0}, unpacked_packed={c1}, plain_xormask={c2}) mismatches={mismatches} clobbers={clobbers} total_saved={}B/{}i (PROT_NONE lo+hi guards + 0xA5A5A5A5DEADBEEF poisoned stack)",
        receipt.total_code_bytes_saved,
        receipt.total_insn_count_saved
    );
}
