#![forbid(unsafe_code)]
//! Comprehensive E2E tests for `noble_store_core::ucm_propagate`:
//! - Direct & transitive multi-hop propagation (`leaf -> mid -> top`)
//! - Honest unverified `EquivEdgeAdvisoryUnverified` provenance (never claims zero-reproof cutoff,
//!   always clears stale concrete `.npkg` v3 blobs)
//! - Rejection of fake `SameSpecAndSignature` cutoff, mismatched `signature_digest`, non-zero
//!   `dep_cut_mask`, and ambiguous aliases
//! - Pre-rewrite and post-rewrite cycle rejection (`E_UCM_PROPAGATE_CYCLE`), depth-limit rejection,
//!   diamond-graph multi-callee rewriting, alpha-patch pruning, and no-op generation stability
//! - Single-read Pareto multi-ISA resolution (`x86_64_baseline`, `x86_64_avx512`, `aarch64`,
//!   `wasm32`), stack/step/CT budget filtering, and `require_proof_admitted` refusal.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::{
    insert_pareto_candidate, insert_pareto_candidate_unadmitted, lookup_equiv_edge,
    AdmittedParetoCandidate, ParetoAdmissionTier, ParetoCandidate, ParetoCandidateMetrics,
};
use noble_store_core::storage_port::{InMemorySlotStorage, SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    add_term, put_snapshot, update_term, NamespaceSnapshot, TermBinding, UcmPath,
    E_UCM_CLOSURE_BLOB_MISSING,
};
use noble_store_core::ucm_propagate::{
    normalize_pareto_isa_tag, propagate_explicit_rewrite, propagate_explicit_rewrite_with_hook,
    propagate_patch_in_snapshot, register_ucm_equiv_edge, resolve_ucm_term_pareto, CutoffReason,
    DagRewriteResult, ParetoResolveBudget, E_UCM_EQUIV_INVALID, E_UCM_INVALID_ISA,
    E_UCM_NO_SPEC_ID, E_UCM_PARETO_UNADMITTED, E_UCM_PROPAGATE_CYCLE,
    E_UCM_PROPAGATE_DEPTH_EXCEEDED, E_UCM_PROPAGATE_INVALID, MAX_PROPAGATE_DEPTH,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::store_linked::StoreCasNode;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

fn d(label: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(label.as_bytes())
}

fn binding(
    tag: &str,
    sig: &str,
    spec_id: Option<Blake3Hex32>,
    npkg_v3_blob: Option<Blake3Hex32>,
    mut callees: Vec<Blake3Hex32>,
) -> TermBinding {
    callees.sort();
    callees.dedup();
    TermBinding {
        dag_blob: d(&format!("blob:{tag}")),
        dag_root: d(&format!("root:{tag}")),
        signature_digest: d(&format!("sig:{sig}")),
        spec_id,
        npkg_v3_blob,
        callee_roots: callees,
        doc_summary: format!("term {tag}"),
    }
}

fn p(raw: &str) -> UcmPath {
    UcmPath::parse(raw).expect("valid UcmPath")
}

#[test]
fn propagate_multihop_non_equiv_clears_stale_npkg_and_orders_topologically() {
    let mut storage = InMemorySlotStorage::new();
    let leaf_v1 = binding("leaf_v1", "s1", Some(d("spec_v1")), Some(d("npkg_leaf")), vec![]);
    let mid = binding(
        "mid",
        "s_mid",
        Some(d("spec_mid")),
        Some(d("npkg_mid")),
        vec![leaf_v1.dag_root.clone()],
    );
    let top = binding(
        "top",
        "s_top",
        Some(d("spec_top")),
        Some(d("npkg_top")),
        vec![mid.dag_root.clone()],
    );
    let unrelated = binding(
        "unrelated",
        "s_u",
        Some(d("spec_u")),
        Some(d("npkg_u")),
        vec![],
    );

    let snap0 = NamespaceSnapshot::empty();
    let snap1 = add_term(&snap0, &p("math.leaf"), leaf_v1.clone()).expect("add leaf");
    let snap2 = add_term(&snap1, &p("math.mid"), mid.clone()).expect("add mid");
    let snap3 = add_term(&snap2, &p("math.top"), top.clone()).expect("add top");
    let snap4 = add_term(&snap3, &p("math.unrelated"), unrelated.clone()).expect("add unrelated");
    let _ = put_snapshot(&mut storage, &snap4).expect("store snap4");

    let leaf_v2 = binding("leaf_v2", "s1", Some(d("spec_v2")), None, vec![]);
    let (snap5, _patch) = update_term(&snap4, &p("math.leaf"), leaf_v2.clone()).expect("update leaf");

    let outcome = propagate_patch_in_snapshot(&storage, &snap5, None).expect("propagate");
    assert!(!outcome.execution_admitted());
    assert!(!outcome.zero_reproof_cutoff());
    assert_eq!(outcome.patches_consumed(), 1);
    assert!(outcome.cutoff_terms().is_empty());
    assert_eq!(
        outcome.reproof_required_terms(),
        &["math.mid".to_string(), "math.top".to_string()]
    );
    assert_eq!(outcome.unaffected_terms(), 2);

    let recs = outcome.rewritten_terms();
    assert_eq!(recs.len(), 2);
    assert_eq!(recs[0].path, "math.mid");
    assert_eq!(recs[0].depth, 1);
    assert!(recs[0].reproof_required);
    assert!(recs[0].cleared_stale_npkg);
    assert_eq!(recs[0].cutoff_reason, CutoffReason::NoneReproofRequired);

    assert_eq!(recs[1].path, "math.top");
    assert_eq!(recs[1].depth, 2);
    assert!(recs[1].reproof_required);
    assert!(recs[1].cleared_stale_npkg);
    assert_eq!(recs[1].cutoff_reason, CutoffReason::NoneReproofRequired);

    let next = outcome.new_snapshot();
    assert_eq!(next.generation, snap5.generation + 1);
    assert_eq!(
        next.parent_snapshot,
        Some(snap5.snapshot_digest().expect("digest"))
    );
    assert!(next.patches.is_empty());
    assert_eq!(next.terms["math.mid"].callee_roots, vec![leaf_v2.dag_root]);
    assert_eq!(next.terms["math.mid"].npkg_v3_blob, None);
    assert_eq!(next.terms["math.top"].npkg_v3_blob, None);
    assert_eq!(next.terms["math.unrelated"].npkg_v3_blob, Some(d("npkg_u")));
}

#[test]
fn propagate_equiv_edge_is_honest_advisory_and_always_clears_stale_npkg() {
    let mut storage = InMemorySlotStorage::new();
    let leaf_v1 = binding("leaf_eq_1", "sig_a", None, None, vec![]);
    let leaf_v2 = binding("leaf_eq_2", "sig_a", None, None, vec![]);
    let mid = binding(
        "mid_eq",
        "sig_m",
        None,
        Some(d("npkg_mid_valid")),
        vec![leaf_v1.dag_root.clone()],
    );
    let top = binding(
        "top_eq",
        "sig_t",
        None,
        Some(d("npkg_top_valid")),
        vec![mid.dag_root.clone()],
    );

    // Adversarial 1-byte garbage blob stored in CAS: MUST NEVER produce zero_reproof_cutoff=true
    // or preserve stale concrete .npkg v3 blobs!
    let garbage_blob = b"x";
    let proof_digest = Blake3Hex32::of_bytes(garbage_blob);
    storage
        .put_blob_verified(&proof_digest, garbage_blob)
        .expect("store garbage blob");

    let receipt = register_ucm_equiv_edge(
        &mut storage,
        None,
        &leaf_v1.dag_root,
        &leaf_v2.dag_root,
        &proof_digest,
        0,
    )
    .expect("register equiv edge");
    let equiv_root = receipt.new_equiv_root().clone();
    assert!(
        lookup_equiv_edge(&storage, Some(&equiv_root), &leaf_v2.dag_root, &leaf_v1.dag_root)
            .expect("symmetric lookup")
            .is_some()
    );

    let snap0 = NamespaceSnapshot::empty();
    let snap1 = add_term(&snap0, &p("math.leaf"), leaf_v1.clone()).expect("add leaf");
    let snap2 = add_term(&snap1, &p("math.mid"), mid.clone()).expect("add mid");
    let snap3 = add_term(&snap2, &p("math.top"), top.clone()).expect("add top");
    let _ = put_snapshot(&mut storage, &snap3).expect("persist parent snap3");
    let (snap4, _) = update_term(&snap3, &p("math.leaf"), leaf_v2.clone()).expect("update leaf");

    let outcome =
        propagate_patch_in_snapshot(&storage, &snap4, Some(&equiv_root)).expect("propagate");
    assert!(!outcome.execution_admitted());
    assert!(!outcome.zero_reproof_cutoff());
    assert!(!outcome.no_op());
    assert!(outcome.cutoff_terms().is_empty());
    assert_eq!(outcome.equiv_edge_matched(), Some(&proof_digest));
    assert_eq!(outcome.equiv_edge_status(), "unverified_cas_blob_ref");
    assert_eq!(
        outcome.reproof_required_terms(),
        &["math.mid".to_string(), "math.top".to_string()]
    );
    assert_eq!(outcome.unaffected_terms(), 1);

    assert_eq!(outcome.rewritten_terms().len(), 2);
    let mid_rec = &outcome.rewritten_terms()[0];
    assert_eq!(mid_rec.path, "math.mid");
    assert!(mid_rec.reproof_required);
    assert!(mid_rec.cleared_stale_npkg);
    assert!(!mid_rec.cutoff_reason.is_zero_reproof());
    assert_eq!(
        mid_rec.cutoff_reason,
        CutoffReason::EquivEdgeAdvisoryUnverified {
            proof_blob: proof_digest.clone(),
            dep_cut_mask: 0,
        }
    );

    let top_rec = &outcome.rewritten_terms()[1];
    assert_eq!(top_rec.path, "math.top");
    assert!(top_rec.reproof_required);
    assert!(top_rec.cleared_stale_npkg);
    assert_eq!(top_rec.cutoff_reason, CutoffReason::NoneReproofRequired);

    let next = outcome.new_snapshot();
    assert_eq!(next.terms["math.mid"].callee_roots, vec![leaf_v2.dag_root]);
    assert_eq!(next.terms["math.mid"].npkg_v3_blob, None);
    assert_eq!(next.terms["math.top"].npkg_v3_blob, None);
}

#[test]
fn propagate_rejects_same_spec_id_bypass_sig_mismatch_nonzero_dep_cut_and_ambiguous_aliases() {
    let mut storage = InMemorySlotStorage::new();
    let shared_spec = d("shared_spec_add");
    let leaf_v1 = binding(
        "spec_leaf_v1",
        "sig_add_i64_i64",
        Some(shared_spec.clone()),
        None,
        vec![],
    );
    let mid = binding(
        "spec_mid",
        "sig_mid",
        Some(d("spec_mid")),
        Some(d("npkg_mid_keep")),
        vec![leaf_v1.dag_root.clone()],
    );
    let top = binding(
        "spec_top",
        "sig_top",
        Some(d("spec_top")),
        Some(d("npkg_top_keep")),
        vec![mid.dag_root.clone()],
    );

    let snap0 = NamespaceSnapshot::empty();
    let snap1 = add_term(&snap0, &p("math.leaf"), leaf_v1.clone()).expect("add leaf");
    let snap2 = add_term(&snap1, &p("math.mid"), mid).expect("add mid");
    let snap3 = add_term(&snap2, &p("math.top"), top).expect("add top");
    let _ = put_snapshot(&mut storage, &snap3).expect("persist parent snap3");

    // 1. P0-1: Same unverified spec_id + same signature_digest MUST STILL invalidate and clear npkg!
    let leaf_v2 = binding(
        "spec_leaf_v2_broken",
        "sig_add_i64_i64",
        Some(shared_spec.clone()),
        None,
        vec![],
    );
    let (snap4, _) = update_term(&snap3, &p("math.leaf"), leaf_v2.clone()).expect("update leaf");
    let outcome = propagate_patch_in_snapshot(&storage, &snap4, None).expect("propagate same spec");
    assert!(!outcome.zero_reproof_cutoff());
    assert!(outcome.cutoff_terms().is_empty());
    assert_eq!(outcome.equiv_edge_matched(), None);
    assert_eq!(
        outcome.reproof_required_terms(),
        &["math.mid".to_string(), "math.top".to_string()]
    );
    assert_eq!(
        outcome.rewritten_terms()[0].cutoff_reason,
        CutoffReason::NoneReproofRequired
    );
    assert_eq!(outcome.new_snapshot().terms["math.mid"].npkg_v3_blob, None);
    assert_eq!(outcome.new_snapshot().terms["math.top"].npkg_v3_blob, None);

    // 2. P1-1a: EquivEdge with non-zero dep_cut_mask fails closed (does not match advisory).
    let proof_bytes = b"equiv-proof-dep-cut";
    let proof_digest = Blake3Hex32::of_bytes(proof_bytes);
    storage
        .put_blob_verified(&proof_digest, proof_bytes)
        .expect("store proof");
    let nonzero_mask_root = register_ucm_equiv_edge(
        &mut storage,
        None,
        &leaf_v1.dag_root,
        &leaf_v2.dag_root,
        &proof_digest,
        0b101,
    )
    .expect("register nonzero dep_cut_mask edge")
    .new_equiv_root()
    .clone();
    let outcome_dep_cut = propagate_patch_in_snapshot(&storage, &snap4, Some(&nonzero_mask_root))
        .expect("propagate nonzero dep_cut_mask");
    assert_eq!(outcome_dep_cut.equiv_edge_matched(), None);
    assert_eq!(
        outcome_dep_cut.rewritten_terms()[0].cutoff_reason,
        CutoffReason::NoneReproofRequired
    );

    // 3. P1-1b: EquivEdge with mismatched signature_digest fails closed (does not match advisory).
    let leaf_v3_bad_sig = binding(
        "spec_leaf_v3_bad_sig",
        "sig_different_arity",
        Some(shared_spec),
        None,
        vec![],
    );
    let bad_sig_equiv = register_ucm_equiv_edge(
        &mut storage,
        None,
        &leaf_v1.dag_root,
        &leaf_v3_bad_sig.dag_root,
        &proof_digest,
        0,
    )
    .expect("register bad sig equiv")
    .new_equiv_root()
    .clone();
    let (snap_bad_sig, _) =
        update_term(&snap3, &p("math.leaf"), leaf_v3_bad_sig).expect("update bad sig");
    let outcome_bad_sig = propagate_patch_in_snapshot(&storage, &snap_bad_sig, Some(&bad_sig_equiv))
        .expect("propagate bad sig");
    assert_eq!(outcome_bad_sig.equiv_edge_matched(), None);
    assert_eq!(
        outcome_bad_sig.rewritten_terms()[0].cutoff_reason,
        CutoffReason::NoneReproofRequired
    );

    // 4. P1-1c: Ambiguous aliases sharing dag_root with conflicting spec_id fail closed.
    let mut leaf_v2_conflict = leaf_v2.clone();
    leaf_v2_conflict.spec_id = Some(d("conflicting_spec"));
    let snap4_ambig = add_term(&snap4, &p("math.leaf_alias"), leaf_v2_conflict).expect("add alias");
    let clean_equiv = register_ucm_equiv_edge(
        &mut storage,
        None,
        &leaf_v1.dag_root,
        &leaf_v2.dag_root,
        &proof_digest,
        0,
    )
    .expect("register clean equiv")
    .new_equiv_root()
    .clone();
    let outcome_ambig = propagate_patch_in_snapshot(&storage, &snap4_ambig, Some(&clean_equiv))
        .expect("propagate ambiguous aliases");
    assert_eq!(outcome_ambig.equiv_edge_matched(), None);
    assert_eq!(
        outcome_ambig.rewritten_terms()[0].cutoff_reason,
        CutoffReason::NoneReproofRequired
    );
}

#[test]
fn propagate_with_nfd1_hook_cascades_rewritten_roots_and_rewrites_diamond_in_one_pass() {
    let mut storage = InMemorySlotStorage::new();
    let leaf_v1 = binding("hook_leaf_v1", "s1", None, None, vec![]);
    let leaf_v2 = binding("hook_leaf_v2", "s1", None, None, vec![]);
    let mid_b = binding("hook_mid_b_v1", "sm", None, None, vec![leaf_v1.dag_root.clone()]);
    let mid_c = binding("hook_mid_c_v1", "sm", None, None, vec![leaf_v1.dag_root.clone()]);
    let top = binding(
        "hook_top_v1",
        "st",
        None,
        Some(d("npkg_top_diamond")),
        vec![mid_b.dag_root.clone(), mid_c.dag_root.clone()],
    );

    let snap0 = NamespaceSnapshot::empty();
    let snap1 = add_term(&snap0, &p("k.leaf"), leaf_v1.clone()).expect("add leaf");
    let snap2 = add_term(&snap1, &p("k.mid_b"), mid_b.clone()).expect("add mid_b");
    let snap3 = add_term(&snap2, &p("k.mid_c"), mid_c.clone()).expect("add mid_c");
    let snap4 = add_term(&snap3, &p("k.top"), top.clone()).expect("add top");

    let mid_b_v2_root = d("root:hook_mid_b_v2");
    let mid_b_v2_blob = d("blob:hook_mid_b_v2");
    let mid_c_v2_root = d("root:hook_mid_c_v2");
    let mid_c_v2_blob = d("blob:hook_mid_c_v2");
    let top_v2_root = d("root:hook_top_v2");
    let top_v2_blob = d("blob:hook_top_v2");

    let mut top_seen_pairs: Vec<(Blake3Hex32, Blake3Hex32)> = Vec::new();
    let mut top_seen_map_len = 0usize;

    let outcome = propagate_explicit_rewrite_with_hook(
        &mut storage,
        &snap4,
        None,
        &leaf_v1.dag_root,
        &leaf_v2.dag_root,
        |_st, path, _binding, matched_pairs, all_rewrites| match path {
            "k.mid_b" => Ok(Some(DagRewriteResult {
                new_dag_blob: mid_b_v2_blob.clone(),
                new_dag_root: mid_b_v2_root.clone(),
            })),
            "k.mid_c" => Ok(Some(DagRewriteResult {
                new_dag_blob: mid_c_v2_blob.clone(),
                new_dag_root: mid_c_v2_root.clone(),
            })),
            "k.top" => {
                top_seen_pairs = matched_pairs.to_vec();
                top_seen_map_len = all_rewrites.len();
                Ok(Some(DagRewriteResult {
                    new_dag_blob: top_v2_blob.clone(),
                    new_dag_root: top_v2_root.clone(),
                }))
            }
            _ => Ok(None),
        },
    )
    .expect("propagate diamond with hook");

    assert_eq!(outcome.rewritten_terms().len(), 3);
    let top_rec = outcome
        .rewritten_terms()
        .iter()
        .find(|r| r.path == "k.top")
        .expect("k.top record");
    assert!(top_rec.nfd1_rewritten);
    assert!(top_rec.cleared_stale_npkg);
    assert_eq!(top_rec.new_dag_root, top_v2_root);
    assert_eq!(top_seen_pairs.len(), 2, "diamond hook must receive BOTH mid_b and mid_c pairs");
    assert!(top_seen_map_len >= 3, "full rewrite map must include leaf, mid_b, mid_c");
    assert!(top_seen_pairs.contains(&(mid_b.dag_root, mid_b_v2_root.clone())));
    assert!(top_seen_pairs.contains(&(mid_c.dag_root, mid_c_v2_root.clone())));
    assert_eq!(top_rec.rewritten_callees.len(), 2);

    let mut expected_top_callees = vec![mid_b_v2_root, mid_c_v2_root];
    expected_top_callees.sort();
    assert_eq!(
        outcome.new_snapshot().terms["k.top"].callee_roots,
        expected_top_callees
    );
}

#[test]
fn propagate_prunes_alpha_patches_and_keeps_noop_generation_stable() {
    let storage = InMemorySlotStorage::new();
    let leaf_v1 = binding("prune_leaf_v1", "s1", None, None, vec![]);
    let leaf_v2 = binding("prune_leaf_v2", "s1", None, None, vec![]);
    let mid = binding("prune_mid", "sm", None, None, vec![leaf_v1.dag_root.clone()]);

    let snap0 = NamespaceSnapshot::empty();
    let snap1 = add_term(&snap0, &p("p.leaf"), leaf_v1.clone()).expect("add leaf");
    let snap2 = add_term(&snap1, &p("p.mid"), mid).expect("add mid");

    // P3-2: Explicit rewrite touching 0 callers and 0 matching patches -> no_op, no gen bump!
    let noop = propagate_explicit_rewrite(
        &storage,
        &snap2,
        None,
        &d("unreferenced_old"),
        &d("unreferenced_new"),
    )
    .expect("no-op propagate succeeds without mutating");
    assert!(noop.no_op());
    assert!(!noop.zero_reproof_cutoff());
    assert_eq!(noop.patches_consumed(), 0);
    assert_eq!(noop.alpha_patches_pruned(), 0);
    assert_eq!(noop.new_snapshot().generation, snap2.generation);
    assert_eq!(noop.new_snapshot(), &snap2);

    // P3-1: Alpha-equivalent updates accumulate alpha patches, then propagate prunes them!
    let (snap3, p_alpha1) = update_term(&snap2, &p("p.leaf"), leaf_v1.clone()).expect("alpha 1");
    assert!(p_alpha1.alpha_equivalent);
    let (snap4, p_alpha2) = update_term(&snap3, &p("p.leaf"), leaf_v1).expect("alpha 2");
    assert!(p_alpha2.alpha_equivalent);
    let (snap5, p_real) = update_term(&snap4, &p("p.leaf"), leaf_v2).expect("real update");
    assert!(!p_real.alpha_equivalent);
    assert_eq!(snap5.patches.len(), 3);

    let outcome = propagate_patch_in_snapshot(&storage, &snap5, None).expect("propagate + prune");
    assert!(!outcome.no_op());
    assert_eq!(outcome.patches_consumed(), 1);
    assert_eq!(outcome.alpha_patches_pruned(), 2);
    assert!(outcome.new_snapshot().patches.is_empty());
    assert_eq!(outcome.new_snapshot().generation, snap5.generation + 1);
}

#[test]
fn propagate_rejects_cycles_depth_overflow_noop_and_invalid_equiv_edges() {
    let mut storage = InMemorySlotStorage::new();
    let old_r = d("old_r");
    let new_r = d("new_r");

    // 1. No-op rewrite rejected.
    let err = propagate_explicit_rewrite(&storage, &NamespaceSnapshot::empty(), None, &old_r, &old_r)
        .expect_err("no-op must fail");
    assert!(err.to_string().contains(E_UCM_PROPAGATE_INVALID), "got: {err}");

    // 2. Empty patch log rejected.
    let err = propagate_patch_in_snapshot(&storage, &NamespaceSnapshot::empty(), None)
        .expect_err("empty patch log must fail");
    assert!(err.to_string().contains(E_UCM_PROPAGATE_INVALID), "got: {err}");

    // 3. 2-node dependency cycle among callers rejected fail-closed (`E_UCM_PROPAGATE_CYCLE`).
    let a_root = d("root:cyc_a");
    let b_root = d("root:cyc_b");
    let a = binding("cyc_a", "s", None, None, vec![old_r.clone(), b_root.clone()]);
    let b = binding("cyc_b", "s", None, None, vec![a_root.clone()]);
    let snap_cyc = add_term(
        &add_term(&NamespaceSnapshot::empty(), &p("cyc.a"), a).expect("add a"),
        &p("cyc.b"),
        b,
    )
    .expect("add b");
    let cyc_err = propagate_explicit_rewrite(&storage, &snap_cyc, None, &old_r, &new_r)
        .expect_err("cycle must fail");
    assert!(
        cyc_err.to_string().contains(E_UCM_PROPAGATE_CYCLE),
        "expected {E_UCM_PROPAGATE_CYCLE}, got: {cyc_err}"
    );

    // 4. Self-loop rejected fail-closed (`E_UCM_PROPAGATE_CYCLE`).
    let self_root = d("root:self_loop");
    let self_b = binding(
        "self_loop",
        "s",
        None,
        None,
        vec![old_r.clone(), self_root],
    );
    let snap_self = add_term(&NamespaceSnapshot::empty(), &p("cyc.self"), self_b).expect("add self");
    let self_err = propagate_explicit_rewrite(&storage, &snap_self, None, &old_r, &new_r)
        .expect_err("self-loop must fail");
    assert!(
        self_err.to_string().contains(E_UCM_PROPAGATE_CYCLE),
        "expected {E_UCM_PROPAGATE_CYCLE}, got: {self_err}"
    );

    // 5. Chain exceeding MAX_PROPAGATE_DEPTH rejected (`E_UCM_PROPAGATE_DEPTH_EXCEEDED`).
    let mut deep_snap = NamespaceSnapshot::empty();
    let mut prev_root = old_r.clone();
    for idx in 0..=(MAX_PROPAGATE_DEPTH + 1) {
        let b_item = binding(&format!("deep_{idx}"), "s", None, None, vec![prev_root]);
        prev_root = b_item.dag_root.clone();
        deep_snap = add_term(&deep_snap, &p(&format!("deep.n{idx}")), b_item).expect("add deep");
    }
    let deep_err = propagate_explicit_rewrite(&storage, &deep_snap, None, &old_r, &new_r)
        .expect_err("deep chain must fail");
    assert!(
        deep_err.to_string().contains(E_UCM_PROPAGATE_DEPTH_EXCEEDED),
        "expected {E_UCM_PROPAGATE_DEPTH_EXCEEDED}, got: {deep_err}"
    );

    // 6. P1-2: Post-rewrite self-cycle (caller has dag_root = R2, callee = [R1], rewrite R1 -> R2).
    let r1 = d("post_r1");
    let caller_r2 = binding("post_caller_r2", "s", None, None, vec![r1.clone()]);
    let r2 = caller_r2.dag_root.clone();
    let snap_post_self = add_term(&NamespaceSnapshot::empty(), &p("post.self"), caller_r2)
        .expect("add post_self");
    let post_self_err = propagate_explicit_rewrite(&storage, &snap_post_self, None, &r1, &r2)
        .expect_err("post-rewrite self-cycle must fail");
    assert!(
        post_self_err.to_string().contains(E_UCM_PROPAGATE_CYCLE),
        "expected {E_UCM_PROPAGATE_CYCLE}, got: {post_self_err}"
    );

    // 7. P1-2: Post-rewrite 2-node cycle (mid -> [R1], top(T) -> [mid], rewrite R1 -> T).
    let post_mid = binding("post_mid", "s", None, None, vec![r1.clone()]);
    let post_top = binding(
        "post_top",
        "s",
        None,
        None,
        vec![post_mid.dag_root.clone()],
    );
    let top_root = post_top.dag_root.clone();
    let snap_post_2 = add_term(
        &add_term(&NamespaceSnapshot::empty(), &p("post.mid"), post_mid).expect("add mid"),
        &p("post.top"),
        post_top,
    )
    .expect("add top");
    let post_2_err = propagate_explicit_rewrite(&storage, &snap_post_2, None, &r1, &top_root)
        .expect_err("post-rewrite 2-node cycle must fail");
    assert!(
        post_2_err.to_string().contains(E_UCM_PROPAGATE_CYCLE),
        "expected {E_UCM_PROPAGATE_CYCLE}, got: {post_2_err}"
    );

    // 8. P1-2: Hook-induced post-rewrite self-cycle rejected fail-closed.
    let hook_mid = binding("hook_cyc_mid", "s", None, None, vec![r1.clone()]);
    let snap_hook_cyc =
        add_term(&NamespaceSnapshot::empty(), &p("post.hook_cyc"), hook_mid).expect("add");
    let target_r = d("hook_target");
    let hook_cyc_err = propagate_explicit_rewrite_with_hook(
        &mut storage,
        &snap_hook_cyc,
        None,
        &r1,
        &target_r,
        |_st, _path, _b, _pairs, _all| {
            Ok(Some(DagRewriteResult {
                new_dag_blob: d("hook_cyc_blob"),
                new_dag_root: target_r.clone(),
            }))
        },
    )
    .expect_err("hook-induced self-cycle must fail");
    assert!(
        hook_cyc_err.to_string().contains(E_UCM_PROPAGATE_CYCLE),
        "expected {E_UCM_PROPAGATE_CYCLE}, got: {hook_cyc_err}"
    );

    // 9. Equiv edge registration rejects self-loop and missing proof blob.
    let self_eq = register_ucm_equiv_edge(&mut storage, None, &old_r, &old_r, &d("proof"), 0)
        .expect_err("self equiv must fail");
    assert!(self_eq.to_string().contains(E_UCM_EQUIV_INVALID), "got: {self_eq}");

    let missing_proof = register_ucm_equiv_edge(&mut storage, None, &old_r, &new_r, &d("missing"), 0)
        .expect_err("missing proof must fail");
    assert!(
        missing_proof.to_string().contains(E_UCM_CLOSURE_BLOB_MISSING),
        "got: {missing_proof}"
    );
}

// ---------------------------------------------------------------------------
// Real Lean 4.35 Pareto Admission Fixture for Multi-ISA Resolution Tests
// ---------------------------------------------------------------------------

const PARETO_TARGET_ROOT: &str = "NobleUcmPareto.code_ok";
const PARETO_CODE_DEF: &str = "NobleUcmCode";
const PARETO_SYMBOL_NAME: &str = "ucm_pareto_kernel";

const PARETO_LEAN_BASE_SRC: &str = r#"
def ucmParetoSem (xs : List UInt8) : Prop := xs = xs
theorem ucmParetoSem_ok (xs : List UInt8) : ucmParetoSem xs := rfl
def ucmParetoAnchor : List UInt8 := [0x00, 0x01]
theorem ucmParetoAnchor_ok : ucmParetoSem ucmParetoAnchor := ucmParetoSem_ok ucmParetoAnchor
"#;

struct ParetoAdmitFixture {
    base_ndjson: String,
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
    next_in: u32,
    next_ie: u32,
    list_u8_ty_ie: u32,
    list_nil_u8_ie: u32,
    list_cons_u8_ie: u32,
    ofnat_u8_ie: u32,
    uint8_inst_ofnat_ie: u32,
    pareto_sem_ie: u32,
    pareto_sem_ok_ie: u32,
}

fn find_lean435_bin_dir() -> std::path::PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = std::path::PathBuf::from(dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return p;
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for entry in std::env::split_paths(&path_var) {
            if entry.join("lean").is_file() && entry.join("leanexport").is_file() {
                return entry;
            }
        }
    }
    if let Ok(entries) = std::fs::read_dir(std::path::Path::new("/nix").join("store")) {
        let mut candidates: Vec<std::path::PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("-noble-lean-release-4.35.0"))
            })
            .map(|p| p.join("bin"))
            .filter(|b| b.join("lean").is_file() && b.join("leanexport").is_file())
            .collect();
        candidates.sort();
        if let Some(found) = candidates.into_iter().next() {
            return found;
        }
    }
    panic!("Lean 4.35 (`lean` + `leanexport`) not found");
}

fn pareto_expected_statement() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("ucmParetoSem".to_string()),
        OptionBNoStdExprAst::Const(PARETO_CODE_DEF.to_string()),
    )
}

fn encode_code_bound_nld1(fix: &ParetoAdmitFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{PARETO_CODE_DEF}\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleUcmPareto\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{thm_in},\"str\":{{\"pre\":{ns_in},\"str\":\"code_ok\"}}}}\n"
    ));
    let mut next_ie = fix.next_ie;
    let mut tail_ie = fix.list_nil_u8_ie;
    for &b in code.iter().rev() {
        let lit_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!("{{\"ie\":{lit_ie},\"natVal\":\"{b}\"}}\n"));
        let ofnat_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{ofnat_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.ofnat_u8_ie
        ));
        let inst_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{inst_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.uint8_inst_ofnat_ie
        ));
        let elem_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{elem_ie},\"app\":{{\"fn\":{ofnat_lit},\"arg\":{inst_lit}}}}}\n"
        ));
        let cons_elem = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_elem},\"app\":{{\"fn\":{},\"arg\":{elem_ie}}}}}\n",
            fix.list_cons_u8_ie
        ));
        let cons_full = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_elem},\"arg\":{tail_ie}}}}}\n"
        ));
        tail_ie = cons_full;
    }
    let code_const_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{code_const_ie},\"const\":{{\"name\":{code_in},\"us\":[]}}}}\n"
    ));
    let thm_ty_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{thm_ty_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.pareto_sem_ie
    ));
    let thm_val_ie = next_ie;
    full.push_str(&format!(
        "{{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.pareto_sem_ok_ie
    ));
    full.push_str(&format!(
        "{{\"def\":{{\"name\":{code_in},\"type\":{},\"value\":{tail_ie},\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
        fix.list_u8_ty_ie
    ));
    full.push_str(&format!(
        "{{\"thm\":{{\"name\":{thm_in},\"type\":{thm_ty_ie},\"value\":{thm_val_ie},\"levelParams\":[]}}}}\n"
    ));
    encode_delta_from_text_export(
        &full,
        fix.checkpoint.base_decl_names(),
        fix.checkpoint.closure_blake3(),
    )
    .expect("encode NLD1 delta")
}

fn pareto_fixture() -> &'static ParetoAdmitFixture {
    static FIX: OnceLock<ParetoAdmitFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-ucm-prop-lean-{pid}"));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create lean tmp dir");
        let lean_path = tmp_dir.join("UcmParetoBase.lean");
        let olean_path = tmp_dir.join("UcmParetoBase.olean");
        std::fs::write(&lean_path, PARETO_LEAN_BASE_SRC).expect("write lean base");
        let path_env = format!(
            "{}:{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let compile = std::process::Command::new(bin_dir.join("lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("run lean");
        assert!(compile.status.success(), "lean compile failed");
        let export = std::process::Command::new(bin_dir.join("leanexport"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("UcmParetoBase")
            .arg("--")
            .arg("ucmParetoAnchor_ok")
            .arg("ucmParetoSem_ok")
            .output()
            .expect("run leanexport");
        let _ = std::fs::remove_dir_all(&tmp_dir);
        assert!(export.status.success(), "leanexport failed");
        let mut base_ndjson = String::from_utf8(export.stdout).expect("utf8 export");
        if !base_ndjson.ends_with('\n') {
            base_ndjson.push('\n');
        }

        let mut max_in = 0u32;
        let mut max_ie = 0u32;
        let mut names: BTreeMap<u32, String> = BTreeMap::new();
        let mut apps: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let mut consts: BTreeMap<u32, u32> = BTreeMap::new();
        let mut anchor_def: Option<(u32, u32)> = None;
        let mut anchor_thm_val: Option<u32> = None;
        for line in base_ndjson.lines() {
            let v: serde_json::Value = serde_json::from_str(line).expect("parse ndjson");
            if let Some(id) = v.get("in").and_then(serde_json::Value::as_u64) {
                let id = id as u32;
                max_in = max_in.max(id);
                if let Some(s) = v.get("str") {
                    let pre = s["pre"].as_u64().expect("pre") as u32;
                    let seg = s["str"].as_str().expect("str");
                    let full_name = if pre == 0 {
                        seg.to_string()
                    } else {
                        format!("{}.{seg}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                } else if let Some(n) = v.get("num") {
                    let pre = n["pre"].as_u64().expect("pre") as u32;
                    let num = n["i"].as_u64().expect("num");
                    let full_name = if pre == 0 {
                        num.to_string()
                    } else {
                        format!("{}.{num}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                }
            } else if let Some(id) = v.get("ie").and_then(serde_json::Value::as_u64) {
                let id = id as u32;
                max_ie = max_ie.max(id);
                if let Some(app) = v.get("app") {
                    apps.insert(
                        id,
                        (
                            app["fn"].as_u64().expect("fn") as u32,
                            app["arg"].as_u64().expect("arg") as u32,
                        ),
                    );
                } else if let Some(c) = v.get("const") {
                    consts.insert(id, c["name"].as_u64().expect("cname") as u32);
                }
            } else if let Some(def) = v.get("def") {
                let nm_id = def["name"].as_u64().expect("def name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("ucmParetoAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("thm name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("ucmParetoAnchor_ok") {
                    anchor_thm_val = Some(thm["value"].as_u64().expect("tval") as u32);
                }
            }
        }
        let (list_u8_ty_ie, anchor_val_ie) = anchor_def.expect("anchor def");
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        let (ofnat_lit0_ie, inst_lit0_ie) = apps[&elem0_ie];
        let (ofnat_u8_ie, _) = apps[&ofnat_lit0_ie];
        let (uint8_inst_ofnat_ie, _) = apps[&inst_lit0_ie];
        let (pareto_sem_ok_ie, _) = apps[&anchor_thm_val.expect("anchor_ok")];
        let pareto_sem_ie = *consts
            .iter()
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("ucmParetoSem"))
            .expect("sem const")
            .0;

        let limits = KernelCheckLimits {
            max_steps: 20_000_000,
            max_depth: 512,
            max_expr_nodes: 1_000_000,
            max_decls: 100_000,
        };
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint base");
        let mut fix = ParetoAdmitFixture {
            base_ndjson,
            checkpoint,
            meaning_pin: [0u8; 32],
            limits,
            next_in: max_in + 1,
            next_ie: max_ie + 1,
            list_u8_ty_ie,
            list_nil_u8_ie,
            list_cons_u8_ie,
            ofnat_u8_ie,
            uint8_inst_ofnat_ie,
            pareto_sem_ie,
            pareto_sem_ok_ie,
        };
        let spec_nld1 = encode_code_bound_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &pareto_expected_statement(),
            PARETO_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("derive meaning pin");
        fix
    })
}

fn mock_elf64_for_code(isa: NpkgCoreIsaProfile, code: &[u8]) -> Vec<u8> {
    let e_machine: u16 = match isa {
        NpkgCoreIsaProfile::Aarch64Neon => 183,
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::Wasm32
        | NpkgCoreIsaProfile::Riscv64 => 62,
    };
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn build_npkg_for_isa(
    spec_id: &Blake3Hex32,
    tag: &str,
    isa: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bound_bytes: u32,
) -> Vec<u8> {
    let fix = pareto_fixture();
    let mut code = Vec::with_capacity(code_len);
    let mut idx = 0u32;
    while code.len() < code_len {
        let h = blake3::hash(format!("{tag}:{idx}").as_bytes());
        let rem = code_len - code.len();
        code.extend_from_slice(&h.as_bytes()[..rem.min(32)]);
        idx += 1;
    }
    let nld1 = encode_code_bound_nld1(fix, &code);
    let elf = mock_elf64_for_code(isa, &code);
    let sym = NpkgV3BuildSymbol {
        name: PARETO_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile: isa,
        spec_id: *spec_id.as_bytes(),
        target_root: PARETO_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *blake3::hash(format!("c:{tag}").as_bytes()).as_bytes(),
        abi_id: *blake3::hash(format!("a:{tag}").as_bytes()).as_bytes(),
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build npkg v3")
}

fn store_admitted_candidate<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    tag: &str,
    isa: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bytes: u32,
    step_bound: u64,
    ct_level: u8,
) -> Result<(Blake3Hex32, Blake3Hex32), StoreError> {
    let fix = pareto_fixture();
    let npkg_bytes = build_npkg_for_isa(spec_id, tag, isa, code_len, stack_bytes);
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural parse");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_digest = Blake3Hex32::from_bytes(*view.proof_table_blake3());
    storage.put_blob_verified(&npkg_digest, &npkg_bytes)?;
    storage.put_blob_verified(&proof_digest, view.proof_table_slice())?;

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (isa.as_str().to_string(), PARETO_SYMBOL_NAME.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), pareto_expected_statement());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: PARETO_CODE_DEF.to_string(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: fix.meaning_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fix.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: fix.limits,
    };
    let admitted = verify_npkg_v3_and_admit(&npkg_bytes, &auth, &policy).expect("admit npkg");
    let cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask: 0,
        },
    )?;
    let receipt = insert_pareto_candidate(storage, pareto_root, cand)?;
    Ok((receipt.new_pareto_root().clone(), npkg_digest))
}

fn store_unadmitted_candidate<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    tag: &str,
    isa: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bytes: u32,
    step_bound: u64,
    ct_level: u8,
) -> Result<(Blake3Hex32, Blake3Hex32), StoreError> {
    let npkg_bytes = build_npkg_for_isa(spec_id, tag, isa, code_len, stack_bytes);
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural parse");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_digest = Blake3Hex32::from_bytes(*view.proof_table_blake3());
    storage.put_blob_verified(&npkg_digest, &npkg_bytes)?;
    storage.put_blob_verified(&proof_digest, view.proof_table_slice())?;

    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, vec![], &[0u64])
        .expect("structural cas node");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask: 0,
        },
    )?;
    let receipt = insert_pareto_candidate_unadmitted(storage, pareto_root, cand)?;
    Ok((receipt.new_pareto_root().clone(), npkg_digest))
}

#[test]
fn resolve_ucm_term_pareto_multi_isa_budgets_and_unadmitted_refusal() {
    assert_eq!(
        normalize_pareto_isa_tag("x86_64_baseline").expect("norm"),
        "x86_64-baseline"
    );
    assert_eq!(
        normalize_pareto_isa_tag("x86_64_avx512").expect("norm"),
        "x86_64-avx512vl"
    );
    assert_eq!(
        normalize_pareto_isa_tag("aarch64").expect("norm"),
        "aarch64-neon"
    );
    assert!(normalize_pareto_isa_tag("sparc64")
        .expect_err("bad isa")
        .to_string()
        .contains(E_UCM_INVALID_ISA));

    let mut storage = InMemorySlotStorage::new();
    let spec_id = d("spec:multi_isa_hash");

    // Populate multi-ISA Pareto frontiers:
    // - x86_64-baseline: fast/large-stack (steps=50, stack=256, ct=1) AND small-stack/high-ct (steps=120, stack=64, ct=2)
    // - x86_64-avx512vl: ultra-fast (steps=15, stack=128, ct=2)
    // - aarch64-neon: ARM64 (steps=40, stack=96, ct=1)
    // - wasm32: StructuralUnadmitted ONLY (steps=30, stack=32, ct=1)
    let (r1, npkg_x86_fast) = store_admitted_candidate(
        &mut storage,
        None,
        &spec_id,
        "x86_fast",
        NpkgCoreIsaProfile::X86_64Baseline,
        32,
        256,
        50,
        1,
    )
    .expect("insert x86 fast");
    let (r2, npkg_x86_small) = store_admitted_candidate(
        &mut storage,
        Some(&r1),
        &spec_id,
        "x86_small_ct2",
        NpkgCoreIsaProfile::X86_64Baseline,
        16,
        64,
        120,
        2,
    )
    .expect("insert x86 small");
    let (r3, npkg_avx512) = store_admitted_candidate(
        &mut storage,
        Some(&r2),
        &spec_id,
        "avx512_fast",
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        48,
        128,
        15,
        2,
    )
    .expect("insert avx512");
    let (r4, npkg_arm64) = store_admitted_candidate(
        &mut storage,
        Some(&r3),
        &spec_id,
        "arm64_neon",
        NpkgCoreIsaProfile::Aarch64Neon,
        24,
        96,
        40,
        1,
    )
    .expect("insert arm64");
    let (pareto_root, npkg_avx2_unadmitted) = store_unadmitted_candidate(
        &mut storage,
        Some(&r4),
        &spec_id,
        "avx2_unadmitted",
        NpkgCoreIsaProfile::X86_64Avx2,
        20,
        32,
        30,
        1,
    )
    .expect("insert avx2 unadmitted");

    // Term without spec_id fails closed with E_UCM_NO_SPEC_ID.
    let no_spec_term = binding("no_spec", "sig", None, None, vec![]);
    let no_spec_err = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &no_spec_term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_baseline".to_string(),
            max_stack_bytes: 512,
            max_step_bound: None,
            min_ct_level: 0,
            require_proof_admitted: true,
        },
    )
    .expect_err("missing spec_id must fail");
    assert!(no_spec_err.to_string().contains(E_UCM_NO_SPEC_ID));

    let term = binding("hash_fn", "sig_hash", Some(spec_id.clone()), None, vec![]);

    // 1. x86_64_baseline with generous stack picks the 50-step candidate.
    let rep_fast = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_baseline".to_string(),
            max_stack_bytes: 512,
            max_step_bound: Some(100),
            min_ct_level: 1,
            require_proof_admitted: true,
        },
    )
    .expect("resolve x86 fast");
    assert!(!rep_fast.execution_admitted());
    assert_eq!(rep_fast.frontier_size(), 2);
    assert_eq!(rep_fast.proof_admitted_in_frontier(), 2);
    assert_eq!(
        rep_fast.admitted_candidate().expect("admitted").npkg_blob_blake3(),
        &npkg_x86_fast
    );

    // 2. x86_64_baseline with tight stack (64B) OR ct=2 picks small-stack ct=2 candidate.
    let rep_small = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64-baseline".to_string(),
            max_stack_bytes: 64,
            max_step_bound: Some(200),
            min_ct_level: 2,
            require_proof_admitted: true,
        },
    )
    .expect("resolve x86 small");
    assert_eq!(
        rep_small.admitted_candidate().expect("admitted").npkg_blob_blake3(),
        &npkg_x86_small
    );

    // 3. Step budget too tight (max_step_bound = 30) filters out x86_64-baseline (min 50),
    //    while x86_64_avx512 (15 steps) succeeds!
    let rep_base_miss = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_baseline".to_string(),
            max_stack_bytes: 512,
            max_step_bound: Some(30),
            min_ct_level: 0,
            require_proof_admitted: true,
        },
    )
    .expect("resolve baseline step miss");
    assert!(rep_base_miss.admitted_candidate().is_none());
    assert_eq!(rep_base_miss.frontier_size(), 2);

    let rep_avx = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_avx512".to_string(),
            max_stack_bytes: 256,
            max_step_bound: Some(20),
            min_ct_level: 2,
            require_proof_admitted: true,
        },
    )
    .expect("resolve avx512");
    assert_eq!(rep_avx.canonical_isa(), "x86_64-avx512vl");
    assert_eq!(
        rep_avx.admitted_candidate().expect("avx512").npkg_blob_blake3(),
        &npkg_avx512
    );

    // 4. aarch64 alias resolves aarch64-neon candidate.
    let rep_arm = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "aarch64".to_string(),
            max_stack_bytes: 128,
            max_step_bound: Some(50),
            min_ct_level: 1,
            require_proof_admitted: true,
        },
    )
    .expect("resolve arm64");
    assert_eq!(rep_arm.canonical_isa(), "aarch64-neon");
    assert_eq!(
        rep_arm.admitted_candidate().expect("arm64").npkg_blob_blake3(),
        &npkg_arm64
    );

    // 5. x86_64_avx2 has ONLY StructuralUnadmitted -> require_proof_admitted MUST fail closed!
    let unadmitted_err = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_avx2".to_string(),
            max_stack_bytes: 128,
            max_step_bound: Some(100),
            min_ct_level: 0,
            require_proof_admitted: true,
        },
    )
    .expect_err("require_proof_admitted must reject StructuralUnadmitted");
    assert!(
        unadmitted_err.to_string().contains(E_UCM_PARETO_UNADMITTED),
        "expected {E_UCM_PARETO_UNADMITTED}, got: {unadmitted_err}"
    );

    // 6. Without require_proof_admitted, x86_64_avx2 honestly reports unadmitted fallback only.
    let rep_avx2 = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "x86_64_avx2".to_string(),
            max_stack_bytes: 128,
            max_step_bound: Some(100),
            min_ct_level: 0,
            require_proof_admitted: false,
        },
    )
    .expect("resolve avx2 fallback");
    assert!(!rep_avx2.execution_admitted());
    assert!(rep_avx2.admitted_candidate().is_none());
    assert_eq!(rep_avx2.structural_unadmitted_in_frontier(), 1);
    let fb = rep_avx2.unadmitted_fallback().expect("fallback summary");
    assert_eq!(fb.admission_tier(), ParetoAdmissionTier::StructuralUnadmitted);
    assert!(!fb.is_proof_admitted());
    assert_eq!(fb.npkg_blob_blake3(), &npkg_avx2_unadmitted);

    // 7. wasm32 normalizes cleanly and reports empty frontier when no candidate exists.
    assert_eq!(normalize_pareto_isa_tag("wasm32").expect("wasm32"), "wasm32");
    let rep_wasm_empty = resolve_ucm_term_pareto(
        &storage,
        Some(&pareto_root),
        &term,
        &ParetoResolveBudget {
            isa_tag: "wasm32".to_string(),
            max_stack_bytes: 128,
            max_step_bound: Some(100),
            min_ct_level: 0,
            require_proof_admitted: true,
        },
    )
    .expect("resolve empty wasm32 frontier");
    assert_eq!(rep_wasm_empty.frontier_size(), 0);
    assert!(rep_wasm_empty.admitted_candidate().is_none());
}

#[test]
fn propagate_depth_one_caller_with_deep_unaffected_acyclic_library_chain_succeeds() {
    let mut storage = InMemorySlotStorage::new();
    let mut snap = NamespaceSnapshot::empty();

    // Build an unaffected 64-deep acyclic library chain: lib_0 <- lib_1 <- ... <- lib_63.
    let mut prev_lib_root: Option<Blake3Hex32> = None;
    for idx in 0..MAX_PROPAGATE_DEPTH {
        let callees = match prev_lib_root {
            Some(r) => vec![r],
            None => Vec::new(),
        };
        let lib_b = binding(&format!("lib_{idx}"), "s_lib", None, None, callees);
        prev_lib_root = Some(lib_b.dag_root.clone());
        snap = add_term(&snap, &p(&format!("lib.l{idx}")), lib_b).expect("add lib");
    }
    let deep_lib_tip = prev_lib_root.expect("lib_63 root");

    let leaf_v1 = binding("shallow_leaf_v1", "s_leaf", None, None, vec![]);
    let leaf_v2 = binding("shallow_leaf_v2", "s_leaf", None, None, vec![]);
    let app = binding(
        "app_with_deep_lib",
        "s_app",
        None,
        Some(d("stale_app_npkg")),
        vec![leaf_v1.dag_root.clone(), deep_lib_tip.clone()],
    );

    snap = add_term(&snap, &p("leaf.k"), leaf_v1).expect("add leaf");
    snap = add_term(&snap, &p("app.main"), app).expect("add app");
    let _ = put_snapshot(&mut storage, &snap).expect("store parent snapshot");

    let (snap_updated, _patch) =
        update_term(&snap, &p("leaf.k"), leaf_v2.clone()).expect("update leaf");

    // Depth-1 rewrite on `app.main` depends on an unaffected 64-deep library chain (`app.main`
    // sits at post-rewrite forward depth 65 > MAX_PROPAGATE_DEPTH) and MUST succeed cleanly!
    let outcome = propagate_patch_in_snapshot(&storage, &snap_updated, None)
        .expect("depth-1 propagate with unaffected 64-deep library chain must succeed");
    assert!(!outcome.no_op());
    assert_eq!(outcome.rewritten_terms().len(), 1);
    assert_eq!(outcome.rewritten_terms()[0].path, "app.main");
    assert_eq!(outcome.rewritten_terms()[0].depth, 1);
    assert!(outcome.rewritten_terms()[0].cleared_stale_npkg);
    assert_eq!(outcome.unaffected_terms(), MAX_PROPAGATE_DEPTH + 1);

    let mut expected_callees = vec![leaf_v2.dag_root, deep_lib_tip];
    expected_callees.sort();
    assert_eq!(
        outcome.new_snapshot().terms["app.main"].callee_roots,
        expected_callees
    );
    assert_eq!(outcome.new_snapshot().terms["app.main"].npkg_v3_blob, None);
}
