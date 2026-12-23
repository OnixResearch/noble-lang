#![forbid(unsafe_code)]
//! End-to-End Formal Store-First & Compositional DAG Zero-Reproof Leaf Hot-Swap Suite.
//!
//! Verifies:
//! 1. Real BLAKE3 x86-64 AVX2 V1 (473 B, 468 steps, 8 B stack) + composed 2-call parent
//!    (`blake3_merkle_combine`, 64 B frame) linked via `nsto_dag_linker`, verified via
//!    `nsto_witness`, published into `FleetNpkgV3CaStore` (`MantleFsStore`), Bao-stream
//!    verified via canonical `#![no_std]` `noble_store_core::bao_stream`, and admitted under
//!    Verus `check_store_first_execution_admitted` + `check_dag_inclusive_stack_composition` +
//!    `check_dag_ct_non_widening`.
//! 2. Real zero-reproof leaf hot-swap (`473 B AVX2 V1 -> 427 B AVX-512 EVEX Fast`, `468 -> 370`
//!    steps, `parent_reproved == false`, `parent_artifact_blake3` bit-identical, `new_generation == 2`,
//!    `composed_peak_stack == 72 B`) backed by Lean 4.35 `NobleStoreDagCompositionProof` and Verus
//!    `check_zero_reproof_leaf_hotswap`, storing both real `.nld1` proof deltas in `FleetNpkgV3CaStore`
//!    and verifying `proof_commit_store` chunking.
//! 3. Four fail-closed negative controls: widened stack, weakened CT policy, drifted `spec_id`,
//!    and store-first bypass / tamper / unlinked / revoked denials.

use std::collections::BTreeMap;
use std::path::PathBuf;

use noble_iroh_store::blake3_foundry_kit::BLAKE3_FAST_EVEX_BYTES;
use noble_iroh_store::dag_compose_cli::{
    build_and_link_blake3_composed_dag, run_blake3_composed_dag_hotswap,
    BLAKE3_DAG_ABI_STACK_CAP, BLAKE3_FAST_EVEX_STEP_BOUND, BLAKE3_V1_STEP_BOUND,
    DAG_COMPOSE_LINK_SCHEMA_V1, DAG_HOTSWAP_LEAF_SCHEMA_V1,
};
use noble_store_core::nsto_dag_linker::{
    NstoCtPolicy, NstoModuleUnit, CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
    E_NSTO_CT_POLICY_DOWNGRADE, E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED, E_NSTO_SPEC_ID_MISMATCH,
};
use noble_verified_cores::store_core::{
    check_dag_ct_non_widening, check_store_first_execution_admitted,
    check_zero_reproof_leaf_hotswap, StoreCoreError,
};
use noble_verify_core::store_linked::NstoIsa;
use noble_verify_ext::nsto_builder::{build_nsto_bytes, NstoEntrySpec};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn temp_store_dir(tag: &str) -> PathBuf {
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("unix epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "noble-composed-dag-e2e-{tag}-{}-{ts}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create temp store dir");
    dir
}

#[test]
fn composed_blake3_dag_store_first_zero_reproof_hotswap_and_negative_controls() {
    let root = repo_root();
    let store_dir = temp_store_dir("hotswap");

    // 1. Live composed BLAKE3 DAG link + zero-reproof leaf hot-swap (473 B AVX2 -> 427 B AVX-512 EVEX).
    let (dag, hs_receipt, report) =
        run_blake3_composed_dag_hotswap(&root, &store_dir).expect("composed blake3 dag hotswap");

    assert_eq!(report.schema, DAG_HOTSWAP_LEAF_SCHEMA_V1);
    assert_eq!(report.status, "zero_reproof_leaf_hotswap_verified");
    assert_eq!(report.early_cutoff, CALLER_ADMITTED_UNDER_TIGHTER_CALLEE);
    assert!(!report.parent_reproved, "parent MUST NOT be re-proved on leaf hot-swap");
    assert_eq!(
        report.parent_artifact_blake3_before, report.parent_artifact_blake3_after,
        "parent artifact digest must remain bit-identical across zero-reproof leaf hot-swap"
    );
    assert_eq!(report.old_leaf_bytes, 473);
    assert_eq!(report.new_leaf_bytes, 427);
    assert_eq!(report.old_leaf_steps, BLAKE3_V1_STEP_BOUND);
    assert_eq!(report.new_leaf_steps, BLAKE3_FAST_EVEX_STEP_BOUND);
    assert_eq!(report.composed_peak_stack_before, 72);
    assert_eq!(report.composed_peak_stack_after, 72);
    assert_eq!(report.new_generation, 2);
    assert_ne!(report.old_leaf_artifact_blake3, report.new_leaf_artifact_blake3);
    assert_ne!(report.dag_digest_before, report.dag_digest_after);
    assert!(report.verus_zero_reproof_hotswap_verified);
    assert_eq!(hs_receipt.preserved_caller_slots().len(), 1);
    assert!(report.nld1_v1_castore_uri.starts_with("mantle:castore:blake3:"));
    assert!(report.nld1_fast_castore_uri.starts_with("mantle:castore:blake3:"));

    // 2. Negative Control #1: Widened leaf stack (8 B -> 16 B) MUST fail closed in BOTH
    //    `LinkedNstoDag::hot_swap_tighter_callee` AND Verus `check_zero_reproof_leaf_hotswap`.
    let (mut dag_neg, _leaf_v1, leaf_spec_id, leaf_contract_id, leaf_abi_id, link_receipt) =
        build_and_link_blake3_composed_dag(&root, &store_dir).expect("build baseline dag");
    assert_eq!(link_receipt.schema, DAG_COMPOSE_LINK_SCHEMA_V1);
    assert!(link_receipt.verus_store_first_admitted);

    let leaf_slot_idx = dag_neg
        .slot_by_name("blake3_compress")
        .expect("leaf slot")
        .dep_slot_index();
    let widened_nsto = build_nsto_bytes(
        NstoIsa::X86_64Baseline,
        &[],
        &[NstoEntrySpec {
            contract_id: leaf_contract_id,
            body: BLAKE3_FAST_EVEX_BYTES.to_vec(),
            stack_bound_bytes: 16, // widened from 8 B -> 16 B!
            cap_mask: 0,
        }],
    )
    .expect("build widened leaf nsto");
    let widened_unit = NstoModuleUnit {
        module_name: "blake3_compress".to_string(),
        spec_id: leaf_spec_id,
        contract_id: leaf_contract_id,
        abi_id: leaf_abi_id,
        local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
        nsto_bytes: widened_nsto,
        callee_contract: None,
    };
    let widened_err = dag_neg
        .hot_swap_tighter_callee(leaf_slot_idx, &widened_unit)
        .expect_err("widened stack leaf MUST be rejected");
    assert!(
        widened_err.code == E_NSTO_HOTSWAP_INCLUSIVE_STACK_WIDENED
            || widened_err.code.contains("STACK")
            || widened_err.code.contains("SUBSUMPTION"),
        "unexpected widened stack error code: {widened_err}"
    );
    assert_eq!(
        check_zero_reproof_leaf_hotswap(true, true, 8, 16, 2, 2, 1, 2, false),
        Err(StoreCoreError::StackBoundWidened)
    );

    // 3. Negative Control #2: Weakened CT policy (`NonConstantTime` leaf under CT caller)
    //    MUST fail closed in BOTH `compose_dag_ct_policy_by_name` AND Verus `check_dag_ct_non_widening`.
    let mut bad_ct = BTreeMap::new();
    bad_ct.insert("blake3_compress", NstoCtPolicy::NonConstantTime);
    bad_ct.insert(
        "blake3_merkle_combine",
        NstoCtPolicy::ConstantTimeFullMicroarchFence,
    );
    let ct_err = dag
        .compose_dag_ct_policy_by_name(&bad_ct)
        .expect_err("CT downgrade MUST be rejected");
    assert_eq!(ct_err.code, E_NSTO_CT_POLICY_DOWNGRADE);
    assert_eq!(
        check_dag_ct_non_widening(2, 0),
        Err(StoreCoreError::CtPolicyDowngrade)
    );
    assert_eq!(
        check_zero_reproof_leaf_hotswap(true, true, 8, 8, 2, 0, 1, 2, false),
        Err(StoreCoreError::CtPolicyDowngrade)
    );

    // 4. Negative Control #3: Drifted `spec_id` MUST fail closed (`E_NSTO_SPEC_ID_MISMATCH`).
    let mut bad_spec = leaf_spec_id;
    bad_spec[0] ^= 0xFF;
    let drifted_nsto = build_nsto_bytes(
        NstoIsa::X86_64Baseline,
        &[],
        &[NstoEntrySpec {
            contract_id: leaf_contract_id,
            body: BLAKE3_FAST_EVEX_BYTES.to_vec(),
            stack_bound_bytes: 8,
            cap_mask: 0,
        }],
    )
    .expect("build drifted spec nsto");
    let drifted_unit = NstoModuleUnit {
        module_name: "blake3_compress".to_string(),
        spec_id: bad_spec,
        contract_id: leaf_contract_id,
        abi_id: leaf_abi_id,
        local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
        nsto_bytes: drifted_nsto,
        callee_contract: None,
    };
    let spec_err = dag_neg
        .hot_swap_tighter_callee(leaf_slot_idx, &drifted_unit)
        .expect_err("drifted spec_id MUST be rejected");
    assert_eq!(spec_err.code, E_NSTO_SPEC_ID_MISMATCH);
    assert_eq!(
        check_zero_reproof_leaf_hotswap(false, true, 8, 8, 2, 2, 1, 2, false),
        Err(StoreCoreError::LeafContractIdentityMismatch)
    );

    // 5. Negative Control #4: Formal Verus Store-First gate rejects bypass, tamper, unlinked, and revoked.
    assert_eq!(
        check_store_first_execution_admitted(false, true, true, false),
        Err(StoreCoreError::StoreBypassOrUnlinked)
    );
    assert_eq!(
        check_store_first_execution_admitted(true, true, false, false),
        Err(StoreCoreError::StoreBypassOrUnlinked)
    );
    assert_eq!(
        check_store_first_execution_admitted(true, false, true, false),
        Err(StoreCoreError::TamperedDigest)
    );
    assert_eq!(
        check_store_first_execution_admitted(true, true, true, true),
        Err(StoreCoreError::ArtifactRevoked)
    );
    assert_eq!(
        dag.compose_dag_peak_stack_bytes(BLAKE3_DAG_ABI_STACK_CAP)
            .expect("stack after controls")
            .dag_peak_stack_bytes(),
        72
    );

    let _ = std::fs::remove_dir_all(&store_dir);
}
