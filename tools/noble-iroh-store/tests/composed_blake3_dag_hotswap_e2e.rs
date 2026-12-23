#![forbid(unsafe_code)]
//! End-to-End Formal Store-First & Store-Native `.npkg` v3 CAS DAG Zero-Reproof Leaf Hot-Swap Suite.
//!
//! Verifies:
//! 1. Real BLAKE3 x86-64 AVX2 V1 (473 B, 468 steps, 8 B stack) + 11 B trampoline parent
//!    (`blake3_merkle_combine`, 8 B frame) admitted as REAL `.npkg` v3 `NpkgV3Admitted` ->
//!    `StoreCasNode`s (ZERO `.nsto` containers), linked via `nsto_dag_linker`, published into
//!    `FleetNpkgV3CaStore` (`MantleFsStore`), Bao-stream verified via canonical `#![no_std]`
//!    `noble_store_core::bao_stream`, and admitted under Verus `check_store_first_execution_admitted`
//!    + `check_single_container_cas_node_admitted` + `check_dag_inclusive_stack_composition` +
//!    `check_dag_ct_non_widening`.
//! 2. Real zero-reproof leaf hot-swap (`473 B AVX2 V1 -> 427 B AVX-512 EVEX Fast`, `468 -> 370`
//!    steps, `parent_reproved == false`, `parent_artifact_blake3` bit-identical, `new_generation == 2`,
//!    `composed_peak_stack == 16 B`) backed by Lean 4.35 `NobleStoreDagCompositionProof` and Verus
//!    `check_zero_reproof_leaf_hotswap`, storing both real `.nld1` proof deltas in `FleetNpkgV3CaStore`
//!    and verifying `proof_commit_store` chunking.
//! 3. Five fail-closed negative controls: retired `.nsto` magic, widened stack, weakened CT policy,
//!    drifted `spec_id`, and store-first / single-container bypass denials.

use std::collections::BTreeMap;
use std::path::PathBuf;

use noble_iroh_store::blake3_foundry_kit::{BLAKE3_FAST_EVEX_BYTES, BLAKE3_FAST_ROOT};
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
    check_dag_ct_non_widening, check_single_container_cas_node_admitted,
    check_store_first_execution_admitted, check_zero_reproof_leaf_hotswap, StoreCoreError,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::store_linked::{
    StoreCasNode, StoreDagErrorKind, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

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

fn build_structural_leaf_cas_node(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    stack_bound_bytes: u32,
    nld1_bytes: &[u8],
) -> StoreCasNode {
    let syms = [NpkgV3BuildSymbol {
        name: "blake3_compress",
        exec_offset: 0,
        size_bytes: BLAKE3_FAST_EVEX_BYTES.len() as u32,
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id,
        target_root: BLAKE3_FAST_ROOT,
        nld1_bytes,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{\"neg_control\":true}",
        exec_text_bytes: &BLAKE3_FAST_EVEX_BYTES,
        payload_bytes: &BLAKE3_FAST_EVEX_BYTES,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build negative-control .npkg v3");
    StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg, Vec::new(), &[0u64])
        .expect("structural StoreCasNode")
}

#[test]
fn composed_blake3_dag_store_first_zero_reproof_hotswap_and_negative_controls() {
    let root = repo_root();
    let store_dir = temp_store_dir("hotswap");

    // 1. Live composed BLAKE3 Store-Native `.npkg` v3 CAS DAG link + zero-reproof leaf hot-swap.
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
    assert_eq!(report.composed_peak_stack_before, 16);
    assert_eq!(report.composed_peak_stack_after, 16);
    assert_eq!(report.new_generation, 2);
    assert_ne!(report.old_leaf_artifact_blake3, report.new_leaf_artifact_blake3);
    assert_ne!(report.dag_digest_before, report.dag_digest_after);
    assert!(report.verus_zero_reproof_hotswap_verified);
    assert_eq!(hs_receipt.preserved_caller_slots().len(), 1);
    assert!(report.nld1_v1_castore_uri.starts_with("mantle:castore:blake3:"));
    assert!(report.nld1_fast_castore_uri.starts_with("mantle:castore:blake3:"));

    // 2. Negative Control #0: Retired `.nsto` secondary container rejected by Verus single-container gate!
    let mut retired_nsto = b"NSTO\x01\x00\x00\x00".to_vec();
    retired_nsto.resize(64, 0u8);
    let err_nsto = StoreCasNode::from_npkg_v3_structural_unadmitted(&retired_nsto, Vec::new(), &[])
        .expect_err("retired .nsto MUST fail closed");
    assert_eq!(err_nsto.kind, StoreDagErrorKind::SecondaryContainerForbidden);
    assert_eq!(err_nsto.code, E_SECONDARY_CONTAINER_FORBIDDEN);
    assert_eq!(
        check_single_container_cas_node_admitted(false, true, true, true, true, false),
        Err(StoreCoreError::SecondaryContainerForbidden)
    );
    assert_eq!(
        check_single_container_cas_node_admitted(true, true, false, true, true, false),
        Err(StoreCoreError::RepackedCodeBytesMismatch)
    );

    // 3. Negative Control #1: Widened leaf stack (8 B -> 16 B) MUST fail closed.
    let (mut dag_neg, _leaf_v1, kit, leaf_spec_id, leaf_contract_id, leaf_abi_id, link_receipt) =
        build_and_link_blake3_composed_dag(&root, &store_dir).expect("build baseline dag");
    assert_eq!(link_receipt.schema, DAG_COMPOSE_LINK_SCHEMA_V1);
    assert!(link_receipt.verus_store_first_admitted);

    let leaf_slot_idx = dag_neg
        .slot_by_name("blake3_compress")
        .expect("leaf slot")
        .dep_slot_index();
    let widened_node = build_structural_leaf_cas_node(
        leaf_spec_id,
        leaf_contract_id,
        leaf_abi_id,
        16,
        &kit.fast_nld1,
    );
    let widened_unit = NstoModuleUnit {
        module_name: "blake3_compress".to_string(),
        spec_id: leaf_spec_id,
        contract_id: leaf_contract_id,
        abi_id: leaf_abi_id,
        local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
        cas_node: widened_node,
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

    // 4. Negative Control #2: Weakened CT policy MUST fail closed.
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

    // 5. Negative Control #3: Drifted `spec_id` MUST fail closed (`E_NSTO_SPEC_ID_MISMATCH`).
    let mut bad_spec = leaf_spec_id;
    bad_spec[0] ^= 0xFF;
    let drifted_node = build_structural_leaf_cas_node(
        bad_spec,
        leaf_contract_id,
        leaf_abi_id,
        8,
        &kit.fast_nld1,
    );
    let drifted_unit = NstoModuleUnit {
        module_name: "blake3_compress".to_string(),
        spec_id: bad_spec,
        contract_id: leaf_contract_id,
        abi_id: leaf_abi_id,
        local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
        cas_node: drifted_node,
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

    // 6. Negative Control #4: Formal Verus Store-First gate rejects bypass, tamper, unlinked, and revoked.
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
        16
    );

    let _ = std::fs::remove_dir_all(&store_dir);
}
