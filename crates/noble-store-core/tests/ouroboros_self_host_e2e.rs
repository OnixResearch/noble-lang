#![cfg(feature = "std")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_store_core::ouroboros_store::{
    bootstrap_canonical_ouroboros_deployment, bootstrap_canonical_ouroboros_multigen_deployment,
    build_npkg_v3_cas_envelope, canonical_node_spec, derive_node_4layer_identities,
    verify_ouroboros_manifest_and_blobs, FourWayParityDigests, GenesisAnchor,
    OuroborosDagSnapshot, OuroborosFixedPointReceipt, OuroborosNodeEnvelopeInput,
    OuroborosStoreNode, E_OUROBOROS_CT_DOWNGRADE, E_OUROBOROS_FOUR_WAY_DIVERGENCE,
    E_OUROBOROS_GENERATION_REGRESSION, E_OUROBOROS_MANIFEST_TAMPERED,
    E_OUROBOROS_NON_NPKG_V3_CONTAINER, E_OUROBOROS_SPEC_ID_MISMATCH, E_OUROBOROS_STACK_WIDENING,
    E_OUROBOROS_STEP_REGRESSION, E_OUROBOROS_UNANCHORED_CIRCULAR, E_OUROBOROS_UNBOUND_CODE,
    NPKG_V3_CONTAINER_MAGIC, OUROBOROS_CANONICAL_NODES, OUROBOROS_STORE_TCB_NODE_COUNT,
    OUROBOROS_SUPPORTED_ISAS, OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN1_STEPS,
    OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN2_STEPS,
    OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN3_STEPS,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

fn load_real_repo_nssa_kernels() -> BTreeMap<String, Vec<u8>> {
    let root = repo_root();
    let mut sources = BTreeMap::new();
    for spec in &OUROBOROS_CANONICAL_NODES {
        let p = root.join(spec.kernel_rel_path);
        let bytes = fs::read(&p)
            .unwrap_or_else(|e| panic!("failed to read real .nssa kernel `{}`: {e}", p.display()));
        assert!(
            !bytes.is_empty(),
            "real .nssa kernel `{}` must be non-empty",
            spec.kernel_rel_path
        );
        sources.insert(spec.node_id.to_string(), bytes);
    }
    assert_eq!(sources.len(), OUROBOROS_STORE_TCB_NODE_COUNT);
    sources
}

fn build_gen1_nodes_from_real_kernels(
    sources: &BTreeMap<String, Vec<u8>>,
) -> (
    Vec<OuroborosStoreNode>,
    BTreeMap<String, ([u8; 32], [u8; 32], [u8; 32], Vec<u8>)>,
) {
    let mut nodes = Vec::with_capacity(OUROBOROS_STORE_TCB_NODE_COUNT);
    let mut ids = BTreeMap::new();
    for spec in &OUROBOROS_CANONICAL_NODES {
        let src = sources
            .get(spec.node_id)
            .expect("source present for canonical node");
        let (spec_id, contract_id, abi_id) = derive_node_4layer_identities(
            spec.node_id,
            src,
            spec.gen1_stack_bytes,
            spec.gen1_ct_level,
        );
        let env = build_npkg_v3_cas_envelope(
            spec.node_id,
            1,
            &spec_id,
            &contract_id,
            &abi_id,
            src,
            spec.gen1_code_bytes,
            spec.gen1_stack_bytes,
            spec.gen1_step_bound,
            spec.gen1_ct_level,
        );
        assert_eq!(&env[..8], &NPKG_V3_CONTAINER_MAGIC);
        let parent_deps: Vec<String> = spec.parent_deps.iter().map(|d| (*d).to_string()).collect();
        let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
            node_id: spec.node_id,
            cas_envelope_bytes: &env,
            spec_id,
            contract_id,
            abi_id,
            code_bytes: spec.gen1_code_bytes,
            stack_bytes: spec.gen1_stack_bytes,
            step_bound: spec.gen1_step_bound,
            ct_level: spec.gen1_ct_level,
            generation: 1,
            code_bound: true,
            parent_deps,
        })
        .expect("Gen-1 canonical .npkg v3 CAS node must verify");
        ids.insert(
            spec.node_id.to_string(),
            (spec_id, contract_id, abi_id, src.clone()),
        );
        nodes.push(node);
    }
    (nodes, ids)
}

#[test]
fn ouroboros_full_14node_live_deploy_multigen_hotswap_and_fixed_point_e2e() {
    assert_eq!(OUROBOROS_STORE_TCB_NODE_COUNT, 14);
    let sources = load_real_repo_nssa_kernels();
    assert_eq!(sources.len(), 14);
    let anchor = GenesisAnchor::pinned_noble_genesis().expect("pinned genesis anchor");
    assert!(anchor.is_anchored());

    let (gen1_nodes, ids) = build_gen1_nodes_from_real_kernels(&sources);
    let mut dag = OuroborosDagSnapshot::assemble(&anchor, gen1_nodes)
        .expect("assemble canonical 14-node Ouroboros Store DAG");

    assert_eq!(dag.node_count(), 14);
    assert_eq!(dag.node_count(), OUROBOROS_STORE_TCB_NODE_COUNT);
    assert!(dag.genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 0);
    assert_eq!(dag.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(dag.supported_isas(), &["x86_64", "aarch64", "riscv64"]);

    // Verify Verus topological ordering across all 14 nodes:
    // - `v_blake3 < v_blake3_tree < v_admit_root`
    // - `v_lms_hss < v_lms_ct_eq < v_admit_root`
    // - all 7 verifier waist sub-nodes precede `v_admit_root`
    // - `v_admit_root` precedes all 6 self-hosted compiler/store validators.
    let topo = dag.topological_order();
    let pos = |id: &str| topo.iter().position(|n| n == id).expect("node in topo");
    let root_pos = pos("v_admit_root");
    assert!(pos("v_blake3") < pos("v_blake3_tree"));
    assert!(pos("v_lms_hss") < pos("v_lms_ct_eq"));
    for leaf in [
        "v_blake3",
        "v_lms_hss",
        "v_elf_npkg_parse",
        "v_nld1_bind",
        "v_cic_kernel",
        "v_blake3_tree",
        "v_lms_ct_eq",
    ] {
        assert!(pos(leaf) < root_pos, "leaf `{leaf}` must precede v_admit_root");
    }
    for validator in [
        "noble_alpha_hash_prep",
        "tv_cfg_regalloc",
        "tv_peephole_equiv",
        "tv_dag_link",
        "tv_autovec_equiv",
        "noble_hygiene_scan",
    ] {
        assert!(
            root_pos < pos(validator),
            "v_admit_root must precede validator `{validator}`"
        );
    }

    let gen1_root_merkle = *dag.root_merkle_blake3();
    let gen1_total_steps = dag.total_step_bound();
    let gen1_total_stack = dag.total_stack_bytes();
    let v_blake3_before = dag.node("v_blake3").expect("v_blake3 present");
    assert_eq!(v_blake3_before.code_bytes(), OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES);
    assert_eq!(v_blake3_before.step_bound(), OUROBOROS_V_BLAKE3_GEN1_STEPS);
    assert_eq!(v_blake3_before.generation(), 1);

    // Step 1: Execute live Gen-1 (473 B / 468 steps) -> Gen-2 (427 B / 370 steps) v_blake3 zero-reproof hot-swap!
    let (spec_id, contract_id, abi_id, src) = ids.get("v_blake3").expect("v_blake3 ids");
    let b3_spec = canonical_node_spec("v_blake3").expect("v_blake3 spec");
    let gen2_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen2_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen2_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-2 v_blake3 node verifies");

    let hs1 = dag
        .hotswap_node_zero_reproof(&anchor, gen2_node)
        .expect("O(1) Gen-1 -> Gen-2 zero-reproof leaf hot-swap must succeed");

    assert_eq!(hs1.node_id(), "v_blake3");
    assert_eq!(hs1.old_generation(), 1);
    assert_eq!(hs1.new_generation(), 2);
    assert_eq!(hs1.old_code_bytes(), 473);
    assert_eq!(hs1.new_code_bytes(), 427);
    assert_eq!(hs1.old_step_bound(), 468);
    assert_eq!(hs1.new_step_bound(), 370);
    assert_eq!(hs1.step_reduction(), 98);
    assert_eq!(hs1.parent_reproofs_required(), 0);
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 1);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(dag.total_step_bound(), gen1_total_steps - 98);
    assert_ne!(dag.root_merkle_blake3(), &gen1_root_merkle);
    assert_eq!(hs1.old_root_merkle_blake3(), &gen1_root_merkle);
    assert_eq!(hs1.new_root_merkle_blake3(), dag.root_merkle_blake3());

    let gen2_root_merkle = *dag.root_merkle_blake3();

    // Mint & verify Gen-2 4-way OuroborosFixedPointReceipt and single-swap bootstrap parity.
    let gen2_parity = FourWayParityDigests::canonical_agreeing(&anchor, &dag);
    let gen2_receipt = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &dag, gen2_parity)
        .expect("Gen-2 4-way fixed-point receipt must certify");
    assert!(gen2_receipt.genesis_anchored());
    assert!(gen2_receipt.self_admitted());
    assert!(gen2_receipt.four_way_parity());
    assert_eq!(gen2_receipt.node_count(), 14);
    assert_eq!(gen2_receipt.hotswap_count(), 1);
    assert_eq!(gen2_receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(gen2_receipt.parent_reproofs_required(), 0);
    assert!(gen2_receipt.verify_receipt_digest());

    let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &sources)
        .expect("bootstrap canonical 14-node ouroboros deployment");
    assert_eq!(bundle.snapshot.root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(bundle.receipt.receipt_blake3(), gen2_receipt.receipt_blake3());
    assert_eq!(bundle.hotswap.step_reduction(), 98);
    assert_eq!(bundle.snapshot.hotswap_count(), 1);
    assert_eq!(bundle.receipt.hotswap_count(), 1);
    assert_eq!(bundle.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    let verified_gen2 = verify_ouroboros_manifest_and_blobs(&bundle.manifest, &bundle.cas_blobs)
        .expect("Gen-2 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(verified_gen2.receipt.receipt_blake3(), gen2_receipt.receipt_blake3());
    assert_eq!(verified_gen2.snapshot.hotswap_count(), 1);
    assert_eq!(verified_gen2.snapshot.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Step 2: Chain Gen-2 (427 B / 370 steps) -> Gen-3 (398 B / 352 steps) zero-reproof leaf hot-swap!
    let gen3_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        3,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN3_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen3_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen3_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN3_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 3,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-3 v_blake3 node verifies");

    let hs2 = dag
        .hotswap_node_zero_reproof(&anchor, gen3_node)
        .expect("O(1) Gen-2 -> Gen-3 zero-reproof leaf hot-swap must succeed");

    assert_eq!(hs2.node_id(), "v_blake3");
    assert_eq!(hs2.old_generation(), 2);
    assert_eq!(hs2.new_generation(), 3);
    assert_eq!(hs2.old_code_bytes(), 427);
    assert_eq!(hs2.new_code_bytes(), 398);
    assert_eq!(hs2.old_step_bound(), 370);
    assert_eq!(hs2.new_step_bound(), 352);
    assert_eq!(hs2.step_reduction(), 18);
    assert_eq!(hs2.parent_reproofs_required(), 0);
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 2);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(dag.total_step_bound(), gen1_total_steps - 98 - 18);
    assert_ne!(dag.root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(hs2.old_root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(hs2.new_root_merkle_blake3(), dag.root_merkle_blake3());

    // Mint & verify Gen-3 4-way OuroborosFixedPointReceipt and multi-gen bootstrap parity.
    let gen3_parity = FourWayParityDigests::canonical_agreeing(&anchor, &dag);
    let gen3_receipt = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &dag, gen3_parity)
        .expect("Gen-3 4-way fixed-point receipt must certify");
    assert!(gen3_receipt.genesis_anchored());
    assert!(gen3_receipt.self_admitted());
    assert!(gen3_receipt.four_way_parity());
    assert_eq!(gen3_receipt.node_count(), 14);
    assert_eq!(gen3_receipt.hotswap_count(), 2);
    assert_eq!(gen3_receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(gen3_receipt.parent_reproofs_required(), 0);
    assert!(gen3_receipt.verify_receipt_digest());
    assert_ne!(gen3_receipt.receipt_blake3(), gen2_receipt.receipt_blake3());

    let multigen_bundle = bootstrap_canonical_ouroboros_multigen_deployment(&anchor, &sources)
        .expect("bootstrap canonical 14-node multi-gen ouroboros deployment");
    assert_eq!(multigen_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(multigen_bundle.snapshot.hotswap_count(), 2);
    assert_eq!(multigen_bundle.receipt.receipt_blake3(), gen3_receipt.receipt_blake3());
    assert_eq!(multigen_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(multigen_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(multigen_bundle.hotswap_gen2_to_gen3.parent_reproofs_required(), 0);

    let verified_gen3 =
        verify_ouroboros_manifest_and_blobs(&multigen_bundle.manifest, &multigen_bundle.cas_blobs)
            .expect("Gen-3 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(verified_gen3.receipt.receipt_blake3(), gen3_receipt.receipt_blake3());
    assert_eq!(verified_gen3.snapshot.hotswap_count(), 2);
    assert_eq!(verified_gen3.receipt.hotswap_count(), 2);
    assert_eq!(verified_gen3.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Tamper 1 byte in a persisted `.npkg` v3 CAS blob -> must fail closed!
    let mut tampered_blobs = multigen_bundle.cas_blobs.clone();
    let target_key = multigen_bundle.manifest.nodes[0].cas_blob_blake3.clone();
    let blob = tampered_blobs.get_mut(&target_key).expect("blob exists");
    let last = blob.len() - 1;
    blob[last] ^= 0x01;
    let tamper_err =
        verify_ouroboros_manifest_and_blobs(&multigen_bundle.manifest, &tampered_blobs)
            .expect_err("tampered CAS blob must fail closed");
    assert_eq!(tamper_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    // Tamper `supported_isas` in persisted manifest -> must fail closed!
    let mut tampered_isa_manifest = multigen_bundle.manifest.clone();
    tampered_isa_manifest.supported_isas = vec!["x86_64".to_string()];
    let isa_err =
        verify_ouroboros_manifest_and_blobs(&tampered_isa_manifest, &multigen_bundle.cas_blobs)
            .expect_err("tampered supported_isas must fail closed");
    assert_eq!(isa_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    // Tamper `hotswap_count` in persisted manifest -> must fail closed!
    let mut tampered_hs_manifest = multigen_bundle.manifest.clone();
    tampered_hs_manifest.hotswap_count = 99;
    let hs_err =
        verify_ouroboros_manifest_and_blobs(&tampered_hs_manifest, &multigen_bundle.cas_blobs)
            .expect_err("tampered hotswap_count must fail closed");
    assert_eq!(hs_err.code, E_OUROBOROS_MANIFEST_TAMPERED);
}

#[test]
fn ouroboros_all_eight_fail_closed_negative_controls() {
    let sources = load_real_repo_nssa_kernels();
    let anchor = GenesisAnchor::pinned_noble_genesis().expect("pinned genesis anchor");
    let (gen1_nodes, ids) = build_gen1_nodes_from_real_kernels(&sources);
    let mut dag = OuroborosDagSnapshot::assemble(&anchor, gen1_nodes).expect("assemble DAG");

    let (spec_id, contract_id, abi_id, src) = ids.get("v_blake3").expect("v_blake3 ids");
    let b3_spec = canonical_node_spec("v_blake3").expect("v_blake3 spec");

    // Negative Control 1: E_OUROBOROS_UNANCHORED_CIRCULAR (all-zero anchor digest & mismatched anchor)
    let err_zero_stage0 = GenesisAnchor::verify_and_anchor(
        [0u8; 32],
        *anchor.verus_pcc_self_blake3(),
        *anchor.lean435_triple_kernel_blake3(),
    )
    .expect_err("all-zero Stage0 digest must fail closed");
    assert_eq!(err_zero_stage0.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    let err_zero_verus = GenesisAnchor::verify_and_anchor(
        *anchor.stage0_c89_blake3(),
        [0u8; 32],
        *anchor.lean435_triple_kernel_blake3(),
    )
    .expect_err("all-zero Verus digest must fail closed");
    assert_eq!(err_zero_verus.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    let err_zero_lean = GenesisAnchor::verify_and_anchor(
        *anchor.stage0_c89_blake3(),
        *anchor.verus_pcc_self_blake3(),
        [0u8; 32],
    )
    .expect_err("all-zero Lean digest must fail closed");
    assert_eq!(err_zero_lean.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    let foreign_anchor =
        GenesisAnchor::verify_and_anchor([0x11u8; 32], [0x22u8; 32], [0x33u8; 32])
            .expect("distinct non-zero anchor");
    let valid_gen2_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    let valid_gen2_for_foreign = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &valid_gen2_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("valid gen2 node");
    let err_foreign_anchor = dag
        .hotswap_node_zero_reproof(&foreign_anchor, valid_gen2_for_foreign)
        .expect_err("mismatched GenesisAnchor must fail closed");
    assert_eq!(err_foreign_anchor.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    // Negative Control 2: E_OUROBOROS_SPEC_ID_MISMATCH
    let mut drifted_spec_id = *spec_id;
    drifted_spec_id[0] ^= 0xFF;
    let drifted_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        &drifted_spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    let drifted_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &drifted_env,
        spec_id: drifted_spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before DAG spec check");
    let err_spec = dag
        .hotswap_node_zero_reproof(&anchor, drifted_node)
        .expect_err("drifted spec_id must fail closed");
    assert_eq!(err_spec.code, E_OUROBOROS_SPEC_ID_MISMATCH);

    // Negative Control 3: E_OUROBOROS_STACK_WIDENING
    let widened_stack_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes + 8,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    let widened_stack_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &widened_stack_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes + 8,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before stack check");
    let err_stack = dag
        .hotswap_node_zero_reproof(&anchor, widened_stack_node)
        .expect_err("stack widening must fail closed");
    assert_eq!(err_stack.code, E_OUROBOROS_STACK_WIDENING);

    // Negative Control 4: E_OUROBOROS_CT_DOWNGRADE
    let ct_down_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level - 1,
    );
    let ct_down_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &ct_down_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level - 1,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before CT check");
    let err_ct = dag
        .hotswap_node_zero_reproof(&anchor, ct_down_node)
        .expect_err("CT downgrade must fail closed");
    assert_eq!(err_ct.code, E_OUROBOROS_CT_DOWNGRADE);

    // Negative Control 5: E_OUROBOROS_STEP_REGRESSION
    let step_reg_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        2,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN1_STEPS + 1,
        b3_spec.gen1_ct_level,
    );
    let step_reg_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &step_reg_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN1_STEPS + 1,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before step check");
    let err_steps = dag
        .hotswap_node_zero_reproof(&anchor, step_reg_node)
        .expect_err("step regression must fail closed");
    assert_eq!(err_steps.code, E_OUROBOROS_STEP_REGRESSION);

    // Negative Control 6: E_OUROBOROS_NON_NPKG_V3_CONTAINER (e.g. .unpkg / legacy v2 magic)
    let mut non_v3_env = valid_gen2_env.clone();
    non_v3_env[0..8].copy_from_slice(b"NPKG\x02\x00\x00\x00");
    let err_container = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &non_v3_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect_err("non-.npkg v3 container must fail closed");
    assert_eq!(err_container.code, E_OUROBOROS_NON_NPKG_V3_CONTAINER);

    // Negative Control 7: E_OUROBOROS_UNBOUND_CODE
    let err_unbound = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &valid_gen2_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 2,
        code_bound: false,
        parent_deps: Vec::new(),
    })
    .expect_err("unbound code must fail closed");
    assert_eq!(err_unbound.code, E_OUROBOROS_UNBOUND_CODE);

    // Negative Control 8: E_OUROBOROS_FOUR_WAY_DIVERGENCE
    let mut diverged = FourWayParityDigests::canonical_agreeing(&anchor, &dag);
    diverged.wasm32_nssa_verdict_blake3[31] ^= 0x01;
    let err_parity = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &dag, diverged)
        .expect_err("4-way verdict divergence must fail closed");
    assert_eq!(err_parity.code, E_OUROBOROS_FOUR_WAY_DIVERGENCE);

    // Negative Control 9: E_OUROBOROS_GENERATION_REGRESSION (replay Gen-1 -> Gen-1 and skip Gen-1 -> Gen-3)
    let replay_gen1_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        1,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    let replay_gen1_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &replay_gen1_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN2_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 1,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before gen check");
    let err_gen_replay = dag
        .hotswap_node_zero_reproof(&anchor, replay_gen1_node)
        .expect_err("non-increasing generation must fail closed");
    assert_eq!(err_gen_replay.code, E_OUROBOROS_GENERATION_REGRESSION);

    let skip_gen3_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        3,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN3_STEPS,
        b3_spec.gen1_ct_level,
    );
    let skip_gen3_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &skip_gen3_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN3_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 3,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("envelope valid before Verus strict +1 gen check");
    let err_gen_skip = dag
        .hotswap_node_zero_reproof(&anchor, skip_gen3_node)
        .expect_err("generation skip Gen-1 -> Gen-3 must fail closed via Verus");
    assert_eq!(err_gen_skip.code, E_OUROBOROS_GENERATION_REGRESSION);
}
