#![cfg(feature = "std")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_store_core::ouroboros_store::{
    bootstrap_canonical_ouroboros_deployment, bootstrap_canonical_ouroboros_gen,
    build_npkg_v3_cas_envelope, canonical_node_spec, derive_node_4layer_identities,
    verify_ouroboros_dag_chain_transition, verify_ouroboros_manifest_and_blobs,
    verify_ouroboros_manifest_root, FourWayParityDigests, GenesisAnchor, OuroborosDagSnapshot,
    OuroborosFixedPointReceipt, OuroborosMultiIsaSliceInput, OuroborosNodeEnvelopeInput,
    OuroborosStoreNode, E_OUROBOROS_CT_DOWNGRADE, E_OUROBOROS_DAG_CHAIN_INVALID,
    E_OUROBOROS_DAG_TOPOLOGY_INVALID, E_OUROBOROS_FOUR_WAY_DIVERGENCE,
    E_OUROBOROS_GENERATION_REGRESSION, E_OUROBOROS_MANIFEST_ROOT_INVALID,
    E_OUROBOROS_MANIFEST_TAMPERED, E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
    E_OUROBOROS_NON_NPKG_V3_CONTAINER, E_OUROBOROS_SPEC_ID_MISMATCH, E_OUROBOROS_STACK_WIDENING,
    E_OUROBOROS_STEP_REGRESSION, E_OUROBOROS_UNANCHORED_CIRCULAR, E_OUROBOROS_UNBOUND_CODE,
    NPKG_V3_CONTAINER_MAGIC, OUROBOROS_CANONICAL_NODES, OUROBOROS_DAG_MAX_STACK_BUDGET,
    OUROBOROS_DAG_MIN_CT_LEVEL, OUROBOROS_STORE_TCB_NODE_COUNT, OUROBOROS_SUPPORTED_ISAS,
    OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN1_STEPS,
    OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN2_STEPS,
    OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN3_STEPS,
    OUROBOROS_V_BLAKE3_GEN_SCHEDULE,
};
use noble_verify_ext::ouroboros_binding_core::{
    verify_ouroboros_manifest_merkle_root, OuroborosBindingError, OUROBOROS_ISA_WIRE_AARCH64,
    OUROBOROS_ISA_WIRE_RISCV64, OUROBOROS_ISA_WIRE_X86_AVX2, OUROBOROS_MULTI_ISA_COUNT,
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

fn make_v_blake3_node(
    ids: &([u8; 32], [u8; 32], [u8; 32], Vec<u8>),
    generation: u64,
    code_bytes: u32,
    stack_bytes: u64,
    step_bound: u64,
    ct_level: u8,
) -> (Vec<u8>, OuroborosStoreNode) {
    let (spec_id, contract_id, abi_id, src) = ids;
    let env = build_npkg_v3_cas_envelope(
        "v_blake3",
        generation,
        spec_id,
        contract_id,
        abi_id,
        src,
        code_bytes,
        stack_bytes,
        step_bound,
        ct_level,
    );
    let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes,
        stack_bytes,
        step_bound,
        ct_level,
        generation,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("v_blake3 node envelope verifies");
    (env, node)
}

#[test]
fn ouroboros_full_64node_live_deploy_gen13_hotswap_and_fixed_point_e2e() {
    assert_eq!(OUROBOROS_STORE_TCB_NODE_COUNT, 64);
    let sources = load_real_repo_nssa_kernels();
    assert_eq!(sources.len(), 64);
    let anchor = GenesisAnchor::pinned_noble_genesis().expect("pinned genesis anchor");
    assert!(anchor.is_anchored());

    let (gen1_nodes, ids) = build_gen1_nodes_from_real_kernels(&sources);
    let mut dag = OuroborosDagSnapshot::assemble(&anchor, gen1_nodes)
        .expect("assemble canonical 64-node Ouroboros Store DAG");

    assert_eq!(dag.node_count(), 64);
    assert_eq!(dag.node_count(), OUROBOROS_STORE_TCB_NODE_COUNT);
    assert!(dag.genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 0);
    assert_eq!(dag.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(dag.supported_isas(), &["x86_64", "aarch64", "riscv64"]);
    assert_eq!(dag.dag_chain_witness().node_count(), 64);
    assert_eq!(dag.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(dag.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &dag.manifest_root_witness().root_merkle_blake3(),
        dag.root_merkle_blake3()
    );
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    // Verify Verus topological ordering across all 64 nodes and every declared dependency edge.
    let topo = dag.topological_order();
    let pos = |id: &str| topo.iter().position(|n| n == id).expect("node in topo");
    let root_pos = pos("v_admit_root");
    for spec in &OUROBOROS_CANONICAL_NODES {
        let child_pos = pos(spec.node_id);
        for dep in spec.parent_deps {
            assert!(
                pos(dep) < child_pos,
                "dependency `{dep}` must precede `{}` in Verus topological order",
                spec.node_id
            );
        }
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

    let gen1_total_steps = dag.total_step_bound();
    let gen1_total_stack = dag.total_stack_bytes();
    let v_blake3_before = dag.node("v_blake3").expect("v_blake3 present");
    assert_eq!(
        v_blake3_before.code_bytes(),
        OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES
    );
    assert_eq!(v_blake3_before.step_bound(), OUROBOROS_V_BLAKE3_GEN1_STEPS);
    assert_eq!(v_blake3_before.generation(), 1);

    let b3_ids = ids.get("v_blake3").expect("v_blake3 ids");
    let b3_spec = canonical_node_spec("v_blake3").expect("v_blake3 spec");

    let mut prev_root = *dag.root_merkle_blake3();
    let mut prev_receipt_b3: Option<[u8; 32]> = None;
    let mut cumulative_step_reduction: u64 = 0;

    // Exercise the full Gen-1 -> Gen-13 chain step by step and cross-check every single generation
    // against `bootstrap_canonical_ouroboros_gen(&anchor, &sources, target_gen)`.
    for pair in OUROBOROS_V_BLAKE3_GEN_SCHEDULE.windows(2) {
        let (prev_gen, prev_code, prev_steps) = pair[0];
        let (next_gen, next_code, next_steps) = pair[1];
        let expected_reduction = prev_steps - next_steps;
        cumulative_step_reduction += expected_reduction;

        let (_, next_node) = make_v_blake3_node(
            b3_ids,
            next_gen,
            next_code,
            b3_spec.gen1_stack_bytes,
            next_steps,
            b3_spec.gen1_ct_level,
        );
        let hs = dag
            .hotswap_node_zero_reproof(&anchor, next_node)
            .expect("O(1) zero-reproof leaf hot-swap must succeed");
        assert_eq!(hs.node_id(), "v_blake3");
        assert_eq!(hs.old_generation(), prev_gen);
        assert_eq!(hs.new_generation(), next_gen);
        assert_eq!(hs.old_code_bytes(), prev_code);
        assert_eq!(hs.new_code_bytes(), next_code);
        assert_eq!(hs.old_step_bound(), prev_steps);
        assert_eq!(hs.new_step_bound(), next_steps);
        assert_eq!(hs.step_reduction(), expected_reduction);
        assert_eq!(hs.parent_reproofs_required(), 0);
        assert_eq!(hs.dag_chain_witness().node_count(), 64);
        assert_eq!(
            hs.dag_chain_witness().total_steps(),
            gen1_total_steps - cumulative_step_reduction
        );
        assert_eq!(hs.dag_chain_witness().parent_reproofs_required(), 0);
        assert!(hs.dag_chain_witness().genesis_anchored());
        assert_eq!(dag.parent_reproofs_required(), 0);
        assert_eq!(dag.hotswap_count(), (next_gen - 1) as u32);
        assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
        assert_eq!(
            dag.total_step_bound(),
            gen1_total_steps - cumulative_step_reduction
        );
        assert_ne!(dag.root_merkle_blake3(), &prev_root);
        assert_eq!(hs.old_root_merkle_blake3(), &prev_root);
        assert_eq!(hs.new_root_merkle_blake3(), dag.root_merkle_blake3());
        assert_eq!(dag.manifest_root_witness().node_count(), 64);
        assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
        assert_eq!(
            &dag.manifest_root_witness().root_merkle_blake3(),
            dag.root_merkle_blake3()
        );
        assert!(dag.manifest_root_witness().all_nodes_admitted());

        // Cross-check the generic parametric bootstrap engine at every generation `2..=13`.
        let bundle = bootstrap_canonical_ouroboros_gen(&anchor, &sources, next_gen)
            .expect("bootstrap canonical 64-node ouroboros deployment for target generation");
        assert_eq!(bundle.target_generation(), next_gen);
        assert_eq!(bundle.hotswap_count(), (next_gen - 1) as usize);
        assert_eq!(bundle.parent_reproofs_required(), 0);
        assert_eq!(bundle.hotswap_history().len(), (next_gen - 1) as usize);
        assert_eq!(bundle.snapshot().node_count(), 64);
        assert_eq!(
            bundle.snapshot().root_merkle_blake3(),
            dag.root_merkle_blake3()
        );
        assert_eq!(bundle.snapshot().hotswap_count(), (next_gen - 1) as u32);
        assert_eq!(bundle.snapshot().parent_reproofs_required(), 0);
        assert_eq!(
            bundle.dag_chain_witness(),
            bundle.snapshot().dag_chain_witness()
        );
        assert_eq!(
            bundle.dag_chain_witness(),
            bundle.receipt().dag_chain_witness()
        );
        assert_eq!(
            bundle.manifest_root_witness(),
            bundle.snapshot().manifest_root_witness()
        );
        assert_eq!(
            bundle.manifest_root_witness(),
            bundle.receipt().manifest_root_witness()
        );
        assert_eq!(
            bundle.multi_isa_witness().verus_witness().isa_count(),
            OUROBOROS_MULTI_ISA_COUNT
        );
        assert_eq!(
            bundle.multi_isa_witness().verus_witness().x86_wire_id(),
            OUROBOROS_ISA_WIRE_X86_AVX2
        );
        assert_eq!(
            bundle.multi_isa_witness().verus_witness().aarch64_wire_id(),
            OUROBOROS_ISA_WIRE_AARCH64
        );
        assert_eq!(
            bundle.multi_isa_witness().verus_witness().riscv64_wire_id(),
            OUROBOROS_ISA_WIRE_RISCV64
        );
        assert_eq!(
            bundle.receipt().multi_isa_witness(),
            bundle.multi_isa_witness().verus_witness()
        );
        assert!(bundle.receipt().genesis_anchored());
        assert!(bundle.receipt().self_admitted());
        assert!(bundle.receipt().four_way_parity());
        assert_eq!(bundle.receipt().node_count(), 64);
        assert_eq!(bundle.receipt().hotswap_count(), (next_gen - 1) as u32);
        assert_eq!(bundle.receipt().parent_reproofs_required(), 0);
        assert_eq!(bundle.receipt().supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
        assert!(bundle.receipt().verify_receipt_digest());
        if let Some(prev_b3) = prev_receipt_b3 {
            assert_ne!(bundle.receipt().receipt_blake3(), &prev_b3);
        }

        // Verify every hop recorded in `hotswap_history`.
        for (hop_idx, hop_rcpt) in bundle.hotswap_history().iter().enumerate() {
            let (g_old, c_old, s_old) = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[hop_idx];
            let (g_new, c_new, s_new) = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[hop_idx + 1];
            assert_eq!(hop_rcpt.old_generation(), g_old);
            assert_eq!(hop_rcpt.new_generation(), g_new);
            assert_eq!(hop_rcpt.old_code_bytes(), c_old);
            assert_eq!(hop_rcpt.new_code_bytes(), c_new);
            assert_eq!(hop_rcpt.old_step_bound(), s_old);
            assert_eq!(hop_rcpt.new_step_bound(), s_new);
            assert_eq!(hop_rcpt.step_reduction(), s_old - s_new);
            assert_eq!(hop_rcpt.parent_reproofs_required(), 0);
            assert_eq!(hop_rcpt.dag_chain_witness().node_count(), 64);
        }

        // Verify CLI-compatible `bootstrap_canonical_ouroboros_deployment` agrees at Gen-2.
        if next_gen == 2 {
            let cli_bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &sources)
                .expect("CLI-compatible Gen-2 bootstrap");
            assert_eq!(
                cli_bundle.snapshot.root_merkle_blake3(),
                bundle.snapshot().root_merkle_blake3()
            );
            assert_eq!(
                cli_bundle.receipt.receipt_blake3(),
                bundle.receipt().receipt_blake3()
            );
            assert_eq!(cli_bundle.hotswap.step_reduction(), 98);
            assert_eq!(cli_bundle.snapshot.hotswap_count(), 1);
        }

        // Verify manifest & CAS blobs round-trip verification passes.
        let verified = verify_ouroboros_manifest_and_blobs(bundle.manifest(), bundle.cas_blobs())
            .expect("manifest & CAS blobs round-trip verification must pass");
        assert_eq!(
            verified.receipt.receipt_blake3(),
            bundle.receipt().receipt_blake3()
        );
        assert_eq!(verified.snapshot.node_count(), 64);
        assert_eq!(verified.snapshot.hotswap_count(), (next_gen - 1) as u32);
        assert_eq!(
            verified.receipt.manifest_root_witness(),
            bundle.manifest_root_witness()
        );
        assert_eq!(verified.receipt.multi_isa_witness().isa_count(), 3);
        assert_eq!(verified.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

        // Rollback negative controls at Gen-11 and Gen-13: downgrade MUST fail closed.
        if next_gen == 12 || next_gen == 13 {
            let (_, rollback_step_node) = make_v_blake3_node(
                b3_ids,
                prev_gen,
                prev_code,
                b3_spec.gen1_stack_bytes,
                prev_steps,
                b3_spec.gen1_ct_level,
            );
            let step_err = dag
                .hotswap_node_zero_reproof(&anchor, rollback_step_node)
                .expect_err("rollback to slower previous gen must fail closed");
            assert_eq!(step_err.code, E_OUROBOROS_STEP_REGRESSION);

            let (_, rollback_gen_node) = make_v_blake3_node(
                b3_ids,
                prev_gen,
                next_code,
                b3_spec.gen1_stack_bytes,
                next_steps,
                b3_spec.gen1_ct_level,
            );
            let gen_err = dag
                .hotswap_node_zero_reproof(&anchor, rollback_gen_node)
                .expect_err("generation rollback must fail closed");
            assert_eq!(gen_err.code, E_OUROBOROS_GENERATION_REGRESSION);
        }

        prev_root = *dag.root_merkle_blake3();
        prev_receipt_b3 = Some(*bundle.receipt().receipt_blake3());
    }

    // Reject out-of-range target generations fail-closed.
    for bad_gen in [0u64, 1, 14, 99] {
        let err = bootstrap_canonical_ouroboros_gen(&anchor, &sources, bad_gen)
            .expect_err("out-of-range target_gen must fail closed");
        assert_eq!(err.code, E_OUROBOROS_GENERATION_REGRESSION);
    }

    // Tamper negative controls against the Gen-13 persisted manifest & CAS blobs.
    let gen13_bundle = bootstrap_canonical_ouroboros_gen(&anchor, &sources, 13)
        .expect("bootstrap canonical 64-node Gen-13 ouroboros deployment");
    assert_eq!(gen13_bundle.target_generation(), 13);
    assert_eq!(gen13_bundle.hotswap_count(), 12);
    assert_eq!(gen13_bundle.parent_reproofs_required(), 0);
    assert_eq!(gen13_bundle.snapshot().total_stack_bytes(), 7552);
    assert_eq!(gen13_bundle.snapshot().total_step_bound(), 107864);

    let mut tampered_blobs = gen13_bundle.cas_blobs().clone();
    let target_key = gen13_bundle.manifest().nodes[0].cas_blob_blake3.clone();
    let blob = tampered_blobs.get_mut(&target_key).expect("blob exists");
    let last = blob.len() - 1;
    blob[last] ^= 0x01;
    let tamper_err = verify_ouroboros_manifest_and_blobs(gen13_bundle.manifest(), &tampered_blobs)
        .expect_err("tampered CAS blob must fail closed");
    assert_eq!(tamper_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    let mut forged_root_manifest = gen13_bundle.manifest().clone();
    let first_hex = if forged_root_manifest.root_merkle_blake3.starts_with('0') {
        "1"
    } else {
        "0"
    };
    forged_root_manifest.root_merkle_blake3 = format!(
        "{first_hex}{}",
        &forged_root_manifest.root_merkle_blake3[1..]
    );
    let forged_root_err =
        verify_ouroboros_manifest_and_blobs(&forged_root_manifest, gen13_bundle.cas_blobs())
            .expect_err("forged manifest root_merkle_blake3 must fail closed");
    assert_eq!(forged_root_err.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    let mut forged_receipt_root_manifest = gen13_bundle.manifest().clone();
    forged_receipt_root_manifest.receipt.dag_root_merkle_blake3 =
        forged_root_manifest.root_merkle_blake3.clone();
    let forged_receipt_root_err = verify_ouroboros_manifest_and_blobs(
        &forged_receipt_root_manifest,
        gen13_bundle.cas_blobs(),
    )
    .expect_err("forged receipt dag_root_merkle_blake3 must fail closed");
    assert_eq!(
        forged_receipt_root_err.code,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );

    let mut tampered_isa_manifest = gen13_bundle.manifest().clone();
    tampered_isa_manifest.supported_isas = vec!["x86_64".to_string()];
    let isa_err =
        verify_ouroboros_manifest_and_blobs(&tampered_isa_manifest, gen13_bundle.cas_blobs())
            .expect_err("tampered supported_isas must fail closed");
    assert_eq!(isa_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    let mut tampered_hs_manifest = gen13_bundle.manifest().clone();
    tampered_hs_manifest.hotswap_count = 99;
    let hs_err =
        verify_ouroboros_manifest_and_blobs(&tampered_hs_manifest, gen13_bundle.cas_blobs())
            .expect_err("tampered hotswap_count must fail closed");
    assert_eq!(hs_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    let mut missing_node_manifest = gen13_bundle.manifest().clone();
    missing_node_manifest.nodes.pop();
    let missing_manifest_err =
        verify_ouroboros_manifest_and_blobs(&missing_node_manifest, gen13_bundle.cas_blobs())
            .expect_err("manifest missing a canonical node must fail closed");
    assert_eq!(missing_manifest_err.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);

    missing_node_manifest.node_count = 57;
    let missing_count_err =
        verify_ouroboros_manifest_and_blobs(&missing_node_manifest, gen13_bundle.cas_blobs())
            .expect_err("57-node manifest must fail closed");
    assert_eq!(missing_count_err.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);
}

#[test]
fn ouroboros_all_eight_fail_closed_negative_controls() {
    let sources = load_real_repo_nssa_kernels();
    let anchor = GenesisAnchor::pinned_noble_genesis().expect("pinned genesis anchor");
    let (gen1_nodes, ids) = build_gen1_nodes_from_real_kernels(&sources);
    let mut dag = OuroborosDagSnapshot::assemble(&anchor, gen1_nodes).expect("assemble DAG");

    let b3_ids = ids.get("v_blake3").expect("v_blake3 ids");
    let (spec_id, contract_id, abi_id, src) = b3_ids;
    let b3_spec = canonical_node_spec("v_blake3").expect("v_blake3 spec");

    // Negative Control 1: E_OUROBOROS_UNANCHORED_CIRCULAR
    assert_eq!(
        GenesisAnchor::verify_and_anchor(
            [0u8; 32],
            *anchor.verus_pcc_self_blake3(),
            *anchor.lean435_triple_kernel_blake3(),
        )
        .expect_err("all-zero Stage0 digest must fail closed")
        .code,
        E_OUROBOROS_UNANCHORED_CIRCULAR
    );
    assert_eq!(
        GenesisAnchor::verify_and_anchor(
            *anchor.stage0_c89_blake3(),
            [0u8; 32],
            *anchor.lean435_triple_kernel_blake3(),
        )
        .expect_err("all-zero Verus digest must fail closed")
        .code,
        E_OUROBOROS_UNANCHORED_CIRCULAR
    );
    assert_eq!(
        GenesisAnchor::verify_and_anchor(
            *anchor.stage0_c89_blake3(),
            *anchor.verus_pcc_self_blake3(),
            [0u8; 32],
        )
        .expect_err("all-zero Lean digest must fail closed")
        .code,
        E_OUROBOROS_UNANCHORED_CIRCULAR
    );

    let foreign_anchor = GenesisAnchor::verify_and_anchor([0x11u8; 32], [0x22u8; 32], [0x33u8; 32])
        .expect("distinct non-zero anchor");
    let (valid_gen2_env, valid_gen2_for_foreign) = make_v_blake3_node(
        b3_ids,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&foreign_anchor, valid_gen2_for_foreign)
            .expect_err("mismatched GenesisAnchor must fail closed")
            .code,
        E_OUROBOROS_UNANCHORED_CIRCULAR
    );

    // Negative Control 2: E_OUROBOROS_SPEC_ID_MISMATCH
    let mut drifted_spec_id = *spec_id;
    drifted_spec_id[0] ^= 0xFF;
    let drifted_ids = (drifted_spec_id, *contract_id, *abi_id, src.clone());
    let (_, drifted_node) = make_v_blake3_node(
        &drifted_ids,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, drifted_node)
            .expect_err("drifted spec_id must fail closed")
            .code,
        E_OUROBOROS_SPEC_ID_MISMATCH
    );

    // Negative Control 3: E_OUROBOROS_STACK_WIDENING
    let (_, widened_stack_node) = make_v_blake3_node(
        b3_ids,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes + 8,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, widened_stack_node)
            .expect_err("stack widening must fail closed")
            .code,
        E_OUROBOROS_STACK_WIDENING
    );

    // Negative Control 4: E_OUROBOROS_CT_DOWNGRADE
    let (_, ct_down_node) = make_v_blake3_node(
        b3_ids,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level - 1,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, ct_down_node)
            .expect_err("CT downgrade must fail closed")
            .code,
        E_OUROBOROS_CT_DOWNGRADE
    );

    // Negative Control 5: E_OUROBOROS_STEP_REGRESSION
    let (_, step_reg_node) = make_v_blake3_node(
        b3_ids,
        2,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN1_STEPS + 1,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, step_reg_node)
            .expect_err("step regression must fail closed")
            .code,
        E_OUROBOROS_STEP_REGRESSION
    );

    // Negative Control 6: E_OUROBOROS_NON_NPKG_V3_CONTAINER
    let mut non_v3_env = valid_gen2_env.clone();
    non_v3_env[0..8].copy_from_slice(b"NPKG\x02\x00\x00\x00");
    assert_eq!(
        OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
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
        .expect_err("non-.npkg v3 container must fail closed")
        .code,
        E_OUROBOROS_NON_NPKG_V3_CONTAINER
    );

    // Negative Control 7: E_OUROBOROS_UNBOUND_CODE
    assert_eq!(
        OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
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
        .expect_err("unbound code must fail closed")
        .code,
        E_OUROBOROS_UNBOUND_CODE
    );

    // Negative Control 8: E_OUROBOROS_FOUR_WAY_DIVERGENCE
    let mut diverged = FourWayParityDigests::canonical_agreeing(&anchor, &dag);
    diverged.wasm32_nssa_verdict_blake3[31] ^= 0x01;
    assert_eq!(
        OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &dag, diverged)
            .expect_err("4-way verdict divergence must fail closed")
            .code,
        E_OUROBOROS_FOUR_WAY_DIVERGENCE
    );

    // Negative Control 9: E_OUROBOROS_GENERATION_REGRESSION (replay Gen-1 and skip Gen-1 -> Gen-3)
    let (_, replay_gen1_node) = make_v_blake3_node(
        b3_ids,
        1,
        OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN2_STEPS,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, replay_gen1_node)
            .expect_err("non-increasing generation must fail closed")
            .code,
        E_OUROBOROS_GENERATION_REGRESSION
    );

    let (_, skip_gen3_node) = make_v_blake3_node(
        b3_ids,
        3,
        OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN3_STEPS,
        b3_spec.gen1_ct_level,
    );
    assert_eq!(
        dag.hotswap_node_zero_reproof(&anchor, skip_gen3_node)
            .expect_err("generation skip Gen-1 -> Gen-3 must fail closed via Verus")
            .code,
        E_OUROBOROS_GENERATION_REGRESSION
    );

    // Negative Control 10: Forged DAG chain composition via Verus `verify_ouroboros_dag_chain_transition`.
    let stack = dag.total_stack_bytes();
    let steps = dag.total_step_bound();
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            true,
            true,
            true,
            57,
            0,
            stack,
            stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("57-node chain must fail closed")
        .code,
        E_OUROBOROS_DAG_CHAIN_INVALID
    );
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            true,
            true,
            true,
            64,
            1,
            stack,
            stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("non-zero parent reproofs must fail closed")
        .code,
        E_OUROBOROS_DAG_CHAIN_INVALID
    );
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            false,
            true,
            true,
            64,
            0,
            stack,
            stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("unanchored forged chain must fail closed")
        .code,
        E_OUROBOROS_UNANCHORED_CIRCULAR
    );
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            true,
            true,
            true,
            64,
            0,
            stack,
            stack + 16,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("widened stack must fail closed")
        .code,
        E_OUROBOROS_STACK_WIDENING
    );
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            true,
            true,
            true,
            64,
            0,
            stack,
            stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps + 1,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("regressed steps must fail closed")
        .code,
        E_OUROBOROS_STEP_REGRESSION
    );
    assert_eq!(
        verify_ouroboros_dag_chain_transition(
            true,
            true,
            true,
            64,
            0,
            stack,
            stack,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            steps,
            steps,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            1,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .expect_err("downgraded CT level must fail closed")
        .code,
        E_OUROBOROS_CT_DOWNGRADE
    );

    // Negative Control 11: Mismatched 3-ISA roots, duplicate ISA wire IDs, and empty slices.
    let root_spec = *dag.node("v_admit_root").expect("v_admit_root").spec_id();
    let mut bad_root_spec = root_spec;
    bad_root_spec[0] ^= 0x80;

    for bad_slices in [
        OuroborosMultiIsaSliceInput {
            x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
            aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
            x86_code_slice: b"\x31\xc0\xc3",
            aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
            x86_spec_id: root_spec,
            aarch64_spec_id: bad_root_spec,
            riscv64_spec_id: root_spec,
        },
        OuroborosMultiIsaSliceInput {
            x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
            aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
            x86_code_slice: b"\x31\xc0\xc3",
            aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
            x86_spec_id: root_spec,
            aarch64_spec_id: root_spec,
            riscv64_spec_id: bad_root_spec,
        },
        OuroborosMultiIsaSliceInput {
            x86_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
            x86_code_slice: b"\x31\xc0\xc3",
            aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
            x86_spec_id: root_spec,
            aarch64_spec_id: root_spec,
            riscv64_spec_id: root_spec,
        },
        OuroborosMultiIsaSliceInput {
            x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
            aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
            riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
            x86_code_slice: b"\x31\xc0\xc3",
            aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            riscv64_code_slice: &[],
            x86_spec_id: root_spec,
            aarch64_spec_id: root_spec,
            riscv64_spec_id: root_spec,
        },
    ] {
        assert_eq!(
            dag.verify_multi_isa_fat_parity(&anchor, &bad_slices)
                .expect_err("invalid 3-ISA slice input must fail closed")
                .code,
            E_OUROBOROS_MULTI_ISA_PARITY_INVALID
        );
    }

    // Negative Control 12: Missing canonical node & duplicate-node substitution in 64-node DAG.
    for omitted_node in [
        "v_os_linear_ring",
        "v_os_cafs_engine",
        "v_os_sip_exec",
        "v_os_mesh_proto",
        "v_os_net_frame",
        "v_os_kv_engine",
        "v_os_virtio_blk",
        "v_os_shell_parse",
        "v_os_blake3_auth",
        "v_os_smp_sched",
        "v_crypto_adler32_swar",
        "v_pqc_mldsa87_ntt",
        "v_pqc_mlkem1024_ntt",
        "v_crypto_pqtls13_hs",
        "v_fleet_mesh_drop",
        "v_gate_mcp_egress",
        "v_pqc_mldsa87_poly",
        "v_pqc_mlkem1024_poly",
        "v_crypto_rfc8439_ct",
        "v_data_relptr_arena",
        "v_graph_csr_bfs",
        "v_nssa2_ring_tx",
        "v_pqc_mldsa87_ntt_fast",
        "v_pqc_mlkem1024_ntt_fast",
        "v_nssa2_gemv_q4",
        "v_nssa2_pvh_kv_slab",
        "v_nssa2_pvh_net_frame",
        "v_nssa2_resp_router",
        "v_os_aspen_bridge",
        "v_os_pku_switch",
        "v_os_pvh_vmm",
        "v_os_gpu_dispatch",
        "v_os_ucan_attenuate",
        "v_os_lms_revoke",
    ] {
        let (mut missing_one_nodes, _) = build_gen1_nodes_from_real_kernels(&sources);
        missing_one_nodes.retain(|n| n.node_id() != omitted_node);
        assert_eq!(missing_one_nodes.len(), 63);
        assert_eq!(
            OuroborosDagSnapshot::assemble(&anchor, missing_one_nodes)
                .expect_err("63-node DAG missing canonical node must fail closed")
                .code,
            E_OUROBOROS_DAG_TOPOLOGY_INVALID
        );
    }

    let (mut dup_instead_of_resp_router, _) = build_gen1_nodes_from_real_kernels(&sources);
    dup_instead_of_resp_router.retain(|n| n.node_id() != "v_nssa2_resp_router");
    let (_, dup_b3_node) = make_v_blake3_node(
        b3_ids,
        1,
        OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN1_STEPS,
        b3_spec.gen1_ct_level,
    );
    dup_instead_of_resp_router.push(dup_b3_node);
    assert_eq!(dup_instead_of_resp_router.len(), 64);
    assert_eq!(
        OuroborosDagSnapshot::assemble(&anchor, dup_instead_of_resp_router)
            .expect_err("duplicate node omitting v_nssa2_resp_router must fail closed")
            .code,
        E_OUROBOROS_DAG_TOPOLOGY_INVALID
    );

    // Negative Control 13: Live Verus `verify_ouroboros_manifest_merkle_root` & store wrapper.
    let live_root = *dag.root_merkle_blake3();
    let mut forged_root = live_root;
    forged_root[31] ^= 0x01;

    let valid_root_w = verify_ouroboros_manifest_root(64, live_root, live_root, true)
        .expect("exact 64-node admitted manifest root must verify via Verus");
    assert_eq!(&valid_root_w, dag.manifest_root_witness());
    assert_eq!(valid_root_w.node_count(), 64);
    assert_eq!(valid_root_w.min_required_nodes(), 64);
    assert_eq!(valid_root_w.root_merkle_blake3(), live_root);
    assert!(valid_root_w.all_nodes_admitted());

    assert_eq!(
        verify_ouroboros_manifest_root(64, live_root, forged_root, true)
            .expect_err("forged manifest root must fail closed")
            .code,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );
    assert_eq!(
        verify_ouroboros_manifest_root(63, live_root, live_root, true)
            .expect_err("63-node manifest root must fail closed")
            .code,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );
    assert_eq!(
        verify_ouroboros_manifest_root(64, live_root, live_root, false)
            .expect_err("unadmitted nodes manifest root must fail closed")
            .code,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );
    assert_eq!(
        verify_ouroboros_manifest_root(64, [0u8; 32], [0u8; 32], true)
            .expect_err("all-zero manifest root must fail closed")
            .code,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );

    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 64, 64, live_root, forged_root, true),
        Err(OuroborosBindingError::ManifestMerkleRootMismatch)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 63, 64, live_root, live_root, true),
        Err(OuroborosBindingError::ManifestInsufficientNodes)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 65, 64, live_root, live_root, true),
        Err(OuroborosBindingError::ManifestNodeCountMismatch)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 64, 64, live_root, live_root, false),
        Err(OuroborosBindingError::ManifestNodesNotAdmitted)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 64, 0, live_root, live_root, true),
        Err(OuroborosBindingError::ManifestMinNodesZero)
    );
}
