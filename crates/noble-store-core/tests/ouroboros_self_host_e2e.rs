#![cfg(feature = "std")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use noble_verify_ext::ouroboros_binding_core::{
    verify_ouroboros_manifest_merkle_root, OuroborosBindingError, OUROBOROS_ISA_WIRE_AARCH64,
    OUROBOROS_ISA_WIRE_RISCV64, OUROBOROS_ISA_WIRE_X86_AVX2, OUROBOROS_MULTI_ISA_COUNT,
};
use noble_store_core::ouroboros_store::{
    bootstrap_canonical_ouroboros_deployment, bootstrap_canonical_ouroboros_gen10_deployment,
    bootstrap_canonical_ouroboros_gen11_deployment, bootstrap_canonical_ouroboros_gen12_deployment,
    bootstrap_canonical_ouroboros_gen13_deployment,
    bootstrap_canonical_ouroboros_gen4_deployment, bootstrap_canonical_ouroboros_gen5_deployment,
    bootstrap_canonical_ouroboros_gen6_deployment, bootstrap_canonical_ouroboros_gen7_deployment,
    bootstrap_canonical_ouroboros_gen8_deployment, bootstrap_canonical_ouroboros_gen9_deployment,
    bootstrap_canonical_ouroboros_multigen_deployment, build_npkg_v3_cas_envelope,
    canonical_node_spec, derive_node_4layer_identities, verify_ouroboros_dag_chain_transition,
    verify_ouroboros_manifest_and_blobs, verify_ouroboros_manifest_root, FourWayParityDigests,
    GenesisAnchor, OuroborosDagSnapshot, OuroborosFixedPointReceipt, OuroborosMultiIsaSliceInput,
    OuroborosNodeEnvelopeInput, OuroborosStoreNode, E_OUROBOROS_CT_DOWNGRADE,
    E_OUROBOROS_DAG_CHAIN_INVALID, E_OUROBOROS_DAG_TOPOLOGY_INVALID,
    E_OUROBOROS_FOUR_WAY_DIVERGENCE, E_OUROBOROS_GENERATION_REGRESSION,
    E_OUROBOROS_MANIFEST_ROOT_INVALID, E_OUROBOROS_MANIFEST_TAMPERED,
    E_OUROBOROS_MULTI_ISA_PARITY_INVALID, E_OUROBOROS_NON_NPKG_V3_CONTAINER,
    E_OUROBOROS_SPEC_ID_MISMATCH, E_OUROBOROS_STACK_WIDENING, E_OUROBOROS_STEP_REGRESSION,
    E_OUROBOROS_UNANCHORED_CIRCULAR, E_OUROBOROS_UNBOUND_CODE, NPKG_V3_CONTAINER_MAGIC,
    OUROBOROS_CANONICAL_NODES, OUROBOROS_DAG_MAX_STACK_BUDGET, OUROBOROS_DAG_MIN_CT_LEVEL,
    OUROBOROS_STORE_TCB_NODE_COUNT, OUROBOROS_SUPPORTED_ISAS,
    OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN10_STEPS,
    OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN11_STEPS,
    OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN12_STEPS,
    OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN13_STEPS,
    OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN1_STEPS,
    OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN2_STEPS,
    OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN3_STEPS,
    OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN4_STEPS,
    OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN5_STEPS,
    OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN6_STEPS,
    OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN7_STEPS,
    OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN8_STEPS,
    OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES, OUROBOROS_V_BLAKE3_GEN9_STEPS,
};

fn load_real_repo_nssa_kernels() -> BTreeMap<String, Vec<u8>> {
    let embedded: [(&str, &[u8]); OUROBOROS_STORE_TCB_NODE_COUNT] = [
        ("v_blake3", include_bytes!("../../../kernels/crypto/blake3_compress.nssa").as_slice()),
        ("v_lms_hss", include_bytes!("../../../kernels/crypto/lms_verify.nssa").as_slice()),
        ("v_elf_npkg_parse", include_bytes!("../../../kernels/fleet/mantle_seal_verify.nssa").as_slice()),
        ("v_nld1_bind", include_bytes!("../../../kernels/crypto/lms_ct_root_eq.nssa").as_slice()),
        ("v_cic_kernel", include_bytes!("../../../kernels/gatekeeper/agent_eval_admit.nssa").as_slice()),
        ("v_admit_root", include_bytes!("../../../kernels/fleet/rising_tide_promotion_gate.nssa").as_slice()),
        ("noble_alpha_hash_prep", include_bytes!("../../../kernels/dogfood/noble_alpha_hash_prep.nssa").as_slice()),
        ("tv_cfg_regalloc", include_bytes!("../../../kernels/verify/tv_cfg_regalloc.nssa").as_slice()),
        ("tv_peephole_equiv", include_bytes!("../../../kernels/verify/tv_peephole_equiv.nssa").as_slice()),
        ("tv_dag_link", include_bytes!("../../../kernels/verify/tv_nsto_dag_link.nssa").as_slice()),
        ("v_blake3_tree", include_bytes!("../../../kernels/crypto/blake3_streaming_tree.nssa").as_slice()),
        ("v_lms_ct_eq", include_bytes!("../../../kernels/crypto/lms_ct_root_eq.nssa").as_slice()),
        ("tv_autovec_equiv", include_bytes!("../../../kernels/verify/tv_autovec_equiv.nssa").as_slice()),
        ("noble_hygiene_scan", include_bytes!("../../../kernels/dogfood/noble_hygiene_scan.nssa").as_slice()),
        ("v_lms_verify", include_bytes!("../../../kernels/crypto/lms_verify.nssa").as_slice()),
        ("v_blake3_compress", include_bytes!("../../../kernels/crypto/blake3_compress.nssa").as_slice()),
        ("v_mantle_seal", include_bytes!("../../../kernels/fleet/mantle_seal_verify.nssa").as_slice()),
        ("v_alpha_hash_prep", include_bytes!("../../../kernels/dogfood/noble_alpha_hash_prep.nssa").as_slice()),
        ("v_aead_chacha20", include_bytes!("../../../kernels/crypto/chacha20_poly1305_aead.nssa").as_slice()),
        ("v_mldsa87_verify", include_bytes!("../../../kernels/crypto/ml_dsa87_verify_gate.nssa").as_slice()),
        ("v_agent_eval_admit", include_bytes!("../../../kernels/gatekeeper/agent_eval_admit.nssa").as_slice()),
        ("v_rising_tide_gate", include_bytes!("../../../kernels/fleet/rising_tide_promotion_gate.nssa").as_slice()),
        ("v_mlkem1024_ct", include_bytes!("../../../kernels/crypto/mlkem1024_ct_select.nssa").as_slice()),
        ("v_poly1305_mac", include_bytes!("../../../kernels/crypto/poly1305_mac.nssa").as_slice()),
        ("v_aspen_quorum", include_bytes!("../../../kernels/fleet/aspen_quorum_auth.nssa").as_slice()),
        ("v_mcp_egress", include_bytes!("../../../kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa").as_slice()),
        ("v_keccak_f1600", include_bytes!("../../../kernels/crypto/keccak_f1600.nssa").as_slice()),
        ("v_chacha20_block", include_bytes!("../../../kernels/crypto/chacha20_block.nssa").as_slice()),
        ("v_rescue_guard", include_bytes!("../../../kernels/fleet/onixos_rescue_guard.nssa").as_slice()),
        ("v_os_cap_arena", include_bytes!("../../../kernels/os/os_cap_arena.nssa").as_slice()),
        ("v_os_linear_ring", include_bytes!("../../../kernels/os/os_linear_ring.nssa").as_slice()),
        ("v_os_cafs_engine", include_bytes!("../../../kernels/os/os_cafs_engine.nssa").as_slice()),
        ("v_os_sip_exec", include_bytes!("../../../kernels/os/os_sip_exec.nssa").as_slice()),
        ("v_os_mesh_proto", include_bytes!("../../../kernels/os/os_mesh_proto.nssa").as_slice()),
        ("v_os_net_frame", include_bytes!("../../../kernels/os/os_net_frame.nssa").as_slice()),
        ("v_os_kv_engine", include_bytes!("../../../kernels/os/os_kv_engine.nssa").as_slice()),
        ("v_os_virtio_blk", include_bytes!("../../../kernels/os/os_virtio_blk_ring.nssa").as_slice()),
        ("v_os_shell_parse", include_bytes!("../../../kernels/os/os_shell_parse.nssa").as_slice()),
        ("v_os_blake3_auth", include_bytes!("../../../kernels/os/os_blake3_auth.nssa").as_slice()),
        ("v_os_smp_sched", include_bytes!("../../../kernels/os/os_smp_sched.nssa").as_slice()),
        ("v_crypto_adler32_swar", include_bytes!("../../../kernels/crypto/adler32_swar.nssa").as_slice()),
        ("v_pqc_mldsa87_ntt", include_bytes!("../../../kernels/crypto/ml_dsa87_ntt.nssa").as_slice()),
        ("v_pqc_mlkem1024_ntt", include_bytes!("../../../kernels/crypto/mlkem1024_ntt.nssa").as_slice()),
        ("v_crypto_pqtls13_hs", include_bytes!("../../../kernels/crypto/pq_tls13_record_handshake.nssa").as_slice()),
        ("v_fleet_mesh_drop", include_bytes!("../../../kernels/fleet/onix_mesh_drop_fsm.nssa").as_slice()),
        ("v_gate_mcp_egress", include_bytes!("../../../kernels/gatekeeper/mcp_egress_filter.nssa").as_slice()),
        ("v_pqc_mldsa87_poly", include_bytes!("../../../kernels/crypto/ml_dsa87_poly.nssa").as_slice()),
        ("v_pqc_mlkem1024_poly", include_bytes!("../../../kernels/crypto/mlkem1024_poly.nssa").as_slice()),
        ("v_crypto_rfc8439_ct", include_bytes!("../../../kernels/crypto/rfc8439_ct_verify.nssa").as_slice()),
        ("v_data_relptr_arena", include_bytes!("../../../kernels/data/packed_relptr_arena.nssa").as_slice()),
        ("v_graph_csr_bfs", include_bytes!("../../../kernels/graph/csr_bfs_checkfree.nssa").as_slice()),
        ("v_nssa2_ring_tx", include_bytes!("../../../kernels/nssa2/counter_ring_tx.nssa").as_slice()),
        ("v_pqc_mldsa87_ntt_fast", include_bytes!("../../../kernels/crypto/ml_dsa87_ntt_fast.nssa").as_slice()),
        ("v_pqc_mlkem1024_ntt_fast", include_bytes!("../../../kernels/crypto/mlkem1024_ntt_fast.nssa").as_slice()),
        ("v_nssa2_gemv_q4", include_bytes!("../../../kernels/nssa2/gemv_int8_q4_dot.nssa").as_slice()),
        ("v_nssa2_pvh_kv_slab", include_bytes!("../../../kernels/nssa2/pvh_kv_slab.nssa").as_slice()),
        ("v_nssa2_pvh_net_frame", include_bytes!("../../../kernels/nssa2/pvh_net_frame.nssa").as_slice()),
        ("v_nssa2_resp_router", include_bytes!("../../../kernels/nssa2/resp_cmd_router.nssa").as_slice()),
        ("v_os_aspen_bridge", include_bytes!("../../../kernels/os/os_gossip_peer.nssa").as_slice()),
        ("v_os_pku_switch", include_bytes!("../../../kernels/os/os_cont_suspend.nssa").as_slice()),
        ("v_os_pvh_vmm", include_bytes!("../../../kernels/os/os_pure_kernel.nssa").as_slice()),
        ("v_os_gpu_dispatch", include_bytes!("../../../kernels/os/os_gpu_compositor_auth.nssa").as_slice()),
        ("v_os_ucan_attenuate", include_bytes!("../../../kernels/os/os_wasi_cap_bridge.nssa").as_slice()),
        ("v_os_lms_revoke", include_bytes!("../../../kernels/os/os_sandbox_policy.nssa").as_slice()),
    ];
    let mut sources = BTreeMap::new();
    for (node_id, bytes) in embedded {
        assert!(!bytes.is_empty(), "real .nssa kernel for `{node_id}` must be non-empty");
        sources.insert(node_id.to_string(), bytes.to_vec());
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
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    // Verify Verus topological ordering across all 64 nodes:
    // - `v_blake3 < v_blake3_tree < v_os_cafs_engine < v_os_kv_engine < v_os_shell_parse < v_admit_root`
    // - `v_blake3 < v_blake3_compress < v_alpha_hash_prep < v_admit_root`
    // - `v_blake3_compress < v_os_blake3_auth < v_admit_root`
    // - `v_blake3 < v_keccak_f1600 < v_pqc_mldsa87_ntt < v_admit_root`
    // - `v_blake3 < v_keccak_f1600 < v_pqc_mlkem1024_ntt < v_crypto_pqtls13_hs < v_admit_root`
    // - `v_blake3 < v_crypto_adler32_swar < v_admit_root`
    // - `v_blake3 < v_aead_chacha20 < v_chacha20_block < v_admit_root`
    // - `v_blake3 < v_aead_chacha20 < v_agent_eval_admit < v_mcp_egress < v_gate_mcp_egress < v_admit_root`
    // - `v_aead_chacha20 < v_poly1305_mac < v_crypto_pqtls13_hs < v_admit_root`
    // - `v_aead_chacha20 < v_poly1305_mac < v_mcp_egress < v_admit_root`
    // - `v_cic_kernel < v_agent_eval_admit < v_os_cap_arena < v_os_linear_ring < v_os_sip_exec < v_os_mesh_proto < v_os_net_frame < v_admit_root`
    // - `v_os_mesh_proto < v_fleet_mesh_drop < v_admit_root`
    // - `v_os_linear_ring < v_os_cafs_engine < v_os_virtio_blk < v_admit_root`
    // - `v_os_mesh_proto < v_os_blake3_auth < v_admit_root`
    // - `v_os_cap_arena < v_os_sip_exec < v_os_smp_sched < v_admit_root`
    // - `v_aead_chacha20 < v_os_mesh_proto < v_admit_root`
    // - `v_lms_hss < v_lms_ct_eq < v_lms_verify < v_admit_root`
    // - `v_lms_ct_eq < v_mlkem1024_ct < v_pqc_mlkem1024_ntt < v_crypto_pqtls13_hs < v_admit_root`
    // - `v_lms_ct_eq < v_mlkem1024_ct < v_aspen_quorum < v_fleet_mesh_drop < v_admit_root`
    // - `v_lms_ct_eq < v_mlkem1024_ct < v_aspen_quorum < v_rescue_guard < v_admit_root`
    // - `v_lms_ct_eq < v_mldsa87_verify < v_pqc_mldsa87_ntt < v_admit_root`
    // - `v_lms_ct_eq < v_mldsa87_verify < v_rising_tide_gate < v_aspen_quorum < v_rescue_guard < v_admit_root`
    // - `v_elf_npkg_parse < v_mantle_seal < v_rising_tide_gate < v_aspen_quorum < v_rescue_guard < v_admit_root`
    // - all 51 verifier waist sub-nodes precede `v_admit_root`
    // - `v_admit_root` precedes all 6 self-hosted compiler/store validators.
    let topo = dag.topological_order();
    let pos = |id: &str| topo.iter().position(|n| n == id).expect("node in topo");
    let root_pos = pos("v_admit_root");
    assert!(pos("v_blake3") < pos("v_blake3_tree"));
    assert!(pos("v_blake3_tree") < pos("v_os_cafs_engine"));
    assert!(pos("v_blake3") < pos("v_blake3_compress"));
    assert!(pos("v_blake3_compress") < pos("v_os_blake3_auth"));
    assert!(pos("v_blake3") < pos("v_keccak_f1600"));
    assert!(pos("v_blake3_compress") < pos("v_alpha_hash_prep"));
    assert!(pos("v_blake3") < pos("v_aead_chacha20"));
    assert!(pos("v_aead_chacha20") < pos("v_chacha20_block"));
    assert!(pos("v_aead_chacha20") < pos("v_agent_eval_admit"));
    assert!(pos("v_aead_chacha20") < pos("v_poly1305_mac"));
    assert!(pos("v_aead_chacha20") < pos("v_os_mesh_proto"));
    assert!(pos("v_poly1305_mac") < pos("v_mcp_egress"));
    assert!(pos("v_agent_eval_admit") < pos("v_mcp_egress"));
    assert!(pos("v_cic_kernel") < pos("v_agent_eval_admit"));
    assert!(pos("v_cic_kernel") < pos("v_os_cap_arena"));
    assert!(pos("v_agent_eval_admit") < pos("v_os_cap_arena"));
    assert!(pos("v_os_cap_arena") < pos("v_os_linear_ring"));
    assert!(pos("v_os_linear_ring") < pos("v_os_cafs_engine"));
    assert!(pos("v_os_cap_arena") < pos("v_os_sip_exec"));
    assert!(pos("v_os_linear_ring") < pos("v_os_sip_exec"));
    assert!(pos("v_os_sip_exec") < pos("v_os_mesh_proto"));
    assert!(pos("v_os_linear_ring") < pos("v_os_net_frame"));
    assert!(pos("v_os_mesh_proto") < pos("v_os_net_frame"));
    assert!(pos("v_os_cap_arena") < pos("v_os_kv_engine"));
    assert!(pos("v_os_cafs_engine") < pos("v_os_kv_engine"));
    assert!(pos("v_os_linear_ring") < pos("v_os_virtio_blk"));
    assert!(pos("v_os_cafs_engine") < pos("v_os_virtio_blk"));
    assert!(pos("v_os_sip_exec") < pos("v_os_shell_parse"));
    assert!(pos("v_os_kv_engine") < pos("v_os_shell_parse"));
    assert!(pos("v_os_mesh_proto") < pos("v_os_blake3_auth"));
    assert!(pos("v_os_cap_arena") < pos("v_os_smp_sched"));
    assert!(pos("v_os_sip_exec") < pos("v_os_smp_sched"));
    assert!(pos("v_lms_hss") < pos("v_lms_ct_eq"));
    assert!(pos("v_lms_ct_eq") < pos("v_lms_verify"));
    assert!(pos("v_lms_ct_eq") < pos("v_mldsa87_verify"));
    assert!(pos("v_lms_ct_eq") < pos("v_mlkem1024_ct"));
    assert!(pos("v_mlkem1024_ct") < pos("v_aspen_quorum"));
    assert!(pos("v_mldsa87_verify") < pos("v_rising_tide_gate"));
    assert!(pos("v_elf_npkg_parse") < pos("v_mantle_seal"));
    assert!(pos("v_mantle_seal") < pos("v_rising_tide_gate"));
    assert!(pos("v_rising_tide_gate") < pos("v_aspen_quorum"));
    assert!(pos("v_rising_tide_gate") < pos("v_rescue_guard"));
    assert!(pos("v_aspen_quorum") < pos("v_rescue_guard"));
    assert!(pos("v_blake3") < pos("v_crypto_adler32_swar"));
    assert!(pos("v_mldsa87_verify") < pos("v_pqc_mldsa87_ntt"));
    assert!(pos("v_keccak_f1600") < pos("v_pqc_mldsa87_ntt"));
    assert!(pos("v_mlkem1024_ct") < pos("v_pqc_mlkem1024_ntt"));
    assert!(pos("v_keccak_f1600") < pos("v_pqc_mlkem1024_ntt"));
    assert!(pos("v_pqc_mlkem1024_ntt") < pos("v_crypto_pqtls13_hs"));
    assert!(pos("v_aead_chacha20") < pos("v_crypto_pqtls13_hs"));
    assert!(pos("v_poly1305_mac") < pos("v_crypto_pqtls13_hs"));
    assert!(pos("v_os_mesh_proto") < pos("v_fleet_mesh_drop"));
    assert!(pos("v_aspen_quorum") < pos("v_fleet_mesh_drop"));
    assert!(pos("v_mcp_egress") < pos("v_gate_mcp_egress"));
    assert!(pos("v_agent_eval_admit") < pos("v_gate_mcp_egress"));
    assert!(pos("v_pqc_mldsa87_ntt") < pos("v_pqc_mldsa87_poly"));
    assert!(pos("v_mldsa87_verify") < pos("v_pqc_mldsa87_poly"));
    assert!(pos("v_pqc_mlkem1024_ntt") < pos("v_pqc_mlkem1024_poly"));
    assert!(pos("v_mlkem1024_ct") < pos("v_pqc_mlkem1024_poly"));
    assert!(pos("v_aead_chacha20") < pos("v_crypto_rfc8439_ct"));
    assert!(pos("v_poly1305_mac") < pos("v_crypto_rfc8439_ct"));
    assert!(pos("v_os_cap_arena") < pos("v_data_relptr_arena"));
    assert!(pos("v_os_kv_engine") < pos("v_data_relptr_arena"));
    assert!(pos("v_data_relptr_arena") < pos("v_graph_csr_bfs"));
    assert!(pos("v_os_cap_arena") < pos("v_graph_csr_bfs"));
    assert!(pos("v_os_linear_ring") < pos("v_nssa2_ring_tx"));
    assert!(pos("v_os_kv_engine") < pos("v_nssa2_ring_tx"));
    assert!(pos("v_pqc_mldsa87_ntt") < pos("v_pqc_mldsa87_ntt_fast"));
    assert!(pos("v_mldsa87_verify") < pos("v_pqc_mldsa87_ntt_fast"));
    assert!(pos("v_pqc_mlkem1024_ntt") < pos("v_pqc_mlkem1024_ntt_fast"));
    assert!(pos("v_mlkem1024_ct") < pos("v_pqc_mlkem1024_ntt_fast"));
    assert!(pos("v_data_relptr_arena") < pos("v_nssa2_gemv_q4"));
    assert!(pos("v_os_cap_arena") < pos("v_nssa2_gemv_q4"));
    assert!(pos("v_os_kv_engine") < pos("v_nssa2_pvh_kv_slab"));
    assert!(pos("v_os_cap_arena") < pos("v_nssa2_pvh_kv_slab"));
    assert!(pos("v_os_net_frame") < pos("v_nssa2_pvh_net_frame"));
    assert!(pos("v_os_linear_ring") < pos("v_nssa2_pvh_net_frame"));
    assert!(pos("v_nssa2_pvh_kv_slab") < pos("v_nssa2_resp_router"));
    assert!(pos("v_nssa2_pvh_net_frame") < pos("v_nssa2_resp_router"));
    assert!(pos("v_aspen_quorum") < pos("v_os_aspen_bridge"));
    assert!(pos("v_os_mesh_proto") < pos("v_os_aspen_bridge"));
    assert!(pos("v_os_cap_arena") < pos("v_os_pku_switch"));
    assert!(pos("v_os_sip_exec") < pos("v_os_pku_switch"));
    assert!(pos("v_os_virtio_blk") < pos("v_os_pvh_vmm"));
    assert!(pos("v_os_smp_sched") < pos("v_os_pvh_vmm"));
    assert!(pos("v_os_cap_arena") < pos("v_os_gpu_dispatch"));
    assert!(pos("v_os_linear_ring") < pos("v_os_gpu_dispatch"));
    assert!(pos("v_os_cap_arena") < pos("v_os_ucan_attenuate"));
    assert!(pos("v_os_blake3_auth") < pos("v_os_ucan_attenuate"));
    assert!(pos("v_lms_verify") < pos("v_os_lms_revoke"));
    assert!(pos("v_os_blake3_auth") < pos("v_os_lms_revoke"));
    for leaf in [
        "v_blake3",
        "v_lms_hss",
        "v_elf_npkg_parse",
        "v_nld1_bind",
        "v_cic_kernel",
        "v_blake3_tree",
        "v_lms_ct_eq",
        "v_lms_verify",
        "v_blake3_compress",
        "v_mantle_seal",
        "v_alpha_hash_prep",
        "v_aead_chacha20",
        "v_mldsa87_verify",
        "v_agent_eval_admit",
        "v_rising_tide_gate",
        "v_mlkem1024_ct",
        "v_poly1305_mac",
        "v_aspen_quorum",
        "v_mcp_egress",
        "v_keccak_f1600",
        "v_chacha20_block",
        "v_rescue_guard",
        "v_os_cap_arena",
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
    assert_eq!(gen2_receipt.node_count(), 64);
    assert_eq!(gen2_receipt.hotswap_count(), 1);
    assert_eq!(gen2_receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(gen2_receipt.parent_reproofs_required(), 0);
    assert_eq!(gen2_receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen2_receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen2_receipt.manifest_root_witness(), dag.manifest_root_witness());
    assert_eq!(gen2_receipt.multi_isa_witness().isa_count(), OUROBOROS_MULTI_ISA_COUNT);
    assert!(gen2_receipt.verify_receipt_digest());

    let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node ouroboros deployment");
    assert_eq!(bundle.snapshot.root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(bundle.receipt.receipt_blake3(), gen2_receipt.receipt_blake3());
    assert_eq!(bundle.hotswap.step_reduction(), 98);
    assert_eq!(bundle.hotswap.dag_chain_witness().node_count(), 64);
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
    assert_eq!(hs2.dag_chain_witness().node_count(), 64);
    assert_eq!(hs2.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 2);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(dag.total_step_bound(), gen1_total_steps - 98 - 18);
    assert_ne!(dag.root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(hs2.old_root_merkle_blake3(), &gen2_root_merkle);
    assert_eq!(hs2.new_root_merkle_blake3(), dag.root_merkle_blake3());

    let gen3_root_merkle = *dag.root_merkle_blake3();

    // Mint & verify Gen-3 4-way OuroborosFixedPointReceipt and multi-gen bootstrap parity.
    let gen3_parity = FourWayParityDigests::canonical_agreeing(&anchor, &dag);
    let gen3_receipt = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &dag, gen3_parity)
        .expect("Gen-3 4-way fixed-point receipt must certify");
    assert!(gen3_receipt.genesis_anchored());
    assert!(gen3_receipt.self_admitted());
    assert!(gen3_receipt.four_way_parity());
    assert_eq!(gen3_receipt.node_count(), 64);
    assert_eq!(gen3_receipt.hotswap_count(), 2);
    assert_eq!(gen3_receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);
    assert_eq!(gen3_receipt.parent_reproofs_required(), 0);
    assert!(gen3_receipt.verify_receipt_digest());
    assert_ne!(gen3_receipt.receipt_blake3(), gen2_receipt.receipt_blake3());

    let multigen_bundle = bootstrap_canonical_ouroboros_multigen_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node multi-gen ouroboros deployment");
    assert_eq!(multigen_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(multigen_bundle.snapshot.hotswap_count(), 2);
    assert_eq!(multigen_bundle.receipt.receipt_blake3(), gen3_receipt.receipt_blake3());
    assert_eq!(multigen_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(multigen_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(multigen_bundle.hotswap_gen2_to_gen3.parent_reproofs_required(), 0);

    // Step 3: Chain Gen-3 (398 B / 352 steps) -> Gen-4 (384 B / 336 steps) zero-reproof hot-swap!
    let gen4_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        4,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN4_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen4_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen4_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN4_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 4,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-4 v_blake3 node verifies");

    let hs3 = dag
        .hotswap_node_zero_reproof(&anchor, gen4_node)
        .expect("O(1) Gen-3 -> Gen-4 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs3.node_id(), "v_blake3");
    assert_eq!(hs3.old_generation(), 3);
    assert_eq!(hs3.new_generation(), 4);
    assert_eq!(hs3.old_code_bytes(), 398);
    assert_eq!(hs3.new_code_bytes(), 384);
    assert_eq!(hs3.old_step_bound(), 352);
    assert_eq!(hs3.new_step_bound(), 336);
    assert_eq!(hs3.step_reduction(), 16);
    assert_eq!(hs3.parent_reproofs_required(), 0);
    assert_eq!(hs3.dag_chain_witness().node_count(), 64);
    assert_eq!(hs3.dag_chain_witness().total_steps(), gen1_total_steps - 98 - 18 - 16);
    assert_eq!(hs3.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs3.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 3);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(dag.total_step_bound(), gen1_total_steps - 98 - 18 - 16);
    assert_ne!(dag.root_merkle_blake3(), &gen3_root_merkle);
    assert_eq!(hs3.old_root_merkle_blake3(), &gen3_root_merkle);
    assert_eq!(hs3.new_root_merkle_blake3(), dag.root_merkle_blake3());

    let gen4_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-4 3-ISA (x86_64, aarch64, riscv64) fat parity through Verus OuroborosMultiIsaWitness.
    let gen4_bundle = bootstrap_canonical_ouroboros_gen4_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-4 ouroboros deployment");
    assert_eq!(gen4_bundle.snapshot.node_count(), 64);
    assert_eq!(gen4_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen4_bundle.snapshot.hotswap_count(), 3);
    assert_eq!(gen4_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen4_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen4_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen4_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen4_bundle.hotswap_gen3_to_gen4.parent_reproofs_required(), 0);
    assert_eq!(gen4_bundle.receipt.node_count(), 64);
    assert_eq!(gen4_bundle.receipt.hotswap_count(), 3);
    assert_eq!(gen4_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen4_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen4_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen4_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen4_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen4_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen4_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen4_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen4_bundle.receipt.multi_isa_witness(),
        gen4_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen4_bundle.receipt.verify_receipt_digest());

    let verified_gen4 =
        verify_ouroboros_manifest_and_blobs(&gen4_bundle.manifest, &gen4_bundle.cas_blobs)
            .expect("Gen-4 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen4.receipt.receipt_blake3(),
        gen4_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen4.snapshot.hotswap_count(), 3);
    assert_eq!(verified_gen4.receipt.hotswap_count(), 3);
    assert_eq!(verified_gen4.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen4.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(verified_gen4.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen4.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Step 4: Chain Gen-4 (384 B / 336 steps) -> Gen-5 (368 B / 320 steps) zero-reproof hot-swap!
    let gen5_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        5,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN5_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen5_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen5_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN5_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 5,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-5 v_blake3 node verifies");

    let hs4 = dag
        .hotswap_node_zero_reproof(&anchor, gen5_node)
        .expect("O(1) Gen-4 -> Gen-5 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs4.node_id(), "v_blake3");
    assert_eq!(hs4.old_generation(), 4);
    assert_eq!(hs4.new_generation(), 5);
    assert_eq!(hs4.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES);
    assert_eq!(hs4.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES);
    assert_eq!(hs4.old_step_bound(), OUROBOROS_V_BLAKE3_GEN4_STEPS);
    assert_eq!(hs4.new_step_bound(), OUROBOROS_V_BLAKE3_GEN5_STEPS);
    assert_eq!(hs4.step_reduction(), 16);
    assert_eq!(hs4.parent_reproofs_required(), 0);
    assert_eq!(hs4.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs4.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16
    );
    assert_eq!(hs4.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs4.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 4);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(dag.total_step_bound(), gen1_total_steps - 98 - 18 - 16 - 16);
    assert_ne!(dag.root_merkle_blake3(), &gen4_root_merkle);
    assert_eq!(hs4.old_root_merkle_blake3(), &gen4_root_merkle);
    assert_eq!(hs4.new_root_merkle_blake3(), dag.root_merkle_blake3());

    let gen5_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-5 bootstrap across all 64 nodes with 3-ISA Verus parity.
    let gen5_bundle = bootstrap_canonical_ouroboros_gen5_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-5 ouroboros deployment");
    assert_eq!(gen5_bundle.snapshot.node_count(), 64);
    assert_eq!(gen5_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen5_bundle.snapshot.hotswap_count(), 4);
    assert_eq!(gen5_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen5_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen5_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen5_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen5_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen5_bundle.hotswap_gen4_to_gen5.old_generation(), 4);
    assert_eq!(gen5_bundle.hotswap_gen4_to_gen5.new_generation(), 5);
    assert_eq!(gen5_bundle.hotswap_gen4_to_gen5.parent_reproofs_required(), 0);
    assert_eq!(gen5_bundle.hotswap_gen4_to_gen5.dag_chain_witness().node_count(), 64);
    assert_eq!(gen5_bundle.receipt.node_count(), 64);
    assert_eq!(gen5_bundle.receipt.hotswap_count(), 4);
    assert_eq!(gen5_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen5_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen5_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen5_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen5_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen5_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen5_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen5_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen5_bundle.receipt.multi_isa_witness(),
        gen5_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen5_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen5_bundle.receipt.receipt_blake3(),
        gen4_bundle.receipt.receipt_blake3()
    );

    let verified_gen5 =
        verify_ouroboros_manifest_and_blobs(&gen5_bundle.manifest, &gen5_bundle.cas_blobs)
            .expect("Gen-5 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen5.receipt.receipt_blake3(),
        gen5_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen5.snapshot.node_count(), 64);
    assert_eq!(verified_gen5.snapshot.hotswap_count(), 4);
    assert_eq!(verified_gen5.receipt.hotswap_count(), 4);
    assert_eq!(verified_gen5.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen5.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(verified_gen5.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen5.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Step 5: Chain Gen-5 (368 B / 320 steps) -> Gen-6 (352 B / 304 steps) zero-reproof hot-swap!
    let gen6_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        6,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN6_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen6_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen6_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN6_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 6,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-6 v_blake3 node verifies");

    let hs5 = dag
        .hotswap_node_zero_reproof(&anchor, gen6_node)
        .expect("O(1) Gen-5 -> Gen-6 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs5.node_id(), "v_blake3");
    assert_eq!(hs5.old_generation(), 5);
    assert_eq!(hs5.new_generation(), 6);
    assert_eq!(hs5.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES);
    assert_eq!(hs5.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES);
    assert_eq!(hs5.old_step_bound(), OUROBOROS_V_BLAKE3_GEN5_STEPS);
    assert_eq!(hs5.new_step_bound(), OUROBOROS_V_BLAKE3_GEN6_STEPS);
    assert_eq!(hs5.step_reduction(), 16);
    assert_eq!(hs5.parent_reproofs_required(), 0);
    assert_eq!(hs5.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs5.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16
    );
    assert_eq!(hs5.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs5.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 5);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen5_root_merkle);
    assert_eq!(hs5.old_root_merkle_blake3(), &gen5_root_merkle);
    assert_eq!(hs5.new_root_merkle_blake3(), dag.root_merkle_blake3());

    let gen6_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-6 bootstrap across all 64 nodes with 3-ISA Verus parity.
    let gen6_bundle = bootstrap_canonical_ouroboros_gen6_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-6 ouroboros deployment");
    assert_eq!(gen6_bundle.snapshot.node_count(), 64);
    assert_eq!(gen6_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen6_bundle.snapshot.hotswap_count(), 5);
    assert_eq!(gen6_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen6_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen6_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen6_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen6_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen6_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen6_bundle.hotswap_gen5_to_gen6.old_generation(), 5);
    assert_eq!(gen6_bundle.hotswap_gen5_to_gen6.new_generation(), 6);
    assert_eq!(gen6_bundle.hotswap_gen5_to_gen6.parent_reproofs_required(), 0);
    assert_eq!(gen6_bundle.hotswap_gen5_to_gen6.dag_chain_witness().node_count(), 64);
    assert_eq!(gen6_bundle.receipt.node_count(), 64);
    assert_eq!(gen6_bundle.receipt.hotswap_count(), 5);
    assert_eq!(gen6_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen6_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen6_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen6_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen6_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen6_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen6_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen6_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen6_bundle.receipt.multi_isa_witness(),
        gen6_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen6_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen6_bundle.receipt.receipt_blake3(),
        gen5_bundle.receipt.receipt_blake3()
    );

    // Step 6: Chain Gen-6 (352 B / 304 steps) -> Gen-7 (336 B / 288 steps) zero-reproof hot-swap!
    let gen7_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        7,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN7_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen7_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen7_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN7_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 7,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-7 v_blake3 node verifies");

    let hs6 = dag
        .hotswap_node_zero_reproof(&anchor, gen7_node)
        .expect("O(1) Gen-6 -> Gen-7 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs6.node_id(), "v_blake3");
    assert_eq!(hs6.old_generation(), 6);
    assert_eq!(hs6.new_generation(), 7);
    assert_eq!(hs6.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES);
    assert_eq!(hs6.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES);
    assert_eq!(hs6.old_step_bound(), OUROBOROS_V_BLAKE3_GEN6_STEPS);
    assert_eq!(hs6.new_step_bound(), OUROBOROS_V_BLAKE3_GEN7_STEPS);
    assert_eq!(hs6.step_reduction(), 16);
    assert_eq!(hs6.parent_reproofs_required(), 0);
    assert_eq!(hs6.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs6.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs6.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs6.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 6);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen6_root_merkle);
    assert_eq!(hs6.old_root_merkle_blake3(), &gen6_root_merkle);
    assert_eq!(hs6.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    let gen7_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-7 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen7_bundle = bootstrap_canonical_ouroboros_gen7_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-7 ouroboros deployment");
    assert_eq!(gen7_bundle.snapshot.node_count(), 64);
    assert_eq!(gen7_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen7_bundle.snapshot.hotswap_count(), 6);
    assert_eq!(gen7_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen7_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen7_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen7_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen7_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen7_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen7_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen7_bundle.hotswap_gen6_to_gen7.old_generation(), 6);
    assert_eq!(gen7_bundle.hotswap_gen6_to_gen7.new_generation(), 7);
    assert_eq!(gen7_bundle.hotswap_gen6_to_gen7.parent_reproofs_required(), 0);
    assert_eq!(gen7_bundle.hotswap_gen6_to_gen7.dag_chain_witness().node_count(), 64);
    assert_eq!(gen7_bundle.receipt.node_count(), 64);
    assert_eq!(gen7_bundle.receipt.hotswap_count(), 6);
    assert_eq!(gen7_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen7_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen7_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen7_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen7_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen7_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen7_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen7_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen7_bundle.receipt.manifest_root_witness(),
        gen7_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen7_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen7_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen7_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen7_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen7_bundle.receipt.multi_isa_witness(),
        gen7_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen7_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen7_bundle.receipt.receipt_blake3(),
        gen6_bundle.receipt.receipt_blake3()
    );

    // Step 7: Chain Gen-7 (336 B / 288 steps) -> Gen-8 (320 B / 272 steps) zero-reproof hot-swap!
    let gen8_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        8,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN8_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen8_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen8_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN8_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 8,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-8 v_blake3 node verifies");

    let hs7 = dag
        .hotswap_node_zero_reproof(&anchor, gen8_node)
        .expect("O(1) Gen-7 -> Gen-8 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs7.node_id(), "v_blake3");
    assert_eq!(hs7.old_generation(), 7);
    assert_eq!(hs7.new_generation(), 8);
    assert_eq!(hs7.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES);
    assert_eq!(hs7.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES);
    assert_eq!(hs7.old_step_bound(), OUROBOROS_V_BLAKE3_GEN7_STEPS);
    assert_eq!(hs7.new_step_bound(), OUROBOROS_V_BLAKE3_GEN8_STEPS);
    assert_eq!(hs7.step_reduction(), 16);
    assert_eq!(hs7.parent_reproofs_required(), 0);
    assert_eq!(hs7.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs7.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs7.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs7.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 7);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen7_root_merkle);
    assert_eq!(hs7.old_root_merkle_blake3(), &gen7_root_merkle);
    assert_eq!(hs7.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    let gen8_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-8 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen8_bundle = bootstrap_canonical_ouroboros_gen8_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-8 ouroboros deployment");
    assert_eq!(gen8_bundle.snapshot.node_count(), 64);
    assert_eq!(gen8_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen8_bundle.snapshot.hotswap_count(), 7);
    assert_eq!(gen8_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen8_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen8_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen8_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen8_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen8_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen8_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen8_bundle.hotswap_gen7_to_gen8.step_reduction(), 16);
    assert_eq!(gen8_bundle.hotswap_gen7_to_gen8.old_generation(), 7);
    assert_eq!(gen8_bundle.hotswap_gen7_to_gen8.new_generation(), 8);
    assert_eq!(gen8_bundle.hotswap_gen7_to_gen8.parent_reproofs_required(), 0);
    assert_eq!(gen8_bundle.hotswap_gen7_to_gen8.dag_chain_witness().node_count(), 64);
    assert_eq!(gen8_bundle.receipt.node_count(), 64);
    assert_eq!(gen8_bundle.receipt.hotswap_count(), 7);
    assert_eq!(gen8_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen8_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen8_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen8_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen8_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen8_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen8_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen8_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen8_bundle.receipt.manifest_root_witness(),
        gen8_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen8_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen8_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen8_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen8_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen8_bundle.receipt.multi_isa_witness(),
        gen8_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen8_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen8_bundle.receipt.receipt_blake3(),
        gen7_bundle.receipt.receipt_blake3()
    );

    // Step 8: Chain Gen-8 (320 B / 272 steps) -> Gen-9 (304 B / 256 steps) zero-reproof hot-swap!
    let gen9_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        9,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN9_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen9_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen9_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN9_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 9,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-9 v_blake3 node verifies");

    let hs8 = dag
        .hotswap_node_zero_reproof(&anchor, gen9_node)
        .expect("O(1) Gen-8 -> Gen-9 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs8.node_id(), "v_blake3");
    assert_eq!(hs8.old_generation(), 8);
    assert_eq!(hs8.new_generation(), 9);
    assert_eq!(hs8.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES);
    assert_eq!(hs8.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES);
    assert_eq!(hs8.old_step_bound(), OUROBOROS_V_BLAKE3_GEN8_STEPS);
    assert_eq!(hs8.new_step_bound(), OUROBOROS_V_BLAKE3_GEN9_STEPS);
    assert_eq!(hs8.step_reduction(), 16);
    assert_eq!(hs8.parent_reproofs_required(), 0);
    assert_eq!(hs8.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs8.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs8.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs8.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 8);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen8_root_merkle);
    assert_eq!(hs8.old_root_merkle_blake3(), &gen8_root_merkle);
    assert_eq!(hs8.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    let gen9_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-9 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen9_bundle = bootstrap_canonical_ouroboros_gen9_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-9 ouroboros deployment");
    assert_eq!(gen9_bundle.snapshot.node_count(), 64);
    assert_eq!(gen9_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen9_bundle.snapshot.hotswap_count(), 8);
    assert_eq!(gen9_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen9_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen9_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen9_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen7_to_gen8.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen8_to_gen9.step_reduction(), 16);
    assert_eq!(gen9_bundle.hotswap_gen8_to_gen9.old_generation(), 8);
    assert_eq!(gen9_bundle.hotswap_gen8_to_gen9.new_generation(), 9);
    assert_eq!(gen9_bundle.hotswap_gen8_to_gen9.parent_reproofs_required(), 0);
    assert_eq!(gen9_bundle.hotswap_gen8_to_gen9.dag_chain_witness().node_count(), 64);
    assert_eq!(gen9_bundle.receipt.node_count(), 64);
    assert_eq!(gen9_bundle.receipt.hotswap_count(), 8);
    assert_eq!(gen9_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen9_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen9_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen9_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen9_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen9_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen9_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen9_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen9_bundle.receipt.manifest_root_witness(),
        gen9_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen9_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen9_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen9_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen9_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen9_bundle.receipt.multi_isa_witness(),
        gen9_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen9_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen9_bundle.receipt.receipt_blake3(),
        gen8_bundle.receipt.receipt_blake3()
    );

    let verified_gen9 =
        verify_ouroboros_manifest_and_blobs(&gen9_bundle.manifest, &gen9_bundle.cas_blobs)
            .expect("Gen-9 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen9.receipt.receipt_blake3(),
        gen9_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen9.snapshot.node_count(), 64);
    assert_eq!(verified_gen9.snapshot.hotswap_count(), 8);
    assert_eq!(verified_gen9.receipt.hotswap_count(), 8);
    assert_eq!(verified_gen9.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen9.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(
        verified_gen9.receipt.manifest_root_witness(),
        gen9_bundle.receipt.manifest_root_witness()
    );
    assert_eq!(verified_gen9.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen9.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Step 9: Chain Gen-9 (304 B / 256 steps) -> Gen-10 (288 B / 240 steps) zero-reproof hot-swap!
    let gen10_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        10,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN10_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen10_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen10_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN10_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 10,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-10 v_blake3 node verifies");

    let hs9 = dag
        .hotswap_node_zero_reproof(&anchor, gen10_node)
        .expect("O(1) Gen-9 -> Gen-10 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs9.node_id(), "v_blake3");
    assert_eq!(hs9.old_generation(), 9);
    assert_eq!(hs9.new_generation(), 10);
    assert_eq!(hs9.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES);
    assert_eq!(hs9.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES);
    assert_eq!(hs9.old_step_bound(), OUROBOROS_V_BLAKE3_GEN9_STEPS);
    assert_eq!(hs9.new_step_bound(), OUROBOROS_V_BLAKE3_GEN10_STEPS);
    assert_eq!(hs9.step_reduction(), 16);
    assert_eq!(hs9.parent_reproofs_required(), 0);
    assert_eq!(hs9.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs9.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs9.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs9.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 9);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen9_root_merkle);
    assert_eq!(hs9.old_root_merkle_blake3(), &gen9_root_merkle);
    assert_eq!(hs9.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    let gen10_root_merkle = *dag.root_merkle_blake3();

    // Verify Gen-10 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen10_bundle = bootstrap_canonical_ouroboros_gen10_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-10 ouroboros deployment");
    assert_eq!(gen10_bundle.snapshot.node_count(), 64);
    assert_eq!(gen10_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen10_bundle.snapshot.hotswap_count(), 9);
    assert_eq!(gen10_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen10_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen10_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen10_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen7_to_gen8.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen8_to_gen9.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen9_to_gen10.step_reduction(), 16);
    assert_eq!(gen10_bundle.hotswap_gen9_to_gen10.old_generation(), 9);
    assert_eq!(gen10_bundle.hotswap_gen9_to_gen10.new_generation(), 10);
    assert_eq!(gen10_bundle.hotswap_gen9_to_gen10.parent_reproofs_required(), 0);
    assert_eq!(gen10_bundle.hotswap_gen9_to_gen10.dag_chain_witness().node_count(), 64);
    assert_eq!(gen10_bundle.receipt.node_count(), 64);
    assert_eq!(gen10_bundle.receipt.hotswap_count(), 9);
    assert_eq!(gen10_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen10_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen10_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen10_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen10_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen10_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen10_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen10_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen10_bundle.receipt.manifest_root_witness(),
        gen10_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen10_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen10_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen10_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen10_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen10_bundle.receipt.multi_isa_witness(),
        gen10_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen10_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen10_bundle.receipt.receipt_blake3(),
        gen9_bundle.receipt.receipt_blake3()
    );

    let verified_gen10 =
        verify_ouroboros_manifest_and_blobs(&gen10_bundle.manifest, &gen10_bundle.cas_blobs)
            .expect("Gen-10 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen10.receipt.receipt_blake3(),
        gen10_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen10.snapshot.node_count(), 64);
    assert_eq!(verified_gen10.snapshot.hotswap_count(), 9);
    assert_eq!(verified_gen10.receipt.hotswap_count(), 9);
    assert_eq!(verified_gen10.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen10.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(
        verified_gen10.receipt.manifest_root_witness(),
        gen10_bundle.receipt.manifest_root_witness()
    );
    assert_eq!(verified_gen10.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen10.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Step 10: Chain Gen-10 (288 B / 240 steps) -> Gen-11 (272 B / 224 steps) zero-reproof hot-swap!
    let gen11_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        11,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN11_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen11_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen11_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN11_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 11,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-11 v_blake3 node verifies");

    let hs10 = dag
        .hotswap_node_zero_reproof(&anchor, gen11_node)
        .expect("O(1) Gen-10 -> Gen-11 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs10.node_id(), "v_blake3");
    assert_eq!(hs10.old_generation(), 10);
    assert_eq!(hs10.new_generation(), 11);
    assert_eq!(hs10.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES);
    assert_eq!(hs10.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES);
    assert_eq!(hs10.old_step_bound(), OUROBOROS_V_BLAKE3_GEN10_STEPS);
    assert_eq!(hs10.new_step_bound(), OUROBOROS_V_BLAKE3_GEN11_STEPS);
    assert_eq!(hs10.step_reduction(), 16);
    assert_eq!(hs10.parent_reproofs_required(), 0);
    assert_eq!(hs10.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs10.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs10.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs10.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 10);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen10_root_merkle);
    assert_eq!(hs10.old_root_merkle_blake3(), &gen10_root_merkle);
    assert_eq!(hs10.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    // Rollback negative control: attempting Gen-11 -> Gen-10 downgrade MUST fail closed!
    let rollback_gen10_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen10_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN10_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 10,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-10 envelope verifies before rollback check");
    let rollback_err = dag
        .hotswap_node_zero_reproof(&anchor, rollback_gen10_node)
        .expect_err("Gen-11 -> Gen-10 rollback must fail closed");
    assert_eq!(rollback_err.code, E_OUROBOROS_STEP_REGRESSION);

    let rollback_gen10_fast_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        10,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN11_STEPS,
        b3_spec.gen1_ct_level,
    );
    let rollback_gen10_fast_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &rollback_gen10_fast_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN11_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 10,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-10 fast envelope verifies before generation rollback check");
    let rollback_gen_err = dag
        .hotswap_node_zero_reproof(&anchor, rollback_gen10_fast_node)
        .expect_err("Gen-11 -> Gen-10 generation rollback must fail closed");
    assert_eq!(rollback_gen_err.code, E_OUROBOROS_GENERATION_REGRESSION);

    // Verify Gen-11 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen11_bundle = bootstrap_canonical_ouroboros_gen11_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-11 ouroboros deployment");
    assert_eq!(gen11_bundle.snapshot.node_count(), 64);
    assert_eq!(gen11_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen11_bundle.snapshot.hotswap_count(), 10);
    assert_eq!(gen11_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen11_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen11_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen11_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen7_to_gen8.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen8_to_gen9.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen9_to_gen10.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen10_to_gen11.step_reduction(), 16);
    assert_eq!(gen11_bundle.hotswap_gen10_to_gen11.old_generation(), 10);
    assert_eq!(gen11_bundle.hotswap_gen10_to_gen11.new_generation(), 11);
    assert_eq!(gen11_bundle.hotswap_gen10_to_gen11.parent_reproofs_required(), 0);
    assert_eq!(gen11_bundle.hotswap_gen10_to_gen11.dag_chain_witness().node_count(), 64);
    assert_eq!(gen11_bundle.receipt.node_count(), 64);
    assert_eq!(gen11_bundle.receipt.hotswap_count(), 10);
    assert_eq!(gen11_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen11_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen11_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen11_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen11_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen11_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen11_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen11_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen11_bundle.receipt.manifest_root_witness(),
        gen11_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen11_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen11_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen11_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen11_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen11_bundle.receipt.multi_isa_witness(),
        gen11_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen11_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen11_bundle.receipt.receipt_blake3(),
        gen10_bundle.receipt.receipt_blake3()
    );

    let verified_gen11 =
        verify_ouroboros_manifest_and_blobs(&gen11_bundle.manifest, &gen11_bundle.cas_blobs)
            .expect("Gen-11 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen11.receipt.receipt_blake3(),
        gen11_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen11.snapshot.node_count(), 64);
    assert_eq!(verified_gen11.snapshot.hotswap_count(), 10);
    assert_eq!(verified_gen11.receipt.hotswap_count(), 10);
    assert_eq!(verified_gen11.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen11.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(
        verified_gen11.receipt.manifest_root_witness(),
        gen11_bundle.receipt.manifest_root_witness()
    );
    assert_eq!(verified_gen11.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen11.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    let gen11_root_merkle = *dag.root_merkle_blake3();

    // Step 11: Chain Gen-11 (272 B / 224 steps) -> Gen-12 (256 B / 208 steps) zero-reproof hot-swap!
    let gen12_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        12,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN12_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen12_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen12_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN12_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 12,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-12 v_blake3 node verifies");

    let hs11 = dag
        .hotswap_node_zero_reproof(&anchor, gen12_node)
        .expect("O(1) Gen-11 -> Gen-12 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs11.node_id(), "v_blake3");
    assert_eq!(hs11.old_generation(), 11);
    assert_eq!(hs11.new_generation(), 12);
    assert_eq!(hs11.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES);
    assert_eq!(hs11.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES);
    assert_eq!(hs11.old_step_bound(), OUROBOROS_V_BLAKE3_GEN11_STEPS);
    assert_eq!(hs11.new_step_bound(), OUROBOROS_V_BLAKE3_GEN12_STEPS);
    assert_eq!(hs11.step_reduction(), 16);
    assert_eq!(hs11.parent_reproofs_required(), 0);
    assert_eq!(hs11.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs11.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs11.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs11.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 11);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen11_root_merkle);
    assert_eq!(hs11.old_root_merkle_blake3(), &gen11_root_merkle);
    assert_eq!(hs11.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    // Rollback negative control: attempting Gen-12 -> Gen-11 downgrade MUST fail closed!
    let rollback_gen11_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen11_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN11_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 11,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-11 envelope verifies before rollback check");
    let rollback_gen11_err = dag
        .hotswap_node_zero_reproof(&anchor, rollback_gen11_node)
        .expect_err("Gen-12 -> Gen-11 rollback must fail closed");
    assert_eq!(rollback_gen11_err.code, E_OUROBOROS_STEP_REGRESSION);

    let rollback_gen11_fast_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        11,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN12_STEPS,
        b3_spec.gen1_ct_level,
    );
    let rollback_gen11_fast_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &rollback_gen11_fast_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN12_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 11,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-11 fast envelope verifies before generation rollback check");
    let rollback_gen11_gen_err = dag
        .hotswap_node_zero_reproof(&anchor, rollback_gen11_fast_node)
        .expect_err("Gen-12 -> Gen-11 generation rollback must fail closed");
    assert_eq!(rollback_gen11_gen_err.code, E_OUROBOROS_GENERATION_REGRESSION);

    // Verify Gen-12 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen12_bundle = bootstrap_canonical_ouroboros_gen12_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-12 ouroboros deployment");
    assert_eq!(gen12_bundle.snapshot.node_count(), 64);
    assert_eq!(gen12_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen12_bundle.snapshot.hotswap_count(), 11);
    assert_eq!(gen12_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen12_bundle.hotswap_gen1_to_gen2.step_reduction(), 98);
    assert_eq!(gen12_bundle.hotswap_gen2_to_gen3.step_reduction(), 18);
    assert_eq!(gen12_bundle.hotswap_gen3_to_gen4.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen4_to_gen5.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen5_to_gen6.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen6_to_gen7.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen7_to_gen8.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen8_to_gen9.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen9_to_gen10.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen10_to_gen11.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen11_to_gen12.step_reduction(), 16);
    assert_eq!(gen12_bundle.hotswap_gen11_to_gen12.old_generation(), 11);
    assert_eq!(gen12_bundle.hotswap_gen11_to_gen12.new_generation(), 12);
    assert_eq!(gen12_bundle.hotswap_gen11_to_gen12.parent_reproofs_required(), 0);
    assert_eq!(gen12_bundle.hotswap_gen11_to_gen12.dag_chain_witness().node_count(), 64);
    assert_eq!(gen12_bundle.receipt.node_count(), 64);
    assert_eq!(gen12_bundle.receipt.hotswap_count(), 11);
    assert_eq!(gen12_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen12_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen12_bundle.receipt.dag_chain_witness().parent_reproofs_required(), 0);
    assert_eq!(gen12_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen12_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &gen12_bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        gen12_bundle.snapshot.root_merkle_blake3()
    );
    assert!(gen12_bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        gen12_bundle.receipt.manifest_root_witness(),
        gen12_bundle.snapshot.manifest_root_witness()
    );
    assert_eq!(gen12_bundle.multi_isa_parity.verus_witness().isa_count(), 3);
    assert_eq!(
        gen12_bundle.multi_isa_parity.verus_witness().x86_wire_id(),
        OUROBOROS_ISA_WIRE_X86_AVX2
    );
    assert_eq!(
        gen12_bundle.multi_isa_parity.verus_witness().aarch64_wire_id(),
        OUROBOROS_ISA_WIRE_AARCH64
    );
    assert_eq!(
        gen12_bundle.multi_isa_parity.verus_witness().riscv64_wire_id(),
        OUROBOROS_ISA_WIRE_RISCV64
    );
    assert_eq!(
        gen12_bundle.receipt.multi_isa_witness(),
        gen12_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen12_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen12_bundle.receipt.receipt_blake3(),
        gen11_bundle.receipt.receipt_blake3()
    );

    let verified_gen12 =
        verify_ouroboros_manifest_and_blobs(&gen12_bundle.manifest, &gen12_bundle.cas_blobs)
            .expect("Gen-12 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen12.receipt.receipt_blake3(),
        gen12_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen12.snapshot.node_count(), 64);
    assert_eq!(verified_gen12.snapshot.hotswap_count(), 11);
    assert_eq!(verified_gen12.receipt.hotswap_count(), 11);
    assert_eq!(verified_gen12.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen12.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(
        verified_gen12.receipt.manifest_root_witness(),
        gen12_bundle.receipt.manifest_root_witness()
    );
    assert_eq!(verified_gen12.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen12.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Execute live Gen-12 (256 B / 208 steps) -> Gen-13 (240 B / 192 steps) `v_blake3` hot-swap!
    let gen12_root_merkle = *dag.root_merkle_blake3();
    let gen13_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        13,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN13_STEPS,
        b3_spec.gen1_ct_level,
    );
    let gen13_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen13_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN13_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 13,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-13 v_blake3 node verifies");

    let hs12 = dag
        .hotswap_node_zero_reproof(&anchor, gen13_node)
        .expect("O(1) Gen-12 -> Gen-13 zero-reproof leaf hot-swap must succeed");
    assert_eq!(hs12.node_id(), "v_blake3");
    assert_eq!(hs12.old_generation(), 12);
    assert_eq!(hs12.new_generation(), 13);
    assert_eq!(hs12.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES);
    assert_eq!(hs12.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES);
    assert_eq!(hs12.old_step_bound(), OUROBOROS_V_BLAKE3_GEN12_STEPS);
    assert_eq!(hs12.new_step_bound(), OUROBOROS_V_BLAKE3_GEN13_STEPS);
    assert_eq!(hs12.step_reduction(), 16);
    assert_eq!(hs12.parent_reproofs_required(), 0);
    assert_eq!(hs12.dag_chain_witness().node_count(), 64);
    assert_eq!(
        hs12.dag_chain_witness().total_steps(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_eq!(hs12.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(hs12.dag_chain_witness().genesis_anchored());
    assert_eq!(dag.parent_reproofs_required(), 0);
    assert_eq!(dag.hotswap_count(), 12);
    assert_eq!(dag.total_stack_bytes(), gen1_total_stack);
    assert_eq!(
        dag.total_step_bound(),
        gen1_total_steps - 98 - 18 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16
    );
    assert_ne!(dag.root_merkle_blake3(), &gen12_root_merkle);
    assert_eq!(hs12.old_root_merkle_blake3(), &gen12_root_merkle);
    assert_eq!(hs12.new_root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(dag.manifest_root_witness().node_count(), 64);
    assert_eq!(dag.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(&dag.manifest_root_witness().root_merkle_blake3(), dag.root_merkle_blake3());
    assert!(dag.manifest_root_witness().all_nodes_admitted());

    // Rollback negative control: attempting Gen-13 -> Gen-12 downgrade MUST fail closed!
    let rollback_gen12_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &gen12_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN12_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 12,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("Gen-12 envelope verifies before rollback check");
    let rollback_gen12_err = dag
        .hotswap_node_zero_reproof(&anchor, rollback_gen12_node)
        .expect_err("Gen-13 -> Gen-12 rollback must fail closed");
    assert_eq!(rollback_gen12_err.code, E_OUROBOROS_STEP_REGRESSION);

    // Verify Gen-13 bootstrap across all 64 nodes with live Verus OuroborosManifestRootWitness & 3-ISA parity.
    let gen13_bundle = bootstrap_canonical_ouroboros_gen13_deployment(&anchor, &sources)
        .expect("bootstrap canonical 64-node Gen-13 ouroboros deployment");
    assert_eq!(gen13_bundle.snapshot.node_count(), 64);
    assert_eq!(gen13_bundle.snapshot.root_merkle_blake3(), dag.root_merkle_blake3());
    assert_eq!(gen13_bundle.snapshot.hotswap_count(), 12);
    assert_eq!(gen13_bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(gen13_bundle.hotswap_gen12_to_gen13.step_reduction(), 16);
    assert_eq!(gen13_bundle.hotswap_gen12_to_gen13.old_generation(), 12);
    assert_eq!(gen13_bundle.hotswap_gen12_to_gen13.new_generation(), 13);
    assert_eq!(gen13_bundle.hotswap_gen12_to_gen13.parent_reproofs_required(), 0);
    assert_eq!(gen13_bundle.hotswap_gen12_to_gen13.dag_chain_witness().node_count(), 64);
    assert_eq!(gen13_bundle.receipt.node_count(), 64);
    assert_eq!(gen13_bundle.receipt.hotswap_count(), 12);
    assert_eq!(gen13_bundle.receipt.parent_reproofs_required(), 0);
    assert_eq!(gen13_bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(gen13_bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(gen13_bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        gen13_bundle.receipt.multi_isa_witness(),
        gen13_bundle.multi_isa_parity.verus_witness()
    );
    assert!(gen13_bundle.receipt.verify_receipt_digest());
    assert_ne!(
        gen13_bundle.receipt.receipt_blake3(),
        gen12_bundle.receipt.receipt_blake3()
    );

    let verified_gen13 =
        verify_ouroboros_manifest_and_blobs(&gen13_bundle.manifest, &gen13_bundle.cas_blobs)
            .expect("Gen-13 manifest & CAS blobs round-trip verification must pass");
    assert_eq!(
        verified_gen13.receipt.receipt_blake3(),
        gen13_bundle.receipt.receipt_blake3()
    );
    assert_eq!(verified_gen13.snapshot.node_count(), 64);
    assert_eq!(verified_gen13.snapshot.hotswap_count(), 12);
    assert_eq!(verified_gen13.receipt.hotswap_count(), 12);
    assert_eq!(verified_gen13.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(verified_gen13.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(verified_gen13.receipt.multi_isa_witness().isa_count(), 3);
    assert_eq!(verified_gen13.receipt.supported_isas(), &OUROBOROS_SUPPORTED_ISAS);

    // Tamper 1 byte in a persisted `.npkg` v3 CAS blob -> must fail closed!
    let mut tampered_blobs = gen13_bundle.cas_blobs.clone();
    let target_key = gen13_bundle.manifest.nodes[0].cas_blob_blake3.clone();
    let blob = tampered_blobs.get_mut(&target_key).expect("blob exists");
    let last = blob.len() - 1;
    blob[last] ^= 0x01;
    let tamper_err =
        verify_ouroboros_manifest_and_blobs(&gen13_bundle.manifest, &tampered_blobs)
            .expect_err("tampered CAS blob must fail closed");
    assert_eq!(tamper_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    // Tamper `root_merkle_blake3` in persisted manifest -> must fail closed via Verus OuroborosManifestRootWitness!
    let mut forged_root_manifest = gen13_bundle.manifest.clone();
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
        verify_ouroboros_manifest_and_blobs(&forged_root_manifest, &gen13_bundle.cas_blobs)
            .expect_err("forged manifest root_merkle_blake3 must fail closed");
    assert_eq!(forged_root_err.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    // Tamper `receipt.dag_root_merkle_blake3` in persisted manifest -> must fail closed via Verus!
    let mut forged_receipt_root_manifest = gen13_bundle.manifest.clone();
    forged_receipt_root_manifest.receipt.dag_root_merkle_blake3 =
        forged_root_manifest.root_merkle_blake3.clone();
    let forged_receipt_root_err = verify_ouroboros_manifest_and_blobs(
        &forged_receipt_root_manifest,
        &gen13_bundle.cas_blobs,
    )
    .expect_err("forged receipt dag_root_merkle_blake3 must fail closed");
    assert_eq!(forged_receipt_root_err.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    // Tamper `supported_isas` in persisted manifest -> must fail closed!
    let mut tampered_isa_manifest = gen13_bundle.manifest.clone();
    tampered_isa_manifest.supported_isas = vec!["x86_64".to_string()];
    let isa_err =
        verify_ouroboros_manifest_and_blobs(&tampered_isa_manifest, &gen13_bundle.cas_blobs)
            .expect_err("tampered supported_isas must fail closed");
    assert_eq!(isa_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    // Tamper `hotswap_count` in persisted manifest -> must fail closed!
    let mut tampered_hs_manifest = gen13_bundle.manifest.clone();
    tampered_hs_manifest.hotswap_count = 99;
    let hs_err =
        verify_ouroboros_manifest_and_blobs(&tampered_hs_manifest, &gen13_bundle.cas_blobs)
            .expect_err("tampered hotswap_count must fail closed");
    assert_eq!(hs_err.code, E_OUROBOROS_MANIFEST_TAMPERED);

    // Missing node in persisted manifest -> must fail closed (`E_OUROBOROS_DAG_TOPOLOGY_INVALID`)!
    let mut missing_node_manifest = gen13_bundle.manifest.clone();
    missing_node_manifest.nodes.pop();
    let missing_manifest_err =
        verify_ouroboros_manifest_and_blobs(&missing_node_manifest, &gen13_bundle.cas_blobs)
            .expect_err("manifest missing a canonical node must fail closed");
    assert_eq!(missing_manifest_err.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);

    missing_node_manifest.node_count = 63;
    let missing_count_err =
        verify_ouroboros_manifest_and_blobs(&missing_node_manifest, &gen13_bundle.cas_blobs)
            .expect_err("63-node manifest must fail closed");
    assert_eq!(missing_count_err.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);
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

    // Negative Control 10: Forged DAG chain composition via Verus `verify_ouroboros_dag_chain_transition`.
    let err_chain_51 = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        63,
        0,
        dag.total_stack_bytes(),
        dag.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("forged 63-node DAG chain must fail closed");
    assert_eq!(err_chain_51.code, E_OUROBOROS_DAG_CHAIN_INVALID);

    let err_chain_reproofs = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        64,
        1,
        dag.total_stack_bytes(),
        dag.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("forged DAG chain with non-zero parent reproofs must fail closed");
    assert_eq!(err_chain_reproofs.code, E_OUROBOROS_DAG_CHAIN_INVALID);

    let err_chain_unanchored = verify_ouroboros_dag_chain_transition(
        false,
        true,
        true,
        64,
        0,
        dag.total_stack_bytes(),
        dag.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("unanchored forged DAG chain must fail closed");
    assert_eq!(err_chain_unanchored.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    let err_chain_stack = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        64,
        0,
        dag.total_stack_bytes(),
        dag.total_stack_bytes() + 16,
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("forged DAG chain with widened stack must fail closed");
    assert_eq!(err_chain_stack.code, E_OUROBOROS_STACK_WIDENING);

    let err_chain_steps = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        64,
        0,
        dag.total_stack_bytes(),
        dag.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound() + 1,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("forged DAG chain with regressed steps must fail closed");
    assert_eq!(err_chain_steps.code, E_OUROBOROS_STEP_REGRESSION);

    let err_chain_ct = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        64,
        0,
        dag.total_stack_bytes(),
        dag.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        dag.total_step_bound(),
        dag.total_step_bound(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
        1,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("forged DAG chain with downgraded CT level must fail closed");
    assert_eq!(err_chain_ct.code, E_OUROBOROS_CT_DOWNGRADE);

    // Negative Control 11: Mismatched 3-ISA roots & invalid ISA wire IDs / empty slices via Verus.
    let root_spec = *dag.node("v_admit_root").expect("v_admit_root").spec_id();
    let mut bad_root_spec = root_spec;
    bad_root_spec[0] ^= 0x80;

    let mismatch_arm = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: b"\x31\xc0\xc3",
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: root_spec,
        aarch64_spec_id: bad_root_spec,
        riscv64_spec_id: root_spec,
    };
    let err_isa_arm = dag
        .verify_multi_isa_fat_parity(&anchor, &mismatch_arm)
        .expect_err("mismatched aarch64 spec_id must fail closed");
    assert_eq!(err_isa_arm.code, E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    let mismatch_rv = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: b"\x31\xc0\xc3",
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: root_spec,
        aarch64_spec_id: root_spec,
        riscv64_spec_id: bad_root_spec,
    };
    let err_isa_rv = dag
        .verify_multi_isa_fat_parity(&anchor, &mismatch_rv)
        .expect_err("mismatched riscv64 spec_id must fail closed");
    assert_eq!(err_isa_rv.code, E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    let dup_wire = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: b"\x31\xc0\xc3",
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: root_spec,
        aarch64_spec_id: root_spec,
        riscv64_spec_id: root_spec,
    };
    let err_isa_dup = dag
        .verify_multi_isa_fat_parity(&anchor, &dup_wire)
        .expect_err("duplicate ISA wire ID must fail closed");
    assert_eq!(err_isa_dup.code, E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    let empty_rv = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: b"\x31\xc0\xc3",
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: &[],
        x86_spec_id: root_spec,
        aarch64_spec_id: root_spec,
        riscv64_spec_id: root_spec,
    };
    let err_isa_empty = dag
        .verify_multi_isa_fat_parity(&anchor, &empty_rv)
        .expect_err("empty riscv64 slice must fail closed");
    assert_eq!(err_isa_empty.code, E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    // Negative Control 12: Missing canonical node in 64-node DAG assembly -> fail closed!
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
        let err_missing_node = OuroborosDagSnapshot::assemble(&anchor, missing_one_nodes)
            .expect_err("assembling 63-node DAG missing a canonical node must fail closed");
        assert_eq!(err_missing_node.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);
    }

    // Also reject a 64-element list that omits `v_nssa2_resp_router` and duplicates `v_blake3`.
    let (mut dup_instead_of_resp_router, _) = build_gen1_nodes_from_real_kernels(&sources);
    dup_instead_of_resp_router.retain(|n| n.node_id() != "v_nssa2_resp_router");
    let dup_b3_env = build_npkg_v3_cas_envelope(
        "v_blake3",
        1,
        spec_id,
        contract_id,
        abi_id,
        src,
        OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES,
        b3_spec.gen1_stack_bytes,
        OUROBOROS_V_BLAKE3_GEN1_STEPS,
        b3_spec.gen1_ct_level,
    );
    let dup_b3_node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: "v_blake3",
        cas_envelope_bytes: &dup_b3_env,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        code_bytes: OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES,
        stack_bytes: b3_spec.gen1_stack_bytes,
        step_bound: OUROBOROS_V_BLAKE3_GEN1_STEPS,
        ct_level: b3_spec.gen1_ct_level,
        generation: 1,
        code_bound: true,
        parent_deps: Vec::new(),
    })
    .expect("duplicate v_blake3 envelope");
    dup_instead_of_resp_router.push(dup_b3_node);
    assert_eq!(dup_instead_of_resp_router.len(), 64);
    let err_dup_missing = OuroborosDagSnapshot::assemble(&anchor, dup_instead_of_resp_router)
        .expect_err("assembling DAG with duplicate node omitting v_nssa2_resp_router must fail closed");
    assert_eq!(err_dup_missing.code, E_OUROBOROS_DAG_TOPOLOGY_INVALID);

    // Negative Control 13: Live Verus `verify_ouroboros_manifest_merkle_root` & store wrapper
    // positive + fail-closed forged-root / missing-node / unadmitted-node controls!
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

    let err_forged_root = verify_ouroboros_manifest_root(64, live_root, forged_root, true)
        .expect_err("forged manifest root must fail closed");
    assert_eq!(err_forged_root.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    let err_missing_node_root = verify_ouroboros_manifest_root(63, live_root, live_root, true)
        .expect_err("63-node manifest root must fail closed");
    assert_eq!(err_missing_node_root.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    let err_unadmitted_root = verify_ouroboros_manifest_root(64, live_root, live_root, false)
        .expect_err("unadmitted nodes manifest root must fail closed");
    assert_eq!(err_unadmitted_root.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

    let err_zero_root = verify_ouroboros_manifest_root(64, [0u8; 32], [0u8; 32], true)
        .expect_err("all-zero manifest root must fail closed");
    assert_eq!(err_zero_root.code, E_OUROBOROS_MANIFEST_ROOT_INVALID);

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
