//! Live end-to-end Ouroboros-Store + Verus-Genesis anchored `.npkg` v3 runtime admission,
//! host-ISA RX sealing, and fail-closed adversarial negative control suite.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_embed::npkg_v3::{
    admit_npkg_v3_with_ouroboros_anchor, admit_npkg_v3_with_ouroboros_anchor_and_multi_isa,
    seal_admitted_npkg_v3_rx, seal_npkg_v3_for_host_isa, seal_ouroboros_anchored_npkg_v3_rx,
    EMBED_E_NPKG_V3_BINDING_REQUIRED, EMBED_E_NPKG_V3_UNAUTHENTICATED,
    EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID, EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
    EMBED_E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_pcc_elf_core::ouroboros_binding_core::{
    verify_genesis_delta_code_binding, verify_ouroboros_dag_chain_composition,
    verify_ouroboros_manifest_merkle_root, verify_ouroboros_multi_isa_parity,
    OuroborosBindingError, OuroborosDagChainError, OuroborosMultiIsaError,
    OUROBOROS_ISA_WIRE_AARCH64, OUROBOROS_ISA_WIRE_RISCV64, OUROBOROS_ISA_WIRE_X86_AVX2,
    OUROBOROS_MULTI_ISA_COUNT,
};
use noble_store_core::ouroboros_store::{
    bootstrap_canonical_ouroboros_gen13_deployment, verify_ouroboros_dag_chain_transition,
    verify_ouroboros_manifest_root, FourWayParityDigests, GenesisAnchor,
    OuroborosFixedPointReceipt, OuroborosMultiIsaSliceInput, E_OUROBOROS_DAG_CHAIN_INVALID,
    E_OUROBOROS_FOUR_WAY_DIVERGENCE, E_OUROBOROS_MANIFEST_ROOT_INVALID,
    E_OUROBOROS_UNANCHORED_CIRCULAR, OUROBOROS_DAG_MAX_STACK_BUDGET, OUROBOROS_DAG_MIN_CT_LEVEL,
    OUROBOROS_STORE_TCB_NODE_COUNT, OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN10_STEPS, OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN11_STEPS, OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN12_STEPS, OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN13_STEPS, OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN1_STEPS, OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN2_STEPS, OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN3_STEPS, OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN4_STEPS, OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN5_STEPS, OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN6_STEPS, OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN7_STEPS, OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN8_STEPS, OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES,
    OUROBOROS_V_BLAKE3_GEN9_STEPS,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_PROOF_TAMPERED,
};
use noble_verify_core::ports::{ExecMemoryPort, SimulatedWxMemoryPort, WxPageState};
use noble_verify_core::pqc_lms::{
    shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
    LMS_TREE_HEIGHT,
};
use noble_verify_core::{DeltaCodeBinding, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

const SYMBOL_NAME: &str = "noble_ouroboros_genesis_kernel";
const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

fn shake256_32(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256(input, &mut out);
    out
}

fn lmots_chain_step(
    tree_i: &[u8; 16],
    q_be: &[u8; 4],
    i: u16,
    j: u8,
    x: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(x);
    shake256_32(&buf)
}

fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

fn dev_ci_lms_key_and_sig(msg: &[u8]) -> (LmsPublicKey, LmsSignature) {
    let mut tree_i = [0u8; 16];
    for (i, b) in tree_i.iter_mut().enumerate() {
        *b = ((i * 11 + 3) & 0xff) as u8;
    }
    let mut seed = [0u8; 32];
    for (i, b) in seed.iter_mut().enumerate() {
        *b = ((i * 17 + 5) & 0xff) as u8;
    }
    let derive_secret = |q: u32, i: u16| -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(&seed);
        shake256_32(&buf)
    };
    let mut nodes = vec![[0u8; 32]; 64];
    for q in 0..32u32 {
        let q_be = q.to_be_bytes();
        let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
        kc_in.extend_from_slice(&tree_i);
        kc_in.extend_from_slice(&q_be);
        kc_in.extend_from_slice(&D_PBLC);
        for i in 0..LMOTS_P {
            let mut tmp = derive_secret(q, i as u16);
            for j in 0..255u8 {
                tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
            }
            kc_in.extend_from_slice(&tmp);
        }
        let kc = shake256_32(&kc_in);
        let mut leaf_in = [0u8; 54];
        leaf_in[0..16].copy_from_slice(&tree_i);
        leaf_in[16..20].copy_from_slice(&(32 + q).to_be_bytes());
        leaf_in[20..22].copy_from_slice(&D_LEAF);
        leaf_in[22..54].copy_from_slice(&kc);
        nodes[(32 + q) as usize] = shake256_32(&leaf_in);
    }
    for r in (1..32usize).rev() {
        let mut intr_in = [0u8; 86];
        intr_in[0..16].copy_from_slice(&tree_i);
        intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
        intr_in[20..22].copy_from_slice(&D_INTR);
        intr_in[22..54].copy_from_slice(&nodes[2 * r]);
        intr_in[54..86].copy_from_slice(&nodes[2 * r + 1]);
        nodes[r] = shake256_32(&intr_in);
    }
    let mut pk_raw = [0u8; 56];
    pk_raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    pk_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pk_raw[8..24].copy_from_slice(&tree_i);
    pk_raw[24..56].copy_from_slice(&nodes[1]);
    let pk = LmsPublicKey::from_bytes(&pk_raw).expect("dev ci pk");
    assert_eq!(*blake3::hash(&pk.to_bytes()).as_bytes(), DEV_CI_LMS_PUBKEY_BLAKE3);

    let q = 0u32;
    let q_be = q.to_be_bytes();
    let c = [0x44u8; 32];
    let mut q_in = Vec::with_capacity(54 + msg.len());
    q_in.extend_from_slice(&tree_i);
    q_in.extend_from_slice(&q_be);
    q_in.extend_from_slice(&D_MESG);
    q_in.extend_from_slice(&c);
    q_in.extend_from_slice(msg);
    let q_cksm = lmots_q_with_cksm(&shake256_32(&q_in));
    let mut sig_bytes = Vec::with_capacity(1292);
    sig_bytes.extend_from_slice(&q_be);
    sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    sig_bytes.extend_from_slice(&c);
    for (i, &a) in q_cksm.iter().enumerate() {
        let mut tmp = derive_secret(q, i as u16);
        for j in 0..a {
            tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
        }
        sig_bytes.extend_from_slice(&tmp);
    }
    sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    let mut node_num = (32 + q) as usize;
    for _ in 0..LMS_TREE_HEIGHT {
        let sibling = if node_num % 2 == 1 {
            node_num - 1
        } else {
            node_num + 1
        };
        sig_bytes.extend_from_slice(&nodes[sibling]);
        node_num /= 2;
    }
    let sig = LmsSignature::from_bytes(&sig_bytes).expect("dev ci sig");
    (pk, sig)
}

fn build_code_bound_npkg_v3(
    fx: &CodeBindFixture,
    shipped_code: &[u8],
    proved_code: &[u8],
) -> Vec<u8> {
    let syms = [NpkgV3BuildSymbol {
        name: SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: shipped_code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [0x42; 32],
        target_root: X86_ROOT,
        nld1_bytes: &fx.proof_for(proved_code).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x42; 32],
        contract_id: [0x53; 32],
        abi_id: [0x64; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: shipped_code,
        payload_bytes: shipped_code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build code-bound .npkg v3")
}

fn pinned_auth(npkg: &[u8]) -> NpkgV3Auth<'static> {
    let st = verify_npkg_v3_structural_bytes(npkg).expect("structural v3");
    NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*st.spec_id()),
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    }
}

#[test]
fn ouroboros_genesis_embed_e2e_live_admission_sealing_and_negative_controls() {
    let _tmp = std::env::temp_dir();

    // 1. Boot a real 64-node OuroborosDagSnapshot with live Gen-1 -> ... -> Gen-13
    //    `v_blake3` O(1) zero-reproof hot-swaps and certify the 4-way OuroborosFixedPointReceipt
    //    with live Verus OuroborosDagChainWitness, OuroborosManifestRootWitness & OuroborosMultiIsaWitness.
    assert_eq!(OUROBOROS_STORE_TCB_NODE_COUNT, 64);
    let anchor = GenesisAnchor::pinned_noble_genesis().expect("pinned genesis anchor");
    assert!(anchor.is_anchored());
    let mut kernel_sources: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for (node_id, bytes) in [
        ("v_os_aspen_bridge", include_bytes!("../../../kernels/os/os_gossip_peer.nssa").as_slice()),
        ("v_os_pku_switch", include_bytes!("../../../kernels/os/os_cont_suspend.nssa").as_slice()),
        ("v_os_pvh_vmm", include_bytes!("../../../kernels/os/os_pure_kernel.nssa").as_slice()),
        ("v_os_gpu_dispatch", include_bytes!("../../../kernels/os/os_gpu_compositor_auth.nssa").as_slice()),
        ("v_os_ucan_attenuate", include_bytes!("../../../kernels/os/os_wasi_cap_bridge.nssa").as_slice()),
        ("v_os_lms_revoke", include_bytes!("../../../kernels/os/os_sandbox_policy.nssa").as_slice()),
    ] {
        assert!(!bytes.is_empty(), "embedded .nssa kernel for `{node_id}` must be non-empty");
        kernel_sources.insert(node_id.to_string(), bytes.to_vec());
    }
    let bundle = bootstrap_canonical_ouroboros_gen13_deployment(&anchor, &kernel_sources)
        .expect("bootstrap canonical 64-node Gen-13 Ouroboros deployment");
    assert_eq!(bundle.snapshot.node_count(), 64);
    assert_eq!(bundle.snapshot.node_count(), OUROBOROS_STORE_TCB_NODE_COUNT);
    assert_eq!(bundle.snapshot.total_stack_bytes(), 7552);
    assert_eq!(bundle.snapshot.total_step_bound(), 107864);
    for new_node in [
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
        assert!(
            bundle.snapshot.node(new_node).is_some(),
            "canonical Ouroboros kernel `{new_node}` must exist in 64-node snapshot"
        );
    }
    assert!(bundle.snapshot.genesis_anchored());
    assert_eq!(bundle.snapshot.hotswap_count(), 12);
    assert_eq!(bundle.snapshot.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen1_to_gen2.node_id(), "v_blake3");
    assert_eq!(bundle.hotswap_gen1_to_gen2.old_generation(), 1);
    assert_eq!(bundle.hotswap_gen1_to_gen2.new_generation(), 2);
    assert_eq!(bundle.hotswap_gen1_to_gen2.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen1_to_gen2.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen1_to_gen2.old_step_bound(), OUROBOROS_V_BLAKE3_GEN1_STEPS);
    assert_eq!(bundle.hotswap_gen1_to_gen2.new_step_bound(), OUROBOROS_V_BLAKE3_GEN2_STEPS);
    assert_eq!(bundle.hotswap_gen2_to_gen3.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen2_to_gen3.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen2_to_gen3.old_step_bound(), OUROBOROS_V_BLAKE3_GEN2_STEPS);
    assert_eq!(bundle.hotswap_gen2_to_gen3.new_step_bound(), OUROBOROS_V_BLAKE3_GEN3_STEPS);
    assert_eq!(bundle.hotswap_gen3_to_gen4.old_generation(), 3);
    assert_eq!(bundle.hotswap_gen3_to_gen4.new_generation(), 4);
    assert_eq!(bundle.hotswap_gen3_to_gen4.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen3_to_gen4.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen3_to_gen4.old_step_bound(), OUROBOROS_V_BLAKE3_GEN3_STEPS);
    assert_eq!(bundle.hotswap_gen3_to_gen4.new_step_bound(), OUROBOROS_V_BLAKE3_GEN4_STEPS);
    assert_eq!(bundle.hotswap_gen3_to_gen4.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen3_to_gen4.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen4_to_gen5.old_generation(), 4);
    assert_eq!(bundle.hotswap_gen4_to_gen5.new_generation(), 5);
    assert_eq!(bundle.hotswap_gen4_to_gen5.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen4_to_gen5.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen4_to_gen5.old_step_bound(), OUROBOROS_V_BLAKE3_GEN4_STEPS);
    assert_eq!(bundle.hotswap_gen4_to_gen5.new_step_bound(), OUROBOROS_V_BLAKE3_GEN5_STEPS);
    assert_eq!(bundle.hotswap_gen4_to_gen5.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen4_to_gen5.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen5_to_gen6.old_generation(), 5);
    assert_eq!(bundle.hotswap_gen5_to_gen6.new_generation(), 6);
    assert_eq!(bundle.hotswap_gen5_to_gen6.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen5_to_gen6.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen5_to_gen6.old_step_bound(), OUROBOROS_V_BLAKE3_GEN5_STEPS);
    assert_eq!(bundle.hotswap_gen5_to_gen6.new_step_bound(), OUROBOROS_V_BLAKE3_GEN6_STEPS);
    assert_eq!(bundle.hotswap_gen5_to_gen6.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen5_to_gen6.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen6_to_gen7.old_generation(), 6);
    assert_eq!(bundle.hotswap_gen6_to_gen7.new_generation(), 7);
    assert_eq!(bundle.hotswap_gen6_to_gen7.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen6_to_gen7.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen6_to_gen7.old_step_bound(), OUROBOROS_V_BLAKE3_GEN6_STEPS);
    assert_eq!(bundle.hotswap_gen6_to_gen7.new_step_bound(), OUROBOROS_V_BLAKE3_GEN7_STEPS);
    assert_eq!(bundle.hotswap_gen6_to_gen7.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen6_to_gen7.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen7_to_gen8.old_generation(), 7);
    assert_eq!(bundle.hotswap_gen7_to_gen8.new_generation(), 8);
    assert_eq!(bundle.hotswap_gen7_to_gen8.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen7_to_gen8.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen7_to_gen8.old_step_bound(), OUROBOROS_V_BLAKE3_GEN7_STEPS);
    assert_eq!(bundle.hotswap_gen7_to_gen8.new_step_bound(), OUROBOROS_V_BLAKE3_GEN8_STEPS);
    assert_eq!(bundle.hotswap_gen7_to_gen8.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen7_to_gen8.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen8_to_gen9.old_generation(), 8);
    assert_eq!(bundle.hotswap_gen8_to_gen9.new_generation(), 9);
    assert_eq!(bundle.hotswap_gen8_to_gen9.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen8_to_gen9.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen8_to_gen9.old_step_bound(), OUROBOROS_V_BLAKE3_GEN8_STEPS);
    assert_eq!(bundle.hotswap_gen8_to_gen9.new_step_bound(), OUROBOROS_V_BLAKE3_GEN9_STEPS);
    assert_eq!(bundle.hotswap_gen8_to_gen9.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen8_to_gen9.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen9_to_gen10.old_generation(), 9);
    assert_eq!(bundle.hotswap_gen9_to_gen10.new_generation(), 10);
    assert_eq!(bundle.hotswap_gen9_to_gen10.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen9_to_gen10.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen9_to_gen10.old_step_bound(), OUROBOROS_V_BLAKE3_GEN9_STEPS);
    assert_eq!(bundle.hotswap_gen9_to_gen10.new_step_bound(), OUROBOROS_V_BLAKE3_GEN10_STEPS);
    assert_eq!(bundle.hotswap_gen9_to_gen10.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen9_to_gen10.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen10_to_gen11.old_generation(), 10);
    assert_eq!(bundle.hotswap_gen10_to_gen11.new_generation(), 11);
    assert_eq!(bundle.hotswap_gen10_to_gen11.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen10_to_gen11.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen10_to_gen11.old_step_bound(), OUROBOROS_V_BLAKE3_GEN10_STEPS);
    assert_eq!(bundle.hotswap_gen10_to_gen11.new_step_bound(), OUROBOROS_V_BLAKE3_GEN11_STEPS);
    assert_eq!(bundle.hotswap_gen10_to_gen11.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen10_to_gen11.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen11_to_gen12.old_generation(), 11);
    assert_eq!(bundle.hotswap_gen11_to_gen12.new_generation(), 12);
    assert_eq!(bundle.hotswap_gen11_to_gen12.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen11_to_gen12.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen11_to_gen12.old_step_bound(), OUROBOROS_V_BLAKE3_GEN11_STEPS);
    assert_eq!(bundle.hotswap_gen11_to_gen12.new_step_bound(), OUROBOROS_V_BLAKE3_GEN12_STEPS);
    assert_eq!(bundle.hotswap_gen11_to_gen12.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen11_to_gen12.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.hotswap_gen12_to_gen13.old_generation(), 12);
    assert_eq!(bundle.hotswap_gen12_to_gen13.new_generation(), 13);
    assert_eq!(bundle.hotswap_gen12_to_gen13.old_code_bytes(), OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen12_to_gen13.new_code_bytes(), OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES);
    assert_eq!(bundle.hotswap_gen12_to_gen13.old_step_bound(), OUROBOROS_V_BLAKE3_GEN12_STEPS);
    assert_eq!(bundle.hotswap_gen12_to_gen13.new_step_bound(), OUROBOROS_V_BLAKE3_GEN13_STEPS);
    assert_eq!(bundle.hotswap_gen12_to_gen13.parent_reproofs_required(), 0);
    assert_eq!(bundle.hotswap_gen12_to_gen13.dag_chain_witness().node_count(), 64);
    assert!(bundle.receipt.genesis_anchored());
    assert!(bundle.receipt.self_admitted());
    assert!(bundle.receipt.four_way_parity());
    assert_eq!(bundle.receipt.hotswap_count(), 12);
    assert_eq!(bundle.receipt.dag_chain_witness().node_count(), 64);
    assert_eq!(bundle.receipt.manifest_root_witness().node_count(), 64);
    assert_eq!(bundle.receipt.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &bundle.receipt.manifest_root_witness().root_merkle_blake3(),
        bundle.snapshot.root_merkle_blake3()
    );
    assert!(bundle.receipt.manifest_root_witness().all_nodes_admitted());
    assert_eq!(bundle.receipt.multi_isa_witness().isa_count(), OUROBOROS_MULTI_ISA_COUNT);
    assert!(bundle.receipt.verify_receipt_digest());

    // 2. Build a real Lean 4.35 code-bound .npkg v3 package and admit via the
    //    Ouroboros-anchored + Verus-Genesis-witnessed runtime bridge.
    let fx = CodeBindFixture::get();
    let code = X86_ZERO_RET_FORMS[0];
    let npkg = build_code_bound_npkg_v3(fx, code, code);
    let (stmts, bindings) = fx.x86_policy_maps(&[(
        NpkgCoreIsaProfile::X86_64Avx2.as_str(),
        SYMBOL_NAME,
    )]);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let auth = pinned_auth(&npkg);

    let anchored = admit_npkg_v3_with_ouroboros_anchor(&npkg, &auth, &policy, &bundle.receipt)
        .expect("Ouroboros-anchored + Verus-Genesis admission must succeed");
    assert_eq!(anchored.verus_genesis_witness_count(), 1);
    assert_eq!(anchored.admitted().verus_genesis_witness_count(), 1);
    assert_eq!(anchored.binding().verus_genesis_witness_count(), 1);
    assert_eq!(anchored.ouroboros_node_count(), 64);
    assert_eq!(anchored.ouroboros_node_count(), OUROBOROS_STORE_TCB_NODE_COUNT);
    assert_eq!(anchored.anchor_blake3(), bundle.receipt.anchor_blake3());
    assert_eq!(anchored.dag_root_merkle_blake3(), bundle.snapshot.root_merkle_blake3());
    assert_eq!(anchored.fixed_point_receipt_blake3(), bundle.receipt.receipt_blake3());
    assert!(anchored.fixed_point_witness().genesis_anchored());
    assert!(anchored.fixed_point_witness().self_admitted());
    assert_eq!(anchored.dag_chain_witness().node_count(), 64);
    assert_eq!(anchored.dag_chain_witness().parent_reproofs_required(), 0);
    assert!(anchored.dag_chain_witness().genesis_anchored());
    assert_eq!(anchored.manifest_root_witness().node_count(), 64);
    assert_eq!(anchored.manifest_root_witness().min_required_nodes(), 64);
    assert_eq!(
        &anchored.manifest_root_witness().root_merkle_blake3(),
        bundle.snapshot.root_merkle_blake3()
    );
    assert!(anchored.manifest_root_witness().all_nodes_admitted());
    assert_eq!(
        anchored.manifest_root_witness(),
        bundle.receipt.manifest_root_witness()
    );
    assert_eq!(anchored.multi_isa_witness().isa_count(), OUROBOROS_MULTI_ISA_COUNT);
    assert_eq!(anchored.multi_isa_witness().x86_wire_id(), OUROBOROS_ISA_WIRE_X86_AVX2);
    assert_eq!(anchored.multi_isa_witness().aarch64_wire_id(), OUROBOROS_ISA_WIRE_AARCH64);
    assert_eq!(anchored.multi_isa_witness().riscv64_wire_id(), OUROBOROS_ISA_WIRE_RISCV64);
    assert_eq!(
        anchored.multi_isa_witness().spec_id(),
        bundle.receipt.multi_isa_witness().spec_id()
    );
    let witness = &anchored.admitted().verus_genesis_witnesses()[0];
    assert_eq!(witness.code_len(), code.len());
    assert!(witness.single_container_npkg_v3());
    assert!(witness.thm_references_code_def());
    assert!(witness.dev_key_rejected());

    // 2b. Explicit 3-ISA fat slice admission via Verus `verify_ouroboros_multi_isa_parity`.
    let root_spec = bundle.receipt.multi_isa_witness().spec_id();
    let valid_three_isa = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: code,
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: root_spec,
        aarch64_spec_id: root_spec,
        riscv64_spec_id: root_spec,
    };
    let anchored_3isa = admit_npkg_v3_with_ouroboros_anchor_and_multi_isa(
        &npkg,
        &auth,
        &policy,
        &bundle.receipt,
        &valid_three_isa,
    )
    .expect("explicit 3-ISA Ouroboros-anchored admission must succeed");
    assert_eq!(anchored_3isa.dag_chain_witness().node_count(), 64);
    assert_eq!(anchored_3isa.manifest_root_witness().node_count(), 64);
    assert_eq!(
        anchored_3isa.manifest_root_witness(),
        bundle.receipt.manifest_root_witness()
    );
    assert_eq!(anchored_3isa.multi_isa_witness().isa_count(), 3);
    assert_eq!(anchored_3isa.multi_isa_witness().spec_id(), root_spec);

    // Seal RX through the single existing RX_SEAL_SITES funnel via all 3 entry helpers.
    let mut port_a = SimulatedWxMemoryPort::new(64 * 1024);
    let sealed_a = seal_admitted_npkg_v3_rx(&mut port_a, anchored.admitted())
        .expect("seal via seal_admitted_npkg_v3_rx");
    assert_eq!(port_a.region_state(sealed_a.region_id()).unwrap(), WxPageState::RxClean);
    assert_eq!(&sealed_a.code_blake3(), blake3::hash(code).as_bytes());

    let mut port_b = SimulatedWxMemoryPort::new(64 * 1024);
    let sealed_b = seal_npkg_v3_for_host_isa(&mut port_b, anchored.admitted())
        .expect("seal via seal_npkg_v3_for_host_isa");
    assert_eq!(sealed_b.code_blake3(), sealed_a.code_blake3());

    let mut port_c = SimulatedWxMemoryPort::new(64 * 1024);
    let sealed_c = seal_ouroboros_anchored_npkg_v3_rx(&mut port_c, &anchored)
        .expect("seal via seal_ouroboros_anchored_npkg_v3_rx");
    assert_eq!(sealed_c.code_blake3(), sealed_a.code_blake3());

    // 3. Fat multi-ISA package produces 2 Verus GenesisCodeBoundWitnesses and seals host ISA only.
    let fat = fx.fat_npkg_v3(code, "noble_ouroboros_fat_kernel");
    let fat_auth = pinned_auth(&fat.bytes);
    let fat_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &fat.statements,
        symbol_bindings: &fat.bindings,
        limits: fx.limits,
    };
    let fat_anchored =
        admit_npkg_v3_with_ouroboros_anchor(&fat.bytes, &fat_auth, &fat_policy, &bundle.receipt)
            .expect("fat multi-ISA Ouroboros-anchored admission must succeed");
    assert_eq!(fat_anchored.verus_genesis_witness_count(), 2);
    assert_eq!(fat_anchored.admitted().verus_genesis_witnesses().len(), 2);
    let mut fat_port = SimulatedWxMemoryPort::new(64 * 1024);
    let fat_sealed = seal_ouroboros_anchored_npkg_v3_rx(&mut fat_port, &fat_anchored)
        .expect("fat host-ISA seal");
    assert_eq!(fat_port.region_state(fat_sealed.region_id()).unwrap(), WxPageState::RxClean);

    // 4. Negative Control A: Swapped / tampered symbol code bytes vs proof -> E_NPKG_V3_CODE_BINDING_MISMATCH.
    let swapped_npkg = build_code_bound_npkg_v3(fx, X86_ZERO_RET_FORMS[1], code);
    let swapped_auth = pinned_auth(&swapped_npkg);
    let swap_err = admit_npkg_v3_with_ouroboros_anchor(
        &swapped_npkg,
        &swapped_auth,
        &policy,
        &bundle.receipt,
    )
    .expect_err("swapped code bytes must fail closed");
    assert_eq!(swap_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // 5. Negative Control B: Raw byte tamper in shipped exec_text -> E_NPKG_V3_PROOF_TAMPERED.
    let st = verify_npkg_v3_structural_bytes(&npkg).expect("structural");
    let mut raw_tampered = npkg.clone();
    let flip_idx = usize::try_from(st.exec_text_off()).expect("exec_text_off");
    raw_tampered[flip_idx] ^= 0xff;
    let raw_err = admit_npkg_v3_with_ouroboros_anchor(
        &raw_tampered,
        &auth,
        &policy,
        &bundle.receipt,
    )
    .expect_err("raw exec_text byte flip must fail closed");
    assert_eq!(raw_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // 6. Negative Control C: Missing code binding -> E_NPKG_V3_BINDING_REQUIRED.
    let empty_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let missing_binding_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &empty_bindings,
        limits: fx.limits,
    };
    let bind_err = admit_npkg_v3_with_ouroboros_anchor(
        &npkg,
        &auth,
        &missing_binding_policy,
        &bundle.receipt,
    )
    .expect_err("missing code binding must fail closed");
    assert_eq!(bind_err.code, EMBED_E_NPKG_V3_BINDING_REQUIRED);

    // 7. Negative Control D: Wrong meaning closure -> E_NPKG_V3_MEANING_CLOSURE_MISMATCH.
    let mut bad_bindings = bindings.clone();
    for b in bad_bindings.values_mut() {
        b.meaning_closure_blake3[0] ^= 0x80;
    }
    let bad_meaning_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bad_bindings,
        limits: fx.limits,
    };
    let mc_err = admit_npkg_v3_with_ouroboros_anchor(
        &npkg,
        &auth,
        &bad_meaning_policy,
        &bundle.receipt,
    )
    .expect_err("wrong meaning closure must fail closed");
    assert_eq!(mc_err.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);

    // 8. Negative Control E: Dev-CI LMS key smuggle under ProductionRelease -> E_RELEASE_DEV_KEY_FORBIDDEN.
    let msg = st.canonical_lms_signing_message_v3();
    let (dev_pk, dev_sig) = dev_ci_lms_key_and_sig(&msg);
    let dev_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &dev_pk,
        signature: &dev_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let dev_err = admit_npkg_v3_with_ouroboros_anchor(
        &npkg,
        &dev_auth,
        &policy,
        &bundle.receipt,
    )
    .expect_err("dev CI LMS key under ProductionRelease must fail closed");
    assert_eq!(dev_err.code, EMBED_E_RELEASE_DEV_KEY_FORBIDDEN);

    // 9. Negative Control F: Unauthenticated keyless replay -> E_NPKG_V3_UNAUTHENTICATED.
    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let unauth_err = admit_npkg_v3_with_ouroboros_anchor(
        &npkg,
        &unauth,
        &policy,
        &bundle.receipt,
    )
    .expect_err("unauthenticated admission must fail closed");
    assert_eq!(unauth_err.code, EMBED_E_NPKG_V3_UNAUTHENTICATED);

    // 10. Negative Control G: Unanchored Genesis & 4-way divergence fail closed before receipt minting.
    let unanchored_err = GenesisAnchor::verify_and_anchor([0u8; 32], [1u8; 32], [2u8; 32])
        .expect_err("all-zero genesis anchor must fail closed");
    assert_eq!(unanchored_err.code, E_OUROBOROS_UNANCHORED_CIRCULAR);

    let mut divergent = FourWayParityDigests::canonical_agreeing(&anchor, &bundle.snapshot);
    divergent.wasm32_nssa_verdict_blake3[0] ^= 0x01;
    let div_err = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &bundle.snapshot, divergent)
        .expect_err("4-way parity divergence must fail closed");
    assert_eq!(div_err.code, E_OUROBOROS_FOUR_WAY_DIVERGENCE);

    // 11. Direct Verus `verify_genesis_delta_code_binding` negative controls.
    let mc = witness.meaning_closure_blake3();
    let mut bad_mc = mc;
    bad_mc[31] ^= 0x01;
    let mut tampered_code = code.to_vec();
    tampered_code[0] ^= 0x01;
    assert_eq!(
        verify_genesis_delta_code_binding(b"BADMAGIC", code, code, true, &mc, &mc, true),
        Err(OuroborosBindingError::NonNpkgV3Container)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&npkg, code, &tampered_code, true, &mc, &mc, true),
        Err(OuroborosBindingError::CodeBytesMismatch)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&npkg, code, code, false, &mc, &mc, true),
        Err(OuroborosBindingError::CodeDefNotReferenced)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&npkg, code, code, true, &mc, &bad_mc, true),
        Err(OuroborosBindingError::MeaningClosureMismatch)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&npkg, code, code, true, &mc, &mc, false),
        Err(OuroborosBindingError::DevKeyNotRejected)
    );

    // 12. Negative Control H: Mismatched 3-ISA roots & wire IDs fail closed in embed admission.
    let mut bad_root_spec = root_spec;
    bad_root_spec[31] ^= 0x01;
    let mismatched_arm_slices = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: code,
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: root_spec,
        aarch64_spec_id: bad_root_spec,
        riscv64_spec_id: root_spec,
    };
    let arm_err = admit_npkg_v3_with_ouroboros_anchor_and_multi_isa(
        &npkg,
        &auth,
        &policy,
        &bundle.receipt,
        &mismatched_arm_slices,
    )
    .expect_err("mismatched aarch64 spec_id must fail closed");
    assert_eq!(arm_err.code, EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    let drifted_all_slices = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: code,
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: b"\x13\x05\x00\x00\x67\x80\x00\x00",
        x86_spec_id: bad_root_spec,
        aarch64_spec_id: bad_root_spec,
        riscv64_spec_id: bad_root_spec,
    };
    let drift_err = admit_npkg_v3_with_ouroboros_anchor_and_multi_isa(
        &npkg,
        &auth,
        &policy,
        &bundle.receipt,
        &drifted_all_slices,
    )
    .expect_err("3-ISA spec_id drifted from receipt root must fail closed");
    assert_eq!(drift_err.code, EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    let empty_rv_slices = OuroborosMultiIsaSliceInput {
        x86_wire_id: OUROBOROS_ISA_WIRE_X86_AVX2,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
        x86_code_slice: code,
        aarch64_code_slice: b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
        riscv64_code_slice: &[],
        x86_spec_id: root_spec,
        aarch64_spec_id: root_spec,
        riscv64_spec_id: root_spec,
    };
    let empty_rv_err = admit_npkg_v3_with_ouroboros_anchor_and_multi_isa(
        &npkg,
        &auth,
        &policy,
        &bundle.receipt,
        &empty_rv_slices,
    )
    .expect_err("empty riscv64 slice must fail closed");
    assert_eq!(empty_rv_err.code, EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID);

    // 13. Direct Verus `verify_ouroboros_dag_chain_composition`, store 64-node transition floor,
    //     live Verus `verify_ouroboros_manifest_merkle_root`, and `verify_ouroboros_multi_isa_parity`
    //     forged-chain, forged-root, missing-node, and multi-ISA refutations.
    let missing_node_chain_err = verify_ouroboros_dag_chain_transition(
        true,
        true,
        true,
        63,
        0,
        7552,
        7552,
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        107864,
        107864,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .expect_err("63-node DAG chain missing a canonical node must fail closed");
    assert_eq!(missing_node_chain_err.code, E_OUROBOROS_DAG_CHAIN_INVALID);

    let live_root = *bundle.snapshot.root_merkle_blake3();
    let mut forged_root = live_root;
    forged_root[0] ^= 0x01;
    assert_eq!(
        EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID,
        E_OUROBOROS_MANIFEST_ROOT_INVALID
    );
    let verified_root = verify_ouroboros_manifest_root(64, live_root, live_root, true)
        .expect("live 64-node Verus manifest root must verify");
    assert_eq!(&verified_root, anchored.manifest_root_witness());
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
        verify_ouroboros_manifest_merkle_root(64, 64, 64, live_root, forged_root, true),
        Err(OuroborosBindingError::ManifestMerkleRootMismatch)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 63, 64, live_root, live_root, true),
        Err(OuroborosBindingError::ManifestInsufficientNodes)
    );
    assert_eq!(
        verify_ouroboros_manifest_merkle_root(64, 64, 64, live_root, live_root, false),
        Err(OuroborosBindingError::ManifestNodesNotAdmitted)
    );

    assert_eq!(
        verify_ouroboros_dag_chain_composition(
            true,
            true,
            true,
            13,
            0,
            848,
            848,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            9000,
            8900,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ),
        Err(OuroborosDagChainError::InsufficientDagNodes)
    );
    assert_eq!(
        verify_ouroboros_dag_chain_composition(
            true,
            true,
            true,
            64,
            1,
            7552,
            7552,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            107864,
            107848,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ),
        Err(OuroborosDagChainError::NonZeroParentReproofs)
    );
    assert_eq!(
        verify_ouroboros_dag_chain_composition(
            true,
            true,
            true,
            64,
            0,
            7552,
            7568,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            107864,
            107848,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ),
        Err(OuroborosDagChainError::TotalStackWidened)
    );
    assert_eq!(
        verify_ouroboros_dag_chain_composition(
            true,
            true,
            true,
            64,
            0,
            7552,
            7552,
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            107864,
            107865,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
            OUROBOROS_DAG_MIN_CT_LEVEL,
        ),
        Err(OuroborosDagChainError::TotalStepsRegressed)
    );
    assert_eq!(
        verify_ouroboros_multi_isa_parity(
            true,
            true,
            OUROBOROS_ISA_WIRE_X86_AVX2,
            OUROBOROS_ISA_WIRE_AARCH64,
            OUROBOROS_ISA_WIRE_RISCV64,
            code,
            b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            b"\x13\x05\x00\x00\x67\x80\x00\x00",
            &root_spec,
            &root_spec,
            &bad_root_spec,
        ),
        Err(OuroborosMultiIsaError::SpecIdMismatch)
    );
    assert_eq!(
        verify_ouroboros_multi_isa_parity(
            true,
            true,
            OUROBOROS_ISA_WIRE_AARCH64,
            OUROBOROS_ISA_WIRE_AARCH64,
            OUROBOROS_ISA_WIRE_RISCV64,
            code,
            b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6",
            b"\x13\x05\x00\x00\x67\x80\x00\x00",
            &root_spec,
            &root_spec,
            &root_spec,
        ),
        Err(OuroborosMultiIsaError::DuplicateIsaWireId)
    );
}
