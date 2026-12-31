#![forbid(unsafe_code)]
//! Live 2-peer loopback Iroh QUIC + 4 KiB Bao E2E tests for Track 2:
//! Gate-17 Verified Remote Compute & 64-Byte Linear Continuation Teleport
//! (`noble_iroh_store::ucm_remote_compute`, `NOBLE_UCM_COMPUTE_ALPN = b"noble-ucm-compute/v1"`).

use std::collections::BTreeSet;
use std::net::{Ipv4Addr, SocketAddr};

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, EndpointId, RelayUrl, SecretKey, TransportAddr};
use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_embed::spec_hotswap::{
    FrozenSpecId, E_BAO_LENGTH_MISMATCH, E_BAO_ROOT_MISMATCH, E_SPEC_HOTSWAP_ABI_MISMATCH,
    E_SPEC_HOTSWAP_CONTRACT_MISMATCH, E_SPEC_HOTSWAP_FUEL_WIDENED,
    E_SPEC_HOTSWAP_SPEC_ID_MISMATCH, E_SPEC_HOTSWAP_STACK_WIDENED,
};
use noble_iroh_store::bao_stream_verify::encode_bao_stream;
use noble_iroh_store::iroh_transport::TransportBindProfile;
use noble_iroh_store::ucm_remote_compute::{
    admit_and_seal_ucm_npkg_v3_via_spec_handle, cmd_ucm_remote_compute,
    compute_pure_eval_input_digest, compute_pure_eval_output_digest, compute_teleport_ack_digest,
    execute_deterministic_compute_steps, parse_bao_stream_json, send_raw_teleport_request_over_quic,
    send_raw_teleport_request_over_quic_with_key, ucm_compute_eval_over_quic_with_profile,
    validate_loopback_peer_addr, verify_remote_eval_response, BaseCheckpointRef,
    ComputeEvalClientRequest, ComputeWireResponse, ContinuationBinding, ContinuationIsaTag,
    ExpectedComputeBackend, IrohUcmComputePeer, LinearContinuationTable, LinearContinuationToken,
    OwnedRemoteComputeAuth, OwnedRemoteComputePolicy, TeleportAckDigestInputs,
    UcmComputeWireRequest, COMPUTE_REQ_KIND_TELEPORT, COMPUTE_RESP_STATUS_OK,
    DEFAULT_COMPUTE_ISA_TAG, E_COMPUTE_FUEL_EXCEEDED, E_COMPUTE_NON_LOOPBACK_PEER,
    E_COMPUTE_PEER_UNAUTHORIZED, E_COMPUTE_POLICY_MISMATCH, E_COMPUTE_REMOTE_TAMPER,
    E_COMPUTE_WIRE_LIMIT_EXCEEDED, E_CONT_ALREADY_CONSUMED, E_CONT_CAPACITY_EXCEEDED,
    E_CONT_STEP_REGRESSION, E_CONT_TAMPERED, LINEAR_CONT_MAGIC, LINEAR_CONT_TOKEN_BYTES,
    MAX_CLI_PEER_ADDR_JSON_BYTES, MAX_COMPUTE_WIRE_RESP_BYTES, MAX_TRACKED_CONTINUATIONS,
    NOBLE_UCM_COMPUTE_ALPN, REMOTE_COMPUTE_STEP_TRANSITION_KIND, REMOTE_COMPUTE_WX_BACKEND,
};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

const COMPUTE_SYMBOL: &str = "noble_remote_compute_fn";
const TEST_MAC_KEY: [u8; 32] = [0x9a; 32];

fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
    assert!(ro_end >= 4096 && ro_end % 4096 == 0);
    let mut buf = vec![0u8; ro_end + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..ro_end].fill(payload_tag);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_code_bound_npkg_v3(
    fx: &CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
    proof_code: &[u8],
    stack_bound_bytes: u32,
    payload_tag: u8,
) -> Vec<u8> {
    // 8 KiB RO segment + exec_text ensures Bao stream spans >= 3 4 KiB chunk groups.
    let payload = build_bound_x86_64_elf64(exec_text, 8192, payload_tag);
    let syms = [NpkgV3BuildSymbol {
        name: COMPUTE_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: &fx.proof_for(proof_code).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build code-bound .npkg v3")
}

fn make_contract(max_stack_bytes: u64, max_insn_bound: u64) -> RefinementCalleeContract {
    RefinementCalleeContract {
        param_types: vec![
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000").expect("in pred"),
        ],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000")
            .expect("out pred"),
        max_stack_bytes,
        max_insn_bound,
    }
}

fn pinned_auth_for_npkg(npkg_bytes: &[u8], pin_spec_id: bool) -> OwnedRemoteComputeAuth {
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).expect("structural v3");
    OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
        expected_spec_id: if pin_spec_id {
            Some(*view.spec_id())
        } else {
            None
        },
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    }
}

struct PolicySpec<'a> {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    dag_root: [u8; 32],
    expected_bao_root: [u8; 32],
    expected_branch: &'a str,
    expected_term_path: &'a str,
    cont_mac_key: [u8; 32],
    allowed_peers: Vec<EndpointId>,
    auth: OwnedRemoteComputeAuth,
}

fn make_policy(fx: &'static CodeBindFixture, spec: PolicySpec<'_>) -> OwnedRemoteComputePolicy {
    let (expected_statements, symbol_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), COMPUTE_SYMBOL)]);
    let allowed_source_peers: BTreeSet<EndpointId> = spec.allowed_peers.into_iter().collect();
    OwnedRemoteComputePolicy {
        expected_spec_id: spec.spec_id,
        expected_contract_id: spec.contract_id,
        expected_abi_id: spec.abi_id,
        expected_dag_root: spec.dag_root,
        expected_bao_root: spec.expected_bao_root,
        expected_branch: spec.expected_branch.to_string(),
        expected_term_path: spec.expected_term_path.to_string(),
        cont_mac_key: spec.cont_mac_key,
        allowed_source_peers,
        auth: spec.auth,
        base_checkpoint: BaseCheckpointRef::Static(&fx.checkpoint),
        expected_symbol_spec_ids: None,
        expected_statements,
        symbol_bindings,
        limits: fx.limits,
        callee_contract: make_contract(128, 1000),
        fuel_bound: 1000,
        max_stack_bytes: 128,
        expected_backend: ExpectedComputeBackend::SimulatedOnly,
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test1_live_gate17_remote_compute_and_64b_continuation_teleport() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x41; 32]);
    let contract_id = [0x52; 32];
    let abi_id = [0x63; 32];
    let dag_root = [0x74; 32];

    let code = x86_nop_padded(32);
    let npkg_bytes =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x11);
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode 4 KiB Bao stream");
    assert!(bao_stream.chunk_count >= 3);
    let bao_json = serde_json::to_string(&bao_stream).expect("serialize Bao JSON");

    let key_a = SecretKey::from_bytes(&[0x11; 32]);
    let peer_a_id = key_a.public();

    let policy_a = make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: bao_stream.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.kernel",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![peer_a_id],
            auth: pinned_auth_for_npkg(&npkg_bytes, true),
        },
    );
    let policy_b = policy_a.clone();

    // Reference uninterrupted local execution 0..10.
    let init_acc0 = 0x1234_5678_9abc_def0u64;
    let init_acc1 = 0x0fed_cba9_8765_4321u64;
    let (ref_acc0, ref_acc1) = execute_deterministic_compute_steps(
        spec_id.as_bytes(),
        &dag_root,
        0,
        10,
        init_acc0,
        init_acc1,
        1000,
    )
    .expect("reference 0..10");

    // Peer A admits locally via Gate-17 SpecHandle and executes steps 0..5.
    let bundle_a = policy_a.as_admission_bundle();
    let slot_a = admit_and_seal_ucm_npkg_v3_via_spec_handle(
        &bao_stream.root_hash,
        &bao_stream,
        &bundle_a,
    )
    .expect("Peer A Gate-17 admission via SpecHandle");
    assert_eq!(slot_a.wx_generation(), 1);
    assert_eq!(slot_a.wx_epoch(), 1);
    assert!(slot_a.execution_admitted());
    assert_eq!(slot_a.replayed_symbol_count(), 1);
    assert_eq!(slot_a.active_rx_region_count(), 1);
    assert_eq!(slot_a.max_stack_bytes(), 128);
    assert_eq!(slot_a.fuel_bound(), 1000);
    assert_eq!(slot_a.effective_fuel_bound(), 1000);

    let (mid_acc0, mid_acc1) = slot_a
        .execute_steps(&dag_root, 0, 5, init_acc0, init_acc1)
        .expect("Peer A steps 0..5");

    // Bind live loopback Peer A (key_a) and Peer B over Iroh QUIC.
    let peer_a = IrohUcmComputePeer::bind_loopback_with_key(policy_a, Some(key_a))
        .await
        .expect("bind Peer A");
    let peer_b = IrohUcmComputePeer::bind_loopback(policy_b)
        .await
        .expect("bind Peer B");
    let server_b = peer_b.spawn_accept_loop_bounded(Some(1));

    // Peer A suspends into exact 64-byte POD LinearContinuationToken.
    let token = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 5, mid_acc0, mid_acc1, 1001)
        .expect("suspend local continuation");
    let token_bytes = token.to_bytes();
    assert_eq!(token_bytes.len(), LINEAR_CONT_TOKEN_BYTES);
    assert_eq!(&token_bytes[0..4], &LINEAR_CONT_MAGIC);
    assert_eq!(token_bytes[4], 1);
    assert_eq!(token_bytes[5], ContinuationIsaTag::X86_64.to_u8());
    assert_eq!(token_bytes[6], 1);
    assert_eq!(token_bytes[7], 0);

    // Move linear token by value into live QUIC teleport Peer A -> Peer B for steps 5..10.
    let ack = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.kernel",
            token,
            &bao_json,
            10,
        )
        .await
        .expect("live QUIC continuation teleport Peer A -> Peer B");

    assert!(ack.gate17_admitted);
    assert_eq!(ack.wx_backend, REMOTE_COMPUTE_WX_BACKEND);
    assert!(!ack.native_rx_invoked);
    assert!(ack.native_execution_digest_hex.is_none());
    assert_eq!(ack.step_transition_kind, REMOTE_COMPUTE_STEP_TRANSITION_KIND);
    assert_eq!(ack.wx_generation, 1);
    assert_eq!(ack.wx_epoch, 1);
    assert_eq!(ack.replayed_symbol_count, 1);
    assert_eq!(ack.resumed_from_step, 5);
    assert_eq!(ack.completed_step, 10);
    assert_eq!(ack.final_acc0, ref_acc0);
    assert_eq!(ack.final_acc1, ref_acc1);
    assert_eq!(peer_b.admitted_count(), 1);
    assert_eq!(peer_b.rejected_count(), 0);
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 1);

    // Verify keyed ack digest binds rx_vaddr, replayed_symbol_count, gate17_admitted,
    // honest backend disclosure fields, and mac_key.
    let npkg_b3 = *blake3::hash(&npkg_bytes).as_bytes();
    let art_b3 = *slot_a.artifact_blake3();
    let base_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &TEST_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 1001,
        branch: "main",
        term_path: "compute.kernel",
        resumed_from_step: 5,
        completed_step: 10,
        final_acc0: ref_acc0,
        final_acc1: ref_acc1,
        wx_generation: 1,
        wx_epoch: 1,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: 1,
        gate17_admitted: true,
        wx_backend: REMOTE_COMPUTE_WX_BACKEND,
        native_rx_invoked: false,
        native_execution_digest: None,
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_eq!(ack.result_blake3, base_digest.to_hex());

    let diff_vaddr = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &TEST_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 1001,
        branch: "main",
        term_path: "compute.kernel",
        resumed_from_step: 5,
        completed_step: 10,
        final_acc0: ref_acc0,
        final_acc1: ref_acc1,
        wx_generation: 1,
        wx_epoch: 1,
        rx_vaddr: ack.rx_vaddr.wrapping_add(4096),
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: 1,
        gate17_admitted: true,
        wx_backend: REMOTE_COMPUTE_WX_BACKEND,
        native_rx_invoked: false,
        native_execution_digest: None,
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(diff_vaddr, base_digest);

    let diff_native_flag = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &TEST_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 1001,
        branch: "main",
        term_path: "compute.kernel",
        resumed_from_step: 5,
        completed_step: 10,
        final_acc0: ref_acc0,
        final_acc1: ref_acc1,
        wx_generation: 1,
        wx_epoch: 1,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: 1,
        gate17_admitted: true,
        wx_backend: REMOTE_COMPUTE_WX_BACKEND,
        native_rx_invoked: true,
        native_execution_digest: None,
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(diff_native_flag, base_digest);

    let dummy_exec_digest = [0x5au8; 32];
    let diff_exec_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &TEST_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 1001,
        branch: "main",
        term_path: "compute.kernel",
        resumed_from_step: 5,
        completed_step: 10,
        final_acc0: ref_acc0,
        final_acc1: ref_acc1,
        wx_generation: 1,
        wx_epoch: 1,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: 1,
        gate17_admitted: true,
        wx_backend: REMOTE_COMPUTE_WX_BACKEND,
        native_rx_invoked: false,
        native_execution_digest: Some(&dummy_exec_digest),
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(diff_exec_digest, base_digest);

    let wrong_key = [0x12u8; 32];
    let diff_key = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &wrong_key,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 1001,
        branch: "main",
        term_path: "compute.kernel",
        resumed_from_step: 5,
        completed_step: 10,
        final_acc0: ref_acc0,
        final_acc1: ref_acc1,
        wx_generation: 1,
        wx_epoch: 1,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: 1,
        gate17_admitted: true,
        wx_backend: REMOTE_COMPUTE_WX_BACKEND,
        native_rx_invoked: false,
        native_execution_digest: None,
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(diff_key, base_digest);

    server_b.await.expect("join Peer B server");
    peer_a.close().await;
    peer_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test2_zero_split_brain_and_anti_replay_over_live_quic() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x42; 32]);
    let contract_id = [0x53; 32];
    let abi_id = [0x64; 32];
    let dag_root = [0x75; 32];

    let code = x86_nop_padded(32);
    let npkg_bytes =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x22);
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode Bao");
    let bao_json = serde_json::to_string(&bao_stream).expect("serialize Bao JSON");

    let key_a = SecretKey::from_bytes(&[0x21; 32]);
    let key_replay = SecretKey::from_bytes(&[0x22; 32]);
    let policy_a = make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: bao_stream.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.split_test",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![key_a.public(), key_replay.public()],
            auth: pinned_auth_for_npkg(&npkg_bytes, true),
        },
    );
    let policy_b = policy_a.clone();
    let binding = policy_a.continuation_binding();

    let peer_a = IrohUcmComputePeer::bind_loopback_with_key(policy_a.clone(), Some(key_a))
        .await
        .expect("bind Peer A");
    let peer_b = IrohUcmComputePeer::bind_loopback(policy_b)
        .await
        .expect("bind Peer B");
    let server_b = peer_b.spawn_accept_loop_bounded(Some(2));

    let token = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 3, 11, 22, 2002)
        .expect("suspend token");
    let token_bytes = token.to_bytes();
    let token_hex = token.to_hex();

    // 1st teleport succeeds (consumes linear token by value).
    let ack = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.split_test",
            token,
            &bao_json,
            8,
        )
        .await
        .expect("first teleport must succeed");
    assert!(ack.gate17_admitted);
    assert_eq!(ack.wx_backend, REMOTE_COMPUTE_WX_BACKEND);
    assert!(!ack.native_rx_invoked);

    // Zero split-brain on source Peer A: local resume after teleport fails closed.
    let err_local_resume = peer_a
        .resume_local(&token_bytes)
        .expect_err("source peer must reject local resume after teleport");
    assert!(
        err_local_resume.contains(E_CONT_ALREADY_CONSUMED),
        "expected {E_CONT_ALREADY_CONSUMED}, got: {err_local_resume}"
    );

    // Zero split-brain on source Peer A: even a re-decoded copy fails closed before QUIC send.
    let token_dup =
        LinearContinuationToken::decode_verified(&token_bytes, &binding).expect("decode copy");
    let err_double_teleport = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.split_test",
            token_dup,
            &bao_json,
            8,
        )
        .await
        .expect_err("source peer must reject double teleport");
    assert!(
        err_double_teleport.contains(E_CONT_ALREADY_CONSUMED),
        "expected {E_CONT_ALREADY_CONSUMED}, got: {err_double_teleport}"
    );

    // Anti-replay on target Peer B: authorized peer replaying the same 64-byte wire token fails.
    let replay_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.split_test".to_string(),
        token_hex,
        npkg_bao_json: bao_json,
        target_steps: 8,
    };
    let err_remote_replay = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(key_replay),
        &replay_req,
    )
    .await
    .expect_err("target peer must reject replayed 64-byte token");
    assert!(
        err_remote_replay.contains(E_CONT_ALREADY_CONSUMED),
        "expected {E_CONT_ALREADY_CONSUMED}, got: {err_remote_replay}"
    );
    assert_eq!(peer_b.admitted_count(), 1);
    assert_eq!(peer_b.rejected_count(), 1);

    server_b.await.expect("join Peer B");
    peer_a.close().await;
    peer_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test3_one_bit_token_tamper_and_one_bit_bao_tamper_fail_closed() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x43; 32]);
    let contract_id = [0x54; 32];
    let abi_id = [0x65; 32];
    let dag_root = [0x76; 32];

    let code = x86_nop_padded(32);
    let npkg_bytes =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x33);
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode Bao");
    let valid_bao_json = serde_json::to_string(&bao_stream).expect("valid Bao JSON");

    // Tamper 1 bit in Bao chunk #0.
    let mut tampered_bao = bao_stream.clone();
    tampered_bao.packets[0].data[13] ^= 0x01;
    let tampered_bao_json = serde_json::to_string(&tampered_bao).expect("tampered Bao JSON");

    let client_key = SecretKey::from_bytes(&[0x31; 32]);
    let policy_b = make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: bao_stream.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.tamper",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![client_key.public()],
            auth: pinned_auth_for_npkg(&npkg_bytes, true),
        },
    );
    let binding = policy_b.continuation_binding();

    let peer_b = IrohUcmComputePeer::bind_loopback(policy_b.clone())
        .await
        .expect("bind Peer B");
    let server_b = peer_b.spawn_accept_loop_bounded(Some(3));

    let valid_token =
        LinearContinuationToken::mint(&binding, ContinuationIsaTag::X86_64, 4, 777, 888, 3003);

    // 3a: 1-bit Bao chunk-0 tamper fails with E_BAO_ROOT_MISMATCH BEFORE consuming token!
    let bad_bao_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.tamper".to_string(),
        token_hex: valid_token.to_hex(),
        npkg_bao_json: tampered_bao_json,
        target_steps: 9,
    };
    let err_bao = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(client_key.clone()),
        &bad_bao_req,
    )
    .await
    .expect_err("1-bit Bao tamper must fail closed");
    assert!(
        err_bao.contains(E_BAO_ROOT_MISMATCH),
        "expected {E_BAO_ROOT_MISMATCH}, got: {err_bao}"
    );
    assert_eq!(peer_b.admitted_count(), 0);
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // 3b: 1-bit tamper in 64-byte continuation token (flip 1 bit in acc0 byte [32]) fails!
    let mut bad_token_bytes = valid_token.to_bytes();
    bad_token_bytes[32] ^= 0x01;
    let bad_token_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.tamper".to_string(),
        token_hex: hex::encode(bad_token_bytes),
        npkg_bao_json: valid_bao_json.clone(),
        target_steps: 9,
    };
    let err_tok = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(client_key.clone()),
        &bad_token_req,
    )
    .await
    .expect_err("1-bit token tamper must fail closed");
    assert!(
        err_tok.contains(E_CONT_TAMPERED),
        "expected {E_CONT_TAMPERED}, got: {err_tok}"
    );
    assert_eq!(peer_b.admitted_count(), 0);
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // 3c: Proof that neither failed attack consumed the token — valid request still succeeds!
    let good_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.tamper".to_string(),
        token_hex: valid_token.to_hex(),
        npkg_bao_json: valid_bao_json,
        target_steps: 9,
    };
    let ack = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(client_key),
        &good_req,
    )
    .await
    .expect("untampered request after rejected tampers must succeed");
    assert!(ack.gate17_admitted);
    assert_eq!(ack.wx_backend, REMOTE_COMPUTE_WX_BACKEND);
    assert!(!ack.native_rx_invoked);
    assert_eq!(peer_b.admitted_count(), 1);
    assert_eq!(peer_b.rejected_count(), 2);

    server_b.await.expect("join Peer B");
    peer_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test4_gate17_attack_refusals_over_live_quic() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x44; 32]);
    let wrong_spec_id = FrozenSpecId::from_bytes([0xee; 32]);
    let contract_id = [0x55; 32];
    let abi_id = [0x66; 32];
    let dag_root = [0x77; 32];

    let client_key = SecretKey::from_bytes(&[0x41; 32]);
    let binding = ContinuationBinding {
        mac_key: &TEST_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        branch: "main",
        term_path: "compute.attack",
    };
    let token =
        LinearContinuationToken::mint(&binding, ContinuationIsaTag::X86_64, 2, 10, 20, 4004);

    // 4a. Swapped machine code (valid proof for X86_ZERO_RET_FORMS[0], container carries [1]).
    let swapped_npkg = build_code_bound_npkg_v3(
        fx,
        spec_id,
        contract_id,
        abi_id,
        X86_ZERO_RET_FORMS[1],
        X86_ZERO_RET_FORMS[0],
        64,
        0x41,
    );
    let swapped_bao = encode_bao_stream(&swapped_npkg).expect("encode swapped Bao");
    let swapped_bao_json = serde_json::to_string(&swapped_bao).expect("serialize swapped Bao");

    let peer_swap = IrohUcmComputePeer::bind_loopback(make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: swapped_bao.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.attack",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![client_key.public()],
            auth: pinned_auth_for_npkg(&swapped_npkg, false),
        },
    ))
    .await
    .expect("bind swap peer");
    let srv_swap = peer_swap.spawn_accept_loop_bounded(Some(1));
    let err_swap = send_raw_teleport_request_over_quic_with_key(
        peer_swap.endpoint_addr(),
        Some(client_key.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.attack".to_string(),
            token_hex: token.to_hex(),
            npkg_bao_json: swapped_bao_json,
            target_steps: 5,
        },
    )
    .await
    .expect_err("swapped machine code must be rejected by Peer B SpecHandle");
    assert!(
        err_swap.contains(E_NPKG_V3_CODE_BINDING_MISMATCH),
        "expected {E_NPKG_V3_CODE_BINDING_MISMATCH}, got: {err_swap}"
    );
    assert_eq!(peer_swap.admitted_count(), 0);
    assert_eq!(peer_swap.tracked_continuations().expect("tracked"), 0);
    srv_swap.await.expect("join swap server");
    peer_swap.close().await;

    // 4b. Wrong spec_id (valid code-bound proof for wrong_spec_id; Peer B pins spec_id).
    let wrong_spec_npkg = build_code_bound_npkg_v3(
        fx,
        wrong_spec_id,
        contract_id,
        abi_id,
        X86_ZERO_RET_FORMS[0],
        X86_ZERO_RET_FORMS[0],
        64,
        0x42,
    );
    let wrong_spec_bao = encode_bao_stream(&wrong_spec_npkg).expect("encode wrong spec Bao");
    let wrong_spec_bao_json =
        serde_json::to_string(&wrong_spec_bao).expect("serialize wrong spec Bao");

    let peer_spec = IrohUcmComputePeer::bind_loopback(make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: wrong_spec_bao.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.attack",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![client_key.public()],
            auth: pinned_auth_for_npkg(&wrong_spec_npkg, false),
        },
    ))
    .await
    .expect("bind wrong-spec peer");
    let srv_spec = peer_spec.spawn_accept_loop_bounded(Some(1));
    let err_spec = send_raw_teleport_request_over_quic_with_key(
        peer_spec.endpoint_addr(),
        Some(client_key.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.attack".to_string(),
            token_hex: token.to_hex(),
            npkg_bao_json: wrong_spec_bao_json,
            target_steps: 5,
        },
    )
    .await
    .expect_err("wrong spec_id must be rejected by Peer B SpecHandle");
    assert!(
        err_spec.contains(E_SPEC_HOTSWAP_SPEC_ID_MISMATCH),
        "expected {E_SPEC_HOTSWAP_SPEC_ID_MISMATCH}, got: {err_spec}"
    );
    assert_eq!(peer_spec.admitted_count(), 0);
    assert_eq!(peer_spec.tracked_continuations().expect("tracked"), 0);
    srv_spec.await.expect("join wrong-spec server");
    peer_spec.close().await;

    // 4c. Unauthenticated bundle (keyless auth with zero pins).
    let valid_npkg = build_code_bound_npkg_v3(
        fx,
        spec_id,
        contract_id,
        abi_id,
        X86_ZERO_RET_FORMS[0],
        X86_ZERO_RET_FORMS[0],
        64,
        0x43,
    );
    let valid_bao = encode_bao_stream(&valid_npkg).expect("encode valid Bao");
    let valid_bao_json = serde_json::to_string(&valid_bao).expect("serialize valid Bao");

    let peer_unauth = IrohUcmComputePeer::bind_loopback(make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: valid_bao.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.attack",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![client_key.public()],
            auth: OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: None,
                expected_artifact_blake3: None,
            },
        },
    ))
    .await
    .expect("bind unauth peer");
    let srv_unauth = peer_unauth.spawn_accept_loop_bounded(Some(1));
    let err_unauth = send_raw_teleport_request_over_quic_with_key(
        peer_unauth.endpoint_addr(),
        Some(client_key),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.attack".to_string(),
            token_hex: token.to_hex(),
            npkg_bao_json: valid_bao_json,
            target_steps: 5,
        },
    )
    .await
    .expect_err("unauthenticated bundle must be rejected by Peer B SpecHandle");
    assert!(
        err_unauth.contains(E_NPKG_V3_UNAUTHENTICATED),
        "expected {E_NPKG_V3_UNAUTHENTICATED}, got: {err_unauth}"
    );
    assert_eq!(peer_unauth.admitted_count(), 0);
    assert_eq!(peer_unauth.tracked_continuations().expect("tracked"), 0);
    srv_unauth.await.expect("join unauth server");
    peer_unauth.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test5_non_loopback_peer_addr_and_strict_cli_flag_parser() {
    let dummy_id = SecretKey::from_bytes(&[0x99; 32]).public();

    // 5a: Public WAN IPv4 address rejected fail-fast.
    let wan_addr = EndpointAddr::from_parts(
        dummy_id,
        [TransportAddr::Ip(SocketAddr::from((
            Ipv4Addr::new(8, 8, 8, 8),
            4433,
        )))],
    );
    let err_wan_direct =
        validate_loopback_peer_addr(&wan_addr).expect_err("WAN IPv4 must fail Gate 5");
    assert!(
        err_wan_direct.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER}, got: {err_wan_direct}"
    );

    let dummy_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.wan".to_string(),
        token_hex: "00".repeat(LINEAR_CONT_TOKEN_BYTES),
        npkg_bao_json: "{}".to_string(),
        target_steps: 1,
    };
    let err_wan_rpc = send_raw_teleport_request_over_quic(wan_addr.clone(), &dummy_req)
        .await
        .expect_err("WAN QUIC dial must fail fast before binding");
    assert!(
        err_wan_rpc.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER}, got: {err_wan_rpc}"
    );

    // 5b: Relay URL rejected fail-fast (even when paired with loopback IP).
    let relay_url: RelayUrl = "https://relay.example.com/".parse().expect("parse relay");
    let relay_addr = EndpointAddr::from_parts(
        dummy_id,
        [
            TransportAddr::Relay(relay_url),
            TransportAddr::Ip(SocketAddr::from((Ipv4Addr::LOCALHOST, 4433))),
        ],
    );
    let err_relay =
        validate_loopback_peer_addr(&relay_addr).expect_err("relay URL must fail Gate 5");
    assert!(
        err_relay.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER}, got: {err_relay}"
    );

    // 5c: Empty IP address set AND port-0 loopback IP rejected fail-fast.
    let empty_addr = EndpointAddr::from_parts(dummy_id, std::iter::empty::<TransportAddr>());
    let err_empty =
        validate_loopback_peer_addr(&empty_addr).expect_err("empty IPs must fail Gate 5");
    assert!(
        err_empty.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER}, got: {err_empty}"
    );

    let port0_addr = EndpointAddr::from_parts(
        dummy_id,
        [TransportAddr::Ip(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))],
    );
    let err_port0 =
        validate_loopback_peer_addr(&port0_addr).expect_err("port-0 loopback peer must fail");
    assert!(
        err_port0.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER}, got: {err_port0}"
    );

    // 5d: CLI --help succeeds cleanly, while unknown/duplicate/flag-like/oversized flags fail closed.
    cmd_ucm_remote_compute(&["--help".to_string()])
        .await
        .expect("CLI --help must succeed");

    let err_unknown = cmd_ucm_remote_compute(&[
        "--store-dir".to_string(),
        "/tmp/unused".to_string(),
        "--peer-addr-json".to_string(),
        "{}".to_string(),
        "--term".to_string(),
        "a.b".to_string(),
        "--dry-run".to_string(),
    ])
    .await
    .expect_err("unknown flag --dry-run must be rejected");
    assert!(
        err_unknown.contains("--dry-run"),
        "expected unknown flag error for --dry-run, got: {err_unknown}"
    );

    let err_dup = cmd_ucm_remote_compute(&[
        "--store-dir".to_string(),
        "/tmp/a".to_string(),
        "--store-dir".to_string(),
        "/tmp/b".to_string(),
        "--peer-addr-json".to_string(),
        "{}".to_string(),
        "--term".to_string(),
        "a.b".to_string(),
    ])
    .await
    .expect_err("duplicate --store-dir must be rejected");
    assert!(
        err_dup.contains("duplicate"),
        "expected duplicate flag error, got: {err_dup}"
    );

    let err_flag_like = cmd_ucm_remote_compute(&[
        "--store-dir".to_string(),
        "--term".to_string(),
        "a.b".to_string(),
        "--peer-addr-json".to_string(),
        "{}".to_string(),
    ])
    .await
    .expect_err("flag-like value must be rejected");
    assert!(
        err_flag_like.contains("flag-like"),
        "expected flag-like value error, got: {err_flag_like}"
    );

    let oversized_peer_json = "x".repeat(MAX_CLI_PEER_ADDR_JSON_BYTES + 1);
    let err_oversize = cmd_ucm_remote_compute(&[
        "--store-dir".to_string(),
        "/tmp/a".to_string(),
        "--peer-addr-json".to_string(),
        oversized_peer_json,
        "--term".to_string(),
        "a.b".to_string(),
    ])
    .await
    .expect_err("oversized --peer-addr-json must be rejected");
    assert!(
        err_oversize.contains(E_COMPUTE_WIRE_LIMIT_EXCEEDED),
        "expected {E_COMPUTE_WIRE_LIMIT_EXCEEDED}, got: {err_oversize}"
    );

    // 5e: --peer-addr-json MUST be validated BEFORE contacting --execd-socket (B-P2-1).
    let wan_addr_json = serde_json::to_string(&wan_addr).expect("serialize wan addr");
    let err_peer_before_execd = cmd_ucm_remote_compute(&[
        "--store-dir".to_string(),
        "/tmp/a".to_string(),
        "--peer-addr-json".to_string(),
        wan_addr_json,
        "--term".to_string(),
        "a.b".to_string(),
        "--execd-socket".to_string(),
        "/nonexistent/execd.sock".to_string(),
    ])
    .await
    .expect_err("WAN peer-addr must fail BEFORE execd-socket check");
    assert!(
        err_peer_before_execd.contains(E_COMPUTE_NON_LOOPBACK_PEER),
        "expected {E_COMPUTE_NON_LOOPBACK_PEER} before execd socket error, got: {err_peer_before_execd}"
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test6_keyed_mac_forgery_unauthorized_peer_policy_pins_and_local_digest_binding() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x46; 32]);
    let contract_id = [0x57; 32];
    let abi_id = [0x68; 32];
    let dag_root = [0x79; 32];

    let code = x86_nop_padded(32);
    let npkg_bytes =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x61);
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode Bao");
    let bao_json = serde_json::to_string(&bao_stream).expect("serialize Bao JSON");

    // Different valid .npkg producing a different Bao root (tests consumer-pinned expected_bao_root).
    let other_npkg =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x62);
    let other_bao = encode_bao_stream(&other_npkg).expect("encode other Bao");
    assert_ne!(other_bao.root_hash, bao_stream.root_hash);
    let other_bao_json = serde_json::to_string(&other_bao).expect("serialize other Bao JSON");

    let allowed_key = SecretKey::from_bytes(&[0x61; 32]);

    let policy_b = make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: bao_stream.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.pinned",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![allowed_key.public()],
            auth: pinned_auth_for_npkg(&npkg_bytes, true),
        },
    );
    let valid_binding = policy_b.continuation_binding();
    let valid_token =
        LinearContinuationToken::mint(&valid_binding, ContinuationIsaTag::X86_64, 2, 10, 20, 6001);

    let peer_b = IrohUcmComputePeer::bind_loopback(policy_b.clone())
        .await
        .expect("bind Peer B");
    // R2-P1-1: Unauthorized peer rejections MUST NOT burn `max_requests` or stall `conn_sem`!
    // Only the 4 authorized requests (6b x2, 6c, 6d) count toward the bound of 4.
    let server_b = peer_b.spawn_accept_loop_bounded(Some(4));

    // 6a: Multiple unauthorized peers fail closed synchronously BEFORE decoding, allocating
    // continuation slots, burning `max_requests`, or stalling `conn_sem`!
    let valid_wire_req = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.pinned".to_string(),
        token_hex: valid_token.to_hex(),
        npkg_bao_json: bao_json.clone(),
        target_steps: 5,
    };
    for attempt in 0..3u8 {
        let rogue_key = SecretKey::from_bytes(&[0x62u8.wrapping_add(attempt); 32]);
        let err_unauth_peer = send_raw_teleport_request_over_quic_with_key(
            peer_b.endpoint_addr(),
            Some(rogue_key),
            &valid_wire_req,
        )
        .await
        .expect_err("unauthorized peer must be rejected");
        assert!(
            err_unauth_peer.contains(E_COMPUTE_PEER_UNAUTHORIZED),
            "expected {E_COMPUTE_PEER_UNAUTHORIZED}, got: {err_unauth_peer}"
        );
    }
    assert_eq!(peer_b.served_requests(), 0);
    assert_eq!(peer_b.admitted_count(), 0);
    assert_eq!(peer_b.rejected_count(), 3);
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // 6b: Authorized peer with forged unkeyed / wrong-key continuation token fails E_CONT_TAMPERED.
    let wrong_mac_key = [0x01u8; 32];
    let wrong_key_binding = ContinuationBinding {
        mac_key: &wrong_mac_key,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        branch: "main",
        term_path: "compute.pinned",
    };
    let forged_wrong_key = LinearContinuationToken::mint(
        &wrong_key_binding,
        ContinuationIsaTag::X86_64,
        2,
        10,
        20,
        6002,
    );
    let err_forged_key = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(allowed_key.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.pinned".to_string(),
            token_hex: forged_wrong_key.to_hex(),
            npkg_bao_json: bao_json.clone(),
            target_steps: 5,
        },
    )
    .await
    .expect_err("wrong MAC key token must be rejected");
    assert!(
        err_forged_key.contains(E_CONT_TAMPERED),
        "expected {E_CONT_TAMPERED}, got: {err_forged_key}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // Also forge an unkeyed BLAKE3 tag directly on wire bytes and confirm E_CONT_TAMPERED!
    let mut unkeyed_raw = valid_token.to_bytes();
    let mut unkeyed_h = blake3::Hasher::new();
    unkeyed_h.update(b"noble-linear-cont/v1\0");
    unkeyed_h.update(&unkeyed_raw[0..56]);
    unkeyed_h.update(spec_id.as_bytes());
    unkeyed_h.update(&dag_root);
    unkeyed_raw[56..64].copy_from_slice(&unkeyed_h.finalize().as_bytes()[0..8]);
    let err_unkeyed = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(allowed_key.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.pinned".to_string(),
            token_hex: hex::encode(unkeyed_raw),
            npkg_bao_json: bao_json.clone(),
            target_steps: 5,
        },
    )
    .await
    .expect_err("unkeyed forged continuation tag must be rejected");
    assert!(
        err_unkeyed.contains(E_CONT_TAMPERED),
        "expected {E_CONT_TAMPERED}, got: {err_unkeyed}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // 6c: Consumer-pinned expected_bao_root mismatch rejects even a self-consistent Bao stream!
    let err_bao_pin = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(allowed_key.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.pinned".to_string(),
            token_hex: valid_token.to_hex(),
            npkg_bao_json: other_bao_json,
            target_steps: 5,
        },
    )
    .await
    .expect_err("unpinned Bao root must fail closed with E_BAO_ROOT_MISMATCH");
    assert!(
        err_bao_pin.contains(E_BAO_ROOT_MISMATCH),
        "expected {E_BAO_ROOT_MISMATCH}, got: {err_bao_pin}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // 6d: Consumer-pinned branch/term_path mismatch fails with E_COMPUTE_POLICY_MISMATCH!
    let err_policy = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(allowed_key),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.wrong_term".to_string(),
            token_hex: valid_token.to_hex(),
            npkg_bao_json: bao_json,
            target_steps: 5,
        },
    )
    .await
    .expect_err("mismatched term_path must fail with E_COMPUTE_POLICY_MISMATCH");
    assert!(
        err_policy.contains(E_COMPUTE_POLICY_MISMATCH),
        "expected {E_COMPUTE_POLICY_MISMATCH}, got: {err_policy}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    server_b.await.expect("join Peer B");
    peer_b.close().await;

    // 6e: Local Suspended([u8; 32]) digest binding rejects mismatched token for same nonce!
    let mut table = LinearContinuationTable::new();
    let _orig = table
        .suspend(&valid_binding, ContinuationIsaTag::X86_64, 2, 10, 20, 7777)
        .expect("suspend orig");
    let spoofed_same_nonce = LinearContinuationToken::mint(
        &valid_binding,
        ContinuationIsaTag::X86_64,
        2,
        999,
        20,
        7777,
    );
    let spoofed_bytes = spoofed_same_nonce.to_bytes();
    let err_resume_spoof = table
        .consume_and_resume(&spoofed_bytes, &valid_binding)
        .expect_err("consume_and_resume must reject mismatched Suspended token digest");
    assert!(
        err_resume_spoof.contains(E_CONT_TAMPERED),
        "expected {E_CONT_TAMPERED}, got: {err_resume_spoof}"
    );
    let err_tele_spoof = table
        .mark_teleported(spoofed_same_nonce, &valid_binding)
        .expect_err("mark_teleported must reject mismatched Suspended token digest");
    assert!(
        err_tele_spoof.contains(E_CONT_TAMPERED),
        "expected {E_CONT_TAMPERED}, got: {err_tele_spoof}"
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test7_pre_burn_regression_fuel_capacity_dup_json_bao_cap_and_non_widening_upgrade() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x47; 32]);
    let contract_id = [0x58; 32];
    let abi_id = [0x69; 32];
    let dag_root = [0x7a; 32];

    let code = x86_nop_padded(32);
    let npkg_bytes =
        build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code, &code, 64, 0x71);
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode Bao");
    let bao_json = serde_json::to_string(&bao_stream).expect("serialize Bao JSON");

    let key_a = SecretKey::from_bytes(&[0x71; 32]);
    let mut policy_a = make_policy(
        fx,
        PolicySpec {
            spec_id,
            contract_id,
            abi_id,
            dag_root,
            expected_bao_root: bao_stream.root_hash,
            expected_branch: "main",
            expected_term_path: "compute.bounds",
            cont_mac_key: TEST_MAC_KEY,
            allowed_peers: vec![key_a.public()],
            auth: pinned_auth_for_npkg(&npkg_bytes, true),
        },
    );
    // Test P2-2: contract max_insn_bound (50) < policy.fuel_bound (1000) -> effective bound is 50!
    policy_a.callee_contract = make_contract(128, 50);
    policy_a.fuel_bound = 1000;
    let policy_b = policy_a.clone();
    let binding = policy_a.continuation_binding();

    // Verify slot enforces effective_fuel_bound() == 50.
    let bundle_a = policy_a.as_admission_bundle();
    let mut slot = admit_and_seal_ucm_npkg_v3_via_spec_handle(
        &bao_stream.root_hash,
        &bao_stream,
        &bundle_a,
    )
    .expect("admit slot");
    assert_eq!(slot.effective_fuel_bound(), 50);
    let err_slot_fuel = slot
        .execute_steps(&dag_root, 0, 51, 1, 2)
        .expect_err("51 steps must exceed contract max_insn_bound 50");
    assert!(
        err_slot_fuel.contains(E_COMPUTE_FUEL_EXCEEDED),
        "expected {E_COMPUTE_FUEL_EXCEEDED}, got: {err_slot_fuel}"
    );

    // P2-2: upgrade_bao_stream rejects widening fuel_bound, widening max_stack_bytes,
    // and identity mismatches (spec_id / contract_id / abi_id).
    let mut wide_fuel_policy = policy_a.clone();
    wide_fuel_policy.fuel_bound = 1001;
    let err_wide_fuel = slot
        .upgrade_bao_stream(
            &bao_stream.root_hash,
            &bao_stream,
            &wide_fuel_policy.as_admission_bundle(),
        )
        .expect_err("widening fuel_bound must fail");
    assert!(
        err_wide_fuel.contains(E_SPEC_HOTSWAP_FUEL_WIDENED),
        "expected {E_SPEC_HOTSWAP_FUEL_WIDENED}, got: {err_wide_fuel}"
    );

    let mut wide_stack_policy = policy_a.clone();
    wide_stack_policy.max_stack_bytes = 256;
    let err_wide_stack = slot
        .upgrade_bao_stream(
            &bao_stream.root_hash,
            &bao_stream,
            &wide_stack_policy.as_admission_bundle(),
        )
        .expect_err("widening max_stack_bytes must fail");
    assert!(
        err_wide_stack.contains(E_SPEC_HOTSWAP_STACK_WIDENED),
        "expected {E_SPEC_HOTSWAP_STACK_WIDENED}, got: {err_wide_stack}"
    );

    let mut bad_spec_policy = policy_a.clone();
    bad_spec_policy.expected_spec_id = FrozenSpecId::from_bytes([0xfe; 32]);
    let err_up_spec = slot
        .upgrade_bao_stream(
            &bao_stream.root_hash,
            &bao_stream,
            &bad_spec_policy.as_admission_bundle(),
        )
        .expect_err("spec_id mismatch on upgrade must fail");
    assert!(
        err_up_spec.contains(E_SPEC_HOTSWAP_SPEC_ID_MISMATCH),
        "expected {E_SPEC_HOTSWAP_SPEC_ID_MISMATCH}, got: {err_up_spec}"
    );

    let mut bad_contract_policy = policy_a.clone();
    bad_contract_policy.expected_contract_id = [0xfd; 32];
    let err_up_contract = slot
        .upgrade_bao_stream(
            &bao_stream.root_hash,
            &bao_stream,
            &bad_contract_policy.as_admission_bundle(),
        )
        .expect_err("contract_id mismatch on upgrade must fail");
    assert!(
        err_up_contract.contains(E_SPEC_HOTSWAP_CONTRACT_MISMATCH),
        "expected {E_SPEC_HOTSWAP_CONTRACT_MISMATCH}, got: {err_up_contract}"
    );

    let mut bad_abi_policy = policy_a.clone();
    bad_abi_policy.expected_abi_id = [0xfc; 32];
    let err_up_abi = slot
        .upgrade_bao_stream(
            &bao_stream.root_hash,
            &bao_stream,
            &bad_abi_policy.as_admission_bundle(),
        )
        .expect_err("abi_id mismatch on upgrade must fail");
    assert!(
        err_up_abi.contains(E_SPEC_HOTSWAP_ABI_MISMATCH),
        "expected {E_SPEC_HOTSWAP_ABI_MISMATCH}, got: {err_up_abi}"
    );

    // P2-1: parse_bao_stream_json rejects packet-count mismatch (extra packet).
    let mut extra_pkt_bao = bao_stream.clone();
    let cloned_pkt = extra_pkt_bao.packets[0].clone();
    extra_pkt_bao.packets.push(cloned_pkt);
    let extra_pkt_json = serde_json::to_string(&extra_pkt_bao).expect("serialize extra pkt");
    let err_pkt_cap =
        parse_bao_stream_json(&extra_pkt_json).expect_err("extra Bao packet must be rejected");
    assert!(
        err_pkt_cap.contains(E_BAO_LENGTH_MISMATCH),
        "expected {E_BAO_LENGTH_MISMATCH}, got: {err_pkt_cap}"
    );

    // Live 2-peer tests for pre-burn step regression, fuel exceeded, and duplicate JSON keys!
    let peer_a = IrohUcmComputePeer::bind_loopback_with_key(policy_a.clone(), Some(key_a.clone()))
        .await
        .expect("bind Peer A");
    let peer_b = IrohUcmComputePeer::bind_loopback(policy_b)
        .await
        .expect("bind Peer B");
    let server_b = peer_b.spawn_accept_loop_bounded(Some(4));

    let tok_src = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 10, 1, 2, 7001)
        .expect("suspend source token");
    let tok_src_bytes = tok_src.to_bytes();

    // P1-3 Source pre-burn: target_steps < step_index fails E_CONT_STEP_REGRESSION without burning!
    let err_src_reg = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.bounds",
            tok_src,
            &bao_json,
            9,
        )
        .await
        .expect_err("source must reject step regression before burning token");
    assert!(
        err_src_reg.contains(E_CONT_STEP_REGRESSION),
        "expected {E_CONT_STEP_REGRESSION}, got: {err_src_reg}"
    );

    // P1-3 Source pre-burn: delta > effective_fuel_bound (50) fails E_COMPUTE_FUEL_EXCEEDED without burning!
    let tok_src_retry1 =
        LinearContinuationToken::decode_verified(&tok_src_bytes, &binding).expect("redecode");
    let err_src_fuel = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.bounds",
            tok_src_retry1,
            &bao_json,
            61,
        )
        .await
        .expect_err("source must reject fuel overflow before burning token");
    assert!(
        err_src_fuel.contains(E_COMPUTE_FUEL_EXCEEDED),
        "expected {E_COMPUTE_FUEL_EXCEEDED}, got: {err_src_fuel}"
    );

    // P1-3 Receiver pre-burn: E_CONT_STEP_REGRESSION over QUIC leaves tracked_continuations == 0!
    let err_recv_reg = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(key_a.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.bounds".to_string(),
            token_hex: hex::encode(tok_src_bytes),
            npkg_bao_json: bao_json.clone(),
            target_steps: 9,
        },
    )
    .await
    .expect_err("receiver must reject step regression before burning");
    assert!(
        err_recv_reg.contains(E_CONT_STEP_REGRESSION),
        "expected {E_CONT_STEP_REGRESSION}, got: {err_recv_reg}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // P1-3 Receiver pre-burn: E_COMPUTE_FUEL_EXCEEDED over QUIC leaves tracked_continuations == 0!
    let err_recv_fuel = send_raw_teleport_request_over_quic_with_key(
        peer_b.endpoint_addr(),
        Some(key_a.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.bounds".to_string(),
            token_hex: hex::encode(tok_src_bytes),
            npkg_bao_json: bao_json.clone(),
            target_steps: 61,
        },
    )
    .await
    .expect_err("receiver must reject fuel overflow before burning");
    assert!(
        err_recv_fuel.contains(E_COMPUTE_FUEL_EXCEEDED),
        "expected {E_COMPUTE_FUEL_EXCEEDED}, got: {err_recv_fuel}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // Duplicate JSON keys over live QUIC rejected fail-closed before touching continuation table!
    let dup_json_payload = concat!(
        r#"{"op":"teleport_continuation","branch":"main","branch":"evil","#,
        r#""term_path":"compute.bounds","token_hex":"00","npkg_bao_json":"{}","target_steps":12}"#,
    )
    .as_bytes();
    let raw_ep = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind addr")
        .secret_key(key_a)
        .bind()
        .await
        .expect("bind raw client");
    let conn = raw_ep
        .connect(peer_b.endpoint_addr(), NOBLE_UCM_COMPUTE_ALPN)
        .await
        .expect("connect raw client");
    let (mut send, mut recv) = conn.open_bi().await.expect("open_bi raw client");
    let mut frame = Vec::with_capacity(5 + dup_json_payload.len());
    frame.push(COMPUTE_REQ_KIND_TELEPORT);
    frame.extend_from_slice(&(dup_json_payload.len() as u32).to_be_bytes());
    frame.extend_from_slice(dup_json_payload);
    send.write_all(&frame).await.expect("write dup JSON frame");
    send.finish().expect("finish send");
    let resp_raw = recv
        .read_to_end(MAX_COMPUTE_WIRE_RESP_BYTES + 5)
        .await
        .expect("read dup JSON response");
    conn.close(0u32.into(), b"done");
    raw_ep.close().await;
    assert!(resp_raw.len() >= 5, "expected framed error response");
    let status = resp_raw[0];
    let resp_payload = &resp_raw[5..];
    assert_ne!(status, COMPUTE_RESP_STATUS_OK);
    let resp_msg = String::from_utf8_lossy(resp_payload);
    assert!(
        resp_msg.to_lowercase().contains("duplicate"),
        "expected duplicate JSON key rejection, got: {resp_msg}"
    );
    assert_eq!(peer_b.tracked_continuations().expect("tracked"), 0);

    // Proof that NONE of the source/receiver pre-burn rejections burned the token: valid teleport succeeds!
    let tok_src_valid =
        LinearContinuationToken::decode_verified(&tok_src_bytes, &binding).expect("redecode valid");
    let ack = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.bounds",
            tok_src_valid,
            &bao_json,
            20,
        )
        .await
        .expect("valid teleport after pre-burn failures must succeed");
    assert!(ack.gate17_admitted);
    assert_eq!(ack.resumed_from_step, 10);
    assert_eq!(ack.completed_step, 20);
    assert_eq!(peer_b.admitted_count(), 1);
    assert_eq!(peer_b.rejected_count(), 3);

    server_b.await.expect("join Peer B");
    peer_a.close().await;
    peer_b.close().await;

    // E_CONT_CAPACITY_EXCEEDED at MAX_TRACKED_CONTINUATIONS (4096).
    let mut cap_table = LinearContinuationTable::new();
    for nonce in 0..(MAX_TRACKED_CONTINUATIONS as u64) {
        let _ = cap_table
            .suspend(&binding, ContinuationIsaTag::X86_64, 0, 1, 2, nonce)
            .expect("fill capacity table");
    }
    let err_cap_suspend = cap_table
        .suspend(
            &binding,
            ContinuationIsaTag::X86_64,
            0,
            1,
            2,
            MAX_TRACKED_CONTINUATIONS as u64,
        )
        .expect_err("4097th suspend must fail with E_CONT_CAPACITY_EXCEEDED");
    assert!(
        err_cap_suspend.contains(E_CONT_CAPACITY_EXCEEDED),
        "expected {E_CONT_CAPACITY_EXCEEDED}, got: {err_cap_suspend}"
    );
    let overflow_tok = LinearContinuationToken::mint(
        &binding,
        ContinuationIsaTag::X86_64,
        0,
        1,
        2,
        (MAX_TRACKED_CONTINUATIONS as u64).saturating_add(1),
    );
    let err_cap_resume = cap_table
        .consume_and_resume(&overflow_tok.to_bytes(), &binding)
        .expect_err("4097th consume_and_resume must fail with E_CONT_CAPACITY_EXCEEDED");
    assert!(
        err_cap_resume.contains(E_CONT_CAPACITY_EXCEEDED),
        "expected {E_CONT_CAPACITY_EXCEEDED}, got: {err_cap_resume}"
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn l3_remote_eval_client_rejects_unverified_cache_hit_without_return_value() {
    let dag_root = Blake3Hex32::of_bytes(b"dag:l3_forged_cache_hit");
    let forged_digest = Blake3Hex32::of_bytes(b"forged:arbitrary_output_digest");
    let req = ComputeEvalClientRequest {
        branch: "main".to_string(),
        selector: "math.add".to_string(),
        args: vec![19, 23],
        isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
    };

    // 1. Direct verification: cache_hit=true with return_value=None and arbitrary output_digest
    //    MUST fail closed with E_COMPUTE_REMOTE_TAMPER!
    let forged_none_resp = ComputeWireResponse::EvalResult {
        ok: true,
        cache_hit: true,
        cache_written: false,
        output_digest: forged_digest.to_hex(),
        return_value: None,
        step_count: 3,
        dag_root: dag_root.to_hex(),
        cache_root: Some(Blake3Hex32::of_bytes(b"cache:root").to_hex()),
        execution_admitted: false,
    };
    let err_none = verify_remote_eval_response(&req, forged_none_resp.clone())
        .expect_err("cache_hit=true with return_value=None MUST fail closed");
    assert!(
        err_none.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_none}"
    );

    // 2. Direct verification: cache_hit=true with return_value=Some(42) but forged output_digest
    //    MUST also fail closed with E_COMPUTE_REMOTE_TAMPER!
    let forged_digest_resp = ComputeWireResponse::EvalResult {
        ok: true,
        cache_hit: true,
        cache_written: false,
        output_digest: forged_digest.to_hex(),
        return_value: Some(42),
        step_count: 3,
        dag_root: dag_root.to_hex(),
        cache_root: Some(Blake3Hex32::of_bytes(b"cache:root").to_hex()),
        execution_admitted: false,
    };
    let err_bad_digest = verify_remote_eval_response(&req, forged_digest_resp)
        .expect_err("cache_hit=true with mismatched output_digest MUST fail closed");
    assert!(
        err_bad_digest.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_bad_digest}"
    );

    // 3. Positive control: cache_hit=true with matching return_value and recomputed output_digest succeeds.
    let input_digest = compute_pure_eval_input_digest(&req.args);
    let valid_digest = compute_pure_eval_output_digest(&dag_root, &input_digest, 42, 3);
    let valid_hit_resp = ComputeWireResponse::EvalResult {
        ok: true,
        cache_hit: true,
        cache_written: false,
        output_digest: valid_digest.to_hex(),
        return_value: Some(42),
        step_count: 3,
        dag_root: dag_root.to_hex(),
        cache_root: Some(Blake3Hex32::of_bytes(b"cache:root").to_hex()),
        execution_admitted: false,
    };
    let ok_rep = verify_remote_eval_response(&req, valid_hit_resp)
        .expect("verified cache_hit=true with matching return_value must succeed");
    assert!(ok_rep.cache_hit);
    assert_eq!(ok_rep.return_value, Some(42));

    // 4. Live QUIC rogue peer sending `cache_hit: true, return_value: None, output_digest: "<forged>"`
    //    MUST be rejected fail-closed by `ucm_compute_eval_over_quic_with_profile`!
    let rogue_ep = Endpoint::builder(presets::Minimal)
        .alpns(vec![NOBLE_UCM_COMPUTE_ALPN.to_vec()])
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind rogue loopback")
        .bind()
        .await
        .expect("spawn rogue endpoint");
    let rogue_addr = rogue_ep.addr();
    let rogue_task = tokio::spawn({
        let ep = rogue_ep.clone();
        async move {
            let incoming = ep.accept().await.expect("accept rogue incoming");
            let conn = incoming.await.expect("establish rogue conn");
            let (mut send, mut recv) = conn.accept_bi().await.expect("accept bi stream");
            let _ = recv.read_to_end(64 * 1024).await.expect("read request");
            let body = serde_json::to_vec(&forged_none_resp).expect("serialize forged resp");
            let mut frame = Vec::with_capacity(5 + body.len());
            frame.push(COMPUTE_RESP_STATUS_OK);
            frame.extend_from_slice(&(body.len() as u32).to_be_bytes());
            frame.extend_from_slice(&body);
            send.write_all(&frame).await.expect("write forged frame");
            send.finish().expect("finish send");
            let _ = send.stopped().await;
        }
    });

    let quic_err = ucm_compute_eval_over_quic_with_profile(
        rogue_addr,
        None,
        &TransportBindProfile::LoopbackOnly,
        req,
    )
    .await
    .expect_err("live rogue peer forged cache_hit=true return_value=None MUST fail closed");
    assert!(
        quic_err.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {quic_err}"
    );

    let _ = rogue_task.await;
    rogue_ep.close().await;
}
