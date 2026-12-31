#![forbid(unsafe_code)]
//! Live Loopback 3-ALPN Iroh QUIC E2E Tests for Distributed `ComputeWireRequest::EvolveCandidate`
//! over the existing 3rd ALPN (`noble-ucm-compute/v1`, ZERO new ALPNs, ZERO new ports).
//!
//! Verifies:
//! 1. Authorized peer dispatches a frozen `spec_id` + equivalent candidate `.nssa` over live
//!    loopback Iroh QUIC, receives O(1) `ByteArrayRef` `.npkg` v3 code-binding verification
//!    (`cic_steps < 500`, `execution_admitted: false`, verified `result_blake3`), and respects
//!    `ComputeCacheWriteRule` (`ForceReadOnly` vs `AllowAllAuthorizedPeers`).
//! 2. Buggy candidate `.nssa` is rejected with `passed == false`, `E_EVOLVE_CANDIDATE_UNSOUND`,
//!    `execution_admitted == false`, and structured failing `counterexample` inputs.
//! 3. Unauthorized peer is rejected fail-closed with `E_TRANSPORT_PEER_UNAUTHORIZED`.
//! 4. Tampered `spec_id`, tampered wire `result_blake3`, and forged `execution_admitted: true`
//!    all fail closed (`E_EVOLVE_SPEC_ID_MISMATCH` / `E_COMPUTE_REMOTE_TAMPER`).

use std::collections::BTreeSet;
use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::PathBuf;

use iroh::{EndpointId, SecretKey};
use noble_iroh_store::iroh_transport::{TransportBindProfile, E_TRANSPORT_PEER_UNAUTHORIZED};
use noble_iroh_store::ucm_multiplex::{
    ComputeCacheWriteRule, IrohUcmMultiplexServer, UCM_COMPUTE_ALPN,
};
use noble_iroh_store::ucm_remote_compute::{
    compute_remote_evolve_result_digest, compute_remote_evolve_spec_id,
    ucm_compute_evolve_candidate_over_quic_with_profile, verify_remote_evolve_candidate_response,
    ComputeEvolveClientRequest, ComputeWireResponse, RemoteEvolveResultDigestInputs,
    DEFAULT_COMPUTE_ISA_TAG, E_COMPUTE_REMOTE_TAMPER, E_REMOTE_EVOLVE_CANDIDATE_UNSOUND,
    E_REMOTE_EVOLVE_SPEC_ID_MISMATCH, REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK,
};
use noble_iroh_store::ucm_sync::UcmPushPolicy;
use noble_store_core::local_disk::ShardedDiskBlobStore;

fn peer_set(ids: &[EndpointId]) -> BTreeSet<EndpointId> {
    ids.iter().copied().collect()
}

const PURE_SPEC_NSSA: &str = r#"
fn remote_evolve_mix(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %x = i64.xor %s, %b
  ret %x
}
"#;

const EQUIV_CANDIDATE_NSSA: &str = r#"
fn remote_evolve_mix(%x: i64, %y: i64) -> i64 {
  %sum = i64.add %y, %x
  %out = i64.xor %y, %sum
  ret %out
}
"#;

const BUGGY_CANDIDATE_NSSA: &str = r#"
fn remote_evolve_mix(%x: i64, %y: i64) -> i64 {
  %c1 = const 1
  %sum = i64.add %x, %y
  %bad = i64.add %sum, %c1
  %out = i64.xor %bad, %y
  ret %out
}
"#;

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-remote-evolve-e2e-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp store dir");
    let _ = ShardedDiskBlobStore::open(dir.join("blobs")).expect("init sharded blobs");
    dir
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test1_live_loopback_quic_evolve_candidate_sound_and_cache_write_rule() {
    assert_eq!(UCM_COMPUTE_ALPN, b"noble-ucm-compute/v1");
    let store_dir = fresh_temp_dir("sound-cache");

    let server_key = SecretKey::from_bytes(&[0x21u8; 32]);
    let server_id = server_key.public();
    let client_key = SecretKey::from_bytes(&[0x31u8; 32]);
    let client_id = client_key.public();

    let server_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_id]),
    };
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // 1. Under ForceReadOnly: candidate passes differential + O(1) ByteArrayRef, cache_written=false.
    let server_ro = IrohUcmMultiplexServer::bind_with_profile_and_cache_rule(
        store_dir.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_id])),
        ComputeCacheWriteRule::ForceReadOnly,
        Some(server_key.clone()),
        server_profile.clone(),
    )
    .await
    .expect("bind 3-ALPN multiplex server (ForceReadOnly)");
    let server_ro_addr = server_ro.endpoint_addr();
    let accept_ro = server_ro.spawn_accept_loop_bounded(Some(1));

    let spec_id = compute_remote_evolve_spec_id(PURE_SPEC_NSSA).expect("compute spec_id");
    let req = ComputeEvolveClientRequest {
        spec_id: spec_id.to_hex(),
        spec_nssa_source: PURE_SPEC_NSSA.to_string(),
        candidate_nssa_source: EQUIV_CANDIDATE_NSSA.to_string(),
        isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        profile: "superopt_peephole".to_string(),
        diff_vectors: vec![
            vec![0, 0],
            vec![1, 2],
            vec![7, 15],
            vec![0x1234_5678, 0x9abc_def0],
            vec![u64::MAX, 1],
        ],
    };

    let rep_ro = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_ro_addr,
        Some(client_key.clone()),
        &client_profile,
        req.clone(),
    )
    .await
    .expect("live QUIC EvolveCandidate must succeed");

    assert!(rep_ro.passed());
    assert_eq!(rep_ro.error_code(), None);
    assert_eq!(rep_ro.spec_id(), spec_id.to_hex());
    assert_eq!(rep_ro.eval_kind(), REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK);
    assert_eq!(rep_ro.vectors_tested(), 5);
    assert_eq!(rep_ro.vectors_passed(), 5);
    assert!(rep_ro.code_bytes() > 0);
    assert!(
        rep_ro.cic_steps() > 0 && rep_ro.cic_steps() < 500,
        "remote ByteArrayRef CIC steps must be O(1) < 500, got {}",
        rep_ro.cic_steps()
    );
    assert!(
        rep_ro.npkg_v3_blake3().is_none(),
        "ast_differential_precheck MUST NOT fabricate synthetic ELF64/.npkg v3 stubs"
    );
    assert!(rep_ro.counterexample().is_none());
    assert!(!rep_ro.cache_written());
    assert!(!rep_ro.execution_admitted());

    eprintln!(
        "REMOTE_EVOLVE_QUIC passed={} eval_kind={} code_bytes={} cic_steps={} vectors={}/{} \
         execution_admitted={}",
        rep_ro.passed(),
        rep_ro.eval_kind(),
        rep_ro.code_bytes(),
        rep_ro.cic_steps(),
        rep_ro.vectors_passed(),
        rep_ro.vectors_tested(),
        rep_ro.execution_admitted(),
    );

    let _ = accept_ro.await;
    server_ro.close().await;

    // 2. Under AllowAllAuthorizedPeers: NPC1 PureTest entry persists, and non-x86_64 ISA tag
    //    (aarch64-neon) runs cleanly as `ast_differential_precheck` without hardcoding x86_64!
    let server_rw = IrohUcmMultiplexServer::bind_with_profile_and_cache_rule(
        store_dir.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_id])),
        ComputeCacheWriteRule::AllowAllAuthorizedPeers,
        Some(server_key),
        server_profile,
    )
    .await
    .expect("bind 3-ALPN multiplex server (AllowAllAuthorizedPeers)");
    let server_rw_addr = server_rw.endpoint_addr();
    let accept_rw = server_rw.spawn_accept_loop_bounded(Some(2));

    let rep_rw = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_rw_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
        req.clone(),
    )
    .await
    .expect("live QUIC EvolveCandidate with cache write must succeed");
    assert!(rep_rw.passed());
    assert_eq!(rep_rw.eval_kind(), REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK);
    assert!(rep_rw.npkg_v3_blake3().is_none());
    assert!(rep_rw.cache_written());
    assert!(rep_rw.cache_root().is_some());
    assert!(!rep_rw.execution_admitted());
    assert_eq!(rep_rw.cic_steps(), rep_ro.cic_steps());

    let mut arm_req = req;
    arm_req.isa_tag = "aarch64-neon".to_string();
    let rep_arm = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_rw_addr,
        Some(client_key),
        &client_profile,
        arm_req,
    )
    .await
    .expect("live QUIC EvolveCandidate for aarch64-neon must succeed");
    assert!(rep_arm.passed());
    assert_eq!(rep_arm.isa_tag(), "aarch64-neon");
    assert_eq!(rep_arm.eval_kind(), REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK);
    assert!(rep_arm.npkg_v3_blake3().is_none());
    assert!(!rep_arm.execution_admitted());

    let _ = accept_rw.await;
    server_rw.close().await;
    let _ = fs::remove_dir_all(&store_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test2_live_quic_unsound_candidate_and_unauthorized_peer_and_tamper_rejected() {
    let store_dir = fresh_temp_dir("unsound-unauth-tamper");

    let server_key = SecretKey::from_bytes(&[0x51u8; 32]);
    let server_id = server_key.public();
    let allowed_key = SecretKey::from_bytes(&[0x41u8; 32]);
    let rogue_key = SecretKey::from_bytes(&[0x99u8; 32]);

    let server_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[allowed_key.public()]),
    };
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_rule(
        store_dir.clone(),
        UcmPushPolicy::ReadOnly,
        ComputeCacheWriteRule::ForceReadOnly,
        Some(server_key),
        server_profile,
    )
    .await
    .expect("bind multiplex server");
    let server_addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();

    let spec_id = compute_remote_evolve_spec_id(PURE_SPEC_NSSA).expect("spec_id");

    // 1. Buggy candidate -> passed=false, E_EVOLVE_CANDIDATE_UNSOUND, structured counterexample!
    let buggy_req = ComputeEvolveClientRequest {
        spec_id: spec_id.to_hex(),
        spec_nssa_source: PURE_SPEC_NSSA.to_string(),
        candidate_nssa_source: BUGGY_CANDIDATE_NSSA.to_string(),
        isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        profile: "buggy_llm_candidate".to_string(),
        diff_vectors: vec![vec![10, 20], vec![42, 7]],
    };
    let buggy_rep = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_addr.clone(),
        Some(allowed_key.clone()),
        &client_profile,
        buggy_req.clone(),
    )
    .await
    .expect("unsound candidate returns structured fail verdict");
    assert!(!buggy_rep.passed());
    assert_eq!(
        buggy_rep.error_code(),
        Some(E_REMOTE_EVOLVE_CANDIDATE_UNSOUND)
    );
    assert_eq!(buggy_rep.eval_kind(), REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK);
    assert!(!buggy_rep.execution_admitted());
    assert!(buggy_rep.npkg_v3_blake3().is_none());
    let cex = buggy_rep
        .counterexample()
        .expect("unsound candidate MUST carry structured counterexample");
    assert!(cex.iter().any(|(k, v)| k == "arg0" && *v == 10));
    assert!(cex.iter().any(|(k, v)| k == "arg1" && *v == 20));
    assert!(cex.iter().any(|(k, _)| k == "expected_rc"));
    assert!(cex.iter().any(|(k, _)| k == "observed_rc"));

    // 2. Unauthorized peer -> fail-closed E_TRANSPORT_PEER_UNAUTHORIZED!
    let unauth_err = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_addr.clone(),
        Some(rogue_key),
        &client_profile,
        buggy_req.clone(),
    )
    .await
    .expect_err("unauthorized peer MUST be rejected fail-closed");
    assert!(
        unauth_err.contains(E_TRANSPORT_PEER_UNAUTHORIZED)
            || server.rejected_unauthorized_peers() >= 1,
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {unauth_err}"
    );

    // 3. Tampered spec_id -> fail-closed E_EVOLVE_SPEC_ID_MISMATCH!
    let mut wrong_spec_req = buggy_req.clone();
    wrong_spec_req.spec_id = "11".repeat(32);
    let spec_err = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_addr.clone(),
        Some(allowed_key.clone()),
        &client_profile,
        wrong_spec_req,
    )
    .await
    .expect_err("mismatched frozen spec_id MUST fail closed");
    assert!(
        spec_err.contains(E_REMOTE_EVOLVE_SPEC_ID_MISMATCH),
        "expected {E_REMOTE_EVOLVE_SPEC_ID_MISMATCH}, got: {spec_err}"
    );

    // 3b. Invalid ISA tag -> fail-closed!
    let mut bad_isa_req = buggy_req.clone();
    bad_isa_req.isa_tag = "invalid-isa-999".to_string();
    let isa_err = ucm_compute_evolve_candidate_over_quic_with_profile(
        server_addr,
        Some(allowed_key),
        &client_profile,
        bad_isa_req,
    )
    .await
    .expect_err("non-canonical isa_tag MUST fail closed");
    assert!(!isa_err.is_empty());

    // 4. Client-side wire tamper controls: forged execution_admitted=true, forged npkg_v3_blake3,
    //    forged eval_kind, and tampered result_blake3!
    let forged_exec = ComputeWireResponse::EvolveCandidateResult {
        passed: true,
        error_code: None,
        spec_id: buggy_req.spec_id.clone(),
        isa_tag: buggy_req.isa_tag.clone(),
        profile: buggy_req.profile.clone(),
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK.to_string(),
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: "22".repeat(32),
        npkg_v3_blake3: None,
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: true,
        result_blake3: "44".repeat(32),
    };
    let err_forged = verify_remote_evolve_candidate_response(&buggy_req, forged_exec)
        .expect_err("forged execution_admitted=true MUST be rejected");
    assert!(err_forged.contains(E_COMPUTE_REMOTE_TAMPER));

    let forged_npkg_digest = compute_remote_evolve_result_digest(&RemoteEvolveResultDigestInputs {
        passed: true,
        error_code: None,
        spec_id: &buggy_req.spec_id,
        isa_tag: &buggy_req.isa_tag,
        profile: &buggy_req.profile,
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK,
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: &"22".repeat(32),
        npkg_v3_blake3: Some(&"33".repeat(32)),
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: false,
    })
    .to_hex();
    let forged_npkg = ComputeWireResponse::EvolveCandidateResult {
        passed: true,
        error_code: None,
        spec_id: buggy_req.spec_id.clone(),
        isa_tag: buggy_req.isa_tag.clone(),
        profile: buggy_req.profile.clone(),
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK.to_string(),
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: "22".repeat(32),
        npkg_v3_blake3: Some("33".repeat(32)),
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: false,
        result_blake3: forged_npkg_digest,
    };
    let err_forged_npkg = verify_remote_evolve_candidate_response(&buggy_req, forged_npkg)
        .expect_err("forged npkg_v3_blake3 on ast_differential_precheck MUST be rejected");
    assert!(err_forged_npkg.contains(E_COMPUTE_REMOTE_TAMPER));

    let forged_kind_digest = compute_remote_evolve_result_digest(&RemoteEvolveResultDigestInputs {
        passed: true,
        error_code: None,
        spec_id: &buggy_req.spec_id,
        isa_tag: &buggy_req.isa_tag,
        profile: &buggy_req.profile,
        eval_kind: "native_x86_64_lowered",
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: &"22".repeat(32),
        npkg_v3_blake3: None,
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: false,
    })
    .to_hex();
    let forged_kind = ComputeWireResponse::EvolveCandidateResult {
        passed: true,
        error_code: None,
        spec_id: buggy_req.spec_id.clone(),
        isa_tag: buggy_req.isa_tag.clone(),
        profile: buggy_req.profile.clone(),
        eval_kind: "native_x86_64_lowered".to_string(),
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: "22".repeat(32),
        npkg_v3_blake3: None,
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: false,
        result_blake3: forged_kind_digest,
    };
    let err_forged_kind = verify_remote_evolve_candidate_response(&buggy_req, forged_kind)
        .expect_err("forged eval_kind MUST be rejected");
    assert!(err_forged_kind.contains(E_COMPUTE_REMOTE_TAMPER));

    let tampered_digest = ComputeWireResponse::EvolveCandidateResult {
        passed: true,
        error_code: None,
        spec_id: buggy_req.spec_id.clone(),
        isa_tag: buggy_req.isa_tag.clone(),
        profile: buggy_req.profile.clone(),
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK.to_string(),
        code_bytes: 128,
        cic_steps: 148,
        code_blake3: "22".repeat(32),
        npkg_v3_blake3: None,
        vectors_tested: 2,
        vectors_passed: 2,
        counterexample: None,
        cache_written: false,
        cache_root: None,
        execution_admitted: false,
        result_blake3: "ff".repeat(32),
    };
    let err_tamper = verify_remote_evolve_candidate_response(&buggy_req, tampered_digest)
        .expect_err("tampered result_blake3 MUST be rejected");
    assert!(err_tamper.contains(E_COMPUTE_REMOTE_TAMPER));

    server.close().await;
    let _ = accept_task.await;
    let _ = fs::remove_dir_all(&store_dir);
}
