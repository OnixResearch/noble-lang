#![forbid(unsafe_code)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_human_signer::ceremony::{
    canonical_artifact_signing_message, ceremony_delegate, ceremony_init, ceremony_sign_artifact,
    ceremony_verify, compute_transcript_blake3, read_ceremony_leaf_state,
    reject_classical_algorithm, CeremonyArtifactSignature, CeremonyDelegatePublicKey,
    CeremonyDelegateRequest, CeremonyDelegationCert, CeremonyInitRequest, CeremonyRootPublicKey,
    CeremonySignArtifactRequest, CeremonyVerifyRequest, DelegateSource,
    CEREMONY_DELEGATE_PUBKEY_SCHEMA, CEREMONY_JOURNAL_FILE, CEREMONY_KEY_FILE,
    CEREMONY_STATE_FILE, E_CEREMONY_CLASSICAL_KEY_FORBIDDEN, E_CEREMONY_EXHAUSTED,
    E_CEREMONY_LEAF_REUSE, E_CEREMONY_PIN_MISMATCH, E_CEREMONY_VERIFY_FAILED,
};
use noble_human_signer::hss_signer::{GitRepoKeyGuard, E_SIGNER_KEY_IN_GIT_REPO};
use noble_verify_core::pqc_lms::{decode_hex, encode_hex, LmsTreeHeight, E_LMS_ROOT_MISMATCH};

static CEREMONY_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = CEREMONY_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-ceremony-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create ceremony temp dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn unit_classical_rejection_and_canonical_messages() {
    for bad in [
        "ed25519",
        "Ed25519",
        "RSA-4096",
        "ECDSA-P256",
        "secp256k1",
        "ssh-ed25519",
    ] {
        let err = reject_classical_algorithm("algorithm", bad)
            .expect_err("classical algorithm MUST be rejected");
        assert_eq!(err.code, E_CEREMONY_CLASSICAL_KEY_FORBIDDEN);
    }
    assert!(reject_classical_algorithm("algorithm", "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8").is_ok());
    assert!(reject_classical_algorithm("algorithm", "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)").is_ok());

    let msg = canonical_artifact_signing_message("aa", "bb", "cc", "libnoble_crypto.npkg")
        .expect("canonical message");
    assert!(String::from_utf8_lossy(&msg).starts_with("noble-ceremony-artifact/v1\n"));
    let bad_label = canonical_artifact_signing_message("aa", "bb", "cc", "bad\nlabel")
        .expect_err("newline in label MUST fail");
    assert_eq!(bad_label.code, E_CEREMONY_VERIFY_FAILED);
}

#[test]
fn h10_by_h10_and_h10_by_h5_ceremony_init_delegate_sign_and_verify() {
    let tmp = TempDir::new("h10-full");
    let root_dir = tmp.path().join("offline-root-h10");
    let root_pub_path = tmp.path().join("root_pubkey.json");
    let transcript_path = tmp.path().join("ceremony_transcript.json");

    // 1. Offline H10 root ceremony-init
    let init_report = ceremony_init(&CeremonyInitRequest {
        root_dir: root_dir.clone(),
        height: LmsTreeHeight::H10,
        owner: "Noble Release Root Authority".to_string(),
        ceremony_id: "noble-v1-root-2026".to_string(),
        out_root_pubkey: root_pub_path.clone(),
        out_transcript: transcript_path.clone(),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H10 ceremony-init MUST succeed");

    assert_eq!(init_report.root_pubkey.root_height, 10);
    assert_eq!(init_report.root_pubkey.root_max_leaves, 1024);
    assert_eq!(init_report.root_pubkey.levels, 2);

    // Check transcript BLAKE3 pin integrity
    let expected_tx_b3 = compute_transcript_blake3(
        &init_report.transcript.ceremony_id,
        &init_report.transcript.owner,
        init_report.transcript.root_height,
        &init_report.transcript.root_lms_pubkey_hex,
        &init_report.transcript.hss_pubkey_hex,
        &init_report.transcript.root_pubkey_blake3,
        &init_report.transcript.initial_state_blake3,
        &init_report.transcript.created_at_utc,
    )
    .expect("canonical transcript blake3");
    assert_eq!(init_report.transcript.transcript_blake3, expected_tx_b3);

    // Check strict 0o700 / 0o600 permissions on secret root files
    assert_eq!(fs::symlink_metadata(&root_dir).unwrap().permissions().mode() & 0o777, 0o700);
    for secret in [CEREMONY_KEY_FILE, CEREMONY_STATE_FILE, CEREMONY_JOURNAL_FILE] {
        let mode = fs::symlink_metadata(root_dir.join(secret)).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "{secret} MUST be 0o600");
    }

    // 2. Delegate leaf 0 -> H10 release delegate (full H10 x H10 2-level HSS!)
    let del0_dir = tmp.path().join("delegate-h10");
    let del0_pub = tmp.path().join("delegate-h10-pub.json");
    let del0_cert_path = tmp.path().join("delegation-0-h10.json");
    let del0_cert = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::GenerateNew {
            delegate_dir: del0_dir.clone(),
            delegate_id: "release-v1.0-h10".to_string(),
            delegate_height: LmsTreeHeight::H10,
            out_delegate_pubkey: del0_pub,
        },
        out_delegation: del0_cert_path.clone(),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H10xH10 ceremony-delegate MUST succeed");
    assert_eq!(del0_cert.root_leaf_q, 0);
    assert_eq!(del0_cert.delegate_height, 10);

    // 3. Sign release artifact with H10 delegate
    let artifact_path = tmp.path().join("libnoble_crypto.npkg");
    fs::write(&artifact_path, b"NPKG_FAKE_RELEASE_BYTES_WAVE22_H10xH10").unwrap();
    let art_sig_path = tmp.path().join("artifact-h10-sig.json");
    let art_sig = ceremony_sign_artifact(&CeremonySignArtifactRequest {
        delegate_dir: del0_dir,
        delegation_path: del0_cert_path.clone(),
        artifact_path: artifact_path.clone(),
        artifact_label: "libnoble_crypto.npkg".to_string(),
        out_signature: art_sig_path.clone(),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H10 delegate artifact signing MUST succeed");
    assert_eq!(art_sig.root_leaf_q, 0);
    assert_eq!(art_sig.delegate_leaf_q, 0);
    assert!(art_sig.hss_signature_hex.is_some(), "H10xH10 MUST emit full RFC 8554 HSS L2 signature");

    // 4. Verify full H10xH10 root -> delegate -> artifact chain via noble_pcc::pqc_lms
    let verified = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path.clone(),
        expected_root_blake3: Some(init_report.root_pubkey.root_pubkey_blake3.clone()),
        delegation_path: del0_cert_path.clone(),
        artifact_sig_path: Some(art_sig_path.clone()),
        artifact_path: Some(artifact_path.clone()),
    })
    .expect("H10xH10 ceremony-verify MUST pass");
    assert!(verified.verified());
    assert_eq!(verified.root_leaf_q(), 0);
    assert_eq!(verified.delegate_leaf_q(), Some(0));
    assert!(verified.has_hss_l2_audit(), "H10xH10 MUST carry verified HSS L2 audit");

    // 5. Delegate leaf 1 -> H5 release delegate (heterogeneous H10 -> H5!)
    let del1_dir = tmp.path().join("delegate-h5");
    let del1_pub = tmp.path().join("delegate-h5-pub.json");
    let del1_cert_path = tmp.path().join("delegation-1-h5.json");
    let del1_cert = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::GenerateNew {
            delegate_dir: del1_dir.clone(),
            delegate_id: "release-v1.0-hotfix-h5".to_string(),
            delegate_height: LmsTreeHeight::H5,
            out_delegate_pubkey: del1_pub,
        },
        out_delegation: del1_cert_path.clone(),
        expected_leaf_index: Some(1),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H10xH5 ceremony-delegate MUST succeed");
    assert_eq!(del1_cert.root_leaf_q, 1);
    assert_eq!(del1_cert.delegate_height, 5);

    let art1_sig_path = tmp.path().join("artifact-h5-sig.json");
    let art1_sig = ceremony_sign_artifact(&CeremonySignArtifactRequest {
        delegate_dir: del1_dir,
        delegation_path: del1_cert_path.clone(),
        artifact_path: artifact_path.clone(),
        artifact_label: "libnoble_parse.npkg".to_string(),
        out_signature: art1_sig_path.clone(),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H5 delegate signing MUST succeed");
    assert!(art1_sig.hss_signature_hex.is_none());

    let verified_h5 = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path,
        expected_root_blake3: Some(init_report.root_pubkey.root_pubkey_blake3),
        delegation_path: del1_cert_path,
        artifact_sig_path: Some(art1_sig_path),
        artifact_path: Some(artifact_path),
    })
    .expect("H10xH5 ceremony-verify MUST pass");
    assert!(verified_h5.verified());
    assert_eq!(verified_h5.root_leaf_q(), 1);
    assert_eq!(verified_h5.delegate_leaf_q(), Some(0));

    let st = read_ceremony_leaf_state(&root_dir, GitRepoKeyGuard::EnforceOutsideGit).unwrap();
    assert_eq!(st.next_leaf_index, 2);
    assert_eq!(st.issued_leaves.len(), 2);
}

#[test]
fn leaf_monotonicity_rollback_rejection_exhaustion_and_tamper_kills() {
    let tmp = TempDir::new("monotonic-neg");
    let root_dir = tmp.path().join("root-h5");
    let root_pub_path = tmp.path().join("root_pub.json");
    let transcript_path = tmp.path().join("transcript.json");

    let init = ceremony_init(&CeremonyInitRequest {
        root_dir: root_dir.clone(),
        height: LmsTreeHeight::H5,
        owner: "Release Officer".to_string(),
        ceremony_id: "ceremony-neg-test".to_string(),
        out_root_pubkey: root_pub_path.clone(),
        out_transcript: transcript_path,
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("H5 ceremony-init");

    // Snapshot initial state.json BEFORE leaf 0 is issued (simulating VM/backup rollback attacker)
    let state_path = root_dir.join(CEREMONY_STATE_FILE);
    let initial_state_backup = fs::read(&state_path).unwrap();

    // Issue delegation leaf 0
    let del0_dir = tmp.path().join("del0");
    let del0_pub = tmp.path().join("del0_pub.json");
    let del0_cert_path = tmp.path().join("del0_cert.json");
    ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::GenerateNew {
            delegate_dir: del0_dir.clone(),
            delegate_id: "del-0".to_string(),
            delegate_height: LmsTreeHeight::H5,
            out_delegate_pubkey: del0_pub.clone(),
        },
        out_delegation: del0_cert_path.clone(),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("leaf 0 delegation");

    // 1. Passing stale --expected-leaf-index 0 MUST fail closed with E_CEREMONY_LEAF_REUSE
    let stale_err = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::ExistingPubkey(del0_pub.clone()),
        out_delegation: tmp.path().join("stale.json"),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect_err("stale expected_leaf_index MUST fail closed");
    assert_eq!(stale_err.code, E_CEREMONY_LEAF_REUSE);

    // 2. Rollback attack: restore old state.json while leaf_journal.ndjson records leaf 0
    let good_state_bytes = fs::read(&state_path).unwrap();
    fs::write(&state_path, &initial_state_backup).unwrap();
    fs::set_permissions(&state_path, fs::Permissions::from_mode(0o600)).unwrap();
    let rollback_err = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::ExistingPubkey(del0_pub.clone()),
        out_delegation: tmp.path().join("rollback.json"),
        expected_leaf_index: None,
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect_err("rolled-back state.json MUST fail closed with E_CEREMONY_LEAF_REUSE");
    assert_eq!(rollback_err.code, E_CEREMONY_LEAF_REUSE);

    // Restore valid state.json
    fs::write(&state_path, &good_state_bytes).unwrap();
    fs::set_permissions(&state_path, fs::Permissions::from_mode(0o600)).unwrap();

    // 3. Classical key rejection (Ed25519 / RSA / ECDSA)
    let classical_pub_path = tmp.path().join("classical-ed25519.json");
    let classical_pub = CeremonyDelegatePublicKey {
        schema: CEREMONY_DELEGATE_PUBKEY_SCHEMA.to_string(),
        delegate_id: "rogue-ed25519".to_string(),
        algorithm: "ed25519".to_string(),
        delegate_height: 5,
        delegate_max_leaves: 32,
        delegate_lms_pubkey_hex: "00".repeat(56),
        delegate_pubkey_blake3: "11".repeat(32),
        created_at_utc: "2026-12-11T00:00:00Z".to_string(),
    };
    fs::write(&classical_pub_path, serde_json::to_vec_pretty(&classical_pub).unwrap()).unwrap();
    let classical_err = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir: root_dir.clone(),
        delegate_source: DelegateSource::ExistingPubkey(classical_pub_path),
        out_delegation: tmp.path().join("classical-out.json"),
        expected_leaf_index: None,
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect_err("Ed25519 delegate pubkey MUST fail closed");
    assert_eq!(classical_err.code, E_CEREMONY_CLASSICAL_KEY_FORBIDDEN);

    // 4. Sign artifact and test 1-bit tamper rejection on root pubkey, delegation, artifact sig, and artifact
    let artifact_path = tmp.path().join("release.tar.gz");
    fs::write(&artifact_path, b"noble release payload bytes").unwrap();
    let art_sig_path = tmp.path().join("art_sig.json");
    let art_sig = ceremony_sign_artifact(&CeremonySignArtifactRequest {
        delegate_dir: del0_dir,
        delegation_path: del0_cert_path.clone(),
        artifact_path: artifact_path.clone(),
        artifact_label: "release.tar.gz".to_string(),
        out_signature: art_sig_path.clone(),
        expected_leaf_index: Some(0),
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect("sign artifact");

    // 4a. Wrong pinned root BLAKE3 -> E_CEREMONY_PIN_MISMATCH
    let pin_err = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path.clone(),
        expected_root_blake3: Some("ff".repeat(32)),
        delegation_path: del0_cert_path.clone(),
        artifact_sig_path: Some(art_sig_path.clone()),
        artifact_path: Some(artifact_path.clone()),
    })
    .expect_err("wrong root pin MUST fail closed");
    assert_eq!(pin_err.code, E_CEREMONY_PIN_MISMATCH);

    // 4b. 1-bit tamper in root pubkey (recomputing blake3 so only LMS root mismatches sig0!)
    let mut bad_root: CeremonyRootPublicKey =
        serde_json::from_str(&fs::read_to_string(&root_pub_path).unwrap()).unwrap();
    let mut top_bytes = decode_hex(&bad_root.root_lms_pubkey_hex).unwrap();
    top_bytes[30] ^= 0x01;
    let mut hss_bytes = decode_hex(&bad_root.hss_pubkey_hex).unwrap();
    hss_bytes[34] ^= 0x01;
    bad_root.root_lms_pubkey_hex = encode_hex(&top_bytes);
    bad_root.hss_pubkey_hex = encode_hex(&hss_bytes);
    bad_root.root_pubkey_blake3 = blake3::hash(&hss_bytes).to_hex().to_string();
    let bad_root_path = tmp.path().join("bad_root_pub.json");
    fs::write(&bad_root_path, serde_json::to_vec_pretty(&bad_root).unwrap()).unwrap();
    let root_tamper_err = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: bad_root_path,
        expected_root_blake3: None,
        delegation_path: del0_cert_path.clone(),
        artifact_sig_path: Some(art_sig_path.clone()),
        artifact_path: Some(artifact_path.clone()),
    })
    .expect_err("1-bit tampered root pubkey MUST fail closed");
    assert_eq!(root_tamper_err.code, E_CEREMONY_VERIFY_FAILED);

    // 4c. 1-bit tamper in delegation sig0 -> E_LMS_ROOT_MISMATCH
    let mut bad_del: CeremonyDelegationCert =
        serde_json::from_str(&fs::read_to_string(&del0_cert_path).unwrap()).unwrap();
    let mut sig0_bytes = decode_hex(&bad_del.delegation_sig0_hex).unwrap();
    sig0_bytes[50] ^= 0x01;
    bad_del.delegation_sig0_hex = encode_hex(&sig0_bytes);
    let bad_del_path = tmp.path().join("bad_del.json");
    fs::write(&bad_del_path, serde_json::to_vec_pretty(&bad_del).unwrap()).unwrap();
    let del_tamper_err = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path.clone(),
        expected_root_blake3: Some(init.root_pubkey.root_pubkey_blake3.clone()),
        delegation_path: bad_del_path,
        artifact_sig_path: Some(art_sig_path.clone()),
        artifact_path: Some(artifact_path.clone()),
    })
    .expect_err("1-bit tampered delegation sig0 MUST fail closed");
    assert_eq!(del_tamper_err.code, E_LMS_ROOT_MISMATCH);

    // 4d. 1-bit tamper in artifact sig1 -> E_LMS_ROOT_MISMATCH
    let mut bad_sig: CeremonyArtifactSignature = art_sig;
    let mut sig1_bytes = decode_hex(&bad_sig.delegate_sig1_hex).unwrap();
    sig1_bytes[60] ^= 0x01;
    bad_sig.delegate_sig1_hex = encode_hex(&sig1_bytes);
    let bad_sig_path = tmp.path().join("bad_art_sig.json");
    fs::write(&bad_sig_path, serde_json::to_vec_pretty(&bad_sig).unwrap()).unwrap();
    let sig_tamper_err = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path.clone(),
        expected_root_blake3: Some(init.root_pubkey.root_pubkey_blake3.clone()),
        delegation_path: del0_cert_path.clone(),
        artifact_sig_path: Some(bad_sig_path),
        artifact_path: Some(artifact_path.clone()),
    })
    .expect_err("1-bit tampered artifact sig1 MUST fail closed");
    assert_eq!(sig_tamper_err.code, E_LMS_ROOT_MISMATCH);

    // 4e. 1-bit tamper in artifact bytes -> E_CEREMONY_VERIFY_FAILED
    let bad_art_path = tmp.path().join("tampered-release.tar.gz");
    fs::write(&bad_art_path, b"noble release payload byte!").unwrap();
    let art_tamper_err = ceremony_verify(&CeremonyVerifyRequest {
        root_pubkey_path: root_pub_path,
        expected_root_blake3: Some(init.root_pubkey.root_pubkey_blake3),
        delegation_path: del0_cert_path,
        artifact_sig_path: Some(art_sig_path),
        artifact_path: Some(bad_art_path),
    })
    .expect_err("1-bit tampered artifact MUST fail closed");
    assert_eq!(art_tamper_err.code, E_CEREMONY_VERIFY_FAILED);

    // 5. Exhaust remaining 31 leaves of the H5 root (1..31), then leaf 32 MUST fail with E_CEREMONY_EXHAUSTED
    for q in 1u32..32 {
        let cert = ceremony_delegate(&CeremonyDelegateRequest {
            root_dir: root_dir.clone(),
            delegate_source: DelegateSource::ExistingPubkey(del0_pub.clone()),
            out_delegation: tmp.path().join(format!("exhaust-{q}.json")),
            expected_leaf_index: Some(q),
            git_guard: GitRepoKeyGuard::EnforceOutsideGit,
        })
        .unwrap_or_else(|e| panic!("delegation q={q} failed: {e}"));
        assert_eq!(cert.root_leaf_q, q);
    }
    let exhaust_err = ceremony_delegate(&CeremonyDelegateRequest {
        root_dir,
        delegate_source: DelegateSource::ExistingPubkey(del0_pub),
        out_delegation: tmp.path().join("exhaust-32.json"),
        expected_leaf_index: None,
        git_guard: GitRepoKeyGuard::EnforceOutsideGit,
    })
    .expect_err("leaf 32 on H5 root MUST fail closed with E_CEREMONY_EXHAUSTED");
    assert_eq!(exhaust_err.code, E_CEREMONY_EXHAUSTED);
}

#[test]
fn cli_ceremony_end_to_end_and_git_repo_refusal() {
    let bin = env!("CARGO_BIN_EXE_noble-human-signer");
    let tmp = TempDir::new("cli-ceremony");
    let root_dir = tmp.path().join("cli-root");
    let root_pub = tmp.path().join("root.pub.json");
    let transcript = tmp.path().join("transcript.json");
    let del_dir = tmp.path().join("cli-del");
    let del_pub = tmp.path().join("del.pub.json");
    let del_cert = tmp.path().join("del.cert.json");
    let art_path = tmp.path().join("bundle.npkg");
    let art_sig = tmp.path().join("bundle.sig.json");
    fs::write(&art_path, b"NPKG_CLI_TEST_PAYLOAD").unwrap();

    // 1. CLI ceremony-init (H5 for fast CLI smoke)
    let out = Command::new(bin)
        .args([
            "ceremony-init",
            "--root-dir",
            root_dir.to_str().unwrap(),
            "--height",
            "5",
            "--owner",
            "CLI Release Officer",
            "--ceremony-id",
            "cli-v1",
            "--out-root-pubkey",
            root_pub.to_str().unwrap(),
            "--out-transcript",
            transcript.to_str().unwrap(),
        ])
        .output()
        .expect("run ceremony-init");
    assert!(out.status.success(), "ceremony-init failed: {}", String::from_utf8_lossy(&out.stderr));
    let init_json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let root_b3 = init_json["root_pubkey"]["root_pubkey_blake3"].as_str().unwrap().to_string();

    // 2. CLI ceremony-delegate
    let out = Command::new(bin)
        .args([
            "ceremony-delegate",
            "--root-dir",
            root_dir.to_str().unwrap(),
            "--generate-delegate-dir",
            del_dir.to_str().unwrap(),
            "--delegate-id",
            "cli-del-0",
            "--delegate-height",
            "5",
            "--out-delegate-pubkey",
            del_pub.to_str().unwrap(),
            "--out-delegation",
            del_cert.to_str().unwrap(),
            "--expected-leaf-index",
            "0",
        ])
        .output()
        .expect("run ceremony-delegate");
    assert!(out.status.success(), "ceremony-delegate failed: {}", String::from_utf8_lossy(&out.stderr));

    // 3. CLI ceremony-sign-artifact
    let out = Command::new(bin)
        .args([
            "ceremony-sign-artifact",
            "--delegate-dir",
            del_dir.to_str().unwrap(),
            "--delegation",
            del_cert.to_str().unwrap(),
            "--artifact",
            art_path.to_str().unwrap(),
            "--label",
            "bundle.npkg",
            "--out-signature",
            art_sig.to_str().unwrap(),
            "--expected-leaf-index",
            "0",
        ])
        .output()
        .expect("run ceremony-sign-artifact");
    assert!(out.status.success(), "ceremony-sign-artifact failed: {}", String::from_utf8_lossy(&out.stderr));

    // 4. CLI ceremony-verify
    let out = Command::new(bin)
        .args([
            "ceremony-verify",
            "--root-pubkey",
            root_pub.to_str().unwrap(),
            "--expected-root-blake3",
            &root_b3,
            "--delegation",
            del_cert.to_str().unwrap(),
            "--artifact-sig",
            art_sig.to_str().unwrap(),
            "--artifact",
            art_path.to_str().unwrap(),
        ])
        .output()
        .expect("run ceremony-verify");
    assert!(out.status.success(), "ceremony-verify failed: {}", String::from_utf8_lossy(&out.stderr));
    let v_json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v_json["verified"], true);

    // 5. CLI ceremony-init inside git repo MUST fail closed with E_SIGNER_KEY_IN_GIT_REPO
    let bad_git = Path::new(env!("CARGO_MANIFEST_DIR")).join("forbidden-ceremony-dir");
    let git_out = Command::new(bin)
        .args([
            "ceremony-init",
            "--root-dir",
            bad_git.to_str().unwrap(),
            "--height",
            "5",
            "--owner",
            "Bad",
            "--ceremony-id",
            "bad",
            "--out-root-pubkey",
            tmp.path().join("x.pub").to_str().unwrap(),
            "--out-transcript",
            tmp.path().join("x.tx").to_str().unwrap(),
        ])
        .output()
        .expect("run ceremony-init in git repo");
    assert!(!git_out.status.success());
    assert!(String::from_utf8_lossy(&git_out.stderr).contains(E_SIGNER_KEY_IN_GIT_REPO));
}
