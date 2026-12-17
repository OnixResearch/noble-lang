#![forbid(unsafe_code)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_human_signer::hss_signer::{
    enforce_not_in_git_repo, init_hss_key, parse_dossier_identity, read_signer_leaf_state,
    sign_dossier, state_file_path, verify_dossier_approval, ExportedHssPublicKey, GitRepoKeyGuard,
    HssDossierApproval, SignerLeafState, E_HSS_KEY_EXHAUSTED, E_SIGNER_APPROVAL_MISMATCH,
    E_SIGNER_DOSSIER_INVALID, E_SIGNER_INSECURE_PERMS, E_SIGNER_KEY_ALREADY_EXISTS,
    E_SIGNER_KEY_IN_GIT_REPO, E_SIGNER_LEAF_REUSE, E_SIGNER_STATE_CORRUPT, HSS_JOURNAL_SCHEMA,
};
use noble_verify_core::pqc_lms::{
    canonical_approval_signing_message, decode_hex, encode_hex, verify_hss_signature, HssPublicKey,
    HssSignature, LmsTreeHeight, E_HSS_BAD_NSP, E_LMS_ROOT_MISMATCH, HSS_L2_H5_SIGNATURE_BYTES,
    LMS_PUBKEY_BYTES, LMS_SIGNATURE_BYTES,
};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new_outside_git(label: &str) -> Self {
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-human-signer-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_dossier(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../noble-spec-dossier/dossiers")
        .join(name)
}

#[test]
fn refuses_secret_key_storage_inside_git_repo_and_worktree() {
    // 1. Inside the actual noble-lang repository (worktree .git file or .git dir)
    let inside_repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("forbidden-key-dir");
    let err = enforce_not_in_git_repo(&inside_repo, GitRepoKeyGuard::EnforceOutsideGit)
        .expect_err("key dir inside repo MUST fail closed");
    assert_eq!(err.code, E_SIGNER_KEY_IN_GIT_REPO);

    // 2. Synthetic nested repo with `.git` directory
    let tmp = TempDirGuard::new_outside_git("git-dir-guard");
    let fake_repo = tmp.path().join("fake-repo");
    fs::create_dir_all(fake_repo.join(".git")).expect("create .git dir");
    let nested_key_dir = fake_repo.join("sub/keys");
    let pub_out = tmp.path().join("pub.json");
    let err_dir = init_hss_key(
        &nested_key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_out,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("init inside synthetic .git directory MUST fail");
    assert_eq!(err_dir.code, E_SIGNER_KEY_IN_GIT_REPO);
    assert!(!nested_key_dir.exists(), "must not create key dir on refusal");

    // 3. Synthetic git worktree with `.git` file
    let fake_wt = tmp.path().join("fake-wt");
    fs::create_dir_all(&fake_wt).expect("create worktree dir");
    fs::write(fake_wt.join(".git"), "gitdir: /nowhere\n").expect("write .git worktree file");
    let wt_key_dir = fake_wt.join("keys");
    let err_wt = init_hss_key(
        &wt_key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_out,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("init inside git worktree MUST fail");
    assert_eq!(err_wt.code, E_SIGNER_KEY_IN_GIT_REPO);

    // 4. Explicit AllowTempForTest permits temporary test directory even under `.git`
    let allowed = init_hss_key(
        &wt_key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_out,
        GitRepoKeyGuard::AllowTempForTest,
    )
    .expect("AllowTempForTest permits test init");
    assert_eq!(allowed.levels, 2);
    assert_eq!(allowed.height, 5);
}

#[test]
fn monotonic_leaf_increment_child_tree_rollover_and_noble_pcc_verification() {
    let tmp = TempDirGuard::new_outside_git("rollover-h5");
    let key_dir = tmp.path().join("hss-keys");
    let pub_path = tmp.path().join("britton-hss-pub.json");
    let dossier_path = repo_dossier("pqc-mlkem1024-cnsa2.v1.json");

    let exported = init_hss_key(
        &key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_path,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("init H5 HSS key outside git repo");
    assert_eq!(exported.total_leaf_capacity, 1024);

    // Verify strict Unix permissions: key_dir 0o700, secret files 0o600
    assert_eq!(
        fs::symlink_metadata(&key_dir).unwrap().permissions().mode() & 0o777,
        0o700
    );
    for secret in ["root_key.json", "state.json", "active_child_cache.json"] {
        let mode = fs::symlink_metadata(key_dir.join(secret))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600, "{secret} must be 0o600");
    }

    // Re-init on existing key_dir MUST fail closed (never overwrite live key)
    let dup_err = init_hss_key(
        &key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_path,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("re-init must not overwrite existing key");
    assert_eq!(dup_err.code, E_SIGNER_KEY_ALREADY_EXISTS);

    let root_pk = HssPublicKey::from_hex(&exported.hss_pubkey_hex).expect("parse root HssPublicKey");
    let ident = parse_dossier_identity(&dossier_path).expect("parse ML-KEM dossier identity");

    // Sign 33 consecutive approvals (leaves (0,0)..(0,31), then automatic child rollover to (1,0)!)
    for idx in 0u32..33 {
        let app_path = tmp.path().join(format!("approval-{idx:02}.json"));
        let ts = format!("2026-12-10T19:00:{:02}Z", idx % 60);
        let approval = sign_dossier(
            &key_dir,
            &dossier_path,
            &app_path,
            None,
            Some(&ts),
            GitRepoKeyGuard::EnforceOutsideGit,
        )
        .unwrap_or_else(|e| panic!("sign #{idx} failed: {e}"));

        let expected_lvl0 = idx / 32;
        let expected_lvl1 = idx % 32;
        assert_eq!(approval.level0_leaf_q, expected_lvl0);
        assert_eq!(approval.level1_leaf_q, expected_lvl1);

        // Verify persisted monotonic state strictly advanced
        let st = read_signer_leaf_state(&key_dir, GitRepoKeyGuard::EnforceOutsideGit)
            .expect("read state.json");
        assert_eq!(st.total_signatures_issued, u64::from(idx + 1));
        assert_eq!(st.next_level0_q, (idx + 1) / 32);
        assert_eq!(st.next_level1_q, (idx + 1) % 32);

        // Verify boundary leaves (0,0), (0,31), and post-rollover (1,0) end-to-end with noble-pcc!
        if idx == 0 || idx == 31 || idx == 32 {
            let msg = canonical_approval_signing_message(
                ident.dossier_blake3(),
                ident.spec_id(),
                ident.contract_id(),
                ident.abi_id(),
                &approval.approved_by,
                &approval.approved_at_utc,
            )
            .expect("canonical approval message");
            let sig = HssSignature::from_hex(&approval.hss_signature_hex)
                .expect("parse HssSignature from approval");
            assert_eq!(sig.to_bytes().len(), HSS_L2_H5_SIGNATURE_BYTES);
            let audit = verify_hss_signature(&root_pk, &msg, &sig)
                .unwrap_or_else(|e| panic!("noble-pcc verify_hss_signature failed at idx={idx}: {e}"));
            assert_eq!(audit.level0_leaf_q(), expected_lvl0);
            assert_eq!(audit.level1_leaf_q(), expected_lvl1);

            let report = verify_dossier_approval(&pub_path, &dossier_path, &app_path)
                .expect("verify_dossier_approval must pass");
            assert!(report.verified);
            assert_eq!(report.audit.level0_leaf_q(), expected_lvl0);
            assert_eq!(report.audit.level1_leaf_q(), expected_lvl1);
        }
    }
}

#[test]
fn crash_restart_persistence_pre_advance_burn_and_key_exhaustion() {
    let tmp = TempDirGuard::new_outside_git("crash-exhaust");
    let key_dir = tmp.path().join("keys");
    let pub_path = tmp.path().join("pub.json");
    let dossier_path = repo_dossier("pqc-mldsa87-cnsa2.v1.json");

    init_hss_key(
        &key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_path,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("init key");

    // 1. Issue leaf (0, 0)
    let app0 = tmp.path().join("app0.json");
    let a0 = sign_dossier(
        &key_dir,
        &dossier_path,
        &app0,
        None,
        Some("2026-12-10T19:10:00Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("sign leaf (0,0)");
    assert_eq!((a0.level0_leaf_q, a0.level1_leaf_q), (0, 0));

    // 2. Simulate crash AFTER state.json advance but BEFORE output approval write
    //    (pass an existing directory as `out_approval` so atomic rename fails!)
    let bad_out_dir = tmp.path().join("is-a-directory");
    fs::create_dir_all(&bad_out_dir).expect("create blocking dir");
    let crash_err = sign_dossier(
        &key_dir,
        &dossier_path,
        &bad_out_dir,
        None,
        Some("2026-12-10T19:10:01Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("writing approval over directory must fail");
    assert_ne!(crash_err.code, E_HSS_KEY_EXHAUSTED);

    // Leaf (0, 1) MUST already be burned on disk — restart MUST advance to (0, 2)!
    let st_after_crash = read_signer_leaf_state(&key_dir, GitRepoKeyGuard::EnforceOutsideGit)
        .expect("read state after crash");
    assert_eq!((st_after_crash.next_level0_q, st_after_crash.next_level1_q), (0, 2));

    // Also delete active_child_cache.json to simulate restart with missing cache
    fs::remove_file(key_dir.join("active_child_cache.json")).expect("remove child cache");

    let app2 = tmp.path().join("app2.json");
    let a2 = sign_dossier(
        &key_dir,
        &dossier_path,
        &app2,
        None,
        Some("2026-12-10T19:10:02Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("restart sign after crash + missing cache MUST recover cleanly");
    assert_eq!((a2.level0_leaf_q, a2.level1_leaf_q), (0, 2));
    assert!(verify_dossier_approval(&pub_path, &dossier_path, &app2).is_ok());

    // 3. Insecure permissions on state.json MUST fail closed
    let st_path = state_file_path(&key_dir);
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o644)).expect("chmod 644");
    let perm_err = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("perm.json"),
        None,
        None,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("insecure 0o644 state.json MUST fail closed");
    assert_eq!(perm_err.code, E_SIGNER_INSECURE_PERMS);
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).expect("restore 600");

    // 4a. Rollback attack on state.json while leaf_journal.ndjson records 3 leaves MUST fail with E_SIGNER_LEAF_REUSE!
    let good_state_bytes = fs::read(&st_path).unwrap();
    let mut rolled_back: SignerLeafState = serde_json::from_slice(&good_state_bytes).unwrap();
    rolled_back.next_level0_q = 0;
    rolled_back.next_level1_q = 0;
    rolled_back.total_signatures_issued = 0;
    fs::write(&st_path, serde_json::to_vec_pretty(&rolled_back).unwrap()).unwrap();
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).unwrap();
    let rb_err = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app-rollback.json"),
        None,
        Some("2026-12-10T19:15:00Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("rolled-back state.json MUST fail closed with E_SIGNER_LEAF_REUSE");
    assert_eq!(rb_err.code, E_SIGNER_LEAF_REUSE);

    // 4b. Counter invariant mismatch (`total_signatures_issued != l0*32 + l1`) MUST fail closed!
    let mut bad_total: SignerLeafState = serde_json::from_slice(&good_state_bytes).unwrap();
    bad_total.total_signatures_issued = 999;
    fs::write(&st_path, serde_json::to_vec_pretty(&bad_total).unwrap()).unwrap();
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).unwrap();
    let cnt_err = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app-bad-total.json"),
        None,
        Some("2026-12-10T19:15:01Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("inconsistent total_signatures_issued MUST fail closed");
    assert_eq!(cnt_err.code, E_SIGNER_STATE_CORRUPT);

    // 4c. Advance persisted state AND BLAKE3-chained leaf_journal.ndjson to final leaf (31, 31)
    //     and prove exact exhaustion at 1,024 leaves!
    let journal_path = key_dir.join("leaf_journal.ndjson");
    let existing_journal = fs::read_to_string(&journal_path).unwrap();
    let last_line: serde_json::Value = existing_journal
        .lines()
        .filter(|l| !l.trim().is_empty())
        .last()
        .map(|l| serde_json::from_str(l).unwrap())
        .expect("at least one journal line");
    let mut prev_chain = last_line["chain_blake3"].as_str().unwrap().to_string();
    let root_pk_b3 = last_line["root_pubkey_blake3"].as_str().unwrap().to_string();
    let dossier_b3 = last_line["dossier_blake3"].as_str().unwrap().to_string();
    let mut journal_out = existing_journal;
    for total in 4u64..=1023u64 {
        let reserved_idx = total - 1;
        let rl0 = (reserved_idx / 32) as u32;
        let rl1 = (reserved_idx % 32) as u32;
        let nl0 = (total / 32) as u32;
        let nl1 = (total % 32) as u32;
        let payload = format!(
            "noble-hss-journal-step/v1\n{}:{prev_chain}\n{rl0}\n{rl1}\n{total}\n{}:{dossier_b3}\n",
            prev_chain.len(),
            dossier_b3.len(),
        );
        let next_chain = blake3::hash(payload.as_bytes()).to_hex().to_string();
        let entry = serde_json::json!({
            "schema": HSS_JOURNAL_SCHEMA,
            "root_pubkey_blake3": root_pk_b3,
            "reserved_level0_q": rl0,
            "reserved_level1_q": rl1,
            "next_level0_q": nl0,
            "next_level1_q": nl1,
            "total_signatures_issued": total,
            "dossier_blake3": dossier_b3,
            "prev_chain_blake3": prev_chain,
            "chain_blake3": next_chain,
            "recorded_at_utc": "2026-12-10T19:19:00Z",
        });
        journal_out.push_str(&serde_json::to_string(&entry).unwrap());
        journal_out.push('\n');
        prev_chain = next_chain;
    }
    fs::write(&journal_path, journal_out).unwrap();
    fs::set_permissions(&journal_path, fs::Permissions::from_mode(0o600)).unwrap();

    let mut final_state: SignerLeafState = serde_json::from_slice(&good_state_bytes).unwrap();
    final_state.next_level0_q = 31;
    final_state.next_level1_q = 31;
    final_state.total_signatures_issued = 1023;
    fs::write(&st_path, serde_json::to_vec_pretty(&final_state).unwrap()).unwrap();
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).unwrap();

    let app_last = tmp.path().join("app-last.json");
    let a_last = sign_dossier(
        &key_dir,
        &dossier_path,
        &app_last,
        None,
        Some("2026-12-10T19:20:00Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("final leaf (31,31) MUST succeed");
    assert_eq!((a_last.level0_leaf_q, a_last.level1_leaf_q), (31, 31));
    assert!(verify_dossier_approval(&pub_path, &dossier_path, &app_last).is_ok());

    // 4d. Tampering a dossier body while keeping declared dossier_blake3 MUST fail closed!
    let mut tampered_dossier: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&dossier_path).unwrap()).unwrap();
    tampered_dossier["dossier"]["title"] = serde_json::Value::String("TAMPERED TITLE".to_string());
    let tampered_dossier_path = tmp.path().join("tampered-dossier.json");
    fs::write(
        &tampered_dossier_path,
        serde_json::to_vec_pretty(&tampered_dossier).unwrap(),
    )
    .unwrap();
    let td_err = verify_dossier_approval(&pub_path, &tampered_dossier_path, &app_last)
        .expect_err("tampered dossier body MUST fail closed");
    assert_eq!(td_err.code, E_SIGNER_DOSSIER_INVALID);

    // Next sign MUST fail closed with E_HSS_KEY_EXHAUSTED!
    let exhaust_err = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app-exhausted.json"),
        None,
        Some("2026-12-10T19:20:01Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("leaf #1025 MUST fail closed with E_HSS_KEY_EXHAUSTED");
    assert_eq!(exhaust_err.code, E_HSS_KEY_EXHAUSTED);
}

#[test]
fn cli_end_to_end_init_sign_verify_and_1bit_tamper_kills() {
    let bin = env!("CARGO_BIN_EXE_noble-human-signer");
    let tmp = TempDirGuard::new_outside_git("cli-e2e");
    let key_dir = tmp.path().join("human-key");
    let pub_path = tmp.path().join("human-pub.json");
    let app_path = tmp.path().join("approval.json");
    let dossier_path = repo_dossier("pqc-mlkem1024-cnsa2.v1.json");
    let other_dossier_path = repo_dossier("pqc-mldsa87-cnsa2.v1.json");

    // 1. CLI `init`
    let init_out = Command::new(bin)
        .args([
            "init",
            "--key-dir",
            key_dir.to_str().unwrap(),
            "--height",
            "5",
            "--owner",
            "Britton",
            "--out-pubkey",
            pub_path.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-human-signer init");
    assert!(
        init_out.status.success(),
        "init failed: {}",
        String::from_utf8_lossy(&init_out.stderr)
    );
    let exported: ExportedHssPublicKey =
        serde_json::from_slice(&init_out.stdout).expect("parse init stdout JSON");
    assert_eq!(exported.owner, "Britton");
    assert_eq!(exported.levels, 2);

    // 2. CLI `sign-dossier`
    let sign_out = Command::new(bin)
        .args([
            "sign-dossier",
            "--key-dir",
            key_dir.to_str().unwrap(),
            "--dossier",
            dossier_path.to_str().unwrap(),
            "--out-approval",
            app_path.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-human-signer sign-dossier");
    assert!(
        sign_out.status.success(),
        "sign-dossier failed: {}",
        String::from_utf8_lossy(&sign_out.stderr)
    );
    let approval: HssDossierApproval =
        serde_json::from_slice(&sign_out.stdout).expect("parse sign-dossier stdout JSON");
    assert_eq!((approval.level0_leaf_q, approval.level1_leaf_q), (0, 0));

    // 3. CLI `verify-approval`
    let verify_out = Command::new(bin)
        .args([
            "verify-approval",
            "--pubkey",
            pub_path.to_str().unwrap(),
            "--dossier",
            dossier_path.to_str().unwrap(),
            "--approval",
            app_path.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-human-signer verify-approval");
    assert!(
        verify_out.status.success(),
        "verify-approval failed: {}",
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_json: serde_json::Value =
        serde_json::from_slice(&verify_out.stdout).expect("parse verify stdout JSON");
    assert_eq!(verify_json["verified"], true);

    // 4. Wrong dossier MUST fail closed (E_SIGNER_APPROVAL_MISMATCH)
    let wrong_dossier_err = verify_dossier_approval(&pub_path, &other_dossier_path, &app_path)
        .expect_err("wrong dossier MUST fail");
    assert_eq!(wrong_dossier_err.code, E_SIGNER_APPROVAL_MISMATCH);

    // 5. 1-bit tamper in nsp, root sig_0, child_pk, child sig_1, and approved_by MUST fail closed!
    let base_wire = decode_hex(&approval.hss_signature_hex).expect("decode approval sig hex");
    let sig0_off = 4 + 40;
    let child_pk_off = 4 + LMS_SIGNATURE_BYTES + 24;
    let sig1_off = 4 + LMS_SIGNATURE_BYTES + LMS_PUBKEY_BYTES + 40;

    for (label, off, expected_code) in [
        ("nsp", 3usize, E_HSS_BAD_NSP),
        ("sig0", sig0_off, E_LMS_ROOT_MISMATCH),
        ("child_pk", child_pk_off, E_LMS_ROOT_MISMATCH),
        ("sig1", sig1_off, E_LMS_ROOT_MISMATCH),
    ] {
        let mut tampered_wire = base_wire.clone();
        tampered_wire[off] ^= 0x01;
        let mut tampered_app = approval.clone();
        tampered_app.hss_signature_hex = encode_hex(&tampered_wire);
        let tampered_path = tmp.path().join(format!("tampered-{label}.json"));
        fs::write(&tampered_path, serde_json::to_vec_pretty(&tampered_app).unwrap()).unwrap();
        let err = verify_dossier_approval(&pub_path, &dossier_path, &tampered_path)
            .expect_err(&format!("tampered {label} MUST fail closed"));
        assert_eq!(err.code, expected_code, "wrong error code for {label}");
    }

    // Tamper `approved_by` string -> cryptographic signature mismatch
    let mut tampered_by = approval;
    tampered_by.approved_by = "Mallory".to_string();
    let tampered_by_path = tmp.path().join("tampered-by.json");
    fs::write(&tampered_by_path, serde_json::to_vec_pretty(&tampered_by).unwrap()).unwrap();
    let by_err = verify_dossier_approval(&pub_path, &dossier_path, &tampered_by_path)
        .expect_err("tampered approved_by MUST fail");
    assert_eq!(by_err.code, E_LMS_ROOT_MISMATCH);

    // 6. CLI `init` inside git repo MUST exit non-zero with E_SIGNER_KEY_IN_GIT_REPO
    let bad_git_key = Path::new(env!("CARGO_MANIFEST_DIR")).join("cli-refused-key-dir");
    let git_fail = Command::new(bin)
        .args([
            "init",
            "--key-dir",
            bad_git_key.to_str().unwrap(),
            "--height",
            "5",
            "--owner",
            "Britton",
            "--out-pubkey",
            tmp.path().join("unused-pub.json").to_str().unwrap(),
        ])
        .output()
        .expect("run CLI init inside git repo");
    assert!(!git_fail.status.success());
    let stderr = String::from_utf8_lossy(&git_fail.stderr);
    assert!(
        stderr.contains(E_SIGNER_KEY_IN_GIT_REPO),
        "expected {E_SIGNER_KEY_IN_GIT_REPO} in stderr, got: {stderr}"
    );
}

#[test]
fn verified_dossier_newtype_enforces_hash_recomputation_and_4layer_bindings() {
    use noble_human_signer::hss_signer::VerifiedDossier;

    let dossier_path = repo_dossier("pqc-mlkem1024-cnsa2.v1.json");
    let verified = VerifiedDossier::load_and_verify(&dossier_path)
        .expect("committed ML-KEM dossier must mint VerifiedDossier");
    assert_eq!(verified.dossier_schema(), "noble-spec-dossier/v1");
    assert_eq!(verified.dossier_blake3(), verified.identity().dossier_blake3());
    assert_eq!(verified.spec_id(), verified.identity().spec_id());
    assert_eq!(verified.contract_id(), verified.identity().contract_id());
    assert_eq!(verified.abi_id(), verified.identity().abi_id());

    // Tampering any body field without recomputing dossier_blake3 MUST fail closed!
    let mut val: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&dossier_path).unwrap()).unwrap();
    val["dossier"]["title"] = serde_json::Value::String("TAMPERED".to_string());
    let err = VerifiedDossier::verify_json_str(&serde_json::to_string(&val).unwrap())
        .expect_err("tampered dossier MUST NOT mint VerifiedDossier");
    assert_eq!(err.code, E_SIGNER_DOSSIER_INVALID);

    // [R2-P1-19] Duplicate keys, UTF-8 BOM, `__proto__`, and unverified mutations MUST fail closed!
    let raw_good = fs::read_to_string(&dossier_path).unwrap();
    let with_bom = format!("\u{FEFF}{raw_good}");
    assert_eq!(
        VerifiedDossier::verify_json_str(&with_bom)
            .expect_err("BOM-prefixed dossier MUST fail closed")
            .code,
        E_SIGNER_DOSSIER_INVALID
    );
    let dup_json = format!("{{\"a\":1,\"a\":2,\"dossier\":{}}}", val["dossier"]);
    assert_eq!(
        VerifiedDossier::verify_json_str(&dup_json)
            .expect_err("duplicate JSON key MUST fail closed")
            .code,
        E_SIGNER_DOSSIER_INVALID
    );
    let proto_json = format!("{{\"__proto__\":{{}},\"dossier\":{}}}", val["dossier"]);
    assert_eq!(
        VerifiedDossier::verify_json_str(&proto_json)
            .expect_err("__proto__ key MUST fail closed")
            .code,
        E_SIGNER_DOSSIER_INVALID
    );
}

#[test]
fn r2_p1_19_hss_signer_forward_burn_crash_recovery_and_gt1_gap_rejection() {
    use noble_human_signer::hss_signer::{recover_hss_state_forward_burn, HssCrashRecoveryOutcome};

    let tmp = TempDirGuard::new_outside_git("hss-crash-recovery");
    let key_dir = tmp.path().join("hss-key");
    let pub_out = tmp.path().join("root-pub.json");
    let dossier_path = repo_dossier("pqc-mlkem1024-cnsa2.v1.json");

    init_hss_key(
        &key_dir,
        LmsTreeHeight::H5,
        "Britton",
        &pub_out,
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("init H5 HSS key");

    let st_path = state_file_path(&key_dir);
    let state_at_0 = fs::read(&st_path).unwrap();

    // Sign leaf (0, 0) cleanly -> journal & state advance to (0, 1).
    let app0 = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app0.json"),
        None,
        Some("2026-12-16T01:00:00Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("sign leaf (0,0)");
    assert_eq!((app0.level0_leaf_q, app0.level1_leaf_q), (0, 0));

    // Simulate crash between journal fsync and state.json rename (state at (0,0), journal at (0,1)).
    fs::write(&st_path, &state_at_0).unwrap();
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).unwrap();

    // Unaudited sign_dossier MUST still refuse rollback/mismatch!
    let err = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app-blocked.json"),
        None,
        Some("2026-12-16T01:00:01Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect_err("unaudited mismatch must fail closed");
    assert_eq!(err.code, E_SIGNER_LEAF_REUSE);

    // Audited 1-step forward-burn recovery burns (0,0) and advances state.json to (0,1).
    let rec = recover_hss_state_forward_burn(&key_dir, GitRepoKeyGuard::EnforceOutsideGit)
        .expect("1-step forward-burn recovery must succeed");
    match rec {
        HssCrashRecoveryOutcome::ForwardBurnedUncommittedLeaf {
            burned_level0_q,
            burned_level1_q,
            recovered_next_level0_q,
            recovered_next_level1_q,
            total_signatures_issued,
            burned_dossier_blake3: _,
            journal_chain_blake3: _,
        } => {
            assert_eq!((burned_level0_q, burned_level1_q), (0, 0));
            assert_eq!((recovered_next_level0_q, recovered_next_level1_q), (0, 1));
            assert_eq!(total_signatures_issued, 1);
        }
        other => panic!("expected ForwardBurnedUncommittedLeaf, got {other:?}"),
    }

    // Subsequent signature uses fresh leaf (0, 1) — leaf (0, 0) is NEVER reused!
    let app1 = sign_dossier(
        &key_dir,
        &dossier_path,
        &tmp.path().join("app1.json"),
        None,
        Some("2026-12-16T01:00:02Z"),
        GitRepoKeyGuard::EnforceOutsideGit,
    )
    .expect("sign leaf (0,1) after recovery");
    assert_eq!((app1.level0_leaf_q, app1.level1_leaf_q), (0, 1));

    // Gap > 1 (state at (0,0), journal at (0,2)) MUST fail closed even in recovery!
    fs::write(&st_path, &state_at_0).unwrap();
    fs::set_permissions(&st_path, fs::Permissions::from_mode(0o600)).unwrap();
    let gap2_err = recover_hss_state_forward_burn(&key_dir, GitRepoKeyGuard::EnforceOutsideGit)
        .expect_err("gap > 1 MUST fail closed");
    assert_eq!(gap2_err.code, E_SIGNER_LEAF_REUSE);
}
