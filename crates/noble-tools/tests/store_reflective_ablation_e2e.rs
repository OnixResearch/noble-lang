#![forbid(unsafe_code)]
//! End-to-end tests for Noble's Reflective Store-Node Discovery & Dependency-Cut Ablation CLI:
//! - `noble store ablate <kernel.nssa> --store-dir <dir> [--args <a0,a1,...>] [--json]`
//! - `noble store reflect --kernels-dir <dir> --store-dir <dir> [--max-candidates <N>] [--json]`
//! - `noble spec why <spec_id_or_name> --store-dir <dir> [--json]`

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_store_core::reflective_ablation::{
    compute_reflection_report_blake3, spans_overlap, verify_ablation_receipt_integrity,
    verify_why_provenance_integrity, DependencyCutAblationReceipt, ReflectiveDiscoveryReport,
    ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
    STORE_ABLATION_RECEIPT_SCHEMA_V1, STORE_REFLECTION_REPORT_SCHEMA_V1,
};

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "noble-store-reflective-ablation-e2e-{tag}-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

fn ref_mix_loop(a: u64, b: u64) -> u64 {
    let mut acc = a ^ 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..8u64 {
        let term = acc.wrapping_add(b).wrapping_add(i);
        acc = term.wrapping_mul(3) ^ (b.wrapping_add(i));
    }
    acc
}

const ABLATE_KERNEL_NSSA: &str = r#"// Live dependency-cut ablation test kernel
fn store_ablate_mix_loop(%a: i64, %b: i64) -> i64 {
  %seed = const 0x9E3779B97F4A7C15
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %a, %seed
  %acc = copy %init
  for %i in 0..%rounds {
    %t1 = i64.add %acc, %b
    %t2 = i64.add %t1, %i
    %mul = i64.mul %t2, %k3
    %bi = i64.add %b, %i
    %next = i64.xor %mul, %bi
    %acc = copy %next
  }
  ret %acc
}
"#;

const REFLECT_KERNEL_A: &str = r#"// Kernel A sharing a disjoint repeated mix loop block
fn reflect_kernel_alpha(%a: i64, %b: i64) -> i64 {
  %seed = const 0x9E3779B97F4A7C15
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %a, %seed
  %acc = copy %init
  for %i in 0..%rounds {
    %t1 = i64.add %acc, %b
    %t2 = i64.add %t1, %i
    %mul = i64.mul %t2, %k3
    %bi = i64.add %b, %i
    %next = i64.xor %mul, %bi
    %acc = copy %next
  }
  ret %acc
}
"#;

const REFLECT_KERNEL_B: &str = r#"// Kernel B sharing the exact same disjoint mix loop block (alpha-renamed)
fn reflect_kernel_beta(%lhs: i64, %rhs: i64) -> i64 {
  %salt = const 0x517CC1B727220A95
  %k3 = const 3
  %rounds = const 8
  let mut %state = 0
  %start = i64.add %lhs, %salt
  %state = copy %start
  for %step in 0..%rounds {
    %u1 = i64.add %state, %rhs
    %u2 = i64.add %u1, %step
    %prod = i64.mul %u2, %k3
    %rb = i64.add %rhs, %step
    %updated = i64.xor %prod, %rb
    %state = copy %updated
  }
  %out = i64.xor %state, %lhs
  ret %out
}
"#;

const REFLECT_KERNEL_C: &str = r#"// Kernel C adding a third disjoint copy of the shared mix loop
fn reflect_kernel_gamma(%x: i64, %y: i64) -> i64 {
  %mask = const 0xFF00FF00FF00FF00
  %k3 = const 3
  %rounds = const 8
  let mut %acc = 0
  %init = i64.xor %x, %mask
  %acc = copy %init
  for %k in 0..%rounds {
    %t1 = i64.add %acc, %y
    %t2 = i64.add %t1, %k
    %mul = i64.mul %t2, %k3
    %yk = i64.add %y, %k
    %next = i64.xor %mul, %yk
    %acc = copy %next
  }
  %final_val = i64.add %acc, %y
  ret %final_val
}
"#;

#[test]
fn noble_store_ablate_proves_dep_cut_and_required_dep_failure_live() {
    let root_tmp = unique_test_dir("ablate");
    let store_dir = root_tmp.join("cas-store");
    let kernel_path = root_tmp.join("store_ablate_mix_loop.nssa");
    fs::write(&kernel_path, ABLATE_KERNEL_NSSA).expect("write ablate kernel");

    let out = Command::new(noble_bin())
        .arg("store")
        .arg("ablate")
        .arg(&kernel_path)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--args")
        .arg("42,1337")
        .arg("--json")
        .output()
        .expect("spawn noble store ablate");
    assert!(
        out.status.success(),
        "`noble store ablate` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt: DependencyCutAblationReceipt =
        serde_json::from_slice(&out.stdout).expect("parse DependencyCutAblationReceipt JSON");
    assert_eq!(receipt.schema, STORE_ABLATION_RECEIPT_SCHEMA_V1);
    assert_eq!(receipt.kernel_name, "store_ablate_mix_loop");
    assert_eq!(receipt.cold_output_u64, ref_mix_loop(42, 1337));
    assert!(
        receipt.invariant_holds,
        "dependency-cut invariant must hold"
    );
    assert!(
        receipt.irrelevant_ablation_cache_hit,
        "irrelevant ablation MUST hit warm CAS cache"
    );
    assert!(
        receipt.irrelevant_ablation_lean_stripped,
        "irrelevant ablation MUST run with Lean stripped from PATH/env"
    );
    assert!(
        receipt.irrelevant_ablation_output_eq,
        "irrelevant ablation output MUST equal cold output"
    );
    assert!(
        receipt.required_dep_tamper_rejected,
        "1-byte tamper of required CAS blob MUST fail closed"
    );
    assert!(
        receipt.required_dep_missing_rejected,
        "deletion of required CAS blob MUST fail closed"
    );
    assert!(
        receipt
            .required_dep_error_codes
            .iter()
            .any(|c| c == "E_STORE_BLOB_TAMPERED"),
        "expected E_STORE_BLOB_TAMPERED in {:?}",
        receipt.required_dep_error_codes
    );
    assert!(
        receipt
            .required_dep_error_codes
            .iter()
            .any(|c| c == "E_STORE_BLOB_MISSING" || c == "E_STORE_DEP_MISSING"),
        "expected missing-blob error code in {:?}",
        receipt.required_dep_error_codes
    );
    assert!(
        !receipt.dependency_closure.is_empty(),
        "dependency_closure must list required dependencies"
    );
    verify_ablation_receipt_integrity(&receipt).expect("ablation receipt BLAKE3 must verify");

    let persisted_path = store_dir
        .join("ablation")
        .join(format!("{}.json", receipt.spec_id));
    assert!(
        persisted_path.is_file(),
        "ablation receipt file `{}` must exist on disk",
        persisted_path.display()
    );
    let persisted: DependencyCutAblationReceipt = serde_json::from_slice(
        &fs::read(&persisted_path).expect("read persisted ablation receipt"),
    )
    .expect("parse persisted ablation receipt");
    assert_eq!(persisted, receipt);

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn noble_store_reflect_and_spec_why_provenance_roundtrip_and_tamper_control() {
    let root_tmp = unique_test_dir("reflect");
    let kernels_dir = root_tmp.join("kernels");
    let store_dir = root_tmp.join("store-primary");
    let offline_store_dir = root_tmp.join("store-offline-fallback");
    fs::create_dir_all(&kernels_dir).expect("create kernels dir");

    fs::write(kernels_dir.join("alpha.nssa"), REFLECT_KERNEL_A).expect("write alpha.nssa");
    fs::write(kernels_dir.join("beta.nssa"), REFLECT_KERNEL_B).expect("write beta.nssa");
    fs::write(kernels_dir.join("gamma.nssa"), REFLECT_KERNEL_C).expect("write gamma.nssa");

    // 1. Primary reflection run (uses `vein` if available on PATH, else built-in AST fallback).
    let reflect_out = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--max-candidates")
        .arg("8")
        .arg("--json")
        .output()
        .expect("spawn noble store reflect");
    assert!(
        reflect_out.status.success(),
        "`noble store reflect` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        reflect_out.status,
        String::from_utf8_lossy(&reflect_out.stdout),
        String::from_utf8_lossy(&reflect_out.stderr)
    );

    let report: ReflectiveDiscoveryReport =
        serde_json::from_slice(&reflect_out.stdout).expect("parse ReflectiveDiscoveryReport JSON");
    assert_eq!(report.schema, STORE_REFLECTION_REPORT_SCHEMA_V1);
    assert_eq!(report.kernels_scanned, 3);
    assert!(
        report.disjoint_candidates_found >= 1,
        "must discover at least 1 disjoint candidate across alpha/beta/gamma"
    );
    assert!(
        report.provenance_written >= 1,
        "must write provenance records for discovered candidates"
    );
    assert_eq!(
        report.report_blake3,
        compute_reflection_report_blake3(&report)
    );

    let top = report
        .candidates
        .iter()
        .find(|c| c.recommended_action == ACTION_PROMOTE_STORE_NODE)
        .expect("at least one candidate must be classified as promote_store_node");
    assert!(
        top.copies >= 2,
        "promoted candidate must have >= 2 disjoint copies"
    );
    assert!(top.est_removable_lines >= 2);
    assert!(top.est_removable_non_ws_bytes >= 24);
    for (idx_a, sa) in top.spans.iter().enumerate() {
        for sb in top.spans.iter().skip(idx_a + 1) {
            assert!(
                !spans_overlap(
                    &sa.file_path,
                    sa.start_line,
                    sa.end_line,
                    &sb.file_path,
                    sb.start_line,
                    sb.end_line,
                ),
                "candidate spans must be mutually disjoint: {sa:?} vs {sb:?}"
            );
        }
    }

    // 2. Roundtrip `noble spec why` by exact spec_id, spec_id prefix, AND candidate_name!
    let spec_prefix = &top.spec_id[..12];
    for lookup in [
        top.spec_id.as_str(),
        spec_prefix,
        top.candidate_name.as_str(),
    ] {
        let why_out = Command::new(noble_bin())
            .arg("spec")
            .arg("why")
            .arg(lookup)
            .arg("--store-dir")
            .arg(&store_dir)
            .arg("--json")
            .output()
            .expect("spawn noble spec why");
        assert!(
            why_out.status.success(),
            "`noble spec why {lookup}` failed ({}):\nstdout:\n{}\nstderr:\n{}",
            why_out.status,
            String::from_utf8_lossy(&why_out.stdout),
            String::from_utf8_lossy(&why_out.stderr)
        );
        let prov: ReflectiveWhyProvenance =
            serde_json::from_slice(&why_out.stdout).expect("parse ReflectiveWhyProvenance JSON");
        assert_eq!(prov.schema, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1);
        assert_eq!(prov.spec_id, top.spec_id);
        assert_eq!(prov.candidate_name, top.candidate_name);
        assert_eq!(prov.recommended_action, ACTION_PROMOTE_STORE_NODE);
        assert!(!prov.motivating_friction.is_empty());
        assert!(!prov.required_invariant.is_empty());
        assert!(!prov.rejected_alternatives.is_empty());
        assert!(!prov.counterexample_if_removed.is_empty());
        assert_eq!(prov.provenance_blake3, top.provenance_blake3);
        verify_why_provenance_integrity(&prov).expect("verified provenance must pass BLAKE3 check");
    }

    // 3. Offline AST fallback check (with `vein` stripped from PATH):
    let offline_out = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&offline_store_dir)
        .arg("--json")
        .env("PATH", "/nonexistent-no-vein")
        .output()
        .expect("spawn offline noble store reflect");
    assert!(
        offline_out.status.success(),
        "offline `noble store reflect` failed ({}):\nstderr:\n{}",
        offline_out.status,
        String::from_utf8_lossy(&offline_out.stderr)
    );
    let offline_report: ReflectiveDiscoveryReport =
        serde_json::from_slice(&offline_out.stdout).expect("parse offline reflection JSON");
    assert!(
        !offline_report.vein_used,
        "offline fallback must set vein_used=false"
    );
    assert!(
        offline_report
            .candidates
            .iter()
            .any(|c| c.recommended_action == ACTION_PROMOTE_STORE_NODE),
        "offline AST fallback must still discover promote_store_node candidate"
    );

    // 4. Negative Control: Flip 1 byte in persisted provenance JSON -> `noble spec why` MUST FAIL CLOSED!
    let prov_file = store_dir
        .join("provenance")
        .join(format!("{}.json", top.spec_id));
    let raw_prov = fs::read_to_string(&prov_file).expect("read persisted provenance JSON");
    let tampered = raw_prov.replacen("disjoint", "disjoinX", 1);
    assert_ne!(
        raw_prov, tampered,
        "tamper edit must flip 1 byte in provenance JSON"
    );
    fs::write(&prov_file, tampered).expect("write tampered provenance JSON");

    let tampered_why = Command::new(noble_bin())
        .arg("spec")
        .arg("why")
        .arg(&top.spec_id)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn tampered noble spec why");
    assert!(
        !tampered_why.status.success(),
        "1-byte tampered provenance JSON MUST fail closed, but succeeded:\nstdout:\n{}",
        String::from_utf8_lossy(&tampered_why.stdout)
    );
    let tampered_stderr = String::from_utf8_lossy(&tampered_why.stderr);
    assert!(
        tampered_stderr.contains("E_WHY_PROVENANCE_DIGEST_MISMATCH"),
        "expected E_WHY_PROVENANCE_DIGEST_MISMATCH on tampered provenance, got stderr:\n{tampered_stderr}"
    );

    let _ = fs::remove_dir_all(&root_tmp);
}

#[test]
fn noble_store_reflect_vein_ca_store_zero_copy_and_tamper_fail_closed() {
    use noble_store_core::core::{BundleHash, CoreError, MAX_BUNDLE_BYTES};
    use noble_store_core::local_disk::DiskBlobStore;

    // Locate installed `vein` binary via PATH (or `$HOME/.local/bin/vein`).
    let mut path_entries: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(home) = std::env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local").join("bin");
        if !path_entries.iter().any(|p| p == &local_bin) {
            path_entries.push(local_bin);
        }
    }
    let vein_dir = path_entries
        .iter()
        .find(|dir| dir.join("vein").is_file())
        .cloned()
        .expect("installed `vein` binary must be present on PATH or $HOME/.local/bin");
    let joined_path = std::env::join_paths(&path_entries).expect("join PATH with vein dir");
    assert!(vein_dir.join("vein").is_file());

    let root_tmp = unique_test_dir("vein-ca-store");
    let kernels_dir = root_tmp.join("kernels");
    let store_dir = root_tmp.join("store");
    fs::create_dir_all(&kernels_dir).expect("create kernels dir");
    fs::write(kernels_dir.join("alpha.nssa"), REFLECT_KERNEL_A).expect("write alpha.nssa");
    fs::write(kernels_dir.join("beta.nssa"), REFLECT_KERNEL_B).expect("write beta.nssa");
    fs::write(kernels_dir.join("gamma.nssa"), REFLECT_KERNEL_C).expect("write gamma.nssa");

    // 1. Run `noble store reflect` with real `vein --ca-store <store>` zero-copy wiring.
    let reflect_out = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--max-candidates")
        .arg("8")
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn noble store reflect with vein --ca-store");
    assert!(
        reflect_out.status.success(),
        "`noble store reflect` with vein --ca-store failed ({}):\nstdout:\n{}\nstderr:\n{}",
        reflect_out.status,
        String::from_utf8_lossy(&reflect_out.stdout),
        String::from_utf8_lossy(&reflect_out.stderr)
    );

    let report: ReflectiveDiscoveryReport =
        serde_json::from_slice(&reflect_out.stdout).expect("parse ReflectiveDiscoveryReport JSON");
    assert_eq!(report.schema, STORE_REFLECTION_REPORT_SCHEMA_V1);
    assert!(
        report.vein_used,
        "installed vein must set vein_used=true via --ca-store"
    );
    assert_eq!(
        report.report_blake3,
        compute_reflection_report_blake3(&report)
    );
    assert!(
        report.disjoint_candidates_found >= 1,
        "must discover at least 1 disjoint candidate"
    );

    // 2. Verify `<store>/vein/refs/store-promotions.json` and zero-copy `DiskBlobStore` read + BLAKE3 verification.
    let ref_path = store_dir
        .join("vein")
        .join("refs")
        .join("store-promotions.json");
    assert!(
        ref_path.is_file(),
        "vein CA store ref `{}` must exist",
        ref_path.display()
    );
    let ref_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&ref_path).expect("read store-promotions.json"))
            .expect("parse store-promotions.json");
    assert_eq!(ref_json["schema"].as_str(), Some("vein-ca-store-ref/v1"));
    assert_eq!(ref_json["kind"].as_str(), Some("store-promotions"));
    assert_eq!(
        ref_json["artifact_schema"].as_str(),
        Some("vein-store-promotions/v1")
    );
    let blob_hex = ref_json["blob_blake3"]
        .as_str()
        .expect("store-promotions.json must contain blob_blake3");
    let blob_hash = BundleHash::parse_hex(blob_hex).expect("parse 64-hex blob_blake3");
    let blob_path = store_dir.join("blobs").join(format!("{blob_hex}.blob"));
    assert!(
        blob_path.is_file(),
        "CA blob `{}` written by vein must exist under <store>/blobs/",
        blob_path.display()
    );

    let disk_store =
        DiskBlobStore::open_existing(store_dir.join("blobs")).expect("open existing DiskBlobStore");
    let verified_bytes = disk_store
        .get_blob_if_present(&blob_hash, MAX_BUNDLE_BYTES)
        .expect("DiskBlobStore must BLAKE3-verify vein's store-promotions blob")
        .expect("store-promotions blob must be present in DiskBlobStore");
    let promo_doc: serde_json::Value =
        serde_json::from_slice(&verified_bytes).expect("parse verified store-promotions blob JSON");
    assert_eq!(
        promo_doc["schema"].as_str(),
        Some("vein-store-promotions/v1")
    );

    // 3. Negative tamper control: corrupt 1 byte of the `.blob` file referenced by `vein/refs/store-promotions.json`.
    let mut corrupted = fs::read(&blob_path).expect("read blob bytes before tamper");
    assert!(!corrupted.is_empty(), "blob must be non-empty");
    corrupted[0] ^= 0x01;
    fs::write(&blob_path, &corrupted).expect("write tampered blob bytes");

    let disk_tamper = disk_store.get_blob_if_present(&blob_hash, MAX_BUNDLE_BYTES);
    assert!(
        matches!(disk_tamper, Err(CoreError::BundleHashMismatch { .. })),
        "DiskBlobStore MUST reject tampered blob with BundleHashMismatch, got {disk_tamper:?}"
    );

    let tampered_reflect = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn noble store reflect against tampered CA blob");
    assert!(
        !tampered_reflect.status.success(),
        "tampered vein CA-store blob MUST fail closed (never silently fall back), stdout:\n{}",
        String::from_utf8_lossy(&tampered_reflect.stdout)
    );
    let tampered_stderr = String::from_utf8_lossy(&tampered_reflect.stderr);
    assert!(
        tampered_stderr.contains("E_VEIN_CA_STORE_BLOB_TAMPERED"),
        "expected E_VEIN_CA_STORE_BLOB_TAMPERED on tampered CA blob, got stderr:\n{tampered_stderr}"
    );

    // 4. Negative missing-blob control: even if a `vein` process emits valid JSON to stdout,
    // a ref pointing to a missing blob MUST fail closed (NEVER silently fall back to stdout!).
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;

        let fake_bin_dir = root_tmp.join("fake-vein-bin");
        let missing_store = root_tmp.join("store-missing-blob");
        fs::create_dir_all(&fake_bin_dir).expect("create fake vein bin dir");
        let fake_vein = fake_bin_dir.join("vein");
        let missing_hash = "a".repeat(64);
        let script = format!(
            "#!/bin/sh\n\
             set -eu\n\
             STORE=\"\"\n\
             while [ $# -gt 0 ]; do\n\
               if [ \"$1\" = \"--ca-store\" ]; then STORE=\"$2\"; shift 2; else shift; fi\n\
             done\n\
             mkdir -p \"$STORE/blobs\" \"$STORE/vein/refs\"\n\
             printf '{{\"schema\":\"vein-ca-store-ref/v1\",\"kind\":\"store-promotions\",\"artifact_schema\":\"vein-store-promotions/v1\",\"blob_blake3\":\"{missing_hash}\",\"byte_len\":42}}\\n' > \"$STORE/vein/refs/store-promotions.json\"\n\
             printf '{{\"schema\":\"vein-store-promotions/v1\",\"candidate_count\":0,\"candidates\":[]}}\\n'\n"
        );
        fs::write(&fake_vein, script).expect("write fake vein shim");
        let mut perms = fs::metadata(&fake_vein)
            .expect("stat fake vein")
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&fake_vein, perms).expect("chmod +x fake vein");

        let mut fake_path_entries = vec![fake_bin_dir];
        fake_path_entries.extend(path_entries.iter().cloned());
        let fake_joined_path =
            std::env::join_paths(&fake_path_entries).expect("join PATH with fake vein dir");

        let missing_reflect = Command::new(noble_bin())
            .arg("store")
            .arg("reflect")
            .arg("--kernels-dir")
            .arg(&kernels_dir)
            .arg("--store-dir")
            .arg(&missing_store)
            .arg("--json")
            .env("PATH", &fake_joined_path)
            .output()
            .expect("spawn noble store reflect with missing CA blob");
        assert!(
            !missing_reflect.status.success(),
            "missing CA-store blob MUST fail closed (never fall back to stdout), stdout:\n{}",
            String::from_utf8_lossy(&missing_reflect.stdout)
        );
        let missing_stderr = String::from_utf8_lossy(&missing_reflect.stderr);
        assert!(
            missing_stderr.contains("E_VEIN_CA_STORE_BLOB_MISSING"),
            "expected E_VEIN_CA_STORE_BLOB_MISSING on missing CA blob, got stderr:\n{missing_stderr}"
        );
    }

    let _ = fs::remove_dir_all(&root_tmp);
}

#[cfg(unix)]
#[test]
fn noble_store_reflect_rejects_symlinks_vein_failure_and_tampered_ref_json() {
    use std::os::unix::fs::{symlink, PermissionsExt};

    let mut path_entries: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(home) = std::env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local").join("bin");
        if !path_entries.iter().any(|p| p == &local_bin) {
            path_entries.push(local_bin);
        }
    }
    let joined_path = std::env::join_paths(&path_entries).expect("join PATH");

    let root_tmp = unique_test_dir("reflect-p1-9-p2-1");
    let kernels_dir = root_tmp.join("kernels");
    fs::create_dir_all(&kernels_dir).expect("create kernels dir");
    fs::write(kernels_dir.join("alpha.nssa"), REFLECT_KERNEL_A).expect("write alpha.nssa");
    fs::write(kernels_dir.join("beta.nssa"), REFLECT_KERNEL_B).expect("write beta.nssa");

    // 1. P1-9: Symlinked `vein/` dir MUST fail closed (never fall back to AST exit 0).
    let decoy_dir = root_tmp.join("decoy-target");
    fs::create_dir_all(&decoy_dir).expect("create decoy dir");
    let sym_vein_store = root_tmp.join("store-sym-vein");
    fs::create_dir_all(&sym_vein_store).expect("create store-sym-vein");
    symlink(&decoy_dir, sym_vein_store.join("vein")).expect("symlink vein/");
    let out_sym_vein = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&sym_vein_store)
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn noble store reflect on symlinked vein/");
    assert!(
        !out_sym_vein.status.success(),
        "symlinked vein/ MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&out_sym_vein.stdout)
    );
    assert!(
        String::from_utf8_lossy(&out_sym_vein.stderr).contains("E_NOBLE_SYMLINK_REJECTED"),
        "expected E_NOBLE_SYMLINK_REJECTED for symlinked vein/, got:\n{}",
        String::from_utf8_lossy(&out_sym_vein.stderr)
    );

    // 2. P1-9: Symlinked `vein/refs/` dir MUST fail closed.
    let sym_refs_store = root_tmp.join("store-sym-refs");
    fs::create_dir_all(sym_refs_store.join("vein")).expect("create store-sym-refs/vein");
    symlink(&decoy_dir, sym_refs_store.join("vein").join("refs")).expect("symlink vein/refs");
    let out_sym_refs = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&sym_refs_store)
        .arg("--json")
        .env("PATH", &joined_path)
        .output()
        .expect("spawn noble store reflect on symlinked vein/refs/");
    assert!(
        !out_sym_refs.status.success(),
        "symlinked vein/refs/ MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&out_sym_refs.stdout)
    );
    assert!(
        String::from_utf8_lossy(&out_sym_refs.stderr).contains("E_NOBLE_SYMLINK_REJECTED"),
        "expected E_NOBLE_SYMLINK_REJECTED for symlinked vein/refs/, got:\n{}",
        String::from_utf8_lossy(&out_sym_refs.stderr)
    );

    // 3. P1-9: Non-zero `vein --ca-store` exit MUST fail closed (NOT swallowed into AST fallback).
    let fail_bin_dir = root_tmp.join("fail-vein-bin");
    fs::create_dir_all(&fail_bin_dir).expect("create fail-vein-bin");
    let fail_vein = fail_bin_dir.join("vein");
    fs::write(
        &fail_vein,
        "#!/bin/sh\necho 'simulated vein tamper failure' >&2\nexit 2\n",
    )
    .expect("write failing vein shim");
    fs::set_permissions(&fail_vein, fs::Permissions::from_mode(0o755))
        .expect("chmod +x failing vein");
    let fail_path = std::env::join_paths([fail_bin_dir]).expect("join failing vein PATH");
    let fail_store = root_tmp.join("store-vein-exit2");
    let out_vein_fail = Command::new(noble_bin())
        .arg("store")
        .arg("reflect")
        .arg("--kernels-dir")
        .arg(&kernels_dir)
        .arg("--store-dir")
        .arg(&fail_store)
        .arg("--json")
        .env("PATH", &fail_path)
        .output()
        .expect("spawn noble store reflect with failing vein");
    assert!(
        !out_vein_fail.status.success(),
        "non-zero vein exit MUST fail closed, stdout:\n{}",
        String::from_utf8_lossy(&out_vein_fail.stdout)
    );
    assert!(
        String::from_utf8_lossy(&out_vein_fail.stderr).contains("E_STORE_REFLECT_VEIN_FAILED"),
        "expected E_STORE_REFLECT_VEIN_FAILED on non-zero vein exit, got:\n{}",
        String::from_utf8_lossy(&out_vein_fail.stderr)
    );

    // 4. P2-1: Tampered `vein/refs/store-promotions.json` (duplicate keys, missing byte_len,
    // unknown field, and mismatched byte_len) MUST fail closed.
    let blob_bytes =
        br#"{"schema":"vein-store-promotions/v1","candidate_count":0,"candidates":[]}"#;
    let blob_hex = blake3::hash(blob_bytes).to_hex().to_string();
    let blob_len = blob_bytes.len();
    let prefix = concat!(
        r#"{"schema":"vein-ca-store-ref/v1","#,
        r#""kind":"store-promotions","#,
        r#""artifact_schema":"vein-store-promotions/v1","#,
    );
    let cases: [(&str, String, &str); 4] = [
        (
            "dup-keys",
            format!(
                r#"{prefix}"blob_blake3":"{blob_hex}","blob_blake3":"{blob_hex}","byte_len":{blob_len}}}"#
            ),
            "E_WITNESS_DUPLICATE_JSON_KEY",
        ),
        (
            "missing-byte-len",
            format!(r#"{prefix}"blob_blake3":"{blob_hex}"}}"#),
            "E_VEIN_CA_STORE_REF_INVALID",
        ),
        (
            "unknown-field",
            format!(
                r#"{prefix}"blob_blake3":"{blob_hex}","byte_len":{blob_len},"extra_untrusted":true}}"#
            ),
            "E_VEIN_CA_STORE_REF_INVALID",
        ),
        (
            "wrong-byte-len",
            format!(
                r#"{prefix}"blob_blake3":"{blob_hex}","byte_len":{}}}"#,
                blob_len + 1
            ),
            "E_VEIN_CA_STORE_BLOB_TAMPERED",
        ),
    ];

    for (tag, ref_body, expected_code) in cases {
        let case_store = root_tmp.join(format!("store-ref-{tag}"));
        fs::create_dir_all(case_store.join("blobs")).expect("create case blobs dir");
        fs::create_dir_all(case_store.join("vein").join("refs")).expect("create case refs dir");
        fs::write(
            case_store.join("blobs").join(format!("{blob_hex}.blob")),
            blob_bytes,
        )
        .expect("write valid blob");
        fs::write(
            case_store
                .join("vein")
                .join("refs")
                .join("store-promotions.json"),
            ref_body,
        )
        .expect("write tampered store-promotions.json");

        let out_case = Command::new(noble_bin())
            .arg("store")
            .arg("reflect")
            .arg("--kernels-dir")
            .arg(&kernels_dir)
            .arg("--store-dir")
            .arg(&case_store)
            .arg("--json")
            .env("PATH", &joined_path)
            .output()
            .expect("spawn noble store reflect on tampered ref");
        assert!(
            !out_case.status.success(),
            "tampered ref case `{tag}` MUST fail closed, stdout:\n{}",
            String::from_utf8_lossy(&out_case.stdout)
        );
        let stderr = String::from_utf8_lossy(&out_case.stderr);
        assert!(
            stderr.contains(expected_code),
            "case `{tag}` expected `{expected_code}`, got stderr:\n{stderr}"
        );
    }

    let _ = fs::remove_dir_all(&root_tmp);
}
