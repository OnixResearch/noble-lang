#![forbid(unsafe_code)]
//! End-to-End Tests for Idea #3: Two-Level Equality Discipline Guard
//! (`noble-tools::two_level_guard`, `noble two-level-guard`, and `noble dogfood-gate`).
//!
//! Verifies:
//! 1. Live Level-1 purity & Level-0 ABI binding audit across all 18 committed Dual-Spec Dossiers.
//! 2. Live cross-route Two-Level Separation (`¬StrictByteEq ∧ SpecObsEq`) lowering real `.nssa`
//!    kernels via canonical `StoreWorld` vs. `regalloc`.
//! 3. Fail-closed adversarial negative controls (`>= 10` controls across all 6 leak classes,
//!    missing Level-0 ABI binding, and cross-route observational mismatch), including live
//!    injection into a real committed v2 dossier (`keccak-sha3-fips202.v2.json`).
//! 4. Deterministic `report_blake3` digest stability across repeated runs.
//! 5. Live CLI `noble two-level-guard --json` + `noble dogfood-gate --json` integration.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_tools::self_dogfood_gate::DOGFOOD_GATE_SCHEMA_V1;
use noble_tools::two_level_guard::{
    audit_dossier_value_two_level, audit_level1_spec_purity, enforce_cross_route_obs_eq,
    run_two_level_guard_self_test, run_two_level_spec_guard,
    verify_two_level_separation_on_kernels, Level0LeakClass, E_TWO_LEVEL_ABI_UNBOUND,
    E_TWO_LEVEL_OBS_MISMATCH, E_TWO_LEVEL_SPEC_LEAK, TWO_LEVEL_GUARD_SCHEMA_V1,
    TWO_LEVEL_TRUST_ROLE,
};
use serde_json::{json, Value};

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn all_18_committed_dossiers_pass_level1_purity_and_level0_abi_binding() {
    let root = repo_root();
    let res = audit_level1_spec_purity(&root);
    assert!(res.ok, "committed dossier two-level audit failed: {res:#?}");
    assert_eq!(res.dossiers_audited, 18);
    assert_eq!(res.level1_leaks_found, 0);
    assert_eq!(res.abi_bindings_verified, 18);
    assert!(res.failures.is_empty());
    for d in &res.dossiers {
        assert!(d.level1_pure, "dossier `{}` leaked Level-0 tokens: {:?}", d.file, d.leaks);
        assert!(
            d.level0_abi_bound,
            "dossier `{}` missing Level-0 ABI binding: {:?}",
            d.file, d.abi_binding_error
        );
        assert_eq!(d.spec_id.len(), 64, "dossier `{}` spec_id must be 64-hex", d.file);
        assert!(d.error_code.is_none());
    }
}

#[test]
fn live_cross_route_lowering_proves_not_strict_byte_eq_and_spec_obs_eq() {
    let root = repo_root();
    let sep = verify_two_level_separation_on_kernels(&root);
    assert!(sep.ok, "two-level kernel separation failed: {sep:#?}");
    assert_eq!(sep.kernels_checked, 3);
    assert_eq!(sep.kernels_separated, 3);
    for k in &sep.kernels {
        assert!(
            k.strict_byte_distinct,
            "`{}` canonical vs regalloc bytes must be distinct",
            k.kernel_rel
        );
        assert!(
            k.strict_size_distinct,
            "`{}` canonical ({} B) vs regalloc ({} B) sizes must be distinct",
            k.kernel_rel, k.canonical_route_text_bytes, k.regalloc_route_text_bytes
        );
        assert_ne!(k.canonical_route_text_blake3, k.regalloc_route_text_blake3);
        assert!(k.spec_obs_eq, "`{}` must satisfy SpecObsEq", k.kernel_rel);
        assert!(k.obs_vectors_checked >= 2);
        assert!(k.two_level_separated);
    }
}

#[test]
fn adversarial_negative_controls_fail_closed_with_exact_error_codes() {
    // 1. Built-in self-test covers all >= 10 fail-closed controls.
    let st = run_two_level_guard_self_test();
    assert!(st.ok, "two-level self-test failed: {st:#?}");
    assert!(st.total_controls >= 10);
    assert_eq!(st.adversarial_controls_rejected, st.total_controls);
    for c in &st.controls {
        assert!(c.rejected_fail_closed, "control `{}` was not rejected", c.name);
        assert_eq!(c.actual_code, Some(c.expected_code));
        assert_eq!(c.actual_leak_class, c.expected_leak_class);
    }

    // 2. Direct injection into a REAL committed v2 dossier (keccak-sha3-fips202.v2.json).
    let root = repo_root();
    let keccak_path = root.join("tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json");
    let raw = fs::read_to_string(&keccak_path).expect("read keccak dossier");
    let base_doc: Value = serde_json::from_str(&raw).expect("parse keccak dossier");

    let clean = audit_dossier_value_two_level("keccak-sha3-fips202.v2.json", &base_doc)
        .expect("unmodified keccak dossier must pass");
    assert!(clean.level1_pure);
    assert!(clean.level0_abi_bound);

    let injected_tokens: &[(&str, Level0LeakClass)] = &[
        ("rax", Level0LeakClass::RegisterName),
        ("vmovdqu", Level0LeakClass::TargetMnemonic),
        ("sysv_amd64", Level0LeakClass::CallingConvention),
        ("0x401000", Level0LeakClass::RawAddressOrVaddr),
        ("x86_64+avx512f", Level0LeakClass::TargetIsaFeature),
        ("max_stack_bytes", Level0LeakClass::CallingConvention),
        ("NPKG", Level0LeakClass::BinaryContainerHeader),
        ("wrpkru", Level0LeakClass::TargetMnemonic),
    ];

    for &(tok, expected_class) in injected_tokens {
        let mut mutated = base_doc.clone();
        let scj_str = mutated["spec_canonical_json"]
            .as_str()
            .expect("spec_canonical_json string");
        let mut scj_val: Value = serde_json::from_str(scj_str).expect("parse spec_canonical_json");
        scj_val
            .as_object_mut()
            .expect("spec object")
            .insert("injected_clause".to_string(), json!(format!("requires {tok} binding")));
        mutated["spec_canonical_json"] = Value::String(scj_val.to_string());

        let err = audit_dossier_value_two_level("keccak-injected.json", &mutated)
            .expect_err("injected Level-0 token must fail closed");
        assert_eq!(err.code, E_TWO_LEVEL_SPEC_LEAK);
        assert!(
            err.message.contains(expected_class.as_str()),
            "error `{}` should report expected leak class `{}` for token `{tok}`",
            err.message,
            expected_class.as_str()
        );
    }

    // 3. Removing Level-0 `abi_canonical_json` from real dossier fails with E_TWO_LEVEL_ABI_UNBOUND.
    let mut no_abi = base_doc.clone();
    no_abi
        .as_object_mut()
        .expect("root object")
        .remove("abi_canonical_json");
    let abi_err = audit_dossier_value_two_level("keccak-no-abi.json", &no_abi)
        .expect_err("missing abi_canonical_json must fail closed");
    assert_eq!(abi_err.code, E_TWO_LEVEL_ABI_UNBOUND);

    // 4. Removing `dossier.identity.abi_ids` also fails with E_TWO_LEVEL_ABI_UNBOUND.
    let mut empty_abi_ids = base_doc;
    empty_abi_ids["dossier"]["identity"]["abi_ids"] = json!([]);
    let abi_ids_err = audit_dossier_value_two_level("keccak-empty-abi-ids.json", &empty_abi_ids)
        .expect_err("empty abi_ids must fail closed");
    assert_eq!(abi_ids_err.code, E_TWO_LEVEL_ABI_UNBOUND);

    // 5. Cross-route observational mismatch fails with E_TWO_LEVEL_OBS_MISMATCH.
    let obs_err = enforce_cross_route_obs_eq("test_kernel", "v0", 0, &[0xaa], 1, &[0xaa])
        .expect_err("return-code divergence must fail closed");
    assert_eq!(obs_err.code, E_TWO_LEVEL_OBS_MISMATCH);
}

#[test]
fn report_blake3_is_deterministic_and_cli_two_level_guard_and_dogfood_gate_pass() {
    let root = repo_root();

    // Deterministic report_blake3 across two independent invocations.
    let r1 = run_two_level_spec_guard(&root);
    let r2 = run_two_level_spec_guard(&root);
    assert!(r1.ok);
    assert!(r2.ok);
    assert_eq!(r1.report_blake3, r2.report_blake3);
    assert_eq!(r1.report_blake3.len(), 64);

    // CLI: `noble two-level-guard --repo-root <ROOT> --json`
    let cli_json = Command::new(noble_bin())
        .args(["two-level-guard", "--repo-root"])
        .arg(&root)
        .arg("--json")
        .output()
        .expect("run noble two-level-guard --json");
    assert!(
        cli_json.status.success(),
        "noble two-level-guard --json failed: stdout={} stderr={}",
        String::from_utf8_lossy(&cli_json.stdout),
        String::from_utf8_lossy(&cli_json.stderr)
    );
    let doc: Value = serde_json::from_slice(&cli_json.stdout).expect("parse two-level-guard json");
    assert_eq!(doc["schema"].as_str(), Some(TWO_LEVEL_GUARD_SCHEMA_V1));
    assert_eq!(doc["ok"].as_bool(), Some(true));
    assert_eq!(doc["trust_role"].as_str(), Some(TWO_LEVEL_TRUST_ROLE));
    assert_eq!(doc["execution_admitted"].as_bool(), Some(false));
    assert_eq!(doc["dossiers_audited"].as_u64(), Some(18));
    assert_eq!(doc["level1_leaks_found"].as_u64(), Some(0));
    assert_eq!(doc["abi_bindings_verified"].as_u64(), Some(18));
    assert_eq!(doc["cross_route_separation_verified"].as_bool(), Some(true));
    assert_eq!(doc["kernels_separated"].as_u64(), Some(3));
    assert!(doc["adversarial_controls_rejected"].as_u64().unwrap_or(0) >= 10);
    assert_eq!(doc["report_blake3"].as_str(), Some(r1.report_blake3.as_str()));

    // CLI text mode: `noble two-level-guard --repo-root <ROOT>`
    let cli_text = Command::new(noble_bin())
        .args(["two-level-guard", "--repo-root"])
        .arg(&root)
        .output()
        .expect("run noble two-level-guard text");
    assert!(cli_text.status.success());
    let text_out = String::from_utf8_lossy(&cli_text.stdout);
    assert!(text_out.contains("NOBLE TWO-LEVEL-GUARD PASS"));
    assert!(text_out.contains("dossiers=18"));
    assert!(text_out.contains("leaks=0"));

    // CLI: `noble dogfood-gate --repo-root <ROOT> --json` surfaces `two_level` stage counts.
    let cli_dogfood = Command::new(noble_bin())
        .args(["dogfood-gate", "--repo-root"])
        .arg(&root)
        .arg("--json")
        .output()
        .expect("run noble dogfood-gate --json");
    assert!(
        cli_dogfood.status.success(),
        "noble dogfood-gate failed: stderr={}",
        String::from_utf8_lossy(&cli_dogfood.stderr)
    );
    let dog_doc: Value = serde_json::from_slice(&cli_dogfood.stdout).expect("parse dogfood json");
    assert_eq!(dog_doc["schema"].as_str(), Some(DOGFOOD_GATE_SCHEMA_V1));
    assert_eq!(dog_doc["ok"].as_bool(), Some(true));
    assert_eq!(dog_doc["two_level"]["ok"].as_bool(), Some(true));
    assert_eq!(dog_doc["two_level"]["dossiers_audited"].as_u64(), Some(18));
    assert_eq!(dog_doc["two_level"]["level1_leaks_found"].as_u64(), Some(0));
    assert_eq!(
        dog_doc["two_level"]["cross_route_separation_verified"].as_bool(),
        Some(true)
    );
    assert!(
        dog_doc["two_level"]["adversarial_controls_rejected"]
            .as_u64()
            .unwrap_or(0)
            >= 10
    );
}
