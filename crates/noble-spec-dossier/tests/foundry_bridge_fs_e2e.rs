//! Filesystem & symlink I/O integration tests for `noble-spec-dossier::foundry_bridge`.
//! Pure admission invariants are Verus-proved in
//! `crates/noble-verified-cores/src/dossier_core.rs::check_dossier_admission_gate`.

use noble_spec_dossier::foundry_bridge::{
    load_all_canonical_frozen_foundry_specs, load_frozen_foundry_spec_file,
    verify_frozen_foundry_spec_str, FoundryBridgeErrorKind, CANONICAL_STANDARDS_COUNT,
    CANONICAL_STANDARDS_DIR_REL, E_FOUNDRY_DOSSIER_TAMPERED, E_FOUNDRY_DOSSIER_UNFROZEN,
    E_FOUNDRY_IO_REJECTED, E_FOUNDRY_STANDARD_MISMATCH, REQUIRED_MUTATION_KILL_RATE_BPS,
};
use noble_spec_dossier::standards::{
    StandardCategory, StandardSpecId, STANDARDS_SPEC_LIB_REL_PATH,
};
use noble_spec_dossier::foundry_bridge::E_SPEC_MUTANT_SURVIVED;
use serde_json::Value;
use std::fs;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .canonicalize()
        .expect("canonical repo root")
}

#[test]
fn loads_and_verifies_all_11_canonical_rfc_fips_sp800_standards_dossiers() {
    let root = repo_root();
    assert!(
        fs::metadata(root.join(CANONICAL_STANDARDS_DIR_REL))
            .expect("canonical standards dir on disk")
            .is_dir()
    );
    let registry =
        load_all_canonical_frozen_foundry_specs(&root).expect("all 11 canonical standards verify");

    assert_eq!(registry.len(), CANONICAL_STANDARDS_COUNT);
    assert_eq!(registry.standards_lib_module(), STANDARDS_SPEC_LIB_REL_PATH);

    let mut crypto_count = 0usize;
    let mut parser_count = 0usize;

    for &std_id in StandardSpecId::ALL {
        let rec = registry
            .get(std_id)
            .expect("every StandardSpecId must be present in registry");
        assert_eq!(rec.standard_id(), std_id);
        assert_eq!(rec.lean_module(), STANDARDS_SPEC_LIB_REL_PATH);
        assert_eq!(rec.lean_theorem_name(), std_id.canonical_theorem_name());
        assert_eq!(rec.mutation_kill_rate_bps(), REQUIRED_MUTATION_KILL_RATE_BPS);
        assert_eq!(rec.survived_count(), 0);
        assert!(rec.total_mutants() > 0);
        assert_eq!(rec.killed_count(), rec.total_mutants());
        assert_eq!(rec.standards_lib_blake3(), registry.standards_lib_blake3());
        assert!(rec.max_stack_bytes() > 0);
        assert_ne!(rec.spec_id_bytes(), [0u8; 32]);
        assert_ne!(rec.contract_id_bytes(), [0u8; 32]);
        assert_ne!(rec.abi_id_bytes(), [0u8; 32]);
        assert_eq!(
            registry.find_by_spec_id(rec.spec_id().as_str()),
            Some(rec)
        );
        match rec.category() {
            StandardCategory::Crypto => crypto_count += 1,
            StandardCategory::Parser => parser_count += 1,
        }
    }

    assert_eq!(crypto_count, 6);
    assert_eq!(parser_count, 5);

    let registry2 =
        load_all_canonical_frozen_foundry_specs(&root).expect("second load deterministic");
    assert_eq!(registry.registry_blake3(), registry2.registry_blake3());
}

#[test]
fn fails_closed_on_mutant_survival_missing_theorem_pin_tamper_unfrozen_and_mismatch() {
    let root = repo_root();
    let blake3_path = root
        .join(CANONICAL_STANDARDS_DIR_REL)
        .join(StandardSpecId::Blake3.default_dossier_filename());
    let raw_valid = fs::read_to_string(&blake3_path).expect("read blake3 standard dossier");

    let ok = verify_frozen_foundry_spec_str(&raw_valid, &root, Some(StandardSpecId::Blake3))
        .expect("valid blake3 standard must verify");
    assert_eq!(ok.mutation_kill_rate_bps(), 10_000);

    let mut v_mutant: Value = serde_json::from_str(&raw_valid).expect("parse");
    v_mutant["dossier"]["mutation_kill_summary"]["survived_count"] = Value::from(1);
    v_mutant["dossier"]["mutation_kill_summary"]["killed_count"] = Value::from(2);
    v_mutant["dossier"]["mutation_kill_summary"]["results"][0]["killed"] = Value::from(false);
    let err_mut = verify_frozen_foundry_spec_str(
        &serde_json::to_string(&v_mutant).expect("ser"),
        &root,
        Some(StandardSpecId::Blake3),
    )
    .expect_err("mutant survival must fail closed");
    assert_eq!(err_mut.kind, FoundryBridgeErrorKind::MutantSurvived);
    assert_eq!(err_mut.code, E_SPEC_MUTANT_SURVIVED);

    let mut v_nopin: Value = serde_json::from_str(&raw_valid).expect("parse");
    v_nopin["dossier"]
        .as_object_mut()
        .expect("dossier obj")
        .remove("standard_spec_binding");
    let err_nopin = verify_frozen_foundry_spec_str(
        &serde_json::to_string(&v_nopin).expect("ser"),
        &root,
        Some(StandardSpecId::Blake3),
    )
    .expect_err("missing standard_spec_binding must fail closed");
    assert!(
        matches!(
            err_nopin.kind,
            FoundryBridgeErrorKind::TheoremPinInvalid | FoundryBridgeErrorKind::DossierTampered
        ),
        "unexpected error: {err_nopin}"
    );

    let mut v_badthm: Value = serde_json::from_str(&raw_valid).expect("parse");
    v_badthm["dossier"]["standard_spec_binding"]["standard_spec_theorem_blake3"] = Value::String(
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_string(),
    );
    let err_badthm = verify_frozen_foundry_spec_str(
        &serde_json::to_string(&v_badthm).expect("ser"),
        &root,
        Some(StandardSpecId::Blake3),
    )
    .expect_err("tampered theorem digest must fail closed");
    assert!(
        matches!(
            err_badthm.kind,
            FoundryBridgeErrorKind::TheoremPinInvalid | FoundryBridgeErrorKind::DossierTampered
        ),
        "unexpected error: {err_badthm}"
    );

    let mut v_tampered: Value = serde_json::from_str(&raw_valid).expect("parse");
    v_tampered["dossier"]["title"] = Value::String("Tampered Title".to_string());
    let err_tampered = verify_frozen_foundry_spec_str(
        &serde_json::to_string(&v_tampered).expect("ser"),
        &root,
        Some(StandardSpecId::Blake3),
    )
    .expect_err("tampered dossier must fail closed");
    assert_eq!(err_tampered.kind, FoundryBridgeErrorKind::DossierTampered);
    assert_eq!(err_tampered.code, E_FOUNDRY_DOSSIER_TAMPERED);

    let mut v_unfrozen: Value = serde_json::from_str(&raw_valid).expect("parse");
    v_unfrozen["dossier"]["frozen"] = Value::Bool(false);
    let err_unfrozen = verify_frozen_foundry_spec_str(
        &serde_json::to_string(&v_unfrozen).expect("ser"),
        &root,
        Some(StandardSpecId::Blake3),
    )
    .expect_err("unfrozen dossier must fail closed");
    assert_eq!(err_unfrozen.kind, FoundryBridgeErrorKind::DossierUnfrozen);
    assert_eq!(err_unfrozen.code, E_FOUNDRY_DOSSIER_UNFROZEN);

    let err_mismatch = verify_frozen_foundry_spec_str(
        &raw_valid,
        &root,
        Some(StandardSpecId::Rfc3629Utf8),
    )
    .expect_err("standard mismatch must fail closed");
    assert_eq!(err_mismatch.kind, FoundryBridgeErrorKind::StandardMismatch);
    assert_eq!(err_mismatch.code, E_FOUNDRY_STANDARD_MISMATCH);
}

#[cfg(unix)]
#[test]
fn fails_closed_on_symlink_dossier_input() {
    let root = repo_root();
    let blake3_path = root
        .join(CANONICAL_STANDARDS_DIR_REL)
        .join(StandardSpecId::Blake3.default_dossier_filename());
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-foundry-bridge-symlink-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("mkdir");
    let link_path = tmp_dir.join("blake3-link.standard.json");
    std::os::unix::fs::symlink(&blake3_path, &link_path).expect("symlink");

    let err = load_frozen_foundry_spec_file(&link_path, &root, Some(StandardSpecId::Blake3))
        .expect_err("symlink dossier must be rejected fail-closed");
    assert_eq!(err.kind, FoundryBridgeErrorKind::IoRejected);
    assert_eq!(err.code, E_FOUNDRY_IO_REJECTED);

    let _ = fs::remove_dir_all(&tmp_dir);
}
