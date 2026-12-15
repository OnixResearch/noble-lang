#![forbid(unsafe_code)]

use std::str::FromStr;

use noble_store_core::mantle_compat::{
    mantle_castore_root_name, mantle_output_root_name, parse_mantle_castore_root_name,
    parse_mantle_output_root_name, validate_mantle_store_identity, validate_single_atomic_batch,
    MantleBackendCapabilityProfile, MantleError, MantleIdentityValidationDecision,
    MantleRootChange, MantleStoreBackend, MantleStoreIdentityRecord,
    MANTLE_CASITA_MAX_ROOT_CHANGES, MANTLE_CASTORE_ROOT_PREFIX, MANTLE_MAX_TRUST_FILE_BYTES,
    MANTLE_MAX_TRUST_KEYS, MANTLE_OUTPUT_ROOT_PREFIX, MANTLE_RETENTION_INTERESTS_DIR,
    MANTLE_STORE_IDENTITY_FILE_NAME, MANTLE_STORE_STATE_SCHEMA_V1, MANTLE_STORE_STATE_SCHEMA_V2,
    MANTLE_TRUST_FILE_NAME,
};
use serde::Deserialize;

const CONTRACT_PIN_JSON: &str = include_str!("../../../pins/mantle-store-contract.json");

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MantleStoreContractPin {
    schema: String,
    upstream_repo: String,
    upstream_crate: String,
    upstream_commit: String,
    constants: PinConstants,
    profiles: PinProfiles,
    error_prefixes: PinErrorPrefixes,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PinConstants {
    store_state_schema: String,
    store_backend_state_schema: String,
    store_identity_file_name: String,
    casita_trust_file_name: String,
    max_trust_file_bytes: usize,
    max_layer_trust_keys: usize,
    casita_max_root_changes: usize,
    output_root_prefix: String,
    castore_root_prefix: String,
    retention_interests_dir: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PinProfiles {
    snix: PinCapabilityProfile,
    casita: PinCapabilityProfile,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PinCapabilityProfile {
    core: Vec<String>,
    overlay_composition: bool,
    atomic_batch_import: bool,
    rust_unit_cache: bool,
    unsigned_admission: bool,
    max_root_changes: Option<usize>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PinErrorPrefixes {
    store_backend_unknown: String,
    store_backend_mismatch: String,
    store_identity_mismatch: String,
    casita_trust_policy_missing: String,
    casita_trust_policy_invalid: String,
    casita_signer_untrusted: String,
    casita_root_conflict: String,
    casita_envelope_invalid: String,
    casita_batch_limit: String,
}

fn load_pin() -> MantleStoreContractPin {
    serde_json::from_str(CONTRACT_PIN_JSON)
        .expect("pins/mantle-store-contract.json must parse strictly with zero unknown fields")
}

fn assert_profile_parity(
    actual: MantleBackendCapabilityProfile,
    expected: &PinCapabilityProfile,
    label: &str,
) {
    let MantleBackendCapabilityProfile {
        overlay_composition,
        atomic_batch_import,
        rust_unit_cache,
        unsigned_admission,
        max_root_changes,
    } = actual;
    assert_eq!(
        overlay_composition, expected.overlay_composition,
        "{label}.overlay_composition mismatch"
    );
    assert_eq!(
        atomic_batch_import, expected.atomic_batch_import,
        "{label}.atomic_batch_import mismatch"
    );
    assert_eq!(
        rust_unit_cache, expected.rust_unit_cache,
        "{label}.rust_unit_cache mismatch"
    );
    assert_eq!(
        unsigned_admission, expected.unsigned_admission,
        "{label}.unsigned_admission mismatch"
    );
    assert_eq!(
        max_root_changes, expected.max_root_changes,
        "{label}.max_root_changes mismatch"
    );
}

#[test]
fn pin_metadata_and_constants_match_mantle_compat() {
    let pin = load_pin();

    assert_eq!(pin.schema, "noble-mantle-store-contract-pin/v1");
    assert_eq!(pin.upstream_repo, "OnixResearch/mantle");
    assert_eq!(pin.upstream_crate, "crates/mantle-store-contract");
    assert_eq!(
        pin.upstream_commit.len(),
        40,
        "upstream_commit must be a full 40-char git SHA"
    );
    assert!(
        pin.upstream_commit
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "upstream_commit must be lowercase hex: {}",
        pin.upstream_commit
    );

    assert_eq!(MANTLE_STORE_STATE_SCHEMA_V1, pin.constants.store_state_schema);
    assert_eq!(
        MANTLE_STORE_STATE_SCHEMA_V2,
        pin.constants.store_backend_state_schema
    );
    assert_eq!(
        MANTLE_STORE_IDENTITY_FILE_NAME,
        pin.constants.store_identity_file_name
    );
    assert_eq!(MANTLE_TRUST_FILE_NAME, pin.constants.casita_trust_file_name);
    assert_eq!(
        MANTLE_MAX_TRUST_FILE_BYTES,
        pin.constants.max_trust_file_bytes
    );
    assert_eq!(MANTLE_MAX_TRUST_KEYS, pin.constants.max_layer_trust_keys);
    assert_eq!(
        MANTLE_CASITA_MAX_ROOT_CHANGES,
        pin.constants.casita_max_root_changes
    );
    assert_eq!(MANTLE_OUTPUT_ROOT_PREFIX, pin.constants.output_root_prefix);
    assert_eq!(
        MANTLE_CASTORE_ROOT_PREFIX,
        pin.constants.castore_root_prefix
    );
    assert_eq!(
        MANTLE_RETENTION_INTERESTS_DIR,
        pin.constants.retention_interests_dir
    );
}

#[test]
fn backend_capability_profiles_and_parsing_match_pin() {
    let pin = load_pin();

    assert_profile_parity(MantleStoreBackend::Snix.profile(), &pin.profiles.snix, "snix");
    assert_profile_parity(
        MantleStoreBackend::Casita.profile(),
        &pin.profiles.casita,
        "casita",
    );

    assert!(
        pin.profiles
            .snix
            .core
            .iter()
            .any(|cap| cap == "store-repair-final-nar")
    );
    assert!(
        !pin.profiles
            .casita
            .core
            .iter()
            .any(|cap| cap == "store-repair-final-nar")
    );
    assert_eq!(pin.profiles.casita.core.len(), 11);
    assert_eq!(pin.profiles.snix.core.len(), 12);

    assert_eq!(MantleStoreBackend::from_str("snix"), Ok(MantleStoreBackend::Snix));
    assert_eq!(
        MantleStoreBackend::from_str("casita"),
        Ok(MantleStoreBackend::Casita)
    );
    assert_eq!(MantleStoreBackend::Snix.as_str(), "snix");
    assert_eq!(MantleStoreBackend::Casita.as_str(), "casita");

    let overlay_err = MantleStoreBackend::Casita
        .require_overlay_composition()
        .expect_err("casita must reject overlay composition");
    assert_eq!(
        overlay_err.to_string(),
        "casita-overlay-unsupported: backend cannot compose base stores"
    );
}

#[test]
fn store_identity_record_wire_json_matches_mantle_contract() {
    let pin = load_pin();

    let v1 = MantleStoreIdentityRecord {
        schema: pin.constants.store_state_schema.clone(),
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-noble-trust-v1".to_string(),
        backend: None,
    };
    let v1_bytes = v1.to_json_bytes().expect("serialize v1 identity record");
    let v1_text = std::str::from_utf8(&v1_bytes).expect("valid utf-8");
    assert!(
        !v1_text.contains("\"backend\""),
        "v1 identity wire JSON must omit backend when None: {v1_text}"
    );
    let v1_roundtrip =
        MantleStoreIdentityRecord::from_json_bytes(&v1_bytes).expect("parse v1 record");
    assert_eq!(v1_roundtrip, v1);
    assert_eq!(
        validate_mantle_store_identity(
            Some(&v1_roundtrip),
            MantleStoreBackend::Snix,
            "/nix/store",
            "mantle-noble-trust-v1",
        ),
        Ok(MantleIdentityValidationDecision::ReuseExisting)
    );

    let v2 = MantleStoreIdentityRecord::new_v2(
        MantleStoreBackend::Casita,
        "/nix/store",
        "mantle-noble-trust-v1",
    )
    .expect("construct v2 identity record");
    assert_eq!(v2.schema, pin.constants.store_backend_state_schema);
    assert_eq!(v2.backend.as_deref(), Some("casita"));
    let v2_bytes = v2.to_json_bytes().expect("serialize v2 identity record");
    let v2_roundtrip =
        MantleStoreIdentityRecord::from_json_bytes(&v2_bytes).expect("parse v2 record");
    assert_eq!(v2_roundtrip, v2);
    assert_eq!(
        validate_mantle_store_identity(
            Some(&v2_roundtrip),
            MantleStoreBackend::Casita,
            "/nix/store",
            "mantle-noble-trust-v1",
        ),
        Ok(MantleIdentityValidationDecision::ReuseExisting)
    );

    let unknown_field = br#"{"schema":"mantle-store-state-v2","logical_prefix":"/nix/store","trust_policy_id":"p","backend":"casita","unexpected":1}"#;
    let err = MantleStoreIdentityRecord::from_json_bytes(unknown_field)
        .expect_err("unknown fields must be rejected");
    assert!(
        err.to_string()
            .starts_with(&format!("{}: ", pin.error_prefixes.store_identity_mismatch)),
        "unexpected error: {err}"
    );
}

#[test]
fn root_prefixes_and_fail_closed_error_prefixes_match_pin() {
    let pin = load_pin();

    let digest20 = [0xab_u8; 20];
    let output_root = mantle_output_root_name(&digest20);
    assert!(output_root.starts_with(&pin.constants.output_root_prefix));
    assert_eq!(output_root.len(), pin.constants.output_root_prefix.len() + 40);
    assert_eq!(parse_mantle_output_root_name(&output_root), Ok(digest20));

    let (castore_root, castore_digest) = mantle_castore_root_name(b"parity-node");
    assert!(castore_root.starts_with(&pin.constants.castore_root_prefix));
    assert_eq!(
        castore_root.len(),
        pin.constants.castore_root_prefix.len() + 64
    );
    assert_eq!(parse_mantle_castore_root_name(&castore_root), Ok(castore_digest));

    let cases: &[(&str, MantleError)] = &[
        (
            &pin.error_prefixes.store_backend_unknown,
            MantleError::StoreBackendUnknown("unknown".to_string()),
        ),
        (
            &pin.error_prefixes.store_backend_mismatch,
            MantleError::StoreBackendMismatch {
                requested: MantleStoreBackend::Casita,
                declared: "snix".to_string(),
            },
        ),
        (
            &pin.error_prefixes.store_backend_mismatch,
            MantleError::StoreBackendMismatchDetail("missing backend".to_string()),
        ),
        (
            &pin.error_prefixes.store_identity_mismatch,
            MantleError::StoreIdentityMismatch("prefix mismatch".to_string()),
        ),
        (
            &pin.error_prefixes.casita_trust_policy_missing,
            MantleError::CasitaTrustPolicyMissing("missing".to_string()),
        ),
        (
            &pin.error_prefixes.casita_trust_policy_invalid,
            MantleError::CasitaTrustPolicyInvalid("empty".to_string()),
        ),
        (
            &pin.error_prefixes.casita_signer_untrusted,
            MantleError::CasitaSignerUntrusted("untrusted".to_string()),
        ),
        (
            &pin.error_prefixes.casita_root_conflict,
            MantleError::CasitaRootConflict("conflict".to_string()),
        ),
        (
            &pin.error_prefixes.casita_envelope_invalid,
            MantleError::CasitaEnvelopeInvalid("malformed".to_string()),
        ),
        (
            &pin.error_prefixes.casita_batch_limit,
            MantleError::CasitaBatchLimit {
                count: pin.constants.casita_max_root_changes + 1,
                max: pin.constants.casita_max_root_changes,
            },
        ),
    ];

    for (expected_prefix, err) in cases {
        let rendered = err.to_string();
        let prefix_with_colon = format!("{expected_prefix}: ");
        assert!(
            rendered.starts_with(&prefix_with_colon),
            "expected Display `{rendered}` to start with `{prefix_with_colon}`"
        );
    }

    let unknown_backend_err = MantleStoreBackend::parse_str("invalid-backend")
        .expect_err("unknown backend must fail closed");
    assert!(unknown_backend_err
        .to_string()
        .starts_with(&format!("{}: ", pin.error_prefixes.store_backend_unknown)));

    let oversized_batch: Vec<MantleRootChange> = (0..=pin.constants.casita_max_root_changes)
        .map(|i| {
            let mut d = [0u8; 20];
            d[0..8].copy_from_slice(&(i as u64).to_le_bytes());
            let target = noble_store_core::core::Blake3Hex32::of_bytes(&d);
            MantleRootChange {
                root_name: mantle_output_root_name(&d),
                target_digest: target,
            }
        })
        .collect();
    let batch_err = validate_single_atomic_batch(MantleStoreBackend::Casita, &oversized_batch)
        .expect_err("batch > casita_max_root_changes must fail closed");
    assert!(batch_err
        .to_string()
        .starts_with(&format!("{}: ", pin.error_prefixes.casita_batch_limit)));
}
