#![forbid(unsafe_code)]
//! Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`noble-witness-check`).
//!
//! Executes `tests/npkg-conformance-v1/conformance_vectors.json` against hosted
//! `noble_witness_check::npkg::{parse_pinned_spec_manifest_json, verify_npkg_bytes_with_policy}`.
//! Verifies all applicable vectors AND explicitly checks every documented cross-verifier
//! divergence (`D1_SYMBOL_RECEIPTS_BLAKE3_SEMANTICS`, `D2_WITNESS_CHECK_V1_ONLY_NO_NFAT`)
//! so all 27 vectors in the canonical suite are exercised deterministically.

use std::fs;
use std::path::{Path, PathBuf};

use noble_witness_check::npkg::{
    parse_pinned_spec_manifest_json, verify_npkg_bytes_with_policy, NpkgAuthPolicy,
    NpkgReplayPolicy, NpkgVerifyPolicyRequest, NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
    NPKG_STATIC_UNREPLAYED_STATUS,
};
use noble_witness_check::{WitnessCheckError, NPKG_HEADER_HASH_COVERED};

const VERIFIER_ID: &str = "noble-witness-check";
const EXPECTED_SCHEMA: &str = "noble-npkg-conformance-vectors/v1";

fn decode_hex_bytes(raw: &str) -> Vec<u8> {
    assert!(raw.len().is_multiple_of(2), "hex string must have even length");
    let mut out = Vec::with_capacity(raw.len() / 2);
    for idx in (0..raw.len()).step_by(2) {
        let byte = u8::from_str_radix(&raw[idx..idx + 2], 16).expect("valid hex byte");
        out.push(byte);
    }
    out
}

fn apply_mutation(mut data: Vec<u8>, mutation: &serde_json::Value, id: &str) -> Vec<u8> {
    if mutation.is_null() {
        return data;
    }
    let kind = mutation["kind"].as_str().expect("mutation.kind");
    match kind {
        "xor_byte" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let mask = u8::try_from(mutation["mask"].as_u64().expect("mask")).expect("u8");
            data[off] ^= mask;
            data
        }
        "xor_byte_rehash_outer_payload" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let mask = u8::try_from(mutation["mask"].as_u64().expect("mask")).expect("u8");
            data[off] ^= mask;
            let pay_off = usize::try_from(u64::from_le_bytes(
                data[176..184].try_into().expect("pay_off"),
            ))
            .expect("usize");
            let pay_len = usize::try_from(u64::from_le_bytes(
                data[184..192].try_into().expect("pay_len"),
            ))
            .expect("usize");
            let pay_b3 = *blake3::hash(&data[pay_off..pay_off + pay_len]).as_bytes();
            data[112..144].copy_from_slice(&pay_b3);
            data[320..352].copy_from_slice(&pay_b3);
            let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
            data[480..512].copy_from_slice(&hdr_b3);
            data
        }
        "truncate" => {
            let new_len = usize::try_from(mutation["len"].as_u64().expect("len")).expect("usize");
            data.truncate(new_len);
            data
        }
        "append_hex" => {
            let extra = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data.extend_from_slice(&extra);
            data
        }
        "overwrite_hex" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let patch = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data[off..off + patch.len()].copy_from_slice(&patch);
            data
        }
        other => panic!("{id}: unsupported mutation kind `{other}`"),
    }
}

fn error_code_matches_class(code: &str, class: &str) -> bool {
    match class {
        "section_hash_mismatch" => code == "E_NPKG_SECTION_HASH_MISMATCH",
        "header_hash_mismatch" => code == "E_NPKG_HEADER_HASH_MISMATCH",
        "v1_manifest_rejected" => code == "E_NPKG_PINNED_SPEC_V1_REJECTED",
        "symbol_bijection_mismatch" => code == "E_NPKG_PINNED_SPEC_MISSING",
        "pin_offset_mismatch" => code == "E_NPKG_PINNED_ARTIFACT_MISMATCH",
        "pin_artifact_mismatch" => code == "E_NPKG_PINNED_ARTIFACT_MISMATCH",
        "pin_spec_id_mismatch" => code == "E_NPKG_PINNED_SPEC_MISMATCH",
        "unpinned_symbol_lookup" => code == "E_NPKG_UNPINNED_SYMBOL",
        "witness_missing" => code == "E_NPKG_PINNED_SPEC_MISSING",
        "witness_hash_mismatch" => code == "E_NPKG_PINNED_SPEC_MISMATCH",
        "duplicate_json_key" => code == "E_WITNESS_DUPLICATE_JSON_KEY",
        "too_short" => code == "E_NPKG_TOO_SHORT",
        "length_mismatch" => code == "E_NPKG_LENGTH_MISMATCH",
        "bad_magic" => code == "E_NPKG_BAD_MAGIC",
        "padding_tamper" => code == "E_NPKG_NONZERO_PADDING",
        other => panic!("unexpected noble-witness-check error class `{other}`"),
    }
}

fn verify_one(
    npkg_bytes: &[u8],
    manifest_json: &str,
    post_auth_lookup_symbol: Option<&str>,
) -> Result<(), WitnessCheckError> {
    let policy = parse_pinned_spec_manifest_json(manifest_json)?;
    let witness = verify_npkg_bytes_with_policy(&NpkgVerifyPolicyRequest {
        npkg_bytes,
        auth: NpkgAuthPolicy::PinnedSpecZeroKey(&policy),
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })?;

    // Honest Vault #37 / SCOPE_CARD invariants on every accepted keyless package:
    assert_eq!(witness.status(), NPKG_STATIC_UNREPLAYED_STATUS);
    assert_eq!(witness.auth_mode(), NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY);
    assert!(witness.authenticated());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.live_replayed());
    assert!(!witness.independent_kernel_verified());
    assert_eq!(witness.unverified_text_bytes(), 0);
    assert!(witness.wx_clean());

    if let Some(lookup_sym) = post_auth_lookup_symbol {
        if !witness.symbols().iter().any(|s| s.name() == lookup_sym) {
            return Err(WitnessCheckError::new(
                "E_NPKG_UNPINNED_SYMBOL",
                format!("symbol `{lookup_sym}` is not in verified symbol set"),
            ));
        }
    }
    Ok(())
}

fn suite_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("npkg-conformance-v1")
}

#[test]
fn canonical_npkg_conformance_v1_witness_check() {
    let root = suite_root();
    let raw = fs::read_to_string(root.join("conformance_vectors.json"))
        .expect("read conformance_vectors.json");
    let doc: serde_json::Value = serde_json::from_str(&raw).expect("parse conformance_vectors.json");
    assert_eq!(doc["schema"].as_str(), Some(EXPECTED_SCHEMA));

    let vectors = doc["vectors"].as_array().expect("vectors array");
    assert!(vectors.len() >= 20, "must have >= 20 conformance vectors");

    let mut applicable_ran = 0usize;
    let mut divergence_checked = 0usize;

    for v in vectors {
        let id = v["id"].as_str().expect("id");
        let applicable = v["applicable_verifiers"]
            .as_array()
            .expect("applicable_verifiers")
            .iter()
            .any(|item| item.as_str() == Some(VERIFIER_ID));
        let div = v["verifier_divergences"].get(VERIFIER_ID);

        assert!(
            applicable || div.is_some(),
            "{id}: every vector must be either applicable to {VERIFIER_ID} or explicitly accounted in verifier_divergences"
        );

        let npkg_rel = v["npkg_file"].as_str().expect("npkg_file");
        let manifest_rel = v["manifest_file"].as_str().expect("manifest_file");
        let base_bytes = fs::read(root.join(npkg_rel)).expect("read npkg fixture");
        let npkg_bytes = apply_mutation(base_bytes, &v["mutation"], id);
        let manifest_json = fs::read_to_string(root.join(manifest_rel)).expect("read manifest");
        let lookup_sym = v["post_auth_lookup_symbol"].as_str();

        let outcome = verify_one(&npkg_bytes, &manifest_json, lookup_sym);

        if applicable {
            applicable_ran = applicable_ran.saturating_add(1);
            let expected_accept = v["expected_accept"].as_bool().expect("expected_accept");
            if expected_accept {
                outcome.unwrap_or_else(|e| {
                    panic!("{id}: noble-witness-check unexpectedly rejected valid vector: {e}")
                });
            } else {
                let err = outcome.expect_err(&format!(
                    "{id}: noble-witness-check MUST reject adversarial vector"
                ));
                let want_class = v["expected_error_class"]
                    .as_str()
                    .expect("expected_error_class");
                assert!(
                    error_code_matches_class(err.code, want_class),
                    "{id}: got error `{}` ({}), expected class `{want_class}`",
                    err.code,
                    err.message
                );
            }
        } else if let Some(div_obj) = div {
            divergence_checked = divergence_checked.saturating_add(1);
            let obs_accept = div_obj["observed_accept"].as_bool().expect("observed_accept");
            assert!(!obs_accept, "{id}: expected divergent rejection for {VERIFIER_ID}");
            let err = outcome.expect_err(&format!(
                "{id}: expected documented divergence rejection on {VERIFIER_ID}"
            ));
            let obs_class = div_obj["observed_error_class"]
                .as_str()
                .expect("observed_error_class");
            assert!(
                error_code_matches_class(err.code, obs_class),
                "{id}: divergence got `{}` ({}), expected class `{obs_class}`",
                err.code,
                err.message
            );
        }
    }

    assert_eq!(
        applicable_ran + divergence_checked,
        vectors.len(),
        "all {} conformance vectors must be accounted for",
        vectors.len()
    );
    assert!(applicable_ran >= 20, "expected >= 20 direct witness-check vectors, ran {applicable_ran}");
}
