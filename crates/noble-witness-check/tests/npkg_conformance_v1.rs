#![forbid(unsafe_code)]
//! Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`noble-witness-check`).
//!
//! Executes `tests/npkg-conformance-v1/conformance_vectors.json` against hosted
//! `noble_witness_check::npkg::{parse_pinned_spec_manifest_json, verify_npkg_bytes_with_policy_for_isa}`.
//! Enforces ZERO cross-verifier divergences: 100% of vectors in the canonical suite MUST apply
//! directly with `known_divergences == []` and empty `verifier_divergences`.

use std::fs;
use std::path::{Path, PathBuf};

use noble_witness_check::npkg::{
    parse_pinned_spec_manifest_json, verify_npkg_bytes_with_policy_for_isa, NpkgAuthPolicy,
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
        "overwrite_metadata_rehash" => {
            let meta_off = usize::try_from(u64::from_le_bytes(
                data[160..168].try_into().expect("meta_off"),
            ))
            .expect("usize");
            let meta_len = usize::try_from(u64::from_le_bytes(
                data[168..176].try_into().expect("meta_len"),
            ))
            .expect("usize");
            let replacement = mutation["metadata_json"]
                .as_str()
                .expect("metadata_json")
                .as_bytes();
            assert!(
                replacement.len() <= meta_len,
                "{id}: replacement metadata ({} B) exceeds section ({meta_len} B)",
                replacement.len()
            );
            let mut padded = vec![b' '; meta_len];
            padded[..replacement.len()].copy_from_slice(replacement);
            data[meta_off..meta_off + meta_len].copy_from_slice(&padded);
            let meta_b3 = *blake3::hash(&data[meta_off..meta_off + meta_len]).as_bytes();
            data[288..320].copy_from_slice(&meta_b3);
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
        "xor_header_rehash" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let mask = u8::try_from(mutation["mask"].as_u64().expect("mask")).expect("u8");
            data[off] ^= mask;
            let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
            data[480..512].copy_from_slice(&hdr_b3);
            data
        }
        "overwrite_hex_rehash_outer_payload" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let patch = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data[off..off + patch.len()].copy_from_slice(&patch);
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
        "overwrite_nfat_slice_hex_rehash" => {
            let slice_idx = usize::try_from(mutation["slice_index"].as_u64().expect("slice_index")).expect("usize");
            let rel_off = usize::try_from(mutation["slice_rel_offset"].as_u64().expect("slice_rel_offset")).expect("usize");
            let patch = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            let pay_off = usize::try_from(u64::from_le_bytes(
                data[176..184].try_into().expect("pay_off"),
            ))
            .expect("usize");
            let pay_len = usize::try_from(u64::from_le_bytes(
                data[184..192].try_into().expect("pay_len"),
            ))
            .expect("usize");
            let rec = pay_off + 16 + slice_idx * 64;
            let s_off = usize::try_from(u64::from_le_bytes(
                data[rec + 8..rec + 16].try_into().expect("s_off"),
            ))
            .expect("usize");
            let s_len = usize::try_from(u64::from_le_bytes(
                data[rec + 16..rec + 24].try_into().expect("s_len"),
            ))
            .expect("usize");
            let abs_off = pay_off + s_off + rel_off;
            data[abs_off..abs_off + patch.len()].copy_from_slice(&patch);
            let s_b3 = *blake3::hash(&data[pay_off + s_off..pay_off + s_off + s_len]).as_bytes();
            data[rec + 32..rec + 64].copy_from_slice(&s_b3);
            let pay_b3 = *blake3::hash(&data[pay_off..pay_off + pay_len]).as_bytes();
            data[112..144].copy_from_slice(&pay_b3);
            data[320..352].copy_from_slice(&pay_b3);
            let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
            data[480..512].copy_from_slice(&hdr_b3);
            data
        }
        other => panic!("{id}: unsupported mutation kind `{other}`"),
    }
}

fn error_code_matches_class(code: &str, class: &str) -> bool {
    match class {
        "section_hash_mismatch" => code == "E_NPKG_SECTION_HASH_MISMATCH",
        "header_hash_mismatch" => code == "E_NPKG_HEADER_HASH_MISMATCH",
        "slice_hash_mismatch" => code == "E_NPKG_SLICE_HASH_MISMATCH",
        "v1_manifest_rejected" => code == "E_NPKG_PINNED_SPEC_V1_REJECTED",
        "symbol_bijection_mismatch" => code == "E_NPKG_PINNED_SPEC_MISSING",
        "pin_offset_mismatch" => code == "E_NPKG_PINNED_ARTIFACT_MISMATCH",
        "pin_artifact_mismatch" => code == "E_NPKG_PINNED_ARTIFACT_MISMATCH",
        "pin_spec_id_mismatch" => code == "E_NPKG_PINNED_SPEC_MISMATCH",
        "target_isa_required" => code == "E_NPKG_TARGET_ISA_REQUIRED",
        "isa_slice_not_found" => code == "E_NPKG_ISA_SLICE_NOT_FOUND",
        "unpinned_symbol_lookup" => code == "E_NPKG_UNPINNED_SYMBOL",
        "witness_missing" => code == "E_NPKG_PINNED_SPEC_MISSING",
        "unexpected_witness" => code == "E_NPKG_UNEXPECTED_WITNESS",
        "witness_hash_mismatch" => code == "E_NPKG_PINNED_SPEC_MISMATCH",
        "duplicate_json_key" => code == "E_WITNESS_DUPLICATE_JSON_KEY",
        "metadata_id_mismatch" => code == "E_NPKG_METADATA_ID_MISMATCH",
        "invalid_metadata" => code == "E_NPKG_INVALID_METADATA",
        "too_short" => code == "E_NPKG_TOO_SHORT",
        "length_mismatch" => code == "E_NPKG_LENGTH_MISMATCH",
        "bad_magic" => code == "E_NPKG_BAD_MAGIC",
        "padding_tamper" => code == "E_NPKG_NONZERO_PADDING",
        "invalid_elf_slice" => code == "E_WITNESS_ELF_HEADER" || code == "E_WITNESS_LOADER_IMAGE",
        "exec_text_mismatch" => code == "E_NPKG_EXEC_TEXT_MISMATCH",
        "duplicate_isa_profile" => code == "E_NPKG_DUPLICATE_ISA",
        "overlap" => code == "E_NPKG_OVERLAP",
        "unaligned_section" => code == "E_NPKG_UNALIGNED_SECTION",
        "invalid_fat" => code == "E_NPKG_INVALID_FAT",
        "flag_mismatch" => code == "E_NPKG_FLAG_MISMATCH",
        "nonzero_reserved" => code == "E_NPKG_NONZERO_RESERVED",
        other => panic!("unexpected noble-witness-check error class `{other}`"),
    }
}

fn verify_one(
    npkg_bytes: &[u8],
    manifest_json: &str,
    target_isa: Option<&str>,
    post_auth_lookup_symbol: Option<&str>,
) -> Result<(), WitnessCheckError> {
    let policy = parse_pinned_spec_manifest_json(manifest_json)?;
    let witness = verify_npkg_bytes_with_policy_for_isa(
        &NpkgVerifyPolicyRequest {
            npkg_bytes,
            auth: NpkgAuthPolicy::PinnedSpecZeroKey(&policy),
            manifest_override_json: None,
            symbol_receipts_override_json: None,
            replay_policy: NpkgReplayPolicy::StaticUnreplayed,
        },
        target_isa,
    )?;

    // Honest Vault #37 / SCOPE_CARD invariants on every accepted keyless package:
    assert_eq!(witness.status(), NPKG_STATIC_UNREPLAYED_STATUS);
    assert_eq!(witness.auth_mode(), NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY);
    assert!(witness.authenticated());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.live_replayed());
    assert!(!witness.independent_kernel_verified());
    // Nothing is verified, so every exec_text byte is unverified (audit F7). Symbol coverage is
    // computed from the symbol spans, not assumed: the gap bytes between symbols are uncovered.
    assert_eq!(witness.unverified_text_bytes(), witness.exec_text_len());
    // `symbols()` lists the selected slice only; coverage counts every ISA's symbols.
    let covered: u64 = witness.symbols().iter().map(|s| u64::from(s.size())).sum();
    if target_isa.is_none() {
        assert_eq!(witness.uncovered_text_bytes(), witness.exec_text_len() - covered);
    } else {
        assert!(witness.uncovered_text_bytes() <= witness.exec_text_len() - covered);
    }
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
    assert_eq!(
        doc["known_divergences"]
            .as_array()
            .expect("known_divergences array")
            .len(),
        0,
        "Wave 52 zero-divergence ratchet: known_divergences MUST be empty"
    );

    let vectors = doc["vectors"].as_array().expect("vectors array");
    assert!(vectors.len() >= 40, "must have >= 40 conformance vectors");

    let mut applicable_ran = 0usize;

    for v in vectors {
        let id = v["id"].as_str().expect("id");
        let applicable = v["applicable_verifiers"]
            .as_array()
            .expect("applicable_verifiers")
            .iter()
            .any(|item| item.as_str() == Some(VERIFIER_ID));
        let div_map = v["verifier_divergences"]
            .as_object()
            .expect("verifier_divergences object");
        assert!(
            div_map.is_empty(),
            "{id}: zero-divergence ratchet requires empty verifier_divergences"
        );
        assert!(
            applicable,
            "{id}: every vector in the canonical suite MUST apply directly to {VERIFIER_ID}"
        );

        let npkg_rel = v["npkg_file"].as_str().expect("npkg_file");
        let manifest_rel = v["manifest_file"].as_str().expect("manifest_file");
        let base_bytes = fs::read(root.join(npkg_rel)).expect("read npkg fixture");
        let npkg_bytes = apply_mutation(base_bytes, &v["mutation"], id);
        let manifest_json = fs::read_to_string(root.join(manifest_rel)).expect("read manifest");
        let target_isa = v["target_isa"].as_str();
        let lookup_sym = v["post_auth_lookup_symbol"].as_str();

        let outcome = verify_one(&npkg_bytes, &manifest_json, target_isa, lookup_sym);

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
    }

    assert_eq!(
        applicable_ran,
        vectors.len(),
        "100% of {} conformance vectors must pass directly on {VERIFIER_ID} with 0 divergences",
        vectors.len()
    );
}

#[test]
fn verify_npkg_cli_supports_fat_multi_isa_target_isa_flag() {
    let root = suite_root();
    let npkg_path = root.join("fixtures/v2_fat_multi_isa.npkg");
    let manifest_x86 = root.join("manifests/v2_fat_x86_64_valid.json");
    let manifest_arm = root.join("manifests/v2_fat_aarch64_valid.json");

    let io = noble_os_port::StdHostIoPort::new();
    // 1. Omitting --target-isa on fat multi-ISA .npkg fails closed with E_NPKG_TARGET_ISA_REQUIRED.
    let err_missing = noble_witness_check::run_verify_npkg_cli(
        &io,
        &[
            "--npkg".to_string(),
            npkg_path.to_string_lossy().into_owned(),
            "--pinned-spec-manifest".to_string(),
            manifest_x86.to_string_lossy().into_owned(),
        ],
    )
    .expect_err("fat .npkg without --target-isa must fail closed");
    assert_eq!(err_missing.code, "E_NPKG_TARGET_ISA_REQUIRED");

    // 2. Nonexistent --target-isa fails closed with E_NPKG_ISA_SLICE_NOT_FOUND.
    let err_nonexistent = noble_witness_check::run_verify_npkg_cli(
        &io,
        &[
            "--npkg".to_string(),
            npkg_path.to_string_lossy().into_owned(),
            "--target-isa".to_string(),
            "wasm32".to_string(),
            "--pinned-spec-manifest".to_string(),
            manifest_x86.to_string_lossy().into_owned(),
        ],
    )
    .expect_err("nonexistent --target-isa must fail closed");
    assert_eq!(err_nonexistent.code, "E_NPKG_ISA_SLICE_NOT_FOUND");

    // 3. Explicit --target-isa x86_64-baseline and aarch64-neon both authenticate cleanly.
    let w_x86 = noble_witness_check::run_verify_npkg_cli(
        &io,
        &[
            "--npkg".to_string(),
            npkg_path.to_string_lossy().into_owned(),
            "--target-isa".to_string(),
            "x86_64-baseline".to_string(),
            "--pinned-spec-manifest".to_string(),
            manifest_x86.to_string_lossy().into_owned(),
        ],
    )
    .expect("fat x86_64-baseline CLI verification must succeed");
    assert!(w_x86.authenticated());
    assert!(!w_x86.admitted());
    assert!(!w_x86.verified());
    assert_eq!(w_x86.target_isa(), Some("x86_64-baseline"));

    let w_arm = noble_witness_check::run_verify_npkg_cli(
        &io,
        &[
            "--npkg".to_string(),
            npkg_path.to_string_lossy().into_owned(),
            "--target-isa".to_string(),
            "aarch64-neon".to_string(),
            "--pinned-spec-manifest".to_string(),
            manifest_arm.to_string_lossy().into_owned(),
        ],
    )
    .expect("fat aarch64-neon CLI verification must succeed");
    assert!(w_arm.authenticated());
    assert!(!w_arm.admitted());
    assert!(!w_arm.verified());
    assert_eq!(w_arm.target_isa(), Some("aarch64-neon"));
}

fn rehash_fat_slice_and_container(buf: &mut [u8], slice_idx: usize) -> (usize, usize) {
    let pay_off = usize::try_from(u64::from_le_bytes(buf[176..184].try_into().expect("pay_off"))).expect("usize");
    let pay_len = usize::try_from(u64::from_le_bytes(buf[184..192].try_into().expect("pay_len"))).expect("usize");
    let rec = pay_off + 16 + slice_idx * 64;
    let s_off = usize::try_from(u64::from_le_bytes(buf[rec + 8..rec + 16].try_into().expect("s_off"))).expect("usize");
    let s_len = usize::try_from(u64::from_le_bytes(buf[rec + 16..rec + 24].try_into().expect("s_len"))).expect("usize");
    let s_b3 = *blake3::hash(&buf[pay_off + s_off..pay_off + s_off + s_len]).as_bytes();
    buf[rec + 32..rec + 64].copy_from_slice(&s_b3);
    let pay_b3 = *blake3::hash(&buf[pay_off..pay_off + pay_len]).as_bytes();
    buf[112..144].copy_from_slice(&pay_b3);
    buf[320..352].copy_from_slice(&pay_b3);
    let hdr_b3 = *blake3::hash(&buf[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    buf[480..512].copy_from_slice(&hdr_b3);
    (pay_off + s_off, s_len)
}

#[test]
fn fat_npkg_enforces_elf_audit_and_exec_text_binding_fail_closed() {
    let root = suite_root();
    let base = fs::read(root.join("fixtures/v2_fat_multi_isa.npkg")).expect("read fat fixture");
    let manifest_x86 = fs::read_to_string(root.join("manifests/v2_fat_x86_64_valid.json")).expect("read x86 manifest");
    let manifest_arm = fs::read_to_string(root.join("manifests/v2_fat_aarch64_valid.json")).expect("read arm manifest");

    // 1. Dummy/corrupted `\x7fELF` slice stub inside NFAT (valid BLAKE3 hashes everywhere) MUST fail closed.
    let mut dummy_elf = base.clone();
    let (s0_abs, _s0_len) = rehash_fat_slice_and_container(&mut dummy_elf, 0);
    assert_eq!(&dummy_elf[s0_abs..s0_abs + 4], b"\x7fELF");
    dummy_elf[s0_abs + 4] = 0xFF; // corrupt EI_CLASS while preserving \x7fELF prefix
    rehash_fat_slice_and_container(&mut dummy_elf, 0);
    let err = verify_one(&dummy_elf, &manifest_x86, Some("x86_64-baseline"), None)
        .expect_err("corrupted ELF fat slice must fail closed");
    assert!(
        err.code == "E_WITNESS_ELF_HEADER" || err.code == "E_WITNESS_LOADER_IMAGE",
        "unexpected error code for corrupted ELF fat slice: {} ({})",
        err.code,
        err.message
    );

    // 2. Split-brain ELF slice: mutate PF_X instruction byte in NFAT slice 0 without changing exec_text.
    let mut split_x86 = base.clone();
    let x86_add = [0x89u8, 0xF8, 0x01, 0xF0, 0xC3];
    let pos = split_x86[s0_abs..s0_abs + _s0_len]
        .windows(x86_add.len())
        .position(|w| w == x86_add)
        .expect("locate x86_add inside ELF PF_X");
    split_x86[s0_abs + pos] ^= 0x01;
    rehash_fat_slice_and_container(&mut split_x86, 0);
    let err = verify_one(&split_x86, &manifest_x86, Some("x86_64-baseline"), None)
        .expect_err("split-brain ELF fat slice vs exec_text must fail closed");
    assert_eq!(err.code, "E_NPKG_EXEC_TEXT_MISMATCH");

    // 3. Split-brain raw ISA slice: mutate NFAT slice 1 (aarch64-neon) without changing exec_text.
    let mut split_arm = base;
    let (s1_abs, _s1_len) = rehash_fat_slice_and_container(&mut split_arm, 1);
    split_arm[s1_abs] ^= 0xFF;
    rehash_fat_slice_and_container(&mut split_arm, 1);
    let err = verify_one(&split_arm, &manifest_arm, Some("aarch64-neon"), None)
        .expect_err("split-brain raw ISA fat slice vs exec_text must fail closed");
    assert_eq!(err.code, "E_NPKG_EXEC_TEXT_MISMATCH");
}
