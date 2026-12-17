#![forbid(unsafe_code)]
//! Integration tests for the per-symbol, per-ISA-slice `spec_verified` Release Bundle Gate.
//!
//! Enforces:
//! - 100% per-symbol, per-ISA-slice `VerificationDepth::SpecVerified` coverage
//!   (`E_RELEASE_MISSING_SPEC_VERIFIED`),
//! - Zero credit transfer across ISA slices (`x86_64` -> `aarch64`), ABI profiles,
//!   compiled artifact lowerings, or receipts (`E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN`),
//! - Strict `ClaimEvidenceTier::RelocatableUniversalNative` admission, rejecting
//!   `ConcreteVectorRun`, `AbstractOracleComposition`, and `FixedHarnessUniversal`
//!   (`E_RELEASE_NON_UNIVERSAL_EVIDENCE`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_pcc::pqc_lms::LmsPublicKey;
use noble_pcc::release::receipt::VerificationDepth;
use noble_witness_check::npkg::{
    parse_pinned_spec_manifest_json, verify_npkg_bytes_with_policy, NpkgAuthPolicy,
    NpkgReplayPolicy, NpkgVerifyPolicyRequest,
};
use noble_witness_check::option_b::{
    certify_npkg_store_world_release_bundle, certify_release_bundle_slices, ClaimEvidenceTier,
    OptionBStandaloneRequest, ReleaseBundleSymbolRequest, ReleaseSymbolSliceSpec,
    StoreWorldSymbolRequest, SymbolSliceEvidence, SymbolSliceKey,
    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN, E_RELEASE_MISSING_SPEC_VERIFIED,
    E_RELEASE_NON_UNIVERSAL_EVIDENCE, RELEASE_BUNDLE_ADMISSION_SCHEMA,
};

fn h(label: &str) -> String {
    blake3::hash(label.as_bytes()).to_hex().to_string()
}

fn slice_pair(
    sym: &str,
    isa: &str,
    depth: VerificationDepth,
    tier: ClaimEvidenceTier,
    nonvacuous: bool,
) -> (ReleaseSymbolSliceSpec, SymbolSliceEvidence) {
    let abi_id = h(&format!("abi:{isa}"));
    let spec_id = h(&format!("spec:{sym}"));
    let artifact_blake3 = h(&format!("artifact:{isa}:{sym}"));
    let stmt_blake3 = h(&format!("stmt:{isa}:{sym}"));
    let receipt_blake3 = h(&format!("receipt:{isa}:{sym}"));
    (
        ReleaseSymbolSliceSpec {
            symbol_name: sym.to_string(),
            isa: isa.to_string(),
            abi_id: abi_id.clone(),
            spec_id: spec_id.clone(),
            artifact_blake3: artifact_blake3.clone(),
            stmt_blake3: stmt_blake3.clone(),
            stack_bound: 1232,
        },
        SymbolSliceEvidence {
            symbol_name: sym.to_string(),
            isa: isa.to_string(),
            abi_id,
            spec_id,
            artifact_blake3,
            stmt_blake3,
            receipt_blake3,
            max_stack_bytes: 1232,
            verification_depth: depth,
            evidence_tier: tier,
            nonvacuous_entry_witnessed: nonvacuous,
        },
    )
}

#[test]
fn release_bundle_gate_admits_complete_dual_isa_crypto_and_parser_release() {
    let symbols = [
        "noble_blake3_compress",
        "noble_chacha20_block",
        "noble_poly1305_mac",
        "noble_aead_seal",
        "noble_aead_open",
        "noble_sha3_256",
        "noble_shake256",
        "noble_mlkem1024_ntt",
        "noble_mlkem1024_ct_select",
        "noble_mlkem1024_decaps",
        "noble_mldsa87_ntt",
        "noble_mldsa87_verify_gate",
        "noble_mldsa87_verify",
        "noble_lms_ct_root_eq",
    ];
    let mut required = Vec::new();
    let mut evidence = Vec::new();
    for isa in ["x86_64", "aarch64"] {
        for sym in symbols {
            let (req, ev) = slice_pair(
                sym,
                isa,
                VerificationDepth::SpecVerified,
                ClaimEvidenceTier::RelocatableUniversalNative,
                true,
            );
            required.push(req);
            evidence.push(ev);
        }
    }

    let admitted = certify_release_bundle_slices(&h("libnoble_crypto_fat.npkg"), &required, &evidence)
        .expect("complete 14x2 dual-ISA spec_verified universal native bundle must admit");
    assert_eq!(admitted.schema(), RELEASE_BUNDLE_ADMISSION_SCHEMA);
    assert!(admitted.all_slices_spec_verified());
    assert_eq!(admitted.slice_count(), 28);
    assert_eq!(admitted.evidence_tier(), ClaimEvidenceTier::RelocatableUniversalNative);
    assert_eq!(admitted.isa_slices().len(), 2);
    assert_eq!(admitted.bundle_admission_blake3().len(), 64);

    // Deterministic admission digest across evidence orderings.
    let mut reversed = evidence;
    reversed.reverse();
    let admitted_rev = certify_release_bundle_slices(&h("libnoble_crypto_fat.npkg"), &required, &reversed)
        .expect("canonical ordering must produce identical admission digest");
    assert_eq!(
        admitted.bundle_admission_blake3(),
        admitted_rev.bundle_admission_blake3()
    );
}

#[test]
fn release_bundle_gate_rejects_13_of_14_spec_verified_plus_1_compilation_verified_or_statement_checked() {
    for weak_depth in [
        VerificationDepth::CompilationVerified,
        VerificationDepth::StatementChecked,
    ] {
        let mut required = Vec::new();
        let mut evidence = Vec::new();
        for idx in 0..14 {
            let sym = format!("crypto_sym_{idx:02}");
            let depth = if idx == 7 { weak_depth } else { VerificationDepth::SpecVerified };
            let (req, ev) = slice_pair(
                &sym,
                "x86_64",
                depth,
                ClaimEvidenceTier::RelocatableUniversalNative,
                true,
            );
            required.push(req);
            evidence.push(ev);
        }
        let err = certify_release_bundle_slices(&h("bundle:13-of-14"), &required, &evidence)
            .expect_err("13/14 spec_verified + 1 weaker symbol MUST fail closed");
        assert_eq!(err.code, E_RELEASE_MISSING_SPEC_VERIFIED);
    }

    // Missing non-vacuity entry witness also fails closed with E_RELEASE_MISSING_SPEC_VERIFIED.
    let (req, ev) = slice_pair(
        "noble_aead_seal",
        "x86_64",
        VerificationDepth::SpecVerified,
        ClaimEvidenceTier::RelocatableUniversalNative,
        false,
    );
    let err = certify_release_bundle_slices(&h("bundle:vacuous"), &[req], &[ev])
        .expect_err("missing non-vacuity entry witness must fail closed");
    assert_eq!(err.code, E_RELEASE_MISSING_SPEC_VERIFIED);
}

#[test]
fn release_bundle_gate_forbids_cross_isa_and_cross_lowering_credit_transfer() {
    let (req_x86, ev_x86) = slice_pair(
        "noble_mlkem1024_ntt",
        "x86_64",
        VerificationDepth::SpecVerified,
        ClaimEvidenceTier::RelocatableUniversalNative,
        true,
    );
    let (req_arm, ev_arm) = slice_pair(
        "noble_mlkem1024_ntt",
        "aarch64",
        VerificationDepth::SpecVerified,
        ClaimEvidenceTier::RelocatableUniversalNative,
        true,
    );

    // 1. Supplying only x86_64 evidence for a dual-ISA release fails closed with CROSS_SLICE.
    let err_missing_arm = certify_release_bundle_slices(
        &h("bundle:fat-missing-arm"),
        &[req_x86.clone(), req_arm.clone()],
        &[ev_x86.clone()],
    )
    .expect_err("x86_64 credit transfer to aarch64 must fail closed");
    assert_eq!(err_missing_arm.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);

    // 2. Supplying x86_64 evidence for an aarch64-only release fails closed with CROSS_SLICE.
    let err_wrong_isa = certify_release_bundle_slices(
        &h("bundle:arm-only-with-x86-ev"),
        &[req_arm.clone()],
        &[ev_x86.clone()],
    )
    .expect_err("x86_64 evidence submitted for aarch64 release must fail closed");
    assert_eq!(err_wrong_isa.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);

    // 3. Reusing the exact same receipt_blake3 across x86_64 and aarch64 slices fails closed.
    let mut forged_arm_receipt = ev_arm.clone();
    forged_arm_receipt.receipt_blake3 = ev_x86.receipt_blake3.clone();
    let err_reused_receipt = certify_release_bundle_slices(
        &h("bundle:reused-receipt"),
        &[req_x86.clone(), req_arm.clone()],
        &[ev_x86.clone(), forged_arm_receipt],
    )
    .expect_err("reused receipt across x86_64/aarch64 slices must fail closed");
    assert_eq!(err_reused_receipt.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);

    // 4. Reusing x86_64 compiled artifact_blake3 on an aarch64 slice fails closed (cross-lowering).
    let mut forged_arm_lowering = ev_arm.clone();
    forged_arm_lowering.artifact_blake3 = ev_x86.artifact_blake3.clone();
    let err_cross_lowering = certify_release_bundle_slices(
        &h("bundle:cross-lowering"),
        &[req_x86, req_arm],
        &[ev_x86, forged_arm_lowering],
    )
    .expect_err("x86_64 artifact_blake3 credited to aarch64 lowering must fail closed");
    assert_eq!(err_cross_lowering.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);
}

#[test]
fn release_bundle_gate_rejects_concrete_vector_abstract_oracle_and_fixed_harness_promotion() {
    let rejected_tiers = [
        ("concrete_vector_run", ClaimEvidenceTier::ConcreteVectorRun),
        ("abstract_oracle_composition", ClaimEvidenceTier::AbstractOracleComposition),
        ("fixed_harness_universal", ClaimEvidenceTier::FixedHarnessUniversal),
    ];
    for (label, tier) in rejected_tiers {
        assert_eq!(ClaimEvidenceTier::parse_strict(label).expect("parse"), tier);
        assert!(!tier.is_universal_relocatable_native());

        let (req, ev) = slice_pair(
            "noble_http1_parse",
            "x86_64",
            VerificationDepth::SpecVerified,
            tier,
            true,
        );
        let err = certify_release_bundle_slices(&h("bundle:non-universal"), &[req], &[ev])
            .expect_err(&format!("tier `{label}` must fail closed"));
        assert_eq!(err.code, E_RELEASE_NON_UNIVERSAL_EVIDENCE);
    }

    assert_eq!(
        ClaimEvidenceTier::parse_strict("relocatable_universal_native").expect("parse"),
        ClaimEvidenceTier::RelocatableUniversalNative
    );
    assert_eq!(
        ClaimEvidenceTier::parse_strict("bogus_tier")
            .expect_err("unknown tier fails closed")
            .code,
        E_RELEASE_NON_UNIVERSAL_EVIDENCE
    );
}

#[test]
fn certify_npkg_store_world_release_bundle_fails_closed_on_unwitnessed_cross_isa_and_non_universal_npkg() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/npkg-conformance-v1");
    let npkg_bytes = fs::read(root.join("fixtures/v1_single_isa.npkg")).expect("read fixture");
    let manifest_json =
        fs::read_to_string(root.join("manifests/v1_single_isa_valid.json")).expect("read manifest");
    let policy = parse_pinned_spec_manifest_json(&manifest_json).expect("parse manifest");
    let pkg = verify_npkg_bytes_with_policy(&NpkgVerifyPolicyRequest {
        npkg_bytes: &npkg_bytes,
        auth: NpkgAuthPolicy::PinnedSpecZeroKey(&policy),
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("authenticate bytes-only npkg");

    // 1. A bytes-only (unwitnessed) .npkg fails closed with E_RELEASE_MISSING_SPEC_VERIFIED.
    let err = certify_npkg_store_world_release_bundle(&pkg, &BTreeMap::new())
        .expect_err("bytes-only npkg without receipts must fail release gate");
    assert_eq!(err.code, E_RELEASE_MISSING_SPEC_VERIFIED);

    // 2. Even supplying a dummy consumer request with a non-universal tier or wrong ISA
    //    never admits a receiptless package.
    let dummy_pk = LmsPublicKey::from_hex(&format!("0000000f0000000c{}", "11".repeat(48)))
        .expect("valid SP 800-208 LMS_SHAKE_M32_H5 pubkey");
    let dummy_req = OptionBStandaloneRequest {
        raw_ndjson: &[],
        manifest_json: "{}",
        pubkey: &dummy_pk,
        resolved_sw_imports: &[],
        target_theorem: "demo",
        artifact_def_name: "demoBytes",
        artifact_len: 4,
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &h("ssa"),
        expected_artifact_blake3: &h("art"),
        expected_prop_merkle_blake3: None,
        obligation_sexp: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: true,
        live_replay: None,
    };
    let mut consumers = BTreeMap::new();
    consumers.insert(
        SymbolSliceKey::new("aarch64", "noble_add_u32"),
        ReleaseBundleSymbolRequest {
            symbol_request: StoreWorldSymbolRequest {
                request: dummy_req,
                nonvacuous_theorem: "demo_nonvacuous",
            },
            target_isa: "aarch64",
            evidence_tier: ClaimEvidenceTier::AbstractOracleComposition,
        },
    );
    let err2 = certify_npkg_store_world_release_bundle(&pkg, &consumers)
        .expect_err("receiptless npkg must still fail closed");
    assert_eq!(err2.code, E_RELEASE_MISSING_SPEC_VERIFIED);
}
