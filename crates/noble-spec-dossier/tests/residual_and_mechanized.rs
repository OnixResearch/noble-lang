#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::Path;

use noble_spec_dossier::canon::Hex64;
use noble_spec_dossier::dossier::{
    build_release_spec_dossier, build_spec_dossier, verify_dossier_value,
    verify_release_dossier_value, BuildDossierInput, VerifyDossierOptions,
};
use noble_spec_dossier::harness::MUTATION_EVIDENCE_SCOPE;
use noble_spec_dossier::identity::{
    compute_abi_id, compute_contract_id, compute_spec_id_v2_module, AbiInput, ContractInput,
    SpecV2ModuleInput, VerificationTier,
};
use noble_spec_dossier::residual::{
    parse_mechanized_spec_binding_value, parse_residual_assumptions_value,
    validate_mechanized_spec_binding, MechanizedSpecBinding, ResidualAssumption,
    ValidatedResidualAssumptions, E_MECHANIZED_SPEC_BINDING_INVALID, E_RESIDUAL_ASSUMPTIONS_EMPTY,
    E_RESIDUAL_ASSUMPTION_UNKNOWN,
};
use serde_json::{json, Value};

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
}

fn sample_v2_dossier_input() -> BuildDossierInput {
    let spec_in = SpecV2ModuleInput {
        pure_spec_ast: json!({
            "kind": "fnv1a_hash_u8",
            "version": 2
        }),
        spec_sem_id: "noble-spec-sem/fnv1a-v2".to_string(),
        lean_module: "verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean".to_string(),
        lean_defs: vec![
            "fnv1aOffsetBasis".to_string(),
            "fnv1aPrime".to_string(),
            "fnv1aStepWithPrime".to_string(),
            "fnv1aSpec".to_string(),
        ],
        expected_behavioral_blake3: None,
    };
    let spec_id_obj =
        compute_spec_id_v2_module(&spec_in, repo_root()).expect("compute_spec_id_v2_module");

    let contract_in = ContractInput {
        spec_id: spec_id_obj.spec_id.as_str().to_string(),
        types: json!({ "input": "slice<u8>", "output": "u64" }),
        ownership: json!({ "input": "ro" }),
        capabilities: vec!["pure".to_string()],
        sparse_grades: json!({ "max_stack_bytes": 0 }),
        oom_success_region: json!({ "status": "infallible_total_u64" }),
    };
    let contract_id_obj = compute_contract_id(&contract_in).expect("compute_contract_id");

    let abi_in = AbiInput {
        contract_id: contract_id_obj.contract_id.as_str().to_string(),
        target: "x86_64-unknown-linux-gnu".to_string(),
        calling_conv: "sysv64".to_string(),
        max_stack_bytes: 0,
        allowed_clobbers: vec!["rax".to_string(), "rcx".to_string()],
    };
    let abi_id_obj = compute_abi_id(&abi_in).expect("compute_abi_id");

    BuildDossierInput {
        title: "FNV-1a Release Dossier (Residual + Mechanized Spec Test)".to_string(),
        requirement_id: "REQ-FNV1A-REL-01".to_string(),
        requirement_text: "64-bit FNV-1a byte-stream hash".to_string(),
        spec_id: spec_id_obj.spec_id,
        spec_sem_id: spec_in.spec_sem_id,
        contract_id: contract_id_obj.contract_id,
        abi_entries: vec![json!({
            "abi_id": abi_id_obj.abi_id.as_str(),
            "target": "x86_64-unknown-linux-gnu",
            "calling_conv": "sysv64"
        })],
        assumption_ledger: vec![json!({ "id": "A1", "statement": "x86-64 physical silicon" })],
        decision_table: vec![json!({ "case": "empty", "expected": "0xcbf29ce484222325" })],
        satisfiability_witnesses: vec![json!({ "input_hex": "", "out_hex": "cbf29ce484222325" })],
        dual_spec_agreement: json!({ "agreed": true, "vectors_checked": 64 }),
        mutation_kill_summary: json!({
            "corpus_mutation_kill_rate": 1,
            "total_mutants": 2,
            "killed_count": 2,
            "kill_rate": 1,
            "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
            "independent_human_review_required": true,
            "results": [
                { "mutant_id": "m1", "killed": true },
                { "mutant_id": "m2", "killed": true }
            ]
        }),
        oracle_vectors: vec![json!({ "input": "a", "output": "af63dc4c8601ec8c" })],
        capability_manifest: vec!["pure".to_string()],
        oom_success_region: json!({ "infallible": true }),
        pod_store_invariant: json!({ "no_raw_ptrs": true }),
        preconditions: Some(json!({
            "required_alignment_bytes": 1,
            "max_input_bytes": 4096
        })),
        behavioral_spec_binding: spec_id_obj.behavioral_spec_binding,
        frozen: true,
        reviewer_signoff: json!({ "status": "pending_detached_hss" }),
    }
}

#[test]
fn closed_residual_assumption_enum_roundtrips_all_seven_variants() {
    assert_eq!(ResidualAssumption::ALL.len(), 7);
    let expected = [
        (ResidualAssumption::PhysicalCpuSilicon, "physical_cpu_silicon"),
        (
            ResidualAssumption::MicroarchitecturalSideChannels,
            "microarchitectural_side_channels",
        ),
        (
            ResidualAssumption::HostLinuxKernelAndSandbox,
            "host_linux_kernel_and_sandbox",
        ),
        (
            ResidualAssumption::PinnedExternalVerifierBinaries,
            "pinned_external_verifier_binaries",
        ),
        (
            ResidualAssumption::HostWasmJitOutsideLeanTcb,
            "host_wasm_jit_outside_lean_tcb",
        ),
        (
            ResidualAssumption::FpgaPlaceRouteBitstreamTooling,
            "fpga_place_route_bitstream_tooling",
        ),
        (
            ResidualAssumption::PvhLoaderAndMmuHardware,
            "pvh_loader_and_mmu_hardware",
        ),
    ];
    for (variant, canonical) in expected {
        assert_eq!(variant.as_str(), canonical);
        assert_eq!(ResidualAssumption::parse_str(canonical).unwrap(), variant);
        let json_val = serde_json::to_value(variant).unwrap();
        assert_eq!(json_val, Value::String(canonical.to_string()));
        let decoded: ResidualAssumption = serde_json::from_value(json_val).unwrap();
        assert_eq!(decoded, variant);
    }

    let err = ResidualAssumption::parse_str("trust_me_bro").unwrap_err();
    assert_eq!(err.code, E_RESIDUAL_ASSUMPTION_UNKNOWN);

    assert!(ResidualAssumption::minimum_for_tier(VerificationTier::T2PortableBytecode)
        .contains(&ResidualAssumption::HostWasmJitOutsideLeanTcb));
    assert!(ResidualAssumption::minimum_for_tier(VerificationTier::T1RtlHardware)
        .contains(&ResidualAssumption::FpgaPlaceRouteBitstreamTooling));
}

#[test]
fn validated_residual_assumptions_rejects_empty_and_unknown_tokens() {
    let empty_err = ValidatedResidualAssumptions::new(BTreeSet::new()).unwrap_err();
    assert_eq!(empty_err.code, E_RESIDUAL_ASSUMPTIONS_EMPTY);

    let json_empty_err = parse_residual_assumptions_value(&json!([]), true).unwrap_err();
    assert_eq!(json_empty_err.code, E_RESIDUAL_ASSUMPTIONS_EMPTY);

    let json_unknown_err =
        parse_residual_assumptions_value(&json!(["unlisted_assumption"]), true).unwrap_err();
    assert_eq!(json_unknown_err.code, E_RESIDUAL_ASSUMPTION_UNKNOWN);

    let ok_set = parse_residual_assumptions_value(
        &json!([
            "physical_cpu_silicon",
            "pinned_external_verifier_binaries",
            "PhysicalCpuSilicon"
        ]),
        true,
    )
    .unwrap();
    assert_eq!(ok_set.len(), 2);
    assert!(ok_set.contains(&ResidualAssumption::PhysicalCpuSilicon));
    assert!(ok_set.contains(&ResidualAssumption::PinnedExternalVerifierBinaries));
}

#[test]
fn mechanized_spec_binding_validation_enforces_identifiers_and_pins() {
    let valid_pin = "a".repeat(64);
    let binding = MechanizedSpecBinding {
        module: "NobleRtlRecurrenceEquivSem".to_string(),
        theorem: "NobleRtlRecurrenceEquivSem.fnv1a_shift_add_eq_mul_u64".to_string(),
        merkle_pin_hex: valid_pin.clone(),
    };
    let validated = validate_mechanized_spec_binding(&binding).unwrap();
    assert_eq!(validated.module(), "NobleRtlRecurrenceEquivSem");
    assert_eq!(
        validated.theorem(),
        "NobleRtlRecurrenceEquivSem.fnv1a_shift_add_eq_mul_u64"
    );
    assert_eq!(validated.merkle_pin_hex(), &Hex64::parse(&valid_pin).unwrap());

    // All-zero placeholder pin MUST fail closed.
    let zero_pin_err = validate_mechanized_spec_binding(&MechanizedSpecBinding {
        module: "NobleRtlRecurrenceEquivSem".to_string(),
        theorem: "fnv1aSpec".to_string(),
        merkle_pin_hex: "0".repeat(64),
    })
    .unwrap_err();
    assert_eq!(zero_pin_err.code, E_MECHANIZED_SPEC_BINDING_INVALID);

    // Short / uppercase / non-hex pin MUST fail closed.
    for bad_pin in ["abcd", &"A".repeat(64), &"z".repeat(64), ""] {
        let err = validate_mechanized_spec_binding(&MechanizedSpecBinding {
            module: "NobleRtlRecurrenceEquivSem".to_string(),
            theorem: "fnv1aSpec".to_string(),
            merkle_pin_hex: bad_pin.to_string(),
        })
        .unwrap_err();
        assert_eq!(err.code, E_MECHANIZED_SPEC_BINDING_INVALID);
    }

    // Path traversal or whitespace in module/theorem MUST fail closed.
    for bad_mod in ["", "../Evil", "Foo..Bar", "Foo Bar", ".Leading"] {
        let err = validate_mechanized_spec_binding(&MechanizedSpecBinding {
            module: bad_mod.to_string(),
            theorem: "thm".to_string(),
            merkle_pin_hex: valid_pin.clone(),
        })
        .unwrap_err();
        assert_eq!(err.code, E_MECHANIZED_SPEC_BINDING_INVALID);
    }

    // Unknown field in JSON object MUST fail closed.
    let unknown_field_err = parse_mechanized_spec_binding_value(&json!({
        "module": "NobleRfc8439Sem",
        "theorem": "chacha20_sound",
        "merkle_pin_hex": valid_pin,
        "extra_smuggled": true
    }))
    .unwrap_err();
    assert_eq!(unknown_field_err.code, E_MECHANIZED_SPEC_BINDING_INVALID);
}

#[test]
fn release_dossier_roundtrip_and_fail_closed_negative_controls() {
    let mut residuals = BTreeSet::new();
    residuals.insert(ResidualAssumption::PhysicalCpuSilicon);
    residuals.insert(ResidualAssumption::MicroarchitecturalSideChannels);
    residuals.insert(ResidualAssumption::PinnedExternalVerifierBinaries);

    let mech = MechanizedSpecBinding {
        module: "NobleRtlRecurrenceEquivSem".to_string(),
        theorem: "NobleRtlRecurrenceEquivSem.fnv1a_shift_add_eq_mul_u64".to_string(),
        merkle_pin_hex: "0123456789abcdef".repeat(4),
    };

    // Building a release dossier with empty residual_assumptions MUST fail closed.
    let empty_build_err =
        build_release_spec_dossier(sample_v2_dossier_input(), BTreeSet::new(), Some(mech.clone()))
            .unwrap_err();
    assert!(empty_build_err.contains(E_RESIDUAL_ASSUMPTIONS_EMPTY));

    // Building a release dossier with invalid pin MUST fail closed.
    let bad_pin_err = build_release_spec_dossier(
        sample_v2_dossier_input(),
        residuals.clone(),
        Some(MechanizedSpecBinding {
            module: "NobleRtlRecurrenceEquivSem".to_string(),
            theorem: "fnv1aSpec".to_string(),
            merkle_pin_hex: "not_hex".to_string(),
        }),
    )
    .unwrap_err();
    assert!(bad_pin_err.contains(E_MECHANIZED_SPEC_BINDING_INVALID));

    // Valid release dossier verifies cleanly under both verify_dossier_value & verify_release_dossier_value.
    let release_dossier =
        build_release_spec_dossier(sample_v2_dossier_input(), residuals.clone(), Some(mech))
            .expect("build_release_spec_dossier");
    let opts = VerifyDossierOptions {
        repo_root: repo_root(),
        allow_legacy_v1: false,
        approval_record: None,
    };
    let verified =
        verify_release_dossier_value(&release_dossier, &opts).expect("verify_release_dossier_value");
    assert_eq!(verified.residual_assumptions(), &residuals);
    let mb = verified
        .mechanized_spec_binding()
        .expect("mechanized_spec_binding present");
    assert_eq!(mb.module(), "NobleRtlRecurrenceEquivSem");
    assert_eq!(
        mb.theorem(),
        "NobleRtlRecurrenceEquivSem.fnv1a_shift_add_eq_mul_u64"
    );

    // A standard v2 dossier WITHOUT residual_assumptions passes non-release verify_dossier_value
    // (preserving backward compatibility with frozen v2 dossiers) but MUST FAIL CLOSED under
    // verify_release_dossier_value!
    let non_release = build_spec_dossier(sample_v2_dossier_input()).expect("build_spec_dossier");
    let ok_non_rel = verify_dossier_value(&non_release, &opts).expect("non-release verifies");
    assert!(ok_non_rel.residual_assumptions().is_empty());
    let release_err = verify_release_dossier_value(&non_release, &opts).unwrap_err();
    assert_eq!(
        release_err.diagnostic.payload.get("reason").and_then(Value::as_str),
        Some(E_RESIDUAL_ASSUMPTIONS_EMPTY)
    );
}
