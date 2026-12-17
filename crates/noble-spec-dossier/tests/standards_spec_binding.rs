#![forbid(unsafe_code)]
//! Integration & fail-closed negative-control test suite for
//! `r[RFCSPEC-LIB-01]`, `r[RFCSPEC-BIND-01]`, and `r[RFCSPEC-GATE-01]`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_spec_dossier::canon::{blake3_domain, canonicalize_serde_value};
use noble_spec_dossier::dossier::{
    build_canonical_standard_dossier_artifact, build_release_spec_dossier,
    build_release_standard_spec_dossier, render_spec_dossier_markdown, verify_dossier_value,
    verify_release_dossier_file, verify_release_dossier_value, BuildDossierInput,
    VerifyDossierOptions, DOMAIN_DOSSIER_V2,
};
use noble_spec_dossier::harness::MUTATION_EVIDENCE_SCOPE;
use noble_spec_dossier::identity::{
    compute_abi_id, compute_contract_id, compute_spec_id_v2_module, AbiInput, ContractInput,
    DiagnosticCode, SpecBindingKind, SpecV2ModuleInput,
};
use noble_spec_dossier::residual::ResidualAssumption;
use noble_spec_dossier::standards::{
    extract_standard_spec_binding, parse_and_validate_standard_spec_binding_value,
    validate_standard_spec_binding, verify_all_standards_in_library, StandardCategory,
    StandardSpecBindingInput, StandardSpecId, E_DOSSIER_STANDARD_SPEC_UNPROVED,
    STANDARDS_SPEC_LIB_REL_PATH,
};
use serde_json::{json, Value};

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
}

fn temp_repo_copy(label: &str) -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-standards-spec-test-{label}-{}-{n}",
        std::process::id()
    ));
    let target_lean = dir.join(STANDARDS_SPEC_LIB_REL_PATH);
    fs::create_dir_all(target_lean.parent().expect("parent")).expect("create temp dirs");
    let src = fs::read_to_string(repo_root().join(STANDARDS_SPEC_LIB_REL_PATH))
        .expect("read NobleStandardsSpecLib.lean");
    fs::write(&target_lean, src).expect("write temp NobleStandardsSpecLib.lean");
    dir
}

fn resign_dossier_blake3(dossier_obj: &mut serde_json::Map<String, Value>) {
    let _ = dossier_obj.remove("dossier_blake3");
    let schema = dossier_obj
        .get("schema")
        .and_then(Value::as_str)
        .unwrap_or(DOMAIN_DOSSIER_V2)
        .to_string();
    let canon = canonicalize_serde_value(&Value::Object(dossier_obj.clone()))
        .expect("canonicalize resigned dossier");
    let b3 = blake3_domain(&schema, canon.as_bytes()).expect("hash resigned dossier");
    dossier_obj.insert("dossier_blake3".to_string(), Value::String(b3.into_inner()));
}

#[test]
fn rfcspec_lib_01_all_11_standards_verified_in_noble_standards_spec_lib() {
    assert_eq!(StandardSpecId::ALL.len(), 11);
    let bindings = verify_all_standards_in_library(repo_root())
        .expect("all 11 standards must verify in NobleStandardsSpecLib.lean");
    assert_eq!(bindings.len(), 11);

    let crypto_count = bindings
        .iter()
        .filter(|b| b.category() == StandardCategory::Crypto)
        .count();
    let parser_count = bindings
        .iter()
        .filter(|b| b.category() == StandardCategory::Parser)
        .count();
    assert_eq!(crypto_count, 6);
    assert_eq!(parser_count, 5);

    let lib_b3 = bindings[0].standards_lib_blake3().as_str();
    let mut thm_hashes = BTreeSet::new();
    for b in &bindings {
        assert_eq!(b.standards_lib_module(), STANDARDS_SPEC_LIB_REL_PATH);
        assert_eq!(b.standards_lib_blake3().as_str(), lib_b3);
        assert!(b.standard_spec_theorem().starts_with("NobleStandardsSpecLib."));
        assert!(
            thm_hashes.insert(b.standard_spec_theorem_blake3().as_str().to_string()),
            "duplicate standard_spec_theorem_blake3 for {}",
            b.standard_id()
        );
    }
    assert_eq!(thm_hashes.len(), 11);
}

#[test]
fn rfcspec_bind_01_all_11_committed_standard_dossiers_verify_release_profile() {
    let root = repo_root();
    let std_dir = root.join("tools/noble-spec-dossier/standards");
    let opts = VerifyDossierOptions {
        repo_root: root,
        allow_legacy_v1: false,
        approval_record: None,
    };

    for &std_id in StandardSpecId::ALL {
        let path = std_dir.join(std_id.default_dossier_filename());
        assert!(
            path.is_file(),
            "missing committed standard dossier: {}",
            path.display()
        );
        let verified = verify_release_dossier_file(&path, &opts)
            .unwrap_or_else(|e| panic!("failed verifying {}: {e:?}", path.display()));
        assert_eq!(verified.spec_binding_kind(), SpecBindingKind::BehavioralLeanV2);
        assert!(verified.behavioral_spec_verified());
        assert!(verified.corpus_mutation_kill_rate_100());
        assert!(!verified.residual_assumptions().is_empty());

        let sb = verified
            .standard_spec_binding()
            .expect("standard_spec_binding present");
        assert_eq!(sb.standard_id(), std_id);
        assert_eq!(sb.standard_spec_theorem(), std_id.canonical_theorem_name());
        assert_eq!(sb.standards_lib_module(), STANDARDS_SPEC_LIB_REL_PATH);

        let raw: Value =
            serde_json::from_str(&fs::read_to_string(&path).expect("read dossier")).unwrap();
        let md = render_spec_dossier_markdown(&raw);
        assert!(md.contains("Standard Spec Binding:"));
        assert!(md.contains(std_id.canonical_theorem_name()));
    }
}

#[test]
fn rfcspec_case_02_tampered_standard_spec_correspondence_rejected_fail_closed() {
    let tmp = temp_repo_copy("case02");
    let artifact =
        build_canonical_standard_dossier_artifact(StandardSpecId::Fips203MlKem1024, &tmp)
            .expect("build mlkem1024 standard dossier");
    let opts = VerifyDossierOptions {
        repo_root: &tmp,
        allow_legacy_v1: false,
        approval_record: None,
    };

    // 1. Clean artifact passes release verification.
    let ok = verify_release_dossier_value(&artifact, &opts).expect("clean artifact verifies");
    assert_eq!(
        ok.standard_spec_binding().unwrap().standard_id(),
        StandardSpecId::Fips203MlKem1024
    );

    // 2. Comment/whitespace-only edit to NobleStandardsSpecLib.lean remains hash-invariant.
    let lean_path = tmp.join(STANDARDS_SPEC_LIB_REL_PATH);
    let orig_src = fs::read_to_string(&lean_path).unwrap();
    fs::write(
        &lean_path,
        format!("-- harmless audit comment\n{orig_src}\n"),
    )
    .unwrap();
    verify_release_dossier_value(&artifact, &opts)
        .expect("comment/whitespace edit must preserve standards_lib_blake3");

    // 3. Semantic mutation in NobleStandardsSpecLib.lean (q = 3329 -> 3328) MUST FAIL CLOSED
    //    even though mutation_kill_summary still reports 100%!
    let mutated_src = orig_src.replacen("def mlkemQ : Nat := 3329", "def mlkemQ : Nat := 3328", 1);
    assert_ne!(mutated_src, orig_src);
    fs::write(&lean_path, &mutated_src).unwrap();
    let err = verify_release_dossier_value(&artifact, &opts)
        .expect_err("semantic Lean spec divergence must fail closed");
    assert!(
        err.code == "E_SPEC_MISSING_BEHAVIORAL_BINDING"
            || err.code == E_DOSSIER_STANDARD_SPEC_UNPROVED,
        "unexpected error code: {}",
        err.code
    );

    // Restore original NobleStandardsSpecLib.lean for remaining tamper controls.
    fs::write(&lean_path, &orig_src).unwrap();

    // 4. Forged/unknown theorem name -> E_DOSSIER_STANDARD_SPEC_UNPROVED.
    let mut forged_thm = artifact.clone();
    let inner = forged_thm["dossier"].as_object_mut().unwrap();
    inner["standard_spec_binding"]["standard_spec_theorem"] =
        Value::String("NobleStandardsSpecLib.forged_theorem".to_string());
    resign_dossier_blake3(inner);
    let err_thm = verify_release_dossier_value(&forged_thm, &opts)
        .expect_err("unknown theorem name must fail closed");
    assert_eq!(err_thm.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);
    assert_eq!(err_thm.diagnostic.code, DiagnosticCode::EDossierStandardSpecUnproved);

    // 5. Tampered standard_spec_theorem_blake3 -> E_DOSSIER_STANDARD_SPEC_UNPROVED.
    let mut forged_hash = artifact.clone();
    let inner = forged_hash["dossier"].as_object_mut().unwrap();
    inner["standard_spec_binding"]["standard_spec_theorem_blake3"] = Value::String("f".repeat(64));
    resign_dossier_blake3(inner);
    let err_hash = verify_release_dossier_value(&forged_hash, &opts)
        .expect_err("tampered standard_spec_theorem_blake3 must fail closed");
    assert_eq!(err_hash.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    // 6. Cross-standard spoofing: bind a valid RFC 3629 UTF-8 theorem onto an ML-KEM-1024 dossier!
    let utf8_valid = extract_standard_spec_binding(StandardSpecId::Rfc3629Utf8, &tmp).unwrap();
    let mut spoofed = artifact.clone();
    let inner = spoofed["dossier"].as_object_mut().unwrap();
    inner.insert("standard_spec_binding".to_string(), utf8_valid.to_json_value());
    resign_dossier_blake3(inner);
    let err_spoof = verify_release_dossier_value(&spoofed, &opts)
        .expect_err("cross-standard spoofing must fail closed");
    assert_eq!(err_spoof.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    // 7. Unknown field smuggled into standard_spec_binding -> E_DOSSIER_STANDARD_SPEC_UNPROVED.
    let bad_extra = parse_and_validate_standard_spec_binding_value(
        &json!({
            "standard_id": "blake3",
            "standard_spec_theorem": StandardSpecId::Blake3.canonical_theorem_name(),
            "standards_lib_module": STANDARDS_SPEC_LIB_REL_PATH,
            "standards_lib_blake3": "a".repeat(64),
            "standard_spec_theorem_blake3": "b".repeat(64),
            "smuggled": true
        }),
        &tmp,
    )
    .unwrap_err();
    assert_eq!(bad_extra.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    // 8. All-zero placeholder digests & wrong module path -> E_DOSSIER_STANDARD_SPEC_UNPROVED.
    let zero_err = validate_standard_spec_binding(
        &StandardSpecBindingInput {
            standard_id: StandardSpecId::Blake3,
            standard_spec_theorem: StandardSpecId::Blake3.canonical_theorem_name().to_string(),
            standards_lib_module: STANDARDS_SPEC_LIB_REL_PATH.to_string(),
            standards_lib_blake3: "0".repeat(64),
            standard_spec_theorem_blake3: "a".repeat(64),
        },
        &tmp,
    )
    .unwrap_err();
    assert_eq!(zero_err.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    let wrong_mod_err = validate_standard_spec_binding(
        &StandardSpecBindingInput {
            standard_id: StandardSpecId::Blake3,
            standard_spec_theorem: StandardSpecId::Blake3.canonical_theorem_name().to_string(),
            standards_lib_module: "../Evil.lean".to_string(),
            standards_lib_blake3: "a".repeat(64),
            standard_spec_theorem_blake3: "b".repeat(64),
        },
        &tmp,
    )
    .unwrap_err();
    assert_eq!(wrong_mod_err.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    // 9. Smuggling `sorry` into a correspondence theorem -> E_DOSSIER_STANDARD_SPEC_UNPROVED.
    let sorry_src = orig_src.replacen(
        "⟨blake3_kat_empty_vector, blake3_kat_64b_vector, blake3_kat_multichunk_vector⟩",
        "sorry",
        1,
    );
    assert_ne!(sorry_src, orig_src);
    fs::write(&lean_path, &sorry_src).unwrap();
    let sorry_err = extract_standard_spec_binding(StandardSpecId::Blake3, &tmp).unwrap_err();
    assert_eq!(sorry_err.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rfcspec_case_03_mutation_only_release_crypto_and_parser_dossiers_refused() {
    let root = repo_root();
    let opts = VerifyDossierOptions {
        repo_root: root,
        allow_legacy_v1: false,
        approval_record: None,
    };

    let mut residuals = BTreeSet::new();
    residuals.insert(ResidualAssumption::PhysicalCpuSilicon);
    residuals.insert(ResidualAssumption::MicroarchitecturalSideChannels);
    residuals.insert(ResidualAssumption::PinnedExternalVerifierBinaries);

    for (title, spec_sem_id, lean_mod, lean_defs) in [
        (
            "RFC 8439 ChaCha20-Poly1305 Mutation-Only Release Dossier",
            "noble-rfc8439-chacha20-poly1305-sem/v2",
            "verification/gpu-lower/proofs/NobleRfc8439Sem.lean",
            vec!["chachaQuarterRound".to_string(), "aeadSeal".to_string()],
        ),
        (
            "RFC 3629 UTF-8 Mutation-Only Release Parser Dossier",
            "noble-rfc3629-utf8-validate-sem/v2",
            "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
            vec!["utf8StepAt".to_string(), "utf8ValidateList".to_string()],
        ),
    ] {
        let spec_in = SpecV2ModuleInput {
            pure_spec_ast: json!({ "name": title }),
            spec_sem_id: spec_sem_id.to_string(),
            lean_module: lean_mod.to_string(),
            lean_defs,
            expected_behavioral_blake3: None,
        };
        let spec_id_obj = compute_spec_id_v2_module(&spec_in, root).expect("spec_id");
        let contract_id_obj = compute_contract_id(&ContractInput {
            spec_id: spec_id_obj.spec_id.as_str().to_string(),
            types: json!({ "input": "slice<u8>" }),
            ownership: json!({ "input": "ro" }),
            capabilities: vec!["mem.region.ro".to_string()],
            sparse_grades: json!({ "max_stack_bytes": 256 }),
            oom_success_region: json!({ "allocation_free": true }),
        })
        .expect("contract_id");
        let abi_id_obj = compute_abi_id(&AbiInput {
            contract_id: contract_id_obj.contract_id.as_str().to_string(),
            target: "x86_64-unknown-linux-gnu".to_string(),
            calling_conv: "sysv64".to_string(),
            max_stack_bytes: 256,
            allowed_clobbers: vec!["rax".to_string()],
        })
        .expect("abi_id");

        // Built via `build_release_spec_dossier` (100% mutation kill + residuals, NO standard_spec_binding)
        let mutation_only = build_release_spec_dossier(
            BuildDossierInput {
                title: title.to_string(),
                requirement_id: "REQ-MUTATION-ONLY".to_string(),
                requirement_text: "Mutation-only dossier without standard_spec_binding".to_string(),
                spec_id: spec_id_obj.spec_id,
                spec_sem_id: spec_sem_id.to_string(),
                contract_id: contract_id_obj.contract_id,
                abi_entries: vec![json!({
                    "abi_id": abi_id_obj.abi_id.as_str(),
                    "target": "x86_64-unknown-linux-gnu",
                    "calling_conv": "sysv64"
                })],
                assumption_ledger: vec![json!({ "id": "A1", "statement": "silicon" })],
                decision_table: vec![json!({ "case": "ok", "rc": 0 })],
                satisfiability_witnesses: vec![json!({ "case": "ok" })],
                dual_spec_agreement: json!({ "agreed": true }),
                mutation_kill_summary: json!({
                    "corpus_mutation_kill_rate": 1,
                    "kill_rate": 1,
                    "killed_count": 2,
                    "total_mutants": 2,
                    "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
                    "independent_human_review_required": true,
                    "results": [
                        { "mutant_id": "m1", "killed": true },
                        { "mutant_id": "m2", "killed": true }
                    ]
                }),
                oracle_vectors: vec![json!({ "case": "v1" })],
                capability_manifest: vec!["mem.region.ro".to_string()],
                oom_success_region: json!({ "allocation_free": true }),
                pod_store_invariant: json!({ "no_raw_ptrs": true }),
                preconditions: Some(json!({ "required_alignment_bytes": 1 })),
                behavioral_spec_binding: spec_id_obj.behavioral_spec_binding,
                frozen: true,
                reviewer_signoff: json!({ "self_generated_not_cryptographic_signature": true }),
            },
            residuals.clone(),
            None,
        )
        .expect("build mutation-only release dossier");

        // MUST FAIL CLOSED under both verify_dossier_value (because release_profile=true)
        // and verify_release_dossier_value with E_DOSSIER_STANDARD_SPEC_UNPROVED!
        let err1 = verify_dossier_value(&mutation_only, &opts)
            .expect_err("mutation-only release crypto/parser dossier must fail closed");
        assert_eq!(err1.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);

        let err2 = verify_release_dossier_value(&mutation_only, &opts)
            .expect_err("verify_release_dossier_value must reject mutation-only crypto/parser dossier");
        assert_eq!(err2.code, E_DOSSIER_STANDARD_SPEC_UNPROVED);
    }

    // Also verify build_release_standard_spec_dossier succeeds when bound properly!
    let chacha_binding =
        extract_standard_spec_binding(StandardSpecId::Rfc8439ChaCha20Poly1305, root).unwrap();
    let spec_in = SpecV2ModuleInput {
        pure_spec_ast: json!({
            "standard_id": "rfc8439_chacha20_poly1305",
            "standard_spec_theorem_blake3": chacha_binding.standard_spec_theorem_blake3().as_str()
        }),
        spec_sem_id: "noble-rfc8439-chacha20-poly1305-sem/v2".to_string(),
        lean_module: STANDARDS_SPEC_LIB_REL_PATH.to_string(),
        lean_defs: vec!["chacha20Block".to_string(), "poly1305Mac".to_string()],
        expected_behavioral_blake3: None,
    };
    let spec_obj = compute_spec_id_v2_module(&spec_in, root).unwrap();
    let contract_obj = compute_contract_id(&ContractInput {
        spec_id: spec_obj.spec_id.as_str().to_string(),
        types: json!({ "input": "slice<u8>" }),
        ownership: json!({ "input": "ro" }),
        capabilities: vec!["mem.region.ro".to_string()],
        sparse_grades: json!({}),
        oom_success_region: json!({ "allocation_free": true }),
    })
    .unwrap();
    let bound_dossier = build_release_standard_spec_dossier(
        BuildDossierInput {
            title: "RFC 8439 Bound Release Dossier".to_string(),
            requirement_id: "REQ-RFC8439-BOUND".to_string(),
            requirement_text: "Bound RFC 8439 dossier".to_string(),
            spec_id: spec_obj.spec_id,
            spec_sem_id: spec_in.spec_sem_id,
            contract_id: contract_obj.contract_id,
            abi_entries: Vec::new(),
            assumption_ledger: Vec::new(),
            decision_table: Vec::new(),
            satisfiability_witnesses: Vec::new(),
            dual_spec_agreement: json!({ "agreed": true }),
            mutation_kill_summary: json!({
                "corpus_mutation_kill_rate": 1,
                "kill_rate": 1,
                "killed_count": 1,
                "total_mutants": 1,
                "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
                "independent_human_review_required": true,
                "results": [{ "mutant_id": "m1", "killed": true }]
            }),
            oracle_vectors: Vec::new(),
            capability_manifest: Vec::new(),
            oom_success_region: Value::Null,
            pod_store_invariant: Value::Null,
            preconditions: Some(json!({ "required_alignment_bytes": 1 })),
            behavioral_spec_binding: spec_obj.behavioral_spec_binding,
            frozen: true,
            reviewer_signoff: json!({ "self_generated_not_cryptographic_signature": true }),
        },
        residuals,
        chacha_binding.to_input(),
        None,
        root,
    )
    .expect("build_release_standard_spec_dossier");

    let verified = verify_release_dossier_value(&bound_dossier, &opts)
        .expect("bound release crypto dossier verifies");
    assert_eq!(
        verified.standard_spec_binding().unwrap().standard_id(),
        StandardSpecId::Rfc8439ChaCha20Poly1305
    );
}

#[test]
fn cli_verify_standards_and_release_gate_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_noble-spec-dossier");
    let root = repo_root();

    let out = Command::new(bin)
        .args(["verify-standards", "--repo-root"])
        .arg(root)
        .arg("--json")
        .output()
        .expect("run noble-spec-dossier verify-standards");
    assert!(
        out.status.success(),
        "verify-standards failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("parse verify-standards json");
    assert_eq!(parsed["ok"], Value::Bool(true));
    assert_eq!(parsed["standards_in_library"], json!(11));
    assert_eq!(parsed["passed"], json!(11));
    assert_eq!(parsed["failed"], json!(0));

    // Verify a single committed standard dossier with `--release` passes.
    let std_file = root.join("tools/noble-spec-dossier/standards/rfc8439-chacha20-poly1305.standard.json");
    let rel_ok = Command::new(bin)
        .args(["verify", "--release", "--repo-root"])
        .arg(root)
        .arg("--dossier")
        .arg(&std_file)
        .output()
        .expect("run verify --release");
    assert!(rel_ok.status.success());

    // Verify legacy mutation-only crypto dossier fails closed under `--release`.
    let legacy_crypto = root.join("tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json");
    let rel_fail = Command::new(bin)
        .args(["verify", "--release", "--repo-root"])
        .arg(root)
        .arg("--dossier")
        .arg(&legacy_crypto)
        .output()
        .expect("run verify --release on legacy crypto dossier");
    assert!(!rel_fail.status.success());
}
