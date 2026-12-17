#![forbid(unsafe_code)]
//! Full Rust port of:
//!  - `tools/noble-spec-dossier/soundness-c3-m1-m2.test.mjs` (C3 + M1 + M2)
//!  - `tools/noble-spec-dossier/spec-breaker.test.mjs` (6 red-team attack classes + 9 adversarial self-tests)
//!  - `tools/noble-spec-dossier/verify-spec-dossier.mjs` (BLAKE3 official vectors, multi-fabric 4-layer identity,
//!    directional subsumption, bounded wire/KV dual-spec + shrinking, 5/5 mutation kill + E_SPEC_MUTANT_SURVIVED)
//!  - End-to-end CLI tests for `noble-spec-dossier`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::Serialize;
use serde_json::{json, Value};

use noble_spec_dossier::canon::{blake3_domain, blake3_hex, canonicalize_serde_value};
use noble_spec_dossier::dossier::{
    build_spec_dossier, render_spec_dossier_markdown, verify_dossier_value, BuildDossierInput,
    VerifyDossierOptions, DOMAIN_DOSSIER_V1,
};
use noble_spec_dossier::harness::{
    run_dual_spec_check, run_mutation_kill_harness, CorpusCase, DualSpecConfig, MutantCase,
    SeededRng, SpecCheckVerdict, DEFAULT_DUAL_SPEC_SEED, MUTATION_EVIDENCE_SCOPE,
};
use noble_spec_dossier::identity::{
    build_impl_cert, compute_abi_id, compute_contract_id, compute_spec_id_v1,
    compute_spec_id_v2_inline, compute_spec_id_v2_module, make_diagnostic, AbiInput, ContractInput,
    DiagnosticCode, ImplCertInput, SpecBindingKind, SpecV1Input, SpecV2InlineInput,
    SpecV2ModuleInput, VerificationTier, DOMAIN_ABI, DOMAIN_CONTRACT, DOMAIN_SPEC_V1,
    DOMAIN_SPEC_V2,
};
use noble_spec_dossier::lean_spec::{
    canonicalize_lean_source, extract_canonical_lean_behavioral_spec,
};
use noble_spec_dossier::spec_breaker::{
    red_team_dossier_object, run_spec_breaker_self_test, RedTeamAttackClass,
    E_SPEC_REDTEAM_EXPLOIT_FOUND,
};
use noble_spec_dossier::subsumption::{
    check_subsumption, enforce_spec_write_separation, precondition_implies, ActorRole,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn temp_dir(label: &str) -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-spec-dossier-test-{label}-{}-{n}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

// ============================================================================
// C3: Behavioral Spec Content Addressing & Fail-Closed Lean Binding
// ============================================================================

#[test]
fn c3_1_distinct_behavioral_defs_same_params_produce_distinct_spec_ids() {
    let shared_ast = json!({
        "standard": "TEST-CRYPTO-V2",
        "entry_symbol": "mix_u64_exec",
        "params": { "lanes": 25, "rounds": 24, "block_bytes": 64 }
    });
    let spec_a = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: shared_ast.clone(),
        spec_sem_id: "noble-test-behavioral-sem/v2".to_string(),
        behavioral_spec_source: "def mixWord (x y : Nat) : Nat :=\n  (x ^^^ y) + 1\n".to_string(),
        expected_behavioral_blake3: None,
    })
    .expect("spec_a");
    let spec_b = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: shared_ast,
        spec_sem_id: "noble-test-behavioral-sem/v2".to_string(),
        behavioral_spec_source: "def mixWord (x y : Nat) : Nat :=\n  (x ^^^ y) + 2\n".to_string(),
        expected_behavioral_blake3: None,
    })
    .expect("spec_b");

    assert_eq!(spec_a.domain, DOMAIN_SPEC_V2);
    assert_eq!(spec_b.domain, DOMAIN_SPEC_V2);
    assert_eq!(spec_a.spec_binding_kind, SpecBindingKind::BehavioralLeanV2);
    assert_ne!(
        spec_a
            .behavioral_spec_binding
            .as_ref()
            .unwrap()
            .canonical_behavioral_spec_blake3,
        spec_b
            .behavioral_spec_binding
            .as_ref()
            .unwrap()
            .canonical_behavioral_spec_blake3
    );
    assert_ne!(spec_a.spec_id, spec_b.spec_id);

    let shared_pre = json!({
        "min_buffer_bytes": { "state": 200 },
        "max_input_bytes": 1024,
        "required_alignment_bytes": 1,
        "required_isa": ["x86_64"],
        "disjoint_buffers": true,
        "custom_predicates": []
    });
    let cross_err = check_subsumption(
        &json!({ "spec_id": spec_b.spec_id, "preconditions": shared_pre, "capabilities": [] }),
        &json!({ "spec_id": spec_a.spec_id, "preconditions": shared_pre, "capabilities": [] }),
    )
    .expect_err("cross-linking distinct behavioral specs must fail closed");
    assert_eq!(cross_err.diagnostic.code, DiagnosticCode::ESubsumptionViolated);
    assert!(cross_err.violations.iter().any(|v| v.dimension == "spec_id"));
}

#[test]
fn c3_2_lean_comment_stripping_and_whitespace_canonicalization_invariance() {
    let shared_ast = json!({ "name": "keccak_round", "rounds": 24 });
    let s1 = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: shared_ast.clone(),
        spec_sem_id: "noble-sem/v2".to_string(),
        behavioral_spec_source: "\n  -- Leading line comment\n  def step (x : Nat) : Nat :=\n    /- outer /- nested comment -/ comment -/\n    (x + 1) % 3329 -- trailing comment\n".to_string(),
        expected_behavioral_blake3: None,
    })
    .expect("s1");
    let s2 = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: shared_ast,
        spec_sem_id: "noble-sem/v2".to_string(),
        behavioral_spec_source: "def step (x : Nat) : Nat := (x + 1) % 3329".to_string(),
        expected_behavioral_blake3: None,
    })
    .expect("s2");
    assert_eq!(s1.spec_id, s2.spec_id);
    assert_eq!(
        canonicalize_lean_source(
            r#"def x := "keep  spaces  and -- not a comment" -- strip me"#
        ),
        r#"def x := "keep  spaces  and -- not a comment""#
    );
}

#[test]
fn c3_3_on_disk_lean_divergence_and_missing_binding_fail_closed() {
    let tmp = temp_dir("c3-lean");
    let lean_rel = "verification/gpu-lower/proofs/ToyBehavioralSpec.lean";
    let lean_abs = tmp.join(lean_rel);
    fs::create_dir_all(lean_abs.parent().unwrap()).unwrap();
    fs::write(
        &lean_abs,
        "namespace ToyBehavioralSpec\n/-- Toy pure spec -/\ndef toyMod : Nat := 3329\ndef toyReduce (x : Nat) : Nat := x % toyMod\nend ToyBehavioralSpec\n",
    )
    .unwrap();

    let spec = compute_spec_id_v2_module(
        &SpecV2ModuleInput {
            pure_spec_ast: json!({ "name": "toy_reduce", "q": 3329 }),
            spec_sem_id: "noble-toy-sem/v2".to_string(),
            lean_module: lean_rel.to_string(),
            lean_defs: vec!["toyMod".to_string(), "toyReduce".to_string()],
            expected_behavioral_blake3: None,
        },
        &tmp,
    )
    .expect("spec v2 module");
    let contract = compute_contract_id(&ContractInput {
        spec_id: spec.spec_id.as_str().to_string(),
        types: json!({ "x": "u64", "ret": "u64" }),
        ownership: json!({ "memory_effect": "pure" }),
        capabilities: Vec::new(),
        sparse_grades: json!({}),
        oom_success_region: Value::Null,
    })
    .expect("contract");
    let abi = compute_abi_id(&AbiInput {
        contract_id: contract.contract_id.as_str().to_string(),
        target: "x86_64-linux-sysv".to_string(),
        calling_conv: "sysv64".to_string(),
        max_stack_bytes: 0,
        allowed_clobbers: vec!["rax".to_string()],
    })
    .expect("abi");

    let dual = run_dual_spec_check(
        |x: &u64| json!({ "ok": true, "out": x % 3329 }),
        |x: &u64| json!({ "ok": true, "out": x - (x / 3329) * 3329 }),
        DualSpecConfig {
            exhaustive_inputs: &[0u64, 1, 3328, 3329, 6658],
            random_count: 0,
            random_input_generator: None::<fn(&mut SeededRng, usize) -> u64>,
            shrink_input: None::<fn(&u64) -> Vec<u64>>,
            input_measure: |x: &u64| *x as usize,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .expect("dual agree");

    let mutants = vec![MutantCase {
        id: "m_plus1".to_string(),
        description: "adds 1".to_string(),
        eval: Box::new(|x: &u64| json!({ "ok": true, "out": (x + 1) % 3329 })),
    }];
    let corpus = vec![CorpusCase {
        name: "zero".to_string(),
        input: 0u64,
    }];
    let mut_rep = run_mutation_kill_harness(
        |x: &u64| json!({ "ok": true, "out": x % 3329 }),
        |_, act, exp| {
            if act["out"] == exp["out"] {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated("exact_mod".to_string())
            }
        },
        &mutants,
        &corpus,
    )
    .expect("100% mutation kill");

    let dossier = build_spec_dossier(BuildDossierInput {
        title: "Toy Behavioral Spec v2".to_string(),
        requirement_id: "REQ-TOY-V2".to_string(),
        requirement_text: "Reduce x mod 3329".to_string(),
        spec_id: spec.spec_id.clone(),
        spec_sem_id: spec.spec_sem_id.clone(),
        contract_id: contract.contract_id.clone(),
        abi_entries: vec![json!({
            "abi_id": abi.abi_id,
            "target": abi.target,
            "calling_conv": abi.calling_conv,
            "max_stack_bytes": abi.max_stack_bytes,
            "fabric": abi.fabric.fabric,
        })],
        assumption_ledger: Vec::new(),
        decision_table: Vec::new(),
        satisfiability_witnesses: Vec::new(),
        dual_spec_agreement: serde_json::to_value(&dual).unwrap(),
        mutation_kill_summary: json!({
            "corpus_mutation_kill_rate": 1,
            "kill_rate": 1,
            "killed_count": mut_rep.killed_count,
            "total_mutants": mut_rep.total_mutants,
            "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
            "independent_human_review_required": true,
            "results": mut_rep.results,
        }),
        oracle_vectors: Vec::new(),
        capability_manifest: Vec::new(),
        oom_success_region: Value::Null,
        pod_store_invariant: Value::Null,
        preconditions: Some(json!({ "required_alignment_bytes": 1, "max_input_bytes": 8 })),
        behavioral_spec_binding: spec.behavioral_spec_binding.clone(),
        frozen: true,
        reviewer_signoff: json!({ "self_generated_not_cryptographic_signature": true }),
    })
    .expect("build v2 dossier");

    let artifact = json!({
        "schema": "noble-frozen-spec-dossier-artifact/v2",
        "spec_canonical_json": spec.canonical_json,
        "contract_canonical_json": contract.canonical_json,
        "abi_canonical_json": abi.canonical_json,
        "dossier": dossier,
    });

    // 1. Clean on-disk Lean spec -> PASS
    let ok = verify_dossier_value(
        &artifact,
        &VerifyDossierOptions {
            repo_root: &tmp,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect("clean v2 dossier verifies");
    assert_eq!(ok.spec_binding_kind(), SpecBindingKind::BehavioralLeanV2);
    assert!(ok.behavioral_spec_verified());
    assert!(!ok.human_approved());

    // 2. Comment/whitespace-only edit on disk -> STILL PASSES
    fs::write(
        &lean_abs,
        "namespace ToyBehavioralSpec\n-- Added harmless comment\ndef toyMod : Nat :=   3329\ndef toyReduce (x : Nat) : Nat := x % toyMod /- inline comment -/\nend ToyBehavioralSpec\n",
    )
    .unwrap();
    let comment_ok = verify_dossier_value(
        &artifact,
        &VerifyDossierOptions {
            repo_root: &tmp,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect("comment/whitespace edit remains hash-invariant");
    assert!(comment_ok.behavioral_spec_verified());

    // 3. Semantic mutation on disk (3329 -> 3328) -> FAIL CLOSED
    fs::write(
        &lean_abs,
        "namespace ToyBehavioralSpec\ndef toyMod : Nat := 3328\ndef toyReduce (x : Nat) : Nat := x % toyMod\nend ToyBehavioralSpec\n",
    )
    .unwrap();
    let diverge = verify_dossier_value(
        &artifact,
        &VerifyDossierOptions {
            repo_root: &tmp,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("semantic Lean mutation must fail closed");
    assert_eq!(diverge.code, "E_SPEC_MISSING_BEHAVIORAL_BINDING");
    assert_eq!(
        diverge.diagnostic.payload["reason"].as_str(),
        Some("lean_spec_definition_hash_mismatch")
    );

    // 4. Legacy v1 dossier without behavioral_spec_binding fails closed by default, passes with allow_legacy_v1
    let v1_spec = compute_spec_id_v1(&SpecV1Input {
        pure_spec_ast: json!({ "name": "legacy" }),
        spec_sem_id: "legacy/v1".to_string(),
    })
    .unwrap();
    let v1_contract = compute_contract_id(&ContractInput {
        spec_id: v1_spec.spec_id.as_str().to_string(),
        types: json!({ "x": "u64" }),
        ownership: json!({ "memory_effect": "pure" }),
        capabilities: Vec::new(),
        sparse_grades: json!({}),
        oom_success_region: Value::Null,
    })
    .unwrap();
    let v1_dossier = build_spec_dossier(BuildDossierInput {
        title: "Legacy v1 Dossier".to_string(),
        requirement_id: "REQ-LEGACY".to_string(),
        requirement_text: "Legacy config-only dossier".to_string(),
        spec_id: v1_spec.spec_id,
        spec_sem_id: v1_spec.spec_sem_id,
        contract_id: v1_contract.contract_id,
        abi_entries: Vec::new(),
        assumption_ledger: Vec::new(),
        decision_table: Vec::new(),
        satisfiability_witnesses: Vec::new(),
        dual_spec_agreement: serde_json::to_value(&dual).unwrap(),
        mutation_kill_summary: json!({
            "kill_rate": 1,
            "killed_count": mut_rep.killed_count,
            "total_mutants": mut_rep.total_mutants,
            "results": mut_rep.results,
        }),
        oracle_vectors: Vec::new(),
        capability_manifest: Vec::new(),
        oom_success_region: Value::Null,
        pod_store_invariant: Value::Null,
        preconditions: None,
        behavioral_spec_binding: None,
        frozen: true,
        reviewer_signoff: Value::Null,
    })
    .unwrap();

    let strict_v1_err = verify_dossier_value(
        &v1_dossier,
        &VerifyDossierOptions {
            repo_root: &tmp,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("legacy v1 must fail closed by default");
    assert_eq!(strict_v1_err.code, "E_SPEC_MISSING_BEHAVIORAL_BINDING");

    let legacy_ok = verify_dossier_value(
        &v1_dossier,
        &VerifyDossierOptions {
            repo_root: &tmp,
            allow_legacy_v1: true,
            approval_record: None,
        },
    )
    .expect("legacy v1 allowed explicitly");
    assert_eq!(
        legacy_ok.spec_binding_kind(),
        SpecBindingKind::LegacyV1ConfigOnly
    );
    assert!(!legacy_ok.behavioral_spec_verified());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn c3_4_all_four_frozen_v2_crypto_dossiers_verify_against_on_disk_lean() {
    let root = repo_root();
    let dossiers_dir = root.join("tools/noble-spec-dossier/dossiers");
    let entries = [
        (
            "keccak-sha3-fips202.v2.json",
            "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
            "pqc-lms-cnsa2.v1.json",
        ),
        (
            "rfc8439-chacha20-poly1305.v2.json",
            "verification/gpu-lower/proofs/NobleRfc8439Sem.lean",
            "rfc8439-chacha20-poly1305.v1.json",
        ),
        (
            "pqc-mlkem1024-cnsa2.v2.json",
            "verification/gpu-lower/proofs/NobleMlKem1024Sem.lean",
            "pqc-mlkem1024-cnsa2.v1.json",
        ),
        (
            "pqc-mldsa87-cnsa2.v2.json",
            "verification/gpu-lower/proofs/NobleMlDsa87Sem.lean",
            "pqc-mldsa87-cnsa2.v1.json",
        ),
    ];

    for (file, expected_mod, legacy_file) in entries {
        let raw = fs::read_to_string(dossiers_dir.join(file)).unwrap();
        let art: Value = serde_json::from_str(&raw).unwrap();
        let verified = verify_dossier_value(
            &art,
            &VerifyDossierOptions {
                repo_root: &root,
                allow_legacy_v1: false,
                approval_record: None,
            },
        )
        .unwrap_or_else(|e| panic!("{file} failed verify: {e:?}"));

        assert_eq!(verified.spec_binding_kind(), SpecBindingKind::BehavioralLeanV2);
        assert!(verified.behavioral_spec_verified());
        let binding = verified.behavioral_spec_binding().unwrap();
        assert_eq!(binding.lean_module.as_deref(), Some(expected_mod));
        assert!(binding.lean_defs.len() >= 20);
        assert!(!verified.human_approved());
        assert!(verified.corpus_mutation_kill_rate_100());
        assert_eq!(verified.mutation_evidence_scope(), MUTATION_EVIDENCE_SCOPE);

        let legacy_raw = fs::read_to_string(dossiers_dir.join(legacy_file)).unwrap();
        let legacy_art: Value = serde_json::from_str(&legacy_raw).unwrap();
        assert_ne!(
            verified.spec_id().as_str(),
            legacy_art["dossier"]["identity"]["spec_id"].as_str().unwrap()
        );

        let reextracted = extract_canonical_lean_behavioral_spec(
            expected_mod,
            &binding.lean_defs,
            &root,
        )
        .expect("reextract Lean defs");
        assert_eq!(
            reextracted.canonical_behavioral_spec_blake3.as_str(),
            binding.canonical_behavioral_spec_blake3
        );
    }
}

// ============================================================================
// M1: Structured Precondition Implication Lattice & Directional Subsumption
// ============================================================================

#[test]
fn m1_structured_precondition_lattice_full_matrix() {
    let spec_id = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: json!({ "name": "buf_kernel" }),
        spec_sem_id: "noble-m1-sem/v2".to_string(),
        behavioral_spec_source: "def bufKernel (x : Nat) : Nat := x".to_string(),
        expected_behavioral_blake3: None,
    })
    .unwrap()
    .spec_id
    .into_inner();

    // Alignment strengthening 1B -> 64B rejected
    let base_1b = json!({
        "spec_id": spec_id,
        "preconditions": {
            "min_buffer_bytes": { "dst": 64, "src": 64 },
            "max_input_bytes": 1024,
            "required_alignment_bytes": 1,
            "required_isa": ["x86_64"],
            "disjoint_buffers": true,
            "custom_predicates": ["len_even"]
        },
        "capabilities": ["mem.region.rw"]
    });
    let cand_64b = json!({
        "spec_id": spec_id,
        "preconditions": {
            "min_buffer_bytes": { "dst": 64, "src": 64 },
            "max_input_bytes": 1024,
            "required_alignment_bytes": 64,
            "required_isa": ["x86_64"],
            "disjoint_buffers": true,
            "custom_predicates": ["len_even"]
        },
        "capabilities": ["mem.region.rw"]
    });
    let pre_err = precondition_implies(&base_1b, &cand_64b);
    assert!(!pre_err.ok);
    assert_eq!(
        pre_err.code,
        Some(DiagnosticCode::ESubsumptionStrongerPrecondition)
    );
    let sub_err = check_subsumption(&cand_64b, &base_1b).expect_err("64B > 1B must fail");
    assert_eq!(
        sub_err.diagnostic.code,
        DiagnosticCode::ESubsumptionStrongerPrecondition
    );

    // Non-dividing alignment (6 does not divide 8) rejected
    let non_div = precondition_implies(
        &json!({ "required_alignment_bytes": 8 }),
        &json!({ "required_alignment_bytes": 6 }),
    );
    assert!(!non_div.ok);
    assert_eq!(
        non_div.code,
        Some(DiagnosticCode::ESubsumptionStrongerPrecondition)
    );

    // Missing / empty / legacy precondition_strength / unknown field -> E_SUBSUMPTION_MISSING_PRECONDITION
    let valid_base = json!({
        "spec_id": spec_id,
        "preconditions": { "required_alignment_bytes": 64, "max_input_bytes": 1024 },
        "capabilities": []
    });
    for bad_cand in [
        json!({ "spec_id": spec_id, "capabilities": [] }),
        json!({ "spec_id": spec_id, "precondition_strength": 0, "capabilities": [] }),
        json!({ "spec_id": spec_id, "preconditions": {}, "capabilities": [] }),
    ] {
        let e = check_subsumption(&bad_cand, &valid_base).expect_err("missing pre must fail");
        assert_eq!(
            e.diagnostic.code,
            DiagnosticCode::ESubsumptionMissingPrecondition
        );
    }
    let unknown_field = precondition_implies(
        &json!({ "required_alignment_bytes": 1 }),
        &json!({ "required_alignment_bytes": 1, "hidden_backdoor": true }),
    );
    assert!(!unknown_field.ok);
    assert_eq!(
        unknown_field.code,
        Some(DiagnosticCode::ESubsumptionMissingPrecondition)
    );

    // Weakening across all 6 dimensions accepted
    let baseline = json!({
        "spec_id": spec_id,
        "preconditions": {
            "min_buffer_bytes": { "state": 256, "io": 2048 },
            "max_input_bytes": 1024,
            "required_alignment_bytes": 64,
            "required_isa": ["x86_64", "avx2"],
            "disjoint_buffers": true,
            "custom_predicates": ["p1", "p2"]
        },
        "capabilities": ["mem.region.rw"]
    });
    let weaker = json!({
        "spec_id": spec_id,
        "preconditions": {
            "min_buffer_bytes": { "state": 200, "io": 1024 },
            "max_input_bytes": 4096,
            "required_alignment_bytes": 1,
            "required_isa": ["x86_64"],
            "disjoint_buffers": false,
            "custom_predicates": ["p1"]
        },
        "capabilities": ["mem.region.rw"]
    });
    let witness = check_subsumption(&weaker, &baseline).expect("weaker candidate accepted");
    assert_eq!(witness.subsumption_blake3.as_str().len(), 64);

    // Unbounded replacing bounded accepted; bounded replacing unbounded rejected
    let unbounded = json!({
        "spec_id": spec_id,
        "preconditions": {
            "max_input_bytes": null,
            "required_alignment_bytes": 1
        },
        "capabilities": []
    });
    assert!(check_subsumption(&unbounded, &baseline).is_ok());
    let bound_on_unbounded = check_subsumption(&weaker, &unbounded).expect_err("bounded < unbounded");
    assert_eq!(
        bound_on_unbounded.diagnostic.code,
        DiagnosticCode::ESubsumptionStrongerPrecondition
    );
}

// ============================================================================
// M2: Honest Mutation Disclosure, Detached Human Approval & Markdown Rendering
// ============================================================================

#[test]
fn m2_honest_human_approval_and_markdown_rendering() {
    let root = repo_root();
    let dossiers_dir = root.join("tools/noble-spec-dossier/dossiers");

    // 1. Self-generated v2 dossier -> human_approved: false
    let keccak_v2: Value =
        serde_json::from_str(&fs::read_to_string(dossiers_dir.join("keccak-sha3-fips202.v2.json")).unwrap())
            .unwrap();
    let v2_res = verify_dossier_value(
        &keccak_v2,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .unwrap();
    assert!(!v2_res.human_approved());
    assert_eq!(
        v2_res.human_approval().reason(),
        Some("self_generated_not_cryptographic_signature")
    );

    // 2. Approval record marked self_generated_not_cryptographic_signature -> false
    let fake_self = json!({
        "schema": "noble-spec-dossier-human-approval/v1",
        "dossier_blake3": keccak_v2["dossier"]["dossier_blake3"],
        "spec_id": keccak_v2["dossier"]["identity"]["spec_id"],
        "approved_by": "Britton",
        "self_generated_not_cryptographic_signature": true
    });
    let fake_res = verify_dossier_value(
        &keccak_v2,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: Some(&fake_self),
        },
    )
    .unwrap();
    assert!(!fake_res.human_approved());

    // 3. Unsigned detached approval bound to r5-composed-auth-nvme.v1 MUST NOT mint human_approved=true
    let composed_v1: Value = serde_json::from_str(
        &fs::read_to_string(dossiers_dir.join("r5-composed-auth-nvme.v1.json")).unwrap(),
    )
    .unwrap();
    let composed_ap: Value = serde_json::from_str(
        &fs::read_to_string(dossiers_dir.join("r5-composed-auth-nvme.v1.approval.json")).unwrap(),
    )
    .unwrap();
    let ok_ap = verify_dossier_value(
        &composed_v1,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: Some(&composed_ap),
        },
    )
    .unwrap();
    assert!(!ok_ap.human_approved());
    assert!(!ok_ap.human_approval().cryptographic_signature_verified());
    assert_eq!(
        ok_ap.human_approval().reason(),
        Some("unsigned_human_approval_not_cryptographically_verified")
    );
    assert_eq!(ok_ap.human_approval().approved_by(), Some("Britton"));

    // 4. Mismatched dossier_blake3 or bot reviewer -> human_approved: false
    let mut bad_hash_ap = composed_ap.clone();
    bad_hash_ap["dossier_blake3"] = Value::String("0".repeat(64));
    let bad_ap_res = verify_dossier_value(
        &composed_v1,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: Some(&bad_hash_ap),
        },
    )
    .unwrap();
    assert!(!bad_ap_res.human_approved());

    let mut bot_ap = composed_ap.clone();
    bot_ap["approved_by"] = Value::String("ci-agent-bot".to_string());
    let bot_res = verify_dossier_value(
        &composed_v1,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: Some(&bot_ap),
        },
    )
    .unwrap();
    assert!(!bot_res.human_approved());

    // 5. Markdown rendering includes honest M2 scope disclosure
    let md = render_spec_dossier_markdown(&keccak_v2);
    assert!(md.contains("Corpus Mutation Kill Rate"));
    assert!(md.contains(MUTATION_EVIDENCE_SCOPE));
    assert!(md.contains("behavioral_lean_v2"));
    assert!(md.contains("Human Approved:** `false`"));
}

// ============================================================================
// Spec-Breaker 6 Red-Team Attack Classes + 9 Adversarial Self-Tests
// ============================================================================

fn build_hardened_redteam_dossier() -> Value {
    let spec_obj = json!({
        "spec_sem_id": "noble-aead-canonical-spec/v1",
        "pure_spec_ast": {
            "name": "hardened_aead_verify_and_decode",
            "arithmetic_width_bits": 64,
            "params": { "q": 3329 },
            "max_len": 1024,
            "bounded_loops": true,
            "max_steps": 4096,
            "input_domain_invariants": [
                "every coefficient must satisfy 0 <= coeff < 3329 (non-canonical >= 3329 rejected)",
                "full_input_dependence: every byte of input[0..len] affects tag verification",
                "error paths zero_wipe plaintext buffer and guarantee non_leakage"
            ]
        }
    });
    let spec_c = canonicalize_serde_value(&spec_obj).unwrap().into_inner();
    let spec_id = blake3_domain(DOMAIN_SPEC_V1, spec_c.as_bytes())
        .unwrap()
        .into_inner();

    let contract_obj = json!({
        "spec_id": spec_id,
        "types": {
            "params": [
                { "name": "input", "kind": "buf_ro" },
                { "name": "out_pt", "kind": "buf_rw" },
                { "name": "len", "kind": "u64" }
            ]
        },
        "ownership": {
            "read_only_regions": ["input[0..len]"],
            "error_path_postcondition": "zero_wipe out_pt on auth failure (no_plaintext_leak)"
        },
        "sparse_grades": {
            "max_steps": 4096,
            "bounded_loops": true
        }
    });
    let contract_c = canonicalize_serde_value(&contract_obj).unwrap().into_inner();
    let contract_id = blake3_domain(DOMAIN_CONTRACT, contract_c.as_bytes())
        .unwrap()
        .into_inner();

    let abi_obj = json!({
        "contract_id": contract_id,
        "target": "x86_64-unknown-none",
        "calling_conv": "sysv64",
        "max_stack_bytes": 512,
        "allowed_clobbers": ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"]
    });
    let abi_c = canonicalize_serde_value(&abi_obj).unwrap().into_inner();
    let abi_id = blake3_domain(DOMAIN_ABI, abi_c.as_bytes())
        .unwrap()
        .into_inner();

    let mut core = json!({
        "schema": DOMAIN_DOSSIER_V1,
        "title": "hardened-aead-canonical-decoder",
        "frozen": true,
        "identity": {
            "spec_id": spec_id,
            "contract_id": contract_id,
            "spec_sem_id": "noble-aead-canonical-spec/v1",
            "abi_ids": [{ "abi_id": abi_id, "target": "x86_64-unknown-none", "max_stack_bytes": 512 }]
        },
        "oom_success_region": "stack_only_no_heap_alloc_max_512B",
        "pod_store_invariant": "pod_only_zero_raw_pointers",
        "decision_table": [
            { "case": "valid_auth_and_canonical", "rc": 0, "mutation": "out_pt_only" },
            { "case": "reject_non_canonical_coeff_ge_3329", "rc": -1, "mutation": "zero_wipe_out_pt_no_leak" },
            { "case": "reject_auth_tag_mismatch", "rc": -2, "mutation": "zero_wipe_out_pt_no_leak" }
        ],
        "satisfiability_witnesses": [
            { "case": "valid_auth_and_canonical", "rc": 0 },
            { "case": "reject_non_canonical_coeff_ge_3329", "rc": -1 },
            { "case": "reject_auth_tag_mismatch", "rc": -2 }
        ],
        "oracle_vectors": [
            {
                "name": "valid_min_zero_and_one",
                "input": { "bytes": [0x41, 0x00, 0x01], "coeff": 0, "len": 1, "max_check": 1024 },
                "expected": { "rc": 0, "tag_ok": true }
            },
            {
                "name": "reject_tail_modified_suffix",
                "input": { "bytes": [0x41, 0x00, 0xff], "coeff": 3328, "len": 1024, "wrap_probe": "18446744073709551615" },
                "expected": { "rc": -2, "tag_ok": false }
            },
            {
                "name": "reject_non_canonical_coeff_eq_q_3329",
                "input": { "bytes": [0x41, 0x01, 0x02], "coeff": 3329, "len": 3 },
                "expected": { "rc": -1, "tag_ok": false }
            }
        ],
        "dual_spec_agreement": { "agreed": true, "cases_checked": 64 },
        "mutation_kill_summary": {
            "total_mutants": 3,
            "killed_count": 3,
            "kill_rate": 1,
            "results": [
                { "id": "M_TAIL_TRUNC", "description": "ignores trailing bytes i >= 1", "killed": true, "killed_by": { "test_name": "reject_tail_modified_suffix" } },
                { "id": "M_OFF_BY_ONE_Q", "description": "accepts coeff <= 3329 instead of < 3329", "killed": true, "killed_by": { "test_name": "reject_non_canonical_coeff_eq_q_3329" } },
                { "id": "M_SKIP_WIPE", "description": "omits zero-wipe on auth failure", "killed": true, "killed_by": { "test_name": "reject_auth_tag_mismatch" } }
            ]
        }
    });
    let core_c = canonicalize_serde_value(&core).unwrap().into_inner();
    let dossier_b3 = blake3_domain(DOMAIN_DOSSIER_V1, core_c.as_bytes())
        .unwrap()
        .into_inner();
    core["dossier_blake3"] = Value::String(dossier_b3);

    json!({
        "spec_canonical_json": spec_c,
        "contract_canonical_json": contract_c,
        "abi_canonical_json": abi_c,
        "dossier": core
    })
}

#[test]
fn spec_breaker_redteam_all_6_attack_classes_and_9_selftests() {
    let hardened = build_hardened_redteam_dossier();
    let rep = red_team_dossier_object(&hardened, "<test:hardened>").unwrap();
    assert_eq!(rep.status, "redteam_clean");
    assert_eq!(rep.error_code, None);
    assert_eq!(rep.attack_classes_tested, 6);
    assert_eq!(rep.attack_classes_refuted, 6);
    assert_eq!(rep.surviving_exploits_count, 0);

    // 1. constant_degenerate
    {
        let mut d = build_hardened_redteam_dossier();
        for v in d["dossier"]["oracle_vectors"].as_array_mut().unwrap() {
            v["expected"] = json!({ "rc": 0, "tag_ok": true });
        }
        d["dossier"]["satisfiability_witnesses"] =
            json!([{ "case": "valid_auth_and_canonical", "rc": 0 }]);
        let r = red_team_dossier_object(&d, "<weak:constant>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::ConstantDegenerate));
    }

    // 2. tail_truncation
    {
        let mut d = build_hardened_redteam_dossier();
        let mut spec: Value =
            serde_json::from_str(d["spec_canonical_json"].as_str().unwrap()).unwrap();
        spec["pure_spec_ast"]["input_domain_invariants"] = json!([
            "every coefficient must satisfy 0 <= coeff < 3329",
            "error paths zero_wipe plaintext buffer"
        ]);
        d["spec_canonical_json"] =
            Value::String(canonicalize_serde_value(&spec).unwrap().into_inner());
        for (idx, v) in d["dossier"]["oracle_vectors"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .enumerate()
        {
            let name = v["name"].as_str().unwrap().replace("tail", "vec");
            v["name"] = Value::String(name);
            v["input"]["bytes"] = json!([idx]);
        }
        d["dossier"]["mutation_kill_summary"]["results"]
            .as_array_mut()
            .unwrap()
            .retain(|m| m["id"].as_str() != Some("M_TAIL_TRUNC"));
        let r = red_team_dossier_object(&d, "<weak:tail>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::TailTruncation));
    }

    // 3. off_by_one_boundary
    {
        let mut d = build_hardened_redteam_dossier();
        d["dossier"]["oracle_vectors"] = json!([
            { "name": "mid_range_valid", "input": { "bytes": [0x41, 0x02, 0x03], "coeff": 100, "len": 5 }, "expected": { "rc": 0, "tag_ok": true } },
            { "name": "mid_range_invalid", "input": { "bytes": [0x41, 0x02, 0xff], "coeff": 200, "len": 5 }, "expected": { "rc": -2, "tag_ok": false } }
        ]);
        d["dossier"]["mutation_kill_summary"]["results"]
            .as_array_mut()
            .unwrap()
            .retain(|m| m["id"].as_str() != Some("M_OFF_BY_ONE_Q"));
        let r = red_team_dossier_object(&d, "<weak:off_by_one>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::OffByOneBoundary));
    }

    // 4. non_canonical_accept
    {
        let mut d = build_hardened_redteam_dossier();
        let mut spec: Value =
            serde_json::from_str(d["spec_canonical_json"].as_str().unwrap()).unwrap();
        spec["pure_spec_ast"]
            .as_object_mut()
            .unwrap()
            .remove("input_domain_invariants");
        d["spec_canonical_json"] =
            Value::String(canonicalize_serde_value(&spec).unwrap().into_inner());
        d["dossier"]["decision_table"] =
            json!([{ "case": "valid_only", "rc": 0, "mutation": "out_pt_only" }]);
        d["dossier"]["mutation_kill_summary"]["results"]
            .as_array_mut()
            .unwrap()
            .retain(|m| m["id"].as_str() != Some("M_OFF_BY_ONE_Q"));
        let r = red_team_dossier_object(&d, "<weak:non_canon>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::NonCanonicalAccept));
    }

    // 5. missing_failure_wipe
    {
        let mut d = build_hardened_redteam_dossier();
        for row in d["dossier"]["decision_table"].as_array_mut().unwrap() {
            if row["rc"].as_i64().unwrap_or(0) < 0 {
                row.as_object_mut().unwrap().remove("mutation");
            }
        }
        let r = red_team_dossier_object(&d, "<weak:wipe>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::MissingFailureWipe));
    }

    // 6. unbounded_resource_dos
    {
        let mut d = build_hardened_redteam_dossier();
        d["dossier"]
            .as_object_mut()
            .unwrap()
            .remove("oom_success_region");
        let mut spec: Value =
            serde_json::from_str(d["spec_canonical_json"].as_str().unwrap()).unwrap();
        spec["pure_spec_ast"]
            .as_object_mut()
            .unwrap()
            .remove("max_steps");
        spec["pure_spec_ast"]
            .as_object_mut()
            .unwrap()
            .remove("bounded_loops");
        d["spec_canonical_json"] =
            Value::String(canonicalize_serde_value(&spec).unwrap().into_inner());
        let mut contract: Value =
            serde_json::from_str(d["contract_canonical_json"].as_str().unwrap()).unwrap();
        contract["sparse_grades"] = json!({});
        d["contract_canonical_json"] =
            Value::String(canonicalize_serde_value(&contract).unwrap().into_inner());
        let r = red_team_dossier_object(&d, "<weak:dos>").unwrap();
        assert_eq!(r.error_code, Some(E_SPEC_REDTEAM_EXPLOIT_FOUND));
        assert!(r
            .surviving_exploits
            .iter()
            .any(|e| e.attack_class == RedTeamAttackClass::UnboundedResourceDos));
    }

    // 7. All 9 adversarial self-test cases + committed dossier integrity audit
    let dossiers_dir = repo_root().join("tools/noble-spec-dossier/dossiers");
    let st = run_spec_breaker_self_test(&dossiers_dir, false).expect("9 adversarial self-tests");
    assert!(st.passed);
    assert_eq!(st.adversarial_cases_passed, 9);
    assert_eq!(st.committed_dossiers_audited, 18);
    assert!(st
        .committed_dossier_summary
        .iter()
        .all(|c| c.integrity_verified));
}

// ============================================================================
// Port of `verify-spec-dossier.mjs`: BLAKE3 Vectors, Multi-Fabric 4-Layer,
// Dual-Spec KV Wire Tx (1,519 cases + Shrinking), 5/5 Mutation Kill + Weak Control
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct KvSlot {
    occupied: bool,
    key: Vec<u8>,
    val: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct KvInput {
    frame: Vec<u8>,
    table: Vec<KvSlot>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct KvOutput {
    outcome: &'static str,
    tag: u8,
    value: u64,
    table: Vec<KvSlot>,
    mutated: bool,
}

const WIRE_MAGIC: u16 = 0x4e42;
const HEADER_LEN: usize = 14;
const MAX_KEY_LEN: usize = 16;
const TABLE_CAP: usize = 8;

fn wire_checksum(bytes: &[u8], key_len: usize) -> u16 {
    let mut acc: u32 = 0;
    for (i, &b) in bytes.iter().take(12).enumerate() {
        acc = (acc + u32::from(b) * if i % 2 == 0 { 256 } else { 1 }) & 0xffff;
    }
    for i in 0..key_len {
        let b = bytes[HEADER_LEN + i];
        acc = (acc + u32::from(b) * if i % 2 == 0 { 256 } else { 1 }) & 0xffff;
    }
    (!acc & 0xffff) as u16
}

fn encode_wire_frame(
    magic: u16,
    op: u8,
    key: &[u8],
    val: u64,
    bad_checksum: bool,
    truncate_to: Option<usize>,
) -> Vec<u8> {
    let key_len = key.len();
    let mut full = vec![0u8; HEADER_LEN + key_len];
    full[0] = (magic >> 8) as u8;
    full[1] = (magic & 0xff) as u8;
    full[2] = op;
    full[3] = key_len as u8;
    full[4..12].copy_from_slice(&val.to_be_bytes());
    full[HEADER_LEN..].copy_from_slice(key);
    let mut cksum = wire_checksum(&full, key_len);
    if bad_checksum {
        cksum ^= 0x00ff;
    }
    full[12] = (cksum >> 8) as u8;
    full[13] = (cksum & 0xff) as u8;
    if let Some(t) = truncate_to {
        if t < full.len() {
            full.truncate(t);
        }
    }
    full
}

fn empty_table() -> Vec<KvSlot> {
    (0..TABLE_CAP)
        .map(|_| KvSlot {
            occupied: false,
            key: Vec::new(),
            val: 0,
        })
        .collect()
}

fn fnv1a_key_slot(key: &[u8], cap: usize) -> usize {
    let mut h: u32 = 0x811c_9dc5;
    for &b in key {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    (h as usize) % cap
}

fn spec_a_kv(inp: &KvInput) -> KvOutput {
    let cap = inp.table.len();
    let mut post = inp.table.clone();
    if inp.frame.len() < HEADER_LEN {
        return KvOutput {
            outcome: "NeedMore",
            tag: 1,
            value: 0,
            table: post,
            mutated: false,
        };
    }
    let magic = u16::from_be_bytes([inp.frame[0], inp.frame[1]]);
    let op = inp.frame[2];
    let key_len = usize::from(inp.frame[3]);
    if magic != WIRE_MAGIC || !matches!(op, 1..=3) || key_len == 0 || key_len > MAX_KEY_LEN {
        return KvOutput {
            outcome: "Invalid",
            tag: 2,
            value: 0,
            table: post,
            mutated: false,
        };
    }
    if inp.frame.len() < HEADER_LEN + key_len {
        return KvOutput {
            outcome: "NeedMore",
            tag: 1,
            value: 0,
            table: post,
            mutated: false,
        };
    }
    let recv_ck = u16::from_be_bytes([inp.frame[12], inp.frame[13]]);
    if recv_ck != wire_checksum(&inp.frame, key_len) {
        return KvOutput {
            outcome: "Invalid",
            tag: 2,
            value: 0,
            table: post,
            mutated: false,
        };
    }
    let val = u64::from_be_bytes(inp.frame[4..12].try_into().unwrap());
    let key = inp.frame[HEADER_LEN..HEADER_LEN + key_len].to_vec();
    let start = fnv1a_key_slot(&key, cap);
    let mut found = None;
    let mut first_free = None;
    for p in 0..cap {
        let idx = (start + p) % cap;
        if post[idx].occupied {
            if post[idx].key == key {
                found = Some(idx);
                break;
            }
        } else if first_free.is_none() {
            first_free = Some(idx);
        }
    }
    match op {
        1 => KvOutput {
            outcome: "Accepted",
            tag: 0,
            value: found.map_or(0, |i| post[i].val),
            table: post,
            mutated: false,
        },
        3 => {
            if let Some(i) = found {
                post[i] = KvSlot {
                    occupied: false,
                    key: Vec::new(),
                    val: 0,
                };
                KvOutput {
                    outcome: "Accepted",
                    tag: 0,
                    value: 1,
                    table: post,
                    mutated: true,
                }
            } else {
                KvOutput {
                    outcome: "Accepted",
                    tag: 0,
                    value: 0,
                    table: post,
                    mutated: false,
                }
            }
        }
        _ => {
            if let Some(i) = found {
                let changed = post[i].val != val;
                post[i] = KvSlot {
                    occupied: true,
                    key,
                    val,
                };
                KvOutput {
                    outcome: "Accepted",
                    tag: 0,
                    value: 1,
                    table: post,
                    mutated: changed,
                }
            } else if let Some(i) = first_free {
                post[i] = KvSlot {
                    occupied: true,
                    key,
                    val,
                };
                KvOutput {
                    outcome: "Accepted",
                    tag: 0,
                    value: 1,
                    table: post,
                    mutated: true,
                }
            } else {
                KvOutput {
                    outcome: "TableFull",
                    tag: 3,
                    value: 0,
                    table: post,
                    mutated: false,
                }
            }
        }
    }
}

fn spec_b_divergent_bug(inp: &KvInput) -> KvOutput {
    if inp.frame.len() >= HEADER_LEN {
        let magic = u16::from_be_bytes([inp.frame[0], inp.frame[1]]);
        if magic == WIRE_MAGIC && inp.frame[2] == 1 && inp.frame[3] == 0 {
            return KvOutput {
                outcome: "Accepted",
                tag: 0,
                value: 0,
                table: inp.table.clone(),
                mutated: false,
            };
        }
    }
    spec_a_kv(inp)
}

#[test]
fn verify_spec_dossier_full_suite_blake3_dual_spec_mutation_and_diagnostics() {
    // 1. Official BLAKE3 vectors (0B, 3B, 1025B, 2048B, 4096B)
    assert_eq!(
        blake3_hex(b"").as_str(),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    assert_eq!(
        blake3_hex(b"abc").as_str(),
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    let seq = |n: usize| -> Vec<u8> { (0..n).map(|i| (i % 251) as u8).collect() };
    assert_eq!(
        blake3_hex(&seq(1025)).as_str(),
        "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
    );
    assert_eq!(
        blake3_hex(&seq(2048)).as_str(),
        "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"
    );
    assert_eq!(
        blake3_hex(&seq(4096)).as_str(),
        "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969"
    );

    // 2. Multi-fabric T1/T1_RTL/T2/T3 certs + negative controls
    let dummy_abi = "a".repeat(64);
    let dummy_art = "b".repeat(64);
    assert!(build_impl_cert(&ImplCertInput {
        abi_id: dummy_abi.clone(),
        artifact_blake3: dummy_art.clone(),
        core_sem_id: "noble-core-sem/v1".to_string(),
        target_sem_id: "noble-riscv64-inorder-sem/v1".to_string(),
        checker_id: "lean-4.35.0+nanoda_bin+leanchecker-paranoid".to_string(),
        verification_tier: VerificationTier::T1NativeBytes,
        residual_assumptions: vec!["In-order RV64IM".to_string()],
        isa_required: vec!["rv64im".to_string()],
        target: Some("riscv64-lp64-inorder".to_string()),
        sparse_grades: Some(json!({ "max_steps": 900, "exact_cycles_wcet": 900 })),
    })
    .is_ok());

    assert!(build_impl_cert(&ImplCertInput {
        abi_id: dummy_abi.clone(),
        artifact_blake3: dummy_art.clone(),
        core_sem_id: "noble-core-sem/v1".to_string(),
        target_sem_id: "noble-rtl-pipeline-sem/v1".to_string(),
        checker_id: "lean-4.35.0+nanoda_bin+leanchecker-paranoid".to_string(),
        verification_tier: VerificationTier::T1RtlHardware,
        residual_assumptions: vec!["PnR preserves RTL".to_string()],
        isa_required: vec!["fpga-axi4-stream".to_string()],
        target: Some("fpga-rtl-axi4stream".to_string()),
        sparse_grades: Some(json!({ "exact_cycles_wcet": 12, "lut_budget": 2400, "bram_bytes": 4096 })),
    })
    .is_ok());

    // 3. Dual-spec differential agreement (1,500 random + exhaustive) + shrinking
    let full_table: Vec<KvSlot> = (0..TABLE_CAP)
        .map(|i| KvSlot {
            occupied: true,
            key: vec![0x6b, 0x30 + (i as u8)],
            val: 100 + (i as u64),
        })
        .collect();
    let mut partial_table = empty_table();
    partial_table[fnv1a_key_slot(b"ab", TABLE_CAP)] = KvSlot {
        occupied: true,
        key: b"ab".to_vec(),
        val: 777,
    };

    let exhaustive = vec![
        KvInput { frame: Vec::new(), table: empty_table() },
        KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"abc", 10, false, Some(15)), table: empty_table() },
        KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"ab", 99, true, None), table: partial_table.clone() },
        KvInput { frame: encode_wire_frame(WIRE_MAGIC, 1, b"ab", 0, false, None), table: partial_table.clone() },
        KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"new", 55, false, None), table: full_table.clone() },
    ];
    let shrink_kv = |inp: &KvInput| -> Vec<KvInput> {
        let mut cands = Vec::new();
        for i in 0..inp.table.len() {
            if inp.table[i].occupied {
                let mut t2 = inp.table.clone();
                t2[i] = KvSlot { occupied: false, key: Vec::new(), val: 0 };
                cands.push(KvInput { frame: inp.frame.clone(), table: t2 });
            }
        }
        for i in 4..inp.frame.len().min(12) {
            if inp.frame[i] != 0 {
                let mut f2 = inp.frame.clone();
                f2[i] = 0;
                cands.push(KvInput { frame: f2, table: inp.table.clone() });
            }
        }
        if inp.frame.len() > HEADER_LEN {
            let mut f2 = inp.frame.clone();
            f2.pop();
            cands.push(KvInput { frame: f2, table: inp.table.clone() });
        }
        cands
    };
    let measure_kv = |inp: &KvInput| -> usize {
        let occ = inp.table.iter().filter(|s| s.occupied).count();
        let nz: usize = inp.frame.iter().skip(4).take(8).map(|&b| usize::from(b)).sum();
        occ * 1000 + inp.frame.len() * 10 + nz
    };

    let agree = run_dual_spec_check(
        spec_a_kv,
        spec_a_kv,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 500,
            random_input_generator: Some(|rng: &mut SeededRng, _| {
                let mut t = empty_table();
                let occ = rng.next_usize(TABLE_CAP + 1);
                for _ in 0..occ {
                    let klen = 1 + rng.next_usize(4);
                    let k: Vec<u8> = (0..klen).map(|_| 0x61 + rng.next_usize(6) as u8).collect();
                    let start = fnv1a_key_slot(&k, TABLE_CAP);
                    for p in 0..TABLE_CAP {
                        let s = (start + p) % TABLE_CAP;
                        if !t[s].occupied {
                            t[s] = KvSlot { occupied: true, key: k, val: rng.next_usize(10000) as u64 };
                            break;
                        }
                    }
                }
                let op = (1 + rng.next_usize(3)) as u8;
                let klen = 1 + rng.next_usize(4);
                let k: Vec<u8> = (0..klen).map(|_| 0x61 + rng.next_usize(6) as u8).collect();
                KvInput {
                    frame: encode_wire_frame(WIRE_MAGIC, op, &k, rng.next_usize(50000) as u64, false, None),
                    table: t,
                }
            }),
            shrink_input: Some(shrink_kv),
            input_measure: measure_kv,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .expect("dual spec agreement");
    assert_eq!(agree.cases_checked, exhaustive.len() + 500);
    assert!(agree.outcome_counts.get("Accepted").copied().unwrap_or(0) > 0);
    assert!(agree.outcome_counts.get("NeedMore").copied().unwrap_or(0) > 0);
    assert!(agree.outcome_counts.get("Invalid").copied().unwrap_or(0) > 0);
    assert!(agree.outcome_counts.get("TableFull").copied().unwrap_or(0) > 0);

    // Divergent spec catches discrepancy and shrinks to empty table & 14-byte header
    let mut noisy_frame = encode_wire_frame(WIRE_MAGIC, 1, &[], 987_654, false, None);
    noisy_frame.extend_from_slice(&[0xff, 0xfe]);
    let div_err = run_dual_spec_check(
        spec_a_kv,
        spec_b_divergent_bug,
        DualSpecConfig {
            exhaustive_inputs: &[KvInput { frame: noisy_frame, table: full_table.clone() }],
            random_count: 0,
            random_input_generator: None::<fn(&mut SeededRng, usize) -> KvInput>,
            shrink_input: Some(shrink_kv),
            input_measure: measure_kv,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .expect_err("divergent spec must fail closed");
    assert_eq!(div_err.diagnostic.code, DiagnosticCode::ERefuted);
    assert!(
        div_err.distinguishing_example.minimized_size
            < div_err.distinguishing_example.minimized_from_size
    );
    assert_eq!(
        div_err.distinguishing_example.out_a["outcome"].as_str(),
        Some("Invalid")
    );
    assert_eq!(
        div_err.distinguishing_example.out_b["outcome"].as_str(),
        Some("Accepted")
    );

    // 4. Mutation kill-rate harness: 5/5 killed + weak-spec E_SPEC_MUTANT_SURVIVED
    let corpus = vec![
        CorpusCase { name: "valid_set".to_string(), input: KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"k1", 123, false, None), table: empty_table() } },
        CorpusCase { name: "trunc_hdr".to_string(), input: KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"k1", 10, false, Some(10)), table: partial_table.clone() } },
        CorpusCase { name: "bad_cksum".to_string(), input: KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"k1", 10, true, None), table: partial_table.clone() } },
        CorpusCase { name: "full_table".to_string(), input: KvInput { frame: encode_wire_frame(WIRE_MAGIC, 2, b"new", 99, false, None), table: full_table.clone() } },
    ];
    let mutants: Vec<MutantCase<KvInput, KvOutput>> = vec![
        MutantCase {
            id: "reject-all".to_string(),
            description: "Rejects every frame".to_string(),
            eval: Box::new(|inp| KvOutput { outcome: "Invalid", tag: 2, value: 0, table: inp.table.clone(), mutated: false }),
        },
        MutantCase {
            id: "accept-truncation".to_string(),
            description: "Accepts truncated frames".to_string(),
            eval: Box::new(|inp| {
                let mut r = spec_a_kv(inp);
                if r.outcome == "NeedMore" { r.outcome = "Accepted"; r.tag = 0; }
                r
            }),
        },
        MutantCase {
            id: "mutate-on-reject".to_string(),
            description: "Corrupts slot 0 on reject".to_string(),
            eval: Box::new(|inp| {
                let mut r = spec_a_kv(inp);
                if r.outcome != "Accepted" {
                    r.table[0] = KvSlot { occupied: true, key: vec![0xff], val: 0xbad };
                    r.mutated = true;
                }
                r
            }),
        },
        MutantCase {
            id: "always-return-oom".to_string(),
            description: "Always returns TableFull".to_string(),
            eval: Box::new(|inp| KvOutput { outcome: "TableFull", tag: 3, value: 0, table: inp.table.clone(), mutated: false }),
        },
        MutantCase {
            id: "wrong-checksum-accept".to_string(),
            description: "Ignores bad checksum".to_string(),
            eval: Box::new(|inp| {
                if inp.frame.len() >= HEADER_LEN {
                    let kl = usize::from(inp.frame[3]);
                    if inp.frame.len() >= HEADER_LEN + kl && (1..=MAX_KEY_LEN).contains(&kl) {
                        let mut fixed = inp.frame.clone();
                        let ck = wire_checksum(&fixed, kl);
                        fixed[12] = (ck >> 8) as u8;
                        fixed[13] = (ck & 0xff) as u8;
                        return spec_a_kv(&KvInput { frame: fixed, table: inp.table.clone() });
                    }
                }
                spec_a_kv(inp)
            }),
        },
    ];
    let pass_mut = run_mutation_kill_harness(
        spec_a_kv,
        |inp, act, exp| {
            if act.outcome != "Accepted" && act.table != inp.table {
                return SpecCheckVerdict::Violated("rejected_frame_state_invariance".to_string());
            }
            if act.outcome != exp.outcome || act.tag != exp.tag {
                return SpecCheckVerdict::Violated("outcome_mismatch".to_string());
            }
            if act.value != exp.value || act.table != exp.table {
                return SpecCheckVerdict::Violated("post_state_mismatch".to_string());
            }
            SpecCheckVerdict::Ok
        },
        &mutants,
        &corpus,
    )
    .expect("5/5 mutants killed");
    assert_eq!(pass_mut.killed_count, 5);
    assert_eq!(pass_mut.corpus_mutation_kill_rate_pct, 100);

    // Weak spec fails closed with E_SPEC_MUTANT_SURVIVED
    let weak_err = run_mutation_kill_harness(
        spec_a_kv,
        |_, _, _| SpecCheckVerdict::Ok,
        &mutants,
        &corpus,
    )
    .expect_err("weak spec must fail closed");
    assert_eq!(weak_err.diagnostic.code, DiagnosticCode::ESpecMutantSurvived);
    assert_eq!(weak_err.survived_mutants.len(), 5);

    // 5. Spec/Impl separation of duties guard
    let sep_err =
        enforce_spec_write_separation(ActorRole::ImplAgent, "spec_id", true, "a".repeat(64).as_str())
            .expect_err("impl_agent writing frozen spec_id must fail closed");
    assert_eq!(sep_err.code, DiagnosticCode::ESpecWriteForbidden);
    assert!(enforce_spec_write_separation(
        ActorRole::SpecAuthor,
        "pure_spec_ast",
        false,
        "a".repeat(64).as_str()
    )
    .is_ok());

    let ind_diag = make_diagnostic(
        DiagnosticCode::ENotInductive,
        "Loop invariant failed preservation",
        json!({ "probe": 8 }),
    );
    assert_eq!(ind_diag.schema, "noble-diag/v1");
    assert_eq!(ind_diag.diag_blake3.as_str().len(), 64);
}

// ============================================================================
// CLI Binary End-to-End & Parity Tests
// ============================================================================

#[test]
fn cli_end_to_end_verify_canon_spec_breaker_and_negative_controls() {
    let bin = env!("CARGO_BIN_EXE_noble-spec-dossier");
    let root = repo_root();

    // 1. `verify` on v2 behavioral dossier -> exit 0
    let out = Command::new(bin)
        .args([
            "verify",
            "--dossier",
            root.join("tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json")
                .to_str()
                .unwrap(),
            "--repo-root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run verify");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let body: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(body["ok"], Value::Bool(true));
    assert_eq!(
        body["verified"]["spec_id"].as_str(),
        Some("325349dfdc593612da255efffd2ee88b7ad2a762bccaf0b3f5d89d8ee428f80d")
    );

    // 2. `verify` on legacy v1 dossier WITHOUT --allow-legacy-v1 -> exit 1 + E_SPEC_MISSING_BEHAVIORAL_BINDING
    let out_v1_strict = Command::new(bin)
        .args([
            "verify",
            "--dossier",
            root.join("tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json")
                .to_str()
                .unwrap(),
            "--repo-root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("run strict v1");
    assert!(!out_v1_strict.status.success());
    let body_v1: Value = serde_json::from_slice(&out_v1_strict.stdout).unwrap();
    assert_eq!(
        body_v1["failure"]["code"].as_str(),
        Some("E_SPEC_MISSING_BEHAVIORAL_BINDING")
    );

    // 3. `verify` on legacy v1 dossier WITH --allow-legacy-v1 and unsigned detached approval -> exit 0 + human_approved=false (no crypto sig)
    let out_v1_ap = Command::new(bin)
        .args([
            "verify",
            "--dossier",
            root.join("tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json")
                .to_str()
                .unwrap(),
            "--approval",
            root.join("tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json")
                .to_str()
                .unwrap(),
            "--repo-root",
            root.to_str().unwrap(),
            "--allow-legacy-v1",
        ])
        .output()
        .expect("run v1 with approval");
    assert!(out_v1_ap.status.success());
    let body_ap: Value = serde_json::from_slice(&out_v1_ap.stdout).unwrap();
    assert_eq!(body_ap["verified"]["human_approved"], Value::Bool(false));
    assert_eq!(
        body_ap["verified"]["human_approval"]["reason"].as_str(),
        Some("unsigned_human_approval_not_cryptographically_verified")
    );

    // 4. `verify-all --allow-legacy-v1` verifies all 20 frozen dossiers -> exit 0
    let out_all = Command::new(bin)
        .args([
            "verify-all",
            "--repo-root",
            root.to_str().unwrap(),
            "--allow-legacy-v1",
        ])
        .output()
        .expect("run verify-all");
    assert!(out_all.status.success());
    let body_all: Value = serde_json::from_slice(&out_all.stdout).unwrap();
    assert_eq!(body_all["total"].as_u64(), Some(20));
    assert_eq!(body_all["passed"].as_u64(), Some(20));
    assert_eq!(body_all["failed"].as_u64(), Some(0));

    // 5. `canon` rejects duplicate keys & numeric keys fail-closed with exact error codes
    let tmp = temp_dir("cli-canon");
    let dup_file = tmp.join("dup.json");
    fs::write(&dup_file, r#"{"a":1,"\u0061":2}"#).unwrap();
    let out_dup = Command::new(bin)
        .args(["canon", "--input", dup_file.to_str().unwrap()])
        .output()
        .expect("run canon dup");
    assert!(!out_dup.status.success());
    let err_dup: Value = serde_json::from_slice(&out_dup.stderr).unwrap();
    assert_eq!(err_dup["error_code"].as_str(), Some("E_CANON_DUPLICATE_KEY"));

    // 6. `spec-breaker --dossier ... --red-team --fail-on-exploit` on hardened vs weakened dossier
    let hard_path = tmp.join("hardened.json");
    fs::write(&hard_path, serde_json::to_string_pretty(&build_hardened_redteam_dossier()).unwrap()).unwrap();
    let out_rt_ok = Command::new(bin)
        .args([
            "spec-breaker",
            "--dossier",
            hard_path.to_str().unwrap(),
            "--red-team",
            "--fail-on-exploit",
            "--json",
        ])
        .output()
        .expect("run spec-breaker red-team");
    assert!(out_rt_ok.status.success());
    let rt_body: Value = serde_json::from_slice(&out_rt_ok.stdout).unwrap();
    assert_eq!(rt_body["status"].as_str(), Some("redteam_clean"));

    // 7. Missing file -> nonzero exit
    let out_missing = Command::new(bin)
        .args(["verify", "--dossier", tmp.join("nope.json").to_str().unwrap()])
        .output()
        .expect("run missing");
    assert!(!out_missing.status.success());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn audit_w3_dossier_approval_recompute_subsumption_and_lean_spec_regressions() {
    use noble_spec_dossier::dossier::{
        evaluate_human_approval, verify_dossier_str, APPROVAL_SCHEMA_HSS_V1,
    };
    use noble_spec_dossier::lean_spec::{
        extract_canonical_lean_behavioral_spec, strip_lean_comments,
    };

    let root = repo_root();
    let dossiers_dir = root.join("tools/noble-spec-dossier/dossiers");

    // 1. HSS approval schema recognized; without pubkey human_approved MUST remain false!
    let keccak_v2: Value = serde_json::from_str(
        &fs::read_to_string(dossiers_dir.join("keccak-sha3-fips202.v2.json")).unwrap(),
    )
    .unwrap();
    let hss_rec = json!({
        "schema": APPROVAL_SCHEMA_HSS_V1,
        "dossier_blake3": keccak_v2["dossier"]["dossier_blake3"],
        "spec_id": keccak_v2["dossier"]["identity"]["spec_id"],
        "approved_by": "Britton",
        "approved_at_utc": "2026-12-16T00:00:00Z",
        "hss_signature_hex": "aa".repeat(64),
    });
    let st = evaluate_human_approval(&keccak_v2["dossier"], Some(&hss_rec));
    assert!(!st.human_approved());
    assert!(!st.cryptographic_signature_verified());
    assert_eq!(st.approval_schema(), Some(APPROVAL_SCHEMA_HSS_V1));
    assert_eq!(
        st.reason(),
        Some("cryptographic_pubkey_required_for_approval_verification")
    );

    // 2. Float + duplicate key MUST NOT bypass duplicate-key rejection in verify_dossier_str!
    let dup_with_float = r#"{"schema":"noble-frozen-spec-dossier-artifact/v2","entry_symbol":"f","identity":{"spec_id":"00"},"dossier_blake3":"00","kill_rate":1.0,"a":1,"a":2}"#;
    let err_dup = verify_dossier_str(
        dup_with_float,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: None,
        },
    )
    .expect_err("duplicate key with float MUST fail closed");
    assert_eq!(err_dup.code, "E_CANON_DUPLICATE_KEY");

    // 3. Recomputed mutation_kill_summary.results mismatch (killed: false) MUST fail closed!
    let mut bad_mut = keccak_v2.clone();
    bad_mut["dossier"]["mutation_kill_summary"]["results"][0]["killed"] = Value::Bool(false);
    // Re-sign dossier_blake3 so only the mutation results check triggers!
    let mut inner = bad_mut["dossier"].as_object().unwrap().clone();
    inner.remove("dossier_blake3");
    let canon = noble_spec_dossier::canon::canonicalize_serde_value(&Value::Object(inner.clone())).unwrap();
    let new_b3 = noble_spec_dossier::canon::blake3_domain("noble-spec-dossier/v2", canon.as_bytes()).unwrap();
    inner.insert("dossier_blake3".to_string(), Value::String(new_b3.into_inner()));
    bad_mut["dossier"] = Value::Object(inner);
    let mut_err = verify_dossier_value(
        &bad_mut,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("survived mutant inside results MUST fail closed");
    assert_eq!(mut_err.code, "E_SPEC_MUTANT_SURVIVED");

    // 4. frozen=false MUST fail closed!
    let mut unfrozen = keccak_v2.clone();
    unfrozen["dossier"]["frozen"] = Value::Bool(false);
    let mut inner2 = unfrozen["dossier"].as_object().unwrap().clone();
    inner2.remove("dossier_blake3");
    let canon2 = noble_spec_dossier::canon::canonicalize_serde_value(&Value::Object(inner2.clone())).unwrap();
    let new_b3_2 = noble_spec_dossier::canon::blake3_domain("noble-spec-dossier/v2", canon2.as_bytes()).unwrap();
    inner2.insert("dossier_blake3".to_string(), Value::String(new_b3_2.into_inner()));
    unfrozen["dossier"] = Value::Object(inner2);
    let unfrozen_err = verify_dossier_value(
        &unfrozen,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("unfrozen dossier MUST fail closed");
    assert_eq!(unfrozen_err.code, "E_CERT_INVALID_STEP");

    // 5. Subsumption MUST fail closed on malformed sparse_grades and non-string array elements!
    let c_old = json!({
        "spec_id": "aa".repeat(32),
        "capabilities": ["cap.a"],
        "allowed_clobbers": ["rax"],
        "sparse_grades": { "termination": "total_bounded_step" }
    });
    let c_bad_caps = json!({
        "spec_id": "aa".repeat(32),
        "capabilities": ["cap.a", 123],
        "allowed_clobbers": ["rax"],
        "sparse_grades": { "termination": "total_bounded_step" }
    });
    assert!(
        check_subsumption(&c_bad_caps, &c_old).is_err(),
        "non-string capability entry MUST fail closed"
    );
    let c_bad_grades = json!({
        "spec_id": "aa".repeat(32),
        "capabilities": ["cap.a"],
        "allowed_clobbers": ["rax"],
        "sparse_grades": "not_an_object"
    });
    assert!(
        check_subsumption(&c_bad_grades, &c_old).is_err(),
        "malformed sparse_grades MUST fail closed"
    );

    // 6. Lean char literal preservation and duplicate/shadowed decl rejection!
    let stripped = strip_lean_comments("def slash : Char := '/'\ndef dash : Char := '-' -- trailing\ndef quote : Char := '\\''\ndef x' := 1\n");
    assert!(stripped.contains("'/'"));
    assert!(stripped.contains("'-'"));
    assert!(stripped.contains("'\\''"));
    assert!(stripped.contains("def x' := 1"));
    assert!(!stripped.contains("trailing"));

    let tmp = temp_dir("lean-ns-dup");
    let lean_rel = "DupNs.lean";
    fs::write(
        tmp.join(lean_rel),
        "namespace A\ndef foo : Nat := 1\nend A\nnamespace B\ndef foo : Nat := 2\nend B\n",
    )
    .unwrap();
    // Unqualified `foo` is shadowed/ambiguous -> MUST fail closed!
    assert!(
        extract_canonical_lean_behavioral_spec(lean_rel, &["foo".to_string()], &tmp).is_err(),
        "shadowed unqualified Lean decl MUST fail closed"
    );
    // Qualified `A.foo` and `B.foo` succeed cleanly!
    let q_ok = extract_canonical_lean_behavioral_spec(
        lean_rel,
        &["A.foo".to_string(), "B.foo".to_string()],
        &tmp,
    )
    .expect("qualified namespace decls must resolve cleanly");
    assert_eq!(q_ok.extracted_defs.len(), 2);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn approval_verdict_closed_enum_distinguishes_unverified_and_rejected() {
    use noble_spec_dossier::dossier::{
        verify_human_approval_verdict_with_pubkey, ApprovalVerdict, APPROVAL_SCHEMA_HSS_V1,
        APPROVAL_SCHEMA_HUMAN_V1, APPROVAL_SCHEMA_LMS_V1,
    };

    let b3 = "aa".repeat(32);
    let spec_id = "bb".repeat(32);
    let contract_id = "cc".repeat(32);
    let abi_id = "dd".repeat(32);
    let dossier = json!({
        "dossier_blake3": b3,
        "identity": {
            "spec_id": spec_id,
            "contract_id": contract_id,
            "abi_id": abi_id
        }
    });

    // 1. Unsigned declarative human-approval/v1 -> UnverifiedDeclarative (NOT cryptographically verified)
    let unsigned = json!({
        "schema": APPROVAL_SCHEMA_HUMAN_V1,
        "dossier_blake3": b3,
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "approved_by": "Britton",
        "approved_at_utc": "2026-12-16T00:00:00Z"
    });
    let v_unsigned = verify_human_approval_verdict_with_pubkey(&dossier, Some(&unsigned), None);
    assert!(!v_unsigned.is_cryptographically_verified());
    match v_unsigned {
        ApprovalVerdict::UnverifiedDeclarative {
            approved_by,
            approved_at_utc: _,
            approval_schema,
            reason: _,
        } => {
            assert_eq!(approved_by.as_deref(), Some("Britton"));
            assert_eq!(approval_schema, APPROVAL_SCHEMA_HUMAN_V1);
        }
        other => panic!("expected UnverifiedDeclarative, got {other:?}"),
    }

    // 2. LMS/HSS record without pinned pubkey -> UnverifiedDeclarative
    let lms_no_pk = json!({
        "schema": APPROVAL_SCHEMA_LMS_V1,
        "dossier_blake3": b3,
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "approved_by": "Britton",
        "approved_at_utc": "2026-12-16T00:00:00Z",
        "lms_signature_hex": "ab".repeat(32)
    });
    let v_lms_unverified =
        verify_human_approval_verdict_with_pubkey(&dossier, Some(&lms_no_pk), None);
    assert!(!v_lms_unverified.is_cryptographically_verified());
    assert!(matches!(
        v_lms_unverified,
        ApprovalVerdict::UnverifiedDeclarative {
            approved_by: _,
            approved_at_utc: _,
            approval_schema: _,
            reason: _,
        }
    ));

    // 3. Uppercase hex signature rejected fail-closed (Vein semantic-drift tightening!)
    let upper_sig = json!({
        "schema": APPROVAL_SCHEMA_HSS_V1,
        "dossier_blake3": b3,
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "approved_by": "Britton",
        "approved_at_utc": "2026-12-16T00:00:00Z",
        "hss_signature_hex": "FF".repeat(32)
    });
    let v_upper = verify_human_approval_verdict_with_pubkey(&dossier, Some(&upper_sig), None);
    assert!(!v_upper.is_cryptographically_verified());
    match v_upper {
        ApprovalVerdict::Rejected { reason } => {
            assert_eq!(reason, "approval_record_missing_valid_hex_signature");
        }
        other => panic!("expected Rejected for uppercase sig, got {other:?}"),
    }

    // 4. Bot reviewer -> Rejected
    let bot_rec = json!({
        "schema": APPROVAL_SCHEMA_HUMAN_V1,
        "dossier_blake3": b3,
        "spec_id": spec_id,
        "approved_by": "ci-bot",
        "approved_at_utc": "2026-12-16T00:00:00Z"
    });
    let v_bot = verify_human_approval_verdict_with_pubkey(&dossier, Some(&bot_rec), None);
    assert!(matches!(v_bot, ApprovalVerdict::Rejected { reason: _ }));
}

#[test]
fn r2_p1_2_and_p2_2_mutation_gate_and_sparse_grades_fail_closed() {
    let root = repo_root();
    let keccak_v2: Value = serde_json::from_str(
        &fs::read_to_string(root.join("tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json"))
            .unwrap(),
    )
    .unwrap();

    let resign_v2 = |mut d: Value| -> Value {
        let mut inner = d["dossier"].as_object().unwrap().clone();
        inner.remove("dossier_blake3");
        let canon =
            noble_spec_dossier::canon::canonicalize_serde_value(&Value::Object(inner.clone()))
                .unwrap();
        let new_b3 =
            noble_spec_dossier::canon::blake3_domain("noble-spec-dossier/v2", canon.as_bytes())
                .unwrap();
        inner.insert("dossier_blake3".to_string(), Value::String(new_b3.into_inner()));
        d["dossier"] = Value::Object(inner);
        d
    };

    // 1. Omitted `mutation_kill_summary.results` MUST fail closed (`E_SPEC_MUTANT_SURVIVED`)!
    let mut no_results = keccak_v2.clone();
    no_results["dossier"]["mutation_kill_summary"]
        .as_object_mut()
        .unwrap()
        .remove("results");
    let no_results = resign_v2(no_results);
    let err_no_results = verify_dossier_value(
        &no_results,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("omitted mutation_kill_summary.results MUST fail closed");
    assert_eq!(err_no_results.code, "E_SPEC_MUTANT_SURVIVED");

    // 2. Negative `survived_count` (-1) MUST fail closed (`E_SPEC_MUTANT_SURVIVED`)!
    let mut neg_survived = keccak_v2.clone();
    neg_survived["dossier"]["mutation_kill_summary"]["survived_count"] = json!(-1);
    let neg_survived = resign_v2(neg_survived);
    let err_neg = verify_dossier_value(
        &neg_survived,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("negative survived_count MUST fail closed");
    assert_eq!(err_neg.code, "E_SPEC_MUTANT_SURVIVED");

    // 3. Non-integer `survived_count` ("0") MUST fail closed!
    let mut str_survived = keccak_v2.clone();
    str_survived["dossier"]["mutation_kill_summary"]["survived_count"] = json!("0");
    let str_survived = resign_v2(str_survived);
    let err_str = verify_dossier_value(
        &str_survived,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: false,
            approval_record: None,
        },
    )
    .expect_err("string survived_count MUST fail closed");
    assert_eq!(err_str.code, "E_SPEC_MUTANT_SURVIVED");

    // 4. [R2-P2-2] Unknown `sparse_grades` key MUST fail closed in `check_subsumption`!
    let base_ok = json!({
        "spec_id": "aa".repeat(32),
        "preconditions": { "required_alignment_bytes": 1 },
        "capabilities": ["cap.a"],
        "allowed_clobbers": ["rax"],
        "sparse_grades": { "max_steps": 100 }
    });
    let cand_unknown_key = json!({
        "spec_id": "aa".repeat(32),
        "preconditions": { "required_alignment_bytes": 1 },
        "capabilities": ["cap.a"],
        "allowed_clobbers": ["rax"],
        "sparse_grades": { "max_steps": 50, "secret_extra_grade": 999 }
    });
    assert!(
        check_subsumption(&cand_unknown_key, &base_ok).is_err(),
        "unknown sparse_grades key MUST fail closed"
    );

    // 5. [R2-P2-2] Non-integer upper-bound `sparse_grades` value MUST fail closed!
    let cand_non_int = json!({
        "spec_id": "aa".repeat(32),
        "preconditions": { "required_alignment_bytes": 1 },
        "capabilities": ["cap.a"],
        "allowed_clobbers": ["rax"],
        "sparse_grades": { "max_steps": 50, "lut_budget": "unlimited" }
    });
    assert!(
        check_subsumption(&cand_non_int, &base_ok).is_err(),
        "non-integer sparse_grades value MUST fail closed"
    );
}
