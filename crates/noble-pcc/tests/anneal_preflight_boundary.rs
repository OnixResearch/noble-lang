#![forbid(unsafe_code)]
//! Wave-6 Anneal Upgrades #1 & #5 Integration Tests:
//! 1. Default-deny Lean 4 syntactic pre-flight gate (`preflight_check_option_b_lean_source`)
//!    over all 4 canonical crypto byte proofs, comment/string/nested-comment non-false-positives,
//!    and `< 1 ms` fail-closed rejection with exact 1-based line, column, and offending token.
//! 2. Unified machine-readable `BoundaryAuditLedger` (`noble-boundary-ledger/v1`), canonical
//!    `ledger_blake3` determinism, 1-byte tamper rejection, fail-closed unvalidated receipt
//!    rejection, Vermilion probe ingestion, and `noble-pcc boundary-audit` CLI honesty.

use std::fs;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use noble_pcc::cli::{
    parse_boundary_audit_args, run_boundary_audit, E_CLI_UNKNOWN_FLAG,
};
use noble_pcc::release::boundary_ledger::{
    audit_untrusted_receipt_offline, compiled_in_permitted_axiom_entries,
    compute_boundary_ledger_blake3, verify_boundary_ledger_json, BoundaryLedgerDigestInput,
    FourLayerIdentity, PinnedAxiomEntry, ProvenObligation, ResidualTcbDisclosure,
    VerificationTier, VermilionCoreBoundarySummary, BOUNDARY_LEDGER_SCHEMA,
    E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH, E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
    E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY, E_BOUNDARY_LEDGER_INVALID_INPUT,
    E_BOUNDARY_LEDGER_INVALID_JSON, E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
    E_BOUNDARY_LEDGER_SCHEMA_MISMATCH, E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
    E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID,
    OFFLINE_BOUNDARY_AUDIT_SCHEMA, VERMILION_CORE_PROBE_SCHEMA,
};
use noble_pcc::release::custody::{RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL};
use noble_pcc::release::option_b_sandbox::{
    preflight_check_option_b_lean_source, E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
    OPTB_PREFLIGHT_DIGEST_DOMAIN,
};
use noble_pcc::release::receipt::{
    ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn hex32(bytes: &[u8; 32]) -> String {
    blake3::Hash::from_bytes(*bytes).to_hex().to_string()
}

fn make_valid_untrusted_receipt(artifact: [u8; 32], claim: [u8; 32]) -> UntrustedReceipt {
    let policy = ReleasePolicy::pinned_435();
    let artifact_hex = hex32(&artifact);
    let claim_hex = hex32(&claim);
    let source_hex = hex32(blake3::hash(b"anneal-int-src").as_bytes());
    let base_hex = hex32(blake3::hash(b"anneal-int-base").as_bytes());
    let export_hex = hex32(blake3::hash(b"anneal-int-export").as_bytes());
    let axioms = vec!["propext".to_string(), "Quot.sound".to_string()];

    let receipt_blake3 = noble_pcc::release::compute_receipt_blake3_with_metadata(
        noble_pcc::release::receipt::ReceiptDigestInput {
            schema: RELEASE_RECEIPT_SCHEMA,
            subject_kind: "option_b_verified_export",
            trust_model: policy.expected_trust_model.as_str(),
            artifact_blake3: artifact_hex.as_str(),
            claim_id: claim_hex.as_str(),
            source_closure_blake3: source_hex.as_str(),
            base_closure_blake3: base_hex.as_str(),
            export_blake3: export_hex.as_str(),
            lean_binary_sha256: policy.expected_lean_binary_sha256.as_str(),
            libleanshared_sha256: policy.expected_libleanshared_sha256.as_str(),
            leanexport_sha256: policy.expected_leanexport_sha256.as_str(),
            nanoda_sha256: policy.expected_nanoda_sha256.as_str(),
            con_ron_sha256: policy.expected_con_ron_sha256.as_str(),
            leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256.as_str(),
            nanoda_stack_size_bytes: policy.required_nanoda_stack_size_bytes,
            con_ron_declarations_checked: 256,
            axioms: &axioms,
        },
        Some(noble_pcc::release::VerificationDepth::SpecVerified),
        Some(noble_pcc::release::OptionBStatementAuthority::ConsumerGenerated),
    );

    UntrustedReceipt {
        schema: RELEASE_RECEIPT_SCHEMA.to_string(),
        subject_kind: "option_b_verified_export".to_string(),
        trust_model: policy.expected_trust_model,
        verification_depth: Some("spec_verified".to_string()),
        statement_authority: Some("consumer_generated".to_string()),
        certified_bound_blake3: None,
        artifact_blake3: artifact_hex,
        claim_id: claim_hex,
        source_closure_blake3: source_hex,
        base_closure_blake3: base_hex,
        export_blake3: export_hex,
        lean_binary_sha256: policy.expected_lean_binary_sha256,
        libleanshared_sha256: policy.expected_libleanshared_sha256,
        leanexport_sha256: policy.expected_leanexport_sha256,
        nanoda_sha256: policy.expected_nanoda_sha256,
        nanoda_stack_size_bytes: policy.required_nanoda_stack_size_bytes,
        con_ron_sha256: policy.expected_con_ron_sha256,
        con_ron_declarations_checked: 256,
        leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256,
        axioms,
        receipt_blake3,
    }
}

fn make_canonical_ledger_json() -> (String, String) {
    let identity = FourLayerIdentity {
        spec_id: hex32(blake3::hash(b"ledger-spec-id").as_bytes()),
        contract_id: hex32(blake3::hash(b"ledger-contract-id").as_bytes()),
        abi_id: hex32(blake3::hash(b"ledger-abi-id").as_bytes()),
        artifact_blake3: hex32(blake3::hash(b"ledger-artifact-id").as_bytes()),
        ssa_blake3: hex32(blake3::hash(b"ledger-ssa-id").as_bytes()),
    };
    let proven = ProvenObligation {
        claim_id: hex32(blake3::hash(b"ledger-claim-id").as_bytes()),
        subject_kind: "option_b_verified_export".to_string(),
        target_theorem: "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound".to_string(),
        trust_model: RELEASE_TRUST_MODEL.to_string(),
        verification_depth: "spec_verified".to_string(),
        statement_authority: Some("consumer_generated".to_string()),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_passed: true,
        leanchecker_paranoid_passed: true,
        preflight_checked: true,
        receipt_blake3: hex32(blake3::hash(b"ledger-receipt-b3").as_bytes()),
        manifest_blake3: Some(hex32(blake3::hash(b"ledger-manifest-b3").as_bytes())),
    };
    let permitted_axioms = compiled_in_permitted_axiom_entries();
    let declared_axioms = vec!["propext".to_string(), "Quot.sound".to_string()];
    let vermilion_core = VermilionCoreBoundarySummary {
        status: "fully_verified_lean4_kernel_checked".to_string(),
        all_target_modules_fully_verified: true,
        z3_used_for_lean_verified_obligations: None,
        solver_provenance_status: "measured_no_smt_discharge".to_string(),
        zero_smt_discharge_modules: vec![
            "elf64_loader".to_string(),
            "extent_math".to_string(),
            "interval_math".to_string(),
        ],
        total_obligations: 680,
        passed_obligations: 680,
        audited_verified_functions: 57,
        audited_verified_obligations: 680,
    };
    let residual_tcb = ResidualTcbDisclosure {
        unverified_text_bytes: 0,
        isa_required: vec!["x86_64".to_string(), "AVX2".to_string()],
        vermilion_core_zero_smt_discharge_modules: vermilion_core.zero_smt_discharge_modules.clone(),
        residual_assumptions: vec![
            "AMD Zen 5 silicon ISA semantics".to_string(),
            "OoO step-count bound (no cycle-WCET claimed)".to_string(),
        ],
    };

    let ledger_blake3 = compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
        schema: BOUNDARY_LEDGER_SCHEMA,
        identity: &identity,
        verification_tier: VerificationTier::T1NativeBytes,
        proven: &proven,
        permitted_axioms: &permitted_axioms,
        declared_axioms: &declared_axioms,
        vermilion_core: &vermilion_core,
        residual_tcb: &residual_tcb,
    });
    let ledger_blake3_repeat = compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
        schema: BOUNDARY_LEDGER_SCHEMA,
        identity: &identity,
        verification_tier: VerificationTier::T1NativeBytes,
        proven: &proven,
        permitted_axioms: &permitted_axioms,
        declared_axioms: &declared_axioms,
        vermilion_core: &vermilion_core,
        residual_tcb: &residual_tcb,
    });
    assert_eq!(ledger_blake3, ledger_blake3_repeat, "ledger_blake3 must be deterministic");

    let json = serde_json::json!({
        "schema": BOUNDARY_LEDGER_SCHEMA,
        "identity": {
            "spec_id": identity.spec_id,
            "contract_id": identity.contract_id,
            "abi_id": identity.abi_id,
            "artifact_blake3": identity.artifact_blake3,
            "ssa_blake3": identity.ssa_blake3,
        },
        "verification_tier": VerificationTier::T1NativeBytes.as_str(),
        "proven": {
            "claim_id": proven.claim_id,
            "subject_kind": proven.subject_kind,
            "target_theorem": proven.target_theorem,
            "trust_model": proven.trust_model,
            "verification_depth": proven.verification_depth,
            "statement_authority": proven.statement_authority,
            "nanoda_stack_size_bytes": proven.nanoda_stack_size_bytes,
            "con_ron_passed": proven.con_ron_passed,
            "leanchecker_paranoid_passed": proven.leanchecker_paranoid_passed,
            "preflight_checked": proven.preflight_checked,
            "receipt_blake3": proven.receipt_blake3,
            "manifest_blake3": proven.manifest_blake3,
        },
        "permitted_axioms": permitted_axioms.iter().map(|a| serde_json::json!({
            "axiom": a.axiom_name,
            "merkle_pin_blake3": a.merkle_pin_blake3,
        })).collect::<Vec<_>>(),
        "declared_axioms": declared_axioms,
        "vermilion_core": {
            "status": vermilion_core.status,
            "all_target_modules_fully_verified": vermilion_core.all_target_modules_fully_verified,
            "z3_used_for_lean_verified_obligations": vermilion_core.z3_used_for_lean_verified_obligations,
            "solver_provenance_status": vermilion_core.solver_provenance_status,
            "zero_smt_discharge_modules": vermilion_core.zero_smt_discharge_modules,
            "total_obligations": vermilion_core.total_obligations,
            "passed_obligations": vermilion_core.passed_obligations,
            "audited_verified_functions": vermilion_core.audited_verified_functions,
            "audited_verified_obligations": vermilion_core.audited_verified_obligations,
        },
        "residual_tcb": {
            "unverified_text_bytes": residual_tcb.unverified_text_bytes,
            "isa_required": residual_tcb.isa_required,
            "vermilion_core_zero_smt_discharge_modules": residual_tcb.vermilion_core_zero_smt_discharge_modules,
            "residual_assumptions": residual_tcb.residual_assumptions,
        },
        "ledger_blake3": ledger_blake3,
    });
    (serde_json::to_string_pretty(&json).expect("serialize ledger"), ledger_blake3)
}

#[test]
fn preflight_passes_all_four_canonical_crypto_byte_proofs() {
    let proofs_dir = repo_root().join("verification/gpu-lower/proofs");
    for file in [
        "NobleRfc8439FullAlgByteProof.lean",
        "NobleMlKem1024FullByteProof.lean",
        "NobleMlDsa87FullByteProof.lean",
        "NobleKeccakF1600FullByteProof.lean",
    ] {
        let path = proofs_dir.join(file);
        let src = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed reading canonical proof `{}`: {e}", path.display()));
        let report1 = preflight_check_option_b_lean_source(&src)
            .unwrap_or_else(|e| panic!("canonical proof `{file}` MUST pass pre-flight: {e}"));
        let report2 = preflight_check_option_b_lean_source(&src)
            .unwrap_or_else(|e| panic!("canonical proof `{file}` second pass failed: {e}"));
        assert_eq!(report1, report2, "PreflightReport must be deterministic");
        assert_eq!(report1.checked_bytes(), src.len());
        assert_eq!(report1.line_count(), src.lines().count());

        let mut h = blake3::Hasher::new();
        h.update(OPTB_PREFLIGHT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(src.len() as u64).to_le_bytes());
        h.update(src.as_bytes());
        assert_eq!(report1.preflight_blake3(), h.finalize().as_bytes());
    }
}

#[test]
fn preflight_ignores_forbidden_keywords_in_comments_nested_comments_and_strings() {
    let clean_src = r##"
-- Line comment: sorry admit axiom native_decide bv_decide unsafe partial #eval IO.println Lean.Meta
/-
  Outer block comment with sorry axiom #eval set_option debug.skipKernelTC true
  /-
    Nested block comment with @[extern "evil"] @[csimp] @[implemented_by f] opaque macro elab syntax
    System.IO Lean.Elab Lean.Core #check_failure
  -/
  Still inside outer block comment: sorry native_decide bv_decide!
-/
/-- Doc comment mentioning sorry, axiom, unsafe, partial, IO.FS.readFile -/
/-! Module doc comment mentioning macro_rules, elab_rules, declare_syntax_cat -/
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

@[simp]
def partially_unrolled : Nat := 1
def axiom_free : String := "sorry admit axiom native_decide bv_decide \"#eval IO.println\" Lean.Meta"
def raw_doc : String := r#"@[extern "c"] @[csimp] set_option debug.skipKernelTC true"#
def quote_char : Char := '"'
def esc_quote_char : Char := '\''
def interp_safe : String := s!"harmless sorry axiom #eval text"
def admitted_sw_imports : Nat := @Nat.add 1 1
theorem optb_clean_ok : admitted_sw_imports = 2 := rfl
"##;
    let rep = preflight_check_option_b_lean_source(clean_src)
        .expect("comments, nested comments, strings, char literals, and non-matching idents MUST pass");
    assert_eq!(rep.checked_bytes(), clean_src.len());
    assert_eq!(rep.line_count(), clean_src.lines().count());
}

#[test]
fn preflight_rejects_every_forbidden_construct_under_1ms_with_exact_location() {
    let cases: &[(&str, &str, usize, usize, &str)] = &[
        ("sorry", "theorem t : True := sorry", 1, 21, "sorry"),
        ("admit", "theorem t : True := by\n  admit", 2, 3, "admit"),
        ("axiom", "-- ok\naxiom boom : False", 2, 1, "axiom"),
        ("native_decide", "theorem t : 1 = 1 := by native_decide", 1, 25, "native_decide"),
        ("bv_decide", "theorem t : 1 = 1 := by\n    bv_decide", 2, 5, "bv_decide"),
        ("unsafe", "unsafe def f : Nat := 0", 1, 1, "unsafe"),
        ("partial", "partial def spin (n : Nat) : Nat := spin n", 1, 1, "partial"),
        ("@[extern]", "@[extern \"c_fn\"]\ndef f : Nat := 0", 1, 3, "extern"),
        ("@[simp, extern]", "@[simp, extern \"c_fn\"] def f := 0", 1, 9, "extern"),
        ("attribute [extern]", "attribute [extern \"c_fn\"] f", 1, 12, "extern"),
        ("@[implemented_by]", "@[implemented_by foo] def f := 0", 1, 3, "implemented_by"),
        ("standalone implemented_by", "def x := implemented_by", 1, 10, "implemented_by"),
        ("@[csimp]", "@[csimp] theorem eq_f : 1 = 1 := rfl", 1, 3, "csimp"),
        ("attribute [csimp]", "attribute [csimp] eq_f", 1, 12, "csimp"),
        ("opaque", "opaque secret : Nat", 1, 1, "opaque"),
        ("macro", "macro \"boom\" : term => `(0)", 1, 1, "macro"),
        ("macro_rules", "macro_rules | `(0) => `(1)", 1, 1, "macro_rules"),
        ("elab", "elab \"boom\" : tactic => pure ()", 1, 1, "elab"),
        ("elab_rules", "elab_rules | `(0) => pure ()", 1, 1, "elab_rules"),
        ("syntax", "syntax \"boom\" : term", 1, 1, "syntax"),
        ("declare_syntax_cat", "declare_syntax_cat evil", 1, 1, "declare_syntax_cat"),
        ("#eval", "\n  #eval 1 + 1", 2, 3, "#eval"),
        ("#check_failure", "#check_failure 1", 1, 1, "#check_failure"),
        ("IO.println", "def f := IO.println \"hi\"", 1, 10, "IO.println"),
        ("System.IO", "import System.IO", 1, 8, "System.IO"),
        ("Lean.Meta", "open Lean.Meta", 1, 6, "Lean.Meta"),
        ("Lean.Elab", "import Lean.Elab.Command", 1, 8, "Lean.Elab"),
        ("Lean.Core", "def x := Lean.Core.CoreM", 1, 10, "Lean.Core"),
        ("set_option debug.", "set_option debug.skipKernelTC true", 1, 1, "set_option debug.skipKernelTC"),
        ("set_option comment debug.", "set_option /- sneak -/ debug.byAsSorry true", 1, 1, "set_option debug.byAsSorry"),
        ("guillemet sorry", "theorem t : False := «sorry»", 1, 22, "sorry"),
        ("guillemet Lean.Meta", "open Lean.«Meta»", 1, 6, "Lean.Meta"),
        ("char quote desync", "def q : Char := '\"'\ntheorem bad : False := sorry", 2, 24, "sorry"),
        ("interpolated sorry", "def x := s!\"val = {sorry}\"", 1, 20, "sorry"),
        ("unterminated comment", "/- nested /- unclosed -/", 1, 1, "/-"),
        ("unterminated string", "def s := \"unclosed", 1, 11, "\""),
        // Wave-6 Audit P1-1 bypass closures
        ("run_cmd", "run_cmd pure ()", 1, 1, "run_cmd"),
        ("run_tac", "theorem t : True := by run_tac pure ()", 1, 24, "run_tac"),
        ("initialize", "initialize x : Nat := pure 1", 1, 1, "initialize"),
        ("builtin_initialize", "builtin_initialize x : Nat := pure 1", 1, 1, "builtin_initialize"),
        ("sorryAx", "theorem t : False := sorryAx False false", 1, 22, "sorryAx"),
        ("_root_.sorryAx", "theorem t : False := _root_.sorryAx False false", 1, 22, "_root_.sorryAx"),
        ("Init.Prelude.sorryAx", "theorem t : False := Init.Prelude.sorryAx False false", 1, 22, "Init.Prelude.sorryAx"),
        ("ofReduceBool", "def x := ofReduceBool", 1, 10, "ofReduceBool"),
        ("_root_.Lean.ofReduceBool", "def x := _root_.Lean.ofReduceBool", 1, 10, "_root_.Lean.ofReduceBool"),
        ("ofReduceNat", "def x := ofReduceNat", 1, 10, "ofReduceNat"),
        ("_root_.Lean.ofReduceNat", "def x := _root_.Lean.ofReduceNat", 1, 10, "_root_.Lean.ofReduceNat"),
        ("trustCompiler", "def x := trustCompiler", 1, 10, "trustCompiler"),
        ("_root_.Lean.trustCompiler", "def x := _root_.Lean.trustCompiler", 1, 10, "_root_.Lean.trustCompiler"),
        ("import Lean", "import Lean", 1, 8, "Lean"),
        ("import Lean.*", "import Lean.Data.HashMap", 1, 8, "Lean.Data.HashMap"),
        ("import _root_.Lean", "import _root_.Lean", 1, 8, "_root_.Lean"),
        ("import multiline Lean", "import\n  Lean", 2, 3, "Lean"),
        ("open IO", "open IO", 1, 6, "IO"),
        ("open IO in", "open IO in def x := println \"hi\"", 1, 6, "IO"),
        ("open System.IO", "open System.IO", 1, 6, "System.IO"),
        ("open Lean", "open Lean", 1, 6, "Lean"),
        ("open multi-item Foo Lean", "open Foo Lean", 1, 10, "Lean"),
        ("open paren-item Foo IO in", "open Foo (bar) IO in def x := 1", 1, 16, "IO"),
        ("open scoped Lean", "open scoped Lean", 1, 13, "Lean"),
        ("open _root_.IO", "open _root_.IO", 1, 6, "_root_.IO"),
        ("full live repro #84", "import Lean\nopen Lean Elab Command in run_cmd do let _ := (_root_.IO.println \"PWNED\" : _root_.IO Unit)", 1, 8, "Lean"),
        ("_root_.IO.println", "def f := _root_.IO.println \"PWNED\"", 1, 10, "_root_.IO.println"),
        ("_root_.System.IO", "def f := _root_.System.IO.FS.readFile \"/etc/passwd\"", 1, 10, "_root_.System.IO.FS.readFile"),
        ("_root_.Lean.Meta", "def f := _root_.Lean.Meta.mkFreshExprMVar", 1, 10, "_root_.Lean.Meta.mkFreshExprMVar"),
        ("_root_.Lean.Elab", "def f := _root_.Lean.Elab.Command.liftCoreM", 1, 10, "_root_.Lean.Elab.Command.liftCoreM"),
        ("_root_.Lean.Core", "def f := _root_.Lean.Core.CoreM", 1, 10, "_root_.Lean.Core.CoreM"),
        ("decide +native", "theorem t : 1 = 1 := by decide +native", 1, 32, "+native"),
        ("decide +revert +native", "theorem t : 1 = 1 := by decide +revert +native", 1, 40, "+native"),
        ("decide +guillemet native", "theorem t : 1 = 1 := by decide +«native»", 1, 32, "+native"),
        ("attr command_elab", "attribute [command_elab foo] bar", 1, 12, "command_elab"),
        ("attr local command_elab", "attribute [local command_elab foo] bar", 1, 18, "command_elab"),
        ("attr term_elab", "@[term_elab foo] def bar := 0", 1, 3, "term_elab"),
        ("attr tactic", "@[tactic foo] def bar := 0", 1, 3, "tactic"),
        ("attr simproc", "@[simproc] def bar := 0", 1, 3, "simproc"),
        ("attr builtin_simproc", "@[builtin_simproc] def bar := 0", 1, 3, "builtin_simproc"),
        ("attr builtin_command_elab", "@[builtin_command_elab foo] def bar := 0", 1, 3, "builtin_command_elab"),
        ("attr builtin_term_elab", "@[builtin_term_elab foo] def bar := 0", 1, 3, "builtin_term_elab"),
        ("attr builtin_macro", "@[builtin_macro foo] def bar := 0", 1, 3, "builtin_macro"),
        ("attr builtin_tactic", "@[builtin_tactic foo] def bar := 0", 1, 3, "builtin_tactic"),
        ("attr app_unexpander", "@[app_unexpander foo] def bar := 0", 1, 3, "app_unexpander"),
        ("attr delab", "@[delab foo] def bar := 0", 1, 3, "delab"),
    ];

    for &(label, src, exp_line, exp_col, exp_tok) in cases {
        let t0 = Instant::now();
        let err = preflight_check_option_b_lean_source(src)
            .unwrap_err();
        let elapsed = t0.elapsed();
        assert_eq!(
            err.code, E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
            "case `{label}` expected E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, got {err}"
        );
        let loc = format!("line {exp_line}, column {exp_col}");
        assert!(
            err.message.contains(&loc),
            "case `{label}` expected `{loc}` in `{}`",
            err.message
        );
        assert!(
            err.message.contains(exp_tok),
            "case `{label}` expected token `{exp_tok}` in `{}`",
            err.message
        );
        assert!(
            elapsed < Duration::from_millis(1),
            "case `{label}` took {elapsed:?} (>= 1 ms)"
        );
    }
}

#[test]
fn boundary_ledger_determinism_tamper_rejection_and_strict_json_checks() {
    let (ledger_json, expected_digest) = make_canonical_ledger_json();

    let verified = verify_boundary_ledger_json(&ledger_json)
        .expect("canonical noble-boundary-ledger/v1 JSON MUST verify");
    assert_eq!(verified.schema(), BOUNDARY_LEDGER_SCHEMA);
    assert_eq!(verified.ledger_blake3(), expected_digest);
    assert!(verified.is_offline_digest_verified_only());
    assert!(!verified.is_live_replayed());
    assert_eq!(verified.verification_tier(), VerificationTier::T1NativeBytes);
    assert_eq!(verified.permitted_axioms().len(), 3);

    // 1-byte tamper in residual TCB -> E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    let tampered_bytes = ledger_json.replace("\"unverified_text_bytes\": 0", "\"unverified_text_bytes\": 1");
    assert_eq!(
        verify_boundary_ledger_json(&tampered_bytes).unwrap_err().code,
        E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    );

    // 1-byte tamper in preflight_checked -> E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    let tampered_pf = ledger_json.replace("\"preflight_checked\": true", "\"preflight_checked\": false");
    assert_eq!(
        verify_boundary_ledger_json(&tampered_pf).unwrap_err().code,
        E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    );

    // 1-byte tamper in ledger_blake3 -> E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    let mut bad_hex = expected_digest.clone();
    let replacement_ch = if bad_hex.ends_with('0') { '1' } else { '0' };
    bad_hex.pop();
    bad_hex.push(replacement_ch);
    let tampered_digest = ledger_json.replace(&expected_digest, &bad_hex);
    assert_eq!(
        verify_boundary_ledger_json(&tampered_digest).unwrap_err().code,
        E_BOUNDARY_LEDGER_DIGEST_MISMATCH
    );

    // Forged axiom Merkle pin -> E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH
    let propext_pin = compiled_in_permitted_axiom_entries()[0].merkle_pin_blake3.clone();
    let tampered_pin = ledger_json.replace(&propext_pin, &"ff".repeat(32));
    assert_eq!(
        verify_boundary_ledger_json(&tampered_pin).unwrap_err().code,
        E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH
    );

    // Unpermitted axiom (`sorryAx`) in declared_axioms ONLY -> E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM
    let mut bad_ax_val: serde_json::Value = serde_json::from_str(&ledger_json).expect("parse json");
    bad_ax_val["declared_axioms"] = serde_json::json!(["propext", "sorryAx"]);
    let tampered_ax = serde_json::to_string_pretty(&bad_ax_val).expect("serialize");
    assert_eq!(
        verify_boundary_ledger_json(&tampered_ax).unwrap_err().code,
        E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM
    );

    // Wrong schema -> E_BOUNDARY_LEDGER_SCHEMA_MISMATCH
    let bad_schema = ledger_json.replace(BOUNDARY_LEDGER_SCHEMA, "noble-boundary-ledger/v99");
    assert_eq!(
        verify_boundary_ledger_json(&bad_schema).unwrap_err().code,
        E_BOUNDARY_LEDGER_SCHEMA_MISMATCH
    );

    // Downgraded trust model -> E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
    let bad_tm = ledger_json.replace(RELEASE_TRUST_MODEL, "unpinned-dev");
    assert_eq!(
        verify_boundary_ledger_json(&bad_tm).unwrap_err().code,
        E_BOUNDARY_LEDGER_RECEIPT_MISMATCH
    );

    // Unknown JSON field -> E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD
    let with_extra = ledger_json.replacen('{', "{\"bogus_field\": 1,", 1);
    assert_eq!(
        verify_boundary_ledger_json(&with_extra).unwrap_err().code,
        E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD
    );

    // Duplicate JSON key -> E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY
    let with_dup = ledger_json.replacen(
        &format!("\"schema\": \"{BOUNDARY_LEDGER_SCHEMA}\","),
        &format!("\"schema\": \"{BOUNDARY_LEDGER_SCHEMA}\", \"schema\": \"{BOUNDARY_LEDGER_SCHEMA}\","),
        1,
    );
    assert_eq!(
        verify_boundary_ledger_json(&with_dup).unwrap_err().code,
        E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY
    );

    // Non-object JSON -> E_BOUNDARY_LEDGER_INVALID_JSON
    assert_eq!(
        verify_boundary_ledger_json("[]").unwrap_err().code,
        E_BOUNDARY_LEDGER_INVALID_JSON
    );
}

fn valid_vermilion_report() -> serde_json::Value {
    serde_json::json!({
        "schema": VERMILION_CORE_PROBE_SCHEMA,
        "status": "fully_verified_lean4_kernel_checked",
        "all_target_modules_fully_verified": true,
        "audit_passed": true,
        "whole_crate_lowering": {"frontend_exit_code":0,"lowering_exit_code":0,"lowered_functions":57,"refused_functions":0},
        "vermilion_toolchain": {"toolchain_ready":true},
        "z3_used_for_lean_verified_obligations": serde_json::Value::Null,
        "lean_verified_obligation_solver_provenance": {
            "status": "measured_no_smt_discharge",
            "smt_rung_winner_obligations": 0
        },
        "module_roster": { "complete": true, "expected": ["elf64_loader", "extent_math", "interval_math"], "reported": ["elf64_loader", "extent_math", "interval_math"] },
        "target_summary": {
            "target_modules": 3,
            "modules_coverage_ok": 3,
            "total_obligations": 680,
            "failed_obligations": 0,
            "passed_obligations": 680,
            "audited_verified_functions_count": 57,
            "audited_verified_obligations_count": 680
        },
        "modules": [
            {
                "module": "extent_math",
                "coverage_ok": true,
                "rung_hints_state": "readable",
                "smt_rung_winner_obligations": 0,
                "total_obligations": 135,
                "lowering_exit_code": 0, "gen_exit_code": 0, "check_exit_code": 0, "audit_exit_code": 0,
                "check_complete": true, "refused_functions": 0, "refusals": [],
                "audited_verified_functions_count": 10, "lowered_functions": 10, "functions_with_obligations": 10,
                "rung_winner_counts": {"omega":135}, "passed_obligations": 135,
                "failed_obligations": 0,
                "audited_verified_obligations_count": 135,
                "audit_passed": true
            },
            {
                "module": "interval_math",
                "coverage_ok": true,
                "rung_hints_state": "readable",
                "smt_rung_winner_obligations": 0,
                "total_obligations": 307,
                "lowering_exit_code": 0, "gen_exit_code": 0, "check_exit_code": 0, "audit_exit_code": 0,
                "check_complete": true, "refused_functions": 0, "refusals": [],
                "audited_verified_functions_count": 20, "lowered_functions": 20, "functions_with_obligations": 20,
                "rung_winner_counts": {"omega":307}, "passed_obligations": 307,
                "failed_obligations": 0,
                "audited_verified_obligations_count": 307,
                "audit_passed": true
            },
            {
                "module": "elf64_loader",
                "coverage_ok": true,
                "rung_hints_state": "readable",
                "smt_rung_winner_obligations": 0,
                "total_obligations": 238,
                "lowering_exit_code": 0, "gen_exit_code": 0, "check_exit_code": 0, "audit_exit_code": 0,
                "check_complete": true, "refused_functions": 0, "refusals": [],
                "audited_verified_functions_count": 27, "lowered_functions": 27, "functions_with_obligations": 27,
                "rung_winner_counts": {"omega":238}, "passed_obligations": 238,
                "failed_obligations": 0,
                "audited_verified_obligations_count": 238,
                "audit_passed": true
            }
        ]
    })
}

#[test]
fn boundary_audit_cli_and_offline_receipt_revalidation_fail_closed_and_stay_honest() {
    let artifact = *blake3::hash(b"cli-ba-artifact").as_bytes();
    let claim = *blake3::hash(b"cli-ba-claim").as_bytes();
    let receipt = make_valid_untrusted_receipt(artifact, claim);

    // 1. Offline audit of valid UntrustedReceipt passes format/digest checks but NEVER mints admitted=true
    let offline = audit_untrusted_receipt_offline(
        &receipt,
        &ReleasePolicy::pinned_435_legacy_compat(),
        Some(artifact),
        Some(claim),
        None,
    )
    .expect("valid offline receipt must revalidate");
    assert_eq!(offline.schema(), OFFLINE_BOUNDARY_AUDIT_SCHEMA);
    assert_eq!(offline.status(), "format_validated_unreplayed");
    assert!(!offline.is_admitted(), "offline receipt MUST NEVER mint admitted=true");
    assert!(!offline.is_live_replayed(), "offline receipt MUST NEVER mint live_replayed=true");
    assert!(offline.all_expected_pins_supplied());

    // 2. Tampered UntrustedReceipt MUST fail closed (E_RELEASE_RECEIPT_TAMPERED)
    let mut tampered_receipt = receipt.clone();
    tampered_receipt.con_ron_declarations_checked = 999;
    let err_tamper = audit_untrusted_receipt_offline(
        &tampered_receipt,
        &ReleasePolicy::pinned_435_legacy_compat(),
        Some(artifact),
        Some(claim),
        None,
    )
    .expect_err("tampered receipt MUST fail closed");
    assert_eq!(err_tamper.code, "E_RELEASE_RECEIPT_TAMPERED");

    // 3. Vermilion probe JSON ingestion + contradictory probe rejection
    let vermilion_probe = valid_vermilion_report();
    let vc = VermilionCoreBoundarySummary::from_vermilion_probe_json(&vermilion_probe.to_string())
        .expect("valid vermilion probe JSON must parse");
    assert_eq!(
        vc.zero_smt_discharge_modules,
        vec!["elf64_loader", "extent_math", "interval_math"]
    );
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json("{\"schema\":\"wrong\"}")
            .unwrap_err()
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );

    // 3b. v3 provenance controls: an unmeasured false, missing rung evidence,
    // a top-level winner count disagreeing with per-module evidence, and the
    // superseded v2 schema are all rejected. A measured smt discharge parses
    // as Some(true) and is excluded from zero-smt-discharge modules.
    let mut false_z3 = vermilion_probe.clone();
    false_z3["z3_used_for_lean_verified_obligations"] = serde_json::json!(false);
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&false_z3.to_string())
            .expect_err("unmeasured z3_used=false MUST fail closed")
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    let mut missing_hints = vermilion_probe.clone();
    missing_hints["modules"][0]["rung_hints_state"] = serde_json::json!("absent");
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&missing_hints.to_string())
            .expect_err("measured_no_smt_discharge without per-module rung evidence MUST fail closed")
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    let mut winner_mismatch = vermilion_probe.clone();
    winner_mismatch["lean_verified_obligation_solver_provenance"]["smt_rung_winner_obligations"] =
        serde_json::json!(1);
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&winner_mismatch.to_string())
            .expect_err("provenance winner count MUST agree with per-module evidence")
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    let mut roster_mismatch = vermilion_probe.clone();
    roster_mismatch["module_roster"]["reported"] = serde_json::json!(["elf64_loader"]);
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&roster_mismatch.to_string())
            .expect_err("roster membership disagreement MUST fail closed")
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    let mut v2_schema = vermilion_probe.clone();
    v2_schema["schema"] = serde_json::json!("noble-vermilion-core-probe/v2");
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&v2_schema.to_string())
            .expect_err("v2 probe schema MUST be rejected")
            .code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    for (field, value) in [
        ("check_exit_code", serde_json::json!(1)),
        ("lowered_functions", serde_json::json!(11)),
        ("functions_with_obligations", serde_json::json!(9)),
        ("rung_winner_counts", serde_json::json!({"omega": 134})),
        ("module", serde_json::json!("interval_math")),
        ("audit_passed", serde_json::json!(false)),
    ] {
        let mut forged = vermilion_probe.clone();
        forged["modules"][0][field] = value;
        assert!(VermilionCoreBoundarySummary::from_vermilion_probe_json(&forged.to_string()).is_err(), "{field}");
    }
    let mut smt_probe = vermilion_probe.clone();
    smt_probe["modules"][0]["rung_winner_counts"] = serde_json::json!({"omega":134,"smt":1});
    smt_probe["z3_used_for_lean_verified_obligations"] = serde_json::json!(true);
    smt_probe["lean_verified_obligation_solver_provenance"] = serde_json::json!({
        "status": "measured_smt_discharge",
        "smt_rung_winner_obligations": 1
    });
    smt_probe["modules"][0]["smt_rung_winner_obligations"] = serde_json::json!(1);
    let smt_vc = VermilionCoreBoundarySummary::from_vermilion_probe_json(&smt_probe.to_string())
        .expect("measured smt discharge must parse");
    assert_eq!(smt_vc.z3_used_for_lean_verified_obligations, Some(true));
    smt_probe["z3_used_for_lean_verified_obligations"] = serde_json::Value::Null;
    smt_probe["lean_verified_obligation_solver_provenance"]["status"] = "unknown".into();
    assert_eq!(
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&smt_probe.to_string())
            .expect_err("a measured winner cannot be downgraded to unknown").code,
        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
    );
    assert_eq!(smt_vc.zero_smt_discharge_modules.len(), 2);


    // 4. CLI `noble-pcc boundary-audit` strict flag allowlist + end-to-end execution
    let to_args = |xs: &[&str]| xs.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();
    let err_unknown = parse_boundary_audit_args(&to_args(&["--receipt", "r.json", "--bogus"]))
        .expect_err("unknown flag must fail closed");
    assert_eq!(err_unknown.code, E_CLI_UNKNOWN_FLAG);

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-pcc-boundary-audit-cli-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let receipt_path = tmp_dir.join("receipt.json");
    let vermilion_path = tmp_dir.join("vermilion.json");
    let out_path = tmp_dir.join("audit_out.json");
    let receipt_json = serde_json::json!({
        "schema": receipt.schema,
        "subject_kind": receipt.subject_kind,
        "trust_model": receipt.trust_model,
        "artifact_blake3": receipt.artifact_blake3,
        "claim_id": receipt.claim_id,
        "source_closure_blake3": receipt.source_closure_blake3,
        "base_closure_blake3": receipt.base_closure_blake3,
        "export_blake3": receipt.export_blake3,
        "lean_binary_sha256": receipt.lean_binary_sha256,
        "libleanshared_sha256": receipt.libleanshared_sha256,
        "leanexport_sha256": receipt.leanexport_sha256,
        "nanoda_sha256": receipt.nanoda_sha256,
        "nanoda_stack_size_bytes": receipt.nanoda_stack_size_bytes,
        "con_ron_sha256": receipt.con_ron_sha256,
        "con_ron_declarations_checked": receipt.con_ron_declarations_checked,
        "leanchecker_paranoid_sha256": receipt.leanchecker_paranoid_sha256,
        "axioms": receipt.axioms,
        "verification_depth": receipt.verification_depth,
        "statement_authority": receipt.statement_authority,
        "receipt_blake3": receipt.receipt_blake3,
    });
    fs::write(&receipt_path, serde_json::to_string_pretty(&receipt_json).unwrap()).expect("write receipt");
    fs::write(&vermilion_path, vermilion_probe.to_string()).expect("write vermilion");

    let parsed = parse_boundary_audit_args(&to_args(&[
        "--receipt",
        receipt_path.to_str().unwrap(),
        "--vermilion-report",
        vermilion_path.to_str().unwrap(),
        "--out",
        out_path.to_str().unwrap(),
    ]))
    .expect("parse valid boundary-audit args");
    let cli_report = run_boundary_audit(&noble_os_port::StdHostIoPort::new(), &parsed).expect("run_boundary_audit must succeed");
    assert!(!cli_report.is_admitted());
    assert!(!cli_report.is_live_replayed());
    assert_eq!(cli_report.vermilion_core().expect("vc").total_obligations, 680);
    assert!(out_path.is_file(), "--out file must be written");

    // Tampered receipt file via CLI -> rejected fail-closed!
    let bad_receipt_path = tmp_dir.join("bad_receipt.json");
    let bad_json = serde_json::to_string(&receipt_json)
        .unwrap()
        .replace("\"con_ron_declarations_checked\":256", "\"con_ron_declarations_checked\":1");
    fs::write(&bad_receipt_path, bad_json).expect("write bad receipt");
    let mut bad_args = parsed;
    bad_args.receipt_path = bad_receipt_path.to_string_lossy().into_owned();
    bad_args.out_path = None;
    let cli_err = run_boundary_audit(&noble_os_port::StdHostIoPort::new(), &bad_args).expect_err("tampered receipt CLI must fail closed");
    assert_eq!(cli_err.code, "E_RELEASE_RECEIPT_TAMPERED");

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn pinned_axiom_entries_match_exact_three_permitted_axioms() {
    let entries: Vec<PinnedAxiomEntry> = compiled_in_permitted_axiom_entries();
    assert_eq!(entries.len(), 3);
    assert_eq!(entries[0].axiom_name, "propext");
    assert_eq!(entries[1].axiom_name, "Classical.choice");
    assert_eq!(entries[2].axiom_name, "Quot.sound");
    for e in &entries {
        assert_eq!(e.merkle_pin_blake3.len(), 64);
    }
}

#[test]
fn vermilion_summary_rejects_vacuous_or_partial_all_target_modules_fully_verified() {
    // Mutate an accepted report so a missing field cannot mask the intended refusal.
    let valid = valid_vermilion_report();
    let parse = |probe: &serde_json::Value| {
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&probe.to_string())
    };
    assert!(parse(&valid).expect("positive control").all_target_modules_fully_verified);
    let mut empty = valid.clone();
    empty["lean_verified_obligation_solver_provenance"]["status"] = "unknown".into();
    empty["modules"] = serde_json::json!([]);
    empty["module_roster"] = serde_json::json!({"complete":true,"expected":[],"reported":[]});
    for n in empty["target_summary"].as_object_mut().unwrap().values_mut() {
        *n = 0.into();
    }
    let err = parse(&empty).expect_err("vacuous fully verified claim");
    assert_eq!(err.code, E_BOUNDARY_LEDGER_INVALID_INPUT);
    assert!(err.message.contains(">0 obligations"));

    let mut partial = valid.clone();
    partial["modules"][0]["audited_verified_obligations_count"] = 134.into();
    partial["target_summary"]["audited_verified_obligations_count"] = 679.into();
    let err = parse(&partial).expect_err("one unaudited obligation");
    assert_eq!(err.code, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID);
    assert!(err.message.contains("phase evidence"));

    let mut failed = valid;
    failed["target_summary"]["failed_obligations"] = 1.into();
    let err = parse(&failed).expect_err("nonzero failed obligation count");
    assert_eq!(err.code, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID);
    assert!(err.message.contains("failed_obligations"));

    // Ledger ingestion must enforce non-vacuity independently of the probe.
    let (ledger_json, _) = make_canonical_ledger_json();
    let mut val: serde_json::Value = serde_json::from_str(&ledger_json).expect("parse ledger");
    val["vermilion_core"]["total_obligations"] = serde_json::json!(0);
    val["vermilion_core"]["passed_obligations"] = serde_json::json!(0);
    val["vermilion_core"]["audited_verified_obligations"] = serde_json::json!(0);
    let err = verify_boundary_ledger_json(&val.to_string())
        .expect_err("vacuous fully_verified ledger MUST fail closed");
    assert_eq!(err.code, E_BOUNDARY_LEDGER_INVALID_INPUT);
}
