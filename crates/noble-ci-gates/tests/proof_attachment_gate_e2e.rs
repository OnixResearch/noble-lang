#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use noble_ci_gates::proof_attachment_gate::{
    check_proof_attachment, check_proof_attachment_with_ledger, is_verified_verus_witness_in_file,
    MigratedTestProofEntry, ProofKind, UnitTestProofLedger, UNIT_TEST_PROOF_LEDGER_SCHEMA,
};
use noble_ci_gates::source_strip::{
    mask_lean_noncode, mask_rust_noncode, strip_comments, CommentSyntax, StringMaskMode,
};
use noble_ci_gates::tcb_rule_ledger::{symbol_exists_in_file, test_exists_in_file};
use noble_ci_gates::{create_private_temp_dir, find_repo_root, remove_dir_all_checked};

struct TempWorkspace {
    root: PathBuf,
}

impl TempWorkspace {
    fn new(prefix: &str) -> Self {
        let root = create_private_temp_dir(prefix).expect("create temp workspace");
        Self { root }
    }

    fn write(&self, rel: &str, content: &str) {
        let full = self.root.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write fixture file");
    }

    fn write_ledger(&self, ledger: &UnitTestProofLedger) -> PathBuf {
        let path = self.root.join("docs/unit-test-proof-ledger.json");
        let json = serde_json::to_string_pretty(ledger).expect("serialize ledger");
        self.write("docs/unit-test-proof-ledger.json", &json);
        path
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = remove_dir_all_checked(&self.root);
    }
}

const CLEAN_VERUS_CORE_RS: &str = r#"
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool {
    x <= limit
}

pub proof fn witness_in_bounds()
    ensures
        spec_in_bounds(0u64, 10u64),
        !spec_in_bounds(11u64, 10u64),
{
}

}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_in_bounds(x, limit),
    )
)]
pub fn check_in_bounds(x: u64, limit: u64) -> bool {
    x <= limit
}
"#;

const CLEAN_PROD_CALLER_RS: &str = r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    check_in_bounds(x, limit)
}
"#;

fn make_base_fixture(prefix: &str) -> (TempWorkspace, UnitTestProofLedger) {
    let ws = TempWorkspace::new(prefix);
    ws.write("crates/demo-core/src/lib.rs", CLEAN_VERUS_CORE_RS);
    ws.write("crates/demo-app/src/lib.rs", CLEAN_PROD_CALLER_RS);
    let ledger = UnitTestProofLedger {
        schema: UNIT_TEST_PROOF_LEDGER_SCHEMA.to_string(),
        max_src_unit_tests: 0,
        verus_crates: vec!["crates/demo-core".to_string()],
        entries: vec![MigratedTestProofEntry {
            original_crate: "demo-app".to_string(),
            original_file: "crates/demo-app/src/lib.rs".to_string(),
            original_test_name: "bounds_check_works".to_string(),
            proof_kind: ProofKind::VerusAttached,
            verus_file: Some("crates/demo-core/src/lib.rs".to_string()),
            verus_witness_file: None,
            verus_prod_fns: vec!["check_in_bounds".to_string()],
            verus_witness_fns: vec!["witness_in_bounds".to_string()],
            prod_caller_files: vec!["crates/demo-app/src/lib.rs".to_string()],
            lean_file: None,
            lean_theorems: vec![],
            io_integration_file: None,
            io_integration_test: None,
        }],
    };
    (ws, ledger)
}

#[test]
fn positive_real_repo_passes_with_ratchet_core_attached() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = find_repo_root(manifest_dir).expect("locate repo root");
    let report =
        check_proof_attachment(&repo_root).expect("run proof-attachment gate on real repo");
    assert!(
        report.is_clean(),
        "real repo proof-attachment gate must pass cleanly, got findings: {:?}",
        report.findings
    );
    assert!(report.actual_src_unit_tests <= report.max_src_unit_tests);
    assert_eq!(report.verus_crates_audited, 3);
    assert!(report.verus_files_audited >= 30);
    assert!(report.ledger_entries_verified >= 1);
}

#[test]
fn negative_control_1_ratchet_exceeded_fails_closed() {
    let (ws, ledger) = make_base_fixture("proof-gate-neg1-ratchet");
    ws.write(
        "crates/demo-app/src/lib.rs",
        r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    check_in_bounds(x, limit)
}

#[cfg(test)]
mod tests {
    #[test]
    fn rogue_unit_test() {
        assert!(true);
    }
}
"#,
    );
    let ledger_path = ws.write_ledger(&ledger);
    let report = check_proof_attachment_with_ledger(&ws.root, &ledger_path).expect("evaluate");
    assert!(!report.is_clean());
    assert_eq!(report.actual_src_unit_tests, 1);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_UNIT_TEST_RATCHET_EXCEEDED"),
        "expected E_UNIT_TEST_RATCHET_EXCEEDED, got: {:?}",
        report.findings
    );
}

#[test]
fn negative_control_2_cheat_detected_on_assume_and_external_body() {
    // 2a: injected `assume(...)`
    let (ws_a, ledger_a) = make_base_fixture("proof-gate-neg2a-assume");
    ws_a.write(
        "crates/demo-core/src/lib.rs",
        r#"
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
pub proof fn witness_in_bounds()
    ensures spec_in_bounds(0u64, 10u64),
{
    assume(false);
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_in_bounds(x, limit)))]
pub fn check_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
"#,
    );
    let lp_a = ws_a.write_ledger(&ledger_a);
    let rep_a = check_proof_attachment_with_ledger(&ws_a.root, &lp_a).expect("evaluate assume");
    assert!(!rep_a.is_clean());
    assert!(
        rep_a
            .findings
            .iter()
            .any(|f| f.code == "E_PROOF_CHEAT_DETECTED"),
        "expected E_PROOF_CHEAT_DETECTED for assume, got: {:?}",
        rep_a.findings
    );

    // 2b: injected `external_body`
    let (ws_b, ledger_b) = make_base_fixture("proof-gate-neg2b-extbody");
    ws_b.write(
        "crates/demo-core/src/lib.rs",
        r#"
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
#[verifier::external_body]
pub proof fn witness_in_bounds()
    ensures spec_in_bounds(0u64, 10u64),
{}
}
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_in_bounds(x, limit)))]
pub fn check_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
"#,
    );
    let lp_b = ws_b.write_ledger(&ledger_b);
    let rep_b =
        check_proof_attachment_with_ledger(&ws_b.root, &lp_b).expect("evaluate external_body");
    assert!(!rep_b.is_clean());
    assert!(
        rep_b
            .findings
            .iter()
            .any(|f| f.code == "E_PROOF_CHEAT_DETECTED"),
        "expected E_PROOF_CHEAT_DETECTED for external_body, got: {:?}",
        rep_b.findings
    );
}

#[test]
fn negative_control_3_vacuous_spec_ensures_true_and_requires_false() {
    // 3a: `ensures true`
    let (ws_a, ledger_a) = make_base_fixture("proof-gate-neg3a-ensures-true");
    ws_a.write(
        "crates/demo-core/src/lib.rs",
        r#"
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
pub proof fn witness_in_bounds()
    ensures spec_in_bounds(0u64, 10u64),
{}
}
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures true))]
pub fn check_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
"#,
    );
    let lp_a = ws_a.write_ledger(&ledger_a);
    let rep_a = check_proof_attachment_with_ledger(&ws_a.root, &lp_a).expect("evaluate");
    assert!(!rep_a.is_clean());
    assert!(
        rep_a
            .findings
            .iter()
            .any(|f| f.code == "E_PROOF_VACUOUS_SPEC"),
        "expected E_PROOF_VACUOUS_SPEC for ensures true, got: {:?}",
        rep_a.findings
    );

    // 3b: `requires false`
    let (ws_b, ledger_b) = make_base_fixture("proof-gate-neg3b-requires-false");
    ws_b.write(
        "crates/demo-core/src/lib.rs",
        r#"
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
pub proof fn witness_in_bounds()
    ensures spec_in_bounds(0u64, 10u64),
{}
}
#[cfg_attr(verus_keep_ghost, verus_spec(res => requires false, ensures res <==> spec_in_bounds(x, limit)))]
pub fn check_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
"#,
    );
    let lp_b = ws_b.write_ledger(&ledger_b);
    let rep_b = check_proof_attachment_with_ledger(&ws_b.root, &lp_b).expect("evaluate");
    assert!(!rep_b.is_clean());
    assert!(
        rep_b
            .findings
            .iter()
            .any(|f| f.code == "E_PROOF_VACUOUS_SPEC"),
        "expected E_PROOF_VACUOUS_SPEC for requires false, got: {:?}",
        rep_b.findings
    );
}

#[test]
fn negative_control_4_unattached_witness_not_referencing_prod_or_spec_fn() {
    let (ws, ledger) = make_base_fixture("proof-gate-neg4-unattached");
    ws.write(
        "crates/demo-core/src/lib.rs",
        r#"
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spec_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
pub proof fn witness_in_bounds(a: u64, b: u64)
    ensures a + b == b + a,
{}
}
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_in_bounds(x, limit)))]
pub fn check_in_bounds(x: u64, limit: u64) -> bool { x <= limit }
"#,
    );
    let lp = ws.write_ledger(&ledger);
    let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
    assert!(!rep.is_clean());
    assert!(
        rep.findings.iter().any(|f| f.code == "E_PROOF_UNATTACHED"),
        "expected E_PROOF_UNATTACHED, got: {:?}",
        rep.findings
    );
}

#[test]
fn negative_control_5_unattached_to_prod_caller_does_not_call_verus_fn() {
    let (ws, ledger) = make_base_fixture("proof-gate-neg5-prod-caller");
    // Even an unused `use` or a `#[cfg(test)]` call MUST NOT satisfy production attachment!
    ws.write(
        "crates/demo-app/src/lib.rs",
        r#"
use demo_core::check_in_bounds;

pub fn enforce_limit(x: u64, limit: u64) -> bool {
    x <= limit
}

#[cfg(test)]
mod tests {
    fn helper_only_in_tests() -> bool {
        check_in_bounds(1, 2)
    }
}
"#,
    );
    let lp = ws.write_ledger(&ledger);
    let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
    assert!(!rep.is_clean());
    assert!(
        rep.findings
            .iter()
            .any(|f| f.code == "E_PROOF_UNATTACHED_TO_PROD"),
        "expected E_PROOF_UNATTACHED_TO_PROD, got: {:?}",
        rep.findings
    );
}

#[test]
fn negative_control_6_pure_test_smuggled_to_tests_rejected() {
    let (ws, mut ledger) = make_base_fixture("proof-gate-neg6-smuggled");
    ws.write(
        "crates/demo-app/tests/smuggled_pure.rs",
        r#"
#[test]
fn pure_math_pretending_to_be_io() {
    let sum = 2 + 2;
    assert_eq!(sum, 4);
}
"#,
    );
    ledger.entries[0].proof_kind = ProofKind::VerusCorePlusIoIntegration;
    ledger.entries[0].io_integration_file =
        Some("crates/demo-app/tests/smuggled_pure.rs".to_string());
    ledger.entries[0].io_integration_test = Some("pure_math_pretending_to_be_io".to_string());

    let lp = ws.write_ledger(&ledger);
    let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
    assert!(!rep.is_clean());
    assert!(
        rep.findings
            .iter()
            .any(|f| f.code == "E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS"),
        "expected E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS, got: {:?}",
        rep.findings
    );

    // Positive control: once the integration test performs genuine FS/serde I/O, it passes!
    ws.write(
        "crates/demo-app/tests/smuggled_pure.rs",
        r#"
#[test]
fn genuine_io_boundary_test() {
    let data = std::fs::read_to_string("/dev/null").unwrap_or_default();
    assert!(data.is_empty());
}
"#,
    );
    ledger.entries[0].io_integration_test = Some("genuine_io_boundary_test".to_string());
    let lp_ok = ws.write_ledger(&ledger);
    let rep_ok = check_proof_attachment_with_ledger(&ws.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "genuine I/O integration test should pass, got: {:?}",
        rep_ok.findings
    );
}

#[test]
fn tcb_rule_ledger_accepts_clean_verus_witness_and_rejects_cheated_or_plain_fn() {
    assert!(symbol_exists_in_file(
        "crates/noble-verified-cores/src/ratchet_core.rs",
        CLEAN_VERUS_CORE_RS,
        "witness_in_bounds"
    ));
    assert!(is_verified_verus_witness_in_file(
        "crates/noble-verified-cores/src/ratchet_core.rs",
        CLEAN_VERUS_CORE_RS,
        "witness_in_bounds"
    ));
    assert!(test_exists_in_file(
        "crates/noble-verified-cores/src/ratchet_core.rs",
        CLEAN_VERUS_CORE_RS,
        "witness_in_bounds"
    ));

    // Plain non-#[test] non-Verus helper MUST STILL be rejected!
    let plain_rs = "pub fn not_a_test() { assert_eq!(1, 1); }\n";
    assert!(!test_exists_in_file(
        "crates/foo/src/lib.rs",
        plain_rs,
        "not_a_test"
    ));

    // Cheated Verus witness containing `assume(...)` MUST be rejected!
    let cheated_rs = r#"
#[cfg(verus_keep_ghost)]
verus! {
pub proof fn cheated_witness()
    ensures 1u64 == 1u64,
{
    assume(false);
}
}
"#;
    assert!(!test_exists_in_file(
        "crates/noble-verified-cores/src/bad.rs",
        cheated_rs,
        "cheated_witness"
    ));
}

#[test]
fn negative_control_7_debug_assert_verus_call_rejected() {
    for (label, body) in [
        (
            "debug_assert",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    debug_assert!(check_in_bounds(x, limit));
    x <= limit
}
"#,
        ),
        (
            "debug_assert_eq",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    debug_assert_eq!(check_in_bounds(x, limit), true);
    x <= limit
}
"#,
        ),
        (
            "debug_assert_ne",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    debug_assert_ne!(check_in_bounds(x, limit), false);
    x <= limit
}
"#,
        ),
    ] {
        let (ws, ledger) = make_base_fixture(&format!("proof-gate-neg7-{label}"));
        ws.write("crates/demo-app/src/lib.rs", body);
        let lp = ws.write_ledger(&ledger);
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
        assert!(!rep.is_clean(), "{label} must fail");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_ATTACHMENT_DEBUG_ASSERT"),
            "expected E_PROOF_ATTACHMENT_DEBUG_ASSERT for {label}, got: {:?}",
            rep.findings
        );
    }

    // Positive control: release-enforced `assert!` with runtime args passes!
    let (ws_ok, ledger_ok) = make_base_fixture("proof-gate-neg7-pos-assert");
    ws_ok.write(
        "crates/demo-app/src/lib.rs",
        r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    assert!(check_in_bounds(x, limit));
    true
}
"#,
    );
    let lp_ok = ws_ok.write_ledger(&ledger_ok);
    let rep_ok = check_proof_attachment_with_ledger(&ws_ok.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "release assert! with runtime args should pass, got: {:?}",
        rep_ok.findings
    );
}

#[test]
fn negative_control_8_constant_only_args_verus_call_rejected() {
    for (label, body) in [
        (
            "literals",
            r#"
pub fn enforce_limit(_x: u64, _limit: u64) -> bool {
    check_in_bounds(0, 10)
}
"#,
        ),
        (
            "u64_max",
            r#"
pub fn enforce_limit(_x: u64, _limit: u64) -> bool {
    if !check_in_bounds(0, u64::MAX) {
        return false;
    }
    true
}
"#,
        ),
        (
            "all_caps_const",
            r#"
const MAX_LIMIT: u64 = 100;
pub fn enforce_limit(_x: u64, _limit: u64) -> bool {
    check_in_bounds(0, MAX_LIMIT)
}
"#,
        ),
        (
            "mixed_valid_and_constant",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    if !check_in_bounds(0, u64::MAX) {
        return false;
    }
    check_in_bounds(x, limit)
}
"#,
        ),
    ] {
        let (ws, ledger) = make_base_fixture(&format!("proof-gate-neg8-{label}"));
        ws.write("crates/demo-app/src/lib.rs", body);
        let lp = ws.write_ledger(&ledger);
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
        assert!(!rep.is_clean(), "{label} must fail");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_ATTACHMENT_CONSTANT_ARGS"),
            "expected E_PROOF_ATTACHMENT_CONSTANT_ARGS for {label}, got: {:?}",
            rep.findings
        );
    }
}

#[test]
fn negative_control_9_ignored_result_verus_call_rejected() {
    for (label, body) in [
        (
            "let_wildcard",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    let _ = check_in_bounds(x, limit);
    x <= limit
}
"#,
        ),
        (
            "bare_stmt",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    check_in_bounds(x, limit);
    x <= limit
}
"#,
        ),
        (
            "unused_binding",
            r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    let _unused = check_in_bounds(x, limit);
    x <= limit
}
"#,
        ),
    ] {
        let (ws, ledger) = make_base_fixture(&format!("proof-gate-neg9-{label}"));
        ws.write("crates/demo-app/src/lib.rs", body);
        let lp = ws.write_ledger(&ledger);
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate");
        assert!(!rep.is_clean(), "{label} must fail");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_ATTACHMENT_IGNORED_RESULT"),
            "expected E_PROOF_ATTACHMENT_IGNORED_RESULT for {label}, got: {:?}",
            rep.findings
        );
    }

    // Positive control: fail-closed control flow checking the return value passes!
    let (ws_ok, ledger_ok) = make_base_fixture("proof-gate-neg9-pos-if");
    ws_ok.write(
        "crates/demo-app/src/lib.rs",
        r#"
pub fn enforce_limit(x: u64, limit: u64) -> bool {
    if !check_in_bounds(x, limit) {
        return false;
    }
    true
}
"#,
    );
    let lp_ok = ws_ok.write_ledger(&ledger_ok);
    let rep_ok = check_proof_attachment_with_ledger(&ws_ok.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "control-flow-enforced Verus call should pass, got: {:?}",
        rep_ok.findings
    );
}

fn make_lean_fixture(prefix: &str, lean_src: &str, theorem_name: &str) -> (TempWorkspace, PathBuf) {
    let ws = TempWorkspace::new(prefix);
    ws.write("crates/demo-core/src/lib.rs", CLEAN_VERUS_CORE_RS);
    let lean_rel = "verification/gpu-lower/proofs/AuditRegression.lean";
    ws.write(lean_rel, lean_src);
    let ledger = UnitTestProofLedger {
        schema: UNIT_TEST_PROOF_LEDGER_SCHEMA.to_string(),
        max_src_unit_tests: 0,
        verus_crates: vec!["crates/demo-core".to_string()],
        entries: vec![MigratedTestProofEntry {
            original_crate: "demo-lean".to_string(),
            original_file: "crates/demo-lean/src/lib.rs".to_string(),
            original_test_name: "lean_anticheat_regression".to_string(),
            proof_kind: ProofKind::LeanTripleKernel,
            verus_file: None,
            verus_witness_file: None,
            verus_prod_fns: vec![],
            verus_witness_fns: vec![],
            prod_caller_files: vec![],
            lean_file: Some(lean_rel.to_string()),
            lean_theorems: vec![theorem_name.to_string()],
            io_integration_file: None,
            io_integration_test: None,
        }],
    };
    let ledger_path = ws.write_ledger(&ledger);
    (ws, ledger_path)
}

#[test]
fn p1_5_lean_char_literal_quote_cannot_hide_cheat_from_proof_attachment_gate() {
    let cases = [
        (
            "double_quote_char_axiom",
            r#"
def q1 : Char := '"'
axiom bypass_proof : False
def q2 : Char := '"'
theorem clean_thm : 1 = 1 := rfl
"#,
            "axiom",
        ),
        (
            "double_quote_char_sorry",
            r#"
def q1 : Char := '"'
theorem clean_thm : 1 = 1 := by sorry
def q2 : Char := '"'
"#,
            "sorry",
        ),
        (
            "double_quote_char_native_decide",
            r#"
def q1 : Char := '"'
theorem clean_thm : 1 = 1 := by native_decide
def q2 : Char := '"'
"#,
            "native_decide",
        ),
        (
            "escaped_single_quote_char_axiom",
            r#"
def q1 : Char := '\''
axiom bypass_escaped_char : False
def q2 : Char := '\''
theorem clean_thm : 1 = 1 := rfl
"#,
            "axiom",
        ),
    ];

    for (label, lean_src, expected_tok) in cases {
        let (ws, lp) = make_lean_fixture(
            &format!("proof-gate-p1-5-char-{label}"),
            lean_src,
            "clean_thm",
        );
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate lean char");
        assert!(!rep.is_clean(), "{label} must fail closed");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_CHEAT_DETECTED" && f.detail.contains(expected_tok)),
            "expected E_PROOF_CHEAT_DETECTED mentioning `{expected_tok}` for {label}, got: {:?}",
            rep.findings
        );
    }

    // Positive control: clean Lean proof using `'"'` and `'\''` passes cleanly.
    let (ws_ok, lp_ok) = make_lean_fixture(
        "proof-gate-p1-5-char-pos",
        r#"
def q1 : Char := '"'
def q2 : Char := '\''
theorem clean_thm : 1 = 1 := rfl
"#,
        "clean_thm",
    );
    let rep_ok = check_proof_attachment_with_ledger(&ws_ok.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "clean Lean char literals must pass, got: {:?}",
        rep_ok.findings
    );
}

#[test]
fn p1_5_lean_raw_string_cannot_hide_cheat_from_proof_attachment_gate() {
    let cases = [
        (
            "raw_backslash_quote_axiom",
            "def s := r#\"\\\"#\naxiom bypass_raw : False\ntheorem clean_thm : 1 = 1 := rfl\n",
            "axiom",
        ),
        (
            "raw_escaped_quote_axiom",
            "def s := r#\"\\\"\"#\naxiom bypass_raw : False\ntheorem clean_thm : 1 = 1 := rfl\n",
            "axiom",
        ),
        (
            "raw_embedded_quote_sorry",
            "def s := r#\"a\"b\"#\ntheorem clean_thm : 1 = 1 := by sorry\n",
            "sorry",
        ),
    ];

    for (label, lean_src, expected_tok) in cases {
        let (ws, lp) = make_lean_fixture(
            &format!("proof-gate-p1-5-raw-{label}"),
            lean_src,
            "clean_thm",
        );
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate lean raw");
        assert!(!rep.is_clean(), "{label} must fail closed");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_CHEAT_DETECTED" && f.detail.contains(expected_tok)),
            "expected E_PROOF_CHEAT_DETECTED mentioning `{expected_tok}` for {label}, got: {:?}",
            rep.findings
        );
    }

    // Positive control: forbidden words strictly inside a Lean raw string are masked.
    let (ws_ok, lp_ok) = make_lean_fixture(
        "proof-gate-p1-5-raw-pos",
        "def s := r#\"axiom sorry native_decide\"#\ntheorem clean_thm : 1 = 1 := rfl\n",
        "clean_thm",
    );
    let rep_ok = check_proof_attachment_with_ledger(&ws_ok.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "forbidden words inside Lean raw string literal should not false-positive, got: {:?}",
        rep_ok.findings
    );
}

#[test]
fn p1_5_lean_interpolated_string_exposes_live_code_to_proof_attachment_gate() {
    let cases = [
        (
            "s_interp_sorry",
            r#"
def msg : String := s!"value = {sorry}"
theorem clean_thm : 1 = 1 := rfl
"#,
            "sorry",
        ),
        (
            "m_interp_native_decide",
            r#"
def msg : String := m!"proof = {by native_decide}"
theorem clean_thm : 1 = 1 := rfl
"#,
            "native_decide",
        ),
        (
            "nested_interp_and_delims_sorry",
            "def msg : String := s!\"outer {let _ := \"}\"; let _ := '}'; let _ := r#\"}\"\"#; /- } -/ s!\"inner {sorry}\"}\"\ntheorem clean_thm : 1 = 1 := rfl\n",
            "sorry",
        ),
    ];

    for (label, lean_src, expected_tok) in cases {
        let (ws, lp) = make_lean_fixture(
            &format!("proof-gate-p1-5-interp-{label}"),
            lean_src,
            "clean_thm",
        );
        let rep = check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate lean interp");
        assert!(!rep.is_clean(), "{label} must fail closed");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.code == "E_PROOF_CHEAT_DETECTED" && f.detail.contains(expected_tok)),
            "expected E_PROOF_CHEAT_DETECTED mentioning `{expected_tok}` for {label}, got: {:?}",
            rep.findings
        );
    }

    // Positive control: `sorry` in literal text, escaped `\{sorry}`, or nested `"sorry"` passes.
    let (ws_ok, lp_ok) = make_lean_fixture(
        "proof-gate-p1-5-interp-pos",
        r#"
def msg (x : Nat) : String := s!"sorry in text, escaped \{sorry}, nested {"sorry"}: {x + 1}"
theorem clean_thm : 1 = 1 := rfl
"#,
        "clean_thm",
    );
    let rep_ok = check_proof_attachment_with_ledger(&ws_ok.root, &lp_ok).expect("evaluate ok");
    assert!(
        rep_ok.is_clean(),
        "clean Lean interpolated string must pass, got: {:?}",
        rep_ok.findings
    );
}

#[test]
fn p2_6_mask_rust_noncode_preserves_code_after_byte_char_and_raw_c_strings() {
    let byte_quote_src = "let q = b'\"';\nlet keep_after_bquote = 1;\n";
    let byte_quote_masked = mask_rust_noncode(byte_quote_src);
    assert_eq!(byte_quote_masked.len(), byte_quote_src.len());
    assert!(
        byte_quote_masked.contains("let keep_after_bquote = 1;"),
        "b'\"' must not desync Rust lexer: `{byte_quote_masked}`"
    );

    let byte_esc_src = "let q = b'\\'';\nlet keep_after_besc = 2;\n";
    let byte_esc_masked = mask_rust_noncode(byte_esc_src);
    assert_eq!(byte_esc_masked.len(), byte_esc_src.len());
    assert!(
        byte_esc_masked.contains("let keep_after_besc = 2;"),
        "b'\\'' must not desync Rust lexer: `{byte_esc_masked}`"
    );

    let raw_c_cases = [
        (
            "cr_hash_backslash",
            "let c = cr#\"\\\"#;\nlet keep_after_cr1 = 3;\n",
            "let keep_after_cr1 = 3;",
        ),
        (
            "cr_hash_escaped_quote",
            "let c = cr#\"\\\"\"#;\nlet keep_after_cr2 = 4;\n",
            "let keep_after_cr2 = 4;",
        ),
        (
            "cr_no_hash",
            "let c = cr\"hello\\\";\nlet keep_after_cr0 = 5;\n",
            "let keep_after_cr0 = 5;",
        ),
    ];

    for (label, src, expected) in raw_c_cases {
        let masked = mask_rust_noncode(src);
        assert_eq!(masked.len(), src.len(), "{label}: byte length must match");
        assert!(
            masked.contains(expected),
            "{label}: `{expected}` must survive masking, got: `{masked}`"
        );
        let stripped = strip_comments(src, CommentSyntax::Rust, StringMaskMode::MaskKeepQuotes);
        assert_eq!(
            stripped.len(),
            src.len(),
            "{label}: stripped length must match"
        );
        assert!(
            stripped.contains(expected),
            "{label}: `{expected}` must survive strip_comments, got: `{stripped}`"
        );
    }
}

#[test]
fn p2_7_mask_lean_noncode_unclosed_guillemet_with_trailing_utf8_preserves_prefix() {
    let src = "def x := 1\n«abcé";
    let masked = mask_lean_noncode(src);
    assert_eq!(masked.len(), src.len());
    assert!(
        !masked.is_empty(),
        "unclosed Lean guillemet with trailing multi-byte UTF-8 must never wipe file to empty"
    );
    assert!(
        masked.starts_with("def x := 1\n"),
        "prefix before unclosed guillemet must be preserved, got: `{masked}`"
    );
    assert!(
        masked["def x := 1\n".len()..].bytes().all(|b| b == b' '),
        "unclosed guillemet tail should be masked to spaces, got: `{masked}`"
    );

    // Closed guillemet and multi-byte Lean math symbols (`×`, `≤`, `∀`, `α'`) stay intact.
    let closed_src = "def x (α' : Nat × Nat) : Prop := ∀ n, n ≤ α'.1\n«abcé»\ndef y := 2";
    let closed_masked = mask_lean_noncode(closed_src);
    assert_eq!(closed_masked.len(), closed_src.len());
    assert!(closed_masked.contains("def x (α' : Nat × Nat) : Prop := ∀ n, n ≤ α'.1"));
    assert!(closed_masked.contains("def y := 2"));

    // End-to-end: unclosed guillemet + trailing UTF-8 cannot wipe `axiom` from proof_attachment_gate.
    let (ws, lp) = make_lean_fixture(
        "proof-gate-p2-7-unclosed-guillemet",
        "axiom wipe_bypass : False\ntheorem clean_thm : 1 = 1 := rfl\n«abcé",
        "clean_thm",
    );
    let rep =
        check_proof_attachment_with_ledger(&ws.root, &lp).expect("evaluate unclosed guillemet");
    assert!(
        !rep.is_clean(),
        "unclosed guillemet must not wipe axiom finding"
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.code == "E_PROOF_CHEAT_DETECTED" && f.detail.contains("axiom")),
        "expected E_PROOF_CHEAT_DETECTED for axiom before unclosed guillemet, got: {:?}",
        rep.findings
    );
}
