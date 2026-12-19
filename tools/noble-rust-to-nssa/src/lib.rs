#![forbid(unsafe_code)]
//! Strictly untrusted Pure-Rust-Subset -> Canonical Noble SSA (`.nssa`) transpiler,
//! inline contract & concrete boundary/counterexample pre-checker,
//! and Automatic 4-Layer Dual-Spec Dossier / 100% Mutation-Kill Gate Synthesizer.

pub mod ast;
pub mod c_subset;
pub mod contracts;
pub mod dev_filter;
pub mod diff_fuzz;
pub mod dossier;
pub mod eval_json;
pub mod lexer;
pub mod lower;
pub mod lsp;
pub mod parser;
pub mod parsers;
pub mod precheck;
pub mod x86_gate;

pub use ast::{
    AuthoringMetadata, ContractAnnotations, ContractClause, CtPolicyAnnotation, LoweringDialect,
    MatchArmExpr, MatchArmStmt, MatchIntPattern, MatchPattern, ProofHintKind, RustFn,
    RustStructDef, SourceSpan, StructFieldDef, TranspileError, TranspileOutput, UntrustedProofHint,
    UntrustedProofHintBundle, VarType, AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
    CHECKED_ERR_ARITH_OVERFLOW, CHECKED_ERR_INDEX_OOB, UNTRUSTED_HINT_BUNDLE_SCHEMA,
    UNTRUSTED_HINT_SCHEMA, UNTRUSTED_HINT_TRUST_ROLE,
};
pub use contracts::{
    analyze_for_loop_hoistable_accesses, audit_loop_annotations, check_definite_assignment,
    extract_requires_bounds, summarize_contracts, ContractSummary, ForLoopHoistPlan,
    HoistableSliceAccess, LoopAnnotationInfo,
};
pub use c_subset::{
    lift_source_to_nssa, lift_source_to_nssa_with_dialect, parse_c_subset,
    parse_c_subset_with_line_offset, transpile_c_to_nssa, transpile_c_to_nssa_with_dialect,
};
pub use dev_filter::{
    run_dev_only_filter, split_module_functions, DevDiagnostic, DevFunctionError,
    DevFunctionResult, ModuleFunctionChunk, DEV_DIAGNOSTIC_SCHEMA, DEV_DIAGNOSTIC_TRUST_ROLE,
};
pub use diff_fuzz::{
    eval_nssa_program, render_lifted_dossier_json, run_differential_fuzz,
    synthesize_lifted_dossier_manifest, DeterministicRng, DiffFuzzReceipt, LiftedDossierManifest,
    NssaArg,
};
pub use dossier::{
    blake3_domain_hex, canonical_json_string, render_dossier_markdown, synthesize_frozen_dossier,
    DossierError, FrozenSpecDossier,
};
pub use eval_json::{
    evaluate_json_request, EvalJsonArg, EvalJsonCase, EvalJsonRequest, EvalJsonResponse,
    ExpectedBuf,
};
pub use lower::{
    lower_parsed_fn_to_nssa, lower_parsed_fn_to_nssa_with_dialect, transpile_rust_to_nssa,
    transpile_rust_to_nssa_with_dialect,
};
pub use lsp::{
    encode_lsp_frame, read_lsp_message, run_lsp_loop, run_stdio_lsp, write_lsp_message,
    LspDispatchResult, LspEngine, MAX_LSP_MESSAGE_BYTES, MAX_OPEN_DOCUMENTS,
};
pub use parser::{parse_rust_subset, parse_rust_subset_with_line_offset};
pub use precheck::{precheck_rust_fn, precheck_rust_fn_with_dialect, PrecheckReport};

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;
    use crate::dossier::{DecisionRow, DossierBuildInput};
    use crate::parsers::{
        asn1_der_corpus, asn1_der_mutants, asn1_der_spec_a, asn1_der_spec_b,
        build_asn1_der_dossier, build_cbor_canon_dossier, cbor_canon_corpus, cbor_canon_mutants,
        cbor_canon_spec_a, cbor_canon_spec_b, ASN1_DER_RUST_SOURCE, CBOR_CANON_RUST_SOURCE,
    };
    use crate::x86_gate::{
        asn1_der_gate_instrs, asn1_der_gate_spec, cbor_canon_gate_instrs, cbor_canon_gate_spec,
        encode_gate_bytes,
    };

    #[test]
    fn transpile_asn1_der_and_verify_nssa_ast() {
        let out = transpile_rust_to_nssa(ASN1_DER_RUST_SOURCE)
            .expect("asn1_der_parse.rs must transpile & parse cleanly via noble-ssa-ast");
        assert_eq!(out.fn_name, "noble_asn1_der_parse");
        assert_eq!(out.arity, 4);
        assert_eq!(out.ssa_blake3.as_str().len(), 64);

        let out2 = transpile_rust_to_nssa(ASN1_DER_RUST_SOURCE).expect("second transpile");
        assert_eq!(out.nssa_source, out2.nssa_source);
        assert_eq!(out.ssa_blake3, out2.ssa_blake3);
    }

    #[test]
    fn transpile_cbor_canon_and_verify_nssa_ast() {
        let out = transpile_rust_to_nssa(CBOR_CANON_RUST_SOURCE)
            .expect("cbor_canon_parse.rs must transpile & parse cleanly via noble-ssa-ast");
        assert_eq!(out.fn_name, "noble_cbor_canon_parse");
        assert_eq!(out.arity, 4);
        assert_eq!(out.ssa_blake3.as_str().len(), 64);

        let out2 = transpile_rust_to_nssa(CBOR_CANON_RUST_SOURCE).expect("second transpile");
        assert_eq!(out.nssa_source, out2.nssa_source);
        assert_eq!(out.ssa_blake3, out2.ssa_blake3);
    }

    #[test]
    fn inline_contracts_parsed_emitted_and_checked_under_10ms() {
        let src = r#"
/// @pre readable_const 0 16
/// @pre arg_bounds 1 0 16
/// @post ret >= 0
/// @inv i <= len
/// @ct public(len) secret(key)
pub fn ct_xor_fold(key: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        let b: u64 = key[i & 15u64] as u64;
        acc = acc ^ b;
    }
    return (acc & 0xffu64) as i64;
}
"#;
        let t0 = Instant::now();
        let out = transpile_rust_to_nssa(src).expect("valid CT kernel must transpile");
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            elapsed_ms < 10.0,
            "transpile + precheck took {elapsed_ms:.2} ms (limit < 10 ms)"
        );
        assert_eq!(out.contracts.pre.len(), 2);
        assert_eq!(out.contracts.post.len(), 1);
        assert_eq!(out.contracts.inv.len(), 1);
        let ct = out.contracts.ct.as_ref().expect("@ct parsed");
        assert_eq!(ct.public_params, vec!["len".to_string()]);
        assert_eq!(ct.secret_params, vec!["key".to_string()]);
        assert!(out.nssa_source.contains("// @contract.post ret >= 0"));
        assert!(out.nssa_source.contains("// @contract.inv i <= len"));
        assert!(out
            .nssa_source
            .contains("// @contract.ct public(len) secret(key)"));
        assert!(out.precheck_vectors_run >= 4);
    }

    #[test]
    fn precheck_rejects_secret_branch_and_secret_index_with_span_and_cex() {
        let secret_branch_src = r#"
/// @ct public(pub_x) secret(sec_k)
pub fn leaky_branch(pub_x: u64, sec_k: u64) -> i64 {
    let mut out: u64 = pub_x;
    if sec_k != 0u64 {
        out = out.wrapping_add(1u64);
    }
    return out as i64;
}
"#;
        let t0 = Instant::now();
        let err = transpile_rust_to_nssa(secret_branch_src)
            .expect_err("secret-dependent branch MUST fail precheck");
        assert!(t0.elapsed().as_millis() < 10);
        assert_eq!(err.code, "E_R2N_CT_SECRET_BRANCH");
        assert_eq!(err.line, 5);
        assert!(err.column > 0, "expected non-zero column span");
        assert!(err.counterexample.is_some());
        assert!(err.hint.is_some());

        let secret_index_src = r#"
/// @pre readable_const 0 256
/// @ct public(sbox) secret(sec_idx)
pub fn leaky_table(sbox: &[u8], sec_idx: u64) -> i64 {
    let v: u64 = sbox[sec_idx & 255u64] as u64;
    return v as i64;
}
"#;
        let err2 = transpile_rust_to_nssa(secret_index_src)
            .expect_err("secret-dependent buffer index MUST fail precheck");
        assert_eq!(err2.code, "E_R2N_CT_SECRET_INDEX");
        assert_eq!(err2.line, 5);
        assert!(err2.column > 0);
        assert!(err2.counterexample.is_some());
    }

    #[test]
    fn precheck_catches_oob_overflow_and_postcondition_counterexamples() {
        // 1. Off-by-one OOB buffer read (buf extent = 4, idx up to 4)
        let oob_src = r#"
/// @pre readable_const 0 4
/// @pre arg_bounds 1 0 4
pub fn bad_oob(buf: &[u8], idx: u64) -> i64 {
    let b: u64 = buf[idx] as u64;
    return b as i64;
}
"#;
        let err_oob = transpile_rust_to_nssa(oob_src).expect_err("OOB must fail precheck");
        assert_eq!(err_oob.code, "E_R2N_OOB_BOUNDARY");
        assert_eq!(err_oob.line, 5);
        assert!(err_oob.column > 0);
        assert!(err_oob
            .counterexample
            .as_deref()
            .unwrap_or("")
            .contains("idx=4"));

        // 2. Unsigned subtraction underflow at boundary x = 0
        let underflow_src = r#"
/// @pre arg_bounds 0 0 10
pub fn bad_sub(x: u64) -> i64 {
    let y: u64 = x - 1u64;
    return y as i64;
}
"#;
        let err_uf = transpile_rust_to_nssa(underflow_src).expect_err("underflow must fail");
        assert_eq!(err_uf.code, "E_R2N_OVERFLOW_BOUNDARY");
        assert_eq!(err_uf.line, 4);
        assert!(err_uf.column > 0);
        assert!(err_uf.counterexample.is_some());

        // 3. Shift count >= 64
        let shift_src = r#"
/// @pre arg_bounds 0 0 64
pub fn bad_shift(s: u64) -> i64 {
    let v: u64 = 1u64 << s;
    return v as i64;
}
"#;
        let err_sh = transpile_rust_to_nssa(shift_src).expect_err("shift >= 64 must fail");
        assert_eq!(err_sh.code, "E_R2N_OVERFLOW_BOUNDARY");
        assert_eq!(err_sh.line, 4);

        // 4. Violated @post clause
        let post_src = r#"
/// @pre arg_bounds 0 0 10
/// @post ret <= 5
pub fn bad_post(x: u64) -> i64 {
    return x as i64;
}
"#;
        let err_post =
            transpile_rust_to_nssa(post_src).expect_err("violated @post must fail precheck");
        assert_eq!(err_post.code, "E_R2N_CONTRACT_COUNTEREXAMPLE");
        assert_eq!(err_post.line, 3);
        assert!(err_post
            .counterexample
            .as_deref()
            .unwrap_or("")
            .contains("ret=10"));
    }

    #[test]
    fn contract_validation_rejects_bad_ct_and_arg_oob_with_line_col() {
        let overlap_ct = r#"
/// @ct public(x) secret(x)
pub fn bad_ct(x: u64) -> i64 {
    return x as i64;
}
"#;
        let err = parse_rust_subset(overlap_ct).expect_err("overlapping @ct must fail");
        assert_eq!(err.code, "E_R2N_CONTRACT_CT_OVERLAP");
        assert_eq!(err.line, 2);
        assert!(err.column > 0);

        let unknown_ct = r#"
/// @ct secret(does_not_exist)
pub fn bad_ct2(x: u64) -> i64 {
    return x as i64;
}
"#;
        let err2 = parse_rust_subset(unknown_ct).expect_err("unknown @ct param must fail");
        assert_eq!(err2.code, "E_R2N_CONTRACT_UNKNOWN_PARAM");
        assert_eq!(err2.line, 2);
        assert!(err2.column > 0);
    }

    #[test]
    fn asn1_der_dossier_kills_100pct_mutants() {
        let out = transpile_rust_to_nssa(ASN1_DER_RUST_SOURCE).expect("transpile DER");
        let dossier = build_asn1_der_dossier(out.ssa_blake3.as_str())
            .expect("ASN.1 DER dossier MUST achieve 100% mutation kill rate");
        assert!(dossier.frozen);
        assert!(dossier.dual_spec_agreement.agreed);
        assert_eq!(dossier.mutation_kill_summary.total_mutants, 10);
        assert_eq!(dossier.mutation_kill_summary.killed_count, 10);
        assert!((dossier.mutation_kill_summary.kill_rate - 1.0).abs() < f64::EPSILON);
    }

    #[test]
    fn cbor_canon_dossier_kills_100pct_mutants() {
        let out = transpile_rust_to_nssa(CBOR_CANON_RUST_SOURCE).expect("transpile CBOR");
        let dossier = build_cbor_canon_dossier(out.ssa_blake3.as_str())
            .expect("Canonical CBOR dossier MUST achieve 100% mutation kill rate");
        assert!(dossier.frozen);
        assert!(dossier.dual_spec_agreement.agreed);
        assert_eq!(dossier.mutation_kill_summary.total_mutants, 12);
        assert_eq!(dossier.mutation_kill_summary.killed_count, 12);
        assert!((dossier.mutation_kill_summary.kill_rate - 1.0).abs() < f64::EPSILON);
    }

    #[test]
    fn negative_control_weak_corpus_fails_closed_with_e_spec_mutant_survived() {
        let weak_corpus: Vec<_> = asn1_der_corpus()
            .into_iter()
            .filter(|c| c.expected_rc == 0)
            .collect();
        let mutants = asn1_der_mutants();
        let err = synthesize_frozen_dossier(DossierBuildInput {
            entry_symbol: "noble_asn1_der_parse",
            standard: "X.690-DER",
            spec_sem_id: "noble-x690-asn1-der-parse-sem/v1",
            ssa_blake3: "0000000000000000000000000000000000000000000000000000000000000000",
            lean_module: "NobleAsn1DerByteProof.lean",
            lean_spec_def: "asn1DerGateSpec",
            pure_spec_ast: serde_json::json!({"weak": true}),
            capabilities: vec!["parse.x690.asn1_der".to_string()],
            decision_table: vec![DecisionRow {
                case: "valid".to_string(),
                rc: 0,
                mutation: "none".to_string(),
            }],
            corpus: &weak_corpus,
            spec_a: &asn1_der_spec_a,
            spec_b: &asn1_der_spec_b,
            mutants: &mutants,
        })
        .expect_err("weak corpus MUST fail closed with E_SPEC_MUTANT_SURVIVED");
        assert_eq!(err.code, "E_SPEC_MUTANT_SURVIVED");
        assert_eq!(err.surviving_mutants.len(), 10);

        let weak_cbor: Vec<_> = cbor_canon_corpus()
            .into_iter()
            .filter(|c| c.expected_rc == 0)
            .collect();
        let cbor_muts = cbor_canon_mutants();
        let err2 = synthesize_frozen_dossier(DossierBuildInput {
            entry_symbol: "noble_cbor_canon_parse",
            standard: "RFC-8949",
            spec_sem_id: "noble-rfc8949-cbor-canon-parse-sem/v1",
            ssa_blake3: "0000000000000000000000000000000000000000000000000000000000000000",
            lean_module: "NobleCborCanonByteProof.lean",
            lean_spec_def: "cborCanonGateSpec",
            pure_spec_ast: serde_json::json!({"weak": true}),
            capabilities: vec!["parse.rfc8949.cbor_canon".to_string()],
            decision_table: vec![DecisionRow {
                case: "valid".to_string(),
                rc: 0,
                mutation: "none".to_string(),
            }],
            corpus: &weak_cbor,
            spec_a: &cbor_canon_spec_a,
            spec_b: &cbor_canon_spec_b,
            mutants: &cbor_muts,
        })
        .expect_err("weak CBOR corpus MUST fail closed with E_SPEC_MUTANT_SURVIVED");
        assert_eq!(err2.code, "E_SPEC_MUTANT_SURVIVED");
        assert_eq!(err2.surviving_mutants.len(), 12);
    }

    #[test]
    fn gate_machine_bytes_and_specs_are_consistent() {
        let der_instrs = asn1_der_gate_instrs();
        let der_bytes = encode_gate_bytes(&der_instrs);
        assert_eq!(der_instrs.len(), 46);
        assert_eq!(der_bytes.len(), 148);
        assert_eq!(asn1_der_gate_spec([0, 0, 32, 2, 34, 3, 0]), 0);
        assert_ne!(asn1_der_gate_spec([1, 0, 32, 2, 34, 3, 0]), 0);
        assert_ne!(asn1_der_gate_spec([0, 1, 127, 3, 130, 0, 0]), 0);
        assert_eq!(asn1_der_gate_spec([0, 1, 128, 3, 131, 31, 0]), 0);
        assert_ne!(asn1_der_gate_spec([0, 1, 128, 3, 130, 0, 0]), 0);
        assert_ne!(asn1_der_gate_spec([0, 0, 10, 2, 12, 32, 0]), 0);
        assert_ne!(asn1_der_gate_spec([0, 0, 10, 2, 12, 0, 1]), 0);

        let cbor_instrs = cbor_canon_gate_instrs();
        let cbor_bytes = encode_gate_bytes(&cbor_instrs);
        assert_eq!(cbor_instrs.len(), 42);
        assert_eq!(cbor_bytes.len(), 134);
        assert_eq!(cbor_canon_gate_spec([0, 24, 24, 2, 0, 2, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([1, 0, 0, 1, 0, 1, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([2, 0, 0, 1, 0, 1, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([0, 23, 24, 2, 0, 2, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([0, 255, 256, 3, 0, 3, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([0, 4, 0, 1, 4, 4, 0]), 0);
        assert_ne!(cbor_canon_gate_spec([0, 0, 0, 1, 0, 1, 32]), 0);
    }

    #[test]
    fn d10_cut_and_model_hints_erased_bit_for_bit_identical_rust_and_c() {
        let rust_plain = r#"
/// @pre readable_const 0 16
/// @pre arg_bounds 1 0 16
/// @post ret >= 0
/// @inv i <= len
pub fn sum_prefix_rust(buf: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        let b: u64 = buf[i & 15u64] as u64;
        acc = acc.wrapping_add(b);
    }
    return (acc & 0xffffu64) as i64;
}
"#;
        let rust_with_hints = r#"
/// @pre readable_const 0 16
/// @pre arg_bounds 1 0 16
/// @post ret >= 0
/// @inv i <= len
/// @model ret == sum_bytes(buf, len) & 0xffff
pub fn sum_prefix_rust(buf: &[u8], len: u64) -> i64 {
    // @cut len <= 16
    let mut acc: u64 = 0u64;
    for i in 0..len {
        // @cut i < len && (i & 15) < 16
        let b: u64 = buf[i & 15u64] as u64;
        acc = acc.wrapping_add(b);
        // @model acc <= (i + 1) * 255
    }
    // @cut (acc & 0xffff) <= 65535
    return (acc & 0xffffu64) as i64;
}
"#;
        for dialect in [LoweringDialect::Strict, LoweringDialect::CheckedScaffolding] {
            let plain = transpile_rust_to_nssa_with_dialect(rust_plain, dialect)
                .expect("plain rust transpile");
            let hinted = transpile_rust_to_nssa_with_dialect(rust_with_hints, dialect)
                .expect("hinted rust transpile");

            assert_eq!(plain.nssa_source, hinted.nssa_source);
            assert_eq!(plain.ssa_blake3, hinted.ssa_blake3);
            assert_eq!(
                blake3::hash(plain.nssa_source.as_bytes()),
                blake3::hash(hinted.nssa_source.as_bytes())
            );
            assert!(!hinted.nssa_source.contains("@cut"));
            assert!(!hinted.nssa_source.contains("@model"));
            assert!(plain.proof_hints.is_empty());
            assert_eq!(hinted.proof_hints.len(), 5);
            assert_eq!(hinted.proof_hints[0].kind(), ProofHintKind::Model);
            assert_eq!(
                hinted.proof_hints[0].expr(),
                "ret == sum_bytes(buf, len) & 0xffff"
            );
            assert_eq!(hinted.proof_hints[1].kind(), ProofHintKind::Cut);
            assert_eq!(hinted.proof_hints[1].expr(), "len <= 16");
            assert_eq!(hinted.proof_hints[2].kind(), ProofHintKind::Cut);
            assert_eq!(hinted.proof_hints[3].kind(), ProofHintKind::Model);
            assert_eq!(hinted.proof_hints[4].kind(), ProofHintKind::Cut);

            for h in &hinted.proof_hints {
                assert_eq!(h.schema(), UNTRUSTED_HINT_SCHEMA);
                assert_eq!(h.trust_role(), UNTRUSTED_HINT_TRUST_ROLE);
                assert!(!h.is_axiom());
                assert!(h.erased_from_nssa());
                assert_eq!(h.hint_blake3().len(), 64);
                assert!(h.span().line > 0 && h.span().column > 0);
            }

            let bundle = hinted.proof_hint_bundle();
            assert_eq!(bundle.schema(), UNTRUSTED_HINT_BUNDLE_SCHEMA);
            assert_eq!(bundle.trust_role(), UNTRUSTED_HINT_TRUST_ROLE);
            assert!(!bundle.admitted());
            assert!(bundle.scaffolding_only());
            assert_eq!(bundle.authority_target(), AUTHORITY_TARGET_EMITTED_NSSA_ONLY);
            assert_eq!(bundle.ssa_blake3(), plain.ssa_blake3.as_str());
            assert_eq!(bundle.hints().len(), 5);
            assert_eq!(bundle.bundle_blake3().len(), 64);
            let json = serde_json::to_string(&bundle).expect("serialize hint bundle");
            assert!(json.contains("\"is_axiom\":false"));
            assert!(json.contains("\"erased_from_nssa\":true"));
            assert!(json.contains("\"admitted\":false"));
        }

        // Same erasure guarantee on C-subset source
        let c_plain = r#"
// @pre readable_const 0 8
// @pre arg_bounds 1 0 8
int64_t sum_prefix_c(const uint8_t *buf, uint64_t len) {
    uint64_t acc = 0ULL;
    for (uint64_t i = 0; i < len; i++) {
        uint64_t b = (uint64_t)buf[i & 7ULL];
        acc += b;
    }
    return (int64_t)acc;
}
"#;
        let c_hinted = r#"
// @pre readable_const 0 8
// @pre arg_bounds 1 0 8
// @model ret == sum_c(buf, len)
int64_t sum_prefix_c(const uint8_t *buf, uint64_t len) {
    uint64_t acc = 0ULL;
    for (uint64_t i = 0; i < len; i++) {
        // @cut i < 8
        uint64_t b = (uint64_t)buf[i & 7ULL];
        acc += b;
    }
    return (int64_t)acc;
}
"#;
        let cp = transpile_c_to_nssa(c_plain).expect("plain C");
        let ch = transpile_c_to_nssa(c_hinted).expect("hinted C");
        assert_eq!(cp.nssa_source, ch.nssa_source);
        assert_eq!(cp.ssa_blake3, ch.ssa_blake3);
        assert_eq!(ch.proof_hints.len(), 2);
        assert_eq!(ch.proof_hints[0].kind(), ProofHintKind::Model);
        assert_eq!(ch.proof_hints[1].kind(), ProofHintKind::Cut);
    }

    #[test]
    fn d10_cut_and_model_hints_fail_closed_on_empty_or_invisible_unicode() {
        let empty_cut = r#"
pub fn f(x: u64) -> i64 {
    // @cut
    return x as i64;
}
"#;
        let err1 = transpile_rust_to_nssa(empty_cut).expect_err("empty @cut must fail");
        assert_eq!(err1.code, "E_R2N_HINT_SYNTAX");
        assert_eq!(err1.line, 3);

        let empty_model = r#"
/// @model   
pub fn f(x: u64) -> i64 {
    return x as i64;
}
"#;
        let err2 = transpile_rust_to_nssa(empty_model).expect_err("empty @model must fail");
        assert_eq!(err2.code, "E_R2N_HINT_SYNTAX");
        assert_eq!(err2.line, 2);

        let invisible_cut = format!(
            "pub fn f(x: u64) -> i64 {{\n    // @cut x >= 0{}\n    return x as i64;\n}}\n",
            '\u{1D173}'
        );
        let err3 =
            transpile_rust_to_nssa(&invisible_cut).expect_err("invisible Unicode in @cut must fail");
        assert_eq!(err3.code, "E_R2N_HINT_SYNTAX");

        // Regular comments starting with `@cut_note` are ignored, not treated as `@cut`
        let regular_comment = r#"
pub fn f(x: u64) -> i64 {
    // @cut_note regular comment
    // @model_note regular comment
    return x as i64;
}
"#;
        let ok = transpile_rust_to_nssa(regular_comment).expect("regular comment ok");
        assert!(ok.proof_hints.is_empty());
    }

    #[test]
    fn d10_checked_dialect_u64_u32_u8_add_sub_mul_overflow_fails_closed() {
        let src_u64_add = r#"
pub fn checked_add_u64(a: u64, b: u64) -> i64 {
    let s: u64 = a + b;
    return s as i64;
}
"#;
        let out_add =
            transpile_rust_to_nssa_with_dialect(src_u64_add, LoweringDialect::CheckedScaffolding)
                .expect("checked add u64");
        assert_eq!(out_add.dialect, LoweringDialect::CheckedScaffolding);
        assert!(out_add.metadata.scaffolding_only());
        assert_eq!(
            out_add.metadata.authority_target(),
            AUTHORITY_TARGET_EMITTED_NSSA_ONLY
        );
        assert!(!out_add.metadata.source_verified());
        assert!(!out_add.metadata.execution_admitted());
        let prog_add = noble_ssa_ast::parse_store_world_ssa(&out_add.nssa_source).expect("parse");
        assert_eq!(
            eval_nssa_program(&prog_add, &[NssaArg::Scalar(10), NssaArg::Scalar(20)], 10_000)
                .expect("eval")
                .0,
            30
        );
        assert_eq!(
            eval_nssa_program(
                &prog_add,
                &[NssaArg::Scalar(u64::MAX), NssaArg::Scalar(1)],
                10_000
            )
            .expect("eval")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
        assert_eq!(
            eval_nssa_program(
                &prog_add,
                &[NssaArg::Scalar(u64::MAX - 5), NssaArg::Scalar(5)],
                10_000
            )
            .expect("eval")
            .0,
            u64::MAX as i64
        );

        let src_u64_sub = r#"
/// @pre arg_bounds 0 0 10
pub fn checked_sub_u64(x: u64, y: u64) -> i64 {
    return (x - y) as i64;
}
"#;
        // Strict mode rejects boundary underflow, whereas CheckedScaffolding emits a fail-closed trap!
        let err_strict = transpile_rust_to_nssa(src_u64_sub).expect_err("strict rejects underflow");
        assert_eq!(err_strict.code, "E_R2N_OVERFLOW_BOUNDARY");
        let out_sub =
            transpile_rust_to_nssa_with_dialect(src_u64_sub, LoweringDialect::CheckedScaffolding)
                .expect("checked sub u64");
        let prog_sub = noble_ssa_ast::parse_store_world_ssa(&out_sub.nssa_source).expect("parse");
        assert_eq!(
            eval_nssa_program(&prog_sub, &[NssaArg::Scalar(10), NssaArg::Scalar(3)], 10_000)
                .expect("eval")
                .0,
            7
        );
        assert_eq!(
            eval_nssa_program(&prog_sub, &[NssaArg::Scalar(0), NssaArg::Scalar(1)], 10_000)
                .expect("eval")
                .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );

        let src_u64_mul = r#"
pub fn checked_mul_u64(a: u64, b: u64) -> i64 {
    let p: u64 = a * b;
    return p as i64;
}
"#;
        let out_mul =
            transpile_rust_to_nssa_with_dialect(src_u64_mul, LoweringDialect::CheckedScaffolding)
                .expect("checked mul u64");
        let prog_mul = noble_ssa_ast::parse_store_world_ssa(&out_mul.nssa_source).expect("parse");
        // Exact boundary: (2^32 - 1) * (2^32 + 1) = 2^64 - 1 (NO overflow)
        assert_eq!(
            eval_nssa_program(
                &prog_mul,
                &[NssaArg::Scalar(0xffff_ffff), NssaArg::Scalar(0x1_0000_0001)],
                10_000
            )
            .expect("eval")
            .0,
            u64::MAX as i64
        );
        // Exact boundary: 2^32 * 2^32 = 2^64 (OVERFLOW!)
        assert_eq!(
            eval_nssa_program(
                &prog_mul,
                &[NssaArg::Scalar(0x1_0000_0000), NssaArg::Scalar(0x1_0000_0000)],
                10_000
            )
            .expect("eval")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
        // Exact boundary: (2^63 + 1) * 2 = 2^64 + 2 (OVERFLOW!)
        assert_eq!(
            eval_nssa_program(
                &prog_mul,
                &[NssaArg::Scalar((1u64 << 63) + 1), NssaArg::Scalar(2)],
                10_000
            )
            .expect("eval")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );

        // Narrow u8 & u32 overflow checks + wrapping_* still wraps
        let src_narrow = r#"
pub fn checked_narrow(a: u8, b: u8, c: u32, d: u32) -> i64 {
    let s8: u8 = a + b;
    let p32: u32 = c * d;
    let w: u8 = a.wrapping_add(b);
    return ((s8 as u64) + (p32 as u64) + (w as u64)) as i64;
}
"#;
        let out_narrow =
            transpile_rust_to_nssa_with_dialect(src_narrow, LoweringDialect::CheckedScaffolding)
                .expect("checked narrow");
        let prog_narrow =
            noble_ssa_ast::parse_store_world_ssa(&out_narrow.nssa_source).expect("parse");
        assert_eq!(
            eval_nssa_program(
                &prog_narrow,
                &[
                    NssaArg::Scalar(100),
                    NssaArg::Scalar(50),
                    NssaArg::Scalar(10),
                    NssaArg::Scalar(20)
                ],
                10_000
            )
            .expect("eval")
            .0,
            150 + 200 + 150
        );
        // u8 overflow: 200 + 100 > 255
        assert_eq!(
            eval_nssa_program(
                &prog_narrow,
                &[
                    NssaArg::Scalar(200),
                    NssaArg::Scalar(100),
                    NssaArg::Scalar(1),
                    NssaArg::Scalar(1)
                ],
                10_000
            )
            .expect("eval")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
        // u32 overflow: 70_000 * 70_000 > u32::MAX
        assert_eq!(
            eval_nssa_program(
                &prog_narrow,
                &[
                    NssaArg::Scalar(1),
                    NssaArg::Scalar(1),
                    NssaArg::Scalar(70_000),
                    NssaArg::Scalar(70_000)
                ],
                10_000
            )
            .expect("eval")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
    }

    #[test]
    fn d10_checked_dialect_i64_signed_arith_and_randomized_differential_parity() {
        let src_add = r#"
pub fn signed_add(a: i64, b: i64) -> i64 {
    return a + b;
}
"#;
        let src_sub = r#"
pub fn signed_sub(a: i64, b: i64) -> i64 {
    return a - b;
}
"#;
        let src_mul = r#"
pub fn signed_mul(a: i64, b: i64) -> i64 {
    return a * b;
}
"#;
        let src_neg = r#"
pub fn signed_neg(a: i64) -> i64 {
    return -a;
}
"#;
        let p_add = noble_ssa_ast::parse_store_world_ssa(
            &transpile_rust_to_nssa_with_dialect(src_add, LoweringDialect::CheckedScaffolding)
                .expect("add")
                .nssa_source,
        )
        .expect("parse add");
        let p_sub = noble_ssa_ast::parse_store_world_ssa(
            &transpile_rust_to_nssa_with_dialect(src_sub, LoweringDialect::CheckedScaffolding)
                .expect("sub")
                .nssa_source,
        )
        .expect("parse sub");
        let p_mul = noble_ssa_ast::parse_store_world_ssa(
            &transpile_rust_to_nssa_with_dialect(src_mul, LoweringDialect::CheckedScaffolding)
                .expect("mul")
                .nssa_source,
        )
        .expect("parse mul");
        let p_neg = noble_ssa_ast::parse_store_world_ssa(
            &transpile_rust_to_nssa_with_dialect(src_neg, LoweringDialect::CheckedScaffolding)
                .expect("neg")
                .nssa_source,
        )
        .expect("parse neg");

        let edges: [i64; 12] = [
            0,
            1,
            -1,
            2,
            -2,
            i64::MAX,
            i64::MIN,
            i64::MAX - 1,
            i64::MIN + 1,
            1i64 << 31,
            -(1i64 << 31),
            1i64 << 32,
        ];
        for &a in &edges {
            let exp_neg = a.checked_neg().unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
            let got_neg = eval_nssa_program(&p_neg, &[NssaArg::Scalar(a as u64)], 10_000)
                .expect("neg")
                .0;
            assert_eq!(got_neg, exp_neg, "neg({a})");

            for &b in &edges {
                let args = [NssaArg::Scalar(a as u64), NssaArg::Scalar(b as u64)];
                let exp_add = a.checked_add(b).unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
                let got_add = eval_nssa_program(&p_add, &args, 10_000).expect("add").0;
                assert_eq!(got_add, exp_add, "add({a}, {b})");

                let exp_sub = a.checked_sub(b).unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
                let got_sub = eval_nssa_program(&p_sub, &args, 10_000).expect("sub").0;
                assert_eq!(got_sub, exp_sub, "sub({a}, {b})");

                let exp_mul = a.checked_mul(b).unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
                let got_mul = eval_nssa_program(&p_mul, &args, 10_000).expect("mul").0;
                assert_eq!(got_mul, exp_mul, "mul({a}, {b})");
            }
        }

        // Randomized 1,000-case differential check on checked signed & unsigned multiplication
        let p_umul = noble_ssa_ast::parse_store_world_ssa(
            &transpile_rust_to_nssa_with_dialect(
                "pub fn umul(a: u64, b: u64) -> i64 { return (a * b) as i64; }",
                LoweringDialect::CheckedScaffolding,
            )
            .expect("umul")
            .nssa_source,
        )
        .expect("parse umul");
        let mut rng = DeterministicRng::new(0xd10c_cafe_beef_0001);
        for _ in 0..1_000 {
            // Mix full 64-bit, 32-bit, and small values so both overflow and non-overflow branches are hit
            let shift_a = (rng.next_range(65)) as u32;
            let shift_b = (rng.next_range(65)) as u32;
            let a = if shift_a == 64 { 0 } else { rng.next_u64() >> shift_a };
            let b = if shift_b == 64 { 0 } else { rng.next_u64() >> shift_b };
            let exp_u = a
                .checked_mul(b)
                .map(|v| v as i64)
                .unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
            let got_u = eval_nssa_program(&p_umul, &[NssaArg::Scalar(a), NssaArg::Scalar(b)], 10_000)
                .expect("umul")
                .0;
            assert_eq!(got_u, exp_u, "umul({a:#x}, {b:#x})");

            let sa = a as i64;
            let sb = b as i64;
            let exp_s = sa.checked_mul(sb).unwrap_or(CHECKED_ERR_ARITH_OVERFLOW);
            let got_s = eval_nssa_program(&p_mul, &[NssaArg::Scalar(a), NssaArg::Scalar(b)], 10_000)
                .expect("smul")
                .0;
            assert_eq!(got_s, exp_s, "smul({sa}, {sb})");
        }
    }

    #[test]
    fn d10_checked_dialect_oob_index_read_write_slice_and_c_subset_fail_closed() {
        // 1. Const-extent read & write
        let src_rw = r#"
/// @pre writable_const 0 4
pub fn checked_rw(buf: &mut [u8], idx: u64, val: u64) -> i64 {
    let old: u64 = buf[idx] as u64;
    buf[idx] = val as u8;
    return old as i64;
}
"#;
        let out_rw =
            transpile_rust_to_nssa_with_dialect(src_rw, LoweringDialect::CheckedScaffolding)
                .expect("checked rw");
        let prog_rw = noble_ssa_ast::parse_store_world_ssa(&out_rw.nssa_source).expect("parse rw");
        let (ret_ok, bufs_ok) = eval_nssa_program(
            &prog_rw,
            &[
                NssaArg::Buf(vec![11, 22, 33, 44]),
                NssaArg::Scalar(2),
                NssaArg::Scalar(99),
            ],
            10_000,
        )
        .expect("in-bounds rw");
        assert_eq!(ret_ok, 33);
        assert_eq!(bufs_ok[0].as_deref(), Some(&[11, 22, 99, 44][..]));

        let (ret_oob, bufs_oob) = eval_nssa_program(
            &prog_rw,
            &[
                NssaArg::Buf(vec![11, 22, 33, 44]),
                NssaArg::Scalar(4),
                NssaArg::Scalar(99),
            ],
            10_000,
        )
        .expect("OOB must fail closed with error code instead of trapping VM");
        assert_eq!(ret_oob, CHECKED_ERR_INDEX_OOB);
        assert_eq!(bufs_oob[0].as_deref(), Some(&[11, 22, 33, 44][..]));

        // 2. Multi-byte read pre-wrap guard (idx = u64::MAX must NOT wrap `idx + 4`!)
        let src_u32_read = r#"
/// @pre readable_const 0 8
pub fn checked_u32_load(buf: &[u8], off: u64) -> i64 {
    let w: u64 = read_u32_le(buf, off) as u64;
    return w as i64;
}
"#;
        let out_u32 =
            transpile_rust_to_nssa_with_dialect(src_u32_read, LoweringDialect::CheckedScaffolding)
                .expect("checked u32 load");
        let prog_u32 = noble_ssa_ast::parse_store_world_ssa(&out_u32.nssa_source).expect("parse");
        let buf8 = vec![1, 2, 3, 4, 0x10, 0x20, 0x30, 0x40];
        assert_eq!(
            eval_nssa_program(&prog_u32, &[NssaArg::Buf(buf8.clone()), NssaArg::Scalar(4)], 10_000)
                .expect("in-bounds u32")
                .0,
            0x4030_2010
        );
        assert_eq!(
            eval_nssa_program(&prog_u32, &[NssaArg::Buf(buf8.clone()), NssaArg::Scalar(5)], 10_000)
                .expect("oob u32 off=5")
                .0,
            CHECKED_ERR_INDEX_OOB
        );
        assert_eq!(
            eval_nssa_program(
                &prog_u32,
                &[NssaArg::Buf(buf8), NssaArg::Scalar(u64::MAX)],
                10_000
            )
            .expect("pre-wrap oob off=u64::MAX")
            .0,
            CHECKED_ERR_INDEX_OOB
        );

        // 3. Dynamic `@pre readable_slice 0 1 16`
        let src_slice = r#"
/// @pre readable_slice 0 1 16
pub fn checked_slice_get(buf: &[u8], len: u64, idx: u64) -> i64 {
    return buf[idx] as i64;
}
"#;
        let out_slice =
            transpile_rust_to_nssa_with_dialect(src_slice, LoweringDialect::CheckedScaffolding)
                .expect("checked slice");
        let prog_slice =
            noble_ssa_ast::parse_store_world_ssa(&out_slice.nssa_source).expect("parse slice");
        assert_eq!(
            eval_nssa_program(
                &prog_slice,
                &[
                    NssaArg::Buf(vec![5, 6, 7, 8, 9]),
                    NssaArg::Scalar(5),
                    NssaArg::Scalar(4)
                ],
                10_000
            )
            .expect("ok slice")
            .0,
            9
        );
        assert_eq!(
            eval_nssa_program(
                &prog_slice,
                &[
                    NssaArg::Buf(vec![5, 6, 7, 8, 9]),
                    NssaArg::Scalar(5),
                    NssaArg::Scalar(5)
                ],
                10_000
            )
            .expect("oob slice")
            .0,
            CHECKED_ERR_INDEX_OOB
        );
        // len exceeding declared max_len=16 also fails closed
        assert_eq!(
            eval_nssa_program(
                &prog_slice,
                &[
                    NssaArg::Buf(vec![0; 20]),
                    NssaArg::Scalar(17),
                    NssaArg::Scalar(0)
                ],
                10_000
            )
            .expect("len > max_len")
            .0,
            CHECKED_ERR_INDEX_OOB
        );

        // 4. First-trap-wins: arithmetic overflow before indexing returns ARITH_OVERFLOW, never loads!
        let src_first_wins = r#"
/// @pre readable_const 0 4
pub fn checked_chain(buf: &[u8], a: u64, b: u64) -> i64 {
    let idx: u64 = a + b;
    let byte: u64 = buf[idx] as u64;
    return byte as i64;
}
"#;
        let out_chain =
            transpile_rust_to_nssa_with_dialect(src_first_wins, LoweringDialect::CheckedScaffolding)
                .expect("checked chain");
        let prog_chain =
            noble_ssa_ast::parse_store_world_ssa(&out_chain.nssa_source).expect("parse chain");
        assert_eq!(
            eval_nssa_program(
                &prog_chain,
                &[
                    NssaArg::Buf(vec![10, 20, 30, 40]),
                    NssaArg::Scalar(u64::MAX),
                    NssaArg::Scalar(1)
                ],
                10_000
            )
            .expect("first trap wins")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
        assert_eq!(
            eval_nssa_program(
                &prog_chain,
                &[
                    NssaArg::Buf(vec![10, 20, 30, 40]),
                    NssaArg::Scalar(2),
                    NssaArg::Scalar(3)
                ],
                10_000
            )
            .expect("oob after valid add")
            .0,
            CHECKED_ERR_INDEX_OOB
        );

        // 5. Missing `@pre` extent fails closed at transpile time in CheckedScaffolding
        let src_unbounded_buf = r#"
pub fn missing_pre(buf: &[u8], idx: u64) -> i64 {
    return buf[idx] as i64;
}
"#;
        let err_missing = transpile_rust_to_nssa_with_dialect(
            src_unbounded_buf,
            LoweringDialect::CheckedScaffolding,
        )
        .expect_err("checked dialect MUST fail closed when buffer lacks @pre bound");
        assert_eq!(err_missing.code, "E_R2N_CHECKED_MISSING_BUF_BOUND");

        // 6. C-subset checked scaffolding (plain C unsigned `+` and `buf[i]` both fail closed!)
        let c_src = r#"
// @pre readable_const 0 4
int64_t c_checked_load_add(const uint8_t *buf, uint64_t idx, uint64_t delta) {
    uint64_t b = (uint64_t)buf[idx];
    uint64_t total = b + delta;
    return (int64_t)total;
}
"#;
        let out_c = transpile_c_to_nssa_with_dialect(c_src, LoweringDialect::CheckedScaffolding)
            .expect("checked C");
        assert!(out_c.metadata.scaffolding_only());
        assert_eq!(
            out_c.metadata.authority_target(),
            AUTHORITY_TARGET_EMITTED_NSSA_ONLY
        );
        let prog_c = noble_ssa_ast::parse_store_world_ssa(&out_c.nssa_source).expect("parse C");
        assert_eq!(
            eval_nssa_program(
                &prog_c,
                &[
                    NssaArg::Buf(vec![1, 2, 3, 4]),
                    NssaArg::Scalar(3),
                    NssaArg::Scalar(10)
                ],
                10_000
            )
            .expect("c ok")
            .0,
            14
        );
        assert_eq!(
            eval_nssa_program(
                &prog_c,
                &[
                    NssaArg::Buf(vec![1, 2, 3, 4]),
                    NssaArg::Scalar(4),
                    NssaArg::Scalar(10)
                ],
                10_000
            )
            .expect("c oob")
            .0,
            CHECKED_ERR_INDEX_OOB
        );
        assert_eq!(
            eval_nssa_program(
                &prog_c,
                &[
                    NssaArg::Buf(vec![1, 2, 3, 4]),
                    NssaArg::Scalar(2),
                    NssaArg::Scalar(u64::MAX)
                ],
                10_000
            )
            .expect("c overflow")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
    }

    #[test]
    fn d10_only_filter_returns_non_admittable_dev_diagnostic_for_rust_and_c() {
        let multi_rust = r#"
/// @pre arg_bounds 0 0 100
/// @model ret == x + 1
pub fn alpha_fast(x: u64) -> i64 {
    // @cut x <= 100
    return (x + 1u64) as i64;
}

/// @pre readable_const 0 4
pub fn alpha_checked(buf: &[u8], idx: u64) -> i64 {
    return buf[idx] as i64;
}

/// @pre readable_const 0 4
/// @pre arg_bounds 1 0 4
pub fn beta_wip_broken(buf: &[u8], idx: u64) -> i64 {
    return buf[idx] as i64;
}
"#;
        // Exact match skips broken sibling `beta_wip_broken` and `alpha_checked`
        let diag_exact = run_dev_only_filter(multi_rust, "alpha_fast", LoweringDialect::Strict)
            .expect("exact --only match");
        assert_eq!(diag_exact.schema(), DEV_DIAGNOSTIC_SCHEMA);
        assert_eq!(diag_exact.trust_role(), DEV_DIAGNOSTIC_TRUST_ROLE);
        assert!(!diag_exact.admitted());
        assert!(diag_exact.partial_module_filter());
        assert!(diag_exact.scaffolding_only());
        assert_eq!(
            diag_exact.authority_target(),
            AUTHORITY_TARGET_EMITTED_NSSA_ONLY
        );
        assert!(diag_exact.all_matched_ok());
        assert_eq!(diag_exact.matched_functions().len(), 1);
        assert_eq!(diag_exact.matched_functions()[0].fn_name(), "alpha_fast");
        assert_eq!(diag_exact.matched_functions()[0].proof_hints().len(), 2);
        assert_eq!(
            diag_exact.skipped_functions(),
            &["alpha_checked".to_string(), "beta_wip_broken".to_string()]
        );
        let json = diag_exact.to_json_pretty().expect("serialize DevDiagnostic");
        assert!(json.contains("\"admitted\": false"));
        assert!(json.contains("\"partial_module_filter\": true"));
        assert!(json.contains("\"scaffolding_only\": true"));
        assert!(json.contains("\"authority_target\": \"emitted_nssa_only\""));

        // Prefix match (`alpha`) checks both `alpha_fast` and `alpha_checked` under CheckedScaffolding
        let diag_prefix =
            run_dev_only_filter(multi_rust, "alpha", LoweringDialect::CheckedScaffolding)
                .expect("prefix --only match");
        assert!(!diag_prefix.admitted());
        assert!(diag_prefix.all_matched_ok());
        assert_eq!(diag_prefix.matched_functions().len(), 2);
        assert_eq!(diag_prefix.skipped_functions(), &["beta_wip_broken".to_string()]);

        // Focusing directly on broken function reports its error with exact original line number
        let diag_broken =
            run_dev_only_filter(multi_rust, "beta_wip_broken", LoweringDialect::Strict)
                .expect("dev diagnostic captures per-fn failure");
        assert!(!diag_broken.admitted());
        assert!(!diag_broken.all_matched_ok());
        let err = diag_broken.matched_functions()[0]
            .error()
            .expect("expected OOB error");
        assert_eq!(err.code(), "E_R2N_OOB_BOUNDARY");
        assert_eq!(err.line(), 17);

        // Fail-closed negative controls: empty filter & unmatched filter
        let err_empty = run_dev_only_filter(multi_rust, "   ", LoweringDialect::Strict)
            .expect_err("empty filter must fail");
        assert_eq!(err_empty.code, "E_R2N_INVALID_ONLY_FILTER");

        let err_none = run_dev_only_filter(multi_rust, "gamma", LoweringDialect::Strict)
            .expect_err("unmatched filter must fail");
        assert_eq!(err_none.code, "E_R2N_ONLY_NO_MATCH");

        // Multi-function C source with `--only`
        let multi_c = r#"
// @pre arg_bounds 0 0 10
int64_t c_one(uint64_t x) {
    return (int64_t)(x + 1ULL);
}

// @pre arg_bounds 0 0 10
int64_t c_two(uint64_t x) {
    return (int64_t)(x + 2ULL);
}
"#;
        let diag_c =
            run_dev_only_filter(multi_c, "c_two", LoweringDialect::Strict).expect("C --only");
        assert!(!diag_c.admitted());
        assert!(diag_c.all_matched_ok());
        assert_eq!(diag_c.matched_functions().len(), 1);
        assert_eq!(diag_c.matched_functions()[0].fn_name(), "c_two");
        assert_eq!(diag_c.matched_functions()[0].lang(), "c-subset");
        assert_eq!(diag_c.skipped_functions(), &["c_one".to_string()]);
    }

    #[test]
    fn d10_checked_dialect_loop_abort_assign_ops_shift_and_bound_traps() {
        // Loop abort on OOB & checked `+=` overflow
        let src_loop = r#"
/// @pre readable_const 0 4
pub fn checked_loop_sum(buf: &[u8], len: u64, init: u64) -> i64 {
    let mut acc: u64 = init;
    for i in 0..len {
        let b: u64 = buf[i] as u64;
        acc += b;
    }
    return acc as i64;
}
"#;
        let out_loop =
            transpile_rust_to_nssa_with_dialect(src_loop, LoweringDialect::CheckedScaffolding)
                .expect("checked loop");
        let prog_loop =
            noble_ssa_ast::parse_store_world_ssa(&out_loop.nssa_source).expect("parse loop");
        assert_eq!(
            eval_nssa_program(
                &prog_loop,
                &[
                    NssaArg::Buf(vec![10, 20, 30, 40]),
                    NssaArg::Scalar(4),
                    NssaArg::Scalar(5)
                ],
                10_000
            )
            .expect("ok loop")
            .0,
            105
        );
        // len = 5 triggers OOB at i = 4 and aborts cleanly with CHECKED_ERR_INDEX_OOB
        assert_eq!(
            eval_nssa_program(
                &prog_loop,
                &[
                    NssaArg::Buf(vec![10, 20, 30, 40]),
                    NssaArg::Scalar(5),
                    NssaArg::Scalar(0)
                ],
                10_000
            )
            .expect("oob loop")
            .0,
            CHECKED_ERR_INDEX_OOB
        );
        // init = u64::MAX triggers `+=` overflow at i = 0 and aborts with CHECKED_ERR_ARITH_OVERFLOW
        assert_eq!(
            eval_nssa_program(
                &prog_loop,
                &[
                    NssaArg::Buf(vec![10, 20, 30, 40]),
                    NssaArg::Scalar(4),
                    NssaArg::Scalar(u64::MAX)
                ],
                10_000
            )
            .expect("overflow loop")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );

        // Checked `-=` underflow and checked shift >= 64
        let src_sub_shift = r#"
pub fn checked_sub_assign_and_shift(a: u64, b: u64, sh: u64) -> i64 {
    let mut x: u64 = a;
    x -= b;
    let y: u64 = x << sh;
    return y as i64;
}
"#;
        let out_ss =
            transpile_rust_to_nssa_with_dialect(src_sub_shift, LoweringDialect::CheckedScaffolding)
                .expect("checked sub/shift");
        let prog_ss = noble_ssa_ast::parse_store_world_ssa(&out_ss.nssa_source).expect("parse");
        assert_eq!(
            eval_nssa_program(
                &prog_ss,
                &[NssaArg::Scalar(10), NssaArg::Scalar(4), NssaArg::Scalar(2)],
                10_000
            )
            .expect("ok")
            .0,
            24
        );
        assert_eq!(
            eval_nssa_program(
                &prog_ss,
                &[NssaArg::Scalar(3), NssaArg::Scalar(4), NssaArg::Scalar(1)],
                10_000
            )
            .expect("sub underflow")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
        assert_eq!(
            eval_nssa_program(
                &prog_ss,
                &[NssaArg::Scalar(10), NssaArg::Scalar(4), NssaArg::Scalar(64)],
                10_000
            )
            .expect("shift >= 64")
            .0,
            CHECKED_ERR_ARITH_OVERFLOW
        );
    }
}
