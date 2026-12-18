#![forbid(unsafe_code)]
//! Strictly untrusted Pure-Rust-Subset -> Canonical Noble SSA (`.nssa`) transpiler,
//! inline contract & concrete boundary/counterexample pre-checker,
//! and Automatic 4-Layer Dual-Spec Dossier / 100% Mutation-Kill Gate Synthesizer.

pub mod ast;
pub mod c_subset;
pub mod diff_fuzz;
pub mod dossier;
pub mod eval_json;
pub mod lexer;
pub mod lower;
pub mod parser;
pub mod parsers;
pub mod precheck;
pub mod x86_gate;

pub use ast::{
    ContractAnnotations, ContractClause, CtPolicyAnnotation, RustFn, SourceSpan, TranspileError,
    TranspileOutput,
};
pub use c_subset::{lift_source_to_nssa, parse_c_subset, transpile_c_to_nssa};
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
pub use lower::{lower_parsed_fn_to_nssa, transpile_rust_to_nssa};
pub use parser::parse_rust_subset;
pub use precheck::{precheck_rust_fn, PrecheckReport};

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
}
