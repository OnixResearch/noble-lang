#![forbid(unsafe_code)]
//! Strictly untrusted Pure-Rust-Subset -> Canonical Noble SSA (`.nssa`) transpiler
//! and Automatic 4-Layer Dual-Spec Dossier / 100% Mutation-Kill Gate Synthesizer.

pub mod ast;
pub mod dossier;
pub mod lexer;
pub mod lower;
pub mod parsers;
pub mod x86_gate;

pub use ast::{RustFn, TranspileError, TranspileOutput};
pub use dossier::{
    blake3_domain_hex, canonical_json_string, render_dossier_markdown, synthesize_frozen_dossier,
    DossierError, FrozenSpecDossier,
};
pub use lower::transpile_rust_to_nssa;
pub use parser_exports::parse_rust_subset;

mod parser_exports {
    pub use crate::parser::parse_rust_subset;
}
pub mod parser;

#[cfg(test)]
mod tests {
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

        // Determinism check: transpiling twice yields bit-for-bit identical .nssa & ssa_blake3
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
        // Keep only the valid cases from DER corpus -> ALL negative mutants survive!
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

        // Same negative control on CBOR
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
