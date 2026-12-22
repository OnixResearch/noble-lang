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

