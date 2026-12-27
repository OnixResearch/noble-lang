#![no_std]
#![forbid(unsafe_code)]
//! Out-of-TCB `#![no_std]` + `alloc` verification extensions (`noble-verify-ext`).
//!
//! Houses non-minimal provenance, upgrade-gate, parity-wrapper, and proof-commit
//! derivation modules carved cleanly out of the minimal Option B TCB crate
//! `noble-verify-core`. Neither `noble-pcc` nor `noble-witness-check` depends
//! on this crate.
extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod binary_delta_encoder;
pub mod canonical_admit_core;
pub mod flat_ssa_dag;
pub mod npkg_recipe;
pub mod npkg_v3_builder;
pub mod proof_commit;
pub mod proof_index;
pub mod recipe;
pub mod refinement_types;
pub mod vcgen_refine_pipeline;

pub use binary_delta_encoder::{
    encode_delta_from_dag, encode_delta_from_text_export, seal_nld1_payload_digest,
};
pub use canonical_admit_core::{
    canonical_admit_core, compute_canonical_delta_expr_blake3, CanonicalAdmitCoreOutcome,
    CanonicalAdmitCorePolicy, CanonicalSymbolReplayReceipt, CanonicalVerusBaseCheckpoint,
};
pub use flat_ssa_dag::{
    count_canon_pred_tree_nodes, count_store_world_stmt_tree_nodes, DagDigest, DagNodeId,
    FlatDagArena, FlatDagError, FlatDagNode, FlatWritableTableExtent, ReconstructedStoreWorldProg,
    E_FLAT_DAG_CAPACITY_EXCEEDED, E_FLAT_DAG_CYCLE, E_FLAT_DAG_DIGEST_MISMATCH,
    E_FLAT_DAG_DUPLICATE_NODE, E_FLAT_DAG_EMPTY, E_FLAT_DAG_INVALID_TAG, E_FLAT_DAG_MAGIC,
    E_FLAT_DAG_NON_CANONICAL_ORDER, E_FLAT_DAG_ROOT_TYPE_MISMATCH, E_FLAT_DAG_TRAILING_BYTES,
    E_FLAT_DAG_TRUNCATED, E_FLAT_DAG_VERSION, FLAT_DAG_NODE_DOMAIN, FLAT_DAG_WIRE_MAGIC,
    MAX_FLAT_DAG_ARITY, MAX_FLAT_DAG_BYTES, MAX_FLAT_DAG_DEPTH, MAX_FLAT_DAG_LIFT_BYTES,
    MAX_FLAT_DAG_NODES, MAX_FLAT_DAG_STRING_BYTES, MAX_FLAT_DAG_SW_CF_DEPTH,
    MAX_FLAT_DAG_SW_TREE_DEPTH, MAX_FLAT_DAG_TREE_NODES,
};
pub use noble_pcc_elf_core::ouroboros_binding_core;
pub use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core;
pub use noble_ssa_ast;
pub use npkg_recipe::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeError, NpkgRecipeProvenanceV1,
    NpkgSemanticDiff, NpkgSliceRecipeEntry, NpkgSliceSemanticDiff, NpkgUpgradeDecision,
    E_NPKG_RECIPE_DIGEST_MISMATCH, E_NPKG_RECIPE_DUPLICATE_ISA, E_NPKG_RECIPE_DUPLICATE_KEY,
    E_NPKG_RECIPE_EXTRA_SLICE, E_NPKG_RECIPE_INVALID_DIGEST, E_NPKG_RECIPE_INVALID_ISA,
    E_NPKG_RECIPE_INVALID_VALUE, E_NPKG_RECIPE_JSON_SYNTAX, E_NPKG_RECIPE_MISSING_FIELD,
    E_NPKG_RECIPE_MISSING_SLICE, E_NPKG_RECIPE_NESTED_INVALID, E_NPKG_RECIPE_SLICE_MISMATCH,
    E_NPKG_RECIPE_TOO_MANY_SLICES, E_NPKG_RECIPE_UNKNOWN_FIELD, E_NPKG_RECIPE_UNSUPPORTED_SCHEMA,
    E_NPKG_RECIPE_UTF8, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE, E_NPKG_WITNESS_CT_REQUIRED,
    E_NPKG_WITNESS_DIGEST_MISMATCH, E_NPKG_WITNESS_INVALID_CASTORE_ROOT,
    E_NPKG_WITNESS_INVALID_CHUNKS, E_NPKG_WITNESS_INVALID_TRACE, E_NPKG_WITNESS_SIZE_GREW,
    E_NPKG_WITNESS_SLICE_MISMATCH, E_NPKG_WITNESS_STEP_BOUND_INCREASED,
    E_NPKG_WITNESS_UNSUPPORTED_SCHEMA, MANTLE_CASTORE_ROOT_PREFIX, MAX_NPKG_COMPACT_REWRITE_RULES,
    MAX_NPKG_COMPACT_WITNESS_CHUNKS, MAX_NPKG_COMPACT_WITNESS_JSON_BYTES,
    MAX_NPKG_METADATA_JSON_BYTES, MAX_NPKG_PROVENANCE_JSON_BYTES, MAX_NPKG_PROVENANCE_SLICES,
    NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1, NPKG_COMPACT_WITNESS_SCHEMA_V1,
    NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1, NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
};
pub use npkg_v3_builder::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
pub use proof_commit::{
    validate_proof_commit_hex64, verify_proof_commit_derivation,
    verify_proof_commit_derivation_pinned, KernelReplayReceipt, KernelReplayStatus,
    OfflineKernelName, PackageLmsAuthDigest, PinnedKernelBinaries, ProofAttestationDigest,
    ProofCommitBuildInputs, ProofCommitDerivationV1, ProofCommitError, ProofCommitVerdict,
    TripleKernelBundle, UntrustedAutomationKind, UntrustedAutomationProvenance,
    E_PROOF_COMMIT_ATTESTATION_MISMATCH, E_PROOF_COMMIT_DERIVATION_ID_MISMATCH,
    E_PROOF_COMMIT_DIGEST_CONFLATION, E_PROOF_COMMIT_DUPLICATE_KERNEL,
    E_PROOF_COMMIT_INVALID_DIGEST, E_PROOF_COMMIT_KERNEL_FAILED,
    E_PROOF_COMMIT_KERNEL_FLAG_VIOLATION, E_PROOF_COMMIT_KERNEL_INPUT_MISMATCH,
    E_PROOF_COMMIT_KERNEL_PIN_MISMATCH, E_PROOF_COMMIT_MISSING_KERNEL,
    E_PROOF_COMMIT_NANODA_STACK_MISMATCH, E_PROOF_COMMIT_NON_OFFLINE_SANDBOX,
    E_PROOF_COMMIT_SORRY_FORBIDDEN, E_PROOF_COMMIT_TCB_AUTOMATION_TAINT,
    E_PROOF_COMMIT_TOO_MANY_AUTOMATION_RECORDS, E_PROOF_COMMIT_TREE_ID_MISMATCH,
    E_PROOF_COMMIT_UNSUPPORTED_SCHEMA, E_PROOF_COMMIT_VERUS_GATE_FAILED,
    MAX_UNTRUSTED_AUTOMATION_RECORDS, PROOF_COMMIT_ATTESTATION_DIGEST_DOMAIN_V1,
    PROOF_COMMIT_DERIVATION_DIGEST_DOMAIN_V1, PROOF_COMMIT_LEAN_TOOLCHAIN_PIN,
    PROOF_COMMIT_NANODA_STACK_SIZE_BYTES, PROOF_COMMIT_SCHEMA_V1, PROOF_COMMIT_TREE_ID_DOMAIN_V1,
};

pub use proof_index::{
    ClaimKind, ProofIndex, ProofIndexEntry, ProofIndexError, ProofIndexKey, ProofIndexSummary,
    E_PROOF_INDEX_CONFLICTING_ENTRY, E_PROOF_INDEX_INVALID_VARIANT, PROOF_INDEX_DIGEST_DOMAIN,
    PROOF_INDEX_SCHEMA_V1,
};

pub use recipe::{
    alpha_normalize_nssa_source, alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3,
    evaluate_semantic_early_cutoff, validate_blake3_hex64, verify_caller_import_compatibility,
    verify_rewrite_trace_rule_hashes, NobleRecipeV1, NobleRecipeV1Params, RecipeError,
    RecipeLayerIdentity, RecipeTransformKind, SemanticCutoffDecision, E_RECIPE_DIGEST_MISMATCH,
    E_RECIPE_DUPLICATE_KEY, E_RECIPE_IDENT_COLLISION, E_RECIPE_INVALID_DIGEST,
    E_RECIPE_INVALID_IDENT, E_RECIPE_INVALID_VALUE, E_RECIPE_JSON_SYNTAX, E_RECIPE_MISSING_FIELD,
    E_RECIPE_OUTPUT_MISMATCH, E_RECIPE_PARAMS_TOO_LARGE, E_RECIPE_RESERVED_KEYWORD,
    E_RECIPE_STALE_CALLER_CONTRACT, E_RECIPE_TOOLCHAIN_MISMATCH, E_RECIPE_TOO_MANY_RULES,
    E_RECIPE_UNKNOWN_FIELD, E_RECIPE_UNPROVED_RULE, E_RECIPE_UNSUPPORTED_SCHEMA, E_RECIPE_UTF8,
    MAX_RECIPE_JSON_BYTES, MAX_RECIPE_PARAMS_JSON_BYTES, MAX_RECIPE_RULE_HASHES,
    NOBLE_RECIPE_DIGEST_DOMAIN_V1, NOBLE_RECIPE_SCHEMA_V1, NSSA_ALPHA_CANON_DIGEST_DOMAIN_V1,
};

pub use refinement_types::{
    alpha_rename_pred_var, canonicalize_pred_with_binder, compute_refine_type_id,
    format_canon_expr, format_canon_pred, instantiate_canon_pred, instantiate_with_fresh_binder,
    parse_refine_pred, parse_refined_fn_signature, parse_refined_type_ref, parse_type_alias_decl,
    CanonCmpOp, CanonFieldBase, CanonRefineExpr, CanonRefinePred, CanonicalPodStruct,
    CanonicalRefinedType, CapturePolicy, FreshBinderGenerator, PodFieldDecl, PodStructDecl,
    RefineArithOp, RefineBaseType, RefineCmpOp, RefineExpr, RefinePred, RefinePrimType,
    RefineTypeId, RefinedFnSignature, RefinedParamDecl, RefinedTypeRef, RefinementTypeEnv,
    TypeAliasDecl, E_REFINE_ALIAS_CYCLE, E_REFINE_BINDER_CAPTURE, E_REFINE_CAPACITY_EXCEEDED,
    E_REFINE_DEPTH_EXCEEDED, E_REFINE_DUPLICATE_DECL, E_REFINE_PARSE, E_REFINE_UNKNOWN_ALIAS,
    E_REFINE_UNSUPPORTED_PRED, REFINE_CONTRACT_ID_DOMAIN, REFINE_STRUCT_ID_DOMAIN,
    REFINE_TYPE_ID_DOMAIN,
};

pub use vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, compute_certified_bound_commitment,
    verify_native_refine_export_nostd, AnnotatedNssaSpec, AnnotatedSpecConfig,
    CertifiedNativeRefineReceipt, ConsumerNativeRefineStatement, LinearInsnBound,
    UntrustedLocationHints, VcGenRefineError, CALLEE_SAVED_R12_BIT, CALLEE_SAVED_R13_BIT,
    CALLEE_SAVED_R14_BIT, CALLEE_SAVED_R15_BIT, CALLEE_SAVED_RBP_BIT, CALLEE_SAVED_RBX_BIT,
    CALLEE_SAVED_VALID_MASK, CERTIFIED_BOUND_COMMITMENT_DOMAIN, E_VCGEN_BOUND_MISMATCH,
    E_VCGEN_HINT_DISPLACED, E_VCGEN_POST_UNPROVED, E_VCGEN_SPEC_MISMATCH, E_VCGEN_TAMPERED_BYTES,
    PINNED_VCGEN_REFINE_BASE_DECLS, VCGEN_ABI_ID_DOMAIN, VCGEN_BRIDGE_MODULE,
    VCGEN_BRIDGE_THEOREM_REF, VCGEN_CLAIM_ID_DOMAIN, VCGEN_CONTRACT_ID_DOMAIN, VCGEN_DEF_ABI_ID,
    VCGEN_DEF_ARTIFACT_BYTES, VCGEN_DEF_BOUND_A, VCGEN_DEF_BOUND_B,
    VCGEN_DEF_CERTIFIED_BOUND_BLAKE3, VCGEN_DEF_CONTRACT_ID, VCGEN_DEF_POST_BLAKE3,
    VCGEN_DEF_SPEC_ID, VCGEN_OBLIGATION_CONST, VCGEN_OBLIGATION_PREAMBLE_LEAN,
    VCGEN_RECEIPT_DIGEST_DOMAIN, VCGEN_REFINE_MODULE, VCGEN_REFINE_THEOREM_REF,
    VCGEN_SPEC_ID_DOMAIN, VCGEN_STMT_DIGEST_DOMAIN,
};
