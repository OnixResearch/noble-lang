#![no_std]
#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` zero-POSIX verification core (`noble-verify-core`).
//!
//! Designed to compile cleanly for bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`) with ZERO OS, ZERO POSIX, ZERO `libc`, and ZERO `serde`:
//! - `pqc_lms`: NIST FIPS 202 (`keccak_f1600`, `sha3_384`, `sha3_512`, `shake256`) and
//!   NIST SP 800-208 / RFC 8554 1-level LMS (`H5` / `H10`) & 2-level HSS (`L = 2`) verification.
//! - `npkg_core`: Pure `&[u8]` `.npkg` v1 & v2 fat multi-ISA container integrity, flat symtab,
//!   `NFAT` directory, keyless BLAKE3 pin, and SP 800-208 LMS/HSS verification.
extern crate alloc;
#[cfg(test)]
extern crate std;
pub mod binary_delta_export; pub mod canonical_admit_core;
pub use canonical_admit_core::{
    canonical_admit_core, compute_canonical_delta_expr_blake3, CanonicalAdmitCoreOutcome,
    CanonicalAdmitCorePolicy, CanonicalSymbolReplayReceipt, CanonicalVerusBaseCheckpoint,
};
pub mod evidence;
pub mod lean_kernel_nostd;
pub mod linked_admission;
pub mod npkg_core; pub mod npkg_v3_core;
pub mod npkg_recipe;
pub mod option_b_dag;
pub mod pilot_binding;
pub mod ports;
pub mod pqc_lms;
pub mod proof_commit;
pub mod proof_index; pub mod recipe;
pub mod release_receipt_wire;
pub mod resource_bound;
pub mod store_linked;
pub mod vcgen_refine_pipeline;
pub mod wasm_t2; pub mod witness_envelope;
pub use store_linked::{
    build_nsto_bytes, compute_nsto_artifact_blake3, compute_nsto_code_blake3, parse_and_verify_nsto,
    parse_and_verify_nsto_pinned, ArtifactBaseTableCore, BaseTableSlot, NstoArtifact, NstoDepRecord,
    NstoEntrySpec, NstoEntryView, NstoError, NstoErrorKind, NstoIsa, NSTO_CODE_DIGEST_DOMAIN, NSTO_TABLE_DIGEST_DOMAIN,
};
pub use evidence::{
    repackage_evidence, verify_repackage_monotone, AdapterSoundnessMeta, AdmissionCapability,
    AdmissionPolicyError, AdmissionSlotBinding, AdmittedTargetModel, BridgeTransferredProperty,
    BridgedSourceModel, CallableCalleeWitness, CallerVisibleMemoryObligations,
    ConsumerAdmissionPolicy, ConsumerAuthorityToken, EntryPreconditionWitness,
    EstablishedProperties, EvidenceIdentities, ExecutionModel, LeakagePolicyEvidence,
    LeakagePolicyKind, ProofScope, ProjectionChoice, PropertyProjection, PropertyStatus,
    ReleaseProfile, ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence,
    StackInitialStateAssumption, TheoremRef, TrustedBridgeRule, ADMISSION_CAPABILITY_DIGEST_DOMAIN,
    ADMISSION_SLOT_BINDING_DIGEST_DOMAIN, CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN,
    EXECUTION_MODEL_DIGEST_DOMAIN, E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
    E_ADAPTER_VACUOUS_ENTRY_PRECONDITION, E_ADAPTER_WIDENED_GUARANTEE,
    E_ADAPTER_ZEROED_STACK_ASSUMPTION, E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
    E_ADMISSION_BOUND_REQUIRED, E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
    E_ADMISSION_CHECKER_DIGEST_MISMATCH, E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
    E_ADMISSION_LEAKAGE_POLICY_MISMATCH, E_ADMISSION_MISSING_ABI_RESTORATION,
    E_ADMISSION_MISSING_ACCESS_SAFETY, E_ADMISSION_MISSING_LEAKAGE_POLICY,
    E_ADMISSION_MISSING_RETURN_VALUE, E_ADMISSION_MISSING_SPEC_AGREEMENT,
    E_ADMISSION_MISSING_TERMINATION, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE, E_ADMISSION_SPEC_ID_MISMATCH,
    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH, E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
    E_ADMISSION_UNTRUSTED_BRIDGE, E_EVIDENCE_BOUND_MODEL_MISMATCH, E_EVIDENCE_INVALID_IDENTIFIER,
    E_EVIDENCE_STACK_BOUND_WRONG_UNIT, E_POLICY_CHECKER_DIGEST_REQUIRED, E_THEOREM_REF_INVALID,
};
pub use linked_admission::{
    check_call_site_leakage_compatibility, decode_call_rel32_at, encode_call_rel32,
    BuiltinCalleeKind, CalleeLeakageContract, CallerLeakageContext, CallerLinkedSpec,
    ConsumerLinkedAdmissionBundle, ConsumerLinkedGraph, DeclaredCallSite,
    EntryPreconditionBinding, ExecFnBinding, LinkedAdmissionError, LinkedCalleeBindingSpec,
    LinkedMemoryEffect, NestedCalleeLayout, ObserverModel, PeakStackFnBinding,
    ResolvedLinkedCallee, SecrecyLabel, ValidatedLinkedGraph, VerifiedCallEdge,
    ALL_BUILTIN_CALLEE_KINDS, E_LINKED_BOUND_WRONG_UNIT, E_LINKED_CALLEE_SUBSTITUTION,
    E_LINKED_CHECKER_MISMATCH, E_LINKED_CONTRACT_MISMATCH, E_LINKED_DEPENDENCY_CYCLE,
    E_LINKED_INVALID_IDENTIFIER, E_LINKED_ISA_INELIGIBLE, E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
    E_LINKED_LEAKAGE_POLICY_WEAKENED, E_LINKED_LEAKAGE_SECRET_TO_PUBLIC, E_LINKED_MISSING_CALLEE,
    E_LINKED_MODEL_MISMATCH, E_LINKED_PLACEMENT_MISMATCH, E_LINKED_STACK_BUDGET_EXCEEDED,
    E_LINKED_TRANSITIVE_INCOMPATIBLE, E_LINKED_ZERO_PEAK_STACK, ISA_MASK_AVX2, ISA_MASK_AVX512BW,
    ISA_MASK_AVX512F, ISA_MASK_BASELINE_X86_64, ISA_MASK_BMI1, ISA_MASK_BMI2, ISA_MASK_POPCNT,
    ISA_PROFILE_AVX2, ISA_PROFILE_AVX512, ISA_PROFILE_BASELINE_X86_64,
    LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN, LINKED_ADMISSION_DIGEST_DOMAIN,
    LINKED_CALLEE_BINDING_DIGEST_DOMAIN, MAX_LINKED_GRAPH_DEPTH,
};
pub use pilot_binding::{
    ConsumerParsedNssa, ConsumerPilotStatement, ElfBindingMode, HintFragment, LocationHints,
    NssaSourceParserPort, PilotBindingError, ValidatedImageBinding, E_ELF_DYNAMIC_FORBIDDEN,
    E_ELF_NOT_ET_EXEC, E_ELF_PVH_PHYSICAL_INVALID, E_IMAGE_EXTRA_EXEC_BYTES,
    E_IMAGE_FRAGMENT_DISPLACED, E_IMAGE_FRAGMENT_DUPLICATE, E_IMAGE_INVALID_JUMP_TARGET,
    E_IMAGE_LOADER_BYTES_MISMATCH, E_IMAGE_UNDECLARED_BRANCH_TARGET, E_IMAGE_UNDECODABLE_GAP,
    E_IMAGE_UNDECODABLE_INSTRUCTION, E_PILOT_SOURCE_AUTHORITY_MISMATCH,
    E_PILOT_SOURCE_PARSE_FAILED, PILOT_STATEMENT_DIGEST_DOMAIN,
    VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN,
};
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
    PROOF_COMMIT_NANODA_STACK_SIZE_BYTES, PROOF_COMMIT_SCHEMA_V1,
    PROOF_COMMIT_TREE_ID_DOMAIN_V1,
};
pub use noble_pcc_elf_core::text_early_cutoff::{
    blake3_hash_nostd, evaluate_floating_npkg_cutoff, evaluate_floating_npkg_cutoff_from_bytes,
    Blake3HasherNoStd, CutoffChangeReason, FloatingNpkgEarlyCutoff, TextEarlyCutoffError,
    TextManifestDigestV1, PINNED_SPEC_MANIFEST_SCHEMA_V2, TEXT_MANIFEST_CUTOFF_DOMAIN_V1,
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
pub use release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment,
    compute_receipt_blake3_with_bound, ReceiptDigestInput, ReleaseReceiptWireError,
    ReleaseReceiptWireV2, E_RECEIPT_WIRE_DUPLICATE_KEY, E_RECEIPT_WIRE_INVALID_TYPE,
    E_RECEIPT_WIRE_JSON_SYNTAX, E_RECEIPT_WIRE_MISSING_FIELD, E_RECEIPT_WIRE_TOO_MANY_AXIOMS,
    E_RECEIPT_WIRE_UNKNOWN_FIELD, E_RECEIPT_WIRE_UTF8, MAX_RECEIPT_AXIOMS,
    RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
pub use resource_bound::{
    compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, InputParamRange,
    ProvenBound, ResourceBoundError, ResourceEvidence, ResourceUnit, E_BOUND_ACCOUNTING_MISMATCH,
    E_BOUND_ACCOUNTING_UNIT_MISMATCH, E_BOUND_DOMAIN_MISMATCH, E_BOUND_EMPTY_DOMAIN,
    E_BOUND_INVALID_DOMAIN, E_BOUND_JSON_INVALID, E_BOUND_MAX_DEPTH, E_BOUND_MISSING_THEOREM_REF,
    E_BOUND_OUT_OF_DOMAIN, E_BOUND_OVERFLOW, E_BOUND_PLACEHOLDER_FORBIDDEN, E_BOUND_UNDECLARED_VAR,
    E_BOUND_UNIT_MISMATCH, E_BOUND_UNKNOWN_VAR, MAX_BOUND_EXPR_DEPTH, PROVEN_BOUND_DIGEST_DOMAIN,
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
pub use witness_envelope::{
    AllocationWitness, CalleeDependencyEntry, DependencyWitness, FragmentLayoutEntry,
    LayoutWitness, RewriteSite, RewriteWitness, SlotLocationKind, SlotWitnessEntry,
    WitnessEnvelopeError, WitnessEnvelopeV1, E_WITNESS_DUPLICATE_FIELD, E_WITNESS_INVALID_VALUE,
    E_WITNESS_MISSING_FIELD, E_WITNESS_UNKNOWN_FIELD, E_WITNESS_UNSUPPORTED_VERSION,
    MAX_STRICT_JSON_DEPTH, WITNESS_ENVELOPE_DIGEST_DOMAIN, WITNESS_ENVELOPE_SCHEMA_V1,
};
pub use binary_delta_export::{
    compute_base_closure_blake3, decode_binary_delta_export,
    decode_binary_delta_export_with_limit, encode_delta_from_dag, encode_delta_from_text_export,
    seal_nld1_payload_digest, BinaryDeltaError, BinaryDeltaExport, BinaryDeltaHeader, DeltaDecl,
    DeltaDeclDetail, DeltaExpr, DeltaLevel, DeltaNameEntry, DeltaRecRule,
    E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DEPTH_EXCEEDED, E_DELTA_DUPLICATE_DECL,
    E_DELTA_ENCODE_FAILED, E_DELTA_FORBIDDEN_AXIOM, E_DELTA_INVALID_FLAGS, E_DELTA_INVALID_INDEX,
    E_DELTA_INVALID_MAGIC, E_DELTA_INVALID_NAT_LIT, E_DELTA_INVALID_TAG, E_DELTA_INVALID_UTF8,
    E_DELTA_LIMIT_EXCEEDED, E_DELTA_PAYLOAD_HASH_MISMATCH, E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_TRAILING_BYTES, E_DELTA_TRUNCATED, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
    E_DELTA_UNSUPPORTED_VERSION, MAX_DELTA_DECLS, MAX_DELTA_EXPRS, MAX_DELTA_LEVELS,
    MAX_DELTA_LIST_ITEMS, MAX_DELTA_NAMES, MAX_DELTA_RECURSION_DEPTH, MAX_DELTA_STRINGS,
    MAX_DELTA_STRING_BYTES, MAX_DELTA_WIRE_BYTES, NLD1_BASE_CLOSURE_DIGEST_DOMAIN,
    NLD1_HEADER_BYTES, NLD1_MAGIC, NLD1_PAYLOAD_DIGEST_DOMAIN, NLD1_SCHEMA_ID, NLD1_VERSION,
};
pub use lean_kernel_nostd::{
    check_export_dag_kernel, check_export_dag_kernel_with_mode,
    check_export_dag_kernel_with_observer, checkpoint_base_dag, checkpoint_base_dag_with_mode,
    checkpoint_base_env, checkpoint_base_env_with_mode, derive_delta_meaning_closure_blake3,
    guard_delta_unfold_observed, verify_binary_delta_export,
    verify_binary_delta_export_with_code_binding, verify_binary_delta_export_with_mode,
    verify_binary_delta_export_with_observer, verify_delta_against_base_checkpoint,
    BaseCheckpointRoots, BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaCodeBinding,
    DeltaUnfoldContext, DELTA_MEANING_CLOSURE_DOMAIN, E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
    DeltaUnfoldEvent, DeltaVerifyPolicy, KernelCheckLimits, KernelEvalMode, NoOpUnfoldObserver,
    NoStdKernelError, NoStdKernelReport, RecordingUnfoldObserver, UnfoldObserver,
    E_KERNEL_ALLOC_EXCEEDED, E_KERNEL_CYCLIC_DECL, E_KERNEL_DECL_LIMIT_EXCEEDED,
    E_KERNEL_DEPTH_EXCEEDED, E_KERNEL_FORBIDDEN_AXIOM, E_KERNEL_FUEL_EXHAUSTED,
    E_KERNEL_INVALID_IND, E_KERNEL_INVALID_PROJ, E_KERNEL_LEVEL_ARITY_MISMATCH,
    E_KERNEL_NOT_A_FUNCTION, E_KERNEL_NOT_A_TYPE, E_KERNEL_THEOREM_NOT_PROP,
    E_KERNEL_TYPE_MISMATCH, E_KERNEL_UNBOUND_BVAR, E_KERNEL_UNBOUND_LEVEL_PARAM,
    E_KERNEL_UNKNOWN_CONST,
};
pub use option_b_dag::{
    audit_option_b_export_nostd, decode_hex32_strict, AxiomPinnedExportDag, BinderInfo,
    ByteListLayout, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr,
    ExportLevel, ExportLit, ExportNameArena, ExportRecRule, NoStdOptionBBinding,
    OptionBNoStdAuditReport, OptionBNoStdError, OptionBNoStdExpectedDef,
    OptionBNoStdExpectedDefValue, OptionBNoStdExprAst, OptionBNoStdLevelAst, QuotKind,
    ReducibilityHint,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH, E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_PARSE_INVALID,
    E_NOSTD_OPTB_STMT_MISMATCH, E_NOSTD_OPTB_THEOREM_MISSING, E_NOSTD_OPTB_UNBOUND_CONST,
    MAX_NOSTD_DECODED_ARTIFACT_BYTES, MAX_NOSTD_EXPR_DEPTH, MAX_NOSTD_JSON_DEPTH,
    MAX_NOSTD_NDJSON_LINE_BYTES, NOSTD_PERMITTED_AXIOMS, NOSTD_PINNED_PERMITTED_AXIOM_PINS,
    OPTB_BASE_DECL_DIGEST_DOMAIN,
};
pub use ports::{
    wx_mark_tlb_flushed_with_witness, ArtifactByteSourcePort, CheckedExportReceipt,
    DisabledSandboxPort, ExecMemoryError, ExecMemoryPort, ExecRegionId, HashKernelPort,
    IcacheBarrierKind, IcacheFlushWitness, LmsVerifierPort, MonotonicClockPort, NoStdLeanKernel,
    NpkgVerifierPort, ProofKernelError, ProofKernelPort, RustHashKernel, RustLmsVerifier,
    RustNpkgVerifier, SandboxQuotas, SealedExecRegion, SimulatedWxMemoryPort,
    UntrustedElaborationRequest, UntrustedExportArtifact, WxPageState, ZeroTrustSandboxError,
    ZeroTrustSandboxPort, E_EXEC_MEM_ALREADY_SEALED, E_EXEC_MEM_CAPACITY_EXCEEDED,
    E_EXEC_MEM_OS_SYSCALL_FAILED, E_EXEC_MEM_OUT_OF_BOUNDS, E_EXEC_MEM_UNKNOWN_REGION,
    E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN, E_EXEC_MEM_WX_FORBIDDEN, E_EXEC_MEM_ZERO_SIZE,
    E_SANDBOX_DISABLED_IN_NOSTD, NOSTD_LEAN_KERNEL_ID,
};
pub use npkg_core::{
    canonical_npkg_lms_signing_message, canonical_npkg_lms_signing_message_v2,
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgAuthVerdict,
    NpkgContainerFormat, NpkgContainerView, NpkgCoreAuth, NpkgCoreError, NpkgCoreErrorKind,
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgFatSliceRecord, NpkgFlatSymbolEntry,
    NpkgLmsSigningInputs, NpkgLmsSigningInputsV2, NpkgStructuralView, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_KNOWN_FLAGS_MASK,
    NPKG_LMS_SIGNING_DOMAIN, NPKG_LMS_SIGNING_DOMAIN_V2, NPKG_MAGIC, NPKG_MAGIC_V2,
    NPKG_MAX_FILE_BYTES, NPKG_MAX_ISA_SLICES, NPKG_MAX_METADATA_BYTES, NPKG_MAX_SYMBOLS,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION,
    NPKG_VERSION_V2,
};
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
pub use pqc_lms::{
    canonical_approval_signing_message, canonical_receipt_signing_message,
    canonical_spec_manifest_signing_message, ct_root_eq, decode_hex, encode_hex, keccak_f1600,
    sha3_384, sha3_512, shake256, shake256_32, verify_hss_signature, verify_lms_signature,
    HssPublicKey, HssSignature, LmsError, LmsPublicKey, LmsSignature, LmsTreeHeight, PqcLmsError,
    VerifiedHssAudit, VerifiedLmsSignature, E_HSS_BAD_LEVELS, E_HSS_BAD_NSP,
    E_HSS_BAD_PUBKEY_LEN, E_HSS_BAD_SIG_LEN, E_HSS_HEIGHT_MISMATCH, E_LMS_BAD_HEX,
    E_LMS_BAD_PUBKEY_LEN, E_LMS_BAD_PUBKEY_TYPE, E_LMS_BAD_SIG_LEN, E_LMS_BAD_SIG_TYPE,
    E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
    HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5, HSS_L2_H10_ALGORITHM_LABEL,
    HSS_L2_H10_SIGNATURE_BYTES, HSS_L2_H5_ALGORITHM_LABEL, HSS_L2_H5_SIGNATURE_BYTES,
    HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_ALGORITHM_LABEL, LMS_APPROVAL_SIGNING_DOMAIN, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    LMS_H10_ALGORITHM_LABEL, LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT,
    LMS_MAX_LEAVES, LMS_MAX_MSG_BYTES, LMS_PUBKEY_BYTES, LMS_RECEIPT_SIGNING_DOMAIN,
    LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5, LMS_SIGNATURE_BYTES, LMS_SIG_PREFIX_BYTES,
    LMS_SPEC_MANIFEST_DOMAIN, LMS_TREE_HEIGHT,
};
