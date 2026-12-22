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

pub mod canonical_admit_core;
pub mod npkg_recipe;
pub mod proof_commit;
pub mod proof_index;

pub use canonical_admit_core::{
    canonical_admit_core, compute_canonical_delta_expr_blake3, CanonicalAdmitCoreOutcome,
    CanonicalAdmitCorePolicy, CanonicalSymbolReplayReceipt, CanonicalVerusBaseCheckpoint,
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

pub use proof_index::{
    ClaimKind, ProofIndex, ProofIndexEntry, ProofIndexError, ProofIndexKey, ProofIndexSummary,
    E_PROOF_INDEX_CONFLICTING_ENTRY, E_PROOF_INDEX_INVALID_VARIANT, PROOF_INDEX_DIGEST_DOMAIN,
    PROOF_INDEX_SCHEMA_V1,
};
