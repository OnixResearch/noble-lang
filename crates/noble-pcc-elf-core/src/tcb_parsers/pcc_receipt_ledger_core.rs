//! Verus-verified Pure `#![no_std]` Zero-Dependency PCC Boundary Ledger,
//! Release Receipt Custody, LMS Signed Receipt Envelope, and Release Check
//! Admission Core (`noble-pcc-elf-core::tcb_parsers::pcc_receipt_ledger_core`).
//!
//! Shifts Noble's `noble-pcc::release::{boundary_ledger, receipt, check}` TCB
//! invariants left into Verus SMT proofs (`--no-cheating`):
//! - Boundary ledger schema, 4-layer identity hex, Vermilion core solver-provenance
//!   consistency, permitted axiom pin & deduplicated bitmask validation, claim-bound
//!   Option B manifest coupling, and domain-framed BLAKE3 digest verification
//!   ([`verify_boundary_claim_binding`], [`verify_boundary_audit_ledger_build`],
//!   [`verify_boundary_ledger_json_core`] -> [`VerifiedBoundaryLedgerWitness`]).
//! - Release receipt custody validation, strict lower-hex32 decoding, bound-authority
//!   coupling, consumer-generated statement authority policy, monotonic verification
//!   depth, toolchain pin custody, tamper detection, LMS receipt envelope policy,
//!   and proven-bound non-forgery verification
//!   ([`verify_receipt_mint_custody`], [`verify_receipt_proven_bound_custody`],
//!   [`verify_untrusted_receipt_custody`], [`verify_lms_receipt_envelope_custody`]
//!   -> [`VerifiedReceiptCustodyWitness`]).
//! - Release checker `.olean` warm-cache ban, pipeline manifest/export binding,
//!   19-point Option B cutover admission, triple-kernel quorum upgrade policy,
//!   verified stack-bound minting eligibility, and canonical BLAKE3 `claim_id`
//!   computation
//!   ([`verify_bound_obligation_cutover`], [`verify_release_check_admission`]
//!   -> [`VerifiedReleaseCheckWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]` — zero `assume`/`admit`/
//! `external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::admission_core::{
    validate_receipt_bound_authority_coupling, CoreStatementAuthority, CoreVerificationDepth,
    ReceiptBoundCoreError,
};
use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
#[cfg(verus_keep_ghost)]
use crate::blake3_core::{spec_digest_eq, spec_hasher_wf};
use crate::option_b_receipt_core::verify_option_b_receipt_witness;
use crate::receipt_admit_core::{
    classify_receipt_evidence, receipt_state_is_admitted, validate_proven_bound_non_forgery,
    CoreReceiptEvidenceKind, ProvenBoundNonForgeryError, ProvenBoundNonForgeryInput,
};
use crate::tcb_parsers::export_dag_parse_core::decode_hex32_nostd;
use crate::tcb_parsers::linked_admission_core::verify_receipt_quorum_upgrade_policy;
use crate::tcb_parsers::option_b_custody_core::{
    verify_depth_meets_minimum, verify_option_b_custody_chain, verify_statement_authority_policy,
    CoreCustodyError, CUSTODY_DEPTH_COMPILATION_VERIFIED, CUSTODY_DEPTH_SPEC_VERIFIED,
    CUSTODY_DEPTH_STATEMENT_CHECKED, CUSTODY_DEPTH_UNKNOWN,
};
use crate::tcb_parsers::release_checker_core::{
    check_no_olean_cache_configured, exact_bytes_eq, is_permitted_axiom_bytes,
    validate_option_b_cutover_admission, validate_verified_stack_bound_mint,
    OptionBCutoverAdmissionInput, ReleaseCheckerCoreError, PERMITTED_AXIOM_CLASSICAL_CHOICE,
    PERMITTED_AXIOM_PROPEXT, PERMITTED_AXIOM_QUOT_SOUND,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::release_checker_core::{
    spec_bytes_eq, spec_is_permitted_axiom, spec_option_b_cutover_admitted,
    RELEASE_CORE_NANODA_STACK_BYTES,
};

// ============================================================================
// 1. Canonical Top-Level Schema, Domain, Pin, and Error Code Constants
// ============================================================================

/// Canonical boundary audit ledger JSON schema identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_LEDGER_SCHEMA: &'static str = "noble-boundary-ledger/v1";

/// Canonical BLAKE3 domain separator for boundary audit ledger digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_LEDGER_DIGEST_DOMAIN: &'static str = "noble-boundary-ledger/v1";

/// Canonical offline boundary audit report schema identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OFFLINE_BOUNDARY_AUDIT_SCHEMA: &'static str = "noble-boundary-audit-offline/v1";

/// Canonical status tag for offline boundary audit reports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OFFLINE_BOUNDARY_AUDIT_STATUS: &'static str = "format_validated_unreplayed";

/// Canonical advisory note for offline boundary audit reports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OFFLINE_BOUNDARY_AUDIT_NOTE: &'static str = "offline revalidation only";

/// Canonical Vermilion core probe report JSON schema identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERMILION_CORE_PROBE_SCHEMA: &'static str = "noble-vermilion-core-probe/v3";

/// Canonical Vermilion core solver-provenance status strings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERMILION_SOLVER_PROVENANCE_STATUSES: [&'static str; 3] = [
    "measured_no_smt_discharge",
    "measured_smt_discharge",
    "unknown",
];

/// Canonical release receipt JSON schema identifier (`v2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_RELEASE_RECEIPT_SCHEMA: &'static str = "noble-pcc-release-receipt/v2";

/// Canonical LMS-signed release receipt envelope schema identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: &'static str =
    "noble-pcc-lms-signed-receipt-envelope/v1";

/// Canonical LMS dossier/receipt approval signature algorithm tag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_LMS_APPROVAL_SIGNATURE_KIND: &'static str = "lms_shake_m32_h5_cnsa2";

/// Canonical BLAKE3 domain separator for release claim IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_CLAIM_ID_DOMAIN: &'static str = "noble-pcc-release-claim-id/v1";

/// Canonical triple-kernel release trust model string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_RELEASE_TRUST_MODEL: &'static str =
    "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";

/// Mandatory strict 8 MiB `nanoda_bin` stack limit (`8_388_608` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608u64;

/// Maximum permitted axiom count in any release receipt (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_RECEIPT_AXIOMS: usize = 64usize;

/// Required independent kernel quorum count (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_REQUIRED_KERNEL_QUORUM: u8 = 3u8;

/// Option B subject kind string identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_OPTB_SUBJECT_KIND: &'static str = "option_b_verified_export";

/// Canonical valid subject kind strings (exact 10 closed subject kinds).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_VALID_SUBJECT_KINDS: [&'static str; 10] = [
    "leaf",
    "linked",
    "store_world",
    "store_world_regalloc",
    "store_world_regalloc_linked",
    "composed_nvme_auth_e2e",
    "composed_nvme_auth_parametric",
    "transition_spec",
    "option_b_verified_export",
    "store_world_superopt",
];

/// Canonical sorted permitted Lean 4.35 axiom names (ASCII BTreeSet order).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SORTED_PERMITTED_AXIOMS: [&'static str; 3] =
    ["Classical.choice", "Quot.sound", "propext"];

/// Bitmask bit for `Classical.choice` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_CLASSICAL_CHOICE: u8 = 1u8;

/// Bitmask bit for `Quot.sound` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_QUOT_SOUND: u8 = 2u8;

/// Bitmask bit for `propext` (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_BIT_PROPEXT: u8 = 4u8;

/// Maximum valid permitted axiom bitmask (`7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_MASK_MAX: u8 = 7u8;

/// Statement authority rank: absent (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTH_RANK_NONE: u8 = 0u8;

/// Statement authority rank: `consumer_generated` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTH_RANK_CONSUMER_GENERATED: u8 = 1u8;

/// Statement authority rank: `legacy_caller_supplied` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTH_RANK_LEGACY_CALLER_SUPPLIED: u8 = 2u8;

/// Exact ASCII bytes for `noble-boundary-ledger/v1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_LEDGER_SCHEMA_BYTES: [u8; 24] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8, 0x61u8,
    0x72u8, 0x79u8, 0x2du8, 0x6cu8, 0x65u8, 0x64u8, 0x67u8, 0x65u8, 0x72u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Exact ASCII bytes for `noble-pcc-release-receipt/v2`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_RECEIPT_SCHEMA_BYTES: [u8; 28] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x72u8, 0x65u8,
    0x6cu8, 0x65u8, 0x61u8, 0x73u8, 0x65u8, 0x2du8, 0x72u8, 0x65u8, 0x63u8, 0x65u8, 0x69u8, 0x70u8,
    0x74u8, 0x2fu8, 0x76u8, 0x32u8,
];

/// Exact ASCII bytes for `noble-pcc-lms-signed-receipt-envelope/v1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES: [u8; 40] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x6cu8, 0x6du8,
    0x73u8, 0x2du8, 0x73u8, 0x69u8, 0x67u8, 0x6eu8, 0x65u8, 0x64u8, 0x2du8, 0x72u8, 0x65u8, 0x63u8,
    0x65u8, 0x69u8, 0x70u8, 0x74u8, 0x2du8, 0x65u8, 0x6eu8, 0x76u8, 0x65u8, 0x6cu8, 0x6fu8, 0x70u8,
    0x65u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Exact ASCII bytes for `lms_shake_m32_h5_cnsa2`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_APPROVAL_SIG_KIND_BYTES: [u8; 22] = [
    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x73u8, 0x68u8, 0x61u8, 0x6bu8, 0x65u8, 0x5fu8, 0x6du8, 0x33u8,
    0x32u8, 0x5fu8, 0x68u8, 0x35u8, 0x5fu8, 0x63u8, 0x6eu8, 0x73u8, 0x61u8, 0x32u8,
];

/// Exact ASCII bytes for `noble-pcc-release-claim-id/v1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_CLAIM_ID_DOMAIN_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x72u8, 0x65u8,
    0x6cu8, 0x65u8, 0x61u8, 0x73u8, 0x65u8, 0x2du8, 0x63u8, 0x6cu8, 0x61u8, 0x69u8, 0x6du8, 0x2du8,
    0x69u8, 0x64u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Exact ASCII bytes for `lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_TRUST_MODEL_BYTES: [u8; 57] = [
    0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x34u8, 0x2eu8, 0x33u8, 0x35u8, 0x2bu8, 0x6eu8, 0x61u8, 0x6eu8,
    0x6fu8, 0x64u8, 0x61u8, 0x2du8, 0x38u8, 0x4du8, 0x42u8, 0x2bu8, 0x63u8, 0x6fu8, 0x6eu8, 0x2du8,
    0x72u8, 0x6fu8, 0x6eu8, 0x2du8, 0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8,
    0x2bu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x63u8, 0x68u8, 0x65u8, 0x63u8, 0x6bu8, 0x65u8, 0x72u8,
    0x2du8, 0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6eu8, 0x6fu8, 0x69u8, 0x64u8,
];

/// Exact ASCII bytes for `measured_no_smt_discharge`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERMILION_NO_SMT_BYTES: [u8; 25] = [
    0x6du8, 0x65u8, 0x61u8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x64u8, 0x5fu8, 0x6eu8, 0x6fu8, 0x5fu8,
    0x73u8, 0x6du8, 0x74u8, 0x5fu8, 0x64u8, 0x69u8, 0x73u8, 0x63u8, 0x68u8, 0x61u8, 0x72u8, 0x67u8,
    0x65u8,
];

/// Exact ASCII bytes for `measured_smt_discharge`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERMILION_SMT_BYTES: [u8; 22] = [
    0x6du8, 0x65u8, 0x61u8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x64u8, 0x5fu8, 0x73u8, 0x6du8, 0x74u8,
    0x5fu8, 0x64u8, 0x69u8, 0x73u8, 0x63u8, 0x68u8, 0x61u8, 0x72u8, 0x67u8, 0x65u8,
];

/// Exact ASCII bytes for `unknown`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERMILION_UNKNOWN_BYTES: [u8; 7] =
    [0x75u8, 0x6eu8, 0x6bu8, 0x6eu8, 0x6fu8, 0x77u8, 0x6eu8];

/// Exact ASCII bytes for `statement_checked`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEPTH_STATEMENT_CHECKED_BYTES: [u8; 17] = [
    0x73u8, 0x74u8, 0x61u8, 0x74u8, 0x65u8, 0x6du8, 0x65u8, 0x6eu8, 0x74u8, 0x5fu8, 0x63u8, 0x68u8,
    0x65u8, 0x63u8, 0x6bu8, 0x65u8, 0x64u8,
];

/// Exact ASCII bytes for `compilation_verified`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEPTH_COMPILATION_VERIFIED_BYTES: [u8; 20] = [
    0x63u8, 0x6fu8, 0x6du8, 0x70u8, 0x69u8, 0x6cu8, 0x61u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8,
    0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8,
];

/// Exact ASCII bytes for `spec_verified`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEPTH_SPEC_VERIFIED_BYTES: [u8; 13] = [
    0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x5fu8, 0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8, 0x65u8,
    0x64u8,
];

/// Exact ASCII bytes for `consumer_generated`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTH_CONSUMER_GENERATED_BYTES: [u8; 18] = [
    0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x75u8, 0x6du8, 0x65u8, 0x72u8, 0x5fu8, 0x67u8, 0x65u8, 0x6eu8,
    0x65u8, 0x72u8, 0x61u8, 0x74u8, 0x65u8, 0x64u8,
];

/// Exact ASCII bytes for `legacy_caller_supplied`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTH_LEGACY_CALLER_SUPPLIED_BYTES: [u8; 22] = [
    0x6cu8, 0x65u8, 0x67u8, 0x61u8, 0x63u8, 0x79u8, 0x5fu8, 0x63u8, 0x61u8, 0x6cu8, 0x6cu8, 0x65u8,
    0x72u8, 0x5fu8, 0x73u8, 0x75u8, 0x70u8, 0x70u8, 0x6cu8, 0x69u8, 0x65u8, 0x64u8,
];

/// Exact ASCII bytes for the 10 valid subject kinds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_LEAF_BYTES: [u8; 4] = [0x6cu8, 0x65u8, 0x61u8, 0x66u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_LINKED_BYTES: [u8; 6] = [0x6cu8, 0x69u8, 0x6eu8, 0x6bu8, 0x65u8, 0x64u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_STORE_WORLD_BYTES: [u8; 11] = [
    0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_STORE_WORLD_REGALLOC_BYTES: [u8; 20] = [
    0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8, 0x5fu8,
    0x72u8, 0x65u8, 0x67u8, 0x61u8, 0x6cu8, 0x6cu8, 0x6fu8, 0x63u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_STORE_WORLD_REGALLOC_LINKED_BYTES: [u8; 27] = [
    0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8, 0x5fu8,
    0x72u8, 0x65u8, 0x67u8, 0x61u8, 0x6cu8, 0x6cu8, 0x6fu8, 0x63u8, 0x5fu8, 0x6cu8, 0x69u8, 0x6eu8,
    0x6bu8, 0x65u8, 0x64u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_COMPOSED_NVME_E2E_BYTES: [u8; 22] = [
    0x63u8, 0x6fu8, 0x6du8, 0x70u8, 0x6fu8, 0x73u8, 0x65u8, 0x64u8, 0x5fu8, 0x6eu8, 0x76u8, 0x6du8,
    0x65u8, 0x5fu8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x5fu8, 0x65u8, 0x32u8, 0x65u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_COMPOSED_NVME_PARAM_BYTES: [u8; 29] = [
    0x63u8, 0x6fu8, 0x6du8, 0x70u8, 0x6fu8, 0x73u8, 0x65u8, 0x64u8, 0x5fu8, 0x6eu8, 0x76u8, 0x6du8,
    0x65u8, 0x5fu8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x5fu8, 0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8,
    0x65u8, 0x74u8, 0x72u8, 0x69u8, 0x63u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_TRANSITION_SPEC_BYTES: [u8; 15] = [
    0x74u8, 0x72u8, 0x61u8, 0x6eu8, 0x73u8, 0x69u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8, 0x73u8,
    0x70u8, 0x65u8, 0x63u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_OPTB_EXPORT_BYTES: [u8; 24] = [
    0x6fu8, 0x70u8, 0x74u8, 0x69u8, 0x6fu8, 0x6eu8, 0x5fu8, 0x62u8, 0x5fu8, 0x76u8, 0x65u8, 0x72u8,
    0x69u8, 0x66u8, 0x69u8, 0x65u8, 0x64u8, 0x5fu8, 0x65u8, 0x78u8, 0x70u8, 0x6fu8, 0x72u8, 0x74u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUBJ_STORE_WORLD_SUPEROPT_BYTES: [u8; 20] = [
    0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8, 0x5fu8,
    0x73u8, 0x75u8, 0x70u8, 0x65u8, 0x72u8, 0x6fu8, 0x70u8, 0x74u8,
];

// Canonical Boundary Ledger Error Code Constants (11)
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_INVALID_JSON: &'static str = "E_BOUNDARY_LEDGER_INVALID_JSON";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY: &'static str =
    "E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD: &'static str =
    "E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_SCHEMA_MISMATCH: &'static str = "E_BOUNDARY_LEDGER_SCHEMA_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_DIGEST_MISMATCH: &'static str = "E_BOUNDARY_LEDGER_DIGEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_INVALID_HEX: &'static str = "E_BOUNDARY_LEDGER_INVALID_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM: &'static str = "E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH: &'static str =
    "E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_INVALID_INPUT: &'static str = "E_BOUNDARY_LEDGER_INVALID_INPUT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_RECEIPT_MISMATCH: &'static str = "E_BOUNDARY_LEDGER_RECEIPT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID: &'static str =
    "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID";

/// Canonical strict-JSON error code triple `(duplicate_key, unknown_field, invalid_json)`
/// for boundary audit ledger parsing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_JSON_ERR_CODES: [&'static str; 3] = [
    E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
    E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
    E_BOUNDARY_LEDGER_INVALID_JSON,
];

// Canonical Release Receipt & LMS Envelope Error Code Constants (24)
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_VERIFICATION_DEPTH: &'static str =
    "E_RELEASE_RECEIPT_VERIFICATION_DEPTH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_STATEMENT_AUTHORITY: &'static str =
    "E_RELEASE_RECEIPT_STATEMENT_AUTHORITY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN: &'static str =
    "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_FORBIDDEN_AXIOM: &'static str = "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_DUPLICATE_AXIOM: &'static str = "E_RELEASE_RECEIPT_DUPLICATE_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH: &'static str =
    "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_BOUND_UNPROVED: &'static str = "E_RELEASE_RECEIPT_BOUND_UNPROVED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST: &'static str = "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_UNREPLAYED: &'static str = "E_RELEASE_RECEIPT_UNREPLAYED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_BOUND_EVIDENCE_MISMATCH: &'static str =
    "E_RELEASE_RECEIPT_BOUND_EVIDENCE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_SCHEMA: &'static str = "E_RELEASE_RECEIPT_SCHEMA";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_SUBJECT_KIND: &'static str = "E_RELEASE_RECEIPT_SUBJECT_KIND";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_TRUST_MODEL: &'static str = "E_RELEASE_RECEIPT_TRUST_MODEL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_STACK_LIMIT: &'static str = "E_RELEASE_RECEIPT_STACK_LIMIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_CON_RON_DECLS: &'static str = "E_RELEASE_RECEIPT_CON_RON_DECLS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_TOOLCHAIN_PIN: &'static str = "E_RELEASE_RECEIPT_TOOLCHAIN_PIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_TAMPERED: &'static str = "E_RELEASE_RECEIPT_TAMPERED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_ARTIFACT_MISMATCH: &'static str = "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_CLAIM_MISMATCH: &'static str = "E_RELEASE_RECEIPT_CLAIM_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_RECEIPT_HEX: &'static str = "E_RELEASE_RECEIPT_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_INVALID_HEX_DIGEST: &'static str = "E_RELEASE_INVALID_HEX_DIGEST";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID: &'static str =
    "E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_RECEIPT_ENVELOPE_SCHEMA: &'static str = "E_LMS_RECEIPT_ENVELOPE_SCHEMA";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_RECEIPT_SIGNATURE_KIND: &'static str = "E_LMS_RECEIPT_SIGNATURE_KIND";

// Canonical Release Check & Cutover Error Code Constants (8)
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_MANIFEST_MISMATCH: &'static str = "E_RELEASE_OPTB_MANIFEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN: &'static str =
    "E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_REPLAY_MISMATCH: &'static str = "E_RELEASE_OPTB_REPLAY_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_BINDING_MISMATCH: &'static str = "E_RELEASE_OPTB_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_TRUST_MODEL: &'static str = "E_RELEASE_TRUST_MODEL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_STACK_LIMIT_INVALID: &'static str = "E_RELEASE_STACK_LIMIT_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_OPTB_REPLAY_INCOMPLETE: &'static str = "E_RELEASE_OPTB_REPLAY_INCOMPLETE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_FORBIDDEN_AXIOM: &'static str = "E_RELEASE_FORBIDDEN_AXIOM";

// ============================================================================
// 2. Closed Error & Domain Tag Enums
// ============================================================================

/// Closed fail-closed error enum across boundary ledger, release receipt
/// custody, LMS receipt envelope, and release check admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccReceiptLedgerError {
    BoundarySchemaMismatch,
    BoundaryDigestMismatch,
    BoundaryInvalidHex,
    BoundaryUnpermittedAxiom,
    BoundaryAxiomPinMismatch,
    BoundaryInvalidInput,
    BoundaryReceiptMismatch,
    ReceiptInvalidDepth,
    ReceiptInvalidAuthority,
    ReceiptLegacyForbidden,
    ReceiptForbiddenAxiom,
    ReceiptDuplicateAxiom,
    ReceiptBoundTheoremMismatch,
    ReceiptBoundUnproved,
    ReceiptZeroBoundDigest,
    ReceiptUnreplayed,
    ReceiptBoundEvidenceMismatch,
    ReceiptSchemaMismatch,
    ReceiptSubjectKindInvalid,
    ReceiptTrustModelMismatch,
    ReceiptStackLimitMismatch,
    ReceiptConRonDeclsZero,
    ReceiptToolchainPinMismatch,
    ReceiptTampered,
    ReceiptArtifactMismatch,
    ReceiptClaimMismatch,
    ReceiptZeroCustodyDigest,
    InvalidHexDigest,
    ReceiptWitnessInvalid,
    LmsEnvelopeSchemaMismatch,
    LmsSignatureKindMismatch,
    OleanCacheForbidden,
    CutoverReplayMismatch,
    CutoverBindingMismatch,
    CutoverTrustModelMismatch,
    CutoverStackLimitInvalid,
    CutoverReplayIncomplete,
    CutoverForbiddenAxiom,
    CutoverManifestMismatch,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PccReceiptLedgerError {
    /// Return the exact canonical Noble error code string for this rejection.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(&self) -> &'static str {
        match *self {
            PccReceiptLedgerError::BoundarySchemaMismatch => E_BOUNDARY_LEDGER_SCHEMA_MISMATCH,
            PccReceiptLedgerError::BoundaryDigestMismatch => E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
            PccReceiptLedgerError::BoundaryInvalidHex => E_BOUNDARY_LEDGER_INVALID_HEX,
            PccReceiptLedgerError::BoundaryUnpermittedAxiom => E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM,
            PccReceiptLedgerError::BoundaryAxiomPinMismatch => E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH,
            PccReceiptLedgerError::BoundaryInvalidInput => E_BOUNDARY_LEDGER_INVALID_INPUT,
            PccReceiptLedgerError::BoundaryReceiptMismatch => E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
            PccReceiptLedgerError::ReceiptInvalidDepth => E_RELEASE_RECEIPT_VERIFICATION_DEPTH,
            PccReceiptLedgerError::ReceiptInvalidAuthority => E_RELEASE_RECEIPT_STATEMENT_AUTHORITY,
            PccReceiptLedgerError::ReceiptLegacyForbidden => {
                E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN
            }
            PccReceiptLedgerError::ReceiptForbiddenAxiom => E_RELEASE_RECEIPT_FORBIDDEN_AXIOM,
            PccReceiptLedgerError::ReceiptDuplicateAxiom => E_RELEASE_RECEIPT_DUPLICATE_AXIOM,
            PccReceiptLedgerError::ReceiptBoundTheoremMismatch => {
                E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH
            }
            PccReceiptLedgerError::ReceiptBoundUnproved => E_RELEASE_RECEIPT_BOUND_UNPROVED,
            PccReceiptLedgerError::ReceiptZeroBoundDigest => E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST,
            PccReceiptLedgerError::ReceiptUnreplayed => E_RELEASE_RECEIPT_UNREPLAYED,
            PccReceiptLedgerError::ReceiptBoundEvidenceMismatch => {
                E_RELEASE_RECEIPT_BOUND_EVIDENCE_MISMATCH
            }
            PccReceiptLedgerError::ReceiptSchemaMismatch => E_RELEASE_RECEIPT_SCHEMA,
            PccReceiptLedgerError::ReceiptSubjectKindInvalid => E_RELEASE_RECEIPT_SUBJECT_KIND,
            PccReceiptLedgerError::ReceiptTrustModelMismatch => E_RELEASE_RECEIPT_TRUST_MODEL,
            PccReceiptLedgerError::ReceiptStackLimitMismatch => E_RELEASE_RECEIPT_STACK_LIMIT,
            PccReceiptLedgerError::ReceiptConRonDeclsZero => E_RELEASE_RECEIPT_CON_RON_DECLS,
            PccReceiptLedgerError::ReceiptToolchainPinMismatch => E_RELEASE_RECEIPT_TOOLCHAIN_PIN,
            PccReceiptLedgerError::ReceiptTampered => E_RELEASE_RECEIPT_TAMPERED,
            PccReceiptLedgerError::ReceiptArtifactMismatch => E_RELEASE_RECEIPT_ARTIFACT_MISMATCH,
            PccReceiptLedgerError::ReceiptClaimMismatch => E_RELEASE_RECEIPT_CLAIM_MISMATCH,
            PccReceiptLedgerError::ReceiptZeroCustodyDigest => E_RELEASE_RECEIPT_HEX,
            PccReceiptLedgerError::InvalidHexDigest => E_RELEASE_INVALID_HEX_DIGEST,
            PccReceiptLedgerError::ReceiptWitnessInvalid => E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID,
            PccReceiptLedgerError::LmsEnvelopeSchemaMismatch => E_LMS_RECEIPT_ENVELOPE_SCHEMA,
            PccReceiptLedgerError::LmsSignatureKindMismatch => E_LMS_RECEIPT_SIGNATURE_KIND,
            PccReceiptLedgerError::OleanCacheForbidden => E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN,
            PccReceiptLedgerError::CutoverReplayMismatch => E_RELEASE_OPTB_REPLAY_MISMATCH,
            PccReceiptLedgerError::CutoverBindingMismatch => E_RELEASE_OPTB_BINDING_MISMATCH,
            PccReceiptLedgerError::CutoverTrustModelMismatch => E_RELEASE_TRUST_MODEL,
            PccReceiptLedgerError::CutoverStackLimitInvalid => E_RELEASE_STACK_LIMIT_INVALID,
            PccReceiptLedgerError::CutoverReplayIncomplete => E_RELEASE_OPTB_REPLAY_INCOMPLETE,
            PccReceiptLedgerError::CutoverForbiddenAxiom => E_RELEASE_FORBIDDEN_AXIOM,
            PccReceiptLedgerError::CutoverManifestMismatch => E_RELEASE_OPTB_MANIFEST_MISMATCH,
        }
    }
}

/// Closed Vermilion solver-provenance classification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreVermilionProvenance {
    MeasuredNoSmtDischarge,
    MeasuredSmtDischarge,
    Unknown,
}

/// Closed tri-state Z3 usage flag for Vermilion core boundary summaries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreZ3UsageTag {
    Null,
    True,
    False,
}

/// Convert an `Option<bool>` into the closed tri-state Z3 usage tag.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        opt.is_none() ==> res == CoreZ3UsageTag::Null,
        opt == Some(true) ==> res == CoreZ3UsageTag::True,
        opt == Some(false) ==> res == CoreZ3UsageTag::False,
))]
pub const fn z3_usage_from_option_bool(opt: Option<bool>) -> CoreZ3UsageTag {
    match opt {
        None => CoreZ3UsageTag::Null,
        Some(true) => CoreZ3UsageTag::True,
        Some(false) => CoreZ3UsageTag::False,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreZ3UsageTag {
    /// Convert an `Option<bool>` into the closed tri-state Z3 usage tag.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_option_bool(opt: Option<bool>) -> Self {
        z3_usage_from_option_bool(opt)
    }

    /// Encode the Z3 usage tag into the canonical boundary-ledger digest byte (`0/1/2`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            (*self == CoreZ3UsageTag::Null) ==> res == 0u8,
            (*self == CoreZ3UsageTag::True) ==> res == 1u8,
            (*self == CoreZ3UsageTag::False) ==> res == 2u8,
    ))]
    pub const fn digest_byte(&self) -> u8 {
        match *self {
            CoreZ3UsageTag::Null => 0u8,
            CoreZ3UsageTag::True => 1u8,
            CoreZ3UsageTag::False => 2u8,
        }
    }
}

/// Closed 10-variant subject kind classification matching `PCC_VALID_SUBJECT_KINDS`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreSubjectKindTag {
    Leaf,
    Linked,
    StoreWorld,
    StoreWorldRegalloc,
    StoreWorldRegallocLinked,
    ComposedNvmeAuthE2E,
    ComposedNvmeAuthParametric,
    TransitionSpec,
    OptionBVerifiedExport,
    StoreWorldSuperopt,
}

// ============================================================================
// 3. Three Private-Field Sealed Witnesses (+6 compile_fail,E0451 Doctests)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified boundary-ledger
/// validators ([`verify_boundary_claim_binding`],
/// [`verify_boundary_audit_ledger_build`], [`verify_boundary_ledger_json_core`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness;
/// let _forged = VerifiedBoundaryLedgerWitness {
///     is_option_b: true,
///     offline_digest_verified_only: true,
///     live_replayed: false,
///     nanoda_stack_bytes: 8_388_608,
///     declared_axiom_mask: 7,
///     vermilion_all_verified: false,
///     digest_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness;
/// let _forged_live = VerifiedBoundaryLedgerWitness {
///     is_option_b: false,
///     offline_digest_verified_only: false,
///     live_replayed: true,
///     nanoda_stack_bytes: 0,
///     declared_axiom_mask: 0,
///     vermilion_all_verified: true,
///     digest_verified: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBoundaryLedgerWitness {
    is_option_b: bool,
    offline_digest_verified_only: bool,
    live_replayed: bool,
    nanoda_stack_bytes: u64,
    declared_axiom_mask: u8,
    vermilion_all_verified: bool,
    digest_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBoundaryLedgerWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_is_option_b(*self)))]
    pub const fn is_option_b(&self) -> bool {
        self.is_option_b
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_offline_only(*self)))]
    pub const fn offline_digest_verified_only(&self) -> bool {
        self.offline_digest_verified_only
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_live_replayed(*self)))]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_nanoda_stack(*self)))]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_axiom_mask(*self)))]
    pub const fn declared_axiom_mask(&self) -> u8 {
        self.declared_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_vermilion_all(*self)))]
    pub const fn vermilion_all_verified(&self) -> bool {
        self.vermilion_all_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_blw_digest_verified(*self)))]
    pub const fn digest_verified(&self) -> bool {
        self.digest_verified
    }
}

/// Non-forgeable private-field witness minted ONLY by verified release-receipt
/// custody validators ([`verify_receipt_mint_custody`],
/// [`verify_receipt_proven_bound_custody`], [`verify_untrusted_receipt_custody`],
/// [`verify_lms_receipt_envelope_custody`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness;
/// let _forged = VerifiedReceiptCustodyWitness {
///     artifact_blake3: [1u8; 32],
///     claim_id: [2u8; 32],
///     source_closure_blake3: [3u8; 32],
///     base_closure_blake3: [4u8; 32],
///     export_blake3: [5u8; 32],
///     receipt_blake3: [6u8; 32],
///     nanoda_stack_bytes: 8_388_608,
///     depth_rank: 2,
///     authority_rank: 1,
///     live_replayed: false,
///     offline_non_live_authentication: true,
///     has_certified_bound: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness;
/// let _forged_live = VerifiedReceiptCustodyWitness {
///     artifact_blake3: [0u8; 32],
///     claim_id: [0u8; 32],
///     source_closure_blake3: [0u8; 32],
///     base_closure_blake3: [0u8; 32],
///     export_blake3: [0u8; 32],
///     receipt_blake3: [0u8; 32],
///     nanoda_stack_bytes: 8_388_608,
///     depth_rank: 3,
///     authority_rank: 1,
///     live_replayed: true,
///     offline_non_live_authentication: false,
///     has_certified_bound: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedReceiptCustodyWitness {
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    export_blake3: [u8; 32],
    receipt_blake3: [u8; 32],
    nanoda_stack_bytes: u64,
    depth_rank: u8,
    authority_rank: u8,
    live_replayed: bool,
    offline_non_live_authentication: bool,
    has_certified_bound: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedReceiptCustodyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_artifact(*self)))]
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_claim_id(*self)))]
    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_source_closure(*self)))]
    pub const fn source_closure_blake3(&self) -> [u8; 32] {
        self.source_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_base_closure(*self)))]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_export(*self)))]
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_receipt(*self)))]
    pub const fn receipt_blake3(&self) -> [u8; 32] {
        self.receipt_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_nanoda_stack(*self)))]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_depth_rank(*self)))]
    pub const fn depth_rank(&self) -> u8 {
        self.depth_rank
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_authority_rank(*self)))]
    pub const fn authority_rank(&self) -> u8 {
        self.authority_rank
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_live_replayed(*self)))]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_offline_non_live(*self)))]
    pub const fn offline_non_live_authentication(&self) -> bool {
        self.offline_non_live_authentication
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rcw_has_bound(*self)))]
    pub const fn has_certified_bound(&self) -> bool {
        self.has_certified_bound
    }
}

/// Non-forgeable private-field witness minted ONLY by verified release-check
/// admission validators ([`verify_bound_obligation_cutover`],
/// [`verify_release_check_admission`]).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`,
/// zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness;
/// let _forged = VerifiedReleaseCheckWitness {
///     artifact_blake3: [1u8; 32],
///     export_blake3: [2u8; 32],
///     base_closure_blake3: [3u8; 32],
///     nanoda_stack_bytes: 8_388_608,
///     nanoda_decls_checked: 1,
///     con_ron_decls_checked: 1,
///     axiom_count: 0,
///     consumer_stack_bound_eligible: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness;
/// let _forged_bound = VerifiedReleaseCheckWitness {
///     artifact_blake3: [0u8; 32],
///     export_blake3: [0u8; 32],
///     base_closure_blake3: [0u8; 32],
///     nanoda_stack_bytes: 0,
///     nanoda_decls_checked: 0,
///     con_ron_decls_checked: 0,
///     axiom_count: 0,
///     consumer_stack_bound_eligible: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedReleaseCheckWitness {
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    nanoda_stack_bytes: u64,
    nanoda_decls_checked: usize,
    con_ron_decls_checked: usize,
    axiom_count: usize,
    consumer_stack_bound_eligible: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedReleaseCheckWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_artifact(*self)))]
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_export(*self)))]
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_base_closure(*self)))]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_nanoda_stack(*self)))]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_nanoda_decls(*self)))]
    pub const fn nanoda_decls_checked(&self) -> usize {
        self.nanoda_decls_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_con_ron_decls(*self)))]
    pub const fn con_ron_decls_checked(&self) -> usize {
        self.con_ron_decls_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_axiom_count(*self)))]
    pub const fn axiom_count(&self) -> usize {
        self.axiom_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_rlw_stack_bound_eligible(*self)))]
    pub const fn consumer_stack_bound_eligible(&self) -> bool {
        self.consumer_stack_bound_eligible
    }
}

// ============================================================================
// 4. Structured Input Records (Exhaustive Destructuring, ZERO `..` Wildcards)
// ============================================================================

/// Pure `#![no_std]` Vermilion core boundary summary validation input.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VermilionSummaryInput<'a> {
    pub status_trimmed: &'a [u8],
    pub solver_provenance: &'a [u8],
    pub all_target_modules_fully_verified: bool,
    pub z3_usage: CoreZ3UsageTag,
    pub zero_smt_modules_empty: bool,
    pub total_obligations: u64,
    pub passed_obligations: u64,
    pub audited_verified_functions: u64,
    pub audited_verified_obligations: u64,
}

/// Pure `#![no_std]` input for binding a `ReleaseReceipt` + optional manifest
/// into a `ClaimBoundLedgerContext`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct BoundaryClaimBindInput<'a> {
    pub target_theorem_trimmed: &'a [u8],
    pub trust_model: &'a [u8],
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: usize,
    pub subject_kind: &'a [u8],
    pub depth_rank: u8,
    pub authority_rank: u8,
    pub artifact_hex: &'a [u8],
    pub claim_id_hex: &'a [u8],
    pub declared_axiom_mask: u8,
    pub allow_legacy: bool,
    pub has_manifest: bool,
    pub manifest_identity_matches: bool,
    pub source_closure_matches: bool,
    pub base_closure_matches: bool,
    pub expected_optb_claim_id: [u8; 32],
}

/// Pure `#![no_std]` input for offline boundary ledger JSON verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct BoundaryLedgerJsonInput<'a> {
    pub schema: &'a [u8],
    pub subject_kind: &'a [u8],
    pub target_theorem_trimmed: &'a [u8],
    pub required_hex_digests: [&'a [u8]; 8],
    pub manifest_blake3_hex: Option<&'a [u8]>,
    pub verification_depth: &'a [u8],
    pub statement_authority: Option<&'a [u8]>,
    pub trust_model: &'a [u8],
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub declared_axiom_mask: u8,
    pub vermilion: VermilionSummaryInput<'a>,
    pub permitted_axioms_match_pins: bool,
    pub residual_zero_smt_matches: bool,
    pub computed_ledger_blake3: &'a [u8],
    pub declared_ledger_blake3: &'a [u8],
}

/// Pure `#![no_std]` input for untrusted release receipt revalidation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct UntrustedReceiptCustodyInput<'a> {
    pub schema: &'a [u8],
    pub subject_kind: &'a [u8],
    pub trust_model: &'a [u8],
    pub expected_trust_model: &'a [u8],
    pub verification_depth: Option<&'a [u8]>,
    pub statement_authority: Option<&'a [u8]>,
    pub certified_bound_hex: Option<&'a [u8]>,
    pub require_consumer_generated: bool,
    pub nanoda_stack_size_bytes: u64,
    pub required_nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: usize,
    pub all_toolchain_pins_match: bool,
    pub axiom_count: usize,
    pub all_axioms_permitted: bool,
    pub axioms_unique: bool,
    pub digest_hexes: [&'a [u8]; 6],
    pub computed_receipt_hex: &'a [u8],
    pub declared_receipt_hex: &'a [u8],
    pub expected_artifact: [u8; 32],
    pub expected_claim_id: [u8; 32],
}

/// Pure `#![no_std]` input for full release checker admission & evidence minting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct ReleaseCheckAdmissionInput {
    pub has_warm_olean_cache: bool,
    pub cutover: OptionBCutoverAdmissionInput,
    pub artifact_blake3: [u8; 32],
    pub export_blake3: [u8; 32],
    pub base_closure_blake3: [u8; 32],
    pub axiom_count: usize,
    pub is_consumer_generated: bool,
    pub is_statement_checked: bool,
    pub has_verified_theorem: bool,
}

// ============================================================================
// 5. Verus Pure Specifications & Universal Refutation / Soundness Proofs
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

/// Spec predicate: byte is ASCII lowercase hexadecimal (`0-9` or `a-f`).
pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

/// Spec function: numeric value `0..=15` of a lowercase ASCII hex byte.
pub open spec fn spec_lower_hex_nibble(b: u8) -> u8 {
    if 0x30u8 <= b && b <= 0x39u8 {
        (b - 0x30u8) as u8
    } else {
        (b - 0x61u8 + 10u8) as u8
    }
}

/// Spec function: lowercase ASCII hex digit for a nibble `n < 16`.
pub open spec fn spec_encode_lower_hex_nibble(n: u8) -> u8 {
    if n < 10u8 {
        (0x30u8 + n) as u8
    } else {
        (0x61u8 + (n - 10u8)) as u8
    }
}

/// Spec predicate: byte slice is exactly 64 lowercase ASCII hex characters.
pub open spec fn spec_is_strict_lower_hex64(bytes: Seq<u8>) -> bool {
    bytes.len() == 64
        && (forall|i: int| 0 <= i < 64 ==> spec_is_lower_hex_byte(#[trigger] bytes[i]))
}

/// Spec predicate: byte is ASCII whitespace trimmed around hex digests.
pub open spec fn spec_is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0bu8 || b == 0x0cu8
}

/// Spec predicate: 32-byte digest contains at least one non-zero byte.
pub open spec fn spec_is_nonzero_32(d: Seq<u8>) -> bool {
    d.len() == 32 && (exists|i: int| 0 <= i < 32 && d[i] != 0u8)
}

/// Spec function: permitted axiom bit (`1`, `2`, `4`) or `0` if forbidden.
pub open spec fn spec_permitted_axiom_bit(ax: Seq<u8>) -> u8 {
    if spec_bytes_eq(ax, PERMITTED_AXIOM_CLASSICAL_CHOICE@) {
        AXIOM_BIT_CLASSICAL_CHOICE
    } else if spec_bytes_eq(ax, PERMITTED_AXIOM_QUOT_SOUND@) {
        AXIOM_BIT_QUOT_SOUND
    } else if spec_bytes_eq(ax, PERMITTED_AXIOM_PROPEXT@) {
        AXIOM_BIT_PROPEXT
    } else {
        0u8
    }
}

/// Spec predicate: valid 3-bit permitted axiom mask (`0..=7`).
pub open spec fn spec_valid_axiom_mask(mask: u8) -> bool {
    mask <= AXIOM_MASK_MAX
}

/// Spec predicate: exact match against any of the 10 closed subject kinds.
pub open spec fn spec_is_valid_subject_kind(s: Seq<u8>) -> bool {
    spec_bytes_eq(s, SUBJ_LEAF_BYTES@)
        || spec_bytes_eq(s, SUBJ_LINKED_BYTES@)
        || spec_bytes_eq(s, SUBJ_STORE_WORLD_BYTES@)
        || spec_bytes_eq(s, SUBJ_STORE_WORLD_REGALLOC_BYTES@)
        || spec_bytes_eq(s, SUBJ_STORE_WORLD_REGALLOC_LINKED_BYTES@)
        || spec_bytes_eq(s, SUBJ_COMPOSED_NVME_E2E_BYTES@)
        || spec_bytes_eq(s, SUBJ_COMPOSED_NVME_PARAM_BYTES@)
        || spec_bytes_eq(s, SUBJ_TRANSITION_SPEC_BYTES@)
        || spec_bytes_eq(s, SUBJ_OPTB_EXPORT_BYTES@)
        || spec_bytes_eq(s, SUBJ_STORE_WORLD_SUPEROPT_BYTES@)
}

/// Spec predicate: exact match against `option_b_verified_export`.
pub open spec fn spec_is_optb_subject_kind(s: Seq<u8>) -> bool {
    spec_bytes_eq(s, SUBJ_OPTB_EXPORT_BYTES@)
}

/// Spec function: strict verification-depth string to rank (`1/2/3`, else `0`).
pub open spec fn spec_parse_depth_rank(s: Seq<u8>) -> u8 {
    if spec_bytes_eq(s, DEPTH_STATEMENT_CHECKED_BYTES@) {
        CUSTODY_DEPTH_STATEMENT_CHECKED
    } else if spec_bytes_eq(s, DEPTH_COMPILATION_VERIFIED_BYTES@) {
        CUSTODY_DEPTH_COMPILATION_VERIFIED
    } else if spec_bytes_eq(s, DEPTH_SPEC_VERIFIED_BYTES@) {
        CUSTODY_DEPTH_SPEC_VERIFIED
    } else {
        CUSTODY_DEPTH_UNKNOWN
    }
}

/// Spec function: strict statement-authority string to rank (`1/2`, else `0`).
pub open spec fn spec_parse_authority_rank(s: Seq<u8>) -> u8 {
    if spec_bytes_eq(s, AUTH_CONSUMER_GENERATED_BYTES@) {
        AUTH_RANK_CONSUMER_GENERATED
    } else if spec_bytes_eq(s, AUTH_LEGACY_CALLER_SUPPLIED_BYTES@) {
        AUTH_RANK_LEGACY_CALLER_SUPPLIED
    } else {
        AUTH_RANK_NONE
    }
}

/// Spec function: parse Vermilion provenance bytes into closed enum.
pub open spec fn spec_parse_vermilion_provenance(s: Seq<u8>) -> Option<CoreVermilionProvenance> {
    if spec_bytes_eq(s, VERMILION_NO_SMT_BYTES@) {
        Some(CoreVermilionProvenance::MeasuredNoSmtDischarge)
    } else if spec_bytes_eq(s, VERMILION_SMT_BYTES@) {
        Some(CoreVermilionProvenance::MeasuredSmtDischarge)
    } else if spec_bytes_eq(s, VERMILION_UNKNOWN_BYTES@) {
        Some(CoreVermilionProvenance::Unknown)
    } else {
        None
    }
}

/// Spec predicate: Vermilion core boundary summary satisfies every consistency invariant.
pub open spec fn spec_vermilion_summary_valid(
    status_trimmed: Seq<u8>,
    solver_provenance: Seq<u8>,
    all_fully_verified: bool,
    z3_usage: CoreZ3UsageTag,
    zero_smt_modules_empty: bool,
    total_obligations: u64,
    passed_obligations: u64,
    audited_verified_functions: u64,
    audited_verified_obligations: u64,
) -> bool {
    let prov = spec_parse_vermilion_provenance(solver_provenance);
    status_trimmed.len() > 0
        && prov.is_some()
        && z3_usage != CoreZ3UsageTag::False
        && passed_obligations <= total_obligations
        && audited_verified_obligations <= passed_obligations
        && ((z3_usage == CoreZ3UsageTag::True)
            <==> (prov == Some(CoreVermilionProvenance::MeasuredSmtDischarge)))
        && !(prov == Some(CoreVermilionProvenance::MeasuredNoSmtDischarge)
            && (z3_usage != CoreZ3UsageTag::Null || zero_smt_modules_empty))
        && !(prov == Some(CoreVermilionProvenance::Unknown) && z3_usage != CoreZ3UsageTag::Null)
        && (!all_fully_verified
            || (total_obligations > 0
                && audited_verified_functions > 0
                && audited_verified_functions <= total_obligations
                && passed_obligations == total_obligations
                && audited_verified_obligations == total_obligations))
}

/// Spec predicate: boundary trust model & triple-kernel quorum flags hold.
pub open spec fn spec_boundary_trust_quorum_valid(
    trust_model: Seq<u8>,
    nanoda_stack_bytes: u64,
    con_ron_passed: bool,
    paranoid_passed: bool,
) -> bool {
    spec_bytes_eq(trust_model, RELEASE_TRUST_MODEL_BYTES@)
        && nanoda_stack_bytes == PCC_RELEASE_NANODA_STACK_BYTES
        && con_ron_passed
        && paranoid_passed
}

/// Spec predicate: legacy statement token may be minted from a receipt.
pub open spec fn spec_legacy_statement_token_valid(
    subject_kind: Seq<u8>,
    depth_rank: u8,
    authority_rank: u8,
) -> bool {
    spec_is_optb_subject_kind(subject_kind)
        && (depth_rank == CUSTODY_DEPTH_STATEMENT_CHECKED
            || authority_rank == AUTH_RANK_LEGACY_CALLER_SUPPLIED)
}

/// Spec predicate: Option B non-legacy authority & verification depth policy holds.
pub open spec fn spec_optb_claim_authority_ok(
    is_optb: bool,
    allow_legacy: bool,
    depth_rank: u8,
    authority_rank: u8,
) -> bool {
    !(is_optb && !allow_legacy)
        || (authority_rank == AUTH_RANK_CONSUMER_GENERATED
            && (depth_rank == CUSTODY_DEPTH_COMPILATION_VERIFIED
                || depth_rank == CUSTODY_DEPTH_SPEC_VERIFIED))
}

/// Spec predicate: LMS receipt envelope metadata matches canonical schema & signature kind.
pub open spec fn spec_lms_envelope_header_valid(
    schema: Seq<u8>,
    signature_kind: Seq<u8>,
) -> bool {
    spec_bytes_eq(schema, LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES@)
        && spec_bytes_eq(signature_kind, LMS_APPROVAL_SIG_KIND_BYTES@)
}

/// Spec predicate: release pipeline manifest-to-binding 4-digest coupling holds.
pub open spec fn spec_release_pipeline_manifest_valid(
    m_spec: Seq<u8>,
    m_contract: Seq<u8>,
    m_abi: Seq<u8>,
    m_closure: Seq<u8>,
    b_spec: Seq<u8>,
    b_contract: Seq<u8>,
    b_abi: Seq<u8>,
    p_closure: Seq<u8>,
) -> bool {
    spec_digest_eq(m_spec, b_spec)
        && spec_digest_eq(m_contract, b_contract)
        && spec_digest_eq(m_abi, b_abi)
        && spec_digest_eq(m_closure, p_closure)
}

/// Spec predicate: release pipeline export-to-manifest 2-digest coupling holds.
pub open spec fn spec_release_export_manifest_valid(
    m_ast: Seq<u8>,
    m_closure: Seq<u8>,
    e_ast: Seq<u8>,
    e_closure: Seq<u8>,
) -> bool {
    spec_digest_eq(m_ast, e_ast) && spec_digest_eq(m_closure, e_closure)
}

/// Closed spec accessors for opaque [`VerifiedBoundaryLedgerWitness`].
pub closed spec fn spec_blw_is_option_b(w: VerifiedBoundaryLedgerWitness) -> bool {
    w.is_option_b
}
pub closed spec fn spec_blw_offline_only(w: VerifiedBoundaryLedgerWitness) -> bool {
    w.offline_digest_verified_only
}
pub closed spec fn spec_blw_live_replayed(w: VerifiedBoundaryLedgerWitness) -> bool {
    w.live_replayed
}
pub closed spec fn spec_blw_nanoda_stack(w: VerifiedBoundaryLedgerWitness) -> u64 {
    w.nanoda_stack_bytes
}
pub closed spec fn spec_blw_axiom_mask(w: VerifiedBoundaryLedgerWitness) -> u8 {
    w.declared_axiom_mask
}
pub closed spec fn spec_blw_vermilion_all(w: VerifiedBoundaryLedgerWitness) -> bool {
    w.vermilion_all_verified
}
pub closed spec fn spec_blw_digest_verified(w: VerifiedBoundaryLedgerWitness) -> bool {
    w.digest_verified
}

/// Closed spec accessors for opaque [`VerifiedReceiptCustodyWitness`].
pub closed spec fn spec_rcw_artifact(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.artifact_blake3
}
pub closed spec fn spec_rcw_claim_id(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.claim_id
}
pub closed spec fn spec_rcw_source_closure(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.source_closure_blake3
}
pub closed spec fn spec_rcw_base_closure(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.base_closure_blake3
}
pub closed spec fn spec_rcw_export(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.export_blake3
}
pub closed spec fn spec_rcw_receipt(w: VerifiedReceiptCustodyWitness) -> [u8; 32] {
    w.receipt_blake3
}
pub closed spec fn spec_rcw_nanoda_stack(w: VerifiedReceiptCustodyWitness) -> u64 {
    w.nanoda_stack_bytes
}
pub closed spec fn spec_rcw_depth_rank(w: VerifiedReceiptCustodyWitness) -> u8 {
    w.depth_rank
}
pub closed spec fn spec_rcw_authority_rank(w: VerifiedReceiptCustodyWitness) -> u8 {
    w.authority_rank
}
pub closed spec fn spec_rcw_live_replayed(w: VerifiedReceiptCustodyWitness) -> bool {
    w.live_replayed
}
pub closed spec fn spec_rcw_offline_non_live(w: VerifiedReceiptCustodyWitness) -> bool {
    w.offline_non_live_authentication
}
pub closed spec fn spec_rcw_has_bound(w: VerifiedReceiptCustodyWitness) -> bool {
    w.has_certified_bound
}

/// Closed spec accessors for opaque [`VerifiedReleaseCheckWitness`].
pub closed spec fn spec_rlw_artifact(w: VerifiedReleaseCheckWitness) -> [u8; 32] {
    w.artifact_blake3
}
pub closed spec fn spec_rlw_export(w: VerifiedReleaseCheckWitness) -> [u8; 32] {
    w.export_blake3
}
pub closed spec fn spec_rlw_base_closure(w: VerifiedReleaseCheckWitness) -> [u8; 32] {
    w.base_closure_blake3
}
pub closed spec fn spec_rlw_nanoda_stack(w: VerifiedReleaseCheckWitness) -> u64 {
    w.nanoda_stack_bytes
}
pub closed spec fn spec_rlw_nanoda_decls(w: VerifiedReleaseCheckWitness) -> usize {
    w.nanoda_decls_checked
}
pub closed spec fn spec_rlw_con_ron_decls(w: VerifiedReleaseCheckWitness) -> usize {
    w.con_ron_decls_checked
}
pub closed spec fn spec_rlw_axiom_count(w: VerifiedReleaseCheckWitness) -> usize {
    w.axiom_count
}
pub closed spec fn spec_rlw_stack_bound_eligible(w: VerifiedReleaseCheckWitness) -> bool {
    w.consumer_stack_bound_eligible
}

/// Closed spec predicate for opaque [`PccDomainHasher`] well-formedness.
pub closed spec fn spec_pcc_hasher_wf(h: PccDomainHasher) -> bool {
    spec_hasher_wf(h.inner)
}

/// Spec predicate: boundary ledger witness satisfies core structural invariants.
pub open spec fn spec_boundary_witness_sound(w: VerifiedBoundaryLedgerWitness) -> bool {
    spec_blw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
        && spec_valid_axiom_mask(spec_blw_axiom_mask(w))
        && (!spec_blw_offline_only(w) || !spec_blw_live_replayed(w))
}

/// Spec predicate: offline receipt custody witness is never marked live-replayed.
pub open spec fn spec_offline_receipt_witness_non_live(w: VerifiedReceiptCustodyWitness) -> bool {
    !spec_rcw_live_replayed(w) && spec_rcw_offline_non_live(w)
}

/// Spec predicate: release check witness satisfies strict 8 MiB stack and positive counts.
pub open spec fn spec_release_check_witness_sound(w: VerifiedReleaseCheckWitness) -> bool {
    spec_rlw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
        && spec_rlw_nanoda_decls(w) > 0
        && spec_rlw_axiom_count(w) <= PCC_MAX_RECEIPT_AXIOMS
}

// --- Universal Refutation & Algebraic Soundness Proof Lemmas ---

/// Proves lower-hex encode followed by decode is the exact identity for all `n < 16`.
pub proof fn lemma_hex_nibble_encode_decode_roundtrip(n: u8)
    requires
        n < 16u8,
    ensures
        spec_is_lower_hex_byte(spec_encode_lower_hex_nibble(n)),
        spec_lower_hex_nibble(spec_encode_lower_hex_nibble(n)) == n,
{
}

/// Proves lower-hex decode followed by encode is the exact identity for all valid hex bytes.
pub proof fn lemma_hex_nibble_decode_encode_roundtrip(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        spec_lower_hex_nibble(b) < 16u8,
        spec_encode_lower_hex_nibble(spec_lower_hex_nibble(b)) == b,
{
}

/// Proves uppercase ASCII hex digits `'A'..='F'` are unconditionally rejected by strict lower hex.
pub proof fn lemma_uppercase_hex_rejected(b: u8)
    requires
        0x41u8 <= b && b <= 0x46u8,
    ensures
        !spec_is_lower_hex_byte(b),
{
}

/// Proves non-64-byte inputs are unconditionally rejected by strict lower hex64.
pub proof fn lemma_non_64_len_hex_rejected(bytes: Seq<u8>)
    requires
        bytes.len() != 64,
    ensures
        !spec_is_strict_lower_hex64(bytes),
{
}

/// Proves any single non-lowercase-hex byte rejects the entire 64-byte digest string.
pub proof fn lemma_bad_hex_byte_rejects_digest(bytes: Seq<u8>, idx: int)
    requires
        0 <= idx < bytes.len(),
        !spec_is_lower_hex_byte(bytes[idx]),
    ensures
        !spec_is_strict_lower_hex64(bytes),
{
}

/// Proves `sorryAx` is unconditionally rejected by permitted axiom bit lookup.
pub proof fn lemma_sorry_ax_bit_zero()
    ensures
        spec_permitted_axiom_bit(seq![0x73u8, 0x6fu8, 0x72u8, 0x72u8, 0x79u8, 0x41u8, 0x78u8]) == 0u8,
{
    let s = seq![0x73u8, 0x6fu8, 0x72u8, 0x72u8, 0x79u8, 0x41u8, 0x78u8];
    assert(s[0] != PERMITTED_AXIOM_PROPEXT@[0]);
}

/// Proves `Lean.ofReduceBool` is unconditionally rejected by permitted axiom bit lookup.
pub proof fn lemma_of_reduce_bool_bit_zero()
    ensures
        spec_permitted_axiom_bit(seq![
            0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x6fu8, 0x66u8, 0x52u8, 0x65u8, 0x64u8, 0x75u8, 0x63u8, 0x65u8, 0x42u8,
            0x6fu8, 0x6fu8, 0x6cu8,
        ]) == 0u8,
{
}

/// Proves `Lean.trustCompiler` is unconditionally rejected by permitted axiom bit lookup.
pub proof fn lemma_trust_compiler_bit_zero()
    ensures
        spec_permitted_axiom_bit(seq![
            0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x74u8, 0x72u8, 0x75u8, 0x73u8, 0x74u8, 0x43u8, 0x6fu8, 0x6du8, 0x70u8,
            0x69u8, 0x6cu8, 0x65u8, 0x72u8,
        ]) == 0u8,
{
}

/// Proves the empty byte slice is never a permitted axiom.
pub proof fn lemma_empty_axiom_rejected()
    ensures
        spec_permitted_axiom_bit(Seq::<u8>::empty()) == 0u8,
{
}

/// Proves `spec_permitted_axiom_bit(ax) != 0` iff `spec_is_permitted_axiom(ax)`.
pub proof fn lemma_permitted_axiom_bit_iff_permitted(ax: Seq<u8>)
    ensures
        (spec_permitted_axiom_bit(ax) != 0u8) <==> spec_is_permitted_axiom(ax),
{
}

/// Proves setting a permitted axiom bit preserves `mask <= 7`.
pub proof fn lemma_axiom_mask_or_bounded(mask: u8, bit: u8)
    requires
        mask <= AXIOM_MASK_MAX,
        bit == AXIOM_BIT_CLASSICAL_CHOICE
            || bit == AXIOM_BIT_QUOT_SOUND
            || bit == AXIOM_BIT_PROPEXT,
    ensures
        (mask | bit) <= AXIOM_MASK_MAX,
{
    assert((mask | bit) <= 7u8) by (bit_vector)
        requires
            mask <= 7u8,
            bit == 1u8 || bit == 2u8 || bit == 4u8;
}

/// Proves the all-zero 32-byte array is never nonzero.
pub proof fn lemma_zero_digest_not_nonzero()
    ensures
        !spec_is_nonzero_32([0u8; 32]@),
{
}

/// Proves `z3 == Some(false)` is unconditionally rejected by Vermilion summary validation.
pub proof fn lemma_vermilion_z3_false_rejected(
    st: Seq<u8>,
    sp: Seq<u8>,
    af: bool,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    ensures
        !spec_vermilion_summary_valid(
            st,
            sp,
            af,
            CoreZ3UsageTag::False,
            zm_empty,
            tot,
            pass,
            fns,
            aud,
        ),
{
}

/// Proves `passed_obligations > total_obligations` is unconditionally rejected.
pub proof fn lemma_vermilion_passed_gt_total_rejected(
    st: Seq<u8>,
    sp: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    requires
        pass > tot,
    ensures
        !spec_vermilion_summary_valid(st, sp, af, z3, zm_empty, tot, pass, fns, aud),
{
}

/// Proves `audited_verified_obligations > passed_obligations` is unconditionally rejected.
pub proof fn lemma_vermilion_audited_gt_passed_rejected(
    st: Seq<u8>,
    sp: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    requires
        aud > pass,
    ensures
        !spec_vermilion_summary_valid(st, sp, af, z3, zm_empty, tot, pass, fns, aud),
{
}

/// Proves `all_target_modules_fully_verified` with zero obligations is unconditionally rejected.
pub proof fn lemma_vermilion_full_verified_zero_obligations_rejected(
    st: Seq<u8>,
    sp: Seq<u8>,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    pass: u64,
    fns: u64,
    aud: u64,
)
    ensures
        !spec_vermilion_summary_valid(st, sp, true, z3, zm_empty, 0u64, pass, fns, aud),
{
}

/// Proves `all_target_modules_fully_verified` with zero audited functions is rejected.
pub proof fn lemma_vermilion_full_verified_zero_fns_rejected(
    st: Seq<u8>,
    sp: Seq<u8>,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    aud: u64,
)
    ensures
        !spec_vermilion_summary_valid(st, sp, true, z3, zm_empty, tot, pass, 0u64, aud),
{
}

/// Proves `measured_no_smt_discharge` with empty zero-SMT module list is rejected.
pub proof fn lemma_vermilion_no_smt_empty_modules_rejected(
    st: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    ensures
        !spec_vermilion_summary_valid(
            st,
            VERMILION_NO_SMT_BYTES@,
            af,
            z3,
            true,
            tot,
            pass,
            fns,
            aud,
        ),
{
    assert(spec_bytes_eq(VERMILION_NO_SMT_BYTES@, VERMILION_NO_SMT_BYTES@));
}

/// Proves `measured_smt_discharge` without `z3 == True` is rejected.
pub proof fn lemma_vermilion_smt_without_z3_true_rejected(
    st: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    requires
        z3 != CoreZ3UsageTag::True,
    ensures
        !spec_vermilion_summary_valid(
            st,
            VERMILION_SMT_BYTES@,
            af,
            z3,
            zm_empty,
            tot,
            pass,
            fns,
            aud,
        ),
{
    assert(spec_bytes_eq(VERMILION_SMT_BYTES@, VERMILION_SMT_BYTES@));
    assert(VERMILION_SMT_BYTES@.len() != VERMILION_NO_SMT_BYTES@.len());
}

/// Proves `unknown` provenance with non-null `z3` is rejected.
pub proof fn lemma_vermilion_unknown_with_z3_rejected(
    st: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    requires
        z3 != CoreZ3UsageTag::Null,
    ensures
        !spec_vermilion_summary_valid(
            st,
            VERMILION_UNKNOWN_BYTES@,
            af,
            z3,
            zm_empty,
            tot,
            pass,
            fns,
            aud,
        ),
{
    assert(spec_bytes_eq(VERMILION_UNKNOWN_BYTES@, VERMILION_UNKNOWN_BYTES@));
    assert(VERMILION_UNKNOWN_BYTES@.len() != VERMILION_NO_SMT_BYTES@.len());
    assert(VERMILION_UNKNOWN_BYTES@.len() != VERMILION_SMT_BYTES@.len());
}

/// Proves empty trimmed status string is rejected by Vermilion summary validation.
pub proof fn lemma_vermilion_empty_status_rejected(
    sp: Seq<u8>,
    af: bool,
    z3: CoreZ3UsageTag,
    zm_empty: bool,
    tot: u64,
    pass: u64,
    fns: u64,
    aud: u64,
)
    ensures
        !spec_vermilion_summary_valid(
            Seq::<u8>::empty(),
            sp,
            af,
            z3,
            zm_empty,
            tot,
            pass,
            fns,
            aud,
        ),
{
}

/// Proves non-8-MiB nanoda stack size is unconditionally rejected by boundary trust quorum.
pub proof fn lemma_boundary_quorum_wrong_stack_rejected(
    tm: Seq<u8>,
    stack: u64,
    cr: bool,
    par: bool,
)
    requires
        stack != PCC_RELEASE_NANODA_STACK_BYTES,
    ensures
        !spec_boundary_trust_quorum_valid(tm, stack, cr, par),
{
}

/// Proves failed `con-ron` is unconditionally rejected by boundary trust quorum.
pub proof fn lemma_boundary_quorum_con_ron_false_rejected(tm: Seq<u8>, stack: u64, par: bool)
    ensures
        !spec_boundary_trust_quorum_valid(tm, stack, false, par),
{
}

/// Proves failed `leanchecker-paranoid` is unconditionally rejected by boundary trust quorum.
pub proof fn lemma_boundary_quorum_paranoid_false_rejected(tm: Seq<u8>, stack: u64, cr: bool)
    ensures
        !spec_boundary_trust_quorum_valid(tm, stack, cr, false),
{
}

/// Proves non-legacy Option B claim rejects legacy statement authority.
pub proof fn lemma_optb_non_legacy_rejects_legacy_authority(depth_rank: u8)
    ensures
        !spec_optb_claim_authority_ok(true, false, depth_rank, AUTH_RANK_LEGACY_CALLER_SUPPLIED),
{
}

/// Proves non-legacy Option B claim rejects `StatementChecked` depth.
pub proof fn lemma_optb_non_legacy_rejects_statement_checked(authority_rank: u8)
    ensures
        !spec_optb_claim_authority_ok(true, false, CUSTODY_DEPTH_STATEMENT_CHECKED, authority_rank),
{
}

/// Proves non-legacy Option B claim rejects missing statement authority.
pub proof fn lemma_optb_non_legacy_rejects_missing_authority(depth_rank: u8)
    ensures
        !spec_optb_claim_authority_ok(true, false, depth_rank, AUTH_RANK_NONE),
{
}

/// Proves consumer-generated Option B with `CompilationVerified` or `SpecVerified` satisfies authority policy.
pub proof fn lemma_optb_consumer_verified_accepted(depth_rank: u8)
    requires
        depth_rank == CUSTODY_DEPTH_COMPILATION_VERIFIED
            || depth_rank == CUSTODY_DEPTH_SPEC_VERIFIED,
    ensures
        spec_optb_claim_authority_ok(true, false, depth_rank, AUTH_RANK_CONSUMER_GENERATED),
{
}

/// Proves legacy statement token cannot be minted for non-Option-B subjects.
pub proof fn lemma_legacy_token_rejects_non_optb(
    subject_kind: Seq<u8>,
    depth_rank: u8,
    authority_rank: u8,
)
    requires
        !spec_is_optb_subject_kind(subject_kind),
    ensures
        !spec_legacy_statement_token_valid(subject_kind, depth_rank, authority_rank),
{
}

/// Proves legacy statement token cannot be minted for consumer-generated CompilationVerified/SpecVerified receipts.
pub proof fn lemma_legacy_token_rejects_consumer_verified(depth_rank: u8)
    requires
        depth_rank == CUSTODY_DEPTH_COMPILATION_VERIFIED
            || depth_rank == CUSTODY_DEPTH_SPEC_VERIFIED,
    ensures
        !spec_legacy_statement_token_valid(
            SUBJ_OPTB_EXPORT_BYTES@,
            depth_rank,
            AUTH_RANK_CONSUMER_GENERATED,
        ),
{
}

/// Proves strict verification depth parsing assigns distinct positive ranks 1..=3.
pub proof fn lemma_depth_ranks_distinct_and_ordered()
    ensures
        spec_parse_depth_rank(DEPTH_STATEMENT_CHECKED_BYTES@) == 1u8,
        spec_parse_depth_rank(DEPTH_COMPILATION_VERIFIED_BYTES@) == 2u8,
        spec_parse_depth_rank(DEPTH_SPEC_VERIFIED_BYTES@) == 3u8,
{
    assert(spec_bytes_eq(DEPTH_STATEMENT_CHECKED_BYTES@, DEPTH_STATEMENT_CHECKED_BYTES@));
    assert(spec_bytes_eq(DEPTH_COMPILATION_VERIFIED_BYTES@, DEPTH_COMPILATION_VERIFIED_BYTES@));
    assert(spec_bytes_eq(DEPTH_SPEC_VERIFIED_BYTES@, DEPTH_SPEC_VERIFIED_BYTES@));
}

/// Proves strict statement authority parsing assigns distinct positive ranks 1..=2.
pub proof fn lemma_authority_ranks_distinct()
    ensures
        spec_parse_authority_rank(AUTH_CONSUMER_GENERATED_BYTES@) == 1u8,
        spec_parse_authority_rank(AUTH_LEGACY_CALLER_SUPPLIED_BYTES@) == 2u8,
{
    assert(spec_bytes_eq(AUTH_CONSUMER_GENERATED_BYTES@, AUTH_CONSUMER_GENERATED_BYTES@));
    assert(spec_bytes_eq(AUTH_LEGACY_CALLER_SUPPLIED_BYTES@, AUTH_LEGACY_CALLER_SUPPLIED_BYTES@));
}

/// Proves `option_b_verified_export` is always a valid subject kind.
pub proof fn lemma_optb_is_valid_subject_kind()
    ensures
        spec_is_valid_subject_kind(SUBJ_OPTB_EXPORT_BYTES@),
{
    assert(spec_bytes_eq(SUBJ_OPTB_EXPORT_BYTES@, SUBJ_OPTB_EXPORT_BYTES@));
}

/// Proves empty subject kind is never valid.
pub proof fn lemma_empty_subject_kind_rejected()
    ensures
        !spec_is_valid_subject_kind(Seq::<u8>::empty()),
{
}

/// Proves empty LMS envelope schema is always rejected.
pub proof fn lemma_empty_lms_schema_rejected(sig_kind: Seq<u8>)
    ensures
        !spec_lms_envelope_header_valid(Seq::<u8>::empty(), sig_kind),
{
}

/// Proves empty LMS signature kind is always rejected.
pub proof fn lemma_empty_lms_sig_kind_rejected(schema: Seq<u8>)
    ensures
        !spec_lms_envelope_header_valid(schema, Seq::<u8>::empty()),
{
}

/// Proves release pipeline manifest check fails whenever spec_id mismatches.
pub proof fn lemma_pipeline_manifest_spec_mismatch_rejected(
    m_spec: Seq<u8>,
    m_contract: Seq<u8>,
    m_abi: Seq<u8>,
    m_closure: Seq<u8>,
    b_spec: Seq<u8>,
    b_contract: Seq<u8>,
    b_abi: Seq<u8>,
    p_closure: Seq<u8>,
)
    requires
        !spec_digest_eq(m_spec, b_spec),
    ensures
        !spec_release_pipeline_manifest_valid(
            m_spec,
            m_contract,
            m_abi,
            m_closure,
            b_spec,
            b_contract,
            b_abi,
            p_closure,
        ),
{
}

/// Proves release pipeline manifest check fails whenever semantics closure mismatches.
pub proof fn lemma_pipeline_manifest_closure_mismatch_rejected(
    m_spec: Seq<u8>,
    m_contract: Seq<u8>,
    m_abi: Seq<u8>,
    m_closure: Seq<u8>,
    b_spec: Seq<u8>,
    b_contract: Seq<u8>,
    b_abi: Seq<u8>,
    p_closure: Seq<u8>,
)
    requires
        !spec_digest_eq(m_closure, p_closure),
    ensures
        !spec_release_pipeline_manifest_valid(
            m_spec,
            m_contract,
            m_abi,
            m_closure,
            b_spec,
            b_contract,
            b_abi,
            p_closure,
        ),
{
}

/// Proves export-manifest binding fails whenever target theorem AST digest mismatches.
pub proof fn lemma_export_manifest_ast_mismatch_rejected(
    m_ast: Seq<u8>,
    m_closure: Seq<u8>,
    e_ast: Seq<u8>,
    e_closure: Seq<u8>,
)
    requires
        !spec_digest_eq(m_ast, e_ast),
    ensures
        !spec_release_export_manifest_valid(m_ast, m_closure, e_ast, e_closure),
{
}

/// Proves cutover admission fails whenever paranoid checker did not pass.
pub proof fn lemma_cutover_paranoid_false_rejected(inp: OptionBCutoverAdmissionInput)
    requires
        !inp.paranoid_passed,
    ensures
        !spec_option_b_cutover_admitted(inp),
{
}

/// Proves cutover admission fails whenever any axiom is unpermitted.
pub proof fn lemma_cutover_unpermitted_axiom_rejected(inp: OptionBCutoverAdmissionInput)
    requires
        !inp.all_axioms_permitted,
    ensures
        !spec_option_b_cutover_admitted(inp),
{
}

/// Proves cutover admission fails whenever replay stack limit differs from 8 MiB.
pub proof fn lemma_cutover_wrong_stack_rejected(inp: OptionBCutoverAdmissionInput)
    requires
        inp.replay_nanoda_stack_bytes != RELEASE_CORE_NANODA_STACK_BYTES,
    ensures
        !spec_option_b_cutover_admitted(inp),
{
}

/// Proves offline boundary ledger witness can never be marked live_replayed.
pub proof fn lemma_offline_boundary_witness_never_live(w: VerifiedBoundaryLedgerWitness)
    requires
        spec_boundary_witness_sound(w),
        spec_blw_offline_only(w),
    ensures
        !spec_blw_live_replayed(w),
{
}

/// Proves digest_eq is reflexive for any 32-byte sequence.
pub proof fn lemma_digest_eq_reflexive(a: Seq<u8>)
    requires
        a.len() == 32,
    ensures
        spec_digest_eq(a, a),
{
}

/// Proves digest_eq is symmetric for any two 32-byte sequences.
pub proof fn lemma_digest_eq_symmetric(a: Seq<u8>, b: Seq<u8>)
    requires
        spec_digest_eq(a, b),
    ensures
        spec_digest_eq(b, a),
{
}

} // verus!

// ============================================================================
// 6. Verified `#![no_std]` Primitives: Hex Codec, Axioms, Subject/Depth/Auth
// ============================================================================

/// Check whether a single byte is ASCII whitespace (` `, `\t`, `\n`, `\r`, `\x0b`, `\x0c`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_ascii_ws(b),
))]
pub const fn is_ascii_trim_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0bu8 || b == 0x0cu8
}

/// Decode a single strict lowercase ASCII hexadecimal byte (`'0'..='9' | 'a'..='f'`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => spec_is_lower_hex_byte(b) && n == spec_lower_hex_nibble(b) && n < 16u8,
            Err(PccReceiptLedgerError::InvalidHexDigest) => !spec_is_lower_hex_byte(b),
            Err(_) => false,
        }
))]
pub const fn decode_lower_hex_nibble(b: u8) -> Result<u8, PccReceiptLedgerError> {
    if b >= 0x30u8 && b <= 0x39u8 {
        Ok(b - 0x30u8)
    } else if b >= 0x61u8 && b <= 0x66u8 {
        Ok(b - 0x61u8 + 10u8)
    } else {
        Err(PccReceiptLedgerError::InvalidHexDigest)
    }
}

/// Encode a 4-bit nibble (`0..=15`) into its canonical lowercase ASCII hex byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        n < 16u8,
    ensures
        res == spec_encode_lower_hex_nibble(n),
        spec_is_lower_hex_byte(res),
))]
pub const fn encode_lower_hex_nibble(n: u8) -> u8 {
    if n < 10u8 {
        0x30u8 + n
    } else {
        0x61u8 + (n - 10u8)
    }
}

/// Strictly decode 64 lowercase ASCII hex characters into a 32-byte digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_strict_lower_hex64(bytes@),
        match res {
            Ok(out) => forall|i: int| 0 <= i < 32 ==> {
                let hi = spec_lower_hex_nibble(bytes@[2 * i]);
                let lo = spec_lower_hex_nibble(bytes@[2 * i + 1]);
                #[trigger] out@[i] == (((hi << 4u8) | lo) as u8)
            },
            Err(PccReceiptLedgerError::InvalidHexDigest) => !spec_is_strict_lower_hex64(bytes@),
            Err(_) => false,
        }
))]
pub fn decode_strict_lower_hex32_nostd(bytes: &[u8]) -> Result<[u8; 32], PccReceiptLedgerError> {
    if bytes.len() != 64 {
        return Err(PccReceiptLedgerError::InvalidHexDigest);
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() == 64,
            0 <= i <= 32,
            forall|k: int| 0 <= k < 2 * (i as int) ==> spec_is_lower_hex_byte(#[trigger] bytes@[k]),
            forall|k: int| 0 <= k < i as int ==> {
                let hi = spec_lower_hex_nibble(bytes@[2 * k]);
                let lo = spec_lower_hex_nibble(bytes@[2 * k + 1]);
                #[trigger] out@[k] == (((hi << 4u8) | lo) as u8)
            },
        decreases 32 - i,
    ))]
    while i < 32 {
        let hi_b = bytes[2 * i];
        let lo_b = bytes[2 * i + 1];
        let hi = match decode_lower_hex_nibble(hi_b) {
            Ok(v) => v,
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_bad_hex_byte_rejects_digest(bytes@, 2 * (i as int));
                }
                return Err(PccReceiptLedgerError::InvalidHexDigest);
            }
        };
        let lo = match decode_lower_hex_nibble(lo_b) {
            Ok(v) => v,
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_bad_hex_byte_rejects_digest(bytes@, 2 * (i as int) + 1);
                }
                return Err(PccReceiptLedgerError::InvalidHexDigest);
            }
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1;
    }
    Ok(out)
}

/// Trim leading/trailing ASCII whitespace and decode a 64-char hex digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_trimmed_hex32_nostd(bytes: &[u8]) -> Result<[u8; 32], PccReceiptLedgerError> {
    let mut start: usize = 0;
    let mut end: usize = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= start <= end <= bytes@.len(),
        decreases end - start,
    ))]
    while start < end && is_ascii_trim_ws(bytes[start]) {
        start = start + 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= start <= end <= bytes@.len(),
        decreases end - start,
    ))]
    while end > start && is_ascii_trim_ws(bytes[end - 1]) {
        end = end - 1;
    }
    let (_, tail) = bytes.split_at(start);
    let (trimmed, _) = tail.split_at(end - start);
    match decode_hex32_nostd(trimmed) {
        Ok(d) => Ok(d),
        Err(_) => Err(PccReceiptLedgerError::InvalidHexDigest),
    }
}

/// Encode a 32-byte digest into 64 lowercase ASCII hex bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_is_strict_lower_hex64(res@),
))]
pub fn encode_hex_lower_32(digest: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < 2 * (i as int) ==> spec_is_lower_hex_byte(#[trigger] out@[k]),
        decreases 32 - i,
    ))]
    while i < 32 {
        let b = digest[i];
        let hi = (b >> 4u8) & 0x0fu8;
        let lo = b & 0x0fu8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(((b >> 4u8) & 0x0fu8) < 16u8) by (bit_vector);
            assert((b & 0x0fu8) < 16u8) by (bit_vector);
        }
        out[2 * i] = encode_lower_hex_nibble(hi);
        out[2 * i + 1] = encode_lower_hex_nibble(lo);
        i = i + 1;
    }
    out
}

/// Check whether a 32-byte digest contains at least one non-zero byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_nonzero_32(d@),
))]
pub fn is_nonzero_32(d: &[u8; 32]) -> bool {
    let mut acc: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            (acc != 0u8) <==> (exists|k: int| 0 <= k < i as int && d@[k] != 0u8),
        decreases 32 - i,
    ))]
    while i < 32 {
        let next = acc | d[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = d@[i as int];
            assert(((acc | b) != 0u8) <==> (acc != 0u8 || b != 0u8)) by (bit_vector);
        }
        acc = next;
        i = i + 1;
    }
    acc != 0u8
}

/// Return the canonical permitted-axiom bit (`1`, `2`, `4`) or `0` for any unpermitted axiom.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_permitted_axiom_bit(ax@),
        (res != 0u8) <==> spec_is_permitted_axiom(ax@),
))]
pub fn permitted_axiom_bit(ax: &[u8]) -> u8 {
    if exact_bytes_eq(ax, &PERMITTED_AXIOM_CLASSICAL_CHOICE) {
        AXIOM_BIT_CLASSICAL_CHOICE
    } else if exact_bytes_eq(ax, &PERMITTED_AXIOM_QUOT_SOUND) {
        AXIOM_BIT_QUOT_SOUND
    } else if exact_bytes_eq(ax, &PERMITTED_AXIOM_PROPEXT) {
        AXIOM_BIT_PROPEXT
    } else {
        0u8
    }
}

/// Validate a single axiom name against the 3 permitted axioms and merge its bit into `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_valid_axiom_mask(mask),
    ensures
        match res {
            Ok(next) => {
                spec_is_permitted_axiom(ax@)
                    && spec_valid_axiom_mask(next)
                    && next == (mask | spec_permitted_axiom_bit(ax@))
            }
            Err(PccReceiptLedgerError::BoundaryUnpermittedAxiom) => !spec_is_permitted_axiom(ax@),
            Err(_) => false,
        }
))]
pub fn validate_permitted_axiom_and_set_bit(
    mask: u8,
    ax: &[u8],
) -> Result<u8, PccReceiptLedgerError> {
    let bit = permitted_axiom_bit(ax);
    if bit == 0u8 {
        return Err(PccReceiptLedgerError::BoundaryUnpermittedAxiom);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_axiom_mask_or_bounded(mask, bit);
    }
    Ok(mask | bit)
}

/// Test whether canonical sorted permitted axiom index `idx` (`0..3`) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        idx < 3usize,
    ensures
        (idx == 0usize) ==> (res <==> ((mask & AXIOM_BIT_CLASSICAL_CHOICE) != 0u8)),
        (idx == 1usize) ==> (res <==> ((mask & AXIOM_BIT_QUOT_SOUND) != 0u8)),
        (idx == 2usize) ==> (res <==> ((mask & AXIOM_BIT_PROPEXT) != 0u8)),
))]
pub const fn axiom_mask_contains(mask: u8, idx: usize) -> bool {
    if idx == 0usize {
        (mask & AXIOM_BIT_CLASSICAL_CHOICE) != 0u8
    } else if idx == 1usize {
        (mask & AXIOM_BIT_QUOT_SOUND) != 0u8
    } else {
        (mask & AXIOM_BIT_PROPEXT) != 0u8
    }
}

/// Exact ASCII hex bytes of compiled-in `propext` Merkle pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_PROPEXT_HEX_BYTES: [u8; 64] = [
    0x30u8, 0x35u8, 0x38u8, 0x65u8, 0x64u8, 0x34u8, 0x32u8, 0x62u8, 0x63u8, 0x31u8, 0x63u8, 0x32u8,
    0x34u8, 0x33u8, 0x39u8, 0x39u8, 0x34u8, 0x35u8, 0x36u8, 0x39u8, 0x37u8, 0x63u8, 0x61u8, 0x65u8,
    0x64u8, 0x30u8, 0x61u8, 0x31u8, 0x64u8, 0x38u8, 0x30u8, 0x35u8, 0x38u8, 0x35u8, 0x37u8, 0x37u8,
    0x31u8, 0x66u8, 0x36u8, 0x34u8, 0x66u8, 0x66u8, 0x61u8, 0x66u8, 0x38u8, 0x34u8, 0x65u8, 0x39u8,
    0x33u8, 0x62u8, 0x37u8, 0x65u8, 0x39u8, 0x37u8, 0x31u8, 0x66u8, 0x66u8, 0x33u8, 0x33u8, 0x34u8,
    0x66u8, 0x39u8, 0x37u8, 0x61u8,
];

/// Exact ASCII hex bytes of compiled-in `Classical.choice` Merkle pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_CLASSICAL_CHOICE_HEX_BYTES: [u8; 64] = [
    0x33u8, 0x33u8, 0x66u8, 0x38u8, 0x35u8, 0x36u8, 0x30u8, 0x36u8, 0x61u8, 0x31u8, 0x39u8, 0x32u8,
    0x38u8, 0x32u8, 0x34u8, 0x63u8, 0x62u8, 0x61u8, 0x36u8, 0x66u8, 0x62u8, 0x64u8, 0x65u8, 0x39u8,
    0x37u8, 0x35u8, 0x66u8, 0x30u8, 0x64u8, 0x35u8, 0x33u8, 0x61u8, 0x39u8, 0x66u8, 0x34u8, 0x36u8,
    0x34u8, 0x31u8, 0x65u8, 0x35u8, 0x31u8, 0x33u8, 0x33u8, 0x31u8, 0x66u8, 0x65u8, 0x39u8, 0x30u8,
    0x64u8, 0x38u8, 0x30u8, 0x66u8, 0x62u8, 0x32u8, 0x66u8, 0x64u8, 0x33u8, 0x37u8, 0x62u8, 0x36u8,
    0x35u8, 0x62u8, 0x35u8, 0x32u8,
];

/// Exact ASCII hex bytes of compiled-in `Quot.sound` Merkle pin.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PIN_QUOT_SOUND_HEX_BYTES: [u8; 64] = [
    0x61u8, 0x36u8, 0x31u8, 0x64u8, 0x36u8, 0x39u8, 0x38u8, 0x33u8, 0x33u8, 0x62u8, 0x61u8, 0x66u8,
    0x31u8, 0x36u8, 0x33u8, 0x30u8, 0x38u8, 0x63u8, 0x62u8, 0x34u8, 0x36u8, 0x35u8, 0x35u8, 0x64u8,
    0x35u8, 0x65u8, 0x65u8, 0x31u8, 0x61u8, 0x62u8, 0x32u8, 0x36u8, 0x33u8, 0x66u8, 0x66u8, 0x65u8,
    0x37u8, 0x33u8, 0x62u8, 0x64u8, 0x36u8, 0x33u8, 0x66u8, 0x38u8, 0x35u8, 0x30u8, 0x66u8, 0x35u8,
    0x66u8, 0x33u8, 0x32u8, 0x39u8, 0x65u8, 0x37u8, 0x62u8, 0x39u8, 0x34u8, 0x30u8, 0x64u8, 0x64u8,
    0x64u8, 0x36u8, 0x35u8, 0x31u8,
];

/// Verify that a `(ax_bytes, merkle_pin_blake3)` entry at `idx` matches the compiled-in
/// Lean 4.35 permitted-axiom Merkle pin table.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            (idx == 0usize && spec_bytes_eq(ax_bytes@, PERMITTED_AXIOM_PROPEXT@)
                && spec_bytes_eq(pin_hex@, PIN_PROPEXT_HEX_BYTES@))
            || (idx == 1usize && spec_bytes_eq(ax_bytes@, PERMITTED_AXIOM_CLASSICAL_CHOICE@)
                && spec_bytes_eq(pin_hex@, PIN_CLASSICAL_CHOICE_HEX_BYTES@))
            || (idx == 2usize && spec_bytes_eq(ax_bytes@, PERMITTED_AXIOM_QUOT_SOUND@)
                && spec_bytes_eq(pin_hex@, PIN_QUOT_SOUND_HEX_BYTES@))
        ),
        res.is_err() ==> res == Err(PccReceiptLedgerError::BoundaryAxiomPinMismatch),
))]
pub fn validate_pinned_axiom_entry(
    idx: usize,
    ax_bytes: &[u8],
    pin_hex: &[u8],
) -> Result<(), PccReceiptLedgerError> {
    let ok = if idx == 0usize {
        exact_bytes_eq(ax_bytes, &PERMITTED_AXIOM_PROPEXT)
            && exact_bytes_eq(pin_hex, &PIN_PROPEXT_HEX_BYTES)
    } else if idx == 1usize {
        exact_bytes_eq(ax_bytes, &PERMITTED_AXIOM_CLASSICAL_CHOICE)
            && exact_bytes_eq(pin_hex, &PIN_CLASSICAL_CHOICE_HEX_BYTES)
    } else if idx == 2usize {
        exact_bytes_eq(ax_bytes, &PERMITTED_AXIOM_QUOT_SOUND)
            && exact_bytes_eq(pin_hex, &PIN_QUOT_SOUND_HEX_BYTES)
    } else {
        false
    };
    if ok {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::BoundaryAxiomPinMismatch)
    }
}

/// Verify all 3 compiled-in `(axiom, merkle_pin_blake3)` entries in canonical order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_pinned_axiom_entries(pairs: [(&[u8], &[u8]); 3]) -> bool {
    validate_pinned_axiom_entry(0usize, pairs[0].0, pairs[0].1).is_ok()
        && validate_pinned_axiom_entry(1usize, pairs[1].0, pairs[1].1).is_ok()
        && validate_pinned_axiom_entry(2usize, pairs[2].0, pairs[2].1).is_ok()
}

/// Classify raw subject-kind bytes into the closed 10-variant `CoreSubjectKindTag`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> spec_is_valid_subject_kind(bytes@),
        (res == Some(CoreSubjectKindTag::OptionBVerifiedExport)) <==> spec_is_optb_subject_kind(bytes@),
))]
pub fn classify_subject_kind_bytes(bytes: &[u8]) -> Option<CoreSubjectKindTag> {
    if exact_bytes_eq(bytes, &SUBJ_LEAF_BYTES) {
        Some(CoreSubjectKindTag::Leaf)
    } else if exact_bytes_eq(bytes, &SUBJ_LINKED_BYTES) {
        Some(CoreSubjectKindTag::Linked)
    } else if exact_bytes_eq(bytes, &SUBJ_STORE_WORLD_BYTES) {
        Some(CoreSubjectKindTag::StoreWorld)
    } else if exact_bytes_eq(bytes, &SUBJ_STORE_WORLD_REGALLOC_BYTES) {
        Some(CoreSubjectKindTag::StoreWorldRegalloc)
    } else if exact_bytes_eq(bytes, &SUBJ_STORE_WORLD_REGALLOC_LINKED_BYTES) {
        Some(CoreSubjectKindTag::StoreWorldRegallocLinked)
    } else if exact_bytes_eq(bytes, &SUBJ_COMPOSED_NVME_E2E_BYTES) {
        Some(CoreSubjectKindTag::ComposedNvmeAuthE2E)
    } else if exact_bytes_eq(bytes, &SUBJ_COMPOSED_NVME_PARAM_BYTES) {
        Some(CoreSubjectKindTag::ComposedNvmeAuthParametric)
    } else if exact_bytes_eq(bytes, &SUBJ_TRANSITION_SPEC_BYTES) {
        Some(CoreSubjectKindTag::TransitionSpec)
    } else if exact_bytes_eq(bytes, &SUBJ_OPTB_EXPORT_BYTES) {
        Some(CoreSubjectKindTag::OptionBVerifiedExport)
    } else if exact_bytes_eq(bytes, &SUBJ_STORE_WORLD_SUPEROPT_BYTES) {
        Some(CoreSubjectKindTag::StoreWorldSuperopt)
    } else {
        None
    }
}

/// Return true iff `bytes` matches one of the 10 valid subject kinds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_valid_subject_kind(bytes@),
))]
pub fn is_valid_subject_kind_bytes(bytes: &[u8]) -> bool {
    classify_subject_kind_bytes(bytes).is_some()
}

/// Return true iff `bytes` equals `option_b_verified_export`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_optb_subject_kind(bytes@),
))]
pub fn is_option_b_subject_kind_bytes(bytes: &[u8]) -> bool {
    exact_bytes_eq(bytes, &SUBJ_OPTB_EXPORT_BYTES)
}

/// Strictly parse a verification-depth string into rank `1..=3`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(r) => r == spec_parse_depth_rank(bytes@) && 1u8 <= r && r <= 3u8,
            Err(PccReceiptLedgerError::ReceiptInvalidDepth) => {
                spec_parse_depth_rank(bytes@) == CUSTODY_DEPTH_UNKNOWN
            }
            Err(_) => false,
        }
))]
pub fn parse_verification_depth_rank(bytes: &[u8]) -> Result<u8, PccReceiptLedgerError> {
    if exact_bytes_eq(bytes, &DEPTH_STATEMENT_CHECKED_BYTES) {
        Ok(CUSTODY_DEPTH_STATEMENT_CHECKED)
    } else if exact_bytes_eq(bytes, &DEPTH_COMPILATION_VERIFIED_BYTES) {
        Ok(CUSTODY_DEPTH_COMPILATION_VERIFIED)
    } else if exact_bytes_eq(bytes, &DEPTH_SPEC_VERIFIED_BYTES) {
        Ok(CUSTODY_DEPTH_SPEC_VERIFIED)
    } else {
        Err(PccReceiptLedgerError::ReceiptInvalidDepth)
    }
}

/// Strictly parse a statement-authority string into rank `1..=2`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(r) => r == spec_parse_authority_rank(bytes@) && (r == 1u8 || r == 2u8),
            Err(PccReceiptLedgerError::ReceiptInvalidAuthority) => {
                spec_parse_authority_rank(bytes@) == AUTH_RANK_NONE
            }
            Err(_) => false,
        }
))]
pub fn parse_statement_authority_rank(bytes: &[u8]) -> Result<u8, PccReceiptLedgerError> {
    if exact_bytes_eq(bytes, &AUTH_CONSUMER_GENERATED_BYTES) {
        Ok(AUTH_RANK_CONSUMER_GENERATED)
    } else if exact_bytes_eq(bytes, &AUTH_LEGACY_CALLER_SUPPLIED_BYTES) {
        Ok(AUTH_RANK_LEGACY_CALLER_SUPPLIED)
    } else {
        Err(PccReceiptLedgerError::ReceiptInvalidAuthority)
    }
}

/// Parse Vermilion solver-provenance bytes into the closed 3-variant enum.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_parse_vermilion_provenance(bytes@),
))]
pub fn parse_vermilion_provenance_bytes(bytes: &[u8]) -> Option<CoreVermilionProvenance> {
    if exact_bytes_eq(bytes, &VERMILION_NO_SMT_BYTES) {
        Some(CoreVermilionProvenance::MeasuredNoSmtDischarge)
    } else if exact_bytes_eq(bytes, &VERMILION_SMT_BYTES) {
        Some(CoreVermilionProvenance::MeasuredSmtDischarge)
    } else if exact_bytes_eq(bytes, &VERMILION_UNKNOWN_BYTES) {
        Some(CoreVermilionProvenance::Unknown)
    } else {
        None
    }
}

/// Convert a numeric depth rank (`0..=3`) to `CoreVerificationDepth`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (rank == 1u8) ==> res == CoreVerificationDepth::StatementChecked,
        (rank == 2u8) ==> res == CoreVerificationDepth::CompilationVerified,
        (rank == 3u8) ==> res == CoreVerificationDepth::SpecVerified,
        (rank == 0u8 || rank > 3u8) ==> res == CoreVerificationDepth::None,
))]
pub const fn depth_rank_to_core(rank: u8) -> CoreVerificationDepth {
    if rank == CUSTODY_DEPTH_STATEMENT_CHECKED {
        CoreVerificationDepth::StatementChecked
    } else if rank == CUSTODY_DEPTH_COMPILATION_VERIFIED {
        CoreVerificationDepth::CompilationVerified
    } else if rank == CUSTODY_DEPTH_SPEC_VERIFIED {
        CoreVerificationDepth::SpecVerified
    } else {
        CoreVerificationDepth::None
    }
}

/// Convert a numeric authority rank (`0..=2`) to `CoreStatementAuthority`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (rank == 1u8) ==> res == CoreStatementAuthority::ConsumerGenerated,
        (rank == 2u8) ==> res == CoreStatementAuthority::LegacyCallerSupplied,
        (rank == 0u8 || rank > 2u8) ==> res == CoreStatementAuthority::None,
))]
pub const fn authority_rank_to_core(rank: u8) -> CoreStatementAuthority {
    if rank == AUTH_RANK_CONSUMER_GENERATED {
        CoreStatementAuthority::ConsumerGenerated
    } else if rank == AUTH_RANK_LEGACY_CALLER_SUPPLIED {
        CoreStatementAuthority::LegacyCallerSupplied
    } else {
        CoreStatementAuthority::None
    }
}

// ============================================================================
// 7. Pure `#![no_std]` Domain-Framed BLAKE3 Hasher & Claim ID Core
// ============================================================================

/// Pure `#![no_std]` Verus-verified domain-framed BLAKE3 hasher matching
/// `noble-pcc::HashBuf` byte-for-byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct PccDomainHasher {
    inner: Blake3CoreHasher,
}

/// Start a new domain-separated BLAKE3 hasher initialized with `domain || 0x00`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_domain_hasher_new(domain: &[u8]) -> PccDomainHasher {
    let mut inner = Blake3CoreHasher::new();
    inner.update(domain);
    inner.update_byte(0u8);
    PccDomainHasher { inner }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PccDomainHasher {
    /// Start a new domain-separated BLAKE3 hasher initialized with `domain || 0x00`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_with_domain(domain: &[u8]) -> Self {
        pcc_domain_hasher_new(domain)
    }

    /// Feed raw bytes without length prefix or delimiter.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_raw(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    /// Feed a single little-endian `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_u64_le(&mut self, v: u64) {
        self.inner.update_u64_le(v);
    }

    /// Feed a NUL-terminated byte string `bytes || 0x00`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_cstr(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
        self.inner.update_byte(0u8);
    }

    /// Feed a length-prefixed NUL-terminated byte string `u64_le(len) || bytes || 0x00`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_lstr0(&mut self, bytes: &[u8]) {
        self.inner.update_len_prefixed(bytes);
        self.inner.update_byte(0u8);
    }

    /// Feed an optional length-prefixed NUL-terminated byte string (`[1] || lstr0` or `[0]`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_opt_lstr0(&mut self, opt: Option<&[u8]>) {
        match opt {
            Some(s) => {
                self.inner.update_byte(1u8);
                self.inner.update_len_prefixed(s);
                self.inner.update_byte(0u8);
            }
            None => {
                self.inner.update_byte(0u8);
            }
        }
    }

    /// Feed three boolean flags encoded as `0u8`/`1u8` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_bool_flags3(&mut self, b0: bool, b1: bool, b2: bool) {
        let flags = [
            if b0 { 1u8 } else { 0u8 },
            if b1 { 1u8 } else { 0u8 },
            if b2 { 1u8 } else { 0u8 },
        ];
        self.inner.update(&flags);
    }

    /// Feed Vermilion summary flags `[u8::from(all_verified), z3_usage.digest_byte()]`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            spec_pcc_hasher_wf(*old(self)) ==> spec_pcc_hasher_wf(*final(self)),
    ))]
    pub fn update_vermilion_flags(&mut self, all_verified: bool, z3_usage: CoreZ3UsageTag) {
        let flags = [if all_verified { 1u8 } else { 0u8 }, z3_usage.digest_byte()];
        self.inner.update(&flags);
    }

    /// Finalize into a 32-byte BLAKE3-256 digest.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize_bytes(&self) -> [u8; 32] {
        self.inner.finalize()
    }

    /// Finalize directly into 64 lowercase ASCII hex bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            spec_is_strict_lower_hex64(res@),
    ))]
    pub fn finalize_hex64(&self) -> [u8; 64] {
        let digest = self.inner.finalize();
        encode_hex_lower_32(&digest)
    }

    /// Feed the 12 mandatory boundary-ledger header strings, optional authority,
    /// stack size, 3 kernel/preflight flags, receipt digest, optional manifest digest,
    /// and permitted-axiom count in exact canonical `noble-boundary-ledger/v1` order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_boundary_ledger_header(
        &mut self,
        hdr_strs: [&[u8]; 12],
        statement_authority: Option<&[u8]>,
        nanoda_stack_size_bytes: u64,
        con_ron_passed: bool,
        leanchecker_paranoid_passed: bool,
        preflight_checked: bool,
        receipt_blake3: &[u8],
        manifest_blake3: Option<&[u8]>,
        permitted_axioms_len: u64,
    ) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= 12,
            decreases 12 - i,
        ))]
        while i < 12 {
            self.update_lstr0(hdr_strs[i]);
            i = i + 1;
        }
        self.update_opt_lstr0(statement_authority);
        self.update_u64_le(nanoda_stack_size_bytes);
        self.update_bool_flags3(
            con_ron_passed,
            leanchecker_paranoid_passed,
            preflight_checked,
        );
        self.update_lstr0(receipt_blake3);
        self.update_opt_lstr0(manifest_blake3);
        self.update_u64_le(permitted_axioms_len);
    }

    /// Feed Vermilion summary scalar header fields (`status`, `all_verified`,
    /// `z3_usage`, `solver_provenance`) into the canonical boundary-ledger digest.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_boundary_ledger_vermilion_head(
        &mut self,
        status: &[u8],
        all_verified: bool,
        z3_usage: CoreZ3UsageTag,
        solver_provenance: &[u8],
    ) {
        self.update_lstr0(status);
        self.update_vermilion_flags(all_verified, z3_usage);
        self.update_lstr0(solver_provenance);
    }

    /// Feed the 5 boundary-ledger `u64` counters (`total`, `passed`, `audited_fns`,
    /// `audited_obligations`, `unverified_text_bytes`) in canonical order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_boundary_ledger_counts(&mut self, counts: [u64; 5]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= 5,
            decreases 5 - i,
        ))]
        while i < 5 {
            self.update_u64_le(counts[i]);
            i = i + 1;
        }
    }
}

/// Compute the canonical `StoreWorld` release `claim_id` BLAKE3-256 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_store_world_claim_id(
    src_closure: &[u8; 32],
    fn_name: &[u8],
    ssa_blake3: &[u8; 32],
    elf_text_blake3: &[u8; 32],
    stmt_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = PccDomainHasher::new_with_domain(&RELEASE_CLAIM_ID_DOMAIN_BYTES);
    h.update_raw(src_closure);
    h.update_cstr(&SUBJ_STORE_WORLD_BYTES);
    h.update_cstr(fn_name);
    h.update_raw(ssa_blake3);
    h.update_raw(elf_text_blake3);
    h.update_raw(stmt_blake3);
    h.finalize_bytes()
}

/// Compute the canonical `StoreWorldRegalloc` release `claim_id` BLAKE3-256 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_store_world_regalloc_claim_id(
    src_closure: &[u8; 32],
    fn_name: &[u8],
    ssa_blake3: &[u8; 32],
    alloc_map_blake3: &[u8; 32],
    elf_text_blake3: &[u8; 32],
    stmt_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = PccDomainHasher::new_with_domain(&RELEASE_CLAIM_ID_DOMAIN_BYTES);
    h.update_raw(src_closure);
    h.update_cstr(&SUBJ_STORE_WORLD_REGALLOC_BYTES);
    h.update_cstr(fn_name);
    h.update_raw(ssa_blake3);
    h.update_raw(alloc_map_blake3);
    h.update_raw(elf_text_blake3);
    h.update_raw(stmt_blake3);
    h.finalize_bytes()
}

/// Compute the canonical `OptionBVerifiedExport` release `claim_id` BLAKE3-256 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_option_b_export_claim_id(
    src_closure: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    candidate_ssa_blake3: &[u8; 32],
    artifact_blake3: &[u8; 32],
    theorem_name: &[u8],
    target_theorem_ast_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = PccDomainHasher::new_with_domain(&RELEASE_CLAIM_ID_DOMAIN_BYTES);
    h.update_raw(src_closure);
    h.update_cstr(&SUBJ_OPTB_EXPORT_BYTES);
    h.update_raw(spec_id);
    h.update_raw(contract_id);
    h.update_raw(abi_id);
    h.update_raw(candidate_ssa_blake3);
    h.update_raw(artifact_blake3);
    h.update_cstr(theorem_name);
    h.update_raw(target_theorem_ast_blake3);
    h.finalize_bytes()
}

// ============================================================================
// 8. Boundary Ledger Validators -> `VerifiedBoundaryLedgerWitness`
// ============================================================================

/// Validate all Vermilion core boundary summary invariants fail-closed.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_vermilion_summary_valid(
            input.status_trimmed@,
            input.solver_provenance@,
            input.all_target_modules_fully_verified,
            input.z3_usage,
            input.zero_smt_modules_empty,
            input.total_obligations,
            input.passed_obligations,
            input.audited_verified_functions,
            input.audited_verified_obligations,
        ),
        res.is_err() ==> res == Err(PccReceiptLedgerError::BoundaryInvalidInput),
))]
pub fn validate_vermilion_summary_core(
    input: &VermilionSummaryInput<'_>,
) -> Result<(), PccReceiptLedgerError> {
    let VermilionSummaryInput {
        status_trimmed,
        solver_provenance,
        all_target_modules_fully_verified,
        z3_usage,
        zero_smt_modules_empty,
        total_obligations,
        passed_obligations,
        audited_verified_functions,
        audited_verified_obligations,
    } = *input;
    let prov = match parse_vermilion_provenance_bytes(solver_provenance) {
        Some(p) => p,
        None => return Err(PccReceiptLedgerError::BoundaryInvalidInput),
    };
    let z3_is_true = match z3_usage {
        CoreZ3UsageTag::True => true,
        _ => false,
    };
    let z3_is_false = match z3_usage {
        CoreZ3UsageTag::False => true,
        _ => false,
    };
    let z3_is_some = match z3_usage {
        CoreZ3UsageTag::Null => false,
        _ => true,
    };
    let is_smt = match prov {
        CoreVermilionProvenance::MeasuredSmtDischarge => true,
        _ => false,
    };
    let is_no_smt = match prov {
        CoreVermilionProvenance::MeasuredNoSmtDischarge => true,
        _ => false,
    };
    let is_unknown = match prov {
        CoreVermilionProvenance::Unknown => true,
        _ => false,
    };
    let ok = status_trimmed.len() > 0
        && !z3_is_false
        && passed_obligations <= total_obligations
        && audited_verified_obligations <= passed_obligations
        && (z3_is_true == is_smt)
        && !(is_no_smt && (z3_is_some || zero_smt_modules_empty))
        && !(is_unknown && z3_is_some)
        && (!all_target_modules_fully_verified
            || (total_obligations > 0
                && audited_verified_functions > 0
                && audited_verified_functions <= total_obligations
                && passed_obligations == total_obligations
                && audited_verified_obligations == total_obligations));
    if !ok {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    Ok(())
}

/// Validate boundary-ledger trust model, 8 MiB `nanoda_bin` stack limit, and kernel flags.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_boundary_trust_quorum_valid(
            trust_model@,
            nanoda_stack_bytes,
            con_ron_passed,
            paranoid_passed,
        ),
        res.is_err() ==> res == Err(PccReceiptLedgerError::BoundaryReceiptMismatch),
))]
pub fn validate_boundary_trust_quorum(
    trust_model: &[u8],
    nanoda_stack_bytes: u64,
    con_ron_passed: bool,
    paranoid_passed: bool,
) -> Result<(), PccReceiptLedgerError> {
    if exact_bytes_eq(trust_model, &RELEASE_TRUST_MODEL_BYTES)
        && nanoda_stack_bytes == PCC_RELEASE_NANODA_STACK_BYTES
        && con_ron_passed
        && paranoid_passed
    {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::BoundaryReceiptMismatch)
    }
}

/// Validate eligibility for minting a `LegacyStatementToken` from a receipt.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_legacy_statement_token_valid(subject_kind@, depth_rank, authority_rank),
        res.is_err() ==> res == Err(PccReceiptLedgerError::BoundaryReceiptMismatch),
))]
pub fn validate_legacy_statement_token_policy(
    subject_kind: &[u8],
    depth_rank: u8,
    authority_rank: u8,
) -> Result<(), PccReceiptLedgerError> {
    if is_option_b_subject_kind_bytes(subject_kind)
        && (depth_rank == CUSTODY_DEPTH_STATEMENT_CHECKED
            || authority_rank == AUTH_RANK_LEGACY_CALLER_SUPPLIED)
    {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::BoundaryReceiptMismatch)
    }
}

/// Verify claim-bound boundary ledger context construction and mint
/// [`VerifiedBoundaryLedgerWitness`] together with decoded `(artifact_blake3, claim_id)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((w, _, _)) => {
                spec_boundary_witness_sound(w)
                    && spec_valid_axiom_mask(input.declared_axiom_mask)
                    && input.target_theorem_trimmed@.len() > 0
                    && spec_boundary_trust_quorum_valid(
                        input.trust_model@,
                        input.nanoda_stack_size_bytes,
                        input.con_ron_declarations_checked > 0,
                        true,
                    )
                    && spec_optb_claim_authority_ok(
                        spec_is_optb_subject_kind(input.subject_kind@),
                        input.allow_legacy,
                        input.depth_rank,
                        input.authority_rank,
                    )
                    && (!spec_is_optb_subject_kind(input.subject_kind@) || input.has_manifest)
            }
            Err(_) => true,
        }
))]
pub fn verify_boundary_claim_binding(
    input: &BoundaryClaimBindInput<'_>,
) -> Result<(VerifiedBoundaryLedgerWitness, [u8; 32], [u8; 32]), PccReceiptLedgerError> {
    let BoundaryClaimBindInput {
        target_theorem_trimmed,
        trust_model,
        nanoda_stack_size_bytes,
        con_ron_declarations_checked,
        subject_kind,
        depth_rank,
        authority_rank,
        artifact_hex,
        claim_id_hex,
        declared_axiom_mask,
        allow_legacy,
        has_manifest,
        manifest_identity_matches,
        source_closure_matches,
        base_closure_matches,
        expected_optb_claim_id,
    } = *input;
    if target_theorem_trimmed.len() == 0 {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    let cr_passed = con_ron_declarations_checked > 0;
    if validate_boundary_trust_quorum(trust_model, nanoda_stack_size_bytes, cr_passed, true)
        .is_err()
    {
        return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
    }
    if declared_axiom_mask > AXIOM_MASK_MAX {
        return Err(PccReceiptLedgerError::BoundaryUnpermittedAxiom);
    }
    let is_optb = is_option_b_subject_kind_bytes(subject_kind);
    let art_b3 = match decode_trimmed_hex32_nostd(artifact_hex) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let cl_b3 = match decode_trimmed_hex32_nostd(claim_id_hex) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let auth_ok = !(is_optb && !allow_legacy)
        || (authority_rank == AUTH_RANK_CONSUMER_GENERATED
            && (depth_rank == CUSTODY_DEPTH_COMPILATION_VERIFIED
                || depth_rank == CUSTODY_DEPTH_SPEC_VERIFIED));
    if !auth_ok {
        return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
    }
    if has_manifest {
        let closure_ok = if is_optb {
            source_closure_matches && base_closure_matches
        } else {
            source_closure_matches || base_closure_matches
        };
        let claim_ok = !is_optb || blake3_digest_eq(&cl_b3, &expected_optb_claim_id);
        if !manifest_identity_matches || !closure_ok || !claim_ok {
            return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
        }
    } else if is_optb {
        return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
    }
    let witness = VerifiedBoundaryLedgerWitness {
        is_option_b: is_optb,
        offline_digest_verified_only: false,
        live_replayed: false,
        nanoda_stack_bytes: nanoda_stack_size_bytes,
        declared_axiom_mask,
        vermilion_all_verified: false,
        digest_verified: false,
    };
    Ok((witness, art_b3, cl_b3))
}

/// Verify `BoundaryAuditLedger::from_claim_bound` Vermilion summary and residual
/// zero-SMT module consistency, minting [`VerifiedBoundaryLedgerWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_valid_axiom_mask(declared_axiom_mask),
    ensures
        match res {
            Ok(w) => {
                spec_boundary_witness_sound(w)
                    && spec_vermilion_summary_valid(
                        vermilion.status_trimmed@,
                        vermilion.solver_provenance@,
                        vermilion.all_target_modules_fully_verified,
                        vermilion.z3_usage,
                        vermilion.zero_smt_modules_empty,
                        vermilion.total_obligations,
                        vermilion.passed_obligations,
                        vermilion.audited_verified_functions,
                        vermilion.audited_verified_obligations,
                    )
                    && (residual_zero_smt_empty || residual_zero_smt_matches)
            }
            Err(PccReceiptLedgerError::BoundaryInvalidInput) => true,
            Err(_) => false,
        }
))]
pub fn verify_boundary_audit_ledger_build(
    vermilion: &VermilionSummaryInput<'_>,
    residual_zero_smt_empty: bool,
    residual_zero_smt_matches: bool,
    is_option_b: bool,
    declared_axiom_mask: u8,
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    if validate_vermilion_summary_core(vermilion).is_err() {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    if !residual_zero_smt_empty && !residual_zero_smt_matches {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    Ok(VerifiedBoundaryLedgerWitness {
        is_option_b,
        offline_digest_verified_only: false,
        live_replayed: false,
        nanoda_stack_bytes: PCC_RELEASE_NANODA_STACK_BYTES,
        declared_axiom_mask,
        vermilion_all_verified: vermilion.all_target_modules_fully_verified,
        digest_verified: true,
    })
}

/// Verify an offline boundary audit ledger JSON payload end-to-end and mint
/// [`VerifiedBoundaryLedgerWitness`] with `offline_digest_verified_only = true`
/// and `live_replayed = false`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_boundary_witness_sound(w)
                    && spec_blw_offline_only(w)
                    && !spec_blw_live_replayed(w)
                    && spec_blw_digest_verified(w)
                    && spec_valid_axiom_mask(input.declared_axiom_mask)
                    && spec_bytes_eq(input.schema@, BOUNDARY_LEDGER_SCHEMA_BYTES@)
                    && spec_is_valid_subject_kind(input.subject_kind@)
                    && input.target_theorem_trimmed@.len() > 0
                    && spec_boundary_trust_quorum_valid(
                        input.trust_model@,
                        input.nanoda_stack_size_bytes,
                        input.con_ron_passed,
                        input.leanchecker_paranoid_passed,
                    )
                    && input.permitted_axioms_match_pins
                    && input.residual_zero_smt_matches
                    && spec_bytes_eq(input.computed_ledger_blake3@, input.declared_ledger_blake3@)
            }
            Err(_) => true,
        }
))]
pub fn verify_boundary_ledger_json_core(
    input: &BoundaryLedgerJsonInput<'_>,
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    let BoundaryLedgerJsonInput {
        schema,
        subject_kind,
        target_theorem_trimmed,
        required_hex_digests,
        manifest_blake3_hex,
        verification_depth,
        statement_authority,
        trust_model,
        nanoda_stack_size_bytes,
        con_ron_passed,
        leanchecker_paranoid_passed,
        declared_axiom_mask,
        ref vermilion,
        permitted_axioms_match_pins,
        residual_zero_smt_matches,
        computed_ledger_blake3,
        declared_ledger_blake3,
    } = *input;
    if !exact_bytes_eq(schema, &BOUNDARY_LEDGER_SCHEMA_BYTES) {
        return Err(PccReceiptLedgerError::BoundarySchemaMismatch);
    }
    if !is_valid_subject_kind_bytes(subject_kind) || target_theorem_trimmed.len() == 0 {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 8,
        decreases 8 - i,
    ))]
    while i < 8 {
        if decode_strict_lower_hex32_nostd(required_hex_digests[i]).is_err() {
            return Err(PccReceiptLedgerError::BoundaryInvalidHex);
        }
        i = i + 1;
    }
    if let Some(mh) = manifest_blake3_hex {
        if decode_strict_lower_hex32_nostd(mh).is_err() {
            return Err(PccReceiptLedgerError::BoundaryInvalidHex);
        }
    }
    if parse_verification_depth_rank(verification_depth).is_err() {
        return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
    }
    if let Some(sa) = statement_authority {
        if parse_statement_authority_rank(sa).is_err() {
            return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
        }
    }
    if validate_boundary_trust_quorum(
        trust_model,
        nanoda_stack_size_bytes,
        con_ron_passed,
        leanchecker_paranoid_passed,
    )
    .is_err()
    {
        return Err(PccReceiptLedgerError::BoundaryReceiptMismatch);
    }
    if declared_axiom_mask > AXIOM_MASK_MAX {
        return Err(PccReceiptLedgerError::BoundaryUnpermittedAxiom);
    }
    if validate_vermilion_summary_core(vermilion).is_err() {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    if !permitted_axioms_match_pins {
        return Err(PccReceiptLedgerError::BoundaryAxiomPinMismatch);
    }
    if !residual_zero_smt_matches {
        return Err(PccReceiptLedgerError::BoundaryInvalidInput);
    }
    if !exact_bytes_eq(computed_ledger_blake3, declared_ledger_blake3) {
        return Err(PccReceiptLedgerError::BoundaryDigestMismatch);
    }
    Ok(VerifiedBoundaryLedgerWitness {
        is_option_b: is_option_b_subject_kind_bytes(subject_kind),
        offline_digest_verified_only: true,
        live_replayed: false,
        nanoda_stack_bytes: nanoda_stack_size_bytes,
        declared_axiom_mask,
        vermilion_all_verified: vermilion.all_target_modules_fully_verified,
        digest_verified: true,
    })
}

// ============================================================================
// 9. Receipt Custody Validators -> `VerifiedReceiptCustodyWitness`
// ============================================================================

/// Map `ReceiptBoundCoreError` to its exact canonical `PccReceiptLedgerError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_receipt_bound_core_err(err: ReceiptBoundCoreError) -> PccReceiptLedgerError {
    match err {
        ReceiptBoundCoreError::BoundTheoremMismatch => {
            PccReceiptLedgerError::ReceiptBoundTheoremMismatch
        }
        ReceiptBoundCoreError::BoundUnproved => PccReceiptLedgerError::ReceiptBoundUnproved,
        ReceiptBoundCoreError::ZeroBoundDigest => PccReceiptLedgerError::ReceiptZeroBoundDigest,
        ReceiptBoundCoreError::LegacyStatementForbidden => {
            PccReceiptLedgerError::ReceiptLegacyForbidden
        }
        ReceiptBoundCoreError::InvalidVerificationDepth => {
            PccReceiptLedgerError::ReceiptInvalidDepth
        }
    }
}

/// Map `ProvenBoundNonForgeryError` to its exact canonical `PccReceiptLedgerError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_proven_bound_non_forgery_err(
    err: ProvenBoundNonForgeryError,
) -> PccReceiptLedgerError {
    match err {
        ProvenBoundNonForgeryError::MissingLiveReplay => PccReceiptLedgerError::ReceiptUnreplayed,
        ProvenBoundNonForgeryError::EvidenceMismatch => {
            PccReceiptLedgerError::ReceiptBoundEvidenceMismatch
        }
        ProvenBoundNonForgeryError::ZeroDigest => PccReceiptLedgerError::ReceiptZeroBoundDigest,
        ProvenBoundNonForgeryError::LegacyForbidden => {
            PccReceiptLedgerError::ReceiptLegacyForbidden
        }
        ProvenBoundNonForgeryError::InvalidDepth => PccReceiptLedgerError::ReceiptInvalidDepth,
        ProvenBoundNonForgeryError::TheoremMismatch => {
            PccReceiptLedgerError::ReceiptBoundTheoremMismatch
        }
        ProvenBoundNonForgeryError::Unproved => PccReceiptLedgerError::ReceiptBoundUnproved,
    }
}

/// Map `CoreCustodyError` to its exact canonical `PccReceiptLedgerError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_custody_core_err(err: CoreCustodyError) -> PccReceiptLedgerError {
    match err {
        CoreCustodyError::ArtifactMismatch => PccReceiptLedgerError::ReceiptArtifactMismatch,
        CoreCustodyError::ClaimIdMismatch => PccReceiptLedgerError::ReceiptClaimMismatch,
        _ => PccReceiptLedgerError::ReceiptZeroCustodyDigest,
    }
}

/// Verify triple-kernel quorum upgrade policy + Option B receipt witness preconditions
/// prior to minting a live `ReleaseReceipt`, returning [`VerifiedReceiptCustodyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_rcw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
                    && spec_rcw_live_replayed(w)
                    && !spec_rcw_offline_non_live(w)
            }
            Err(PccReceiptLedgerError::ReceiptWitnessInvalid) => true,
            Err(_) => false,
        }
))]
pub fn verify_receipt_mint_custody(
    nanoda_stack_bytes: u64,
    nanoda_decls: usize,
    con_ron_decls: usize,
    axiom_count: usize,
    paranoid_passed: bool,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    depth_rank: u8,
    authority_rank: u8,
    has_certified_bound: bool,
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    let observed_kernels: u8 = if paranoid_passed { 3u8 } else { 2u8 };
    if verify_receipt_quorum_upgrade_policy(
        PCC_REQUIRED_KERNEL_QUORUM,
        observed_kernels,
        true,
        false,
        false,
    )
    .is_err()
    {
        return Err(PccReceiptLedgerError::ReceiptWitnessInvalid);
    }
    let w = match verify_option_b_receipt_witness(
        nanoda_stack_bytes,
        nanoda_decls as u64,
        true,
        con_ron_decls as u64,
        paranoid_passed,
        axiom_count,
        artifact_blake3,
        export_blake3,
        base_closure_blake3,
    ) {
        Ok(ok) => ok,
        Err(_) => return Err(PccReceiptLedgerError::ReceiptWitnessInvalid),
    };
    Ok(VerifiedReceiptCustodyWitness {
        artifact_blake3: w.artifact_blake3(),
        claim_id,
        source_closure_blake3: w.base_closure_blake3(),
        base_closure_blake3: w.base_closure_blake3(),
        export_blake3: w.export_blake3(),
        receipt_blake3: [0u8; 32],
        nanoda_stack_bytes: w.nanoda_stack_bytes(),
        depth_rank,
        authority_rank,
        live_replayed: true,
        offline_non_live_authentication: false,
        has_certified_bound,
    })
}

/// Verify proven-bound non-forgery coupling for `ReleaseReceipt::from_evidence_with_proven_bound`,
/// minting [`VerifiedReceiptCustodyWitness`] with `has_certified_bound = true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_rcw_has_bound(w)
                    && spec_rcw_live_replayed(w)
                    && !spec_rcw_offline_non_live(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_receipt_proven_bound_custody(
    input: &ProvenBoundNonForgeryInput,
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    match validate_proven_bound_non_forgery(input) {
        Ok(_) => Ok(VerifiedReceiptCustodyWitness {
            artifact_blake3: input.evidence_artifact_blake3,
            claim_id: input.evidence_claim_id,
            source_closure_blake3: [0u8; 32],
            base_closure_blake3: [0u8; 32],
            export_blake3: [0u8; 32],
            receipt_blake3: input.commitment_blake3,
            nanoda_stack_bytes: PCC_RELEASE_NANODA_STACK_BYTES,
            depth_rank: CUSTODY_DEPTH_COMPILATION_VERIFIED,
            authority_rank: AUTH_RANK_CONSUMER_GENERATED,
            live_replayed: true,
            offline_non_live_authentication: false,
            has_certified_bound: true,
        }),
        Err(e) => Err(map_proven_bound_non_forgery_err(e)),
    }
}

/// Check whether an offline receipt evidence kind is ever admitted as live-replayed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_receipt_evidence_kind_admitted(kind: CoreReceiptEvidenceKind) -> bool {
    receipt_state_is_admitted(classify_receipt_evidence(kind, false))
}

/// Verify an `UntrustedReceipt` against a `ReleasePolicy` and expected
/// `(artifact_blake3, claim_id)` pins in exact fail-closed order, minting
/// [`VerifiedReceiptCustodyWitness`] with `live_replayed = false`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_offline_receipt_witness_non_live(w)
                    && spec_bytes_eq(input.schema@, RELEASE_RECEIPT_SCHEMA_BYTES@)
                    && spec_is_valid_subject_kind(input.subject_kind@)
                    && spec_bytes_eq(input.trust_model@, input.expected_trust_model@)
                    && input.nanoda_stack_size_bytes == input.required_nanoda_stack_size_bytes
                    && input.con_ron_declarations_checked > 0
                    && input.all_toolchain_pins_match
                    && input.axiom_count <= PCC_MAX_RECEIPT_AXIOMS
                    && input.all_axioms_permitted
                    && input.axioms_unique
                    && spec_bytes_eq(input.computed_receipt_hex@, input.declared_receipt_hex@)
                    && spec_rcw_nanoda_stack(w) == input.nanoda_stack_size_bytes
            }
            Err(_) => true,
        }
))]
pub fn verify_untrusted_receipt_custody(
    input: &UntrustedReceiptCustodyInput<'_>,
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    let UntrustedReceiptCustodyInput {
        schema,
        subject_kind,
        trust_model,
        expected_trust_model,
        verification_depth,
        statement_authority,
        certified_bound_hex,
        require_consumer_generated,
        nanoda_stack_size_bytes,
        required_nanoda_stack_size_bytes,
        con_ron_declarations_checked,
        all_toolchain_pins_match,
        axiom_count,
        all_axioms_permitted,
        axioms_unique,
        digest_hexes,
        computed_receipt_hex,
        declared_receipt_hex,
        expected_artifact,
        expected_claim_id,
    } = *input;
    let depth_rank = match verification_depth {
        Some(raw) => match parse_verification_depth_rank(raw) {
            Ok(r) => r,
            Err(e) => return Err(e),
        },
        None => CUSTODY_DEPTH_UNKNOWN,
    };
    let authority_rank = match statement_authority {
        Some(raw) => match parse_statement_authority_rank(raw) {
            Ok(r) => r,
            Err(e) => return Err(e),
        },
        None => AUTH_RANK_NONE,
    };
    let (has_bound, bound_nonzero) = match certified_bound_hex {
        Some(raw) => match decode_strict_lower_hex32_nostd(raw) {
            Ok(d) => (true, is_nonzero_32(&d)),
            Err(e) => return Err(e),
        },
        None => (false, false),
    };
    if let Err(e) = validate_receipt_bound_authority_coupling(
        has_bound,
        bound_nonzero,
        authority_rank_to_core(authority_rank),
        depth_rank_to_core(depth_rank),
    ) {
        return Err(map_receipt_bound_core_err(e));
    }
    let optb_req = require_consumer_generated && is_option_b_subject_kind_bytes(subject_kind);
    if verify_statement_authority_policy(
        require_consumer_generated,
        authority_rank != AUTH_RANK_LEGACY_CALLER_SUPPLIED,
    )
    .is_err()
    {
        return Err(PccReceiptLedgerError::ReceiptLegacyForbidden);
    }
    if verify_statement_authority_policy(optb_req, authority_rank == AUTH_RANK_CONSUMER_GENERATED)
        .is_err()
    {
        return Err(PccReceiptLedgerError::ReceiptLegacyForbidden);
    }
    if optb_req {
        if verify_depth_meets_minimum(depth_rank, CUSTODY_DEPTH_COMPILATION_VERIFIED).is_err() {
            return Err(PccReceiptLedgerError::ReceiptInvalidDepth);
        }
    }
    if !exact_bytes_eq(schema, &RELEASE_RECEIPT_SCHEMA_BYTES) {
        return Err(PccReceiptLedgerError::ReceiptSchemaMismatch);
    }
    if !is_valid_subject_kind_bytes(subject_kind) {
        return Err(PccReceiptLedgerError::ReceiptSubjectKindInvalid);
    }
    if !exact_bytes_eq(trust_model, expected_trust_model) {
        return Err(PccReceiptLedgerError::ReceiptTrustModelMismatch);
    }
    if nanoda_stack_size_bytes != required_nanoda_stack_size_bytes {
        return Err(PccReceiptLedgerError::ReceiptStackLimitMismatch);
    }
    if con_ron_declarations_checked == 0 {
        return Err(PccReceiptLedgerError::ReceiptConRonDeclsZero);
    }
    if !all_toolchain_pins_match {
        return Err(PccReceiptLedgerError::ReceiptToolchainPinMismatch);
    }
    if axiom_count > PCC_MAX_RECEIPT_AXIOMS || !all_axioms_permitted {
        return Err(PccReceiptLedgerError::ReceiptForbiddenAxiom);
    }
    if !axioms_unique {
        return Err(PccReceiptLedgerError::ReceiptDuplicateAxiom);
    }
    let d0 = match decode_strict_lower_hex32_nostd(digest_hexes[0]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let d1 = match decode_strict_lower_hex32_nostd(digest_hexes[1]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let d2 = match decode_strict_lower_hex32_nostd(digest_hexes[2]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let d3 = match decode_strict_lower_hex32_nostd(digest_hexes[3]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let d4 = match decode_strict_lower_hex32_nostd(digest_hexes[4]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let d5 = match decode_strict_lower_hex32_nostd(digest_hexes[5]) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    if !exact_bytes_eq(computed_receipt_hex, declared_receipt_hex) {
        return Err(PccReceiptLedgerError::ReceiptTampered);
    }
    let na = is_nonzero_32(&d0);
    let nc = is_nonzero_32(&d1);
    let ns = is_nonzero_32(&d2);
    let nb = is_nonzero_32(&d3);
    let ne = is_nonzero_32(&d4);
    let nr = is_nonzero_32(&d5);
    let art_eq = blake3_digest_eq(&d0, &expected_artifact);
    let cl_eq = blake3_digest_eq(&d1, &expected_claim_id);
    if let Err(e) = verify_option_b_custody_chain(na, nc, ns, nb, ne, nr, art_eq, cl_eq) {
        return Err(map_custody_core_err(e));
    }
    let live = is_receipt_evidence_kind_admitted(CoreReceiptEvidenceKind::OfflineFormatRevalidated);
    if live {
        return Err(PccReceiptLedgerError::ReceiptUnreplayed);
    }
    let effective_depth = if depth_rank == CUSTODY_DEPTH_UNKNOWN {
        CUSTODY_DEPTH_STATEMENT_CHECKED
    } else {
        depth_rank
    };
    Ok(VerifiedReceiptCustodyWitness {
        artifact_blake3: d0,
        claim_id: d1,
        source_closure_blake3: d2,
        base_closure_blake3: d3,
        export_blake3: d4,
        receipt_blake3: d5,
        nanoda_stack_bytes: nanoda_stack_size_bytes,
        depth_rank: effective_depth,
        authority_rank,
        live_replayed: false,
        offline_non_live_authentication: true,
        has_certified_bound: has_bound,
    })
}

/// Verify LMS-signed receipt envelope schema & signature kind and mint a non-live
/// [`VerifiedReceiptCustodyWitness`] from a verified inner receipt custody witness.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_lms_envelope_header_valid(schema@, signature_kind@)
                    && spec_offline_receipt_witness_non_live(w)
            }
            Err(PccReceiptLedgerError::LmsEnvelopeSchemaMismatch) => {
                !spec_bytes_eq(schema@, LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES@)
            }
            Err(PccReceiptLedgerError::LmsSignatureKindMismatch) => {
                spec_bytes_eq(schema@, LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES@)
                    && !spec_bytes_eq(signature_kind@, LMS_APPROVAL_SIG_KIND_BYTES@)
            }
            Err(_) => true,
        }
))]
pub fn verify_lms_receipt_envelope_custody(
    schema: &[u8],
    signature_kind: &[u8],
    receipt_witness: &VerifiedReceiptCustodyWitness,
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    if !exact_bytes_eq(schema, &LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES) {
        return Err(PccReceiptLedgerError::LmsEnvelopeSchemaMismatch);
    }
    if !exact_bytes_eq(signature_kind, &LMS_APPROVAL_SIG_KIND_BYTES) {
        return Err(PccReceiptLedgerError::LmsSignatureKindMismatch);
    }
    let live = is_receipt_evidence_kind_admitted(CoreReceiptEvidenceKind::OfflineLmsAuthenticated);
    if live {
        return Err(PccReceiptLedgerError::ReceiptUnreplayed);
    }
    Ok(VerifiedReceiptCustodyWitness {
        artifact_blake3: receipt_witness.artifact_blake3,
        claim_id: receipt_witness.claim_id,
        source_closure_blake3: receipt_witness.source_closure_blake3,
        base_closure_blake3: receipt_witness.base_closure_blake3,
        export_blake3: receipt_witness.export_blake3,
        receipt_blake3: receipt_witness.receipt_blake3,
        nanoda_stack_bytes: receipt_witness.nanoda_stack_bytes,
        depth_rank: receipt_witness.depth_rank,
        authority_rank: receipt_witness.authority_rank,
        live_replayed: false,
        offline_non_live_authentication: true,
        has_certified_bound: receipt_witness.has_certified_bound,
    })
}

/// Validate LMS-signed receipt envelope schema & signature kind before inner receipt check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_lms_envelope_header_valid(schema@, signature_kind@),
))]
pub fn validate_lms_receipt_envelope_header(
    schema: &[u8],
    signature_kind: &[u8],
) -> Result<(), PccReceiptLedgerError> {
    if !exact_bytes_eq(schema, &LMS_RECEIPT_ENVELOPE_SCHEMA_BYTES) {
        return Err(PccReceiptLedgerError::LmsEnvelopeSchemaMismatch);
    }
    if !exact_bytes_eq(signature_kind, &LMS_APPROVAL_SIG_KIND_BYTES) {
        return Err(PccReceiptLedgerError::LmsSignatureKindMismatch);
    }
    Ok(())
}

// ============================================================================
// 10. Release Check & Cutover Validators -> `VerifiedReleaseCheckWitness`
// ============================================================================

/// Map `ReleaseCheckerCoreError` to its exact canonical `PccReceiptLedgerError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_release_checker_core_err(err: ReleaseCheckerCoreError) -> PccReceiptLedgerError {
    match err {
        ReleaseCheckerCoreError::OleanCacheForbidden => PccReceiptLedgerError::OleanCacheForbidden,
        ReleaseCheckerCoreError::ReplayExportHashMismatch => {
            PccReceiptLedgerError::CutoverReplayMismatch
        }
        ReleaseCheckerCoreError::ReplayBindingMismatch => {
            PccReceiptLedgerError::CutoverBindingMismatch
        }
        ReleaseCheckerCoreError::TrustModelMismatch => {
            PccReceiptLedgerError::CutoverTrustModelMismatch
        }
        ReleaseCheckerCoreError::NanodaStackLimitInvalid => {
            PccReceiptLedgerError::CutoverStackLimitInvalid
        }
        ReleaseCheckerCoreError::ReplayIncomplete => PccReceiptLedgerError::CutoverReplayIncomplete,
        ReleaseCheckerCoreError::ForbiddenAxiom => PccReceiptLedgerError::CutoverForbiddenAxiom,
        _ => PccReceiptLedgerError::CutoverManifestMismatch,
    }
}

/// Enforce Option-B-only ban on warm `.olean` caches in `ReleaseChecker`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> !has_warm_olean_cache,
        res.is_err() ==> res == Err(PccReceiptLedgerError::OleanCacheForbidden),
))]
pub fn verify_release_no_olean_cache(
    has_warm_olean_cache: bool,
) -> Result<(), PccReceiptLedgerError> {
    match check_no_olean_cache_configured(has_warm_olean_cache) {
        Ok(()) => Ok(()),
        Err(_) => Err(PccReceiptLedgerError::OleanCacheForbidden),
    }
}

/// Verify constant-time 4-digest coupling between verified spec profile manifest,
/// target binding, and pinned base closure.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_release_pipeline_manifest_valid(
            manifest_spec_id@,
            manifest_contract_id@,
            manifest_abi_id@,
            manifest_closure@,
            binding_spec_id@,
            binding_contract_id@,
            binding_abi_id@,
            pinned_base_closure@,
        ),
        res.is_err() ==> res == Err(PccReceiptLedgerError::CutoverManifestMismatch),
))]
pub fn verify_release_pipeline_manifest_binding(
    manifest_spec_id: &[u8; 32],
    manifest_contract_id: &[u8; 32],
    manifest_abi_id: &[u8; 32],
    manifest_closure: &[u8; 32],
    binding_spec_id: &[u8; 32],
    binding_contract_id: &[u8; 32],
    binding_abi_id: &[u8; 32],
    pinned_base_closure: &[u8; 32],
) -> Result<(), PccReceiptLedgerError> {
    if blake3_digest_eq(manifest_spec_id, binding_spec_id)
        && blake3_digest_eq(manifest_contract_id, binding_contract_id)
        && blake3_digest_eq(manifest_abi_id, binding_abi_id)
        && blake3_digest_eq(manifest_closure, pinned_base_closure)
    {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::CutoverManifestMismatch)
    }
}

/// Verify consumer-built obligation `max_stack` equals manifest `max_stack_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (built_max_stack == manifest_max_stack),
        res.is_err() ==> res == Err(PccReceiptLedgerError::CutoverManifestMismatch),
))]
pub const fn verify_release_consumer_stack_match(
    built_max_stack: u64,
    manifest_max_stack: u64,
) -> Result<(), PccReceiptLedgerError> {
    if built_max_stack == manifest_max_stack {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::CutoverManifestMismatch)
    }
}

/// Verify constant-time 2-digest coupling between verified export and spec manifest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_release_export_manifest_valid(
            manifest_theorem_ast@,
            manifest_closure@,
            export_theorem_ast@,
            export_base_closure@,
        ),
        res.is_err() ==> res == Err(PccReceiptLedgerError::CutoverManifestMismatch),
))]
pub fn verify_release_export_manifest_binding(
    manifest_theorem_ast: &[u8; 32],
    manifest_closure: &[u8; 32],
    export_theorem_ast: &[u8; 32],
    export_base_closure: &[u8; 32],
) -> Result<(), PccReceiptLedgerError> {
    if blake3_digest_eq(manifest_theorem_ast, export_theorem_ast)
        && blake3_digest_eq(manifest_closure, export_base_closure)
    {
        Ok(())
    } else {
        Err(PccReceiptLedgerError::CutoverManifestMismatch)
    }
}

/// Validate 19-point Option B cutover admission for `BoundObligation::for_option_b_export`
/// and mint [`VerifiedReleaseCheckWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_option_b_cutover_admitted(*cutover)
                    && spec_rlw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
                    && spec_rlw_nanoda_decls(w) > 0
            }
            Err(_) => !spec_option_b_cutover_admitted(*cutover),
        }
))]
pub fn verify_bound_obligation_cutover(
    cutover: &OptionBCutoverAdmissionInput,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
) -> Result<VerifiedReleaseCheckWitness, PccReceiptLedgerError> {
    match validate_option_b_cutover_admission(cutover) {
        Ok(_) => Ok(VerifiedReleaseCheckWitness {
            artifact_blake3,
            export_blake3,
            base_closure_blake3,
            nanoda_stack_bytes: cutover.replay_nanoda_stack_bytes,
            nanoda_decls_checked: cutover.nanoda_decls_checked,
            con_ron_decls_checked: cutover.con_ron_decls_checked,
            axiom_count: 0usize,
            consumer_stack_bound_eligible: false,
        }),
        Err(e) => Err(map_release_checker_core_err(e)),
    }
}

/// Validate complete `ReleaseChecker::certify` admission: no warm `.olean` cache,
/// 19-point Option B cutover admission, triple-kernel quorum upgrade policy,
/// Option B receipt witness preconditions, and consumer stack-bound minting
/// eligibility — minting [`VerifiedReleaseCheckWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                !input.has_warm_olean_cache
                    && spec_option_b_cutover_admitted(input.cutover)
                    && spec_release_check_witness_sound(w)
                    && (spec_rlw_stack_bound_eligible(w)
                        <==> (input.is_consumer_generated
                            && !input.is_statement_checked
                            && input.has_verified_theorem))
            }
            Err(_) => true,
        }
))]
pub fn verify_release_check_admission(
    input: &ReleaseCheckAdmissionInput,
) -> Result<VerifiedReleaseCheckWitness, PccReceiptLedgerError> {
    let ReleaseCheckAdmissionInput {
        has_warm_olean_cache,
        cutover,
        artifact_blake3,
        export_blake3,
        base_closure_blake3,
        axiom_count,
        is_consumer_generated,
        is_statement_checked,
        has_verified_theorem,
    } = *input;
    if verify_release_no_olean_cache(has_warm_olean_cache).is_err() {
        return Err(PccReceiptLedgerError::OleanCacheForbidden);
    }
    if let Err(e) = validate_option_b_cutover_admission(&cutover) {
        return Err(map_release_checker_core_err(e));
    }
    let observed_kernels: u8 = if cutover.paranoid_passed { 3u8 } else { 2u8 };
    if verify_receipt_quorum_upgrade_policy(
        PCC_REQUIRED_KERNEL_QUORUM,
        observed_kernels,
        true,
        false,
        false,
    )
    .is_err()
    {
        return Err(PccReceiptLedgerError::ReceiptWitnessInvalid);
    }
    let rw = match verify_option_b_receipt_witness(
        cutover.replay_nanoda_stack_bytes,
        cutover.nanoda_decls_checked as u64,
        true,
        cutover.con_ron_decls_checked as u64,
        cutover.paranoid_passed,
        axiom_count,
        artifact_blake3,
        export_blake3,
        base_closure_blake3,
    ) {
        Ok(ok) => ok,
        Err(_) => return Err(PccReceiptLedgerError::ReceiptWitnessInvalid),
    };
    let stack_eligible = validate_verified_stack_bound_mint(
        is_consumer_generated,
        is_statement_checked,
        is_consumer_generated,
        has_verified_theorem,
    )
    .is_ok();
    Ok(VerifiedReleaseCheckWitness {
        artifact_blake3: rw.artifact_blake3(),
        export_blake3: rw.export_blake3(),
        base_closure_blake3: rw.base_closure_blake3(),
        nanoda_stack_bytes: rw.nanoda_stack_bytes(),
        nanoda_decls_checked: cutover.nanoda_decls_checked,
        con_ron_decls_checked: cutover.con_ron_decls_checked,
        axiom_count,
        consumer_stack_bound_eligible: stack_eligible,
    })
}

/// Validate every axiom byte slice check used by cutover admission.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_permitted_axiom(ax@),
))]
pub fn is_release_permitted_axiom_bytes(ax: &[u8]) -> bool {
    is_permitted_axiom_bytes(ax)
}

/// Verify stack-bound minting eligibility gate for consumer-generated Option B receipts.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (is_consumer_generated && !is_statement_checked && has_proved_max_stack && has_verified_theorem),
        res.is_err() ==> res == Err(PccReceiptLedgerError::ReceiptBoundUnproved),
))]
pub fn verify_release_stack_bound_mint_gate(
    is_consumer_generated: bool,
    is_statement_checked: bool,
    has_proved_max_stack: bool,
    has_verified_theorem: bool,
) -> Result<(), PccReceiptLedgerError> {
    match validate_verified_stack_bound_mint(
        is_consumer_generated,
        is_statement_checked,
        has_proved_max_stack,
        has_verified_theorem,
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(PccReceiptLedgerError::ReceiptBoundUnproved),
    }
}

// ============================================================================
// 11. Compact Verus-Verified Tuple/Array Call-Site Entrypoints
// ============================================================================

/// Compact Verus-verified wrapper around [`validate_vermilion_summary_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_vermilion_args(
    status_trimmed: &[u8],
    solver_provenance: &[u8],
    all_fully_verified: bool,
    z3: Option<bool>,
    zero_smt_empty: bool,
    counts: [u64; 4],
) -> Result<(), PccReceiptLedgerError> {
    let inp = VermilionSummaryInput {
        status_trimmed,
        solver_provenance,
        all_target_modules_fully_verified: all_fully_verified,
        z3_usage: z3_usage_from_option_bool(z3),
        zero_smt_modules_empty: zero_smt_empty,
        total_obligations: counts[0],
        passed_obligations: counts[1],
        audited_verified_functions: counts[2],
        audited_verified_obligations: counts[3],
    };
    validate_vermilion_summary_core(&inp)
}

/// Compact Verus-verified wrapper around [`verify_boundary_claim_binding`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((w, _, _)) => spec_boundary_witness_sound(w),
            Err(_) => true,
        }
))]
pub fn verify_boundary_claim_args(
    s: [&[u8]; 5],
    u: (u64, usize, u8, u8, u8),
    f: [bool; 5],
    expected_optb_claim_id: [u8; 32],
) -> Result<(VerifiedBoundaryLedgerWitness, [u8; 32], [u8; 32]), PccReceiptLedgerError> {
    let inp = BoundaryClaimBindInput {
        target_theorem_trimmed: s[0],
        trust_model: s[1],
        nanoda_stack_size_bytes: u.0,
        con_ron_declarations_checked: u.1,
        subject_kind: s[2],
        depth_rank: u.2,
        authority_rank: u.3,
        artifact_hex: s[3],
        claim_id_hex: s[4],
        declared_axiom_mask: u.4,
        allow_legacy: f[0],
        has_manifest: f[1],
        manifest_identity_matches: f[2],
        source_closure_matches: f[3],
        base_closure_matches: f[4],
        expected_optb_claim_id,
    };
    verify_boundary_claim_binding(&inp)
}

/// Compact Verus-verified wrapper around [`verify_boundary_audit_ledger_build`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_valid_axiom_mask(declared_axiom_mask),
    ensures
        match res {
            Ok(w) => spec_boundary_witness_sound(w),
            Err(_) => true,
        }
))]
pub fn verify_boundary_audit_args(
    status_trimmed: &[u8],
    solver_provenance: &[u8],
    f: [bool; 5],
    z3: Option<bool>,
    counts: [u64; 4],
    declared_axiom_mask: u8,
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    let vc = VermilionSummaryInput {
        status_trimmed,
        solver_provenance,
        all_target_modules_fully_verified: f[0],
        z3_usage: z3_usage_from_option_bool(z3),
        zero_smt_modules_empty: f[1],
        total_obligations: counts[0],
        passed_obligations: counts[1],
        audited_verified_functions: counts[2],
        audited_verified_obligations: counts[3],
    };
    verify_boundary_audit_ledger_build(&vc, f[2], f[3], f[4], declared_axiom_mask)
}

/// Compact Verus-verified wrapper around [`verify_boundary_ledger_json_core`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_boundary_witness_sound(w)
                    && spec_blw_offline_only(w)
                    && !spec_blw_live_replayed(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_boundary_json_args(
    s: [&[u8]; 9],
    d: [&[u8]; 8],
    o: [Option<&[u8]>; 2],
    u: (u64, u8),
    f: [bool; 6],
    z3: Option<bool>,
    counts: [u64; 4],
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    let inp = BoundaryLedgerJsonInput {
        schema: s[0],
        subject_kind: s[1],
        target_theorem_trimmed: s[2],
        required_hex_digests: d,
        manifest_blake3_hex: o[0],
        verification_depth: s[3],
        statement_authority: o[1],
        trust_model: s[4],
        nanoda_stack_size_bytes: u.0,
        con_ron_passed: f[0],
        leanchecker_paranoid_passed: f[1],
        declared_axiom_mask: u.1,
        vermilion: VermilionSummaryInput {
            status_trimmed: s[7],
            solver_provenance: s[8],
            all_target_modules_fully_verified: f[4],
            z3_usage: z3_usage_from_option_bool(z3),
            zero_smt_modules_empty: f[5],
            total_obligations: counts[0],
            passed_obligations: counts[1],
            audited_verified_functions: counts[2],
            audited_verified_obligations: counts[3],
        },
        permitted_axioms_match_pins: f[2],
        residual_zero_smt_matches: f[3],
        computed_ledger_blake3: s[5],
        declared_ledger_blake3: s[6],
    };
    verify_boundary_ledger_json_core(&inp)
}

/// Compact Verus-verified wrapper around [`verify_receipt_mint_custody`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_rcw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
                    && spec_rcw_live_replayed(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_receipt_mint_args(
    stack_bytes: u64,
    counts: [usize; 3],
    ranks: [u8; 2],
    flags: [bool; 2],
    digests: [[u8; 32]; 4],
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    verify_receipt_mint_custody(
        stack_bytes,
        counts[0],
        counts[1],
        counts[2],
        flags[0],
        digests[0],
        digests[1],
        digests[2],
        digests[3],
        ranks[0],
        ranks[1],
        flags[1],
    )
}

/// Build a [`ProvenBoundNonForgeryInput`] from compact bool/digest/u64 arrays.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn build_proven_bound_input(
    f: [bool; 10],
    d: [[u8; 32]; 3],
    b: [u64; 2],
) -> ProvenBoundNonForgeryInput {
    ProvenBoundNonForgeryInput {
        live_triple_kernel_replayed: f[0],
        consumer_owned_statement: f[1],
        is_compilation_or_spec_depth: f[2],
        bound_claim_id: d[0],
        evidence_claim_id: d[0],
        bound_artifact_blake3: d[1],
        evidence_artifact_blake3: d[1],
        commitment_blake3: d[2],
        theorem_verified: f[3],
        has_proved_max_stack: f[4],
        proved_max_stack_bytes: b[0],
        is_stack_bytes_unit: f[5],
        is_static_peak_stack_rule: f[6],
        is_store_world_model: f[7],
        input_domain_empty: f[8],
        is_const_bound: f[9],
        declared_bound_bytes: b[1],
    }
}

/// Compact Verus-verified wrapper around [`verify_receipt_proven_bound_custody`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_rcw_has_bound(w) && spec_rcw_live_replayed(w),
            Err(_) => true,
        }
))]
pub fn verify_proven_bound_args(
    f: [bool; 10],
    d: [[u8; 32]; 3],
    b: [u64; 2],
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    let inp = build_proven_bound_input(f, d, b);
    verify_receipt_proven_bound_custody(&inp)
}

/// Compact Verus-verified wrapper around [`verify_untrusted_receipt_custody`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_offline_receipt_witness_non_live(w),
            Err(_) => true,
        }
))]
pub fn verify_untrusted_receipt_args(
    s: [&[u8]; 6],
    o: [Option<&[u8]>; 3],
    d: [&[u8]; 6],
    u: [u64; 2],
    n: [usize; 2],
    f: [bool; 4],
    exp: [[u8; 32]; 2],
) -> Result<VerifiedReceiptCustodyWitness, PccReceiptLedgerError> {
    let inp = UntrustedReceiptCustodyInput {
        schema: s[0],
        subject_kind: s[1],
        trust_model: s[2],
        expected_trust_model: s[3],
        verification_depth: o[0],
        statement_authority: o[1],
        certified_bound_hex: o[2],
        require_consumer_generated: f[0],
        nanoda_stack_size_bytes: u[0],
        required_nanoda_stack_size_bytes: u[1],
        con_ron_declarations_checked: n[0],
        all_toolchain_pins_match: f[1],
        axiom_count: n[1],
        all_axioms_permitted: f[2],
        axioms_unique: f[3],
        digest_hexes: d,
        computed_receipt_hex: s[4],
        declared_receipt_hex: s[5],
        expected_artifact: exp[0],
        expected_claim_id: exp[1],
    };
    verify_untrusted_receipt_custody(&inp)
}

/// Compact Verus-verified wrapper around [`verify_bound_obligation_cutover`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_rlw_nanoda_stack(w) == PCC_RELEASE_NANODA_STACK_BYTES
                    && spec_rlw_nanoda_decls(w) > 0
            }
            Err(_) => true,
        }
))]
pub fn verify_bound_cutover_args(
    f: [bool; 13],
    u: [u64; 2],
    n: [usize; 4],
    d: [[u8; 32]; 3],
) -> Result<VerifiedReleaseCheckWitness, PccReceiptLedgerError> {
    let cut = OptionBCutoverAdmissionInput {
        export_blake3_matches: f[0],
        binding_matches: f[1],
        verification_depth_matches: f[2],
        statement_authority_matches: f[3],
        trust_model_matches: f[4],
        replay_nanoda_stack_bytes: u[0],
        toolchain_nanoda_stack_bytes: u[1],
        paranoid_passed: f[5],
        nanoda_decls_checked: n[0],
        dag_decl_count: n[1],
        con_ron_decls_checked: n[2],
        dag_top_level_decl_count: n[3],
        axioms_match_export: f[6],
        all_axioms_permitted: f[7],
        manifest_spec_id_matches: f[8],
        manifest_contract_id_matches: f[9],
        manifest_abi_id_matches: f[10],
        manifest_closure_matches: f[11],
        manifest_theorem_ast_matches: f[12],
    };
    verify_bound_obligation_cutover(&cut, d[0], d[1], d[2])
}

/// Compact Verus-verified wrapper around [`verify_release_check_admission`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_release_check_witness_sound(w),
            Err(_) => true,
        }
))]
pub fn verify_release_check_args(
    f: [bool; 13],
    g: [bool; 4],
    u: [u64; 2],
    n: [usize; 4],
    axiom_count: usize,
    d: [[u8; 32]; 3],
) -> Result<VerifiedReleaseCheckWitness, PccReceiptLedgerError> {
    let inp = ReleaseCheckAdmissionInput {
        has_warm_olean_cache: g[0],
        cutover: OptionBCutoverAdmissionInput {
            export_blake3_matches: f[0],
            binding_matches: f[1],
            verification_depth_matches: f[2],
            statement_authority_matches: f[3],
            trust_model_matches: f[4],
            replay_nanoda_stack_bytes: u[0],
            toolchain_nanoda_stack_bytes: u[1],
            paranoid_passed: f[5],
            nanoda_decls_checked: n[0],
            dag_decl_count: n[1],
            con_ron_decls_checked: n[2],
            dag_top_level_decl_count: n[3],
            axioms_match_export: f[6],
            all_axioms_permitted: f[7],
            manifest_spec_id_matches: f[8],
            manifest_contract_id_matches: f[9],
            manifest_abi_id_matches: f[10],
            manifest_closure_matches: f[11],
            manifest_theorem_ast_matches: f[12],
        },
        artifact_blake3: d[0],
        export_blake3: d[1],
        base_closure_blake3: d[2],
        axiom_count,
        is_consumer_generated: g[1],
        is_statement_checked: g[2],
        has_verified_theorem: g[3],
    };
    verify_release_check_admission(&inp)
}

/// Tuple-based Vermilion summary validator wrapper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_vermilion_tuple(
    v: (&[u8], &[u8], bool, Option<bool>, bool, [u64; 4]),
) -> Result<(), PccReceiptLedgerError> {
    verify_vermilion_args(v.0, v.1, v.2, v.3, v.4, v.5)
}

/// Tuple-based boundary audit ledger build validator wrapper.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_valid_axiom_mask(mask),
    ensures
        match res {
            Ok(w) => spec_boundary_witness_sound(w),
            Err(_) => true,
        }
))]
pub fn verify_boundary_audit_tuple(
    v: (&[u8], &[u8], bool, Option<bool>, bool, [u64; 4]),
    f: [bool; 3],
    mask: u8,
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    verify_boundary_audit_args(v.0, v.1, [v.2, v.4, f[0], f[1], f[2]], v.3, v.5, mask)
}

/// Tuple-based boundary ledger JSON validator wrapper.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => {
                spec_boundary_witness_sound(w)
                    && spec_blw_offline_only(w)
                    && !spec_blw_live_replayed(w)
            }
            Err(_) => true,
        }
))]
pub fn verify_boundary_json_tuple(
    s: [&[u8]; 7],
    d: [&[u8]; 8],
    o: [Option<&[u8]>; 2],
    u: (u64, u8),
    f: [bool; 4],
    v: (&[u8], &[u8], bool, Option<bool>, bool, [u64; 4]),
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    verify_boundary_json_args(
        [s[0], s[1], s[2], s[3], s[4], s[5], s[6], v.0, v.1],
        d,
        o,
        u,
        [f[0], f[1], f[2], f[3], v.2, v.4],
        v.3,
        v.5,
    )
}

/// Array-based 4-digest release pipeline manifest coupling wrapper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_pipeline_manifest_arr(
    m: [&[u8; 32]; 4],
    b: [&[u8; 32]; 4],
) -> Result<(), PccReceiptLedgerError> {
    verify_release_pipeline_manifest_binding(m[0], m[1], m[2], m[3], b[0], b[1], b[2], b[3])
}

/// Array-based 2-digest release export-manifest coupling wrapper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_export_manifest_arr(
    m: [&[u8; 32]; 2],
    e: [&[u8; 32]; 2],
) -> Result<(), PccReceiptLedgerError> {
    verify_release_export_manifest_binding(m[0], m[1], e[0], e[1])
}

/// Verified boundary-claim binding that computes the canonical Option B `claim_id`
/// directly inside Verus from the decoded `artifact_blake3` and manifest digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_boundary_witness_sound(w),
            Err(_) => true,
        }
))]
pub fn verify_boundary_claim_with_manifest(
    s: [&[u8]; 6],
    u: (u64, usize, u8, u8, u8),
    f: [bool; 5],
    ids: [&[u8; 32]; 4],
    man_sc_ast: Option<(&[u8; 32], &[u8; 32])>,
) -> Result<VerifiedBoundaryLedgerWitness, PccReceiptLedgerError> {
    let exp = match man_sc_ast {
        Some((sc, ast)) => match decode_trimmed_hex32_nostd(s[3]) {
            Ok(art) => compute_option_b_export_claim_id(
                sc, ids[0], ids[1], ids[2], ids[3], &art, s[5], ast,
            ),
            Err(_) => [0u8; 32],
        },
        None => [0u8; 32],
    };
    match verify_boundary_claim_args([s[0], s[1], s[2], s[3], s[4]], u, f, exp) {
        Ok((w, _, _)) => Ok(w),
        Err(e) => Err(e),
    }
}
