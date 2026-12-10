#![forbid(unsafe_code)]
//! Option-B-Only PCC Release Custody, Checker & Receipt Authority (`crates/noble-pcc/src/release/`).
//!
//! Enforces structural anti-regression invariants:
//! - `option_b_sandbox`: two-stage disposable `bwrap`+`prlimit`+`seccomp` untrusted Lean 4.35
//!   elaboration & export, clean external `ExportDag` AST/Merkle verifier against compiled-in
//!   `OptionBPinnedBaseClosure`, and live triple-kernel replay (`nanoda_bin` strict 8 MiB stack,
//!   `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh --from-export`).
//! - `custody`: `PinnedToolchain` SHA-256 + `/nix/store/` pinning and release constants (zero
//!   `.olean` compilation or disk base-cache custody inside `noble-pcc`).
//! - `runner` (STRICTLY PRIVATE — NOT `pub`!): bounded subprocess capture, `0o400` 8 MiB `nanoda_bin`
//!   config writer, and exact `con-ron` / `nanoda_bin` verdict parsers.
//! - `check`: Option-B-only `ReleaseChecker`, `BoundObligation::for_option_b_export`, and
//!   zero-`.olean` private-constructor `ReleaseEvidence`.
//! - `receipt`: `Serialize`-only v2 `ReleaseReceipt::from_evidence` and fail-closed
//!   `UntrustedReceipt::revalidate_against` returning `FormatValidatedUnreplayed`.
//! - `spec_manifest` & `boundary_ledger`: SP 800-208 LMS-signed `SpecProfileManifest` +
//!   `BoundaryAuditLedger`.
//!
//! All Option A reflective Lean source generation and `.olean` base-cache compilation live in
//! `noble-pcc-legacy::release`.

pub mod boundary_ledger;
pub mod check;
pub mod custody;
pub mod option_b_sandbox;
pub mod receipt;
mod runner;
pub mod spec_manifest;

pub use boundary_ledger::{
    audit_untrusted_receipt_offline, compiled_in_permitted_axiom_entries,
    compute_boundary_ledger_blake3, verify_boundary_ledger_json, BoundaryAuditLedger,
    BoundaryLedgerDigestInput, BoundaryObligationContext, FourLayerIdentity,
    OfflineBoundaryAuditReport, PinnedAxiomEntry, ProvenObligation, ResidualTcbDisclosure,
    VerificationTier, VerifiedBoundaryLedger, VermilionCoreBoundarySummary,
    BOUNDARY_LEDGER_DIGEST_DOMAIN, BOUNDARY_LEDGER_SCHEMA, OFFLINE_BOUNDARY_AUDIT_SCHEMA,
};
pub use check::{
    certify_option_b, certify_option_b_export, BoundObligation, OptionBCertifyRequest,
    OptionBExportCertifyRequest, ReleaseChecker, ReleaseEvidence, Subject,
};
pub use custody::{
    CustodyMode, PinnedToolchain, ReleaseDenial, LEGACY_DUAL_KERNEL_TRUST_MODEL,
    RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
pub use option_b_sandbox::{
    preflight_check_option_b_lean_source, OptionBSandboxError, PreflightReport,
    E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, OPTB_PREFLIGHT_DIGEST_DOMAIN,
};
pub use receipt::{
    FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
    RELEASE_RECEIPT_SCHEMA,
};
