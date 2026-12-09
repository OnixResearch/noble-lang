#![forbid(unsafe_code)]
//! One PCC Release Custody, Checker & Receipt Authority (`crates/noble-pcc/src/release/`).
//!
//! Enforces Astra 6.2's structural anti-regression invariants:
//! - `runner` (STRICTLY PRIVATE — NOT `pub`!): owns `DualKernelObservation` and executes pinned
//!   `lean`, `leanexport`, theorem-type & byte-def NDJSON verification, `nanoda_bin` (strict
//!   8 MiB stack, hard axiom errors), `con-ron --verified --jobs=1` (Aeneas-verified independent
//!   Rust Lean 4 kernel veto on the exact immutable `export_path`), and
//!   `leanchecker-paranoid --fresh` in a scrubbed env.
//! - `custody`: `PinnedToolchain`, compiled-in `ApprovedSourceClosure` + `SourceSnapshot`
//!   (`0o500`/`0o400`), compiled-in `ReleaseBasePin`, and `AdmittedBaseClosure` (private cold build
//!   via `compile_from_snapshot` or compiled-in warm pin via `stage_from_release_pin`; strict
//!   `LEAN_PATH = [fresh_out_dir, staged_base (, staged_callees)]`).
//! - `check`: Single-input `ReleaseChecker::certify(BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial>`,
//!   closed `Subject`, private-constructor `ReleaseEvidence`, and unconvertible `DevDiagnostic`.
//! - `receipt`: `Serialize`-only v2 `ReleaseReceipt::from_evidence` and fail-closed
//!   `UntrustedReceipt::revalidate_against` returning `FormatValidatedUnreplayed`.
//!
//! ## Frozen Step 3 Hybrid Isolation Contract (TCB Boundary — DO NOT VIOLATE)
//! - **Option B untrusted AI Lean elaboration is STRICTLY FORBIDDEN inside `release/runner.rs`.**
//!   `release/runner.rs` MUST ONLY compile consumer-derived `BoundObligation` Lean modules bound
//!   from consumer-parsed SSA/ELF/alloc inputs against compiled-in `ApprovedSourceClosure`
//!   (`SourceSnapshot`) and sealed `AdmittedBaseClosure`. It MUST NEVER accept, elaborate, or
//!   replay agent-authored or producer-authored Lean source or proof tactics.
//! - **Untrusted `.olean` import is STRICTLY FORBIDDEN in `noble-pcc`.** Raw caller or agent
//!   `.olean` cache directories NEVER enter `LEAN_PATH`, and `.olean` files produced outside
//!   `AdmittedBaseClosure` (`compile_from_snapshot` / compiled-in `ReleaseBasePin`) or
//!   cryptographically authenticated release callee stores are NEVER imported into `noble-pcc`.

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
    certify_option_b, certify_option_b_export, BoundObligation, DevDiagnostic,
    OptionBCertifyRequest, OptionBExportCertifyRequest, ReleaseChecker, ReleaseEvidence, Subject,
};
pub use custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    ReleaseDenial, SourceSnapshot, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
pub use option_b_sandbox::{
    preflight_check_option_b_lean_source, OptionBSandboxError, PreflightReport,
    E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, OPTB_PREFLIGHT_DIGEST_DOMAIN,
};
pub use receipt::{
    FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
    RELEASE_RECEIPT_SCHEMA,
};
