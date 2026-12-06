#![forbid(unsafe_code)]
//! One PCC Release Custody, Checker & Receipt Authority (`crates/noble-pcc/src/release/`).
//!
//! Enforces Astra 6.2's structural anti-regression invariants:
//! - `runner` (STRICTLY PRIVATE — NOT `pub`!): owns `DualKernelObservation` and executes pinned
//!   `lean`, `leanexport`, theorem-type & byte-def NDJSON verification, `nanoda_bin` (strict
//!   8 MiB stack, hard axiom errors), and `leanchecker-paranoid --fresh` in a scrubbed env.
//! - `custody`: `PinnedToolchain`, compiled-in `ApprovedSourceClosure` + `SourceSnapshot`
//!   (`0o500`/`0o400`), compiled-in `ReleaseBasePin`, and `AdmittedBaseClosure` (private cold build
//!   via `compile_from_snapshot` or compiled-in warm pin via `stage_from_release_pin`; strict
//!   `LEAN_PATH = [fresh_out_dir, staged_base (, staged_callees)]`).
//! - `check`: Single-input `ReleaseChecker::certify(BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial>`,
//!   closed `Subject`, private-constructor `ReleaseEvidence`, and unconvertible `DevDiagnostic`.
//! - `receipt`: `Serialize`-only `ReleaseReceipt::from_evidence` and fail-closed
//!   `UntrustedReceipt::revalidate_against` returning `FormatValidatedUnreplayed`.

pub mod check;
pub mod custody;
pub mod receipt;
mod runner;

pub use check::{BoundObligation, DevDiagnostic, ReleaseChecker, ReleaseEvidence, Subject};
pub use custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    ReleaseDenial, SourceSnapshot, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
    RELEASE_TRUST_MODEL,
};
pub use receipt::{
    FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
    RELEASE_RECEIPT_SCHEMA,
};
