#![forbid(unsafe_code)]
//! One PCC Release Custody & Receipt Authority (`crates/noble-pcc/src/release/`).
//!
//! Enforces Astra 6.2's structural anti-regression invariants:
//! - `custody`: `PinnedToolchain`, `SourceSnapshot` (`0o500`/`0o400`), and
//!   `AdmittedBaseClosure` (strict `LEAN_PATH = [fresh_out_dir, staged_base]`).
//! - `check`: Closed `Subject` enum, `evaluate_release_gate`, private-constructor
//!   `ReleaseEvidence`, and unconvertible `DevDiagnostic`.
//! - `receipt`: `Serialize`-only `ReleaseReceipt::from_evidence` and fail-closed
//!   `UntrustedReceipt::revalidate`.

pub mod check;
pub mod custody;
pub mod receipt;

pub use check::{
    evaluate_release_gate, DevDiagnostic, DualKernelObservation, ReleaseEvidence, Subject,
};
pub use custody::{
    AdmittedBaseClosure, CustodyMode, PinnedToolchain, ReleaseDenial, SourceSnapshot,
    RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
pub use receipt::{
    ReleasePolicy, ReleaseReceipt, RevalidatedReceipt, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA,
};
