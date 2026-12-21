#![no_std]
#![forbid(unsafe_code)]
//! Minimal zero-glue `#![no_std]` `.npkg` v3 admitter facade backed exclusively by
//! Verus-verified `noble-pcc-elf-core`.
//!
//! Security & TCB invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`.
//! - ZERO dependency on `std`, `serde`, `noble-pcc`, `noble-witness-check`,
//!   `noble-verify-core`, `noble-ssa`, or `noble-lower`.
//! - Rejects `DEV_CI_LMS_PUBKEY_BLAKE3` unconditionally.
//! - Requires mandatory monomorphic `Thm` replay via `noble_pcc_elf_core::lean_kernel_ind_core::driver`
//!   AND mandatory consumer-owned `expected_statements` binding for 100% of symbols
//!   (unbound replay ALWAYS returns `AdmitDecision::UnboundRejected`, never `Admitted`).
//! - NEVER admits: a statement match does not tie the theorem to the symbol's bytes or to the
//!   consumer's definitions (audit C1/C2). After a full replay it returns
//!   `UnboundRejected` with `E_NPKG_V3_BINDING_REQUIRED`; admission goes through
//!   `noble-verify-core`'s code-bound path until this admitter implements code binding.
//! - Honest single-kernel receipt: `is_independent_kernel_verified() == false`.

extern crate alloc;

pub mod auth;
pub mod nld1_cic;
pub mod npkg_v3;
pub mod self_fixedpoint;
pub mod types;

use alloc::{borrow::ToOwned, format, vec::Vec};

use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;

use crate::auth::verify_v3_auth;
use crate::nld1_cic::replay_nld1_with_driver;
use crate::npkg_v3::{verify_npkg_v3_structure, VerifiedV3Structure};
use crate::types::{
    AdmitAuth, AdmitDecision, AdmitError, AdmitErrorKind, AdmitPolicy, MinimalAuthVerdict,
    ReplayedSymbolReceipt, UnboundRejection, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};

/// Canonical Verus-backed `#![no_std]` `.npkg` v3 structural + publisher-authentication core.
///
/// Shared across bare-metal (`noble-pcc-self`) and C-ABI (`noble-verify-abi`) callers:
/// 1. Full `.npkg` v3 structural + zero-gap + RX-gap + ELF64 W^X + `NPTB` 1-to-1 bijection check.
/// 2. Publisher authentication (keyless spec pin or SP 800-208 LMS/HSS) + unconditional
///    `DEV_CI_LMS_PUBKEY_BLAKE3` firewall.
pub fn canonical_verify_v3_envelope<'a>(npkg_bytes: &'a [u8], auth: &AdmitAuth<'_>) -> Result<(VerifiedV3Structure<'a>, MinimalAuthVerdict), AdmitError> {
    let structure = verify_npkg_v3_structure(npkg_bytes)?;
    let auth_verdict = verify_v3_auth(&structure.signing_inputs, auth)?;
    Ok((structure, auth_verdict))
}

/// Canonical Verus-backed `#![no_std]` `.npkg` v3 admission core entry point.
///
/// Enforces in strict order:
/// 1. [`canonical_verify_v3_envelope`] (Verus `elf64_loader`, `nld1_nfat_core`,
///    `npkg_header_core`, `pqc_lms_core`, `DEV_CI_LMS_PUBKEY_BLAKE3` firewall).
/// 2. Mandatory consumer-owned `expected_statements` coverage for 100% of symbols (missing
///    statements immediately return `AdmitDecision::UnboundRejected` — never `Admitted`).
/// 3. Unconditional Verus-verified `check_decl_fuel_driver` + `check_theorem_fuel_driver` +
///    `verify_export_delta_driver` CIC replay + statement binding.
/// 4. Refusal: with every theorem replayed, returns `UnboundRejected`
///    (`E_NPKG_V3_BINDING_REQUIRED`), because code binding to pinned definitions (audit C1/C2)
///    is discharged by `noble-verify-core::npkg_v3_core::verify_npkg_v3_and_admit`.
pub fn canonical_admit_core(npkg_bytes: &[u8], auth: &AdmitAuth<'_>, policy: &AdmitPolicy<'_>) -> AdmitDecision {
    let (structure, auth_verdict) = match canonical_verify_v3_envelope(npkg_bytes, auth) {
        Ok(pair) => pair, Err(e) => return AdmitDecision::Denied(e),
    };
    let Some(expected_stmts) = policy.expected_statements else {
        return AdmitDecision::UnboundRejected(UnboundRejection {
            code: E_NPKG_V3_UNBOUND_STATEMENT,
            reason: "consumer expected_statements missing; unbound replay cannot be admitted".to_owned(),
            is_independent_kernel_verified: false,
        });
    };
    let mut replayed: Vec<ReplayedSymbolReceipt> = Vec::with_capacity(structure.proof_entries.len());
    for entry in &structure.proof_entries {
        let key = (entry.isa_profile.as_str().to_owned(), entry.symbol_name.clone());
        if let Some(spec_map) = policy.expected_symbol_spec_ids {
            let Some(want_spec) = spec_map.get(&key) else {
                return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` missing spec_id pin", key.1, key.0)));
            };
            if !ct_root_eq(&entry.spec_id, want_spec) {
                return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` spec_id mismatch", key.1, key.0)));
            }
        }
        let Some(expected_stmt) = expected_stmts.get(&key) else {
            return AdmitDecision::UnboundRejected(UnboundRejection {
                code: E_NPKG_V3_UNBOUND_STATEMENT,
                reason: format!("symbol `{}@{}` missing from consumer expected_statements", key.1, key.0),
                is_independent_kernel_verified: false,
            });
        };
        let (delta_receipt, stmt_b3) = match replay_nld1_with_driver(
            policy.base_checkpoint, entry.nld1_slice, &entry.target_root, expected_stmt, policy.limits, policy.fuel,
        ) {
            Ok(pair) => pair, Err(e) => return AdmitDecision::Denied(e),
        };
        if delta_receipt.delta_checked_theorems == 0 {
            return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::MissingEmbeddedNld1, "embedded NLD1 proved zero delta theorems"));
        }
        replayed.push(ReplayedSymbolReceipt::new(
            entry.symbol_name.clone(), entry.isa_profile, entry.target_root.clone(),
            entry.spec_id, entry.artifact_blake3, entry.nld1_blake3, stmt_b3, delta_receipt,
        ));
    }
    if replayed.is_empty() || replayed.len() != structure.proof_entries.len() {
        return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::MissingEmbeddedNld1, "incomplete symbol replay coverage"));
    }
    let _ = auth_verdict;
    AdmitDecision::UnboundRejected(UnboundRejection {
        code: E_NPKG_V3_BINDING_REQUIRED,
        reason: format!("{} theorem(s) replayed against consumer statements, but code binding requires noble-verify-core", replayed.len()),
        is_independent_kernel_verified: false,
    })
}

/// Backwards-compatible alias delegating directly to [`canonical_admit_core`].
pub fn admit_npkg_v3(npkg_bytes: &[u8], auth: &AdmitAuth<'_>, policy: &AdmitPolicy<'_>) -> AdmitDecision { canonical_admit_core(npkg_bytes, auth, policy) }
