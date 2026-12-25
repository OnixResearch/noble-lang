#![no_std]
#![forbid(unsafe_code)]
//! Minimal zero-glue `#![no_std]` `.npkg` v3 Genesis admitter facade backed exclusively by
//! Verus-verified `noble-pcc-elf-core`.
//!
//! Security & TCB invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`.
//! - ZERO dependency on `std`, `serde`, `noble-pcc`, `noble-witness-check`,
//!   `noble-verify-core`, `noble-ssa`, or `noble-lower`.
//! - Rejects `DEV_CI_LMS_PUBKEY_BLAKE3` unconditionally and rejects non-`.npkg` v3 containers.
//! - [`canonical_admit_core`] NEVER admits without code bindings (`UnboundRejected` with
//!   `E_NPKG_V3_BINDING_REQUIRED`).
//! - [`canonical_admit_code_bound_genesis`] enforces BOTH consumer `expected_statements` AND
//!   [`GenesisCodeBinding`]s via Verus-verified `ouroboros_binding_core::verify_genesis_delta_code_binding`
//!   to mint the non-forgeable [`GenesisAdmitted`] witness (`is_independent_kernel_verified() == false`).

extern crate alloc;

pub mod auth;
pub mod nld1_cic;
pub mod npkg_v3;
pub mod self_fixedpoint;
pub mod types;

use alloc::{borrow::ToOwned, collections::BTreeMap, format, string::String, vec::Vec};

use noble_pcc_elf_core::elf64_loader::read_u32_le;
use noble_pcc_elf_core::npkg_header_core::v3::validate_single_executable_container_magic;
use noble_pcc_elf_core::ouroboros_binding_core::{verify_genesis_delta_code_binding, OuroborosBindingError};
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;

use crate::auth::{is_dev_ci_pubkey_wire, verify_v3_auth};
use crate::nld1_cic::{extract_genesis_code_binding, replay_nld1_with_driver, replay_nld1_with_driver_decoded};
use crate::npkg_v3::{verify_npkg_v3_structure, VerifiedV3Structure};
use crate::types::{
    deny, AdmitAuth, AdmitDecision, AdmitError, AdmitErrorKind, AdmitPolicy, GenesisAdmitted,
    GenesisBoundSymbolReceipt, GenesisCodeBinding, MinimalAuthVerdict, ReplayedSymbolReceipt,
    UnboundRejection, E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_UNBOUND_STATEMENT,
};

pub fn canonical_verify_v3_envelope<'a>(npkg_bytes: &'a [u8], auth: &AdmitAuth<'_>) -> Result<(VerifiedV3Structure<'a>, MinimalAuthVerdict), AdmitError> {
    let structure = verify_npkg_v3_structure(npkg_bytes)?;
    let auth_verdict = verify_v3_auth(&structure.signing_inputs, auth)?;
    Ok((structure, auth_verdict))
}

fn map_ouroboros_err(err: OuroborosBindingError) -> AdmitError {
    let kind = match err {
        OuroborosBindingError::NonNpkgV3Container => AdmitErrorKind::SecondaryContainerForbidden,
        OuroborosBindingError::EmptyShippedCode | OuroborosBindingError::CodeBytesMismatch => AdmitErrorKind::CodeBindingMismatch,
        OuroborosBindingError::CodeDefNotReferenced => AdmitErrorKind::CodeNotReferenced,
        OuroborosBindingError::MeaningClosureMismatch => AdmitErrorKind::MeaningClosureMismatch,
        OuroborosBindingError::DevKeyNotRejected => AdmitErrorKind::DevKeyForbidden,
        OuroborosBindingError::UnanchoredCircularBootstrap | OuroborosBindingError::GenerationNotMonotone
        | OuroborosBindingError::SpecIdMismatch | OuroborosBindingError::StackWidened
        | OuroborosBindingError::StackExceedsAbiCap | OuroborosBindingError::CtLevelDowngraded
        | OuroborosBindingError::CtLevelBelowMinimum | OuroborosBindingError::StepBoundRegressed
        | OuroborosBindingError::NotSelfAdmitted | OuroborosBindingError::Stage0NonZeroRc
        | OuroborosBindingError::VerusSelfNonZeroRc | OuroborosBindingError::X86NonZeroRc
        | OuroborosBindingError::WasmNonZeroRc | OuroborosBindingError::CrossIsaDigestDivergence
        | OuroborosBindingError::ManifestMinNodesZero | OuroborosBindingError::ManifestInsufficientNodes
        | OuroborosBindingError::ManifestNodeCountMismatch | OuroborosBindingError::ManifestNodesNotAdmitted
        | OuroborosBindingError::ManifestMerkleRootMismatch => AdmitErrorKind::ReplayFailed,
    };
    AdmitError::new(kind, format!("ouroboros_binding_core: {err:?}"))
}

/// Canonical statement-only replay entry point; ALWAYS returns `UnboundRejected(E_NPKG_V3_BINDING_REQUIRED)`
/// after replay because code bindings are not supplied. Use [`canonical_admit_code_bound_genesis`] for admission.
pub fn canonical_admit_core(npkg_bytes: &[u8], auth: &AdmitAuth<'_>, policy: &AdmitPolicy<'_>) -> AdmitDecision {
    let (structure, auth_verdict) = match canonical_verify_v3_envelope(npkg_bytes, auth) { Ok(pair) => pair, Err(e) => return AdmitDecision::Denied(e) };
    let Some(expected_stmts) = policy.expected_statements else {
        return AdmitDecision::UnboundRejected(UnboundRejection { code: E_NPKG_V3_UNBOUND_STATEMENT, reason: "consumer expected_statements missing; unbound replay cannot be admitted".to_owned(), is_independent_kernel_verified: false });
    };
    let mut replayed: Vec<ReplayedSymbolReceipt> = Vec::with_capacity(structure.proof_entries.len());
    for entry in &structure.proof_entries {
        let key = (entry.isa_profile.as_str().to_owned(), entry.symbol_name.clone());
        if let Some(spec_map) = policy.expected_symbol_spec_ids {
            let Some(want_spec) = spec_map.get(&key) else { return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` missing spec_id pin", key.1, key.0))); };
            if !ct_root_eq(&entry.spec_id, want_spec) { return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` spec_id mismatch", key.1, key.0))); }
        }
        let Some(expected_stmt) = expected_stmts.get(&key) else {
            return AdmitDecision::UnboundRejected(UnboundRejection { code: E_NPKG_V3_UNBOUND_STATEMENT, reason: format!("symbol `{}@{}` missing from consumer expected_statements", key.1, key.0), is_independent_kernel_verified: false });
        };
        let (delta_receipt, stmt_b3) = match replay_nld1_with_driver(policy.base_checkpoint, entry.nld1_slice, &entry.target_root, expected_stmt, policy.limits, policy.fuel) {
            Ok(pair) => pair, Err(e) => return AdmitDecision::Denied(e),
        };
        if delta_receipt.delta_checked_theorems == 0 { return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::MissingEmbeddedNld1, "embedded NLD1 proved zero delta theorems")); }
        replayed.push(ReplayedSymbolReceipt::new(entry.symbol_name.clone(), entry.isa_profile, entry.target_root.clone(), entry.spec_id, entry.artifact_blake3, entry.nld1_blake3, stmt_b3, delta_receipt));
    }
    if replayed.is_empty() || replayed.len() != structure.proof_entries.len() { return AdmitDecision::Denied(AdmitError::new(AdmitErrorKind::MissingEmbeddedNld1, "incomplete symbol replay coverage")); }
    let _ = auth_verdict;
    AdmitDecision::UnboundRejected(UnboundRejection { code: E_NPKG_V3_BINDING_REQUIRED, reason: format!("{} theorem(s) replayed against consumer statements, but code binding requires canonical_admit_code_bound_genesis", replayed.len()), is_independent_kernel_verified: false })
}

/// Real Verus-backed `#![no_std]` Genesis `.npkg` v3 code-bound admitter.
///
/// Requires BOTH consumer `expected_statements` AND per-`(isa, symbol)` [`GenesisCodeBinding`]s,
/// replays 100% of embedded `NLD1` theorems via Verus `lean_kernel_ind_core::driver`, extracts
/// `List UInt8` code-def bytes + theorem reachability + `meaning_closure_blake3`, and calls
/// Verus `ouroboros_binding_core::verify_genesis_delta_code_binding` to mint [`GenesisAdmitted`].
pub fn canonical_admit_code_bound_genesis(
    npkg_bytes: &[u8], auth: &AdmitAuth<'_>, policy: &AdmitPolicy<'_>,
    code_bindings: &BTreeMap<(String, String), GenesisCodeBinding>,
) -> Result<GenesisAdmitted, AdmitError> {
    if npkg_bytes.len() >= 12 {
        let (m, v) = (&npkg_bytes[0..8], read_u32_le(npkg_bytes, 8).unwrap_or(0));
        if (m == b"NPKG\x01\x00\x00\x00" && v == 1) || (m == b"NPKG\x02\x00\x00\x00" && v == 2) {
            return deny(AdmitErrorKind::LegacyUnreplayedRetired, "legacy .npkg v1/v2 retired");
        }
    }
    validate_single_executable_container_magic(npkg_bytes)
        .map_err(|_| AdmitError::new(AdmitErrorKind::SecondaryContainerForbidden, "only .npkg v3 (NPKG\\x03\\x00\\x00\\x00) is permitted"))?;
    let (structure, auth_verdict) = canonical_verify_v3_envelope(npkg_bytes, auth)?;
    let dev_key_rejected = match *auth {
        AdmitAuth::KeylessPinnedSpec { expected_spec_id: _, expected_exec_text_blake3: _, expected_artifact_blake3: _ } => true,
        AdmitAuth::LmsV3 { pubkey_bytes, sig_bytes: _ } | AdmitAuth::HssL2V3 { pubkey_bytes, sig_bytes: _ } => !is_dev_ci_pubkey_wire(pubkey_bytes),
    };
    let Some(expected_stmts) = policy.expected_statements else {
        return deny(AdmitErrorKind::UnboundStatement, "consumer expected_statements missing");
    };
    let mut bound_symbols = Vec::with_capacity(structure.proof_entries.len());
    for entry in &structure.proof_entries {
        let key = (entry.isa_profile.as_str().to_owned(), entry.symbol_name.clone());
        if let Some(spec_map) = policy.expected_symbol_spec_ids {
            let Some(want_spec) = spec_map.get(&key) else { return deny(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` missing spec_id pin", key.1, key.0)); };
            if !ct_root_eq(&entry.spec_id, want_spec) { return deny(AdmitErrorKind::SpecIdMismatch, format!("symbol `{}@{}` spec_id mismatch", key.1, key.0)); }
        }
        let Some(expected_stmt) = expected_stmts.get(&key) else { return deny(AdmitErrorKind::UnboundStatement, format!("symbol `{}@{}` missing expected_statement", key.1, key.0)); };
        let Some(binding) = code_bindings.get(&key) else { return deny(AdmitErrorKind::BindingRequired, format!("symbol `{}@{}` missing GenesisCodeBinding", key.1, key.0)); };
        let (delta_receipt, stmt_b3, decoded) = replay_nld1_with_driver_decoded(policy.base_checkpoint, entry.nld1_slice, &entry.target_root, expected_stmt, policy.limits, policy.fuel)?;
        if delta_receipt.delta_checked_theorems == 0 { return deny(AdmitErrorKind::MissingEmbeddedNld1, "embedded NLD1 proved zero delta theorems"); }
        let (decoded_code_bytes, thm_refs_code, observed_closure) = extract_genesis_code_binding(policy.base_checkpoint, &decoded, &entry.target_root, &binding.code_def_name)?;
        let witness = verify_genesis_delta_code_binding(
            npkg_bytes, entry.rx_slice, &decoded_code_bytes, thm_refs_code,
            &observed_closure, &binding.expected_meaning_closure_blake3, dev_key_rejected,
        ).map_err(map_ouroboros_err)?;
        let replayed = ReplayedSymbolReceipt::new(entry.symbol_name.clone(), entry.isa_profile, entry.target_root.clone(), entry.spec_id, entry.artifact_blake3, entry.nld1_blake3, stmt_b3, delta_receipt);
        bound_symbols.push(GenesisBoundSymbolReceipt::new(replayed, binding.code_def_name.clone(), witness));
    }
    if bound_symbols.is_empty() || bound_symbols.len() != structure.proof_entries.len() {
        return deny(AdmitErrorKind::MissingEmbeddedNld1, "incomplete Genesis code-bound coverage");
    }
    let s = &structure.signing_inputs;
    Ok(GenesisAdmitted::mint(s.spec_id, s.contract_id, s.abi_id, s.artifact_blake3, s.exec_text_blake3, s.proof_table_blake3, auth_verdict, bound_symbols))
}

/// Backwards-compatible alias delegating directly to [`canonical_admit_core`].
pub fn admit_npkg_v3(npkg_bytes: &[u8], auth: &AdmitAuth<'_>, policy: &AdmitPolicy<'_>) -> AdmitDecision { canonical_admit_core(npkg_bytes, auth, policy) }
