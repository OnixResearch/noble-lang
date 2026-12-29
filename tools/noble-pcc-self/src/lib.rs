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

use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::{format, vec::Vec};

use noble_pcc_elf_core::ouroboros_binding_core::verify_genesis_delta_code_binding;
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;
use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::pcc_self_check_v3_container_magic;

use crate::auth::{is_dev_ci_pubkey_wire, verify_v3_auth};
use crate::nld1_cic::{extract_genesis_code_binding, replay_nld1_with_driver_decoded, DecodedNld1};
use crate::npkg_v3::{verify_npkg_v3_structure, ParsedProofEntry, VerifiedV3Structure};
use crate::types::{
    deny, AdmitAuth, AdmitDecision, AdmitError, AdmitErrorKind, AdmitPolicy, GenesisAdmitted,
    GenesisBoundSymbolReceipt, GenesisCodeBinding, MinimalAuthVerdict, ReplayedSymbolReceipt,
    UnboundRejection, E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_UNBOUND_STATEMENT,
};

pub fn canonical_verify_v3_envelope<'a>(
    npkg_bytes: &'a [u8],
    auth: &AdmitAuth<'_>,
) -> Result<(VerifiedV3Structure<'a>, MinimalAuthVerdict), AdmitError> {
    let structure = verify_npkg_v3_structure(npkg_bytes)?;
    let auth_verdict = verify_v3_auth(&structure.signing_inputs, auth)?;
    Ok((structure, auth_verdict))
}

fn replay_all_symbols<'a>(
    entries: &'a [ParsedProofEntry<'a>],
    policy: &AdmitPolicy<'_>,
) -> Result<
    Vec<(
        (String, String),
        &'a ParsedProofEntry<'a>,
        ReplayedSymbolReceipt,
        DecodedNld1,
    )>,
    AdmitError,
> {
    let Some(expected_stmts) = policy.expected_statements else {
        return deny(
            AdmitErrorKind::UnboundStatement,
            "consumer expected_statements missing",
        );
    };
    if entries.len() != expected_stmts.len() {
        return deny(
            AdmitErrorKind::UnboundStatement,
            "symbol cardinality mismatch with expected_statements",
        );
    }
    if let Some(spec_map) = policy.expected_symbol_spec_ids {
        if entries.len() != spec_map.len() {
            return deny(
                AdmitErrorKind::SpecIdMismatch,
                "symbol cardinality mismatch with expected_symbol_spec_ids",
            );
        }
    }
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        let key = (
            entry.isa_profile.as_str().to_owned(),
            entry.symbol_name.clone(),
        );
        if let Some(spec_map) = policy.expected_symbol_spec_ids {
            let Some(want) = spec_map.get(&key) else {
                return deny(
                    AdmitErrorKind::SpecIdMismatch,
                    format!("`{}@{}` missing pin", key.1, key.0),
                );
            };
            if !ct_root_eq(&entry.spec_id, want) {
                return deny(
                    AdmitErrorKind::SpecIdMismatch,
                    format!("`{}@{}` spec mismatch", key.1, key.0),
                );
            }
        }
        let Some(expected_stmt) = expected_stmts.get(&key) else {
            return deny(
                AdmitErrorKind::UnboundStatement,
                format!("`{}@{}` missing expected_statement", key.1, key.0),
            );
        };
        let (delta_receipt, stmt_b3, decoded) = replay_nld1_with_driver_decoded(
            policy.base_checkpoint,
            entry.nld1_slice,
            &entry.target_root,
            expected_stmt,
            policy.limits,
            policy.fuel,
        )?;
        if delta_receipt.delta_checked_theorems == 0 {
            return deny(
                AdmitErrorKind::MissingEmbeddedNld1,
                "embedded NLD1 proved zero theorems",
            );
        }
        let replayed = ReplayedSymbolReceipt::new(
            entry.symbol_name.clone(),
            entry.isa_profile,
            entry.target_root.clone(),
            entry.spec_id,
            entry.artifact_blake3,
            entry.nld1_blake3,
            stmt_b3,
            delta_receipt,
        );
        out.push((key, entry, replayed, decoded));
    }
    if out.is_empty() || out.len() != entries.len() {
        return deny(
            AdmitErrorKind::MissingEmbeddedNld1,
            "incomplete symbol replay coverage",
        );
    }
    Ok(out)
}

/// Canonical statement-only replay entry point; ALWAYS returns
/// `UnboundRejected(E_NPKG_V3_BINDING_REQUIRED)` after replay because code bindings are not
/// supplied. Use [`canonical_admit_code_bound_genesis`] for admission.
pub fn canonical_admit_core(
    npkg_bytes: &[u8],
    auth: &AdmitAuth<'_>,
    policy: &AdmitPolicy<'_>,
) -> AdmitDecision {
    let (structure, _auth_verdict) = match canonical_verify_v3_envelope(npkg_bytes, auth) {
        Ok(pair) => pair,
        Err(e) => return AdmitDecision::Denied(e),
    };
    match replay_all_symbols(&structure.proof_entries, policy) {
        Ok(replayed) => AdmitDecision::UnboundRejected(UnboundRejection {
            code: E_NPKG_V3_BINDING_REQUIRED,
            reason: format!(
                "{} theorem(s) replayed; code binding requires canonical_admit_code_bound_genesis",
                replayed.len()
            ),
            is_independent_kernel_verified: false,
        }),
        Err(e) if e.kind == AdmitErrorKind::UnboundStatement => {
            AdmitDecision::UnboundRejected(UnboundRejection {
                code: E_NPKG_V3_UNBOUND_STATEMENT,
                reason: e.message,
                is_independent_kernel_verified: false,
            })
        }
        Err(e) => AdmitDecision::Denied(e),
    }
}

/// Real Verus-backed `#![no_std]` Genesis `.npkg` v3 code-bound admitter.
pub fn canonical_admit_code_bound_genesis(
    npkg_bytes: &[u8],
    auth: &AdmitAuth<'_>,
    policy: &AdmitPolicy<'_>,
    code_bindings: &BTreeMap<(String, String), GenesisCodeBinding>,
) -> Result<GenesisAdmitted, AdmitError> {
    pcc_self_check_v3_container_magic(npkg_bytes)
        .map_err(|k| AdmitError::new(k, format!("container magic: {}", k.code())))?;
    let (structure, auth_verdict) = canonical_verify_v3_envelope(npkg_bytes, auth)?;
    let dev_key_rejected = match *auth {
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => true,
        AdmitAuth::LmsV3 {
            pubkey_bytes,
            sig_bytes: _,
        }
        | AdmitAuth::HssL2V3 {
            pubkey_bytes,
            sig_bytes: _,
        } => !is_dev_ci_pubkey_wire(pubkey_bytes),
    };
    let replayed_all = replay_all_symbols(&structure.proof_entries, policy)?;
    if replayed_all.len() != code_bindings.len() {
        return deny(
            AdmitErrorKind::BindingRequired,
            "symbol cardinality mismatch with code_bindings",
        );
    }
    let mut bound_symbols = Vec::with_capacity(replayed_all.len());
    for (key, entry, replayed, decoded) in replayed_all {
        let Some(binding) = code_bindings.get(&key) else {
            return deny(
                AdmitErrorKind::BindingRequired,
                format!("`{}@{}` missing binding", key.1, key.0),
            );
        };
        let (decoded_code_bytes, thm_refs_code, observed_closure) = extract_genesis_code_binding(
            policy.base_checkpoint,
            &decoded,
            &entry.target_root,
            &binding.code_def_name,
        )?;
        let witness = verify_genesis_delta_code_binding(
            npkg_bytes,
            entry.rx_slice,
            &decoded_code_bytes,
            thm_refs_code,
            &observed_closure,
            &binding.expected_meaning_closure_blake3,
            dev_key_rejected,
        )
        .map_err(|e| AdmitError::new(AdmitErrorKind::from_ouroboros(e), format!("{e:?}")))?;
        bound_symbols.push(GenesisBoundSymbolReceipt::new(
            replayed,
            binding.code_def_name.clone(),
            witness,
        ));
    }
    let s = &structure.signing_inputs;
    Ok(GenesisAdmitted::mint(
        s.spec_id,
        s.contract_id,
        s.abi_id,
        s.artifact_blake3,
        s.exec_text_blake3,
        s.proof_table_blake3,
        auth_verdict,
        bound_symbols,
    ))
}
