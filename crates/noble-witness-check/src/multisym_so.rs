#![forbid(unsafe_code)]
//! Multi-symbol `.so` `ReleaseReceipt` bundle verifier (`--symbol-receipts`).
//!
//! Binds EVERY exported `STT_FUNC` in `.dynsym` (1-to-1 bijection, zero missing, zero extras,
//! zero duplicates) to an LMS-authenticated, pinned Lean 4.35 triple-kernel v2 `ReleaseReceipt`
//! matching that symbol's exact loader-view `PF_X` machine-byte slice BLAKE3.
//!
//! NEVER calls `dlopen`. Static verification authenticates signatures and binds receipts without
//! admitting a proof; live replay is reported separately as diagnostics and never upgrades the
//! package verdict to a consumer-owned proof admission.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::pqc_lms::{
    canonical_receipt_signing_message, encode_hex, verify_lms_signature, LmsPublicKey,
    LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use noble_pcc::release::{
    ReleasePolicy, ReleaseReceipt, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
use serde::{Deserialize, Serialize};

use crate::bound::{CertifiedBoundSpec, CertifiedExecutionBound};

use crate::live_replay_so::{
    replay_symbol_option_b_export, verify_pinned_replay_kernels, PackageSoLiveReplayConfig,
    SymbolReplayTarget, UntrustedSymbolOptionBExport, VerifiedPinnedReplayKernels,
    VerifiedReplayKernelPins,
};
use crate::package_so::{
    build_package_verdict, verify_package_so_base, VerifiedPackageIdentity,
    VerifiedPackageSoWitness, AUTHENTICATED_UNREPLAYED_STATUS,
};
use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError};

pub const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1";
pub const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";
pub const SYMBOL_RECEIPT_BUNDLE_LMS_SIGNING_DOMAIN: &str = "noble-lms-symbol-receipt-bundle/v1";
pub const SYMBOL_RECEIPTS_AUTHENTICATED_STATUS: &str = AUTHENTICATED_UNREPLAYED_STATUS;
pub const OFFLINE_SYMBOL_RECEIPTS_MODE: &str = "offline_lms_symbol_receipts_verified";

/// All 6 fields cryptographically bound by `"noble-lms-symbol-receipt-bundle/v1"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReceiptBundleSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub so_blake3: [u8; 32],
    pub bundle_blake3: [u8; 32],
    pub symbol_count: u64,
}

/// Canonical `"noble-lms-symbol-receipt-bundle/v1"` signing message (ZERO `..` wildcards).
pub fn canonical_symbol_receipt_bundle_signing_message(
    inputs: &SymbolReceiptBundleSigningInputs,
) -> Vec<u8> {
    let SymbolReceiptBundleSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        bundle_blake3,
        symbol_count,
    } = *inputs;
    let mut msg =
        Vec::with_capacity(SYMBOL_RECEIPT_BUNDLE_LMS_SIGNING_DOMAIN.len().saturating_add(174));
    msg.extend_from_slice(SYMBOL_RECEIPT_BUNDLE_LMS_SIGNING_DOMAIN.as_bytes());
    for part in [&spec_id, &contract_id, &abi_id, &so_blake3, &bundle_blake3] {
        msg.push(0u8);
        msg.extend_from_slice(part);
    }
    msg.push(0u8);
    msg.extend_from_slice(&symbol_count.to_le_bytes());
    msg
}

/// Borrowed per-symbol fields hashed into `bundle_blake3` (ZERO `..` wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReceiptDigestInput<'a> {
    pub symbol_name: &'a str,
    pub spec_id: &'a str,
    pub abi_id: &'a str,
    pub artifact_blake3: &'a str,
    pub stmt_blake3: &'a str,
    pub claim_id: &'a str,
    pub independent_kernel_verified: bool,
    pub release_receipt_blake3: &'a str,
    pub lms_receipt_signature_hex: Option<&'a str>,
}

/// Compute canonical `"noble-symbol-receipt-bundle-digest/v1"` BLAKE3 digest over every
/// bundle header field and every per-symbol entry sorted canonically by `symbol_name`.
pub fn compute_symbol_receipt_bundle_blake3(
    schema: &str,
    spec_id: &str,
    contract_id: &str,
    abi_id: &str,
    so_blake3: &str,
    entries: &[SymbolReceiptDigestInput<'_>],
) -> String {
    let mut sorted: Vec<SymbolReceiptDigestInput<'_>> = entries.to_vec();
    sorted.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));

    let mut h = blake3::Hasher::new();
    h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for field in [schema, spec_id, contract_id, abi_id, so_blake3] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&(sorted.len() as u64).to_le_bytes());
    for item in sorted {
        let SymbolReceiptDigestInput {
            symbol_name,
            spec_id: entry_spec_id,
            abi_id: entry_abi_id,
            artifact_blake3,
            stmt_blake3,
            claim_id,
            independent_kernel_verified,
            release_receipt_blake3,
            lms_receipt_signature_hex,
        } = item;
        for field in [
            symbol_name,
            entry_spec_id,
            entry_abi_id,
            artifact_blake3,
            stmt_blake3,
            claim_id,
            release_receipt_blake3,
            lms_receipt_signature_hex.unwrap_or(""),
        ] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&[u8::from(independent_kernel_verified)]);
    }
    h.finalize().to_hex().to_string()
}

/// Untrusted JSON wire entry for one exported `.dynsym` symbol's pinned `ReleaseReceipt`.
/// Strictly `#[serde(deny_unknown_fields)]` with ZERO `#[serde(default)]` attributes;
/// optional `option_b_export_path` / `option_b_export` resolve explicitly during live replay.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSymbolReceiptEntry {
    pub symbol_name: String,
    pub spec_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub stmt_blake3: String,
    pub claim_id: String,
    pub independent_kernel_verified: bool,
    pub release_receipt_blake3: String,
    pub release_receipt: UntrustedReceipt,
    pub lms_receipt_signature_hex: Option<String>,
    pub option_b_export_path: Option<String>,
    pub option_b_export: Option<UntrustedSymbolOptionBExport>,
}

/// Untrusted JSON wire bundle binding every exported `.dynsym` symbol in a multi-symbol `.so`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSymbolReceiptBundle {
    pub schema: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub so_blake3: String,
    pub bundle_blake3: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
    pub symbols: Vec<UntrustedSymbolReceiptEntry>,
}

/// Sealed per-symbol receipt summary (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSymbolReceiptEntry {
    symbol_name: String,
    vaddr: u64,
    size_bytes: usize,
    spec_id: String,
    abi_id: String,
    artifact_blake3: String,
    stmt_blake3: String,
    claim_id: String,
    subject_kind: String,
    receipt_blake3: String,
    con_ron_declarations_checked: usize,
    per_symbol_lms_authenticated: bool,
    live_replayed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    nanoda_declarations_checked: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    leanchecker_paranoid_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replayed_export_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replayed_target_theorem: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proven_execution_bound: Option<CertifiedExecutionBound>,
}

impl VerifiedSymbolReceiptEntry {
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn stmt_blake3(&self) -> &str { &self.stmt_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub const fn size_bytes(&self) -> usize { self.size_bytes }
    pub const fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub const fn per_symbol_lms_authenticated(&self) -> bool { self.per_symbol_lms_authenticated }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn nanoda_declarations_checked(&self) -> Option<usize> { self.nanoda_declarations_checked }
    pub fn certified_bound_blake3(&self) -> Option<&str> { self.certified_bound_blake3.as_deref() }
    pub fn proven_execution_bound(&self) -> Option<&CertifiedExecutionBound> { self.proven_execution_bound.as_ref() }
}

/// Sealed multi-symbol receipt bundle verdict summary (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSymbolReceiptsSummary {
    bundle_schema: String,
    bundle_blake3: String,
    exported_symbol_count: usize,
    receipt_bound_symbol_count: usize,
    replayed_symbol_count: usize,
    all_exported_symbols_bound: bool,
    live_replayed: bool,
    replay_is_diagnostic_only: bool,
    trust_model: &'static str,
    nanoda_stack_size_bytes: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pinned_kernel_sha256s: Option<VerifiedReplayKernelPins>,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
    symbols: Vec<VerifiedSymbolReceiptEntry>,
}

impl VerifiedSymbolReceiptsSummary {
    pub fn bundle_blake3(&self) -> &str { &self.bundle_blake3 }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    /// Symbols with a structurally validated, byte-bound receipt. This is not a proof verdict.
    pub const fn receipt_bound_symbol_count(&self) -> usize { self.receipt_bound_symbol_count }
    /// Symbols whose statement export passed the pinned live replay. Diagnostics only.
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub const fn all_exported_symbols_bound(&self) -> bool { self.all_exported_symbols_bound }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    /// True whenever live replay ran: the replay is a statement check, not proof admission.
    pub const fn replay_is_diagnostic_only(&self) -> bool { self.replay_is_diagnostic_only }
    pub fn pinned_kernel_sha256s(&self) -> Option<&VerifiedReplayKernelPins> { self.pinned_kernel_sha256s.as_ref() }
    pub fn symbols(&self) -> &[VerifiedSymbolReceiptEntry] { &self.symbols }
}

fn verify_symbol_receipt_bundle(
    raw_json: &str,
    envelope_inputs: &VerifiedPackageIdentity,
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
    pubkey: &LmsPublicKey,
    mut live_replay: Option<(&PackageSoLiveReplayConfig, &mut VerifiedPinnedReplayKernels)>,
    symbol_stack_bounds: Option<&BTreeMap<String, u64>>,
) -> Result<VerifiedSymbolReceiptsSummary, WitnessCheckError> {
    let parsed_val = parse_strict_json(
        raw_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_WITNESS_INVALID_JSON",
        "symbol receipts bundle",
    )?;
    let bundle: UntrustedSymbolReceiptBundle = serde_json::from_value(parsed_val).map_err(|e| {
        werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("symbol receipt bundle decoding failed: {e}"))
    })?;
    let UntrustedSymbolReceiptBundle {
        schema,
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        bundle_blake3,
        signature_kind,
        lms_signature_hex,
        symbols,
    } = bundle;

    if schema != SYMBOL_RECEIPT_BUNDLE_SCHEMA {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_SCHEMA",
            format!("unexpected symbol receipt bundle schema `{schema}` (required `{SYMBOL_RECEIPT_BUNDLE_SCHEMA}`)"),
        ));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(werr(
            "E_WITNESS_LMS_SIGNATURE_KIND",
            format!("unexpected bundle signature_kind `{signature_kind}`"),
        ));
    }
    if symbols.is_empty() {
        return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISSING", "symbol receipt bundle has 0 symbol entries"));
    }

    let b_spec = decode_strict_hex_32(&spec_id, "spec_id")?;
    let b_contract = decode_strict_hex_32(&contract_id, "contract_id")?;
    let b_abi = decode_strict_hex_32(&abi_id, "abi_id")?;
    let b_so = decode_strict_hex_32(&so_blake3, "so_blake3")?;
    let b_digest = decode_strict_hex_32(&bundle_blake3, "bundle_blake3")?;

    let VerifiedPackageIdentity {
        spec_id: env_spec,
        contract_id: env_contract,
        abi_id: env_abi,
        so_blake3: env_so,
        static_stack_bound_bytes: _,
        symbol_text_blake3: _,
    } = *envelope_inputs;

    if b_spec != env_spec || b_contract != env_contract || b_abi != env_abi || b_so != env_so {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
            "symbol receipt bundle identity (spec_id/contract_id/abi_id/so_blake3) disagrees with LMS-signed boundary envelope and .so",
        ));
    }

    let digest_inputs: Vec<SymbolReceiptDigestInput<'_>> = symbols
        .iter()
        .map(|s| {
            let UntrustedSymbolReceiptEntry {
                ref symbol_name,
                ref spec_id,
                ref abi_id,
                ref artifact_blake3,
                ref stmt_blake3,
                ref claim_id,
                independent_kernel_verified,
                ref release_receipt_blake3,
                release_receipt: _,
                ref lms_receipt_signature_hex,
                option_b_export_path: _,
                option_b_export: _,
            } = *s;
            SymbolReceiptDigestInput {
                symbol_name,
                spec_id,
                abi_id,
                artifact_blake3,
                stmt_blake3,
                claim_id,
                independent_kernel_verified,
                release_receipt_blake3,
                lms_receipt_signature_hex: lms_receipt_signature_hex.as_deref(),
            }
        })
        .collect();
    let recomputed_bundle_b3 = compute_symbol_receipt_bundle_blake3(
        &schema,
        &spec_id,
        &contract_id,
        &abi_id,
        &so_blake3,
        &digest_inputs,
    );
    if recomputed_bundle_b3 != bundle_blake3 {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_TAMPERED",
            format!("bundle_blake3 `{bundle_blake3}` != recomputed `{recomputed_bundle_b3}`"),
        ));
    }

    let sign_inputs = SymbolReceiptBundleSigningInputs {
        spec_id: b_spec,
        contract_id: b_contract,
        abi_id: b_abi,
        so_blake3: b_so,
        bundle_blake3: b_digest,
        symbol_count: u64::try_from(symbols.len())
            .map_err(|_| werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", "symbol_count overflow"))?,
    };
    let sig = LmsSignature::from_hex(&lms_signature_hex).map_err(|e| werr(e.code, e.message))?;
    let verified_sig = verify_lms_signature(
        pubkey,
        &sig,
        &canonical_symbol_receipt_bundle_signing_message(&sign_inputs),
    )
    .map_err(|e| werr(e.code, e.message))?;

    let policy = ReleasePolicy::pinned_435();
    let mut seen_symbols: BTreeSet<String> = BTreeSet::new();
    let mut verified_entries: Vec<VerifiedSymbolReceiptEntry> = Vec::with_capacity(symbols.len());

    for entry in symbols {
        let UntrustedSymbolReceiptEntry {
            symbol_name,
            spec_id: sym_spec_id,
            abi_id: sym_abi_id,
            artifact_blake3,
            stmt_blake3,
            claim_id,
            independent_kernel_verified,
            release_receipt_blake3,
            release_receipt,
            lms_receipt_signature_hex,
            option_b_export_path,
            option_b_export,
        } = entry;

        if symbol_name.trim().is_empty() {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", "empty symbol_name in receipt bundle"));
        }
        if !seen_symbols.insert(symbol_name.clone()) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE",
                format!("duplicate symbol receipt for `{symbol_name}`"),
            ));
        }
        let Some(&(actual_slice_b3, slice_len, sym_vaddr)) = exported_symbols.get(&symbol_name) else {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_EXTRA",
                format!("symbol receipt `{symbol_name}` does not match any exported STT_FUNC in .dynsym"),
            ));
        };
        if !independent_kernel_verified {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED",
                format!("symbol `{symbol_name}` declares independent_kernel_verified=false"),
            ));
        }

        let sym_spec_b3 = decode_strict_hex_32(&sym_spec_id, "symbol.spec_id")?;
        let sym_abi_b3 = decode_strict_hex_32(&sym_abi_id, "symbol.abi_id")?;
        if sym_abi_b3 != env_abi {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!("symbol `{symbol_name}` abi_id `{sym_abi_id}` != envelope abi_id `{abi_id}`"),
            ));
        }
        let sym_stmt_b3 = decode_strict_hex_32(&stmt_blake3, "symbol.stmt_blake3")?;
        let entry_art_b3 = decode_strict_hex_32(&artifact_blake3, "symbol.artifact_blake3")?;
        let claim_b3 = decode_strict_hex_32(&claim_id, "symbol.claim_id")?;
        let rcpt_b3 = decode_strict_hex_32(&release_receipt_blake3, "symbol.release_receipt_blake3")?;
        let rcpt_export_b3 = decode_strict_hex_32(&release_receipt.export_blake3, "release_receipt.export_blake3")?;

        if entry_art_b3 != actual_slice_b3 {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!(
                    "symbol `{symbol_name}` PF_X slice BLAKE3 `{}` != receipt entry `{artifact_blake3}`",
                    encode_hex(&actual_slice_b3)
                ),
            ));
        }
        for ax in &release_receipt.axioms {
            if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
                return Err(werr(
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    format!("symbol `{symbol_name}` receipt declares unpermitted axiom `{ax}`"),
                ));
            }
        }
        let validated = release_receipt
            .revalidate_against(&policy, actual_slice_b3, claim_b3)
            .map_err(WitnessCheckError::from_denial)?;
        if validated.receipt_blake3() != release_receipt_blake3 {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!(
                    "symbol `{symbol_name}` validated receipt_blake3 `{}` != entry `{release_receipt_blake3}`",
                    validated.receipt_blake3()
                ),
            ));
        }

        let per_symbol_lms_authenticated = match lms_receipt_signature_hex {
            Some(ref sig_hex) => {
                let sym_sig = LmsSignature::from_hex(sig_hex).map_err(|e| werr(e.code, e.message))?;
                let sym_msg = canonical_receipt_signing_message(&rcpt_b3, &actual_slice_b3, &claim_b3);
                let _ = verify_lms_signature(pubkey, &sym_sig, &sym_msg)
                    .map_err(|e| werr(e.code, e.message))?;
                true
            }
            None => false,
        };

        let replay_verdict = match live_replay.as_mut() {
            Some((cfg, kernels)) => Some(replay_symbol_option_b_export(
                &SymbolReplayTarget {
                    symbol_name: &symbol_name,
                    spec_id: sym_spec_b3,
                    contract_id: b_contract,
                    abi_id: sym_abi_b3,
                    actual_slice_b3,
                    actual_slice_len: slice_len,
                    expected_stmt_b3: sym_stmt_b3,
                    expected_export_b3: rcpt_export_b3,
                },
                option_b_export.as_ref(),
                option_b_export_path.as_deref(),
                cfg.symbol_exports_dir.as_deref(),
                kernels,
                cfg.timeout_ms,
            )?),
            None => None,
        };

        let (con_ron_decls, sym_live_replayed, nan_decls, par_ok, rep_exp_b3, rep_thm) =
            match replay_verdict {
                Some(v) => (
                    v.con_ron_declarations_checked,
                    true,
                    Some(v.nanoda_declarations_checked),
                    Some(v.leanchecker_paranoid_passed),
                    Some(v.export_blake3),
                    Some(v.target_theorem),
                ),
                None => (validated.con_ron_declarations_checked(), false, None, None, None, None),
            };

        let sym_proven_bound = if sym_live_replayed && validated.certified_bound_blake3().is_some() {
            let stack_bound_opt = symbol_stack_bounds
                .and_then(|m| m.get(&symbol_name).copied())
                .or_else(|| (exported_symbols.len() == 1).then_some(envelope_inputs.static_stack_bound_bytes));
            match (stack_bound_opt, rep_thm.as_deref()) {
                (Some(sb), Some(thm)) => Some(CertifiedExecutionBound::from_revalidated_store_world_stack(
                    &validated, sb, thm,
                )?),
                _ => None,
            }
        } else {
            None
        };

        verified_entries.push(VerifiedSymbolReceiptEntry {
            symbol_name,
            vaddr: sym_vaddr,
            size_bytes: slice_len,
            spec_id: sym_spec_id,
            abi_id: sym_abi_id,
            artifact_blake3,
            stmt_blake3,
            claim_id,
            subject_kind: validated.subject_kind().to_string(),
            receipt_blake3: validated.receipt_blake3().to_string(),
            con_ron_declarations_checked: con_ron_decls,
            per_symbol_lms_authenticated,
            live_replayed: sym_live_replayed,
            nanoda_declarations_checked: nan_decls,
            leanchecker_paranoid_passed: par_ok,
            replayed_export_blake3: rep_exp_b3,
            replayed_target_theorem: rep_thm,
            certified_bound_blake3: validated.certified_bound_blake3().map(ToOwned::to_owned),
            proven_execution_bound: sym_proven_bound,
        });
    }

    for exported_name in exported_symbols.keys() {
        if !seen_symbols.contains(exported_name) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISSING",
                format!("exported .dynsym STT_FUNC `{exported_name}` has no matching receipt in symbol receipts bundle"),
            ));
        }
    }

    verified_entries.sort_by_key(|a| a.vaddr);
    let all_live_replayed = live_replay.is_some()
        && !verified_entries.is_empty()
        && verified_entries.iter().all(|e| e.live_replayed);
    let replayed_symbol_count = verified_entries.iter().filter(|e| e.live_replayed).count();
    let pinned_kernel_sha256s = live_replay.as_ref().map(|(_, k)| k.pins());

    Ok(VerifiedSymbolReceiptsSummary {
        bundle_schema: schema,
        bundle_blake3,
        exported_symbol_count: exported_symbols.len(),
        receipt_bound_symbol_count: verified_entries.len(),
        replayed_symbol_count,
        all_exported_symbols_bound: true,
        live_replayed: all_live_replayed,
        replay_is_diagnostic_only: live_replay.is_some(),
        trust_model: RELEASE_TRUST_MODEL,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        pinned_kernel_sha256s,
        lms_leaf_index_q: verified_sig.leaf_index_q(),
        lms_pubkey_blake3: verified_sig.pubkey_blake3().to_string(),
        symbols: verified_entries,
    })
}

/// Static zero-`unsafe` verification of a single- or multi-symbol `.so` with optional
/// LMS-authenticated per-symbol `ReleaseReceipt` bundle (`--symbol-receipts`) and optional
/// live Option B independent-kernel replay (`--require-replayed`).
pub fn verify_package_so_with_live_replay(
    so_bytes: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    symbol_override: Option<&str>,
    symbol_receipts_json: Option<&str>,
    live_replay: Option<&PackageSoLiveReplayConfig>,
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    verify_package_so_with_live_replay_and_bounds(
        so_bytes,
        manifest_json,
        pubkey,
        PackageSoBoundsOptions {
            symbol_override,
            symbol_receipts_json,
            live_replay,
            symbol_stack_bounds: None,
            certified_bound: None,
        },
    )
}

/// Static/live `.so` verification binding a caller-supplied live consumer-generated
/// [`ReleaseReceipt`] + [`CertifiedBoundSpec`] (fails closed on missing or mismatched
/// `certified_bound_blake3` commitment — never swallows bound errors).
pub fn verify_package_so_with_certified_bound(
    so_bytes: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    symbol_override: Option<&str>,
    symbol_receipts_json: Option<&str>,
    live_replay: Option<&PackageSoLiveReplayConfig>,
    certified: (&ReleaseReceipt, CertifiedBoundSpec),
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    verify_package_so_with_live_replay_and_bounds(
        so_bytes,
        manifest_json,
        pubkey,
        PackageSoBoundsOptions {
            symbol_override,
            symbol_receipts_json,
            live_replay,
            symbol_stack_bounds: None,
            certified_bound: Some(certified),
        },
    )
}

pub(crate) struct PackageSoBoundsOptions<'a> {
    pub(crate) symbol_override: Option<&'a str>,
    pub(crate) symbol_receipts_json: Option<&'a str>,
    pub(crate) live_replay: Option<&'a PackageSoLiveReplayConfig>,
    pub(crate) symbol_stack_bounds: Option<&'a BTreeMap<String, u64>>,
    pub(crate) certified_bound: Option<(&'a ReleaseReceipt, CertifiedBoundSpec)>,
}

pub(crate) fn verify_package_so_with_live_replay_and_bounds(
    so_bytes: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    options: PackageSoBoundsOptions<'_>,
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let PackageSoBoundsOptions {
        symbol_override,
        symbol_receipts_json,
        live_replay,
        symbol_stack_bounds,
        certified_bound,
    } = options;
    let mut verified_kernels = match live_replay {
        Some(cfg) => {
            if symbol_receipts_json.is_none() {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_REQUIRED",
                    "--require-replayed requires --symbol-receipts <BUNDLE> and per-symbol Option B NDJSON exports",
                ));
            }
            Some((cfg, verify_pinned_replay_kernels(cfg)?))
        }
        None => None,
    };
    let (schema_str, inputs, audited, leaf_q, pubkey_b3) =
        verify_package_so_base(so_bytes, manifest_json, pubkey, symbol_override)?;
    let summary = match symbol_receipts_json {
        Some(raw_receipts) => Some(verify_symbol_receipt_bundle(
            raw_receipts,
            &inputs,
            &audited.exported_symbols,
            pubkey,
            verified_kernels.as_mut().map(|(c, k)| (*c, k)),
            symbol_stack_bounds,
        )?),
        None => None,
    };
    if live_replay.is_some() && !summary.as_ref().is_some_and(VerifiedSymbolReceiptsSummary::live_replayed) {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_REQUIRED",
            "live replay requested but not every exported symbol was replayed",
        ));
    }
    let verdict = build_package_verdict(
        schema_str, &inputs, audited, leaf_q, pubkey_b3, summary, certified_bound,
    )?;
    if verdict.admitted() || verdict.verified() {
        return Err(werr(
            "E_WITNESS_VERDICT_ESCALATION",
            "package verification cannot admit a consumer-owned proof obligation",
        ));
    }
    Ok(verdict)
}

/// Explicit policy selecting whether [`verify_package_so_with_receipts`] requires live replay
/// or permits offline structural receipt validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayRequirement {
    RequireLiveReplayed,
    AllowOfflineStructural,
}

/// Backward-compatible entrypoint: offline `--symbol-receipts` verification, failing closed
/// with `E_WITNESS_LIVE_REPLAY_REQUIRED` when [`ReplayRequirement::RequireLiveReplayed`] is
/// selected without export config.
pub fn verify_package_so_with_receipts(
    so_bytes: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    symbol_override: Option<&str>,
    symbol_receipts_json: Option<&str>,
    replay_requirement: ReplayRequirement,
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    match replay_requirement {
        ReplayRequirement::RequireLiveReplayed => {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_REQUIRED",
                "verify-package-so --require-replayed requires per-symbol Option B exports via verify_package_so_with_live_replay or --symbol-exports-dir",
            ));
        }
        ReplayRequirement::AllowOfflineStructural => {}
    }
    verify_package_so_with_live_replay(
        so_bytes,
        manifest_json,
        pubkey,
        symbol_override,
        symbol_receipts_json,
        None,
    )
}
