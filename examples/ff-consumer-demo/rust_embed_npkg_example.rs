//! Rust `noble-embed` Consumer Example for First-Class Admitted `.npkg` v3 Loading & RX Sealing.
//!
//! Shows the clean 5-line admitted `.npkg` v3 path backed by `noble-embed::npkg_v3`:
//!   1. Construct `NpkgV3Auth` (production SP 800-208 LMS/HSS signature or exact byte pins).
//!   2. Construct `NpkgV3AdmissionPolicy` (base checkpoint + consumer-owned `expected_statements`
//!      + per-symbol `DeltaCodeBinding`s + `KernelCheckLimits`).
//!   3. Call `verify_npkg_v3_embed_admitted(&npkg_bytes, &auth, &policy)` -> `(binding, admitted)`.
//!   4. Seal ONLY host-ISA machine code into W^X RX pages via `seal_admitted_npkg_v3_rx(&mut mem, &admitted)`
//!      (or in one call via `verify_npkg_v3_and_seal_rx(&mut mem, &npkg_bytes, &auth, &policy)`).
//!
//! Every `.npkg` v3 admission unconditionally replays 100% of embedded `NLD1` CIC proofs in
//! `#![no_std]` `NoStdLeanKernel`, rejects legacy v1/v2 containers, rejects `DEV_CI_LMS_PUBKEY_BLAKE3`,
//! and enforces compile-time `NpkgV3Admitted` + linear `SealPermit` before any executable mapping.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use noble_embed::npkg_v3::{
    seal_admitted_npkg_v3_rx, verify_npkg_v3_and_seal_rx, verify_npkg_v3_embed_admitted,
    VerifiedNpkgV3EmbedBinding,
};
use noble_embed::{
    load_verified_npkg, load_verified_npkg_for_current_host, parse_pinned_spec_manifest_for_embed,
    EmbedAuthPolicy, EmbedError, HostIsaCaps, PinnedSymbolCode, VerifiedNpkgBinding,
};
use noble_pcc::pqc_lms::LmsPublicKey as PccLmsPublicKey;
use noble_verify_core::npkg_v3_core::{
    NpkgV3AdmissionPolicy, NpkgV3Auth, ReleaseKeyCustodyProfile,
};
use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::{
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits, OptionBNoStdExprAst,
};

/// Clean 5-line first-class admitted `.npkg` v3 load + OS-W^X RX seal using production SP 800-208
/// LMS custody, consumer-owned expected theorem statements, and exact code-byte bindings.
pub fn open_admitted_npkg_v3_lms<M: ExecMemoryPort>(
    mem: &mut M,
    npkg_bytes: &[u8],
    checkpoint: &BaseEnvCheckpoint,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: &BTreeMap<(String, String), DeltaCodeBinding>,
    pubkey: &LmsPublicKey,
    signature: &LmsSignature,
) -> Result<(VerifiedNpkgV3EmbedBinding, SealedExecRegion), EmbedError> {
    let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey,
        signature,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements,
        symbol_bindings,
        limits: KernelCheckLimits::default_nostd(),
    };
    verify_npkg_v3_and_seal_rx(mem, npkg_bytes, &auth, &policy)
}

/// Two-step admitted `.npkg` v3 workflow returning the `VerifiedNpkgV3EmbedBinding` first so the
/// caller can inspect `spec_id`, `symbol_names`, and `admitted() == true` before sealing RX.
pub fn admit_then_seal_npkg_v3_from_path<M: ExecMemoryPort>(
    mem: &mut M,
    npkg_path: &Path,
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, SealedExecRegion), EmbedError> {
    let npkg_bytes = fs::read(npkg_path).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_IO",
            format!("failed reading {}: {e}", npkg_path.display()),
        )
    })?;
    let (binding, admitted) = verify_npkg_v3_embed_admitted(&npkg_bytes, auth, policy)?;
    debug_assert!(binding.admitted());
    let sealed = seal_admitted_npkg_v3_rx(mem, &admitted)?;
    Ok((binding, sealed))
}

/// Legacy UNADMITTED container-only keyless pin inspection (`admitted() == false`, no proof replay).
pub fn load_unadmitted_npkg_keyless(
    npkg_path: &Path,
    expected_spec_id: [u8; 32],
    expected_symbols: BTreeMap<String, PinnedSymbolCode>,
) -> Result<VerifiedNpkgBinding, EmbedError> {
    let npkg_bytes = fs::read(npkg_path).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_IO",
            format!("failed reading {}: {e}", npkg_path.display()),
        )
    })?;
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id,
        expected_symbols,
    };
    let binding = load_verified_npkg_for_current_host(&npkg_bytes, &auth)?;
    debug_assert_eq!(binding.unverified_text_bytes(), 0);
    Ok(binding)
}

/// Legacy UNADMITTED container-only pin-file inspection (`admitted() == false`, no proof replay).
pub fn load_unadmitted_npkg_keyless_from_pin_file(
    npkg_path: &Path,
    pins_path: &Path,
    expected_spec_id: [u8; 32],
) -> Result<VerifiedNpkgBinding, EmbedError> {
    let pins_json = fs::read_to_string(pins_path).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_IO",
            format!("failed reading {}: {e}", pins_path.display()),
        )
    })?;
    let npkg_bytes = fs::read(npkg_path).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_IO",
            format!("failed reading {}: {e}", npkg_path.display()),
        )
    })?;
    let auth = parse_pinned_spec_manifest_for_embed(&pins_json, expected_spec_id)?;
    let binding = load_verified_npkg_for_current_host(&npkg_bytes, &auth)?;
    debug_assert_eq!(binding.unverified_text_bytes(), 0);
    Ok(binding)
}

/// Legacy UNADMITTED container-only LMS inspection (`admitted() == false`, no proof replay).
pub fn load_unadmitted_npkg_lms(
    npkg_path: &Path,
    pinned_lms_pubkey_hex: &str,
    host_caps: HostIsaCaps,
) -> Result<VerifiedNpkgBinding, EmbedError> {
    let npkg_bytes = fs::read(npkg_path).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_IO",
            format!("failed reading {}: {e}", npkg_path.display()),
        )
    })?;
    let pubkey = PccLmsPublicKey::from_hex(pinned_lms_pubkey_hex).map_err(|e| {
        EmbedError::new(
            "E_CONSUMER_INVALID_PUBKEY",
            format!("invalid SP 800-208 LMS pubkey: {e}"),
        )
    })?;
    let binding = load_verified_npkg(
        &npkg_bytes,
        &EmbedAuthPolicy::PinnedLmsPublicKey(pubkey),
        host_caps,
    )?;
    debug_assert_eq!(binding.unverified_text_bytes(), 0);
    Ok(binding)
}
