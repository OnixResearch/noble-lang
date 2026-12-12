//! Rust `noble-embed` Consumer Example for Native `.npkg` Admission (Single-ISA v1 & Multi-ISA Fat).
//!
//! Demonstrates BOTH zero-key exact-code pinning (`EmbedAuthPolicy::KeylessPinnedSpec`: per-symbol
//! BLAKE3 of the executable bytes plus slice-relative `exec_offset`)
//! AND post-quantum SP 800-208 LMS (`LMS_SHAKE_M32_H5` / `H10`, `EmbedAuthPolicy::PinnedLmsPublicKey`)
//! with deterministic host-ISA slice dispatch (`HostIsaCaps::detect_current_host()`).
//!
//! Admission here means `AUTHENTICATED_BYTES`: the exact payload and selected symbol spans are
//! authenticated. It is not a proof claim; the binding reports `admitted() == false` and
//! `verified() == false`, and no consumer-owned StoreWorld obligation is discharged.
//!
//! Usage (from a workspace consumer binary depending on `noble-embed` and `noble-pcc`):
//!   - Keyless mode (zero keys, zero ceremony), from the bundle's
//!     `noble-pinned-spec-manifest/v2` pins (the file `noble-witness-check` also reads):
//!       `noble_embed::parse_pinned_spec_manifest_for_embed(&pins_json, expected_spec_id)`
//!       `noble_embed::load_verified_npkg_for_current_host(&npkg_bytes, &policy)`
//!   - Post-quantum SP 800-208 LMS mode:
//!       `let pk = noble_pcc::pqc_lms::LmsPublicKey::from_hex(PINNED_LMS_PUBKEY_HEX)?;`
//!       `noble_embed::load_verified_npkg(&npkg_bytes, &EmbedAuthPolicy::PinnedLmsPublicKey(pk), HostIsaCaps::detect_current_host())`

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use noble_embed::{
    load_verified_npkg, load_verified_npkg_for_current_host, parse_pinned_spec_manifest_for_embed,
    EmbedAuthPolicy, EmbedError, HostIsaCaps, PinnedSymbolCode, VerifiedNpkgBinding,
};
use noble_pcc::pqc_lms::LmsPublicKey;

/// Keyless `.npkg` admission with zero keys and zero signing ceremony: pins the canonical
/// `spec_id` and, per exported symbol, the BLAKE3 of its exact executable bytes and its offset
/// from the start of the selected ISA slice. Without the offsets, the same symbol bytes could be
/// re-laid-out so relative calls between kernels land mid-function.
pub fn admit_npkg_keyless(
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

/// Keyless admission from a `noble-pinned-spec-manifest/v2` pin file (e.g. the bundle's
/// `pins/spec-pins.json`). v1 pin files, which carry no offsets, are rejected.
pub fn admit_npkg_keyless_from_pin_file(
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

/// Post-quantum SP 800-208 LMS (`LMS_SHAKE_M32_H5` / `H10`) `.npkg` admission with
/// explicit host-ISA capability dispatch (`x86_64-avx512vl` > `x86_64-avx2` > `x86_64-baseline`,
/// `aarch64-neon`, or `wasm32`). Fails closed with `E_NPKG_NO_COMPATIBLE_ISA` on unsupported CPUs.
pub fn admit_npkg_lms(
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
    let pubkey = LmsPublicKey::from_hex(pinned_lms_pubkey_hex).map_err(|e| {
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
