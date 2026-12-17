#![forbid(unsafe_code)]
//! Standalone `.npkg` v3 Unconditional Embedded `NLD1` Replay & Default `spec_verified`
//! Release Admission Gate (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
//!
//! Enforces:
//! 1. Unconditional `#![no_std]` `NoStdLeanKernel` CIC replay of every embedded `NLD1` proof
//!    delta in `.npkg` v3 containers (even a validly signed compromised-key forgery fails closed!).
//! 2. Default `spec_verified` admission in `--release` mode (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`),
//!    gating unreplayed authentication behind explicit `--allow-unreplayed-auth-only` (`admitted: false`).
//! 3. Production dev-key firewall rejecting `DEV_CI_LMS_PUBKEY_BLAKE3` (`E_RELEASE_DEV_KEY_FORBIDDEN`).
//! 4. Production retirement of legacy unreplayed v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).

use std::collections::BTreeMap;
use std::fs;
use std::io::Read as _;
use std::path::Path;

use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey as PccLmsPublicKey};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, DeltaVerifyPolicy,
    KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NPKG_MAX_FILE_BYTES};
use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, is_dev_ci_lms_pubkey_bytes, reject_legacy_v1_v2_container,
    verify_npkg_v3_and_replay_nld1, NpkgV3Auth, NpkgV3Error, NpkgV3ReplayPolicy,
    NpkgV3SpecVerifiedView, ReleaseAdmissionMode, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, DEV_CI_LMS_PUBKEY_BLAKE3_HEX, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_REPLAY_FAILED, E_RELEASE_DEV_KEY_FORBIDDEN,
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::{HssPublicKey, HssSignature, LmsPublicKey, LmsSignature};
use noble_verify_core::MAX_DELTA_WIRE_BYTES;
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use serde::Serialize;

use crate::npkg::{
    mint_v3_spec_verified_witness, verify_npkg_bytes_with_policy_for_isa, NpkgAuthPolicy,
    NpkgReplayPolicy, NpkgVerifyPolicyRequest, VerifiedNpkgSymbol, VerifiedNpkgWitness,
    NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC, NPKG_AUTH_MODE_LMS_PUBKEY,
    NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
};
use crate::{werr, WitnessCheckError};

pub const NPKG_V3_WITNESS_SCHEMA: &str = "noble-witness-check-npkg-v3/v1";
pub const NPKG_SPEC_VERIFIED_STATUS: &str = "spec_verified";
pub const MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

/// Sealed per-symbol `spec_verified` replay summary inside [`VerifiedNpkgV3Witness`]
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3SymbolProof {
    symbol_name: String,
    isa_profile: String,
    target_root: String,
    spec_id: String,
    artifact_blake3: String,
    nld1_blake3: String,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    axioms_used: Vec<String>,
    steps_used: u64,
}

impl VerifiedNpkgV3SymbolProof {
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub fn isa_profile(&self) -> &str { &self.isa_profile }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn nld1_blake3(&self) -> &str { &self.nld1_blake3 }
    pub const fn delta_checked_decls(&self) -> usize { self.delta_checked_decls }
    pub const fn delta_checked_theorems(&self) -> usize { self.delta_checked_theorems }
    pub fn axioms_used(&self) -> &[String] { &self.axioms_used }
    pub const fn steps_used(&self) -> u64 { self.steps_used }
}

/// Sealed `.npkg` v3 `spec_verified` admission verdict minted SOLELY by
/// [`verify_npkg_v3_with_nostd_replay`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3Witness {
    schema: &'static str,
    status: &'static str,
    admitted: bool,
    verified: bool,
    spec_verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    npkg_blake3: String,
    header_blake3: String,
    proof_table_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    exported_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    base_closure_blake3: String,
    symbol_proofs: Vec<VerifiedNpkgV3SymbolProof>,
}

impl VerifiedNpkgV3Witness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn spec_verified(&self) -> bool { self.spec_verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub fn npkg_blake3(&self) -> &str { &self.npkg_blake3 }
    pub fn header_blake3(&self) -> &str { &self.header_blake3 }
    pub fn proof_table_blake3(&self) -> &str { &self.proof_table_blake3 }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn exec_text_blake3(&self) -> &str { &self.exec_text_blake3 }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub const fn verified_symbol_count(&self) -> usize { self.verified_symbol_count }
    pub fn base_closure_blake3(&self) -> &str { &self.base_closure_blake3 }
    pub fn symbol_proofs(&self) -> &[VerifiedNpkgV3SymbolProof] { &self.symbol_proofs }
}

/// Closed release verification options parsed from CLI flags.
#[derive(Clone, Debug)]
pub struct NpkgReleaseCliOptions {
    pub release_mode: bool,
    pub strict_v3: bool,
    pub allow_unreplayed_auth_only: bool,
    pub base_ndjson_path: Option<String>,
    pub nld1_dir_path: Option<String>,
}

pub fn map_v3_err(err: NpkgV3Error) -> WitnessCheckError {
    werr(err.code, err.message)
}

/// Returns `true` when `npkg_bytes` begins with `.npkg` v3 magic (`NPKG\x03\x00\x00\x00`).
pub fn is_npkg_v3_bytes(npkg_bytes: &[u8]) -> bool {
    npkg_bytes.len() >= 8 && npkg_bytes[0..8] == NPKG_MAGIC_V3
}

/// Rejects the compiled-in CI dev LMS public key (`DEV_CI_LMS_PUBKEY_BLAKE3`) in release profiles.
pub fn check_pcc_lms_key_for_release(
    pubkey: &PccLmsPublicKey,
    custody: ReleaseKeyCustodyProfile,
) -> Result<(), WitnessCheckError> {
    match custody {
        ReleaseKeyCustodyProfile::ProductionRelease => {
            if is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes()) {
                return Err(werr(
                    E_RELEASE_DEV_KEY_FORBIDDEN,
                    format!(
                        "CI dev LMS public key (blake3={DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in --release mode; supply an air-gapped SP 800-208 H10xH10 root key or keyless noble-pinned-spec-manifest/v2 pins"
                    ),
                ));
            }
            Ok(())
        }
        ReleaseKeyCustodyProfile::DevTestOnly => Ok(()),
    }
}

/// Standalone `.npkg` v3 verification & unconditional `#![no_std]` `NoStdLeanKernel` CIC replay.
pub fn verify_npkg_v3_with_nostd_replay(
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    let view: NpkgV3SpecVerifiedView<'_> =
        verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy).map_err(map_v3_err)?;

    let s = view.structure();
    let npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
    let mut symbol_proofs = Vec::with_capacity(view.replayed_symbols().len());
    for rec in view.replayed_symbols() {
        let rep = rec.kernel_report();
        symbol_proofs.push(VerifiedNpkgV3SymbolProof {
            symbol_name: rec.symbol_name().to_owned(),
            isa_profile: rec.isa_profile().as_str().to_owned(),
            target_root: rec.target_root().to_owned(),
            spec_id: encode_hex(rec.spec_id()),
            artifact_blake3: encode_hex(rec.artifact_blake3()),
            nld1_blake3: encode_hex(rec.nld1_blake3()),
            delta_checked_decls: rep.delta_checked_decls(),
            delta_checked_theorems: rep.delta_checked_theorems(),
            axioms_used: rep.axioms_used().to_vec(),
            steps_used: rep.steps_used(),
        });
    }

    Ok(VerifiedNpkgV3Witness {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: NPKG_SPEC_VERIFIED_STATUS,
        admitted: true,
        verified: true,
        spec_verified: true,
        live_replayed: true,
        independent_kernel_verified: true,
        npkg_blake3,
        header_blake3: encode_hex(s.header_blake3()),
        proof_table_blake3: encode_hex(s.proof_table_blake3()),
        spec_id: encode_hex(s.spec_id()),
        contract_id: encode_hex(s.contract_id()),
        abi_id: encode_hex(s.abi_id()),
        artifact_blake3: encode_hex(s.artifact_blake3()),
        exec_text_blake3: encode_hex(s.exec_text_blake3()),
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: symbol_proofs.len(),
        verified_symbol_count: symbol_proofs.len(),
        base_closure_blake3: encode_hex(&replay_policy.base_checkpoint.closure_blake3()),
        symbol_proofs,
    })
}

/// Converts a `noble_pcc::pqc_lms::LmsPublicKey` into a `noble_verify_core::pqc_lms::LmsPublicKey`.
pub fn convert_pcc_pubkey_to_core(pk: &PccLmsPublicKey) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_bytes(&pk.to_bytes())
        .map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("LMS pubkey conversion failed: {e}")))
}

/// Verifies a `.npkg` v3 container with an LMS or HSS key + unconditional `NoStdLeanKernel` replay.
pub fn verify_npkg_v3_with_hss(
    npkg_bytes: &[u8],
    pubkey: &HssPublicKey,
    signature: &HssSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

/// Verifies a `.npkg` v3 container with a 1-level LMS key + unconditional `NoStdLeanKernel` replay.
pub fn verify_npkg_v3_with_lms(
    npkg_bytes: &[u8],
    pubkey: &LmsPublicKey,
    signature: &LmsSignature,
    custody: ReleaseKeyCustodyProfile,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}

fn read_bounded_bytes(path: &Path, max_bytes: u64, label: &str) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {label} `{}`: {e}", path.display())))?;
    let mut buf = Vec::new();
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {label} `{}`: {e}", path.display())))?;
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(werr(
            "E_IO",
            format!("{label} `{}` exceeds {max_bytes}-byte cap", path.display()),
        ));
    }
    Ok(buf)
}

fn load_base_checkpoint(path: &str) -> Result<BaseEnvCheckpoint, WitnessCheckError> {
    let raw = read_bounded_bytes(Path::new(path), MAX_BASE_NDJSON_BYTES, "base-ndjson")?;
    checkpoint_base_env(
        &raw,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES as usize,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| werr(E_NPKG_V3_REPLAY_FAILED, format!("invalid base-ndjson checkpoint: {e}")))
}

/// Replays sidecar `<nld1_dir>/<symbol>.nld1` (or `<nld1_dir>/<isa>/<symbol>.nld1`) deltas
/// for 100% of symbols in a verified `.npkg` witness using `#![no_std]` `NoStdLeanKernel`.
fn replay_sidecar_nld1_dir(
    witness: &VerifiedNpkgWitness,
    nld1_dir: &Path,
    base_checkpoint: &BaseEnvCheckpoint,
) -> Result<usize, WitnessCheckError> {
    if witness.symbols().is_empty() {
        return Err(werr(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            "cannot admit package with zero exported symbols",
        ));
    }
    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();
    let mut replayed = 0usize;
    for sym in witness.symbols() {
        let isa_path = nld1_dir.join(sym.isa()).join(format!("{}.nld1", sym.name()));
        let flat_path = nld1_dir.join(format!("{}.nld1", sym.name()));
        let delta_path = if isa_path.is_file() {
            isa_path
        } else if flat_path.is_file() {
            flat_path
        } else {
            return Err(werr(
                E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                format!(
                    "missing sidecar .nld1 proof delta for symbol `{}@{}` in `{}`",
                    sym.name(),
                    sym.isa(),
                    nld1_dir.display()
                ),
            ));
        };
        let delta_bytes = read_bounded_bytes(&delta_path, MAX_DELTA_WIRE_BYTES as u64, "nld1")?;
        let policy = DeltaVerifyPolicy {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let report = kernel
            .verify_binary_delta_export(base_checkpoint, &delta_bytes, &policy)
            .map_err(|e| {
                werr(
                    E_NPKG_V3_REPLAY_FAILED,
                    format!(
                        "NoStdLeanKernel sidecar NLD1 replay failed for `{}@{}`: {e}",
                        sym.name(),
                        sym.isa()
                    ),
                )
            })?;
        if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
            return Err(werr(
                E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                format!("sidecar .nld1 for `{}` proved zero new delta theorems", sym.name()),
            ));
        }
        replayed = replayed.saturating_add(1);
    }
    Ok(replayed)
}

/// CLI bridge called by `crates/noble-witness-check/src/npkg/cli.rs` to enforce:
/// - `.npkg` v3 unconditional embedded `NLD1` replay (`r[NPKGV3-LOADER-01]`)
/// - `--strict-v3` rejection of legacy v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`)
/// - `--release` production dev-key firewall (`E_RELEASE_DEV_KEY_FORBIDDEN`)
/// - `--release` default `spec_verified` replay (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`),
///   requiring explicit `--allow-unreplayed-auth-only` to downgrade (`admitted: false`).
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    target_isa: Option<&str>,
    opts: &NpkgReleaseCliOptions,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    if opts.release_mode {
        // 1. Production dev-key firewall on ANY LMS pubkey supplied in --release mode!
        match req.auth {
            NpkgAuthPolicy::LmsPubkey(pk)
            | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs: _ } => {
                check_pcc_lms_key_for_release(pk, ReleaseKeyCustodyProfile::ProductionRelease)?;
            }
            NpkgAuthPolicy::PinnedSpecZeroKey(_) => {}
        }
    }

    if opts.strict_v3 {
        reject_legacy_v1_v2_container(req.npkg_bytes).map_err(map_v3_err)?;
    }

    // Native `.npkg` v3 container: ALWAYS replay 100% of embedded NLD1 deltas unconditionally!
    if is_npkg_v3_bytes(req.npkg_bytes) {
        let base_path = opts.base_ndjson_path.as_deref().ok_or_else(|| {
            werr(
                E_NPKG_V3_REPLAY_FAILED,
                ".npkg v3 requires --base-ndjson <BASE_EXPORT.ndjson> for unconditional NoStdLeanKernel NLD1 replay",
            )
        })?;
        let base_checkpoint = load_base_checkpoint(base_path)?;
        let v3_witness = verify_npkg_v3_with_nostd_replay(
            req.npkg_bytes,
            &NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: None,
                expected_artifact_blake3: None,
            },
            &NpkgV3ReplayPolicy {
                base_checkpoint: &base_checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: None,
                limits: KernelCheckLimits::default_nostd(),
            },
        )?;
        let auth_mode = match req.auth {
            NpkgAuthPolicy::LmsPubkey(_) => NPKG_AUTH_MODE_LMS_PUBKEY,
            NpkgAuthPolicy::PinnedSpecZeroKey(_) => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
            NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: _, pinned_specs: _ } => {
                NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
            }
        };
        let s = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(req.npkg_bytes)
            .map_err(map_v3_err)?;
        let mut syms: Vec<VerifiedNpkgSymbol> = Vec::with_capacity(s.symbols().len());
        let mut pinned_specs_map: BTreeMap<String, String> = BTreeMap::new();
        for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
            let slice_hex = encode_hex(entry.artifact_blake3());
            pinned_specs_map.insert(sym.name().to_owned(), encode_hex(entry.spec_id()));
            syms.push(crate::npkg::mint_v3_symbol_entry(
                sym.name().to_owned(),
                sym.exec_offset(),
                sym.size_bytes(),
                sym.stack_bound_bytes(),
                sym.isa().to_owned(),
                u64::from(sym.exec_offset()),
                slice_hex,
            ));
        }
        return Ok(mint_v3_spec_verified_witness(
            auth_mode,
            v3_witness.npkg_blake3().to_owned(),
            v3_witness.header_blake3().to_owned(),
            v3_witness.spec_id().to_owned(),
            v3_witness.contract_id().to_owned(),
            v3_witness.abi_id().to_owned(),
            v3_witness.artifact_blake3().to_owned(),
            v3_witness.exec_text_blake3().to_owned(),
            s.exec_text_off(),
            s.exec_text_len(),
            syms,
            Some(pinned_specs_map),
            target_isa.map(ToOwned::to_owned),
        ));
    }

    // Legacy v1/v2 path: in --release mode, default requires live spec_verified replay!
    if opts.release_mode {
        let has_sidecar_nld1 = opts.nld1_dir_path.is_some() && opts.base_ndjson_path.is_some();
        let has_triple_replay = matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_));
        if !has_sidecar_nld1 && !has_triple_replay {
            let mode = if opts.allow_unreplayed_auth_only {
                ReleaseAdmissionMode::AllowUnreplayedAuthOnly
            } else {
                ReleaseAdmissionMode::RequireSpecVerifiedReplay
            };
            enforce_default_spec_verified_mode(mode).map_err(map_v3_err)?;
        }
        if has_sidecar_nld1 {
            let base_witness = verify_npkg_bytes_with_policy_for_isa(req, target_isa)?;
            let base_path = opts.base_ndjson_path.as_deref().ok_or_else(|| {
                werr(E_NPKG_V3_REPLAY_FAILED, "missing --base-ndjson")
            })?;
            let nld1_dir = opts.nld1_dir_path.as_deref().ok_or_else(|| {
                werr(E_NPKG_V3_MISSING_EMBEDDED_NLD1, "missing --nld1-dir")
            })?;
            let ckpt = load_base_checkpoint(base_path)?;
            let replayed_count = replay_sidecar_nld1_dir(&base_witness, Path::new(nld1_dir), &ckpt)?;
            if replayed_count != base_witness.exported_symbol_count() {
                return Err(werr(
                    E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                    "sidecar NLD1 replay coverage incomplete",
                ));
            }
            return Ok(mint_v3_spec_verified_witness(
                base_witness.auth_mode(),
                base_witness.npkg_blake3().to_owned(),
                base_witness.header_blake3().to_owned(),
                base_witness.spec_id().to_owned(),
                base_witness.contract_id().to_owned(),
                base_witness.abi_id().to_owned(),
                base_witness.artifact_blake3().to_owned(),
                base_witness.exec_text_blake3().to_owned(),
                base_witness.exec_text_off(),
                base_witness.exec_text_len(),
                base_witness.symbols().to_vec(),
                base_witness.pinned_spec_ids().cloned(),
                base_witness.target_isa().map(ToOwned::to_owned),
            ));
        }
    }

    verify_npkg_bytes_with_policy_for_isa(req, target_isa)
}

/// Sealed verdict confirming a release bundle upgrade preserves caller admission without
/// re-proving callers (`caller_admitted_under_tighter_callee`, `r[RELDEF-KEYS-01]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseBundleUpgradeVerdict {
    preserved_slices: usize,
    tightened_stack_slices: usize,
    zero_reproof_caller_preserved: bool,
}

impl ReleaseBundleUpgradeVerdict {
    pub const fn preserved_slices(&self) -> usize { self.preserved_slices }
    pub const fn tightened_stack_slices(&self) -> usize { self.tightened_stack_slices }
    pub const fn zero_reproof_caller_preserved(&self) -> bool { self.zero_reproof_caller_preserved }
}

/// Validates a release bundle upgrade from `old_bundle` to `new_bundle`, enforcing
/// monotone caller preservation (`caller_admitted_under_tighter_callee`): every `(isa, symbol)`
/// in `old_bundle` must remain present with identical `(spec_id, abi_id)` and non-increasing
/// stack bound (`new.max_stack_bytes <= old.max_stack_bytes`).
pub fn verify_release_bundle_upgrade_zero_reproof(
    old_bundle: &crate::option_b::CertifiedReleaseBundle,
    new_bundle: &crate::option_b::CertifiedReleaseBundle,
) -> Result<ReleaseBundleUpgradeVerdict, WitnessCheckError> {
    if !old_bundle.all_slices_spec_verified() || !new_bundle.all_slices_spec_verified() {
        return Err(werr(
            crate::option_b::E_RELEASE_MISSING_SPEC_VERIFIED,
            "upgrade validation requires spec_verified on both old and new release bundles",
        ));
    }
    let new_map: BTreeMap<(&str, &str), &crate::option_b::CertifiedReleaseSlice> = new_bundle
        .certified_slices()
        .iter()
        .map(|s| ((s.isa(), s.symbol_name()), s))
        .collect();

    let mut tightened = 0usize;
    for old_slice in old_bundle.certified_slices() {
        let Some(new_slice) = new_map.get(&(old_slice.isa(), old_slice.symbol_name())) else {
            return Err(werr(
                crate::option_b::E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "upgraded release bundle dropped exported slice ({}, `{}`)",
                    old_slice.isa(),
                    old_slice.symbol_name()
                ),
            ));
        };
        if new_slice.spec_id() != old_slice.spec_id() || new_slice.abi_id() != old_slice.abi_id() {
            return Err(werr(
                crate::option_b::E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!(
                    "upgraded slice ({}, `{}`) changed spec_id or abi_id; caller re-proof required",
                    old_slice.isa(),
                    old_slice.symbol_name()
                ),
            ));
        }
        let new_identity = noble_verify_core::recipe::RecipeLayerIdentity {
            canonical_ssa_blake3: new_slice.spec_id().to_owned(),
            contract_id: new_slice.spec_id().to_owned(),
            abi_id: new_slice.abi_id().to_owned(),
        };
        noble_verify_core::recipe::verify_caller_import_compatibility(
            old_slice.spec_id(),
            &new_identity,
        )
        .map_err(|e| {
            werr(
                crate::option_b::E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "upgraded slice ({}, `{}`) violated caller_admitted_under_tighter_callee: {e}",
                    old_slice.isa(),
                    old_slice.symbol_name()
                ),
            )
        })?;
        if new_slice.max_stack_bytes() > old_slice.max_stack_bytes() {
            return Err(werr(
                crate::option_b::E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "upgraded slice ({}, `{}`) widened stack bound {} > {} (caller re-proof required)",
                    old_slice.isa(),
                    old_slice.symbol_name(),
                    new_slice.max_stack_bytes(),
                    old_slice.max_stack_bytes()
                ),
            ));
        }
        if new_slice.max_stack_bytes() < old_slice.max_stack_bytes() {
            tightened = tightened.saturating_add(1);
        }
    }
    Ok(ReleaseBundleUpgradeVerdict {
        preserved_slices: old_bundle.certified_slices().len(),
        tightened_stack_slices: tightened,
        zero_reproof_caller_preserved: true,
    })
}

/// Re-exports for consumers & tests.
pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const RELEASE_DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str = DEV_CI_LMS_PUBKEY_BLAKE3_HEX;
pub const RELEASE_LEGACY_UNREPLAYED_RETIRED_CODE: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT_CODE: &str =
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT;
pub const RELEASE_DEV_KEY_FORBIDDEN_CODE: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const RELEASE_MISSING_NLD1_CODE: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const RELEASE_MAX_NPKG_BYTES: u64 = NPKG_MAX_FILE_BYTES;
pub type ReleaseIsaProfile = NpkgCoreIsaProfile;
