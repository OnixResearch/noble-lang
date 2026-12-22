#![forbid(unsafe_code)]
//! `#![no_std]` + `alloc` `.npkg` v3 Unconditional Embedded `NLD1` Replay & Default
//! `spec_verified` Admission for `noble-embed` (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`,
//! `r[RELDEF-KEYS-01]`).
//!
//! Enforces:
//! 1. Default admission requires live `#![no_std]` `NoStdLeanKernel` CIC replay of every
//!    embedded `NLD1` delta before any executable RX mapping (`mprotect(PROT_READ | PROT_EXEC)`).
//! 2. Attempting unreplayed auth without explicit opt-in fails closed with
//!    `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`.
//! 3. Production release custody rejects `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed with
//!    `E_RELEASE_DEV_KEY_FORBIDDEN`.
//! 4. Legacy v1/v2 unreplayed containers fail closed with `E_NPKG_LEGACY_UNREPLAYED_RETIRED`.

use alloc::vec::Vec;

use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1,
    NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth, NpkgV3Error, NpkgV3ReplayPolicy,
    NpkgV3SpecVerifiedView, ReleaseAdmissionMode, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_LEGACY_UNREPLAYED_RETIRED, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN, E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion};
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex};

use crate::EmbedError;

pub const EMBED_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const EMBED_E_NPKG_LEGACY_UNREPLAYED_RETIRED: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const EMBED_E_NPKG_V3_MISSING_EMBEDDED_NLD1: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const EMBED_E_NPKG_V3_UNBOUND_STATEMENT: &str = E_NPKG_V3_UNBOUND_STATEMENT;
pub const EMBED_E_NPKG_V3_BINDING_REQUIRED: &str = E_NPKG_V3_BINDING_REQUIRED;
pub const EMBED_E_NPKG_V3_UNAUTHENTICATED: &str = E_NPKG_V3_UNAUTHENTICATED;
pub const EMBED_E_RELEASE_DEV_KEY_FORBIDDEN: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const EMBED_E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: &str =
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT;

/// Closed release admission policy for `noble-embed`.
///
/// Default (`RequireSpecVerified`) refuses unreplayed authentication with
/// `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbedReleaseAdmissionPolicy {
    /// Default production policy: requires live `#![no_std]` `NoStdLeanKernel` `NLD1` replay.
    RequireSpecVerified,
    /// Explicit non-default opt-in (`--allow-unreplayed-auth-only`); callers MUST treat `admitted == false`.
    AllowUnreplayedAuthOnly,
}

impl EmbedReleaseAdmissionPolicy {
    pub const fn to_core_mode(self) -> ReleaseAdmissionMode {
        match self {
            Self::RequireSpecVerified => ReleaseAdmissionMode::RequireSpecVerifiedReplay,
            Self::AllowUnreplayedAuthOnly => ReleaseAdmissionMode::AllowUnreplayedAuthOnly,
        }
    }
}

/// Sealed, private-constructor `noble-embed` `.npkg` v3 replay binding.
///
/// Minted SOLELY by [`verify_npkg_v3_embed_nostd`] (report) and [`verify_npkg_v3_embed_admitted`]
/// (admission) after 100% of embedded `NLD1` proofs have been replayed by `#![no_std]`
/// `NoStdLeanKernel`. Mirrors the core view:
/// `spec_verified()` needs consumer statements AND consumer code bindings for 100% of exported
/// symbols; `admitted()` additionally needs an authenticated publisher or byte pin.
/// Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3EmbedBinding {
    statement_bound: bool,
    code_bound: bool,
    authenticated: bool,
    npkg_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    replayed_symbol_count: usize,
    symbol_names: Vec<alloc::string::String>,
}

impl VerifiedNpkgV3EmbedBinding {
    pub const fn statement_bound(&self) -> bool { self.statement_bound }
    pub const fn code_bound(&self) -> bool { self.code_bound }
    pub const fn authenticated(&self) -> bool { self.authenticated }
    pub const fn spec_verified(&self) -> bool { self.statement_bound && self.code_bound }
    pub const fn admitted(&self) -> bool { self.spec_verified() && self.authenticated }
    pub const fn independent_kernel_verified(&self) -> bool { false }
    pub const fn npkg_blake3(&self) -> &[u8; 32] { &self.npkg_blake3 }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] { &self.exec_text_blake3 }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] { &self.proof_table_blake3 }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub fn symbol_names(&self) -> &[alloc::string::String] { &self.symbol_names }
    pub fn npkg_blake3_hex(&self) -> alloc::string::String { encode_hex(&self.npkg_blake3) }
}

fn map_v3_embed_err(err: NpkgV3Error) -> EmbedError {
    EmbedError::new(err.code, err.message)
}

/// Enforces `noble-embed`'s default `spec_verified` admission policy when a caller tries to
/// use unreplayed authentication (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`).
pub fn enforce_embed_default_spec_verified_policy(
    policy: EmbedReleaseAdmissionPolicy,
) -> Result<(), EmbedError> {
    enforce_default_spec_verified_mode(policy.to_core_mode()).map_err(map_v3_embed_err)
}

/// The embed binding for a replay `view` of `npkg_bytes` (flags copied from the view).
fn embed_binding(npkg_bytes: &[u8], view: &NpkgV3SpecVerifiedView<'_>) -> VerifiedNpkgV3EmbedBinding {
    let s = view.structure();
    VerifiedNpkgV3EmbedBinding {
        statement_bound: view.statement_bound(),
        code_bound: view.code_bound(),
        authenticated: view.authenticated(),
        npkg_blake3: *blake3::hash(npkg_bytes).as_bytes(),
        spec_id: *s.spec_id(),
        contract_id: *s.contract_id(),
        abi_id: *s.abi_id(),
        artifact_blake3: *s.artifact_blake3(),
        exec_text_blake3: *s.exec_text_blake3(),
        proof_table_blake3: *s.proof_table_blake3(),
        exec_text_off: s.exec_text_off(),
        exec_text_len: s.exec_text_len(),
        replayed_symbol_count: view.replayed_symbol_count(),
        symbol_names: s
            .symbols()
            .iter()
            .map(|sym| alloc::string::String::from(sym.name()))
            .collect(),
    }
}

/// Pure `#![no_std]` `.npkg` v3 verification & UNCONDITIONAL embedded `NLD1` replay for
/// `noble-embed` (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
///
/// Reports only: the result cannot be sealed RX. Use [`verify_npkg_v3_embed_admitted`] to admit.
pub fn verify_npkg_v3_embed_nostd<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3SpecVerifiedView<'a>), EmbedError> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy)
        .map_err(map_v3_embed_err)?;
    Ok((embed_binding(npkg_bytes, &view), view))
}

/// `noble-embed` admission: [`verify_npkg_v3_and_admit`] (consumer statements AND code bindings
/// for 100% of symbols, plus an authenticated publisher or byte pin) and the matching binding.
/// The returned [`NpkgV3Admitted`] is what [`seal_admitted_npkg_v3_rx`] requires.
pub fn verify_npkg_v3_embed_admitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3Admitted<'a>), EmbedError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_embed_err)?;
    let binding = embed_binding(npkg_bytes, admitted.view());
    Ok((binding, admitted))
}

/// Stages an ADMITTED package's native-architecture exec image RW, then seals it RX
/// (`mprotect(PROT_READ | PROT_EXEC)`) via `ExecMemoryPort`. Only the symbols compiled for the
/// host architecture are copied; every other byte of a fat multi-ISA `exec_text` becomes a trap
/// filler, so another ISA's code is never executable here (audit F5). A package with no symbol
/// for the host architecture is refused (`E_NPKG_V3_EXEC_ARCH_ABSENT`). It takes
/// [`NpkgV3Admitted`], which only [`verify_npkg_v3_and_admit`] mints, so a statement-only,
/// code-unbound or unauthenticated replay cannot reach this call:
///
/// ```compile_fail,E0308
/// # use noble_embed::npkg_v3::seal_admitted_npkg_v3_rx;
/// # use noble_verify_core::npkg_v3_core::NpkgV3SpecVerifiedView;
/// # use noble_verify_core::ports::ExecMemoryPort;
/// # fn f<M: ExecMemoryPort>(mem: &mut M, view: &NpkgV3SpecVerifiedView<'_>) {
/// // A replay view is not an admission: E0308 (mismatched types).
/// let _ = seal_admitted_npkg_v3_rx(mem, view);
/// # }
/// ```
pub fn seal_admitted_npkg_v3_rx<M: ExecMemoryPort>(
    mem: &mut M,
    admitted: &NpkgV3Admitted<'_>,
) -> Result<SealedExecRegion, EmbedError> {
    let permit = admitted.mint_seal_permit().map_err(map_v3_embed_err)?;
    let exec_bytes = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(map_v3_embed_err)?;
    let host_code: u8 = u8::from(!exec_bytes.is_empty());
    let selected_code: u8 = u8::from(permit.matches_staged_bytes(&exec_bytes));
    if noble_verified_cores::embed_core::check_npkg_v3_replay_before_rx(
        admitted.view().statement_bound(),
        admitted.view().code_bound(),
        admitted.view().authenticated(),
    )
    .is_err()
        || noble_verified_cores::embed_core::check_fat_host_isa_selected(selected_code, host_code)
            .is_err()
        || !permit.is_admitted()
        || !permit.matches_staged_bytes(&exec_bytes)
    {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "SealPermit digest/length or provenance mismatch before RX sealing",
        ));
    }
    let region = mem
        .alloc_rw_pages(exec_bytes.len())
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    mem.write_code(region, 0, &exec_bytes)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    let sealed = mem
        .seal_rx_and_flush(region)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    if sealed.byte_len() != permit.exec_len()
        || !ct_root_eq(&sealed.code_blake3(), permit.exec_image_blake3())
    {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "sealed RX region digest/length diverged from SealPermit",
        ));
    }
    Ok(sealed)
}

/// Admits `.npkg` v3 ([`verify_npkg_v3_embed_admitted`]: UNCONDITIONAL embedded `NLD1` replay,
/// consumer statement AND code binding for 100% of symbols, and an authenticated publisher or
/// byte pin) FIRST, and ONLY THEN seals the native-architecture exec image RX
/// ([`seal_admitted_npkg_v3_rx`]), so
/// `mprotect(RX)` is never invoked on unbound, code-unbound, unauthenticated, forged, tampered,
/// compromised-key, dev-key or legacy unreplayed inputs (audit C1/C2/H1).
pub fn verify_npkg_v3_and_seal_rx<M: ExecMemoryPort>(
    mem: &mut M,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, SealedExecRegion), EmbedError> {
    let (binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, auth, policy)?;
    let sealed = seal_admitted_npkg_v3_rx(mem, &admitted)?;
    Ok((binding, sealed))
}

pub type EmbedReleaseKeyCustody = ReleaseKeyCustodyProfile;

