//! Verus-verified `#![no_std]` `T2_PORTABLE_BYTECODE` WebAssembly Admission, Header Validation,
//! Mandatory `ResidualAssumption` Disclosure Completeness, Non-Dev-Key LMS Custody Verification,
//! and Non-Forgeable Witness Core.
//!
//! Shifts `T2_PORTABLE_BYTECODE` WASM admission invariants left into Verus SMT proofs:
//! - Exact 8-byte WebAssembly 1.0 binary header (`\0asm\x01\0\0\0`) and bounded module length
//!   (`8 <= bytes.len() <= 16 MiB`), rejecting short, oversized, bad-magic, or bad-version
//!   modules fail-closed.
//! - Mandatory `ResidualAssumption` disclosure bitmask completeness per execution tier:
//!   `VerifiedInterp (1)` requires `REQUIRED_MASK_VERIFIED_INTERP (0x03)` and
//!   `HostJit (2)` requires `REQUIRED_MASK_HOST_JIT (0x07)` — proving `HostJit` can NEVER
//!   omit `RESIDUAL_BROWSER_WASM_JIT (1 << 2)` and unknown tiers are always rejected.
//! - Non-dev-key LMS custody verification: all 3 digests (`module`, `spec`, `pubkey`) MUST be
//!   non-zero, `DEV_CI_LMS_PUBKEY` (`is_dev_ci_pubkey == true`) is unconditionally rejected,
//!   and the LMS signature MUST be verified (`lms_verified == true`).
//! - Sealed compositional admission witness (`VerifiedWasmT2AdmitWitness`) minted ONLY when
//!   header, disclosures, and custody all pass simultaneously.
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// WebAssembly 1.0 magic byte 0 (`\0` = `0x00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_MAGIC_0: u8 = 0x00u8;

/// WebAssembly 1.0 magic byte 1 (`'a'` = `0x61`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_MAGIC_1: u8 = 0x61u8;

/// WebAssembly 1.0 magic byte 2 (`'s'` = `0x73`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_MAGIC_2: u8 = 0x73u8;

/// WebAssembly 1.0 magic byte 3 (`'m'` = `0x6d`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_MAGIC_3: u8 = 0x6du8;

/// WebAssembly 1.0 binary version byte 0 (`0x01`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_VERSION_0: u8 = 0x01u8;

/// WebAssembly 1.0 binary version byte 1 (`0x00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_VERSION_1: u8 = 0x00u8;

/// WebAssembly 1.0 binary version byte 2 (`0x00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_VERSION_2: u8 = 0x00u8;

/// WebAssembly 1.0 binary version byte 3 (`0x00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_VERSION_3: u8 = 0x00u8;

/// Minimum WebAssembly 1.0 binary module length in bytes (`8`: 4-byte magic + 4-byte version).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_HEADER_MIN_LEN: usize = 8usize;

/// Maximum permitted `T2_PORTABLE_BYTECODE` WebAssembly module size in bytes (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_MAX_MODULE_BYTES: usize = 16usize * 1024usize * 1024usize;

/// Residual assumption bitmask flag: physical CPU silicon outside Lean TCB (`1 << 0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESIDUAL_PHYSICAL_CPU_SILICON: u32 = 1u32 << 0;

/// Residual assumption bitmask flag: pinned external verifier binaries (`1 << 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESIDUAL_PINNED_VERIFIER_BINARIES: u32 = 1u32 << 1;

/// Residual assumption bitmask flag: browser / host WASM JIT outside Lean TCB (`1 << 2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESIDUAL_BROWSER_WASM_JIT: u32 = 1u32 << 2;

/// Mandatory residual disclosure bitmask for `VerifiedInterp` execution (`0x03`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_MASK_VERIFIED_INTERP: u32 = 0x03u32;

/// Mandatory residual disclosure bitmask for `HostJit` execution (`0x07`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const REQUIRED_MASK_HOST_JIT: u32 = 0x07u32;

/// Numeric execution tier code for `VerifiedWasmInterpCore` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_TIER_VERIFIED_INTERP: u8 = 1u8;

/// Numeric execution tier code for `HostWasmJit` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_TIER_HOST_JIT: u8 = 2u8;

/// Closed fail-closed error enum for `T2_PORTABLE_BYTECODE` WASM header, residual disclosure,
/// and non-dev-key LMS custody admission checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreWasmT2Error {
    ModuleTooShort,
    ModuleTooLarge,
    BadWasmMagic,
    BadWasmVersion,
    InvalidExecutionTier,
    MissingMandatoryResidualDisclosure,
    ZeroModuleDigest,
    ZeroSpecDigest,
    ZeroPubkeyDigest,
    DevCiPubkeyForbidden,
    LmsSignatureNotVerified,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_wasm_t2_header`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2HeaderWitness;
/// let _forged = VerifiedWasmT2HeaderWitness { module_len: 8 };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2HeaderWitness;
/// let _forged_short = VerifiedWasmT2HeaderWitness { module_len: 0 };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2HeaderWitness {
    module_len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWasmT2HeaderWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_header_witness_module_len(*self))
    )]
    pub const fn module_len(&self) -> usize {
        self.module_len
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_wasm_t2_disclosures`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2DisclosureWitness;
/// let _forged_omit_jit = VerifiedWasmT2DisclosureWitness {
///     tier: 2,
///     disclosure_mask: 0x03,
///     required_mask: 0x07,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2DisclosureWitness {
    tier: u8,
    disclosure_mask: u32,
    required_mask: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWasmT2DisclosureWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_tier(*self))
    )]
    pub const fn tier(&self) -> u8 {
        self.tier
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_mask(*self))
    )]
    pub const fn disclosure_mask(&self) -> u32 {
        self.disclosure_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_required_mask(*self))
    )]
    pub const fn required_mask(&self) -> u32 {
        self.required_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (spec_disclosure_witness_tier(*self) == WASM_T2_TIER_HOST_JIT))
    )]
    pub const fn host_jit_outside_lean_tcb(&self) -> bool {
        self.tier == WASM_T2_TIER_HOST_JIT
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_wasm_t2_custody`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness;
/// let _forged_dev_key = VerifiedWasmT2CustodyWitness {
///     module_digest_nonzero: true,
///     spec_digest_nonzero: true,
///     pubkey_nonzero: true,
///     non_dev_ci_pubkey: false,
///     lms_verified: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2CustodyWitness {
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    non_dev_ci_pubkey: bool,
    lms_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWasmT2CustodyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_module_digest_nonzero(*self))
    )]
    pub const fn module_digest_nonzero(&self) -> bool {
        self.module_digest_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_spec_digest_nonzero(*self))
    )]
    pub const fn spec_digest_nonzero(&self) -> bool {
        self.spec_digest_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_pubkey_nonzero(*self))
    )]
    pub const fn pubkey_nonzero(&self) -> bool {
        self.pubkey_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_non_dev_ci_pubkey(*self))
    )]
    pub const fn non_dev_ci_pubkey(&self) -> bool {
        self.non_dev_ci_pubkey
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_lms_verified(*self))
    )]
    pub const fn lms_verified(&self) -> bool {
        self.lms_verified
    }
}

/// Non-forgeable private-field sealed admission witness minted ONLY by
/// [`verify_wasm_t2_admission`], composing verified WASM header, residual disclosure
/// completeness, and non-dev-key LMS custody witnesses.
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::{
///     VerifiedWasmT2AdmitWitness, VerifiedWasmT2CustodyWitness,
///     VerifiedWasmT2DisclosureWitness, VerifiedWasmT2HeaderWitness,
/// };
/// let _forged = VerifiedWasmT2AdmitWitness {
///     header: VerifiedWasmT2HeaderWitness { module_len: 8 },
///     disclosures: VerifiedWasmT2DisclosureWitness {
///         tier: 1,
///         disclosure_mask: 0x03,
///         required_mask: 0x03,
///     },
///     custody: VerifiedWasmT2CustodyWitness {
///         module_digest_nonzero: true,
///         spec_digest_nonzero: true,
///         pubkey_nonzero: true,
///         non_dev_ci_pubkey: true,
///         lms_verified: true,
///     },
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::wasm_t2_admit_core::{
///     VerifiedWasmT2AdmitWitness, VerifiedWasmT2CustodyWitness,
///     VerifiedWasmT2DisclosureWitness, VerifiedWasmT2HeaderWitness,
/// };
/// let _forged_host_jit_dev_key = VerifiedWasmT2AdmitWitness {
///     header: VerifiedWasmT2HeaderWitness { module_len: 0 },
///     disclosures: VerifiedWasmT2DisclosureWitness {
///         tier: 2,
///         disclosure_mask: 0x03,
///         required_mask: 0x07,
///     },
///     custody: VerifiedWasmT2CustodyWitness {
///         module_digest_nonzero: false,
///         spec_digest_nonzero: false,
///         pubkey_nonzero: false,
///         non_dev_ci_pubkey: false,
///         lms_verified: false,
///     },
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWasmT2AdmitWitness {
    header: VerifiedWasmT2HeaderWitness,
    disclosures: VerifiedWasmT2DisclosureWitness,
    custody: VerifiedWasmT2CustodyWitness,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWasmT2AdmitWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_admit_witness_header(*self))
    )]
    pub const fn header(&self) -> &VerifiedWasmT2HeaderWitness {
        &self.header
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_admit_witness_disclosures(*self))
    )]
    pub const fn disclosures(&self) -> &VerifiedWasmT2DisclosureWitness {
        &self.disclosures
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_admit_witness_custody(*self))
    )]
    pub const fn custody(&self) -> &VerifiedWasmT2CustodyWitness {
        &self.custody
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_header_witness_module_len(spec_admit_witness_header(*self)))
    )]
    pub const fn module_len(&self) -> usize {
        self.header.module_len()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_tier(spec_admit_witness_disclosures(*self)))
    )]
    pub const fn tier(&self) -> u8 {
        self.disclosures.tier()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_mask(spec_admit_witness_disclosures(*self)))
    )]
    pub const fn disclosure_mask(&self) -> u32 {
        self.disclosures.disclosure_mask()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_disclosure_witness_required_mask(spec_admit_witness_disclosures(*self)))
    )]
    pub const fn required_mask(&self) -> u32 {
        self.disclosures.required_mask()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (spec_disclosure_witness_tier(spec_admit_witness_disclosures(*self)) == WASM_T2_TIER_HOST_JIT))
    )]
    pub const fn host_jit_outside_lean_tcb(&self) -> bool {
        self.disclosures.host_jit_outside_lean_tcb()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_non_dev_ci_pubkey(spec_admit_witness_custody(*self)))
    )]
    pub const fn non_dev_ci_pubkey(&self) -> bool {
        self.custody.non_dev_ci_pubkey()
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_lms_verified(spec_admit_witness_custody(*self)))
    )]
    pub const fn lms_verified(&self) -> bool {
        self.custody.lms_verified()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_header_witness_module_len(w: VerifiedWasmT2HeaderWitness) -> usize {
    w.module_len
}

pub closed spec fn spec_disclosure_witness_tier(w: VerifiedWasmT2DisclosureWitness) -> u8 {
    w.tier
}

pub closed spec fn spec_disclosure_witness_mask(w: VerifiedWasmT2DisclosureWitness) -> u32 {
    w.disclosure_mask
}

pub closed spec fn spec_disclosure_witness_required_mask(w: VerifiedWasmT2DisclosureWitness) -> u32 {
    w.required_mask
}

pub closed spec fn spec_custody_witness_module_digest_nonzero(
    w: VerifiedWasmT2CustodyWitness,
) -> bool {
    w.module_digest_nonzero
}

pub closed spec fn spec_custody_witness_spec_digest_nonzero(
    w: VerifiedWasmT2CustodyWitness,
) -> bool {
    w.spec_digest_nonzero
}

pub closed spec fn spec_custody_witness_pubkey_nonzero(w: VerifiedWasmT2CustodyWitness) -> bool {
    w.pubkey_nonzero
}

pub closed spec fn spec_custody_witness_non_dev_ci_pubkey(w: VerifiedWasmT2CustodyWitness) -> bool {
    w.non_dev_ci_pubkey
}

pub closed spec fn spec_custody_witness_lms_verified(w: VerifiedWasmT2CustodyWitness) -> bool {
    w.lms_verified
}

pub closed spec fn spec_admit_witness_header(
    w: VerifiedWasmT2AdmitWitness,
) -> VerifiedWasmT2HeaderWitness {
    w.header
}

pub closed spec fn spec_admit_witness_disclosures(
    w: VerifiedWasmT2AdmitWitness,
) -> VerifiedWasmT2DisclosureWitness {
    w.disclosures
}

pub closed spec fn spec_admit_witness_custody(
    w: VerifiedWasmT2AdmitWitness,
) -> VerifiedWasmT2CustodyWitness {
    w.custody
}

/// Predicate asserting the first 4 bytes of `bytes` are the exact WebAssembly 1.0 magic `\0asm`.
pub open spec fn spec_wasm_magic_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= WASM_HEADER_MIN_LEN
        && bytes[0] == WASM_MAGIC_0
        && bytes[1] == WASM_MAGIC_1
        && bytes[2] == WASM_MAGIC_2
        && bytes[3] == WASM_MAGIC_3
}

/// Predicate asserting bytes `4..8` of `bytes` are the exact WebAssembly 1.0 version `\x01\0\0\0`.
pub open spec fn spec_wasm_version_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= WASM_HEADER_MIN_LEN
        && bytes[4] == WASM_VERSION_0
        && bytes[5] == WASM_VERSION_1
        && bytes[6] == WASM_VERSION_2
        && bytes[7] == WASM_VERSION_3
}

/// Complete WebAssembly 1.0 header and module-length validity predicate:
/// `8 <= bytes.len() <= WASM_MAX_MODULE_BYTES` and prefix equals `\0asm\x01\0\0\0`.
pub open spec fn spec_wasm_t2_header_valid(bytes: Seq<u8>) -> bool {
    bytes.len() >= WASM_HEADER_MIN_LEN
        && bytes.len() <= WASM_MAX_MODULE_BYTES
        && spec_wasm_magic_ok(bytes)
        && spec_wasm_version_ok(bytes)
}

/// Predicate asserting `tier` is one of the two closed `T2_PORTABLE_BYTECODE` execution tiers:
/// `WASM_T2_TIER_VERIFIED_INTERP (1)` or `WASM_T2_TIER_HOST_JIT (2)`.
pub open spec fn spec_wasm_t2_tier_valid(tier: u8) -> bool {
    tier == WASM_T2_TIER_VERIFIED_INTERP || tier == WASM_T2_TIER_HOST_JIT
}

/// Mandatory residual disclosure bitmask for a `T2_PORTABLE_BYTECODE` execution tier:
/// - `WASM_T2_TIER_VERIFIED_INTERP (1)` -> `REQUIRED_MASK_VERIFIED_INTERP (0x03)`
/// - `WASM_T2_TIER_HOST_JIT (2)` -> `REQUIRED_MASK_HOST_JIT (0x07)`
/// - any other tier -> `0` (invalid)
pub open spec fn spec_required_disclosure_mask(tier: u8) -> u32 {
    if tier == WASM_T2_TIER_VERIFIED_INTERP {
        REQUIRED_MASK_VERIFIED_INTERP
    } else if tier == WASM_T2_TIER_HOST_JIT {
        REQUIRED_MASK_HOST_JIT
    } else {
        0u32
    }
}

/// Predicate asserting `tier` is valid and `disclosure_mask` sets every mandatory residual
/// assumption bit required for that tier.
pub open spec fn spec_wasm_t2_disclosures_valid(tier: u8, disclosure_mask: u32) -> bool {
    spec_wasm_t2_tier_valid(tier)
        && ((disclosure_mask & spec_required_disclosure_mask(tier))
            == spec_required_disclosure_mask(tier))
}

/// Non-zero predicate across all 3 mandatory `T2_PORTABLE_BYTECODE` custody digests:
/// module digest, spec digest, and LMS public key digest.
pub open spec fn spec_wasm_t2_digests_nonzero(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
) -> bool {
    module_digest_nonzero && spec_digest_nonzero && pubkey_nonzero
}

/// Complete `T2_PORTABLE_BYTECODE` non-dev-key LMS custody validity predicate:
/// all 3 digests are non-zero, `DEV_CI_LMS_PUBKEY` is rejected (`!is_dev_ci_pubkey`),
/// and the LMS signature is verified (`lms_verified`).
pub open spec fn spec_wasm_t2_custody_valid(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
) -> bool {
    spec_wasm_t2_digests_nonzero(module_digest_nonzero, spec_digest_nonzero, pubkey_nonzero)
        && !is_dev_ci_pubkey
        && lms_verified
}

/// Composed `T2_PORTABLE_BYTECODE` WASM admission validity predicate:
/// valid 8-byte WASM 1.0 header & bounded length AND complete mandatory residual disclosures
/// AND valid non-dev-key LMS custody.
pub open spec fn spec_wasm_t2_admission_valid(
    bytes: Seq<u8>,
    tier: u8,
    disclosure_mask: u32,
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
) -> bool {
    spec_wasm_t2_header_valid(bytes)
        && spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
        && spec_wasm_t2_custody_valid(
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        )
}

/// Proves the exact bitmask structure and strict hierarchy of residual assumption disclosures:
/// `REQUIRED_MASK_VERIFIED_INTERP (0x03) ⊂ REQUIRED_MASK_HOST_JIT (0x07)` with
/// `RESIDUAL_BROWSER_WASM_JIT (0x04)` strictly required for `HostJit`.
pub proof fn lemma_residual_mask_hierarchy()
    ensures
        RESIDUAL_PHYSICAL_CPU_SILICON == 0x01u32,
        RESIDUAL_PINNED_VERIFIER_BINARIES == 0x02u32,
        RESIDUAL_BROWSER_WASM_JIT == 0x04u32,
        (RESIDUAL_PHYSICAL_CPU_SILICON | RESIDUAL_PINNED_VERIFIER_BINARIES)
            == REQUIRED_MASK_VERIFIED_INTERP,
        (REQUIRED_MASK_VERIFIED_INTERP | RESIDUAL_BROWSER_WASM_JIT) == REQUIRED_MASK_HOST_JIT,
        (REQUIRED_MASK_HOST_JIT & REQUIRED_MASK_VERIFIED_INTERP) == REQUIRED_MASK_VERIFIED_INTERP,
        (REQUIRED_MASK_VERIFIED_INTERP & RESIDUAL_BROWSER_WASM_JIT) == 0u32,
        (REQUIRED_MASK_HOST_JIT & RESIDUAL_BROWSER_WASM_JIT) == RESIDUAL_BROWSER_WASM_JIT,
        (REQUIRED_MASK_VERIFIED_INTERP & REQUIRED_MASK_HOST_JIT) != REQUIRED_MASK_HOST_JIT,
{
    assert((1u32 << 0u32) == 0x01u32) by (bit_vector);
    assert((1u32 << 1u32) == 0x02u32) by (bit_vector);
    assert((1u32 << 2u32) == 0x04u32) by (bit_vector);
    assert((0x01u32 | 0x02u32) == 0x03u32) by (bit_vector);
    assert((0x03u32 | 0x04u32) == 0x07u32) by (bit_vector);
    assert((0x07u32 & 0x03u32) == 0x03u32) by (bit_vector);
    assert((0x03u32 & 0x04u32) == 0x00u32) by (bit_vector);
    assert((0x07u32 & 0x04u32) == 0x04u32) by (bit_vector);
    assert((0x03u32 & 0x07u32) != 0x07u32) by (bit_vector);
}

/// Universal refutation: any byte sequence that is too short (`< 8`), oversized
/// (`> WASM_MAX_MODULE_BYTES`), has a bad magic prefix (`!= \0asm`), or has a bad version
/// (`!= \x01\0\0\0`) NEVER satisfies [`spec_wasm_t2_header_valid`] and can NEVER mint
/// [`VerifiedWasmT2HeaderWitness`].
pub proof fn lemma_wasm_t2_header_invalid_rejected(bytes: Seq<u8>)
    requires
        bytes.len() < WASM_HEADER_MIN_LEN
            || bytes.len() > WASM_MAX_MODULE_BYTES
            || !spec_wasm_magic_ok(bytes)
            || !spec_wasm_version_ok(bytes),
    ensures
        !spec_wasm_t2_header_valid(bytes),
{
}

/// Soundness extraction: a valid WASM T2 header guarantees `8 <= bytes.len() <= 16 MiB`
/// and exact byte-for-byte equality with `\0asm\x01\0\0\0`.
pub proof fn lemma_wasm_t2_header_valid_implies_exact_prefix(bytes: Seq<u8>)
    requires
        spec_wasm_t2_header_valid(bytes),
    ensures
        bytes.len() >= WASM_HEADER_MIN_LEN,
        bytes.len() <= WASM_MAX_MODULE_BYTES,
        bytes[0] == WASM_MAGIC_0,
        bytes[1] == WASM_MAGIC_1,
        bytes[2] == WASM_MAGIC_2,
        bytes[3] == WASM_MAGIC_3,
        bytes[4] == WASM_VERSION_0,
        bytes[5] == WASM_VERSION_1,
        bytes[6] == WASM_VERSION_2,
        bytes[7] == WASM_VERSION_3,
{
}

/// Universal refutation: any unknown execution tier (`tier != 1 && tier != 2`) or any
/// `disclosure_mask` missing at least one mandatory residual assumption bit for `tier`
/// NEVER satisfies [`spec_wasm_t2_disclosures_valid`] and can NEVER mint
/// [`VerifiedWasmT2DisclosureWitness`].
pub proof fn lemma_wasm_t2_disclosures_invalid_rejected(tier: u8, disclosure_mask: u32)
    requires
        !spec_wasm_t2_tier_valid(tier)
            || ((disclosure_mask & spec_required_disclosure_mask(tier))
                != spec_required_disclosure_mask(tier)),
    ensures
        !spec_wasm_t2_disclosures_valid(tier, disclosure_mask),
{
}

/// Universal refutation: `WASM_T2_TIER_HOST_JIT` can NEVER omit `RESIDUAL_BROWSER_WASM_JIT`
/// (`1 << 2`). Any `disclosure_mask` with bit 2 cleared (including `REQUIRED_MASK_VERIFIED_INTERP`)
/// NEVER satisfies [`spec_wasm_t2_disclosures_valid`].
pub proof fn lemma_host_jit_cannot_omit_browser_wasm_jit(disclosure_mask: u32)
    requires
        (disclosure_mask & RESIDUAL_BROWSER_WASM_JIT) == 0u32,
    ensures
        !spec_wasm_t2_disclosures_valid(WASM_T2_TIER_HOST_JIT, disclosure_mask),
{
    assert((1u32 << 2u32) == 0x04u32) by (bit_vector);
    assert(
        ((disclosure_mask & 0x04u32) == 0u32) ==> ((disclosure_mask & 0x07u32) != 0x07u32)
    ) by (bit_vector);
}

/// Soundness extraction: valid `HostJit` disclosures imply all three residual bits
/// (`PhysicalCpuSilicon`, `PinnedVerifierBinaries`, `BrowserWasmJit`) are set AND imply
/// valid `VerifiedInterp` disclosures.
pub proof fn lemma_host_jit_valid_disclosures_imply_all_three_bits(disclosure_mask: u32)
    requires
        spec_wasm_t2_disclosures_valid(WASM_T2_TIER_HOST_JIT, disclosure_mask),
    ensures
        (disclosure_mask & RESIDUAL_PHYSICAL_CPU_SILICON) == RESIDUAL_PHYSICAL_CPU_SILICON,
        (disclosure_mask & RESIDUAL_PINNED_VERIFIER_BINARIES)
            == RESIDUAL_PINNED_VERIFIER_BINARIES,
        (disclosure_mask & RESIDUAL_BROWSER_WASM_JIT) == RESIDUAL_BROWSER_WASM_JIT,
        spec_wasm_t2_disclosures_valid(WASM_T2_TIER_VERIFIED_INTERP, disclosure_mask),
{
    assert((1u32 << 0u32) == 0x01u32) by (bit_vector);
    assert((1u32 << 1u32) == 0x02u32) by (bit_vector);
    assert((1u32 << 2u32) == 0x04u32) by (bit_vector);
    assert(
        ((disclosure_mask & 0x07u32) == 0x07u32)
            ==> ((disclosure_mask & 0x01u32) == 0x01u32
                && (disclosure_mask & 0x02u32) == 0x02u32
                && (disclosure_mask & 0x04u32) == 0x04u32
                && (disclosure_mask & 0x03u32) == 0x03u32)
    ) by (bit_vector);
}

/// Universal refutation: if ANY of the 3 mandatory custody digests (`module`, `spec`, `pubkey`)
/// is zero, [`spec_wasm_t2_digests_nonzero`] and [`spec_wasm_t2_custody_valid`] NEVER hold,
/// so [`VerifiedWasmT2CustodyWitness`] can NEVER be minted.
pub proof fn lemma_wasm_t2_custody_zero_digest_rejected(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
)
    requires
        !module_digest_nonzero || !spec_digest_nonzero || !pubkey_nonzero,
    ensures
        !spec_wasm_t2_digests_nonzero(module_digest_nonzero, spec_digest_nonzero, pubkey_nonzero),
        !spec_wasm_t2_custody_valid(
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        ),
{
}

/// Universal refutation (`DEV_CI_LMS_PUBKEY` firewall): whenever `is_dev_ci_pubkey == true`,
/// [`spec_wasm_t2_custody_valid`] NEVER holds regardless of digests or LMS signature status,
/// so [`VerifiedWasmT2CustodyWitness`] can NEVER be minted.
pub proof fn lemma_wasm_t2_dev_ci_pubkey_rejected(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
)
    requires
        is_dev_ci_pubkey,
    ensures
        !spec_wasm_t2_custody_valid(
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        ),
{
}

/// Universal refutation: whenever `lms_verified == false`, [`spec_wasm_t2_custody_valid`]
/// NEVER holds, so [`VerifiedWasmT2CustodyWitness`] can NEVER be minted.
pub proof fn lemma_wasm_t2_unverified_lms_rejected(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
)
    requires
        !lms_verified,
    ensures
        !spec_wasm_t2_custody_valid(
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        ),
{
}

/// Soundness extraction: valid `T2_PORTABLE_BYTECODE` custody implies all 3 digests are non-zero,
/// the signer is NOT `DEV_CI_LMS_PUBKEY`, and the LMS signature is verified simultaneously.
pub proof fn lemma_wasm_t2_custody_valid_implies_all_five_invariants(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
)
    requires
        spec_wasm_t2_custody_valid(
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        ),
    ensures
        module_digest_nonzero,
        spec_digest_nonzero,
        pubkey_nonzero,
        !is_dev_ci_pubkey,
        lms_verified,
{
}

/// Universal refutation for composed admission: if ANY of header, residual disclosures,
/// or non-dev-key LMS custody fails, [`spec_wasm_t2_admission_valid`] NEVER holds and
/// [`VerifiedWasmT2AdmitWitness`] can NEVER be minted.
pub proof fn lemma_wasm_t2_admission_rejects_any_failed_gate(
    bytes: Seq<u8>,
    tier: u8,
    disclosure_mask: u32,
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
)
    requires
        !spec_wasm_t2_header_valid(bytes)
            || !spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
            || !spec_wasm_t2_custody_valid(
                module_digest_nonzero,
                spec_digest_nonzero,
                pubkey_nonzero,
                is_dev_ci_pubkey,
                lms_verified,
            ),
    ensures
        !spec_wasm_t2_admission_valid(
            bytes,
            tier,
            disclosure_mask,
            module_digest_nonzero,
            spec_digest_nonzero,
            pubkey_nonzero,
            is_dev_ci_pubkey,
            lms_verified,
        ),
{
}

} // verus!

/// Verus-verified WebAssembly 1.0 header & length validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedWasmT2HeaderWitness)` is returned IFF
/// `WASM_HEADER_MIN_LEN (8) <= bytes.len() <= WASM_MAX_MODULE_BYTES (16 MiB)` and
/// `bytes[0..8] == [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]`.
/// Fails closed with the deterministic [`CoreWasmT2Error`] variant for short, oversized,
/// bad-magic, or bad-version inputs.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wasm_t2_header_valid(bytes@),
            match res {
                Ok(w) => {
                    spec_wasm_t2_header_valid(bytes@)
                        && spec_header_witness_module_len(w) == bytes@.len()
                        && spec_header_witness_module_len(w) >= WASM_HEADER_MIN_LEN
                        && spec_header_witness_module_len(w) <= WASM_MAX_MODULE_BYTES
                        && bytes@[0] == WASM_MAGIC_0
                        && bytes@[1] == WASM_MAGIC_1
                        && bytes@[2] == WASM_MAGIC_2
                        && bytes@[3] == WASM_MAGIC_3
                        && bytes@[4] == WASM_VERSION_0
                        && bytes@[5] == WASM_VERSION_1
                        && bytes@[6] == WASM_VERSION_2
                        && bytes@[7] == WASM_VERSION_3
                },
                Err(err) => {
                    !spec_wasm_t2_header_valid(bytes@)
                        && (
                            (err == CoreWasmT2Error::ModuleTooShort
                                && bytes@.len() < WASM_HEADER_MIN_LEN)
                            || (err == CoreWasmT2Error::ModuleTooLarge
                                && bytes@.len() > WASM_MAX_MODULE_BYTES)
                            || (err == CoreWasmT2Error::BadWasmMagic
                                && bytes@.len() >= WASM_HEADER_MIN_LEN
                                && bytes@.len() <= WASM_MAX_MODULE_BYTES
                                && !spec_wasm_magic_ok(bytes@))
                            || (err == CoreWasmT2Error::BadWasmVersion
                                && bytes@.len() >= WASM_HEADER_MIN_LEN
                                && bytes@.len() <= WASM_MAX_MODULE_BYTES
                                && spec_wasm_magic_ok(bytes@)
                                && !spec_wasm_version_ok(bytes@))
                        )
                },
            },
    )
)]
pub fn verify_wasm_t2_header(bytes: &[u8]) -> Result<VerifiedWasmT2HeaderWitness, CoreWasmT2Error> {
    if bytes.len() < WASM_HEADER_MIN_LEN {
        return Err(CoreWasmT2Error::ModuleTooShort);
    }
    if bytes.len() > WASM_MAX_MODULE_BYTES {
        return Err(CoreWasmT2Error::ModuleTooLarge);
    }
    if bytes[0] != WASM_MAGIC_0
        || bytes[1] != WASM_MAGIC_1
        || bytes[2] != WASM_MAGIC_2
        || bytes[3] != WASM_MAGIC_3
    {
        return Err(CoreWasmT2Error::BadWasmMagic);
    }
    if bytes[4] != WASM_VERSION_0
        || bytes[5] != WASM_VERSION_1
        || bytes[6] != WASM_VERSION_2
        || bytes[7] != WASM_VERSION_3
    {
        return Err(CoreWasmT2Error::BadWasmVersion);
    }
    Ok(VerifiedWasmT2HeaderWitness {
        module_len: bytes.len(),
    })
}

/// Verus-verified `T2_PORTABLE_BYTECODE` residual assumption disclosure completeness validator
/// and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedWasmT2DisclosureWitness)` is returned IFF:
/// - `tier == WASM_T2_TIER_VERIFIED_INTERP (1)` and
///   `(disclosure_mask & REQUIRED_MASK_VERIFIED_INTERP) == REQUIRED_MASK_VERIFIED_INTERP`, OR
/// - `tier == WASM_T2_TIER_HOST_JIT (2)` and
///   `(disclosure_mask & REQUIRED_MASK_HOST_JIT) == REQUIRED_MASK_HOST_JIT`.
///
/// Rejects unknown tiers with [`CoreWasmT2Error::InvalidExecutionTier`] and incomplete masks
/// (including `HostJit` omitting `RESIDUAL_BROWSER_WASM_JIT`) with
/// [`CoreWasmT2Error::MissingMandatoryResidualDisclosure`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wasm_t2_disclosures_valid(tier, disclosure_mask),
            match res {
                Ok(w) => {
                    spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
                        && spec_disclosure_witness_tier(w) == tier
                        && spec_disclosure_witness_mask(w) == disclosure_mask
                        && spec_disclosure_witness_required_mask(w)
                            == spec_required_disclosure_mask(tier)
                        && ((disclosure_mask & spec_disclosure_witness_required_mask(w))
                            == spec_disclosure_witness_required_mask(w))
                },
                Err(err) => {
                    !spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
                        && (
                            (err == CoreWasmT2Error::InvalidExecutionTier
                                && !spec_wasm_t2_tier_valid(tier))
                            || (err == CoreWasmT2Error::MissingMandatoryResidualDisclosure
                                && spec_wasm_t2_tier_valid(tier)
                                && ((disclosure_mask & spec_required_disclosure_mask(tier))
                                    != spec_required_disclosure_mask(tier)))
                        )
                },
            },
    )
)]
pub fn verify_wasm_t2_disclosures(
    tier: u8,
    disclosure_mask: u32,
) -> Result<VerifiedWasmT2DisclosureWitness, CoreWasmT2Error> {
    let required_mask = if tier == WASM_T2_TIER_VERIFIED_INTERP {
        REQUIRED_MASK_VERIFIED_INTERP
    } else if tier == WASM_T2_TIER_HOST_JIT {
        REQUIRED_MASK_HOST_JIT
    } else {
        return Err(CoreWasmT2Error::InvalidExecutionTier);
    };
    if (disclosure_mask & required_mask) != required_mask {
        return Err(CoreWasmT2Error::MissingMandatoryResidualDisclosure);
    }
    Ok(VerifiedWasmT2DisclosureWitness {
        tier,
        disclosure_mask,
        required_mask,
    })
}

/// Verus-verified `T2_PORTABLE_BYTECODE` non-dev-key LMS custody validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedWasmT2CustodyWitness)` is returned IFF:
/// 1. All 3 custody digests (`module`, `spec`, `pubkey`) are non-zero,
/// 2. The signing public key is NOT `DEV_CI_LMS_PUBKEY` (`!is_dev_ci_pubkey`), AND
/// 3. The LMS signature is verified (`lms_verified`).
///
/// Fails closed with the exact deterministic [`CoreWasmT2Error`] variant for the first
/// missing/zero/forbidden/unverified custody condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wasm_t2_custody_valid(
                module_digest_nonzero,
                spec_digest_nonzero,
                pubkey_nonzero,
                is_dev_ci_pubkey,
                lms_verified,
            ),
            match res {
                Ok(w) => {
                    spec_wasm_t2_custody_valid(
                        module_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_nonzero,
                        is_dev_ci_pubkey,
                        lms_verified,
                    )
                        && spec_custody_witness_module_digest_nonzero(w)
                        && spec_custody_witness_spec_digest_nonzero(w)
                        && spec_custody_witness_pubkey_nonzero(w)
                        && spec_custody_witness_non_dev_ci_pubkey(w)
                        && spec_custody_witness_lms_verified(w)
                },
                Err(err) => {
                    !spec_wasm_t2_custody_valid(
                        module_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_nonzero,
                        is_dev_ci_pubkey,
                        lms_verified,
                    )
                        && (
                            (err == CoreWasmT2Error::ZeroModuleDigest && !module_digest_nonzero)
                            || (err == CoreWasmT2Error::ZeroSpecDigest
                                && module_digest_nonzero
                                && !spec_digest_nonzero)
                            || (err == CoreWasmT2Error::ZeroPubkeyDigest
                                && module_digest_nonzero
                                && spec_digest_nonzero
                                && !pubkey_nonzero)
                            || (err == CoreWasmT2Error::DevCiPubkeyForbidden
                                && module_digest_nonzero
                                && spec_digest_nonzero
                                && pubkey_nonzero
                                && is_dev_ci_pubkey)
                            || (err == CoreWasmT2Error::LmsSignatureNotVerified
                                && module_digest_nonzero
                                && spec_digest_nonzero
                                && pubkey_nonzero
                                && !is_dev_ci_pubkey
                                && !lms_verified)
                        )
                },
            },
    )
)]
pub fn verify_wasm_t2_custody(
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
) -> Result<VerifiedWasmT2CustodyWitness, CoreWasmT2Error> {
    if !module_digest_nonzero {
        return Err(CoreWasmT2Error::ZeroModuleDigest);
    }
    if !spec_digest_nonzero {
        return Err(CoreWasmT2Error::ZeroSpecDigest);
    }
    if !pubkey_nonzero {
        return Err(CoreWasmT2Error::ZeroPubkeyDigest);
    }
    if is_dev_ci_pubkey {
        return Err(CoreWasmT2Error::DevCiPubkeyForbidden);
    }
    if !lms_verified {
        return Err(CoreWasmT2Error::LmsSignatureNotVerified);
    }
    Ok(VerifiedWasmT2CustodyWitness {
        module_digest_nonzero,
        spec_digest_nonzero,
        pubkey_nonzero,
        non_dev_ci_pubkey: true,
        lms_verified,
    })
}

/// Verus-verified composed `T2_PORTABLE_BYTECODE` WASM admission gate and sealed witness minter.
///
/// Composes [`verify_wasm_t2_header`], [`verify_wasm_t2_disclosures`], and
/// [`verify_wasm_t2_custody`] into one sealed [`VerifiedWasmT2AdmitWitness`].
/// Proves bidirectionally that `Ok(VerifiedWasmT2AdmitWitness)` is returned IFF all three
/// gates pass simultaneously.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wasm_t2_admission_valid(
                bytes@,
                tier,
                disclosure_mask,
                module_digest_nonzero,
                spec_digest_nonzero,
                pubkey_nonzero,
                is_dev_ci_pubkey,
                lms_verified,
            ),
            match res {
                Ok(w) => {
                    spec_wasm_t2_admission_valid(
                        bytes@,
                        tier,
                        disclosure_mask,
                        module_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_nonzero,
                        is_dev_ci_pubkey,
                        lms_verified,
                    )
                        && spec_header_witness_module_len(spec_admit_witness_header(w))
                            == bytes@.len()
                        && spec_disclosure_witness_tier(spec_admit_witness_disclosures(w)) == tier
                        && spec_disclosure_witness_mask(spec_admit_witness_disclosures(w))
                            == disclosure_mask
                        && spec_disclosure_witness_required_mask(spec_admit_witness_disclosures(w))
                            == spec_required_disclosure_mask(tier)
                        && spec_custody_witness_module_digest_nonzero(spec_admit_witness_custody(w))
                        && spec_custody_witness_spec_digest_nonzero(spec_admit_witness_custody(w))
                        && spec_custody_witness_pubkey_nonzero(spec_admit_witness_custody(w))
                        && spec_custody_witness_non_dev_ci_pubkey(spec_admit_witness_custody(w))
                        && spec_custody_witness_lms_verified(spec_admit_witness_custody(w))
                },
                Err(err) => {
                    !spec_wasm_t2_admission_valid(
                        bytes@,
                        tier,
                        disclosure_mask,
                        module_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_nonzero,
                        is_dev_ci_pubkey,
                        lms_verified,
                    )
                        && (
                            (!spec_wasm_t2_header_valid(bytes@)
                                && (err == CoreWasmT2Error::ModuleTooShort
                                    || err == CoreWasmT2Error::ModuleTooLarge
                                    || err == CoreWasmT2Error::BadWasmMagic
                                    || err == CoreWasmT2Error::BadWasmVersion))
                            || (spec_wasm_t2_header_valid(bytes@)
                                && !spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
                                && (err == CoreWasmT2Error::InvalidExecutionTier
                                    || err == CoreWasmT2Error::MissingMandatoryResidualDisclosure))
                            || (spec_wasm_t2_header_valid(bytes@)
                                && spec_wasm_t2_disclosures_valid(tier, disclosure_mask)
                                && !spec_wasm_t2_custody_valid(
                                    module_digest_nonzero,
                                    spec_digest_nonzero,
                                    pubkey_nonzero,
                                    is_dev_ci_pubkey,
                                    lms_verified,
                                )
                                && (err == CoreWasmT2Error::ZeroModuleDigest
                                    || err == CoreWasmT2Error::ZeroSpecDigest
                                    || err == CoreWasmT2Error::ZeroPubkeyDigest
                                    || err == CoreWasmT2Error::DevCiPubkeyForbidden
                                    || err == CoreWasmT2Error::LmsSignatureNotVerified))
                        )
                },
            },
    )
)]
pub fn verify_wasm_t2_admission(
    bytes: &[u8],
    tier: u8,
    disclosure_mask: u32,
    module_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_nonzero: bool,
    is_dev_ci_pubkey: bool,
    lms_verified: bool,
) -> Result<VerifiedWasmT2AdmitWitness, CoreWasmT2Error> {
    let header = match verify_wasm_t2_header(bytes) {
        Ok(w) => w,
        Err(err) => return Err(err),
    };
    let disclosures = match verify_wasm_t2_disclosures(tier, disclosure_mask) {
        Ok(w) => w,
        Err(err) => return Err(err),
    };
    let custody = match verify_wasm_t2_custody(
        module_digest_nonzero,
        spec_digest_nonzero,
        pubkey_nonzero,
        is_dev_ci_pubkey,
        lms_verified,
    ) {
        Ok(w) => w,
        Err(err) => return Err(err),
    };
    Ok(VerifiedWasmT2AdmitWitness {
        header,
        disclosures,
        custody,
    })
}
