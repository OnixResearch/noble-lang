//! Verus-verified `#![no_std]` ELF64 `.so` Static W^X/PT_DYNAMIC Security,
//! Symbol/Padding-Gap Coverage, and Detached Envelope Custody Policy Core.
//!
//! Shifts Noble's ELF64 `.so` package audit invariants left into Verus SMT proofs:
//! - Static W^X & segment/dynamic security policy: exact single executable `PT_LOAD`
//!   (`exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD (1)`), W^X clean (`wx_clean`),
//!   no `PT_INTERP` (`!has_pt_interp`), non-executable `PT_GNU_STACK` (`!exec_gnu_stack`),
//!   zero `DT_NEEDED` dynamic dependencies (`dt_needed_count == 0`), and file-backed
//!   executable segment parity (`exec_memsz_eq_filesz`).
//! - Symbol coverage & padding-gap policy: strictly positive and bounded exported symbol
//!   count (`1 <= exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS (4096)`), exact
//!   100% verified symbol coverage (`verified_symbol_count == exported_symbol_count`),
//!   zero `SHN_ABS`/`STT_GNU_IFUNC` symbols (`!has_abs_or_ifunc`), bounded trailing
//!   padding (`trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES (63)`), and
//!   strictly zero unverified executable text bytes (`unverified_text_bytes == 0`).
//! - Detached envelope custody policy: non-zero `.so`, artifact, spec, and LMS public-key
//!   digests, verified SP 800-208 LMS signature (`lms_verified`), admitted package status
//!   (`admitted`), and disabled dynamic loading (`static_only_no_dlopen`).
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Required count of executable (`PF_X`) `PT_LOAD` segments in an audited ELF64 `.so` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF_SO_REQUIRED_EXEC_PT_LOAD: u64 = 1u64;

/// Maximum permitted trailing/inter-symbol alignment padding bytes in `PF_X` (`63`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF_SO_MAX_TRAILING_PADDING_BYTES: u64 = 63u64;

/// Maximum permitted exported dynamic symbol count in an audited ELF64 `.so` (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF_SO_MAX_EXPORTED_SYMBOLS: u64 = 4096u64;

/// Closed fail-closed error enum for ELF64 `.so` segment W^X security, symbol/padding-gap
/// coverage, and detached envelope custody verification checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreElfSoAuditError {
    WrongExecPtLoadCount,
    WritableExecSegment,
    ForbiddenPtInterp,
    ExecutableGnuStack,
    ForbiddenDtNeeded,
    ExecMemszFileszMismatch,
    ZeroExportedSymbols,
    TooManyExportedSymbols,
    SymbolVerificationGap,
    ForbiddenAbsOrIfuncSymbol,
    PaddingGapExceeded,
    UnverifiedTextNonZero,
    ZeroSoDigest,
    ZeroArtifactDigest,
    ZeroSpecDigest,
    ZeroPubkeyDigest,
    LmsNotVerified,
    PackageNotAdmitted,
    DynamicLoadNotDisabled,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_elf_so_segment_wx_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness;
/// let _forged = VerifiedElfSoWxWitness {
///     exec_pt_load_count: 1,
///     wx_clean: true,
///     dt_needed_count: 0,
///     static_no_interp: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness;
/// let _forged_wx_violation = VerifiedElfSoWxWitness {
///     exec_pt_load_count: 2,
///     wx_clean: false,
///     dt_needed_count: 3,
///     static_no_interp: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedElfSoWxWitness {
    exec_pt_load_count: u64,
    wx_clean: bool,
    dt_needed_count: u64,
    static_no_interp: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedElfSoWxWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_wx_witness_exec_pt_load_count(*self))
    )]
    pub const fn exec_pt_load_count(&self) -> u64 {
        self.exec_pt_load_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_wx_witness_wx_clean(*self))
    )]
    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_wx_witness_dt_needed_count(*self))
    )]
    pub const fn dt_needed_count(&self) -> u64 {
        self.dt_needed_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_wx_witness_static_no_interp(*self))
    )]
    pub const fn static_no_interp(&self) -> bool {
        self.static_no_interp
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_elf_so_symbol_gap_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness;
/// let _forged = VerifiedElfSoCoverageWitness {
///     exported_symbol_count: 4,
///     verified_symbol_count: 4,
///     trailing_padding_bytes: 16,
///     unverified_text_bytes: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness;
/// let _forged_gap = VerifiedElfSoCoverageWitness {
///     exported_symbol_count: 4,
///     verified_symbol_count: 2,
///     trailing_padding_bytes: 128,
///     unverified_text_bytes: 64,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedElfSoCoverageWitness {
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedElfSoCoverageWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_coverage_witness_exported_symbol_count(*self))
    )]
    pub const fn exported_symbol_count(&self) -> u64 {
        self.exported_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_coverage_witness_verified_symbol_count(*self))
    )]
    pub const fn verified_symbol_count(&self) -> u64 {
        self.verified_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_coverage_witness_trailing_padding_bytes(*self))
    )]
    pub const fn trailing_padding_bytes(&self) -> u64 {
        self.trailing_padding_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_coverage_witness_unverified_text_bytes(*self))
    )]
    pub const fn unverified_text_bytes(&self) -> u64 {
        self.unverified_text_bytes
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_elf_so_envelope_custody`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness;
/// let _forged = VerifiedElfSoCustodyWitness {
///     so_digest_nonzero: true,
///     artifact_digest_nonzero: true,
///     lms_verified: true,
///     static_only_no_dlopen: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness;
/// let _forged_unauthenticated = VerifiedElfSoCustodyWitness {
///     so_digest_nonzero: false,
///     artifact_digest_nonzero: false,
///     lms_verified: false,
///     static_only_no_dlopen: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedElfSoCustodyWitness {
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    lms_verified: bool,
    static_only_no_dlopen: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedElfSoCustodyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_custody_witness_so_digest_nonzero(*self))
    )]
    pub const fn so_digest_nonzero(&self) -> bool {
        self.so_digest_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_custody_witness_artifact_digest_nonzero(*self))
    )]
    pub const fn artifact_digest_nonzero(&self) -> bool {
        self.artifact_digest_nonzero
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_custody_witness_lms_verified(*self))
    )]
    pub const fn lms_verified(&self) -> bool {
        self.lms_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_elf_so_custody_witness_static_only_no_dlopen(*self))
    )]
    pub const fn static_only_no_dlopen(&self) -> bool {
        self.static_only_no_dlopen
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_elf_so_wx_witness_exec_pt_load_count(
    w: VerifiedElfSoWxWitness,
) -> u64 {
    w.exec_pt_load_count
}

pub closed spec fn spec_elf_so_wx_witness_wx_clean(w: VerifiedElfSoWxWitness) -> bool {
    w.wx_clean
}

pub closed spec fn spec_elf_so_wx_witness_dt_needed_count(w: VerifiedElfSoWxWitness) -> u64 {
    w.dt_needed_count
}

pub closed spec fn spec_elf_so_wx_witness_static_no_interp(w: VerifiedElfSoWxWitness) -> bool {
    w.static_no_interp
}

pub closed spec fn spec_elf_so_coverage_witness_exported_symbol_count(
    w: VerifiedElfSoCoverageWitness,
) -> u64 {
    w.exported_symbol_count
}

pub closed spec fn spec_elf_so_coverage_witness_verified_symbol_count(
    w: VerifiedElfSoCoverageWitness,
) -> u64 {
    w.verified_symbol_count
}

pub closed spec fn spec_elf_so_coverage_witness_trailing_padding_bytes(
    w: VerifiedElfSoCoverageWitness,
) -> u64 {
    w.trailing_padding_bytes
}

pub closed spec fn spec_elf_so_coverage_witness_unverified_text_bytes(
    w: VerifiedElfSoCoverageWitness,
) -> u64 {
    w.unverified_text_bytes
}

pub closed spec fn spec_elf_so_custody_witness_so_digest_nonzero(
    w: VerifiedElfSoCustodyWitness,
) -> bool {
    w.so_digest_nonzero
}

pub closed spec fn spec_elf_so_custody_witness_artifact_digest_nonzero(
    w: VerifiedElfSoCustodyWitness,
) -> bool {
    w.artifact_digest_nonzero
}

pub closed spec fn spec_elf_so_custody_witness_lms_verified(
    w: VerifiedElfSoCustodyWitness,
) -> bool {
    w.lms_verified
}

pub closed spec fn spec_elf_so_custody_witness_static_only_no_dlopen(
    w: VerifiedElfSoCustodyWitness,
) -> bool {
    w.static_only_no_dlopen
}

/// Complete ELF64 `.so` static W^X and `PT_DYNAMIC` security policy validity predicate.
pub open spec fn spec_elf_so_segment_wx_valid(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
) -> bool {
    exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
        && wx_clean
        && !has_pt_interp
        && !exec_gnu_stack
        && dt_needed_count == 0u64
        && exec_memsz_eq_filesz
}

/// Exported symbol count range predicate: `1 <= exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS`.
pub open spec fn spec_elf_so_exported_symbols_in_range(exported_symbol_count: u64) -> bool {
    exported_symbol_count >= 1u64 && exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS
}

/// Trailing padding bound predicate: `trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES`.
pub open spec fn spec_elf_so_padding_within_bound(trailing_padding_bytes: u64) -> bool {
    trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES
}

/// Complete ELF64 `.so` symbol coverage and padding-gap policy validity predicate.
pub open spec fn spec_elf_so_symbol_gap_valid(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
) -> bool {
    spec_elf_so_exported_symbols_in_range(exported_symbol_count)
        && verified_symbol_count == exported_symbol_count
        && !has_abs_or_ifunc
        && spec_elf_so_padding_within_bound(trailing_padding_bytes)
        && unverified_text_bytes == 0u64
}

/// Non-zero digest predicate across `.so`, artifact, spec, and LMS public-key digests.
pub open spec fn spec_elf_so_custody_digests_nonzero(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
) -> bool {
    so_digest_nonzero
        && artifact_digest_nonzero
        && spec_digest_nonzero
        && pubkey_digest_nonzero
}

/// Complete ELF64 `.so` detached envelope custody validity predicate.
pub open spec fn spec_elf_so_envelope_custody_valid(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
) -> bool {
    spec_elf_so_custody_digests_nonzero(
        so_digest_nonzero,
        artifact_digest_nonzero,
        spec_digest_nonzero,
        pubkey_digest_nonzero,
    )
        && lms_verified
        && admitted
        && static_only_no_dlopen
}

/// Universal refutation: any executable `PT_LOAD` count other than
/// `ELF_SO_REQUIRED_EXEC_PT_LOAD (1)` NEVER satisfies [`spec_elf_so_segment_wx_valid`]
/// and can NEVER mint [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_wrong_exec_pt_load_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        exec_pt_load_count != ELF_SO_REQUIRED_EXEC_PT_LOAD,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Universal refutation: any W^X violation (`!wx_clean`) NEVER satisfies
/// [`spec_elf_so_segment_wx_valid`] and can NEVER mint [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_writable_exec_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        !wx_clean,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Universal refutation: any ELF `.so` carrying `PT_INTERP` (`has_pt_interp == true`)
/// NEVER satisfies [`spec_elf_so_segment_wx_valid`] and can NEVER mint
/// [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_pt_interp_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        has_pt_interp,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Universal refutation: any executable `PT_GNU_STACK` (`exec_gnu_stack == true`)
/// NEVER satisfies [`spec_elf_so_segment_wx_valid`] and can NEVER mint
/// [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_exec_gnu_stack_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        exec_gnu_stack,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Universal refutation: any non-zero `DT_NEEDED` dependency count (`dt_needed_count != 0`)
/// NEVER satisfies [`spec_elf_so_segment_wx_valid`] and can NEVER mint
/// [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_dt_needed_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        dt_needed_count != 0u64,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Universal refutation: any `PF_X` segment with `p_memsz != p_filesz`
/// (`!exec_memsz_eq_filesz`) NEVER satisfies [`spec_elf_so_segment_wx_valid`] and can
/// NEVER mint [`VerifiedElfSoWxWitness`].
pub proof fn lemma_elf_so_wx_memsz_filesz_mismatch_rejected(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        !exec_memsz_eq_filesz,
    ensures
        !spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
{
}

/// Soundness extraction: a valid ELF64 `.so` segment W^X policy guarantees all 6 static
/// loader-view security invariants hold simultaneously.
pub proof fn lemma_elf_so_segment_wx_valid_implies_all_six_invariants(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
)
    requires
        spec_elf_so_segment_wx_valid(
            exec_pt_load_count,
            wx_clean,
            has_pt_interp,
            exec_gnu_stack,
            dt_needed_count,
            exec_memsz_eq_filesz,
        ),
    ensures
        exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD,
        wx_clean,
        !has_pt_interp,
        !exec_gnu_stack,
        dt_needed_count == 0u64,
        exec_memsz_eq_filesz,
{
}

/// Universal refutation: zero or oversized exported symbol counts
/// (`exported_symbol_count == 0 || exported_symbol_count > ELF_SO_MAX_EXPORTED_SYMBOLS`)
/// NEVER satisfy [`spec_elf_so_symbol_gap_valid`] and can NEVER mint
/// [`VerifiedElfSoCoverageWitness`].
pub proof fn lemma_elf_so_coverage_invalid_exported_count_rejected(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        exported_symbol_count == 0u64 || exported_symbol_count > ELF_SO_MAX_EXPORTED_SYMBOLS,
    ensures
        !spec_elf_so_exported_symbols_in_range(exported_symbol_count),
        !spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Universal refutation: any mismatch between verified and exported symbol counts
/// (`verified_symbol_count != exported_symbol_count`) NEVER satisfies
/// [`spec_elf_so_symbol_gap_valid`] and can NEVER mint [`VerifiedElfSoCoverageWitness`].
pub proof fn lemma_elf_so_coverage_symbol_gap_rejected(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        verified_symbol_count != exported_symbol_count,
    ensures
        !spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Universal refutation: any `SHN_ABS` or `STT_GNU_IFUNC` symbol (`has_abs_or_ifunc == true`)
/// NEVER satisfies [`spec_elf_so_symbol_gap_valid`] and can NEVER mint
/// [`VerifiedElfSoCoverageWitness`].
pub proof fn lemma_elf_so_coverage_abs_or_ifunc_rejected(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        has_abs_or_ifunc,
    ensures
        !spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Universal refutation: any trailing padding exceeding `ELF_SO_MAX_TRAILING_PADDING_BYTES (63)`
/// NEVER satisfies [`spec_elf_so_symbol_gap_valid`] and can NEVER mint
/// [`VerifiedElfSoCoverageWitness`].
pub proof fn lemma_elf_so_coverage_padding_gap_exceeded_rejected(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        trailing_padding_bytes > ELF_SO_MAX_TRAILING_PADDING_BYTES,
    ensures
        !spec_elf_so_padding_within_bound(trailing_padding_bytes),
        !spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Universal refutation: any non-zero unverified executable text (`unverified_text_bytes != 0`)
/// NEVER satisfies [`spec_elf_so_symbol_gap_valid`] and can NEVER mint
/// [`VerifiedElfSoCoverageWitness`].
pub proof fn lemma_elf_so_coverage_unverified_text_nonzero_rejected(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        unverified_text_bytes != 0u64,
    ensures
        !spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Soundness extraction: a valid ELF64 `.so` symbol coverage and padding-gap policy
/// guarantees bounded positive exported symbols, 100% verified symbol parity, zero
/// `SHN_ABS`/`STT_GNU_IFUNC`, bounded padding (`<= 63`), and strictly zero unverified text.
pub proof fn lemma_elf_so_symbol_gap_valid_implies_full_zero_gap_coverage(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        spec_elf_so_symbol_gap_valid(
            exported_symbol_count,
            verified_symbol_count,
            has_abs_or_ifunc,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
    ensures
        1u64 <= exported_symbol_count && exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS,
        verified_symbol_count == exported_symbol_count,
        verified_symbol_count >= 1u64,
        !has_abs_or_ifunc,
        trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES,
        unverified_text_bytes == 0u64,
{
}

/// Universal refutation: if ANY of the 4 mandatory digests (`.so`, artifact, spec, pubkey)
/// is zero, [`spec_elf_so_envelope_custody_valid`] NEVER holds and
/// [`VerifiedElfSoCustodyWitness`] can NEVER be minted.
pub proof fn lemma_elf_so_custody_zero_digest_rejected(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
)
    requires
        !so_digest_nonzero
            || !artifact_digest_nonzero
            || !spec_digest_nonzero
            || !pubkey_digest_nonzero,
    ensures
        !spec_elf_so_custody_digests_nonzero(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
        ),
        !spec_elf_so_envelope_custody_valid(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
            lms_verified,
            admitted,
            static_only_no_dlopen,
        ),
{
}

/// Universal refutation: any unverified LMS signature (`!lms_verified`) NEVER satisfies
/// [`spec_elf_so_envelope_custody_valid`] and can NEVER mint [`VerifiedElfSoCustodyWitness`].
pub proof fn lemma_elf_so_custody_lms_unverified_rejected(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
)
    requires
        !lms_verified,
    ensures
        !spec_elf_so_envelope_custody_valid(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
            lms_verified,
            admitted,
            static_only_no_dlopen,
        ),
{
}

/// Universal refutation: any unadmitted package (`!admitted`) NEVER satisfies
/// [`spec_elf_so_envelope_custody_valid`] and can NEVER mint [`VerifiedElfSoCustodyWitness`].
pub proof fn lemma_elf_so_custody_not_admitted_rejected(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
)
    requires
        !admitted,
    ensures
        !spec_elf_so_envelope_custody_valid(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
            lms_verified,
            admitted,
            static_only_no_dlopen,
        ),
{
}

/// Universal refutation: any envelope permitting dynamic `dlopen` loading
/// (`!static_only_no_dlopen`) NEVER satisfies [`spec_elf_so_envelope_custody_valid`]
/// and can NEVER mint [`VerifiedElfSoCustodyWitness`].
pub proof fn lemma_elf_so_custody_dynamic_load_not_disabled_rejected(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
)
    requires
        !static_only_no_dlopen,
    ensures
        !spec_elf_so_envelope_custody_valid(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
            lms_verified,
            admitted,
            static_only_no_dlopen,
        ),
{
}

/// Soundness extraction: a valid ELF64 `.so` detached envelope custody policy guarantees
/// all 7 cryptographic, admission, and static-only custody invariants hold simultaneously.
pub proof fn lemma_elf_so_envelope_custody_valid_implies_all_seven_invariants(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
)
    requires
        spec_elf_so_envelope_custody_valid(
            so_digest_nonzero,
            artifact_digest_nonzero,
            spec_digest_nonzero,
            pubkey_digest_nonzero,
            lms_verified,
            admitted,
            static_only_no_dlopen,
        ),
    ensures
        so_digest_nonzero,
        artifact_digest_nonzero,
        spec_digest_nonzero,
        pubkey_digest_nonzero,
        lms_verified,
        admitted,
        static_only_no_dlopen,
{
}

} // verus!

/// Verus-verified ELF64 `.so` static W^X and `PT_DYNAMIC` security policy validator and
/// witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedElfSoWxWitness)` is returned IFF:
/// 1. `exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD (1)`,
/// 2. `wx_clean == true`,
/// 3. `has_pt_interp == false`,
/// 4. `exec_gnu_stack == false`,
/// 5. `dt_needed_count == 0`, AND
/// 6. `exec_memsz_eq_filesz == true`.
///
/// Fails closed with the exact deterministic [`CoreElfSoAuditError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_elf_so_segment_wx_valid(
                exec_pt_load_count,
                wx_clean,
                has_pt_interp,
                exec_gnu_stack,
                dt_needed_count,
                exec_memsz_eq_filesz,
            ),
            match res {
                Ok(w) => {
                    spec_elf_so_segment_wx_valid(
                        exec_pt_load_count,
                        wx_clean,
                        has_pt_interp,
                        exec_gnu_stack,
                        dt_needed_count,
                        exec_memsz_eq_filesz,
                    )
                        && spec_elf_so_wx_witness_exec_pt_load_count(w)
                            == ELF_SO_REQUIRED_EXEC_PT_LOAD
                        && spec_elf_so_wx_witness_wx_clean(w)
                        && spec_elf_so_wx_witness_dt_needed_count(w) == 0u64
                        && spec_elf_so_wx_witness_static_no_interp(w)
                },
                Err(err) => {
                    !spec_elf_so_segment_wx_valid(
                        exec_pt_load_count,
                        wx_clean,
                        has_pt_interp,
                        exec_gnu_stack,
                        dt_needed_count,
                        exec_memsz_eq_filesz,
                    )
                        && (
                            (err == CoreElfSoAuditError::WrongExecPtLoadCount
                                && exec_pt_load_count != ELF_SO_REQUIRED_EXEC_PT_LOAD)
                            || (err == CoreElfSoAuditError::WritableExecSegment
                                && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
                                && !wx_clean)
                            || (err == CoreElfSoAuditError::ForbiddenPtInterp
                                && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
                                && wx_clean
                                && has_pt_interp)
                            || (err == CoreElfSoAuditError::ExecutableGnuStack
                                && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
                                && wx_clean
                                && !has_pt_interp
                                && exec_gnu_stack)
                            || (err == CoreElfSoAuditError::ForbiddenDtNeeded
                                && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
                                && wx_clean
                                && !has_pt_interp
                                && !exec_gnu_stack
                                && dt_needed_count != 0u64)
                            || (err == CoreElfSoAuditError::ExecMemszFileszMismatch
                                && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
                                && wx_clean
                                && !has_pt_interp
                                && !exec_gnu_stack
                                && dt_needed_count == 0u64
                                && !exec_memsz_eq_filesz)
                        )
                },
            },
    )
)]
pub fn verify_elf_so_segment_wx_policy(
    exec_pt_load_count: u64,
    wx_clean: bool,
    has_pt_interp: bool,
    exec_gnu_stack: bool,
    dt_needed_count: u64,
    exec_memsz_eq_filesz: bool,
) -> Result<VerifiedElfSoWxWitness, CoreElfSoAuditError> {
    if exec_pt_load_count != ELF_SO_REQUIRED_EXEC_PT_LOAD {
        return Err(CoreElfSoAuditError::WrongExecPtLoadCount);
    }
    if !wx_clean {
        return Err(CoreElfSoAuditError::WritableExecSegment);
    }
    if has_pt_interp {
        return Err(CoreElfSoAuditError::ForbiddenPtInterp);
    }
    if exec_gnu_stack {
        return Err(CoreElfSoAuditError::ExecutableGnuStack);
    }
    if dt_needed_count != 0u64 {
        return Err(CoreElfSoAuditError::ForbiddenDtNeeded);
    }
    if !exec_memsz_eq_filesz {
        return Err(CoreElfSoAuditError::ExecMemszFileszMismatch);
    }
    Ok(VerifiedElfSoWxWitness {
        exec_pt_load_count,
        wx_clean,
        dt_needed_count,
        static_no_interp: !has_pt_interp,
    })
}

/// Verus-verified ELF64 `.so` symbol coverage and padding-gap policy validator and
/// witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedElfSoCoverageWitness)` is returned IFF:
/// 1. `1 <= exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS (4096)`,
/// 2. `verified_symbol_count == exported_symbol_count`,
/// 3. `has_abs_or_ifunc == false`,
/// 4. `trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES (63)`, AND
/// 5. `unverified_text_bytes == 0`.
///
/// Fails closed with the exact deterministic [`CoreElfSoAuditError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_elf_so_symbol_gap_valid(
                exported_symbol_count,
                verified_symbol_count,
                has_abs_or_ifunc,
                trailing_padding_bytes,
                unverified_text_bytes,
            ),
            match res {
                Ok(w) => {
                    spec_elf_so_symbol_gap_valid(
                        exported_symbol_count,
                        verified_symbol_count,
                        has_abs_or_ifunc,
                        trailing_padding_bytes,
                        unverified_text_bytes,
                    )
                        && spec_elf_so_coverage_witness_exported_symbol_count(w)
                            == exported_symbol_count
                        && spec_elf_so_coverage_witness_exported_symbol_count(w) >= 1u64
                        && spec_elf_so_coverage_witness_exported_symbol_count(w)
                            <= ELF_SO_MAX_EXPORTED_SYMBOLS
                        && spec_elf_so_coverage_witness_verified_symbol_count(w)
                            == verified_symbol_count
                        && spec_elf_so_coverage_witness_verified_symbol_count(w)
                            == spec_elf_so_coverage_witness_exported_symbol_count(w)
                        && spec_elf_so_coverage_witness_trailing_padding_bytes(w)
                            == trailing_padding_bytes
                        && spec_elf_so_coverage_witness_trailing_padding_bytes(w)
                            <= ELF_SO_MAX_TRAILING_PADDING_BYTES
                        && spec_elf_so_coverage_witness_unverified_text_bytes(w) == 0u64
                },
                Err(err) => {
                    !spec_elf_so_symbol_gap_valid(
                        exported_symbol_count,
                        verified_symbol_count,
                        has_abs_or_ifunc,
                        trailing_padding_bytes,
                        unverified_text_bytes,
                    )
                        && (
                            (err == CoreElfSoAuditError::ZeroExportedSymbols
                                && exported_symbol_count == 0u64)
                            || (err == CoreElfSoAuditError::TooManyExportedSymbols
                                && exported_symbol_count > ELF_SO_MAX_EXPORTED_SYMBOLS)
                            || (err == CoreElfSoAuditError::SymbolVerificationGap
                                && spec_elf_so_exported_symbols_in_range(exported_symbol_count)
                                && verified_symbol_count != exported_symbol_count)
                            || (err == CoreElfSoAuditError::ForbiddenAbsOrIfuncSymbol
                                && spec_elf_so_exported_symbols_in_range(exported_symbol_count)
                                && verified_symbol_count == exported_symbol_count
                                && has_abs_or_ifunc)
                            || (err == CoreElfSoAuditError::PaddingGapExceeded
                                && spec_elf_so_exported_symbols_in_range(exported_symbol_count)
                                && verified_symbol_count == exported_symbol_count
                                && !has_abs_or_ifunc
                                && trailing_padding_bytes > ELF_SO_MAX_TRAILING_PADDING_BYTES)
                            || (err == CoreElfSoAuditError::UnverifiedTextNonZero
                                && spec_elf_so_exported_symbols_in_range(exported_symbol_count)
                                && verified_symbol_count == exported_symbol_count
                                && !has_abs_or_ifunc
                                && spec_elf_so_padding_within_bound(trailing_padding_bytes)
                                && unverified_text_bytes != 0u64)
                        )
                },
            },
    )
)]
pub fn verify_elf_so_symbol_gap_policy(
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    has_abs_or_ifunc: bool,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
) -> Result<VerifiedElfSoCoverageWitness, CoreElfSoAuditError> {
    if exported_symbol_count == 0u64 {
        return Err(CoreElfSoAuditError::ZeroExportedSymbols);
    }
    if exported_symbol_count > ELF_SO_MAX_EXPORTED_SYMBOLS {
        return Err(CoreElfSoAuditError::TooManyExportedSymbols);
    }
    if verified_symbol_count != exported_symbol_count {
        return Err(CoreElfSoAuditError::SymbolVerificationGap);
    }
    if has_abs_or_ifunc {
        return Err(CoreElfSoAuditError::ForbiddenAbsOrIfuncSymbol);
    }
    if trailing_padding_bytes > ELF_SO_MAX_TRAILING_PADDING_BYTES {
        return Err(CoreElfSoAuditError::PaddingGapExceeded);
    }
    if unverified_text_bytes != 0u64 {
        return Err(CoreElfSoAuditError::UnverifiedTextNonZero);
    }
    Ok(VerifiedElfSoCoverageWitness {
        exported_symbol_count,
        verified_symbol_count,
        trailing_padding_bytes,
        unverified_text_bytes,
    })
}

/// Verus-verified ELF64 `.so` detached envelope custody validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedElfSoCustodyWitness)` is returned IFF:
/// 1. All 4 digests (`.so`, artifact, spec, LMS public key) are non-zero,
/// 2. `lms_verified == true`,
/// 3. `admitted == true`, AND
/// 4. `static_only_no_dlopen == true`.
///
/// Fails closed with the exact deterministic [`CoreElfSoAuditError`] variant for the first
/// violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_elf_so_envelope_custody_valid(
                so_digest_nonzero,
                artifact_digest_nonzero,
                spec_digest_nonzero,
                pubkey_digest_nonzero,
                lms_verified,
                admitted,
                static_only_no_dlopen,
            ),
            match res {
                Ok(w) => {
                    spec_elf_so_envelope_custody_valid(
                        so_digest_nonzero,
                        artifact_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_digest_nonzero,
                        lms_verified,
                        admitted,
                        static_only_no_dlopen,
                    )
                        && spec_elf_so_custody_witness_so_digest_nonzero(w)
                        && spec_elf_so_custody_witness_artifact_digest_nonzero(w)
                        && spec_elf_so_custody_witness_lms_verified(w)
                        && spec_elf_so_custody_witness_static_only_no_dlopen(w)
                },
                Err(err) => {
                    !spec_elf_so_envelope_custody_valid(
                        so_digest_nonzero,
                        artifact_digest_nonzero,
                        spec_digest_nonzero,
                        pubkey_digest_nonzero,
                        lms_verified,
                        admitted,
                        static_only_no_dlopen,
                    )
                        && (
                            (err == CoreElfSoAuditError::ZeroSoDigest && !so_digest_nonzero)
                            || (err == CoreElfSoAuditError::ZeroArtifactDigest
                                && so_digest_nonzero
                                && !artifact_digest_nonzero)
                            || (err == CoreElfSoAuditError::ZeroSpecDigest
                                && so_digest_nonzero
                                && artifact_digest_nonzero
                                && !spec_digest_nonzero)
                            || (err == CoreElfSoAuditError::ZeroPubkeyDigest
                                && so_digest_nonzero
                                && artifact_digest_nonzero
                                && spec_digest_nonzero
                                && !pubkey_digest_nonzero)
                            || (err == CoreElfSoAuditError::LmsNotVerified
                                && spec_elf_so_custody_digests_nonzero(
                                    so_digest_nonzero,
                                    artifact_digest_nonzero,
                                    spec_digest_nonzero,
                                    pubkey_digest_nonzero,
                                )
                                && !lms_verified)
                            || (err == CoreElfSoAuditError::PackageNotAdmitted
                                && spec_elf_so_custody_digests_nonzero(
                                    so_digest_nonzero,
                                    artifact_digest_nonzero,
                                    spec_digest_nonzero,
                                    pubkey_digest_nonzero,
                                )
                                && lms_verified
                                && !admitted)
                            || (err == CoreElfSoAuditError::DynamicLoadNotDisabled
                                && spec_elf_so_custody_digests_nonzero(
                                    so_digest_nonzero,
                                    artifact_digest_nonzero,
                                    spec_digest_nonzero,
                                    pubkey_digest_nonzero,
                                )
                                && lms_verified
                                && admitted
                                && !static_only_no_dlopen)
                        )
                },
            },
    )
)]
pub fn verify_elf_so_envelope_custody(
    so_digest_nonzero: bool,
    artifact_digest_nonzero: bool,
    spec_digest_nonzero: bool,
    pubkey_digest_nonzero: bool,
    lms_verified: bool,
    admitted: bool,
    static_only_no_dlopen: bool,
) -> Result<VerifiedElfSoCustodyWitness, CoreElfSoAuditError> {
    if !so_digest_nonzero {
        return Err(CoreElfSoAuditError::ZeroSoDigest);
    }
    if !artifact_digest_nonzero {
        return Err(CoreElfSoAuditError::ZeroArtifactDigest);
    }
    if !spec_digest_nonzero {
        return Err(CoreElfSoAuditError::ZeroSpecDigest);
    }
    if !pubkey_digest_nonzero {
        return Err(CoreElfSoAuditError::ZeroPubkeyDigest);
    }
    if !lms_verified {
        return Err(CoreElfSoAuditError::LmsNotVerified);
    }
    if !admitted {
        return Err(CoreElfSoAuditError::PackageNotAdmitted);
    }
    if !static_only_no_dlopen {
        return Err(CoreElfSoAuditError::DynamicLoadNotDisabled);
    }
    Ok(VerifiedElfSoCustodyWitness {
        so_digest_nonzero,
        artifact_digest_nonzero,
        lms_verified,
        static_only_no_dlopen,
    })
}
