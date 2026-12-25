//! Verus-verified `#![no_std]` `.npkg` v3 W^X Seal Preconditions, Host-ISA Matching,
//! Executable Symbol Bounds, and Post-Seal RX Digest Parity Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Minimum supported hardware W^X page granularity (`4096` bytes = 4 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MIN_SEAL_PAGE_SIZE: usize = 4096usize;

/// Fixed byte length of a BLAKE3-256 executable image digest (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SEAL_DIGEST_BYTES: usize = 32usize;

/// Closed fail-closed error enum for `.npkg` v3 W^X seal preconditions,
/// executable symbol bounds, and post-seal RX digest parity checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3SealCoreError {
    MissingProofAdmission,
    HostIsaMismatch,
    InvalidMaxExecBytes,
    EmptyExecImage,
    ExecExceedsMaxBytes,
    PageSizeBelowMin,
    PageSizeNotPowerOfTwo,
    AlignedLenOverflow,
    PreSealDigestMismatch,
    EmptySymbol,
    SymbolEndOverflow,
    SymbolOutOfExecBounds,
    PostSealDigestMismatch,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_v3_seal_preconditions`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::npkg_v3_seal_core::VerifiedSealPreconditionWitness;
/// let _forged = VerifiedSealPreconditionWitness {
///     host_isa_id: 62,
///     exec_len: 64,
///     max_exec_bytes: 4096,
///     page_size: 4096,
///     aligned_len: 4096,
///     digest: [0u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSealPreconditionWitness {
    host_isa_id: u16,
    exec_len: usize,
    max_exec_bytes: usize,
    page_size: usize,
    aligned_len: usize,
    digest: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSealPreconditionWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_host_isa_id(*self)))]
    pub const fn host_isa_id(&self) -> u16 {
        self.host_isa_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_exec_len(*self)))]
    pub const fn exec_len(&self) -> usize {
        self.exec_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_max_exec_bytes(*self)))]
    pub const fn max_exec_bytes(&self) -> usize {
        self.max_exec_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_page_size(*self)))]
    pub const fn page_size(&self) -> usize {
        self.page_size
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_aligned_len(*self)))]
    pub const fn aligned_len(&self) -> usize {
        self.aligned_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_seal_witness_digest(*self)))]
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_seal_witness_host_isa_id(w: VerifiedSealPreconditionWitness) -> u16 {
    w.host_isa_id
}

pub closed spec fn spec_seal_witness_exec_len(w: VerifiedSealPreconditionWitness) -> usize {
    w.exec_len
}

pub closed spec fn spec_seal_witness_max_exec_bytes(w: VerifiedSealPreconditionWitness) -> usize {
    w.max_exec_bytes
}

pub closed spec fn spec_seal_witness_page_size(w: VerifiedSealPreconditionWitness) -> usize {
    w.page_size
}

pub closed spec fn spec_seal_witness_aligned_len(w: VerifiedSealPreconditionWitness) -> usize {
    w.aligned_len
}

pub closed spec fn spec_seal_witness_digest(w: VerifiedSealPreconditionWitness) -> [u8; 32] {
    w.digest
}

/// Exact hardware W^X page-size predicate: `page_size >= 4096` and power of two
/// (`(page_size & (page_size - 1)) == 0`).
pub open spec fn spec_is_valid_seal_page_size(page_size: usize) -> bool {
    page_size >= MIN_SEAL_PAGE_SIZE && (page_size & sub(page_size, 1usize)) == 0usize
}

/// Exact mathematical ceiling-multiple page allocation for `exec_len` bytes at `page_size`.
pub open spec fn spec_round_up_to_page(exec_len: int, page_size: int) -> int {
    if page_size <= 0 {
        0
    } else if exec_len % page_size == 0 {
        exec_len
    } else {
        exec_len + (page_size - (exec_len % page_size))
    }
}

/// Complete `.npkg` v3 W^X seal precondition validity predicate:
/// 1. Proof admission has succeeded (`has_proof_admission == true`),
/// 2. Slice ISA matches host ISA (`host_isa_id == slice_isa_id`),
/// 3. Non-empty executable image bounded by positive `max_exec_bytes`
///    (`0 < exec_len <= max_exec_bytes`),
/// 4. Valid power-of-two hardware page size `>= 4096`,
/// 5. Rounded-up page allocation `aligned_len = spec_round_up_to_page(exec_len, page_size)`
///    fits in `usize` without overflow,
/// 6. Byte-exact 32-byte digest match (`expected_digest@ == observed_digest@`).
pub open spec fn spec_npkg_v3_seal_preconditions_valid(
    host_isa_id: u16,
    slice_isa_id: u16,
    exec_len: usize,
    max_exec_bytes: usize,
    page_size: usize,
    expected_digest: [u8; 32],
    observed_digest: [u8; 32],
    has_proof_admission: bool,
) -> bool {
    has_proof_admission
        && host_isa_id == slice_isa_id
        && max_exec_bytes > 0usize
        && exec_len > 0usize
        && exec_len <= max_exec_bytes
        && spec_is_valid_seal_page_size(page_size)
        && spec_round_up_to_page(exec_len as int, page_size as int) <= usize::MAX as int
        && expected_digest@ == observed_digest@
}

/// Exact half-open byte interval membership `lo <= addr < hi` in mathematical integers.
pub open spec fn spec_in_exec_span(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Exact `.npkg` v3 symbol bounds predicate within an executable image of length `exec_len`:
/// non-empty symbol (`sym_len > 0`) and non-overflowing `sym_off + sym_len <= exec_len`.
pub open spec fn spec_npkg_v3_symbol_in_exec_bounds(
    sym_off: usize,
    sym_len: usize,
    exec_len: usize,
) -> bool {
    sym_len > 0usize
        && (sym_off as int) + (sym_len as int) <= usize::MAX as int
        && (sym_off as int) + (sym_len as int) <= exec_len as int
}

/// Exact post-seal RX digest parity predicate: both digests are 32 bytes and byte-for-byte equal.
pub open spec fn spec_sealed_rx_digest_parity(
    expected_digest: Seq<u8>,
    sealed_digest: Seq<u8>,
) -> bool {
    expected_digest.len() == SEAL_DIGEST_BYTES as int
        && sealed_digest.len() == SEAL_DIGEST_BYTES as int
        && expected_digest == sealed_digest
}

/// Exact Euclidean arithmetic properties of [`spec_round_up_to_page`]:
/// `exec_len <= aligned < exec_len + page_size` and `aligned % page_size == 0`.
proof fn lemma_round_up_to_page_exact(exec_len: int, page_size: int)
    requires
        exec_len > 0,
        page_size >= MIN_SEAL_PAGE_SIZE as int,
    ensures
        spec_round_up_to_page(exec_len, page_size) >= exec_len,
        spec_round_up_to_page(exec_len, page_size) < exec_len + page_size,
        spec_round_up_to_page(exec_len, page_size) % page_size == 0,
        spec_round_up_to_page(exec_len, page_size) >= page_size,
{
    let r = exec_len % page_size;
    let aligned = spec_round_up_to_page(exec_len, page_size);
    if r == 0 {
        assert(aligned == exec_len);
        assert(aligned % page_size == 0);
        assert(aligned >= page_size) by (nonlinear_arith)
            requires
                exec_len > 0,
                page_size >= 4096,
                exec_len % page_size == 0,
                aligned == exec_len,
        ;
    } else {
        assert(0 < r && r < page_size) by (nonlinear_arith)
            requires
                exec_len > 0,
                page_size >= 4096,
                r == exec_len % page_size,
                r != 0,
        ;
        assert(aligned == exec_len + (page_size - r));
        assert(aligned % page_size == 0) by (nonlinear_arith)
            requires
                exec_len > 0,
                page_size >= 4096,
                r == exec_len % page_size,
                0 < r && r < page_size,
                aligned == exec_len + (page_size - r),
        ;
        assert(aligned >= page_size) by (nonlinear_arith)
            requires
                exec_len > 0,
                page_size >= 4096,
                r == exec_len % page_size,
                0 < r && r < page_size,
                aligned == exec_len + (page_size - r),
        ;
    }
}

/// Constructive refutation: any cross-ISA slice (`host_isa_id != slice_isa_id`)
/// NEVER satisfies `spec_npkg_v3_seal_preconditions_valid` and can NEVER mint
/// `VerifiedSealPreconditionWitness`.
pub proof fn lemma_seal_wrong_host_isa_rejected(
    host_isa_id: u16,
    slice_isa_id: u16,
    exec_len: usize,
    max_exec_bytes: usize,
    page_size: usize,
    expected_digest: [u8; 32],
    observed_digest: [u8; 32],
    has_proof_admission: bool,
)
    requires
        host_isa_id != slice_isa_id,
    ensures
        !spec_npkg_v3_seal_preconditions_valid(
            host_isa_id,
            slice_isa_id,
            exec_len,
            max_exec_bytes,
            page_size,
            expected_digest,
            observed_digest,
            has_proof_admission,
        ),
{
}

/// Constructive refutation: any unadmitted image (`!has_proof_admission`), zero-length
/// executable image (`exec_len == 0`), zero cap (`max_exec_bytes == 0`), or over-cap
/// image (`exec_len > max_exec_bytes`) NEVER satisfies `spec_npkg_v3_seal_preconditions_valid`
/// and can NEVER mint `VerifiedSealPreconditionWitness`.
pub proof fn lemma_seal_unadmitted_or_zero_len_rejected(
    host_isa_id: u16,
    slice_isa_id: u16,
    exec_len: usize,
    max_exec_bytes: usize,
    page_size: usize,
    expected_digest: [u8; 32],
    observed_digest: [u8; 32],
    has_proof_admission: bool,
)
    requires
        !has_proof_admission
            || exec_len == 0usize
            || max_exec_bytes == 0usize
            || exec_len > max_exec_bytes,
    ensures
        !spec_npkg_v3_seal_preconditions_valid(
            host_isa_id,
            slice_isa_id,
            exec_len,
            max_exec_bytes,
            page_size,
            expected_digest,
            observed_digest,
            has_proof_admission,
        ),
{
}

/// Constructive refutation: any zero-length symbol (`sym_len == 0`), overflowing span
/// (`sym_off + sym_len > usize::MAX`), or out-of-bounds span (`sym_off + sym_len > exec_len`)
/// NEVER satisfies `spec_npkg_v3_symbol_in_exec_bounds`.
pub proof fn lemma_seal_symbol_oob_rejected(
    sym_off: usize,
    sym_len: usize,
    exec_len: usize,
)
    requires
        sym_len == 0usize
            || (sym_off as int) + (sym_len as int) > usize::MAX as int
            || (sym_off as int) + (sym_len as int) > exec_len as int,
    ensures
        !spec_npkg_v3_symbol_in_exec_bounds(sym_off, sym_len, exec_len),
{
}

/// Constructive refutation: any single-byte tamper at index `tamper_idx` (`0 <= tamper_idx < 32`)
/// between `expected_digest` and `sealed_digest` ALWAYS violates `spec_sealed_rx_digest_parity`,
/// forcing `verify_sealed_rx_digest_parity` to fail closed with `PostSealDigestMismatch`.
pub proof fn lemma_seal_post_digest_tamper_rejected(
    expected_digest: Seq<u8>,
    sealed_digest: Seq<u8>,
    tamper_idx: int,
)
    requires
        expected_digest.len() == SEAL_DIGEST_BYTES as int,
        sealed_digest.len() == SEAL_DIGEST_BYTES as int,
        0 <= tamper_idx < SEAL_DIGEST_BYTES as int,
        expected_digest[tamper_idx] != sealed_digest[tamper_idx],
    ensures
        !spec_sealed_rx_digest_parity(expected_digest, sealed_digest),
        expected_digest != sealed_digest,
{
    if expected_digest == sealed_digest {
        assert(expected_digest[tamper_idx] == sealed_digest[tamper_idx]);
        assert(false);
    }
}

} // verus!

/// Exact 32-byte digest equality checker (`res <==> a@ == b@`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a@ == b@),
            res <==> (forall|k: int| 0 <= k < 32 ==> #[trigger] a@[k] == b@[k]),
            !res ==> (exists|k: int| 0 <= k < 32 && #[trigger] a@[k] != b@[k]),
    )
)]
pub fn seal_digest_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
            forall|k: int| #![trigger a@[k], b@[k]] 0 <= k < i as int ==> a@[k] == b@[k],
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if a[i] != b[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(0 <= idx < 32 && a@[idx] != b@[idx]);
            }
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Verus-verified `.npkg` v3 W^X seal precondition validator.
///
/// Proves bidirectionally that `Ok(VerifiedSealPreconditionWitness)` is minted IFF:
/// 1. `has_proof_admission == true`,
/// 2. `host_isa_id == slice_isa_id` (zero cross-ISA exec confusion),
/// 3. `0 < exec_len <= max_exec_bytes`,
/// 4. `page_size >= 4096` and `(page_size & (page_size - 1)) == 0`,
/// 5. Checked rounded-up page allocation `aligned_len >= exec_len` fits in `usize`
///    with `aligned_len % page_size == 0` and `aligned_len < exec_len + page_size`,
/// 6. Byte-exact 32-byte digest match `expected_digest == observed_digest`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_v3_seal_preconditions_valid(
                host_isa_id,
                slice_isa_id,
                exec_len,
                max_exec_bytes,
                page_size,
                expected_digest,
                observed_digest,
                has_proof_admission,
            ),
            match res {
                Ok(w) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > 0usize
                        && exec_len <= max_exec_bytes
                        && spec_is_valid_seal_page_size(page_size)
                        && expected_digest@ == observed_digest@
                        && (forall|k: int|
                            0 <= k < 32 ==> #[trigger] expected_digest@[k] == observed_digest@[k])
                        && spec_seal_witness_host_isa_id(w) == host_isa_id
                        && spec_seal_witness_host_isa_id(w) == slice_isa_id
                        && spec_seal_witness_exec_len(w) == exec_len
                        && spec_seal_witness_max_exec_bytes(w) == max_exec_bytes
                        && spec_seal_witness_page_size(w) == page_size
                        && spec_seal_witness_aligned_len(w) as int
                            == spec_round_up_to_page(exec_len as int, page_size as int)
                        && spec_seal_witness_aligned_len(w) >= exec_len
                        && (spec_seal_witness_aligned_len(w) as int)
                            < (exec_len as int) + (page_size as int)
                        && (spec_seal_witness_aligned_len(w) as int) % (page_size as int) == 0
                        && spec_seal_witness_digest(w) == expected_digest
                        && spec_seal_witness_digest(w)@ == observed_digest@
                },
                Err(NpkgV3SealCoreError::MissingProofAdmission) => !has_proof_admission,
                Err(NpkgV3SealCoreError::HostIsaMismatch) => {
                    has_proof_admission && host_isa_id != slice_isa_id
                },
                Err(NpkgV3SealCoreError::InvalidMaxExecBytes) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes == 0usize
                },
                Err(NpkgV3SealCoreError::EmptyExecImage) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len == 0usize
                },
                Err(NpkgV3SealCoreError::ExecExceedsMaxBytes) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > max_exec_bytes
                },
                Err(NpkgV3SealCoreError::PageSizeBelowMin) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > 0usize
                        && exec_len <= max_exec_bytes
                        && page_size < MIN_SEAL_PAGE_SIZE
                },
                Err(NpkgV3SealCoreError::PageSizeNotPowerOfTwo) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > 0usize
                        && exec_len <= max_exec_bytes
                        && page_size >= MIN_SEAL_PAGE_SIZE
                        && !spec_is_valid_seal_page_size(page_size)
                },
                Err(NpkgV3SealCoreError::AlignedLenOverflow) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > 0usize
                        && exec_len <= max_exec_bytes
                        && spec_is_valid_seal_page_size(page_size)
                        && spec_round_up_to_page(exec_len as int, page_size as int)
                            > usize::MAX as int
                },
                Err(NpkgV3SealCoreError::PreSealDigestMismatch) => {
                    has_proof_admission
                        && host_isa_id == slice_isa_id
                        && max_exec_bytes > 0usize
                        && exec_len > 0usize
                        && exec_len <= max_exec_bytes
                        && spec_is_valid_seal_page_size(page_size)
                        && spec_round_up_to_page(exec_len as int, page_size as int)
                            <= usize::MAX as int
                        && expected_digest@ != observed_digest@
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_npkg_v3_seal_preconditions(
    host_isa_id: u16,
    slice_isa_id: u16,
    exec_len: usize,
    max_exec_bytes: usize,
    page_size: usize,
    expected_digest: [u8; 32],
    observed_digest: [u8; 32],
    has_proof_admission: bool,
) -> Result<VerifiedSealPreconditionWitness, NpkgV3SealCoreError> {
    if !has_proof_admission {
        return Err(NpkgV3SealCoreError::MissingProofAdmission);
    }
    if host_isa_id != slice_isa_id {
        return Err(NpkgV3SealCoreError::HostIsaMismatch);
    }
    if max_exec_bytes == 0usize {
        return Err(NpkgV3SealCoreError::InvalidMaxExecBytes);
    }
    if exec_len == 0usize {
        return Err(NpkgV3SealCoreError::EmptyExecImage);
    }
    if exec_len > max_exec_bytes {
        return Err(NpkgV3SealCoreError::ExecExceedsMaxBytes);
    }
    if page_size < MIN_SEAL_PAGE_SIZE {
        return Err(NpkgV3SealCoreError::PageSizeBelowMin);
    }
    if (page_size & (page_size - 1usize)) != 0usize {
        return Err(NpkgV3SealCoreError::PageSizeNotPowerOfTwo);
    }
    let rem: usize = exec_len % page_size;
    let pad: usize = if rem == 0usize {
        0usize
    } else {
        page_size - rem
    };
    let aligned_len: usize = match exec_len.checked_add(pad) {
        Some(v) => v,
        None => return Err(NpkgV3SealCoreError::AlignedLenOverflow),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_round_up_to_page_exact(exec_len as int, page_size as int);
    }
    if !seal_digest_eq_32(&expected_digest, &observed_digest) {
        return Err(NpkgV3SealCoreError::PreSealDigestMismatch);
    }
    Ok(VerifiedSealPreconditionWitness {
        host_isa_id,
        exec_len,
        max_exec_bytes,
        page_size,
        aligned_len,
        digest: expected_digest,
    })
}

/// Verus-verified `.npkg` v3 executable symbol bounds checker.
///
/// Proves bidirectionally that `Ok(sym_end)` is returned IFF `sym_len > 0` and
/// non-overflowing `sym_end = sym_off + sym_len <= exec_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_v3_symbol_in_exec_bounds(sym_off, sym_len, exec_len),
            match res {
                Ok(sym_end) => {
                    sym_len > 0usize
                        && sym_end as int == (sym_off as int) + (sym_len as int)
                        && sym_off < sym_end
                        && sym_end <= exec_len
                        && (forall|addr: int|
                            #[trigger] spec_in_exec_span(addr, sym_off as int, sym_end as int)
                                ==> spec_in_exec_span(addr, 0, exec_len as int))
                },
                Err(NpkgV3SealCoreError::EmptySymbol) => sym_len == 0usize,
                Err(NpkgV3SealCoreError::SymbolEndOverflow) => {
                    sym_len > 0usize
                        && (sym_off as int) + (sym_len as int) > usize::MAX as int
                },
                Err(NpkgV3SealCoreError::SymbolOutOfExecBounds) => {
                    sym_len > 0usize
                        && (sym_off as int) + (sym_len as int) <= usize::MAX as int
                        && (sym_off as int) + (sym_len as int) > exec_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_npkg_v3_symbol_in_exec_bounds(
    sym_off: usize,
    sym_len: usize,
    exec_len: usize,
) -> Result<usize, NpkgV3SealCoreError> {
    if sym_len == 0usize {
        return Err(NpkgV3SealCoreError::EmptySymbol);
    }
    let sym_end: usize = match sym_off.checked_add(sym_len) {
        Some(v) => v,
        None => return Err(NpkgV3SealCoreError::SymbolEndOverflow),
    };
    if sym_end > exec_len {
        return Err(NpkgV3SealCoreError::SymbolOutOfExecBounds);
    }
    Ok(sym_end)
}

/// Verus-verified post-seal RX digest parity check.
///
/// Proves bidirectionally that `Ok(())` is returned IFF the post-seal RX bytes digest
/// equals the pre-seal admitted digest byte-for-byte across all 32 bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sealed_rx_digest_parity(expected_digest@, sealed_digest@),
            res.is_ok() <==> (expected_digest@ == sealed_digest@),
            match res {
                Ok(()) => {
                    expected_digest@ == sealed_digest@
                        && (forall|k: int|
                            0 <= k < 32 ==> #[trigger] expected_digest@[k] == sealed_digest@[k])
                },
                Err(NpkgV3SealCoreError::PostSealDigestMismatch) => {
                    expected_digest@ != sealed_digest@
                        && (exists|k: int|
                            0 <= k < 32 && #[trigger] expected_digest@[k] != sealed_digest@[k])
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_sealed_rx_digest_parity(
    expected_digest: &[u8; 32],
    sealed_digest: &[u8; 32],
) -> Result<(), NpkgV3SealCoreError> {
    if !seal_digest_eq_32(expected_digest, sealed_digest) {
        return Err(NpkgV3SealCoreError::PostSealDigestMismatch);
    }
    Ok(())
}
