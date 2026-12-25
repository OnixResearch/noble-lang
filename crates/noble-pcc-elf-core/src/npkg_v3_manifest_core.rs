//! Verus-verified `#![no_std]` `.npkg` v3 Pinned-Spec-Manifest v2 Custody,
//! Non-Zero Digest Invariant, Strict Lexicographic Key Ordering, and
//! Non-Forgeable Entry Witness Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Supported strict `.npkg` v3 pinned-spec-manifest schema version (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MANIFEST_VERSION_V2: u32 = 2u32;

/// Hard upper bound on entries in a strict `.npkg` v3 pinned-spec-manifest v2 (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MANIFEST_MAX_ENTRIES: usize = 256usize;

/// Fixed byte length of a manifest BLAKE3-256 digest (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_MANIFEST_DIGEST_BYTES: usize = 32usize;

/// Fail-closed error code: manifest schema version != `NPKG_V3_MANIFEST_VERSION_V2` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_WRONG_VERSION: u32 = 1u32;

/// Fail-closed error code: manifest `entry_count == 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_EMPTY_ENTRIES: u32 = 2u32;

/// Fail-closed error code: manifest `entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES` (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_ENTRY_COUNT_OVERFLOW: u32 = 3u32;

/// Fail-closed error code: manifest 32-byte digest is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_ZERO_DIGEST: u32 = 4u32;

/// Fail-closed error code: consecutive manifest entry IDs are equal (duplicate).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_DUPLICATE_ID: u32 = 5u32;

/// Fail-closed error code: consecutive manifest entry IDs are out of strict ascending order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_UNSORTED_ID: u32 = 6u32;

/// Fail-closed error code: manifest `entry_index >= entry_count`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_ENTRY_INDEX_OOB: u32 = 7u32;

/// Fail-closed error code: manifest entry `symbol_digest` is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_ZERO_SYMBOL_DIGEST: u32 = 8u32;

/// Fail-closed error code: manifest entry `meaning_digest` is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_MANIFEST_ZERO_MEANING_DIGEST: u32 = 9u32;

/// Non-forgeable private-field witness minted ONLY by [`verify_manifest_entry_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::npkg_v3_manifest_core::VerifiedManifestEntryWitness;
/// let _forged = VerifiedManifestEntryWitness {
///     version: 2,
///     entry_index: 0,
///     max_entries: 1,
///     symbol_digest: [1u8; 32],
///     meaning_digest: [2u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedManifestEntryWitness {
    version: u32,
    entry_index: usize,
    max_entries: usize,
    symbol_digest: [u8; 32],
    meaning_digest: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedManifestEntryWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_witness_version(*self)))]
    pub const fn version(&self) -> u32 {
        self.version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_witness_entry_index(*self)))]
    pub const fn entry_index(&self) -> usize {
        self.entry_index
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_witness_max_entries(*self)))]
    pub const fn max_entries(&self) -> usize {
        self.max_entries
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_witness_symbol_digest(*self)))]
    pub const fn symbol_digest(&self) -> [u8; 32] {
        self.symbol_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_witness_meaning_digest(*self)))]
    pub const fn meaning_digest(&self) -> [u8; 32] {
        self.meaning_digest
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_manifest_witness_version(w: VerifiedManifestEntryWitness) -> u32 {
    w.version
}

pub closed spec fn spec_manifest_witness_entry_index(w: VerifiedManifestEntryWitness) -> usize {
    w.entry_index
}

pub closed spec fn spec_manifest_witness_max_entries(w: VerifiedManifestEntryWitness) -> usize {
    w.max_entries
}

pub closed spec fn spec_manifest_witness_symbol_digest(w: VerifiedManifestEntryWitness) -> [u8; 32] {
    w.symbol_digest
}

pub closed spec fn spec_manifest_witness_meaning_digest(w: VerifiedManifestEntryWitness) -> [u8; 32] {
    w.meaning_digest
}

/// Exact strict `.npkg` v3 pinned-spec-manifest v2 header predicate:
/// `version == 2` and `1 <= entry_count <= 256`.
pub open spec fn spec_manifest_v2_header_valid(version: u32, entry_count: usize) -> bool {
    version == NPKG_V3_MANIFEST_VERSION_V2
        && entry_count > 0usize
        && entry_count <= NPKG_V3_MANIFEST_MAX_ENTRIES
}

/// Exact non-zero 32-byte digest predicate: length is 32 and at least one byte is non-zero.
pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == NPKG_V3_MANIFEST_DIGEST_BYTES as int
        && exists|k: int|
            0 <= k < NPKG_V3_MANIFEST_DIGEST_BYTES as int && #[trigger] d[k] != 0u8
}

/// Byte-for-byte prefix equality on `[0, end)`.
pub open spec fn spec_bytes_prefix_eq(a: Seq<u8>, b: Seq<u8>, end: int) -> bool {
    forall|j: int| #![trigger a[j], b[j]] 0 <= j < end ==> a[j] == b[j]
}

/// Witnessed strict lexicographic comparison at first differing index `k`.
pub open spec fn spec_bytes_lt_at(a: Seq<u8>, b: Seq<u8>, k: int) -> bool {
    a.len() == b.len()
        && 0 <= k < a.len()
        && spec_bytes_prefix_eq(a, b, k)
        && a[k] < b[k]
}

/// Exact strict lexicographic ordering on equal-length byte sequences (`a < b`).
pub open spec fn spec_bytes_lt(a: Seq<u8>, b: Seq<u8>) -> bool {
    exists|k: int| #[trigger] spec_bytes_lt_at(a, b, k)
}

/// Complete manifest v2 entry witness validity predicate:
/// 1. Valid manifest v2 header (`version == 2`, `1 <= entry_count <= 256`),
/// 2. In-bounds entry index (`entry_index < entry_count`),
/// 3. Non-zero 32-byte `symbol_digest`,
/// 4. Non-zero 32-byte `meaning_digest`.
pub open spec fn spec_manifest_entry_witness_valid(
    version: u32,
    entry_index: usize,
    entry_count: usize,
    symbol_digest: [u8; 32],
    meaning_digest: [u8; 32],
) -> bool {
    spec_manifest_v2_header_valid(version, entry_count)
        && entry_index < entry_count
        && spec_digest32_nonzero(symbol_digest@)
        && spec_digest32_nonzero(meaning_digest@)
}

/// Strict lexicographic order is irreflexive (`!(a < a)`).
proof fn lemma_bytes_lt_irreflexive(a: Seq<u8>)
    ensures
        !spec_bytes_lt(a, a),
{
    if spec_bytes_lt(a, a) {
        let k = choose|k: int| #[trigger] spec_bytes_lt_at(a, a, k);
        assert(a[k] < a[k]);
        assert(false);
    }
}

/// Strict lexicographic order is asymmetric (`a < b ==> !(b < a)`).
proof fn lemma_bytes_lt_asymmetric(a: Seq<u8>, b: Seq<u8>)
    requires
        spec_bytes_lt(a, b),
    ensures
        !spec_bytes_lt(b, a),
{
    let k1 = choose|k: int| #[trigger] spec_bytes_lt_at(a, b, k);
    if spec_bytes_lt(b, a) {
        let k2 = choose|k: int| #[trigger] spec_bytes_lt_at(b, a, k);
        if k1 < k2 {
            assert(b[k1] == a[k1]);
            assert(false);
        } else if k2 < k1 {
            assert(a[k2] == b[k2]);
            assert(false);
        } else {
            assert(k1 == k2);
            assert(a[k1] < b[k1] && b[k1] < a[k1]);
            assert(false);
        }
    }
}

/// Strict lexicographic order implies sequence inequality (`a < b ==> a != b`).
proof fn lemma_bytes_lt_implies_ne(a: Seq<u8>, b: Seq<u8>)
    requires
        spec_bytes_lt(a, b),
    ensures
        a != b,
{
    let k = choose|k: int| #[trigger] spec_bytes_lt_at(a, b, k);
    if a == b {
        assert(a[k] == b[k]);
        assert(false);
    }
}

/// Strict lexicographic order is transitive (`a < b && b < c ==> a < c`), guaranteeing
/// that adjacent strict ordering across a manifest table implies global uniqueness.
proof fn lemma_bytes_lt_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        spec_bytes_lt(a, b),
        spec_bytes_lt(b, c),
    ensures
        spec_bytes_lt(a, c),
{
    let k1 = choose|k: int| #[trigger] spec_bytes_lt_at(a, b, k);
    let k2 = choose|k: int| #[trigger] spec_bytes_lt_at(b, c, k);
    if k1 < k2 {
        assert forall|j: int| #![trigger a[j], c[j]] 0 <= j < k1 implies a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        assert(b[k1] == c[k1]);
        assert(a[k1] < c[k1]);
        assert(spec_bytes_lt_at(a, c, k1));
    } else if k2 < k1 {
        assert forall|j: int| #![trigger a[j], c[j]] 0 <= j < k2 implies a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        assert(a[k2] == b[k2]);
        assert(a[k2] < c[k2]);
        assert(spec_bytes_lt_at(a, c, k2));
    } else {
        assert(k1 == k2);
        assert forall|j: int| #![trigger a[j], c[j]] 0 <= j < k1 implies a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        assert(a[k1] < c[k1]);
        assert(spec_bytes_lt_at(a, c, k1));
    }
}

/// Constructive refutation: any manifest version != `NPKG_V3_MANIFEST_VERSION_V2` (`2`)
/// NEVER satisfies `spec_manifest_v2_header_valid` or `spec_manifest_entry_witness_valid`
/// and can NEVER mint `VerifiedManifestEntryWitness`.
pub proof fn lemma_manifest_wrong_version_rejected(
    version: u32,
    entry_index: usize,
    entry_count: usize,
    symbol_digest: [u8; 32],
    meaning_digest: [u8; 32],
)
    requires
        version != NPKG_V3_MANIFEST_VERSION_V2,
    ensures
        !spec_manifest_v2_header_valid(version, entry_count),
        !spec_manifest_entry_witness_valid(
            version,
            entry_index,
            entry_count,
            symbol_digest,
            meaning_digest,
        ),
{
}

/// Constructive refutation: any all-zero 32-byte digest NEVER satisfies
/// `spec_digest32_nonzero` and can NEVER pass `verify_manifest_digest_nonzero`
/// or mint `VerifiedManifestEntryWitness`.
pub proof fn lemma_manifest_zero_digest_rejected(d: Seq<u8>)
    requires
        d.len() == NPKG_V3_MANIFEST_DIGEST_BYTES as int,
        forall|k: int| 0 <= k < NPKG_V3_MANIFEST_DIGEST_BYTES as int ==> #[trigger] d[k] == 0u8,
    ensures
        !spec_digest32_nonzero(d),
{
    if spec_digest32_nonzero(d) {
        let k = choose|k: int|
            0 <= k < NPKG_V3_MANIFEST_DIGEST_BYTES as int && #[trigger] d[k] != 0u8;
        assert(d[k] == 0u8);
        assert(false);
    }
}

/// Constructive refutation: any duplicate (`prev_id == cur_id`) or descending/unsorted
/// (`spec_bytes_lt(cur_id, prev_id)`) pair of 32-byte manifest entry IDs NEVER satisfies
/// `spec_bytes_lt(prev_id, cur_id)`.
pub proof fn lemma_manifest_duplicate_or_unsorted_id_rejected(
    prev_id: Seq<u8>,
    cur_id: Seq<u8>,
)
    requires
        prev_id.len() == NPKG_V3_MANIFEST_DIGEST_BYTES as int,
        cur_id.len() == NPKG_V3_MANIFEST_DIGEST_BYTES as int,
        prev_id == cur_id || spec_bytes_lt(cur_id, prev_id),
    ensures
        !spec_bytes_lt(prev_id, cur_id),
{
    if prev_id == cur_id {
        lemma_bytes_lt_irreflexive(prev_id);
    } else {
        lemma_bytes_lt_asymmetric(cur_id, prev_id);
    }
}

/// Constructive refutation: any zero entry count (`entry_count == 0`), overflowing entry
/// count (`entry_count > 256`), or out-of-bounds entry index (`entry_index >= entry_count`)
/// NEVER satisfies `spec_manifest_entry_witness_valid` and can NEVER mint
/// `VerifiedManifestEntryWitness`.
pub proof fn lemma_manifest_entry_count_overflow_rejected(
    version: u32,
    entry_index: usize,
    entry_count: usize,
    symbol_digest: [u8; 32],
    meaning_digest: [u8; 32],
)
    requires
        entry_count == 0usize
            || entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES
            || entry_index >= entry_count,
    ensures
        (entry_count == 0usize || entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES)
            ==> !spec_manifest_v2_header_valid(version, entry_count),
        !spec_manifest_entry_witness_valid(
            version,
            entry_index,
            entry_count,
            symbol_digest,
            meaning_digest,
        ),
{
}

} // verus!

/// Verus-verified `.npkg` v3 pinned-spec-manifest v2 header validator.
///
/// Proves bidirectionally that `Ok(entry_count)` is returned IFF `version == 2` and
/// `1 <= entry_count <= 256`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_manifest_v2_header_valid(version, entry_count),
            match res {
                Ok(valid_count) => {
                    valid_count == entry_count
                        && version == NPKG_V3_MANIFEST_VERSION_V2
                        && valid_count > 0usize
                        && valid_count <= NPKG_V3_MANIFEST_MAX_ENTRIES
                },
                Err(code) => {
                    !spec_manifest_v2_header_valid(version, entry_count)
                        && (
                            (code == ERR_MANIFEST_WRONG_VERSION
                                && version != NPKG_V3_MANIFEST_VERSION_V2)
                            || (code == ERR_MANIFEST_EMPTY_ENTRIES
                                && version == NPKG_V3_MANIFEST_VERSION_V2
                                && entry_count == 0usize)
                            || (code == ERR_MANIFEST_ENTRY_COUNT_OVERFLOW
                                && version == NPKG_V3_MANIFEST_VERSION_V2
                                && entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES)
                        )
                },
            },
    )
)]
pub fn verify_manifest_v2_header(version: u32, entry_count: usize) -> Result<usize, u32> {
    if version != NPKG_V3_MANIFEST_VERSION_V2 {
        return Err(ERR_MANIFEST_WRONG_VERSION);
    }
    if entry_count == 0usize {
        return Err(ERR_MANIFEST_EMPTY_ENTRIES);
    }
    if entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES {
        return Err(ERR_MANIFEST_ENTRY_COUNT_OVERFLOW);
    }
    Ok(entry_count)
}

/// Verus-verified non-zero 32-byte digest validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF at least one byte of `d` is non-zero,
/// failing closed with `ERR_MANIFEST_ZERO_DIGEST` on the all-zero 32-byte digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_digest32_nonzero(d@),
            match res {
                Ok(()) => spec_digest32_nonzero(d@),
                Err(code) => {
                    code == ERR_MANIFEST_ZERO_DIGEST
                        && !spec_digest32_nonzero(d@)
                        && (forall|k: int|
                            0 <= k < NPKG_V3_MANIFEST_DIGEST_BYTES as int
                                ==> #[trigger] d@[k] == 0u8)
                },
            },
    )
)]
pub fn verify_manifest_digest_nonzero(d: &[u8; 32]) -> Result<(), u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= NPKG_V3_MANIFEST_DIGEST_BYTES,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases NPKG_V3_MANIFEST_DIGEST_BYTES - i,
    ))]
    while i < NPKG_V3_MANIFEST_DIGEST_BYTES {
        if d[i] != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(0 <= idx < NPKG_V3_MANIFEST_DIGEST_BYTES as int && d@[idx] != 0u8);
            }
            return Ok(());
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_manifest_zero_digest_rejected(d@);
    }
    Err(ERR_MANIFEST_ZERO_DIGEST)
}

/// Verus-verified strict lexicographic ascending order check on consecutive 32-byte
/// manifest entry identifiers (`prev_id < cur_id`).
///
/// Proves bidirectionally that `Ok(())` is returned IFF `spec_bytes_lt(prev_id@, cur_id@)`,
/// simultaneously guaranteeing strict canonical ascending order and uniqueness (rejecting
/// both duplicate IDs with `ERR_MANIFEST_DUPLICATE_ID` and descending IDs with
/// `ERR_MANIFEST_UNSORTED_ID`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bytes_lt(prev_id@, cur_id@),
            match res {
                Ok(()) => {
                    spec_bytes_lt(prev_id@, cur_id@)
                        && prev_id@ != cur_id@
                        && !spec_bytes_lt(cur_id@, prev_id@)
                },
                Err(code) => {
                    !spec_bytes_lt(prev_id@, cur_id@)
                        && (
                            (code == ERR_MANIFEST_DUPLICATE_ID && prev_id@ == cur_id@)
                            || (code == ERR_MANIFEST_UNSORTED_ID
                                && spec_bytes_lt(cur_id@, prev_id@))
                        )
                },
            },
    )
)]
pub fn verify_manifest_entry_order_strict(
    prev_id: &[u8; 32],
    cur_id: &[u8; 32],
) -> Result<(), u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= NPKG_V3_MANIFEST_DIGEST_BYTES,
            spec_bytes_prefix_eq(prev_id@, cur_id@, i as int),
        decreases NPKG_V3_MANIFEST_DIGEST_BYTES - i,
    ))]
    while i < NPKG_V3_MANIFEST_DIGEST_BYTES {
        let a: u8 = prev_id[i];
        let b: u8 = cur_id[i];
        if a < b {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(spec_bytes_lt_at(prev_id@, cur_id@, idx));
                assert(spec_bytes_lt(prev_id@, cur_id@));
                lemma_bytes_lt_implies_ne(prev_id@, cur_id@);
                lemma_bytes_lt_asymmetric(prev_id@, cur_id@);
            }
            return Ok(());
        }
        if a > b {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(spec_bytes_prefix_eq(cur_id@, prev_id@, idx));
                assert(spec_bytes_lt_at(cur_id@, prev_id@, idx));
                assert(spec_bytes_lt(cur_id@, prev_id@));
                lemma_bytes_lt_asymmetric(cur_id@, prev_id@);
            }
            return Err(ERR_MANIFEST_UNSORTED_ID);
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(prev_id@ =~= cur_id@);
        lemma_bytes_lt_irreflexive(prev_id@);
    }
    Err(ERR_MANIFEST_DUPLICATE_ID)
}

/// Verus-verified `.npkg` v3 pinned-spec-manifest v2 entry witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedManifestEntryWitness)` is minted IFF:
/// 1. `version == 2` and `1 <= entry_count <= 256`,
/// 2. `entry_index < entry_count`,
/// 3. `symbol_digest` is non-zero across its 32 bytes,
/// 4. `meaning_digest` is non-zero across its 32 bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_manifest_entry_witness_valid(
                version,
                entry_index,
                entry_count,
                symbol_digest,
                meaning_digest,
            ),
            match res {
                Ok(w) => {
                    version == NPKG_V3_MANIFEST_VERSION_V2
                        && entry_count > 0usize
                        && entry_count <= NPKG_V3_MANIFEST_MAX_ENTRIES
                        && entry_index < entry_count
                        && spec_digest32_nonzero(symbol_digest@)
                        && spec_digest32_nonzero(meaning_digest@)
                        && spec_manifest_witness_version(w) == version
                        && spec_manifest_witness_version(w) == NPKG_V3_MANIFEST_VERSION_V2
                        && spec_manifest_witness_entry_index(w) == entry_index
                        && spec_manifest_witness_max_entries(w) == entry_count
                        && spec_manifest_witness_entry_index(w)
                            < spec_manifest_witness_max_entries(w)
                        && spec_manifest_witness_max_entries(w) <= NPKG_V3_MANIFEST_MAX_ENTRIES
                        && spec_manifest_witness_symbol_digest(w) == symbol_digest
                        && spec_manifest_witness_meaning_digest(w) == meaning_digest
                        && spec_digest32_nonzero(spec_manifest_witness_symbol_digest(w)@)
                        && spec_digest32_nonzero(spec_manifest_witness_meaning_digest(w)@)
                },
                Err(code) => {
                    !spec_manifest_entry_witness_valid(
                        version,
                        entry_index,
                        entry_count,
                        symbol_digest,
                        meaning_digest,
                    )
                        && (
                            (code == ERR_MANIFEST_WRONG_VERSION
                                && version != NPKG_V3_MANIFEST_VERSION_V2)
                            || (code == ERR_MANIFEST_EMPTY_ENTRIES
                                && version == NPKG_V3_MANIFEST_VERSION_V2
                                && entry_count == 0usize)
                            || (code == ERR_MANIFEST_ENTRY_COUNT_OVERFLOW
                                && version == NPKG_V3_MANIFEST_VERSION_V2
                                && entry_count > NPKG_V3_MANIFEST_MAX_ENTRIES)
                            || (code == ERR_MANIFEST_ENTRY_INDEX_OOB
                                && spec_manifest_v2_header_valid(version, entry_count)
                                && entry_index >= entry_count)
                            || (code == ERR_MANIFEST_ZERO_SYMBOL_DIGEST
                                && spec_manifest_v2_header_valid(version, entry_count)
                                && entry_index < entry_count
                                && !spec_digest32_nonzero(symbol_digest@))
                            || (code == ERR_MANIFEST_ZERO_MEANING_DIGEST
                                && spec_manifest_v2_header_valid(version, entry_count)
                                && entry_index < entry_count
                                && spec_digest32_nonzero(symbol_digest@)
                                && !spec_digest32_nonzero(meaning_digest@))
                        )
                },
            },
    )
)]
pub fn verify_manifest_entry_witness(
    version: u32,
    entry_index: usize,
    entry_count: usize,
    symbol_digest: [u8; 32],
    meaning_digest: [u8; 32],
) -> Result<VerifiedManifestEntryWitness, u32> {
    let valid_count: usize = match verify_manifest_v2_header(version, entry_count) {
        Ok(c) => c,
        Err(code) => return Err(code),
    };
    if entry_index >= valid_count {
        return Err(ERR_MANIFEST_ENTRY_INDEX_OOB);
    }
    if verify_manifest_digest_nonzero(&symbol_digest).is_err() {
        return Err(ERR_MANIFEST_ZERO_SYMBOL_DIGEST);
    }
    if verify_manifest_digest_nonzero(&meaning_digest).is_err() {
        return Err(ERR_MANIFEST_ZERO_MEANING_DIGEST);
    }
    Ok(VerifiedManifestEntryWitness {
        version,
        entry_index,
        max_entries: valid_count,
        symbol_digest,
        meaning_digest,
    })
}
