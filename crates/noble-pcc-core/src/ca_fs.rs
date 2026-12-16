//! Verus-verified `#![no_std]` Crash-Safe Content-Addressed BLAKE3 Filesystem
//! Geometry (`OS-2` Part A).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// On-disk CAFS superblock magic (`"NOBLCAFS"` in big-endian ASCII).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_MAGIC: u64 = 0x4E4F_424C_4341_4653;

/// Current CAFS on-disk layout format version.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_VERSION: u32 = 1;

/// Fixed 4 KiB filesystem block size in bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_BLOCK_SIZE: u64 = 4096;

/// First data block index immediately following the reserved metadata region.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_DATA_START_BLOCK: u64 = 8;

/// Maximum number of file entries tracked in the fixed CAFS directory table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_MAX_ENTRIES: usize = 64;

/// Maximum byte length whose 4 KiB ceiling-rounded block allocation fits in `u64` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAFS_MAX_FILE_BYTES: u64 = 0xffff_ffff_ffff_f000;

/// Content-addressed filesystem superblock stored atomically in Block 0.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaFsSuperblock {
    pub magic: u64,
    pub version: u32,
    pub total_blocks: u64,
    pub data_start_block: u64,
    pub next_free_block: u64,
    pub entry_count: u32,
}

/// Contiguous block extent descriptor for an immutable content-addressed file.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaFsFileExtent {
    pub active: bool,
    pub start_block: u64,
    pub block_count: u64,
    pub byte_len: u64,
}

/// Fail-closed error codes returned by CAFS geometry validators and append planners.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaFsError {
    BadMagic,
    BadVersion,
    InvalidBlockGeometry,
    EntryCountExceedsMax,
    FileExtentOutOfRange,
    FileLengthExceedsBlocks,
    FileExtentsOverlap,
    NoSpaceLeft,
    FileTooLarge,
    DirectoryFull,
    EntryCountMismatch,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact ceiling block count required to store `byte_len` bytes in 4 KiB blocks.
pub open spec fn spec_blocks_for_bytes(byte_len: u64) -> nat {
    if byte_len == 0u64 {
        0nat
    } else {
        (((byte_len as int) - 1) / (CAFS_BLOCK_SIZE as int) + 1) as nat
    }
}

/// Complete superblock self-consistency invariant independent of backing disk size.
pub open spec fn spec_valid_superblock(sb: CaFsSuperblock) -> bool {
    sb.magic == CAFS_MAGIC
        && sb.version == CAFS_VERSION
        && sb.data_start_block == CAFS_DATA_START_BLOCK
        && sb.data_start_block <= sb.next_free_block
        && sb.next_free_block <= sb.total_blocks
        && (sb.entry_count as usize) <= CAFS_MAX_ENTRIES
}

/// Complete superblock validity predicate against a backing disk of `disk_blocks` blocks.
pub open spec fn spec_valid_superblock_for_disk(sb: CaFsSuperblock, disk_blocks: u64) -> bool {
    spec_valid_superblock(sb) && sb.total_blocks <= disk_blocks
}

/// True iff two extents occupy strictly disjoint half-open block ranges
/// `[start_block, start_block + block_count)`.
pub open spec fn spec_extent_blocks_disjoint(a: CaFsFileExtent, b: CaFsFileExtent) -> bool {
    (a.start_block as int) + (a.block_count as int) <= (b.start_block as int)
        || (b.start_block as int) + (b.block_count as int) <= (a.start_block as int)
}

/// Single-extent validity predicate relative to `sb`:
/// - inactive entries impose no extent constraint,
/// - active entries have non-overflowing `block_count * 4096 >= byte_len`,
/// - non-empty active entries lie strictly inside `[sb.data_start_block, sb.next_free_block)`.
pub open spec fn spec_valid_cafs_extent(e: CaFsFileExtent, sb: CaFsSuperblock) -> bool {
    !e.active || (
        (e.block_count as int) * (CAFS_BLOCK_SIZE as int) <= u64::MAX as int
            && (e.byte_len as int) <= (e.block_count as int) * (CAFS_BLOCK_SIZE as int)
            && (e.block_count > 0u64 ==> (
                e.start_block >= sb.data_start_block
                    && (e.start_block as int) + (e.block_count as int) <= (sb.next_free_block as int)
            ))
    )
}

/// Exact count of active file extents in `entries`.
pub open spec fn spec_count_active_extents(entries: Seq<CaFsFileExtent>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0nat
    } else {
        spec_count_active_extents(entries.drop_last())
            + if entries.last().active { 1nat } else { 0nat }
    }
}

/// Full directory extent validity predicate: superblock is self-consistent,
/// active extent count equals `sb.entry_count`, every entry is individually valid
/// against `sb`, and every pair of distinct active non-empty extents is strictly
/// block-disjoint.
pub open spec fn spec_valid_cafs_extents(
    entries: Seq<CaFsFileExtent>,
    sb: CaFsSuperblock,
) -> bool {
    spec_valid_superblock(sb)
        && spec_count_active_extents(entries) == sb.entry_count as nat
        && (forall|i: int| #![trigger entries[i]]
            0 <= i < entries.len() ==> spec_valid_cafs_extent(entries[i], sb))
        && (forall|i: int, j: int| #![trigger entries[i], entries[j]]
            0 <= i < j < entries.len()
                && entries[i].active
                && entries[j].active
                && entries[i].block_count > 0u64
                && entries[j].block_count > 0u64
                ==> spec_extent_blocks_disjoint(entries[i], entries[j]))
}

/// One-step unfolding of `spec_count_active_extents` on prefix `take(m)`.
proof fn lemma_count_active_extents_step(entries: Seq<CaFsFileExtent>, m: int)
    requires
        0 < m <= entries.len(),
    ensures
        spec_count_active_extents(entries.take(m))
            == spec_count_active_extents(entries.take(m - 1))
                + (if entries[m - 1].active { 1nat } else { 0nat }),
{
    let p = entries.take(m);
    assert(p.len() == m);
    assert(p.drop_last() =~= entries.take(m - 1));
    assert(p.last() == entries[m - 1]);
}

/// Instantiates single-extent validity from `spec_valid_cafs_extents` at index `idx`.
proof fn lemma_valid_cafs_extents_at_one(
    entries: Seq<CaFsFileExtent>,
    sb: CaFsSuperblock,
    idx: int,
)
    requires
        spec_valid_cafs_extents(entries, sb),
        0 <= idx < entries.len(),
    ensures
        spec_valid_cafs_extent(entries[idx], sb),
{
}

/// Instantiates pairwise disjointness from `spec_valid_cafs_extents` at `(p, q)`.
proof fn lemma_valid_cafs_extents_at_pair(
    entries: Seq<CaFsFileExtent>,
    sb: CaFsSuperblock,
    p: int,
    q: int,
)
    requires
        spec_valid_cafs_extents(entries, sb),
        0 <= p < q < entries.len(),
        entries[p].active,
        entries[q].active,
        entries[p].block_count > 0u64,
        entries[q].block_count > 0u64,
    ensures
        spec_extent_blocks_disjoint(entries[p], entries[q]),
{
}

/// Crash-safety disjointness theorem:
///
/// For EVERY committed extent `e` in `entries` satisfying
/// `spec_valid_cafs_extents(entries, sb)`, any newly planned append extent
/// starting at `sb.next_free_block` is strictly block-disjoint from `e`.
///
/// Consequently, writing the new file's data blocks to `[sb.next_free_block,
/// new_next_free)` BEFORE atomically committing the updated superblock in
/// Block 0 can NEVER overwrite or corrupt any committed file; and once Block 0
/// is atomically committed, `entries.push(new_extent)` remains fully valid and
proof fn lemma_extent_monotone_sb(
    e: CaFsFileExtent,
    sb1: CaFsSuperblock,
    sb2: CaFsSuperblock,
)
    requires
        spec_valid_cafs_extent(e, sb1),
        sb2.data_start_block == sb1.data_start_block,
        sb1.next_free_block <= sb2.next_free_block,
    ensures
        spec_valid_cafs_extent(e, sb2),
{
    if e.active {
        if e.block_count > 0u64 {
            assert((e.start_block as int) + (e.block_count as int) <= (sb1.next_free_block as int));
            assert((e.start_block as int) + (e.block_count as int) <= (sb2.next_free_block as int));
        }
    }
}

/// pairwise disjoint under the updated superblock.
pub proof fn lemma_append_disjoint_from_committed(
    entries: Seq<CaFsFileExtent>,
    sb: CaFsSuperblock,
    new_extent: CaFsFileExtent,
    new_next_free: u64,
)
    requires
        spec_valid_superblock(sb),
        spec_valid_cafs_extents(entries, sb),
        new_extent.active,
        new_extent.start_block == sb.next_free_block,
        (new_extent.block_count as int) * (CAFS_BLOCK_SIZE as int) <= u64::MAX as int,
        (new_extent.byte_len as int) <= (new_extent.block_count as int) * (CAFS_BLOCK_SIZE as int),
        (new_next_free as int) == (sb.next_free_block as int) + (new_extent.block_count as int),
        new_next_free <= sb.total_blocks,
        (sb.entry_count as usize) < CAFS_MAX_ENTRIES,
    ensures
        forall|i: int| #![trigger entries[i]]
            0 <= i < entries.len()
                && entries[i].active
                && entries[i].block_count > 0u64
                ==> spec_extent_blocks_disjoint(entries[i], new_extent),
        spec_valid_superblock(CaFsSuperblock {
            next_free_block: new_next_free,
            entry_count: (sb.entry_count + 1) as u32,
            ..sb
        }),
        spec_valid_cafs_extents(
            entries.push(new_extent),
            CaFsSuperblock {
                next_free_block: new_next_free,
                entry_count: (sb.entry_count + 1) as u32,
                ..sb
            },
        ),
{
    let new_sb = CaFsSuperblock {
        next_free_block: new_next_free,
        entry_count: (sb.entry_count + 1) as u32,
        ..sb
    };
    let extended = entries.push(new_extent);
    assert(extended.drop_last() =~= entries);
    assert(extended.last() == new_extent);
    assert(spec_count_active_extents(extended) == spec_count_active_extents(entries) + 1);
    assert(new_sb.data_start_block == sb.data_start_block);
    assert(sb.next_free_block <= new_sb.next_free_block);

    assert forall|i: int| #![trigger entries[i]]
        0 <= i < entries.len()
            && entries[i].active
            && entries[i].block_count > 0u64
        implies spec_extent_blocks_disjoint(entries[i], new_extent) by {
        assert(spec_valid_cafs_extent(entries[i], sb));
    };

    assert forall|i: int| #![trigger extended[i]]
        0 <= i < extended.len() implies spec_valid_cafs_extent(extended[i], new_sb) by {
        if i < entries.len() {
            assert(extended[i] == entries[i]);
            assert(spec_valid_cafs_extent(entries[i], sb));
            lemma_extent_monotone_sb(entries[i], sb, new_sb);
            assert(spec_valid_cafs_extent(extended[i], new_sb));
        } else {
            assert(i == entries.len());
            assert(extended[i] == new_extent);
            assert(spec_valid_cafs_extent(new_extent, new_sb));
        }
    };

    assert forall|i: int, j: int| #![trigger extended[i], extended[j]]
        0 <= i < j < extended.len()
            && extended[i].active
            && extended[j].active
            && extended[i].block_count > 0u64
            && extended[j].block_count > 0u64
        implies spec_extent_blocks_disjoint(extended[i], extended[j]) by {
        if j < entries.len() {
            assert(extended[i] == entries[i]);
            assert(extended[j] == entries[j]);
            assert(spec_extent_blocks_disjoint(entries[i], entries[j]));
        } else {
            assert(extended[i] == entries[i]);
            assert(extended[j] == new_extent);
            assert(spec_valid_cafs_extent(entries[i], sb));
        }
    };
}

} // verus!

/// Computes the exact number of 4 KiB blocks required to store `byte_len` bytes,
/// failing closed with [`CaFsError::FileTooLarge`] if the rounded byte capacity
/// would overflow `u64`.
///
/// Proves exact ceiling invariant:
/// `Ok(b) ==> (b == 0 && byte_len == 0) || (b > 0 && ((b - 1) as int) * 4096 < byte_len as int && byte_len as int <= (b as int) * 4096)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> byte_len <= CAFS_MAX_FILE_BYTES,
            match res {
                Ok(b) => {
                    b as nat == spec_blocks_for_bytes(byte_len)
                        && (b as int) * (CAFS_BLOCK_SIZE as int) <= u64::MAX as int
                        && ((b == 0u64 && byte_len == 0u64)
                            || (b > 0u64
                                && ((b - 1) as int) * 4096 < byte_len as int
                                && byte_len as int <= (b as int) * 4096))
                },
                Err(CaFsError::FileTooLarge) => byte_len > CAFS_MAX_FILE_BYTES,
                Err(_) => false,
            },
    )
)]
pub fn blocks_for_bytes(byte_len: u64) -> Result<u64, CaFsError> {
    if byte_len == 0 {
        return Ok(0);
    }
    let blocks = (byte_len.saturating_sub(1) / CAFS_BLOCK_SIZE).saturating_add(1);
    if blocks.checked_mul(CAFS_BLOCK_SIZE).is_none() {
        return Err(CaFsError::FileTooLarge);
    }
    Ok(blocks)
}

/// Validates a [`CaFsSuperblock`] against the backing block device capacity `disk_blocks`.
///
/// Proves full biconditional `Ok(()) <==> spec_valid_superblock_for_disk(*sb, disk_blocks)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_superblock_for_disk(*sb, disk_blocks),
            match res {
                Ok(()) => spec_valid_superblock_for_disk(*sb, disk_blocks),
                Err(CaFsError::BadMagic) => sb.magic != CAFS_MAGIC,
                Err(CaFsError::BadVersion) => {
                    sb.magic == CAFS_MAGIC && sb.version != CAFS_VERSION
                },
                Err(CaFsError::InvalidBlockGeometry) => {
                    sb.magic == CAFS_MAGIC
                        && sb.version == CAFS_VERSION
                        && (sb.total_blocks > disk_blocks
                            || sb.data_start_block != CAFS_DATA_START_BLOCK
                            || sb.data_start_block > sb.next_free_block
                            || sb.next_free_block > sb.total_blocks)
                },
                Err(CaFsError::EntryCountExceedsMax) => {
                    sb.magic == CAFS_MAGIC
                        && sb.version == CAFS_VERSION
                        && sb.total_blocks <= disk_blocks
                        && sb.data_start_block == CAFS_DATA_START_BLOCK
                        && sb.data_start_block <= sb.next_free_block
                        && sb.next_free_block <= sb.total_blocks
                        && (sb.entry_count as usize) > CAFS_MAX_ENTRIES
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_superblock(sb: &CaFsSuperblock, disk_blocks: u64) -> Result<(), CaFsError> {
    if sb.magic != CAFS_MAGIC {
        return Err(CaFsError::BadMagic);
    }
    if sb.version != CAFS_VERSION {
        return Err(CaFsError::BadVersion);
    }
    if sb.total_blocks > disk_blocks
        || sb.data_start_block != CAFS_DATA_START_BLOCK
        || sb.data_start_block > sb.next_free_block
        || sb.next_free_block > sb.total_blocks
    {
        return Err(CaFsError::InvalidBlockGeometry);
    }
    if (sb.entry_count as usize) > CAFS_MAX_ENTRIES {
        return Err(CaFsError::EntryCountExceedsMax);
    }
    Ok(())
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_cafs_extent(e, *sb),
            match res {
                Ok(()) => spec_valid_cafs_extent(e, *sb),
                Err(CaFsError::FileTooLarge)
                | Err(CaFsError::FileLengthExceedsBlocks)
                | Err(CaFsError::FileExtentOutOfRange) => !spec_valid_cafs_extent(e, *sb),
                Err(_) => false,
            },
    )
)]
fn validate_single_cafs_extent(
    e: CaFsFileExtent,
    sb: &CaFsSuperblock,
) -> Result<(), CaFsError> {
    if !e.active {
        return Ok(());
    }
    let max_bytes = match e.block_count.checked_mul(CAFS_BLOCK_SIZE) {
        Some(v) => v,
        None => return Err(CaFsError::FileTooLarge),
    };
    if e.byte_len > max_bytes {
        return Err(CaFsError::FileLengthExceedsBlocks);
    }
    if e.block_count > 0 {
        if e.start_block < sb.data_start_block {
            return Err(CaFsError::FileExtentOutOfRange);
        }
        let end_block = match e.start_block.checked_add(e.block_count) {
            Some(v) => v,
            None => return Err(CaFsError::FileExtentOutOfRange),
        };
        if end_block > sb.next_free_block {
            return Err(CaFsError::FileExtentOutOfRange);
        }
    }
    Ok(())
}

/// Validates standalone superblock self-consistency (independent of backing disk size).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_superblock(*sb),
            match res {
                Ok(()) => spec_valid_superblock(*sb),
                Err(CaFsError::BadMagic) => sb.magic != CAFS_MAGIC,
                Err(CaFsError::BadVersion) => sb.magic == CAFS_MAGIC && sb.version != CAFS_VERSION,
                Err(CaFsError::InvalidBlockGeometry) => {
                    sb.magic == CAFS_MAGIC
                        && sb.version == CAFS_VERSION
                        && (sb.data_start_block != CAFS_DATA_START_BLOCK
                            || sb.data_start_block > sb.next_free_block
                            || sb.next_free_block > sb.total_blocks)
                },
                Err(CaFsError::EntryCountExceedsMax) => {
                    sb.magic == CAFS_MAGIC
                        && sb.version == CAFS_VERSION
                        && sb.data_start_block == CAFS_DATA_START_BLOCK
                        && sb.data_start_block <= sb.next_free_block
                        && sb.next_free_block <= sb.total_blocks
                        && (sb.entry_count as usize) > CAFS_MAX_ENTRIES
                },
                Err(_) => false,
            },
    )
)]
fn validate_superblock_self_consistent(sb: &CaFsSuperblock) -> Result<(), CaFsError> {
    if sb.magic != CAFS_MAGIC {
        return Err(CaFsError::BadMagic);
    }
    if sb.version != CAFS_VERSION {
        return Err(CaFsError::BadVersion);
    }
    if sb.data_start_block != CAFS_DATA_START_BLOCK
        || sb.data_start_block > sb.next_free_block
        || sb.next_free_block > sb.total_blocks
    {
        return Err(CaFsError::InvalidBlockGeometry);
    }
    if (sb.entry_count as usize) > CAFS_MAX_ENTRIES {
        return Err(CaFsError::EntryCountExceedsMax);
    }
    Ok(())
}

/// Validates every active file extent in `entries` against `sb`:
/// - `sb` itself satisfies standalone superblock invariants (`magic`, `version`,
///   `data_start_block == CAFS_DATA_START_BLOCK`, `data_start_block <= next_free_block <= total_blocks`,
///   `entry_count <= CAFS_MAX_ENTRIES`),
/// - `byte_len <= block_count * 4096` (checked non-overflow),
/// - if `block_count > 0`, `start_block >= sb.data_start_block` and
///   `start_block + block_count <= sb.next_free_block`,
/// - pairwise block-disjointness across all active pairs `0 <= i < j < entries.len()`
///   with `block_count > 0`,
/// - exact active entry count equals `sb.entry_count`.
///
/// Proves full biconditional `Ok(()) <==> spec_valid_cafs_extents(entries@, *sb)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_cafs_extents(entries@, *sb),
            match res {
                Ok(()) => spec_valid_cafs_extents(entries@, *sb),
                Err(CaFsError::BadMagic)
                | Err(CaFsError::BadVersion)
                | Err(CaFsError::InvalidBlockGeometry)
                | Err(CaFsError::EntryCountExceedsMax)
                | Err(CaFsError::FileTooLarge)
                | Err(CaFsError::FileLengthExceedsBlocks)
                | Err(CaFsError::FileExtentOutOfRange)
                | Err(CaFsError::FileExtentsOverlap)
                | Err(CaFsError::EntryCountMismatch) => !spec_valid_cafs_extents(entries@, *sb),
                Err(_) => false,
            },
    )
)]
pub fn validate_cafs_extents(
    entries: &[CaFsFileExtent],
    sb: &CaFsSuperblock,
) -> Result<(), CaFsError> {
    validate_superblock_self_consistent(sb)?;

    let n = entries.len();
    let mut i: usize = 0;
    let mut active_count: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_valid_superblock(*sb),
            n == entries.len(),
            i <= n,
            active_count <= i,
            active_count as nat == spec_count_active_extents(entries@.take(i as int)),
            forall|k: int| #![trigger entries[k]] 0 <= k < i ==> spec_valid_cafs_extent(entries[k], *sb),
        decreases n - i,
    ))]
    while i < n {
        let e = entries[i];
        match validate_single_cafs_extent(e, sb) {
            Ok(()) => {}
            Err(err) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if spec_valid_cafs_extents(entries@, *sb) {
                        lemma_valid_cafs_extents_at_one(entries@, *sb, i as int);
                    }
                    assert(!spec_valid_cafs_extents(entries@, *sb));
                }
                return Err(err);
            }
        }
        let next_i = i.saturating_add(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next_i as int == (i as int) + 1);
            lemma_count_active_extents_step(entries@, next_i as int);
        }
        if e.active {
            active_count = active_count.saturating_add(1);
        }
        i = next_i;
    }

    let mut left: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_valid_superblock(*sb),
            n == entries.len(),
            left <= n,
            active_count as nat == spec_count_active_extents(entries@.take(n as int)),
            forall|k: int| #![trigger entries[k]] 0 <= k < n ==> spec_valid_cafs_extent(entries[k], *sb),
            forall|p: int, q: int| #![trigger entries[p], entries[q]]
                0 <= p < left
                    && p < q < n
                    && entries[p].active
                    && entries[q].active
                    && entries[p].block_count > 0u64
                    && entries[q].block_count > 0u64
                    ==> spec_extent_blocks_disjoint(entries[p], entries[q]),
        decreases n - left,
    ))]
    while left < n {
        let a = entries[left];
        if a.active && a.block_count > 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_valid_cafs_extent(entries@[left as int], *sb));
            }
            let a_end = a.start_block.saturating_add(a.block_count);
            let mut right: usize = left.saturating_add(1);

            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    spec_valid_superblock(*sb),
                    n == entries.len(),
                    0 <= left as int,
                    left < n,
                    left < right,
                    right <= n,
                    a == entries[left as int],
                    a.active,
                    a.block_count > 0u64,
                    a_end as int == (a.start_block as int) + (a.block_count as int),
                    active_count as nat == spec_count_active_extents(entries@.take(n as int)),
                    forall|k: int| #![trigger entries[k]]
                        0 <= k < n ==> spec_valid_cafs_extent(entries[k], *sb),
                    forall|p: int, q: int| #![trigger entries[p], entries[q]]
                        0 <= p < left
                            && p < q < n
                            && entries[p].active
                            && entries[q].active
                            && entries[p].block_count > 0u64
                            && entries[q].block_count > 0u64
                            ==> spec_extent_blocks_disjoint(entries[p], entries[q]),
                    forall|q: int| #![trigger entries[q]]
                        left < q < right
                            && entries[q].active
                            && entries[q].block_count > 0u64
                            ==> spec_extent_blocks_disjoint(entries[left as int], entries[q]),
                decreases n - right,
            ))]
            while right < n {
                let b = entries[right];
                if b.active && b.block_count > 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(spec_valid_cafs_extent(entries@[right as int], *sb));
                    }
                    let b_end = b.start_block.saturating_add(b.block_count);
                    if !(a_end <= b.start_block || b_end <= a.start_block) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(!spec_extent_blocks_disjoint(
                                entries@[left as int],
                                entries@[right as int],
                            ));
                            if spec_valid_cafs_extents(entries@, *sb) {
                                lemma_valid_cafs_extents_at_pair(
                                    entries@,
                                    *sb,
                                    left as int,
                                    right as int,
                                );
                            }
                            assert(!spec_valid_cafs_extents(entries@, *sb));
                        }
                        return Err(CaFsError::FileExtentsOverlap);
                    }
                }
                right = right.saturating_add(1);
            }
        }
        left = left.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entries@.take(n as int) =~= entries@);
    }
    if active_count != sb.entry_count as usize {
        return Err(CaFsError::EntryCountMismatch);
    }

    Ok(())
}

/// Plans a crash-safe append-only allocation of `byte_len` bytes starting at
/// `sb.next_free_block`, returning `(new_extent, new_next_free_block)`.
///
/// Validates standalone superblock invariants at runtime (no erased `requires`).
/// Combined with [`lemma_append_disjoint_from_committed`], proves that writing new
/// data blocks in `[new_extent.start_block, new_next_free_block)` before atomically
/// updating Block 0 can never overwrite any previously committed file extent.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((ext, new_next_free)) => {
                    spec_valid_superblock(*sb)
                        && (sb.entry_count as usize) < CAFS_MAX_ENTRIES
                        && byte_len <= CAFS_MAX_FILE_BYTES
                        && ext.active
                        && ext.start_block == sb.next_free_block
                        && ext.block_count as nat == spec_blocks_for_bytes(byte_len)
                        && ext.byte_len == byte_len
                        && (ext.block_count as int) * (CAFS_BLOCK_SIZE as int) <= u64::MAX as int
                        && ((ext.block_count == 0u64 && byte_len == 0u64)
                            || (ext.block_count > 0u64
                                && ((ext.block_count - 1) as int) * 4096 < byte_len as int
                                && byte_len as int <= (ext.block_count as int) * 4096))
                        && (new_next_free as int)
                            == (sb.next_free_block as int) + (ext.block_count as int)
                        && sb.next_free_block <= new_next_free
                        && new_next_free <= sb.total_blocks
                        && spec_valid_superblock(CaFsSuperblock {
                            next_free_block: new_next_free,
                            entry_count: (sb.entry_count + 1) as u32,
                            ..*sb
                        })
                        && spec_valid_cafs_extent(
                            ext,
                            CaFsSuperblock {
                                next_free_block: new_next_free,
                                entry_count: (sb.entry_count + 1) as u32,
                                ..*sb
                            },
                        )
                },
                Err(CaFsError::BadMagic)
                | Err(CaFsError::BadVersion)
                | Err(CaFsError::InvalidBlockGeometry)
                | Err(CaFsError::EntryCountExceedsMax) => !spec_valid_superblock(*sb),
                Err(CaFsError::DirectoryFull) => {
                    spec_valid_superblock(*sb) && (sb.entry_count as usize) >= CAFS_MAX_ENTRIES
                },
                Err(CaFsError::FileTooLarge) => {
                    spec_valid_superblock(*sb)
                        && (sb.entry_count as usize) < CAFS_MAX_ENTRIES
                        && byte_len > CAFS_MAX_FILE_BYTES
                },
                Err(CaFsError::NoSpaceLeft) => {
                    spec_valid_superblock(*sb)
                        && (sb.entry_count as usize) < CAFS_MAX_ENTRIES
                        && byte_len <= CAFS_MAX_FILE_BYTES
                        && (sb.next_free_block as int) + (spec_blocks_for_bytes(byte_len) as int)
                            > (sb.total_blocks as int)
                },
                Err(_) => false,
            },
    )
)]
pub fn plan_append_extent(
    sb: &CaFsSuperblock,
    byte_len: u64,
) -> Result<(CaFsFileExtent, u64), CaFsError> {
    validate_superblock_self_consistent(sb)?;
    if (sb.entry_count as usize) >= CAFS_MAX_ENTRIES {
        return Err(CaFsError::DirectoryFull);
    }
    let blocks = blocks_for_bytes(byte_len)?;
    let new_next_free = match sb.next_free_block.checked_add(blocks) {
        Some(v) => v,
        None => return Err(CaFsError::NoSpaceLeft),
    };
    if new_next_free > sb.total_blocks {
        return Err(CaFsError::NoSpaceLeft);
    }
    let ext = CaFsFileExtent {
        active: true,
        start_block: sb.next_free_block,
        block_count: blocks,
        byte_len,
    };
    Ok((ext, new_next_free))
}
