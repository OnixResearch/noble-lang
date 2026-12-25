//! Verus-verified `#![no_std]` Option B Staged Base `.olean` & `src_snapshot/`
//! Private Read-Only Permissions, Strict `LEAN_PATH` Order (`[out_olean, staged_base]`),
//! Bounded Closure Module Count, Non-Zero Closure Digest, and Non-Forgeable Witness Core.
//!
//! Shifts Never-Regress TCB Invariants #2 & #3 left into Verus SMT proofs:
//! - Invariant #2: In-memory pinned `src_snapshot/` materialized strictly with
//!   private read-only permissions (`0o500` dir, `0o400` files) and non-zero closure digest.
//! - Invariant #3: Staged `LEAN_PATH` strictly ordered `[out_olean, staged_base]`
//!   (`out_idx == 0`, `staged_idx == 1`, `entry_count == 2`) with zero raw `--olean-dir`
//!   or callee-store leakage.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero proof bypasses, zero `..` struct wildcards, and
//! zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Required private read+exec owner-only directory mode for `src_snapshot/` and `staged_base` (`0o500`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_DIR_MODE: u32 = 0o500u32;

/// Required private read-only owner-only file mode for staged `.lean` / `.olean` files (`0o400`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_FILE_MODE: u32 = 0o400u32;

/// Hard upper bound on enumerated transitive closure modules in a base stage (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_MAX_MODULES: usize = 64usize;

/// Fixed byte length of a base-stage closure BLAKE3-256 digest (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_DIGEST_BYTES: usize = 32usize;

/// Exact required `LEAN_PATH` entry count (`2`: `[out_olean, staged_base]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_LEAN_PATH_ENTRIES: usize = 2usize;

/// Exact required index of the fresh consumer `out_olean` directory on `LEAN_PATH` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_OUT_OLEAN_IDX: usize = 0usize;

/// Exact required index of the private `staged_base` directory on `LEAN_PATH` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_STAGE_STAGED_BASE_IDX: usize = 1usize;

/// Fail-closed error code: `dir_mode != BASE_STAGE_DIR_MODE` (`0o500`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_BAD_DIR_MODE: u32 = 1u32;

/// Fail-closed error code: `file_mode != BASE_STAGE_FILE_MODE` (`0o400`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_BAD_FILE_MODE: u32 = 2u32;

/// Fail-closed error code: `out_idx != BASE_STAGE_OUT_OLEAN_IDX` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_WRONG_OUT_IDX: u32 = 3u32;

/// Fail-closed error code: `staged_idx != BASE_STAGE_STAGED_BASE_IDX` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_WRONG_STAGED_IDX: u32 = 4u32;

/// Fail-closed error code: `entry_count != BASE_STAGE_LEAN_PATH_ENTRIES` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_WRONG_ENTRY_COUNT: u32 = 5u32;

/// Fail-closed error code: raw `--olean-dir` or callee-store directory leaked into `LEAN_PATH`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_RAW_DIR_LEAKED: u32 = 6u32;

/// Fail-closed error code: `module_count == 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_ZERO_MODULES: u32 = 7u32;

/// Fail-closed error code: `module_count > BASE_STAGE_MAX_MODULES` (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_TOO_MANY_MODULES: u32 = 8u32;

/// Fail-closed error code: 32-byte base-stage closure BLAKE3 digest is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST: u32 = 9u32;

/// Non-forgeable private-field witness minted ONLY by [`verify_base_stage_policy_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::option_b_base_stage_core::VerifiedBaseStagePolicyWitness;
/// let _forged = VerifiedBaseStagePolicyWitness {
///     dir_mode: 0o500,
///     file_mode: 0o400,
///     module_count: 1,
///     closure_blake3: [1u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBaseStagePolicyWitness {
    dir_mode: u32,
    file_mode: u32,
    module_count: usize,
    closure_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBaseStagePolicyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_stage_witness_dir_mode(*self)))]
    pub const fn dir_mode(&self) -> u32 {
        self.dir_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_stage_witness_file_mode(*self)))]
    pub const fn file_mode(&self) -> u32 {
        self.file_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_stage_witness_module_count(*self)))]
    pub const fn module_count(&self) -> usize {
        self.module_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_stage_witness_closure_blake3(*self)))]
    pub const fn closure_blake3(&self) -> [u8; 32] {
        self.closure_blake3
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_stage_witness_dir_mode(w: VerifiedBaseStagePolicyWitness) -> u32 {
    w.dir_mode
}

pub closed spec fn spec_stage_witness_file_mode(w: VerifiedBaseStagePolicyWitness) -> u32 {
    w.file_mode
}

pub closed spec fn spec_stage_witness_module_count(w: VerifiedBaseStagePolicyWitness) -> usize {
    w.module_count
}

pub closed spec fn spec_stage_witness_closure_blake3(w: VerifiedBaseStagePolicyWitness) -> [u8; 32] {
    w.closure_blake3
}

/// Exact private read-only base-stage permissions predicate:
/// - `dir_mode == 0o500` (owner read+exec only, zero write, zero group/other, zero special bits),
/// - `file_mode == 0o400` (owner read only, zero write/exec, zero group/other, zero special bits).
pub open spec fn spec_stage_perms_private_ro(dir_mode: u32, file_mode: u32) -> bool {
    dir_mode == BASE_STAGE_DIR_MODE && file_mode == BASE_STAGE_FILE_MODE
}

/// Exact strict `LEAN_PATH` ordering predicate (`[out_olean, staged_base]`):
/// - `out_idx == 0` (fresh consumer output directory strictly first),
/// - `staged_idx == 1` (private staged base directory strictly second),
/// - `entry_count == 2` (exact two-element `LEAN_PATH`),
/// - `!raw_dir_leaked` (no raw `--olean-dir` or callee-store directory on `LEAN_PATH`).
pub open spec fn spec_lean_path_order_strict(
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
) -> bool {
    out_idx == BASE_STAGE_OUT_OLEAN_IDX
        && staged_idx == BASE_STAGE_STAGED_BASE_IDX
        && entry_count == BASE_STAGE_LEAN_PATH_ENTRIES
        && !raw_dir_leaked
}

/// Exact non-zero 32-byte digest predicate: length is 32 and at least one byte is non-zero.
pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == BASE_STAGE_DIGEST_BYTES as int
        && exists|k: int|
            0 <= k < BASE_STAGE_DIGEST_BYTES as int && #[trigger] d[k] != 0u8
}

/// All-zero 32-byte sequence predicate.
pub open spec fn spec_digest32_all_zero(d: Seq<u8>) -> bool {
    d.len() == BASE_STAGE_DIGEST_BYTES as int
        && (forall|k: int| 0 <= k < BASE_STAGE_DIGEST_BYTES as int ==> #[trigger] d[k] == 0u8)
}

/// Valid bounded module count predicate: `1 <= module_count <= BASE_STAGE_MAX_MODULES` (`64`).
pub open spec fn spec_module_count_valid(module_count: usize) -> bool {
    module_count > 0usize && module_count <= BASE_STAGE_MAX_MODULES
}

/// Complete Option B base-stage policy witness validity predicate:
/// private RO permissions, strict `[out_olean, staged_base]` `LEAN_PATH` order,
/// bounded non-empty module count, and non-zero 32-byte closure BLAKE3 digest.
pub open spec fn spec_base_stage_policy_witness_valid(
    dir_mode: u32,
    file_mode: u32,
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
    module_count: usize,
    closure_blake3: [u8; 32],
) -> bool {
    spec_stage_perms_private_ro(dir_mode, file_mode)
        && spec_lean_path_order_strict(out_idx, staged_idx, entry_count, raw_dir_leaked)
        && spec_module_count_valid(module_count)
        && spec_digest32_nonzero(closure_blake3@)
}

/// Helper refutation: any all-zero 32-byte digest NEVER satisfies [`spec_digest32_nonzero`].
proof fn lemma_all_zero_digest32_not_nonzero(d: Seq<u8>)
    requires
        spec_digest32_all_zero(d),
    ensures
        !spec_digest32_nonzero(d),
{
    if spec_digest32_nonzero(d) {
        let k = choose|k: int|
            0 <= k < BASE_STAGE_DIGEST_BYTES as int && #[trigger] d[k] != 0u8;
        assert(d[k] == 0u8);
        assert(false);
    }
}

/// Exact bit-level POSIX mode guarantee for [`spec_stage_perms_private_ro`]:
/// `0o500` dir has zero write (`0o222`), zero group/other (`0o077`), and zero special
/// (`0o7000`) bits; `0o400` file has zero write/exec (`0o333`), zero group/other (`0o077`),
/// and zero special (`0o7000`) bits.
pub proof fn lemma_base_stage_exact_mode_bit_invariants(dir_mode: u32, file_mode: u32)
    requires
        spec_stage_perms_private_ro(dir_mode, file_mode),
    ensures
        (dir_mode & 0o222u32) == 0u32,
        (dir_mode & 0o077u32) == 0u32,
        (dir_mode & 0o7000u32) == 0u32,
        (dir_mode & 0o500u32) == 0o500u32,
        (file_mode & 0o333u32) == 0u32,
        (file_mode & 0o077u32) == 0u32,
        (file_mode & 0o7000u32) == 0u32,
        (file_mode & 0o400u32) == 0o400u32,
{
    assert(dir_mode == 0o500u32 && file_mode == 0o400u32);
    assert(
        (0o500u32 & 0o222u32) == 0u32
            && (0o500u32 & 0o077u32) == 0u32
            && (0o500u32 & 0o7000u32) == 0u32
            && (0o500u32 & 0o500u32) == 0o500u32
            && (0o400u32 & 0o333u32) == 0u32
            && (0o400u32 & 0o077u32) == 0u32
            && (0o400u32 & 0o7000u32) == 0u32
            && (0o400u32 & 0o400u32) == 0o400u32
    ) by (bit_vector);
}

/// Constructive refutation: any directory or file permission mode with ANY write bit,
/// group/world permission bit, setuid/setgid/sticky bit, or file execute bit NEVER
/// satisfies [`spec_stage_perms_private_ro`] or [`spec_base_stage_policy_witness_valid`]
/// and can NEVER mint [`VerifiedBaseStagePolicyWitness`].
pub proof fn lemma_base_stage_writable_or_world_perms_rejected(
    dir_mode: u32,
    file_mode: u32,
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
    module_count: usize,
    closure_blake3: [u8; 32],
)
    requires
        (dir_mode & 0o222u32) != 0u32
            || (dir_mode & 0o077u32) != 0u32
            || (dir_mode & 0o7000u32) != 0u32
            || (file_mode & 0o333u32) != 0u32
            || (file_mode & 0o077u32) != 0u32
            || (file_mode & 0o7000u32) != 0u32,
    ensures
        !spec_stage_perms_private_ro(dir_mode, file_mode),
        !spec_base_stage_policy_witness_valid(
            dir_mode,
            file_mode,
            out_idx,
            staged_idx,
            entry_count,
            raw_dir_leaked,
            module_count,
            closure_blake3,
        ),
{
    if spec_stage_perms_private_ro(dir_mode, file_mode) {
        lemma_base_stage_exact_mode_bit_invariants(dir_mode, file_mode);
        assert(false);
    }
}

/// Constructive refutation: any `LEAN_PATH` configuration where `out_idx != 0`,
/// `staged_idx != 1`, `staged_idx <= out_idx`, `entry_count != 2`, or `raw_dir_leaked`
/// is true NEVER satisfies [`spec_lean_path_order_strict`] or
/// [`spec_base_stage_policy_witness_valid`] and can NEVER mint
/// [`VerifiedBaseStagePolicyWitness`].
pub proof fn lemma_lean_path_wrong_order_or_raw_leak_rejected(
    dir_mode: u32,
    file_mode: u32,
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
    module_count: usize,
    closure_blake3: [u8; 32],
)
    requires
        out_idx != BASE_STAGE_OUT_OLEAN_IDX
            || staged_idx != BASE_STAGE_STAGED_BASE_IDX
            || staged_idx <= out_idx
            || entry_count != BASE_STAGE_LEAN_PATH_ENTRIES
            || raw_dir_leaked,
    ensures
        !spec_lean_path_order_strict(out_idx, staged_idx, entry_count, raw_dir_leaked),
        !spec_base_stage_policy_witness_valid(
            dir_mode,
            file_mode,
            out_idx,
            staged_idx,
            entry_count,
            raw_dir_leaked,
            module_count,
            closure_blake3,
        ),
{
}

/// Constructive refutation: any base stage with an all-zero 32-byte `closure_blake3`
/// digest, `module_count == 0`, or `module_count > BASE_STAGE_MAX_MODULES` (`64`)
/// NEVER satisfies [`spec_base_stage_policy_witness_valid`] and can NEVER mint
/// [`VerifiedBaseStagePolicyWitness`].
pub proof fn lemma_base_stage_zero_closure_or_bad_count_rejected(
    dir_mode: u32,
    file_mode: u32,
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
    module_count: usize,
    closure_blake3: [u8; 32],
)
    requires
        spec_digest32_all_zero(closure_blake3@)
            || module_count == 0usize
            || module_count > BASE_STAGE_MAX_MODULES,
    ensures
        !spec_base_stage_policy_witness_valid(
            dir_mode,
            file_mode,
            out_idx,
            staged_idx,
            entry_count,
            raw_dir_leaked,
            module_count,
            closure_blake3,
        ),
{
    if spec_digest32_all_zero(closure_blake3@) {
        lemma_all_zero_digest32_not_nonzero(closure_blake3@);
    }
}

} // verus!

/// Verus-verified non-zero 32-byte base-stage closure digest validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF at least one byte of `d` is non-zero,
/// failing closed with `ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST` on the all-zero 32-byte digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_digest32_nonzero(d@),
            match res {
                Ok(()) => spec_digest32_nonzero(d@),
                Err(code) => {
                    code == ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST
                        && !spec_digest32_nonzero(d@)
                        && spec_digest32_all_zero(d@)
                },
            },
    )
)]
pub fn verify_base_stage_digest_nonzero(d: &[u8; 32]) -> Result<(), u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= BASE_STAGE_DIGEST_BYTES,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases BASE_STAGE_DIGEST_BYTES - i,
    ))]
    while i < BASE_STAGE_DIGEST_BYTES {
        if d[i] != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(0 <= idx < BASE_STAGE_DIGEST_BYTES as int && d@[idx] != 0u8);
            }
            return Ok(());
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_all_zero_digest32_not_nonzero(d@);
    }
    Err(ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST)
}

/// Verus-verified Option B base-stage private read-only permissions validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF `dir_mode == 0o500`
/// (`BASE_STAGE_DIR_MODE`) and `file_mode == 0o400` (`BASE_STAGE_FILE_MODE`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_stage_perms_private_ro(dir_mode, file_mode),
            match res {
                Ok(()) => {
                    dir_mode == BASE_STAGE_DIR_MODE
                        && file_mode == BASE_STAGE_FILE_MODE
                        && (dir_mode & 0o222u32) == 0u32
                        && (dir_mode & 0o077u32) == 0u32
                        && (file_mode & 0o333u32) == 0u32
                        && (file_mode & 0o077u32) == 0u32
                },
                Err(code) => {
                    !spec_stage_perms_private_ro(dir_mode, file_mode)
                        && (
                            (code == ERR_BASE_STAGE_BAD_DIR_MODE
                                && dir_mode != BASE_STAGE_DIR_MODE)
                            || (code == ERR_BASE_STAGE_BAD_FILE_MODE
                                && dir_mode == BASE_STAGE_DIR_MODE
                                && file_mode != BASE_STAGE_FILE_MODE)
                        )
                },
            },
    )
)]
pub fn verify_base_stage_permissions(dir_mode: u32, file_mode: u32) -> Result<(), u32> {
    if dir_mode != BASE_STAGE_DIR_MODE {
        return Err(ERR_BASE_STAGE_BAD_DIR_MODE);
    }
    if file_mode != BASE_STAGE_FILE_MODE {
        return Err(ERR_BASE_STAGE_BAD_FILE_MODE);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_base_stage_exact_mode_bit_invariants(dir_mode, file_mode);
    }
    Ok(())
}

/// Verus-verified strict Option B `LEAN_PATH` order validator (`[out_olean, staged_base]`).
///
/// Proves bidirectionally that `Ok(())` is returned IFF `out_idx == 0`,
/// `staged_idx == 1`, `entry_count == 2`, and `!raw_dir_leaked`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_lean_path_order_strict(
                out_idx,
                staged_idx,
                entry_count,
                raw_dir_leaked,
            ),
            match res {
                Ok(()) => {
                    out_idx == BASE_STAGE_OUT_OLEAN_IDX
                        && staged_idx == BASE_STAGE_STAGED_BASE_IDX
                        && out_idx < staged_idx
                        && entry_count == BASE_STAGE_LEAN_PATH_ENTRIES
                        && !raw_dir_leaked
                },
                Err(code) => {
                    !spec_lean_path_order_strict(
                        out_idx,
                        staged_idx,
                        entry_count,
                        raw_dir_leaked,
                    )
                        && (
                            (code == ERR_BASE_STAGE_WRONG_OUT_IDX
                                && out_idx != BASE_STAGE_OUT_OLEAN_IDX)
                            || (code == ERR_BASE_STAGE_WRONG_STAGED_IDX
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx != BASE_STAGE_STAGED_BASE_IDX)
                            || (code == ERR_BASE_STAGE_WRONG_ENTRY_COUNT
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx == BASE_STAGE_STAGED_BASE_IDX
                                && entry_count != BASE_STAGE_LEAN_PATH_ENTRIES)
                            || (code == ERR_BASE_STAGE_RAW_DIR_LEAKED
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx == BASE_STAGE_STAGED_BASE_IDX
                                && entry_count == BASE_STAGE_LEAN_PATH_ENTRIES
                                && raw_dir_leaked)
                        )
                },
            },
    )
)]
pub fn verify_staged_lean_path_order(
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
) -> Result<(), u32> {
    if out_idx != BASE_STAGE_OUT_OLEAN_IDX {
        return Err(ERR_BASE_STAGE_WRONG_OUT_IDX);
    }
    if staged_idx != BASE_STAGE_STAGED_BASE_IDX {
        return Err(ERR_BASE_STAGE_WRONG_STAGED_IDX);
    }
    if entry_count != BASE_STAGE_LEAN_PATH_ENTRIES {
        return Err(ERR_BASE_STAGE_WRONG_ENTRY_COUNT);
    }
    if raw_dir_leaked {
        return Err(ERR_BASE_STAGE_RAW_DIR_LEAKED);
    }
    Ok(())
}

/// Verus-verified Option B base-stage closure module count validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF
/// `1 <= module_count <= BASE_STAGE_MAX_MODULES` (`64`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_module_count_valid(module_count),
            match res {
                Ok(()) => module_count > 0usize && module_count <= BASE_STAGE_MAX_MODULES,
                Err(code) => {
                    !spec_module_count_valid(module_count)
                        && (
                            (code == ERR_BASE_STAGE_ZERO_MODULES && module_count == 0usize)
                            || (code == ERR_BASE_STAGE_TOO_MANY_MODULES
                                && module_count > BASE_STAGE_MAX_MODULES)
                        )
                },
            },
    )
)]
pub fn verify_base_stage_module_count(module_count: usize) -> Result<(), u32> {
    if module_count == 0usize {
        return Err(ERR_BASE_STAGE_ZERO_MODULES);
    }
    if module_count > BASE_STAGE_MAX_MODULES {
        return Err(ERR_BASE_STAGE_TOO_MANY_MODULES);
    }
    Ok(())
}

/// Verus-verified Option B base-stage policy witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedBaseStagePolicyWitness)` is minted IFF:
/// 1. Private read-only permissions hold (`dir_mode == 0o500`, `file_mode == 0o400`),
/// 2. Strict `LEAN_PATH` order `[out_olean, staged_base]` holds (`out_idx == 0`,
///    `staged_idx == 1`, `entry_count == 2`, `!raw_dir_leaked`),
/// 3. Closure module count is non-zero and bounded (`1 <= module_count <= 64`), AND
/// 4. The 32-byte closure BLAKE3 digest `closure_blake3` is non-zero.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_base_stage_policy_witness_valid(
                dir_mode,
                file_mode,
                out_idx,
                staged_idx,
                entry_count,
                raw_dir_leaked,
                module_count,
                closure_blake3,
            ),
            match res {
                Ok(w) => {
                    spec_stage_perms_private_ro(dir_mode, file_mode)
                        && spec_lean_path_order_strict(
                            out_idx,
                            staged_idx,
                            entry_count,
                            raw_dir_leaked,
                        )
                        && spec_module_count_valid(module_count)
                        && spec_digest32_nonzero(closure_blake3@)
                        && spec_stage_witness_dir_mode(w) == dir_mode
                        && spec_stage_witness_dir_mode(w) == BASE_STAGE_DIR_MODE
                        && spec_stage_witness_file_mode(w) == file_mode
                        && spec_stage_witness_file_mode(w) == BASE_STAGE_FILE_MODE
                        && spec_stage_witness_module_count(w) == module_count
                        && spec_stage_witness_module_count(w) > 0usize
                        && spec_stage_witness_module_count(w) <= BASE_STAGE_MAX_MODULES
                        && spec_stage_witness_closure_blake3(w) == closure_blake3
                        && spec_digest32_nonzero(spec_stage_witness_closure_blake3(w)@)
                },
                Err(code) => {
                    !spec_base_stage_policy_witness_valid(
                        dir_mode,
                        file_mode,
                        out_idx,
                        staged_idx,
                        entry_count,
                        raw_dir_leaked,
                        module_count,
                        closure_blake3,
                    )
                        && (
                            (code == ERR_BASE_STAGE_BAD_DIR_MODE
                                && dir_mode != BASE_STAGE_DIR_MODE)
                            || (code == ERR_BASE_STAGE_BAD_FILE_MODE
                                && dir_mode == BASE_STAGE_DIR_MODE
                                && file_mode != BASE_STAGE_FILE_MODE)
                            || (code == ERR_BASE_STAGE_WRONG_OUT_IDX
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && out_idx != BASE_STAGE_OUT_OLEAN_IDX)
                            || (code == ERR_BASE_STAGE_WRONG_STAGED_IDX
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx != BASE_STAGE_STAGED_BASE_IDX)
                            || (code == ERR_BASE_STAGE_WRONG_ENTRY_COUNT
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx == BASE_STAGE_STAGED_BASE_IDX
                                && entry_count != BASE_STAGE_LEAN_PATH_ENTRIES)
                            || (code == ERR_BASE_STAGE_RAW_DIR_LEAKED
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && out_idx == BASE_STAGE_OUT_OLEAN_IDX
                                && staged_idx == BASE_STAGE_STAGED_BASE_IDX
                                && entry_count == BASE_STAGE_LEAN_PATH_ENTRIES
                                && raw_dir_leaked)
                            || (code == ERR_BASE_STAGE_ZERO_MODULES
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && spec_lean_path_order_strict(
                                    out_idx,
                                    staged_idx,
                                    entry_count,
                                    raw_dir_leaked,
                                )
                                && module_count == 0usize)
                            || (code == ERR_BASE_STAGE_TOO_MANY_MODULES
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && spec_lean_path_order_strict(
                                    out_idx,
                                    staged_idx,
                                    entry_count,
                                    raw_dir_leaked,
                                )
                                && module_count > BASE_STAGE_MAX_MODULES)
                            || (code == ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST
                                && spec_stage_perms_private_ro(dir_mode, file_mode)
                                && spec_lean_path_order_strict(
                                    out_idx,
                                    staged_idx,
                                    entry_count,
                                    raw_dir_leaked,
                                )
                                && spec_module_count_valid(module_count)
                                && !spec_digest32_nonzero(closure_blake3@))
                        )
                },
            },
    )
)]
pub fn verify_base_stage_policy_witness(
    dir_mode: u32,
    file_mode: u32,
    out_idx: usize,
    staged_idx: usize,
    entry_count: usize,
    raw_dir_leaked: bool,
    module_count: usize,
    closure_blake3: [u8; 32],
) -> Result<VerifiedBaseStagePolicyWitness, u32> {
    if let Err(code) = verify_base_stage_permissions(dir_mode, file_mode) {
        return Err(code);
    }
    if let Err(code) = verify_staged_lean_path_order(
        out_idx,
        staged_idx,
        entry_count,
        raw_dir_leaked,
    ) {
        return Err(code);
    }
    if let Err(code) = verify_base_stage_module_count(module_count) {
        return Err(code);
    }
    if let Err(code) = verify_base_stage_digest_nonzero(&closure_blake3) {
        return Err(code);
    }
    Ok(VerifiedBaseStagePolicyWitness {
        dir_mode,
        file_mode,
        module_count,
        closure_blake3,
    })
}
