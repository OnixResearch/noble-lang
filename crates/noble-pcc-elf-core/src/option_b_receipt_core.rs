//! Verus-verified `#![no_std]` Option B Triple-Kernel Release-Receipt Custody,
//! Quorum Admission, Non-Zero Custody Digests, and Non-Forgeable Witness Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Strict required `nanoda_bin` stack limit in bytes (`8_388_608` = 8 MiB, TCB Invariant #6).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_RECEIPT_NANODA_STACK_BYTES: u64 = 8_388_608u64;

/// Maximum permitted Lean axiom count (`3`: `propext`, `Classical.choice`, `Quot.sound` only).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_RECEIPT_MAX_AXIOMS: usize = 3usize;

/// Fixed byte length of an Option B custody BLAKE3-256 digest (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_RECEIPT_DIGEST_BYTES: usize = 32usize;

/// Fail-closed error code: `nanoda_stack_bytes != OPTB_RECEIPT_NANODA_STACK_BYTES` (`8_388_608`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_WRONG_NANODA_STACK: u32 = 1u32;

/// Fail-closed error code: `nanoda_decls == 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_NANODA_DECLS: u32 = 2u32;

/// Fail-closed error code: `con-ron --verified --jobs=1` did not pass.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_CON_RON_FAILED: u32 = 3u32;

/// Fail-closed error code: `con_ron_decls == 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_CON_RON_DECLS: u32 = 4u32;

/// Fail-closed error code: `leanchecker-paranoid --fresh` did not pass.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_PARANOID_FAILED: u32 = 5u32;

/// Fail-closed error code: `axiom_count > OPTB_RECEIPT_MAX_AXIOMS` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_EXCESS_AXIOMS: u32 = 6u32;

/// Fail-closed error code: a 32-byte Option B custody digest is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_DIGEST: u32 = 7u32;

/// Fail-closed error code: `artifact_blake3` is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_ARTIFACT_DIGEST: u32 = 8u32;

/// Fail-closed error code: `export_blake3` is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_EXPORT_DIGEST: u32 = 9u32;

/// Fail-closed error code: `base_closure_blake3` is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_RECEIPT_ZERO_BASE_CLOSURE_DIGEST: u32 = 10u32;

/// Non-forgeable private-field witness minted ONLY by [`verify_option_b_receipt_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::option_b_receipt_core::VerifiedOptionBReceiptWitness;
/// let _forged = VerifiedOptionBReceiptWitness {
///     nanoda_stack_bytes: 8_388_608,
///     nanoda_decls: 1,
///     con_ron_decls: 1,
///     axiom_count: 3,
///     artifact_blake3: [1u8; 32],
///     export_blake3: [2u8; 32],
///     base_closure_blake3: [3u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedOptionBReceiptWitness {
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_decls: u64,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedOptionBReceiptWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_nanoda_stack_bytes(*self)))]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_nanoda_decls(*self)))]
    pub const fn nanoda_decls(&self) -> u64 {
        self.nanoda_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_con_ron_decls(*self)))]
    pub const fn con_ron_decls(&self) -> u64 {
        self.con_ron_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_axiom_count(*self)))]
    pub const fn axiom_count(&self) -> usize {
        self.axiom_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_artifact_blake3(*self)))]
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_export_blake3(*self)))]
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_receipt_witness_base_closure_blake3(*self)))]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_receipt_witness_nanoda_stack_bytes(
    w: VerifiedOptionBReceiptWitness,
) -> u64 {
    w.nanoda_stack_bytes
}

pub closed spec fn spec_receipt_witness_nanoda_decls(
    w: VerifiedOptionBReceiptWitness,
) -> u64 {
    w.nanoda_decls
}

pub closed spec fn spec_receipt_witness_con_ron_decls(
    w: VerifiedOptionBReceiptWitness,
) -> u64 {
    w.con_ron_decls
}

pub closed spec fn spec_receipt_witness_axiom_count(
    w: VerifiedOptionBReceiptWitness,
) -> usize {
    w.axiom_count
}

pub closed spec fn spec_receipt_witness_artifact_blake3(
    w: VerifiedOptionBReceiptWitness,
) -> [u8; 32] {
    w.artifact_blake3
}

pub closed spec fn spec_receipt_witness_export_blake3(
    w: VerifiedOptionBReceiptWitness,
) -> [u8; 32] {
    w.export_blake3
}

pub closed spec fn spec_receipt_witness_base_closure_blake3(
    w: VerifiedOptionBReceiptWitness,
) -> [u8; 32] {
    w.base_closure_blake3
}

/// Exact non-zero 32-byte digest predicate: length is 32 and at least one byte is non-zero.
pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == OPTB_RECEIPT_DIGEST_BYTES as int
        && exists|k: int|
            0 <= k < OPTB_RECEIPT_DIGEST_BYTES as int && #[trigger] d[k] != 0u8
}

/// Exact Option B triple-kernel quorum predicate:
/// 1. `nanoda_stack == 8_388_608` (strict 8 MiB `nanoda_bin` stack limit),
/// 2. `nanoda_decls > 0` (`nanoda_bin` verified at least one declaration),
/// 3. `con_ron_passed && con_ron_decls > 0` (`con-ron --verified --jobs=1` passed and verified declarations),
/// 4. `paranoid_passed` (`leanchecker-paranoid --fresh` passed),
/// 5. `axiom_count <= 3` (at most the 3 standard Lean axioms).
pub open spec fn spec_triple_kernel_quorum(
    nanoda_stack: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
) -> bool {
    nanoda_stack == OPTB_RECEIPT_NANODA_STACK_BYTES
        && nanoda_decls > 0u64
        && con_ron_passed
        && con_ron_decls > 0u64
        && paranoid_passed
        && axiom_count <= OPTB_RECEIPT_MAX_AXIOMS
}

/// Exact Option B receipt custody digest validity predicate:
/// all three 32-byte BLAKE3 custody digests (`artifact_blake3`, `export_blake3`,
/// `base_closure_blake3`) are non-zero.
pub open spec fn spec_custody_digests_valid(
    artifact_blake3: Seq<u8>,
    export_blake3: Seq<u8>,
    base_closure_blake3: Seq<u8>,
) -> bool {
    spec_digest32_nonzero(artifact_blake3)
        && spec_digest32_nonzero(export_blake3)
        && spec_digest32_nonzero(base_closure_blake3)
}

/// Complete Option B release-receipt witness validity predicate:
/// both [`spec_triple_kernel_quorum`] and [`spec_custody_digests_valid`] hold simultaneously.
pub open spec fn spec_option_b_receipt_witness_valid(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
) -> bool {
    spec_triple_kernel_quorum(
        nanoda_stack_bytes,
        nanoda_decls,
        con_ron_passed,
        con_ron_decls,
        paranoid_passed,
        axiom_count,
    )
        && spec_custody_digests_valid(
            artifact_blake3@,
            export_blake3@,
            base_closure_blake3@,
        )
}

/// All-zero 32-byte sequence predicate.
pub open spec fn spec_digest32_all_zero(d: Seq<u8>) -> bool {
    d.len() == OPTB_RECEIPT_DIGEST_BYTES as int
        && (forall|k: int| 0 <= k < OPTB_RECEIPT_DIGEST_BYTES as int ==> #[trigger] d[k] == 0u8)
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
            0 <= k < OPTB_RECEIPT_DIGEST_BYTES as int && #[trigger] d[k] != 0u8;
        assert(d[k] == 0u8);
        assert(false);
    }
}

/// Constructive refutation: any `nanoda_stack_bytes != 8_388_608` (strict 8 MiB limit)
/// NEVER satisfies `spec_triple_kernel_quorum` or `spec_option_b_receipt_witness_valid`
/// and can NEVER mint `VerifiedOptionBReceiptWitness`.
pub proof fn lemma_receipt_wrong_nanoda_stack_rejected(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
)
    requires
        nanoda_stack_bytes != OPTB_RECEIPT_NANODA_STACK_BYTES,
    ensures
        !spec_triple_kernel_quorum(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
        ),
        !spec_option_b_receipt_witness_valid(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
            artifact_blake3,
            export_blake3,
            base_closure_blake3,
        ),
{
}

/// Constructive refutation: any missing kernel in the Option B triple-kernel quorum
/// (`nanoda_decls == 0 || !con_ron_passed || con_ron_decls == 0 || !paranoid_passed`)
/// NEVER satisfies `spec_triple_kernel_quorum` or `spec_option_b_receipt_witness_valid`
/// and can NEVER mint `VerifiedOptionBReceiptWitness`.
pub proof fn lemma_receipt_missing_kernel_quorum_rejected(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
)
    requires
        nanoda_decls == 0u64 || !con_ron_passed || con_ron_decls == 0u64 || !paranoid_passed,
    ensures
        !spec_triple_kernel_quorum(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
        ),
        !spec_option_b_receipt_witness_valid(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
            artifact_blake3,
            export_blake3,
            base_closure_blake3,
        ),
{
}

/// Constructive refutation: any receipt declaring `axiom_count > 3` (`OPTB_RECEIPT_MAX_AXIOMS`)
/// NEVER satisfies `spec_triple_kernel_quorum` or `spec_option_b_receipt_witness_valid`
/// and can NEVER mint `VerifiedOptionBReceiptWitness`.
pub proof fn lemma_receipt_excess_axioms_rejected(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
)
    requires
        axiom_count > OPTB_RECEIPT_MAX_AXIOMS,
    ensures
        !spec_triple_kernel_quorum(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
        ),
        !spec_option_b_receipt_witness_valid(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
            artifact_blake3,
            export_blake3,
            base_closure_blake3,
        ),
{
}

/// Constructive refutation: if any of `artifact_blake3`, `export_blake3`, or
/// `base_closure_blake3` is all-zero, `spec_custody_digests_valid` and
/// `spec_option_b_receipt_witness_valid` NEVER hold, so `VerifiedOptionBReceiptWitness`
/// can NEVER be minted.
pub proof fn lemma_receipt_zero_custody_digest_rejected(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
)
    requires
        spec_digest32_all_zero(artifact_blake3@)
            || spec_digest32_all_zero(export_blake3@)
            || spec_digest32_all_zero(base_closure_blake3@),
    ensures
        !spec_custody_digests_valid(
            artifact_blake3@,
            export_blake3@,
            base_closure_blake3@,
        ),
        !spec_option_b_receipt_witness_valid(
            nanoda_stack_bytes,
            nanoda_decls,
            con_ron_passed,
            con_ron_decls,
            paranoid_passed,
            axiom_count,
            artifact_blake3,
            export_blake3,
            base_closure_blake3,
        ),
{
    if spec_digest32_all_zero(artifact_blake3@) {
        lemma_all_zero_digest32_not_nonzero(artifact_blake3@);
    } else if spec_digest32_all_zero(export_blake3@) {
        lemma_all_zero_digest32_not_nonzero(export_blake3@);
    } else {
        lemma_all_zero_digest32_not_nonzero(base_closure_blake3@);
    }
}

} // verus!

/// Verus-verified non-zero 32-byte Option B custody digest validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF at least one byte of `d` is non-zero,
/// failing closed with `ERR_RECEIPT_ZERO_DIGEST` on the all-zero 32-byte digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_digest32_nonzero(d@),
            match res {
                Ok(()) => spec_digest32_nonzero(d@),
                Err(code) => {
                    code == ERR_RECEIPT_ZERO_DIGEST
                        && !spec_digest32_nonzero(d@)
                        && spec_digest32_all_zero(d@)
                },
            },
    )
)]
pub fn verify_option_b_digest_nonzero(d: &[u8; 32]) -> Result<(), u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= OPTB_RECEIPT_DIGEST_BYTES,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases OPTB_RECEIPT_DIGEST_BYTES - i,
    ))]
    while i < OPTB_RECEIPT_DIGEST_BYTES {
        if d[i] != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(0 <= idx < OPTB_RECEIPT_DIGEST_BYTES as int && d@[idx] != 0u8);
            }
            return Ok(());
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_all_zero_digest32_not_nonzero(d@);
    }
    Err(ERR_RECEIPT_ZERO_DIGEST)
}

/// Verus-verified Option B triple-kernel quorum validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF `nanoda_stack_bytes == 8_388_608`,
/// `nanoda_decls > 0`, `con_ron_passed && con_ron_decls > 0`, `paranoid_passed`, and
/// `axiom_count <= 3`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_triple_kernel_quorum(
                nanoda_stack_bytes,
                nanoda_decls,
                con_ron_passed,
                con_ron_decls,
                paranoid_passed,
                axiom_count,
            ),
            match res {
                Ok(()) => {
                    nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                        && nanoda_decls > 0u64
                        && con_ron_passed
                        && con_ron_decls > 0u64
                        && paranoid_passed
                        && axiom_count <= OPTB_RECEIPT_MAX_AXIOMS
                },
                Err(code) => {
                    !spec_triple_kernel_quorum(
                        nanoda_stack_bytes,
                        nanoda_decls,
                        con_ron_passed,
                        con_ron_decls,
                        paranoid_passed,
                        axiom_count,
                    )
                        && (
                            (code == ERR_RECEIPT_WRONG_NANODA_STACK
                                && nanoda_stack_bytes != OPTB_RECEIPT_NANODA_STACK_BYTES)
                            || (code == ERR_RECEIPT_ZERO_NANODA_DECLS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls == 0u64)
                            || (code == ERR_RECEIPT_CON_RON_FAILED
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && !con_ron_passed)
                            || (code == ERR_RECEIPT_ZERO_CON_RON_DECLS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls == 0u64)
                            || (code == ERR_RECEIPT_PARANOID_FAILED
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls > 0u64
                                && !paranoid_passed)
                            || (code == ERR_RECEIPT_EXCESS_AXIOMS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls > 0u64
                                && paranoid_passed
                                && axiom_count > OPTB_RECEIPT_MAX_AXIOMS)
                        )
                },
            },
    )
)]
pub fn verify_option_b_triple_kernel_quorum(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
) -> Result<(), u32> {
    if nanoda_stack_bytes != OPTB_RECEIPT_NANODA_STACK_BYTES {
        return Err(ERR_RECEIPT_WRONG_NANODA_STACK);
    }
    if nanoda_decls == 0u64 {
        return Err(ERR_RECEIPT_ZERO_NANODA_DECLS);
    }
    if !con_ron_passed {
        return Err(ERR_RECEIPT_CON_RON_FAILED);
    }
    if con_ron_decls == 0u64 {
        return Err(ERR_RECEIPT_ZERO_CON_RON_DECLS);
    }
    if !paranoid_passed {
        return Err(ERR_RECEIPT_PARANOID_FAILED);
    }
    if axiom_count > OPTB_RECEIPT_MAX_AXIOMS {
        return Err(ERR_RECEIPT_EXCESS_AXIOMS);
    }
    Ok(())
}

/// Verus-verified Option B receipt custody digests validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF `artifact_blake3`,
/// `export_blake3`, and `base_closure_blake3` are each non-zero across their 32 bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_custody_digests_valid(
                artifact_blake3@,
                export_blake3@,
                base_closure_blake3@,
            ),
            match res {
                Ok(()) => {
                    spec_digest32_nonzero(artifact_blake3@)
                        && spec_digest32_nonzero(export_blake3@)
                        && spec_digest32_nonzero(base_closure_blake3@)
                },
                Err(code) => {
                    !spec_custody_digests_valid(
                        artifact_blake3@,
                        export_blake3@,
                        base_closure_blake3@,
                    )
                        && (
                            (code == ERR_RECEIPT_ZERO_ARTIFACT_DIGEST
                                && !spec_digest32_nonzero(artifact_blake3@)
                                && spec_digest32_all_zero(artifact_blake3@))
                            || (code == ERR_RECEIPT_ZERO_EXPORT_DIGEST
                                && spec_digest32_nonzero(artifact_blake3@)
                                && !spec_digest32_nonzero(export_blake3@)
                                && spec_digest32_all_zero(export_blake3@))
                            || (code == ERR_RECEIPT_ZERO_BASE_CLOSURE_DIGEST
                                && spec_digest32_nonzero(artifact_blake3@)
                                && spec_digest32_nonzero(export_blake3@)
                                && !spec_digest32_nonzero(base_closure_blake3@)
                                && spec_digest32_all_zero(base_closure_blake3@))
                        )
                },
            },
    )
)]
pub fn verify_option_b_custody_digests(
    artifact_blake3: &[u8; 32],
    export_blake3: &[u8; 32],
    base_closure_blake3: &[u8; 32],
) -> Result<(), u32> {
    if verify_option_b_digest_nonzero(artifact_blake3).is_err() {
        return Err(ERR_RECEIPT_ZERO_ARTIFACT_DIGEST);
    }
    if verify_option_b_digest_nonzero(export_blake3).is_err() {
        return Err(ERR_RECEIPT_ZERO_EXPORT_DIGEST);
    }
    if verify_option_b_digest_nonzero(base_closure_blake3).is_err() {
        return Err(ERR_RECEIPT_ZERO_BASE_CLOSURE_DIGEST);
    }
    Ok(())
}

/// Verus-verified Option B release-receipt witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedOptionBReceiptWitness)` is minted IFF:
/// 1. The strict Option B triple-kernel quorum holds (`nanoda_stack_bytes == 8_388_608`,
///    `nanoda_decls > 0`, `con_ron_passed && con_ron_decls > 0`, `paranoid_passed`,
///    `axiom_count <= 3`), AND
/// 2. All three 32-byte custody digests (`artifact_blake3`, `export_blake3`,
///    `base_closure_blake3`) are non-zero.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_option_b_receipt_witness_valid(
                nanoda_stack_bytes,
                nanoda_decls,
                con_ron_passed,
                con_ron_decls,
                paranoid_passed,
                axiom_count,
                artifact_blake3,
                export_blake3,
                base_closure_blake3,
            ),
            match res {
                Ok(w) => {
                    spec_triple_kernel_quorum(
                        nanoda_stack_bytes,
                        nanoda_decls,
                        con_ron_passed,
                        con_ron_decls,
                        paranoid_passed,
                        axiom_count,
                    )
                        && spec_custody_digests_valid(
                            artifact_blake3@,
                            export_blake3@,
                            base_closure_blake3@,
                        )
                        && spec_receipt_witness_nanoda_stack_bytes(w) == nanoda_stack_bytes
                        && spec_receipt_witness_nanoda_stack_bytes(w)
                            == OPTB_RECEIPT_NANODA_STACK_BYTES
                        && spec_receipt_witness_nanoda_decls(w) == nanoda_decls
                        && spec_receipt_witness_nanoda_decls(w) > 0u64
                        && spec_receipt_witness_con_ron_decls(w) == con_ron_decls
                        && spec_receipt_witness_con_ron_decls(w) > 0u64
                        && spec_receipt_witness_axiom_count(w) == axiom_count
                        && spec_receipt_witness_axiom_count(w) <= OPTB_RECEIPT_MAX_AXIOMS
                        && spec_receipt_witness_artifact_blake3(w) == artifact_blake3
                        && spec_receipt_witness_export_blake3(w) == export_blake3
                        && spec_receipt_witness_base_closure_blake3(w) == base_closure_blake3
                        && spec_digest32_nonzero(spec_receipt_witness_artifact_blake3(w)@)
                        && spec_digest32_nonzero(spec_receipt_witness_export_blake3(w)@)
                        && spec_digest32_nonzero(spec_receipt_witness_base_closure_blake3(w)@)
                },
                Err(code) => {
                    !spec_option_b_receipt_witness_valid(
                        nanoda_stack_bytes,
                        nanoda_decls,
                        con_ron_passed,
                        con_ron_decls,
                        paranoid_passed,
                        axiom_count,
                        artifact_blake3,
                        export_blake3,
                        base_closure_blake3,
                    )
                        && (
                            (code == ERR_RECEIPT_WRONG_NANODA_STACK
                                && nanoda_stack_bytes != OPTB_RECEIPT_NANODA_STACK_BYTES)
                            || (code == ERR_RECEIPT_ZERO_NANODA_DECLS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls == 0u64)
                            || (code == ERR_RECEIPT_CON_RON_FAILED
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && !con_ron_passed)
                            || (code == ERR_RECEIPT_ZERO_CON_RON_DECLS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls == 0u64)
                            || (code == ERR_RECEIPT_PARANOID_FAILED
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls > 0u64
                                && !paranoid_passed)
                            || (code == ERR_RECEIPT_EXCESS_AXIOMS
                                && nanoda_stack_bytes == OPTB_RECEIPT_NANODA_STACK_BYTES
                                && nanoda_decls > 0u64
                                && con_ron_passed
                                && con_ron_decls > 0u64
                                && paranoid_passed
                                && axiom_count > OPTB_RECEIPT_MAX_AXIOMS)
                            || (code == ERR_RECEIPT_ZERO_ARTIFACT_DIGEST
                                && spec_triple_kernel_quorum(
                                    nanoda_stack_bytes,
                                    nanoda_decls,
                                    con_ron_passed,
                                    con_ron_decls,
                                    paranoid_passed,
                                    axiom_count,
                                )
                                && !spec_digest32_nonzero(artifact_blake3@))
                            || (code == ERR_RECEIPT_ZERO_EXPORT_DIGEST
                                && spec_triple_kernel_quorum(
                                    nanoda_stack_bytes,
                                    nanoda_decls,
                                    con_ron_passed,
                                    con_ron_decls,
                                    paranoid_passed,
                                    axiom_count,
                                )
                                && spec_digest32_nonzero(artifact_blake3@)
                                && !spec_digest32_nonzero(export_blake3@))
                            || (code == ERR_RECEIPT_ZERO_BASE_CLOSURE_DIGEST
                                && spec_triple_kernel_quorum(
                                    nanoda_stack_bytes,
                                    nanoda_decls,
                                    con_ron_passed,
                                    con_ron_decls,
                                    paranoid_passed,
                                    axiom_count,
                                )
                                && spec_digest32_nonzero(artifact_blake3@)
                                && spec_digest32_nonzero(export_blake3@)
                                && !spec_digest32_nonzero(base_closure_blake3@))
                        )
                },
            },
    )
)]
pub fn verify_option_b_receipt_witness(
    nanoda_stack_bytes: u64,
    nanoda_decls: u64,
    con_ron_passed: bool,
    con_ron_decls: u64,
    paranoid_passed: bool,
    axiom_count: usize,
    artifact_blake3: [u8; 32],
    export_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
) -> Result<VerifiedOptionBReceiptWitness, u32> {
    if let Err(code) = verify_option_b_triple_kernel_quorum(
        nanoda_stack_bytes,
        nanoda_decls,
        con_ron_passed,
        con_ron_decls,
        paranoid_passed,
        axiom_count,
    ) {
        return Err(code);
    }
    if let Err(code) =
        verify_option_b_custody_digests(&artifact_blake3, &export_blake3, &base_closure_blake3)
    {
        return Err(code);
    }
    Ok(VerifiedOptionBReceiptWitness {
        nanoda_stack_bytes,
        nanoda_decls,
        con_ron_decls,
        axiom_count,
        artifact_blake3,
        export_blake3,
        base_closure_blake3,
    })
}
