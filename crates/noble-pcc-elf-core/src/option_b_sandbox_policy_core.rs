//! Verus-verified `#![no_std]` Option B Sandbox Isolation Policy, `bwrap` RO/RW
//! Bind-Mount Disjointness, Seccomp & Clean-Env Allowlist, Bounded Resource Quotas,
//! Non-Zero Receipt Custody Digest, and Non-Forgeable Witness Core.
//!
//! Shifts Option B sandbox enforcement invariants left into Verus SMT proofs:
//! - Isolation: network namespace disabled (`--unshare-all`), user namespaces disabled
//!   (`--disable-userns --assert-userns-disabled`), all Linux capabilities dropped
//!   (`--cap-drop ALL`), environment cleared (`env_clear()`) with zero forbidden env vars,
//!   and Linux x86_64 cBPF seccomp denylist filter active with bounded non-empty bytecode.
//! - Mount Disjointness: `bwrap` RO mount mask and RW mount mask are strictly bitwise
//!   disjoint (`(ro & rw) == 0`), `/nix/store` is strictly read-only, `/nix/store`, `/base`,
//!   and `/in` are NEVER writable, `/base` is mounted RO whenever a staged base closure is
//!   active, `/tmp` tmpfs is bound, and zero unknown mount bits are accepted.
//! - Bounded Quotas: CPU seconds, address space, nproc, `/work` tmpfs, `/out` tmpfs,
//!   wall-clock timeout, and export size caps are all strictly positive (`> 0`) and bounded
//!   above by hard fail-closed ceilings.
//! - Receipt Custody: the 32-byte preflight/custody BLAKE3 digest is strictly non-zero.
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero proof bypasses, zero `..`
//! struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fixed byte length of a sandbox preflight/custody BLAKE3-256 digest (`32` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_DIGEST_BYTES: usize = 32usize;

/// `bwrap` mount bit for `/nix/store` (mandatory read-only).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_NIX_STORE: u32 = 0x01u32;

/// `bwrap` mount bit for `/base` staged `.olean` closure (strictly read-only when present).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_BASE: u32 = 0x02u32;

/// `bwrap` mount bit for `/in` source snapshot (strictly read-only).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_IN: u32 = 0x04u32;

/// `bwrap` mount bit for `/work` scratch dir (RW in stage-1, RO in stage-2).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_WORK: u32 = 0x08u32;

/// `bwrap` mount bit for `/out` bounded export tmpfs (stage-2).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_OUT: u32 = 0x10u32;

/// `bwrap` mount bit for `/tmp` bounded ephemeral tmpfs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_TMP: u32 = 0x20u32;

/// Bitmask of mounts that MUST NEVER be writable (`NIX_STORE | BASE | IN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_PROTECTED_RO_MASK: u32 = 0x07u32;

/// Bitmask of all recognized Option B sandbox mount slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MOUNT_VALID_MASK: u32 = 0x3Fu32;

/// Hard upper bound on `prlimit --cpu` seconds (`3,600` seconds = 1 hour).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_CPU_SECONDS: u64 = 3_600u64;

/// Hard upper bound on `prlimit --as` virtual address space (`64` GiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_ADDRESS_SPACE_BYTES: u64 = 68_719_476_736u64;

/// Hard upper bound on `prlimit --nproc` (`65,536`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_NPROC: u64 = 65_536u64;

/// Hard upper bound on `/work` tmpfs size (`4` GiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_WORK_TMPFS_BYTES: u64 = 4_294_967_296u64;

/// Hard upper bound on `/out` tmpfs size (`4` GiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_OUT_TMPFS_BYTES: u64 = 4_294_967_296u64;

/// Hard upper bound on sandbox wall-clock timeout (`3,600,000` ms = 1 hour).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_WALL_TIMEOUT_MS: u64 = 3_600_000u64;

/// Hard upper bound on streamed NDJSON export bytes (`512` MiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_EXPORT_BYTES: usize = 536_870_912usize;

/// Hard upper bound on cBPF seccomp program byte length (`64` KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_MAX_SECCOMP_BPF_BYTES: usize = 65_536usize;

/// Fail-closed error code: network namespace is not disabled.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_NETWORK_ENABLED: u32 = 1u32;

/// Fail-closed error code: nested user namespaces are not disabled.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_USERNS_ENABLED: u32 = 2u32;

/// Fail-closed error code: Linux capabilities were not all dropped.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_CAPS_NOT_DROPPED: u32 = 3u32;

/// Fail-closed error code: environment not cleared or forbidden env var present.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_ENV_NOT_CLEAN: u32 = 4u32;

/// Fail-closed error code: seccomp cBPF filter inactive or length out of bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_SECCOMP_INACTIVE: u32 = 5u32;

/// Fail-closed error code: unrecognized mount bit in RO or RW mask.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_UNKNOWN_MOUNT_BIT: u32 = 6u32;

/// Fail-closed error code: RO and RW bind-mount masks overlap.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_MOUNT_RO_RW_OVERLAP: u32 = 7u32;

/// Fail-closed error code: protected RO mount (`/nix/store`, `/base`, `/in`) marked writable.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_PROTECTED_MOUNT_WRITABLE: u32 = 8u32;

/// Fail-closed error code: mandatory `/nix/store`, `/base` (when staged), or `/tmp` mount missing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_MANDATORY_MOUNT_MISSING: u32 = 9u32;

/// Fail-closed error code: CPU seconds cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_CPU_CAP: u32 = 10u32;

/// Fail-closed error code: address space cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_AS_CAP: u32 = 11u32;

/// Fail-closed error code: nproc cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_NPROC_CAP: u32 = 12u32;

/// Fail-closed error code: work or out tmpfs cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_TMPFS_CAP: u32 = 13u32;

/// Fail-closed error code: wall-clock timeout cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_WALL_TIMEOUT: u32 = 14u32;

/// Fail-closed error code: max export byte cap is zero or exceeds ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_BAD_EXPORT_CAP: u32 = 15u32;

/// Fail-closed error code: 32-byte sandbox custody BLAKE3 digest is all-zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ERR_SANDBOX_ZERO_CUSTODY_DIGEST: u32 = 16u32;

/// Non-forgeable private-field witness minted ONLY by [`verify_sandbox_policy_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness;
/// let _forged = VerifiedSandboxPolicyWitness {
///     cpu_seconds_cap: 60,
///     address_space_bytes_cap: 8 << 30,
///     nproc_cap: 64,
///     work_tmpfs_bytes_cap: 256 << 20,
///     out_tmpfs_bytes_cap: 192 << 20,
///     wall_timeout_ms: 60_000,
///     max_export_bytes: 128 << 20,
///     ro_mount_mask: 0x05,
///     rw_mount_mask: 0x28,
///     custody_blake3: [1u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0277
/// use noble_pcc_elf_core::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness;
/// fn clone_forbidden(w: &VerifiedSandboxPolicyWitness) -> VerifiedSandboxPolicyWitness {
///     VerifiedSandboxPolicyWitness::clone(w)
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSandboxPolicyWitness {
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    custody_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSandboxPolicyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_cpu_seconds(*self)))]
    pub const fn cpu_seconds_cap(&self) -> u64 {
        self.cpu_seconds_cap
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_address_space(*self)))]
    pub const fn address_space_bytes_cap(&self) -> u64 {
        self.address_space_bytes_cap
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_nproc(*self)))]
    pub const fn nproc_cap(&self) -> u64 {
        self.nproc_cap
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_work_tmpfs(*self)))]
    pub const fn work_tmpfs_bytes_cap(&self) -> u64 {
        self.work_tmpfs_bytes_cap
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_out_tmpfs(*self)))]
    pub const fn out_tmpfs_bytes_cap(&self) -> u64 {
        self.out_tmpfs_bytes_cap
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_wall_timeout_ms(*self)))]
    pub const fn wall_timeout_ms(&self) -> u64 {
        self.wall_timeout_ms
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_max_export_bytes(*self)))]
    pub const fn max_export_bytes(&self) -> usize {
        self.max_export_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_ro_mount_mask(*self)))]
    pub const fn ro_mount_mask(&self) -> u32 {
        self.ro_mount_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_rw_mount_mask(*self)))]
    pub const fn rw_mount_mask(&self) -> u32 {
        self.rw_mount_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sandbox_witness_custody_blake3(*self)))]
    pub const fn custody_blake3(&self) -> [u8; 32] {
        self.custody_blake3
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_sandbox_witness_cpu_seconds(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.cpu_seconds_cap
}

pub closed spec fn spec_sandbox_witness_address_space(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.address_space_bytes_cap
}

pub closed spec fn spec_sandbox_witness_nproc(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.nproc_cap
}

pub closed spec fn spec_sandbox_witness_work_tmpfs(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.work_tmpfs_bytes_cap
}

pub closed spec fn spec_sandbox_witness_out_tmpfs(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.out_tmpfs_bytes_cap
}

pub closed spec fn spec_sandbox_witness_wall_timeout_ms(w: VerifiedSandboxPolicyWitness) -> u64 {
    w.wall_timeout_ms
}

pub closed spec fn spec_sandbox_witness_max_export_bytes(w: VerifiedSandboxPolicyWitness) -> usize {
    w.max_export_bytes
}

pub closed spec fn spec_sandbox_witness_ro_mount_mask(w: VerifiedSandboxPolicyWitness) -> u32 {
    w.ro_mount_mask
}

pub closed spec fn spec_sandbox_witness_rw_mount_mask(w: VerifiedSandboxPolicyWitness) -> u32 {
    w.rw_mount_mask
}

pub closed spec fn spec_sandbox_witness_custody_blake3(w: VerifiedSandboxPolicyWitness) -> [u8; 32] {
    w.custody_blake3
}

/// Exact non-zero 32-byte custody digest predicate.
pub open spec fn spec_sandbox_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == SANDBOX_DIGEST_BYTES as int
        && exists|k: int|
            0 <= k < SANDBOX_DIGEST_BYTES as int && #[trigger] d[k] != 0u8
}

/// All-zero 32-byte sequence predicate.
pub open spec fn spec_sandbox_digest32_all_zero(d: Seq<u8>) -> bool {
    d.len() == SANDBOX_DIGEST_BYTES as int
        && (forall|k: int| 0 <= k < SANDBOX_DIGEST_BYTES as int ==> #[trigger] d[k] == 0u8)
}

/// Strict Option B sandbox process-isolation predicate:
/// network disabled, nested userns disabled, all caps dropped, env cleared with zero
/// forbidden env vars, and seccomp cBPF denylist active with bounded non-empty bytecode.
pub open spec fn spec_sandbox_isolation_strict(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
) -> bool {
    network_disabled
        && userns_disabled
        && caps_dropped_all
        && env_cleared
        && forbidden_env_count == 0usize
        && seccomp_active
        && seccomp_bpf_len > 0usize
        && seccomp_bpf_len <= SANDBOX_MAX_SECCOMP_BPF_BYTES
}

/// Strict Option B `bwrap` RO/RW bind-mount disjointness predicate:
/// - zero unknown mount bits in RO or RW masks,
/// - `(ro_mount_mask & rw_mount_mask) == 0` (no mount is both RO and RW),
/// - `(rw_mount_mask & SANDBOX_MOUNT_PROTECTED_RO_MASK) == 0` (`/nix/store`, `/base`, `/in` never writable),
/// - `/nix/store` mounted RO, `/tmp` tmpfs mounted RW, and `/base` mounted RO whenever `has_staged_base`.
pub open spec fn spec_sandbox_mounts_disjoint(
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
) -> bool {
    ((ro_mount_mask | rw_mount_mask) & !SANDBOX_MOUNT_VALID_MASK) == 0u32
        && (ro_mount_mask & rw_mount_mask) == 0u32
        && (rw_mount_mask & SANDBOX_MOUNT_PROTECTED_RO_MASK) == 0u32
        && (ro_mount_mask & SANDBOX_MOUNT_NIX_STORE) != 0u32
        && (rw_mount_mask & SANDBOX_MOUNT_TMP) != 0u32
        && (!has_staged_base || (ro_mount_mask & SANDBOX_MOUNT_BASE) != 0u32)
}

/// Strict Option B sandbox bounded resource limits predicate:
/// every quota is strictly positive (`> 0`) and bounded above by its hard ceiling.
pub open spec fn spec_sandbox_limits_bounded(
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
) -> bool {
    cpu_seconds_cap > 0u64
        && cpu_seconds_cap <= SANDBOX_MAX_CPU_SECONDS
        && address_space_bytes_cap > 0u64
        && address_space_bytes_cap <= SANDBOX_MAX_ADDRESS_SPACE_BYTES
        && nproc_cap > 0u64
        && nproc_cap <= SANDBOX_MAX_NPROC
        && work_tmpfs_bytes_cap > 0u64
        && work_tmpfs_bytes_cap <= SANDBOX_MAX_WORK_TMPFS_BYTES
        && out_tmpfs_bytes_cap > 0u64
        && out_tmpfs_bytes_cap <= SANDBOX_MAX_OUT_TMPFS_BYTES
        && wall_timeout_ms > 0u64
        && wall_timeout_ms <= SANDBOX_MAX_WALL_TIMEOUT_MS
        && max_export_bytes > 0usize
        && max_export_bytes <= SANDBOX_MAX_EXPORT_BYTES
}

/// Complete Option B sandbox policy witness validity predicate.
pub open spec fn spec_sandbox_policy_witness_valid(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
) -> bool {
    spec_sandbox_isolation_strict(
        network_disabled,
        userns_disabled,
        caps_dropped_all,
        env_cleared,
        forbidden_env_count,
        seccomp_active,
        seccomp_bpf_len,
    )
        && spec_sandbox_mounts_disjoint(ro_mount_mask, rw_mount_mask, has_staged_base)
        && spec_sandbox_limits_bounded(
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
        )
        && spec_sandbox_digest32_nonzero(custody_blake3@)
}

/// Helper refutation: an all-zero 32-byte digest NEVER satisfies [`spec_sandbox_digest32_nonzero`].
proof fn lemma_sandbox_all_zero_digest_not_nonzero(d: Seq<u8>)
    requires
        spec_sandbox_digest32_all_zero(d),
    ensures
        !spec_sandbox_digest32_nonzero(d),
{
    if spec_sandbox_digest32_nonzero(d) {
        let k = choose|k: int|
            0 <= k < SANDBOX_DIGEST_BYTES as int && #[trigger] d[k] != 0u8;
        assert(d[k] == 0u8);
        assert(false);
    }
}

/// Bit-vector proof of exact `bwrap` RO/RW mount-mask invariants:
/// disjointness implies `/nix/store`, `/base`, and `/in` are each strictly absent from
/// `rw_mount_mask`, and `/tmp` is strictly absent from `ro_mount_mask`.
pub proof fn lemma_sandbox_mount_bit_invariants(
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
)
    requires
        spec_sandbox_mounts_disjoint(ro_mount_mask, rw_mount_mask, has_staged_base),
    ensures
        (ro_mount_mask & rw_mount_mask) == 0u32,
        (rw_mount_mask & SANDBOX_MOUNT_NIX_STORE) == 0u32,
        (rw_mount_mask & SANDBOX_MOUNT_BASE) == 0u32,
        (rw_mount_mask & SANDBOX_MOUNT_IN) == 0u32,
        (ro_mount_mask & SANDBOX_MOUNT_TMP) == 0u32,
        (ro_mount_mask & !SANDBOX_MOUNT_VALID_MASK) == 0u32,
        (rw_mount_mask & !SANDBOX_MOUNT_VALID_MASK) == 0u32,
{
    assert(
        ((ro_mount_mask | rw_mount_mask) & !0x3Fu32) == 0u32
            && (ro_mount_mask & rw_mount_mask) == 0u32
            && (rw_mount_mask & 0x07u32) == 0u32
            && (ro_mount_mask & 0x01u32) != 0u32
            && (rw_mount_mask & 0x20u32) != 0u32
            ==> (rw_mount_mask & 0x01u32) == 0u32
                && (rw_mount_mask & 0x02u32) == 0u32
                && (rw_mount_mask & 0x04u32) == 0u32
                && (ro_mount_mask & 0x20u32) == 0u32
                && (ro_mount_mask & !0x3Fu32) == 0u32
                && (rw_mount_mask & !0x3Fu32) == 0u32
    ) by (bit_vector);
}

/// Constructive refutation: any sandbox configuration with network enabled, userns enabled,
/// capabilities retained, dirty environment, or inactive/invalid seccomp filter NEVER
/// satisfies [`spec_sandbox_isolation_strict`] or [`spec_sandbox_policy_witness_valid`].
pub proof fn lemma_sandbox_network_or_seccomp_bypass_rejected(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
)
    requires
        !network_disabled
            || !userns_disabled
            || !caps_dropped_all
            || !env_cleared
            || forbidden_env_count != 0usize
            || !seccomp_active
            || seccomp_bpf_len == 0usize
            || seccomp_bpf_len > SANDBOX_MAX_SECCOMP_BPF_BYTES,
    ensures
        !spec_sandbox_isolation_strict(
            network_disabled,
            userns_disabled,
            caps_dropped_all,
            env_cleared,
            forbidden_env_count,
            seccomp_active,
            seccomp_bpf_len,
        ),
        !spec_sandbox_policy_witness_valid(
            network_disabled,
            userns_disabled,
            caps_dropped_all,
            env_cleared,
            forbidden_env_count,
            seccomp_active,
            seccomp_bpf_len,
            ro_mount_mask,
            rw_mount_mask,
            has_staged_base,
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            custody_blake3,
        ),
{
}

/// Constructive refutation: any `bwrap` mount configuration where RO and RW overlap,
/// any protected RO path (`/nix/store`, `/base`, `/in`) is writable, `/nix/store` or
/// `/tmp` is missing, or an unknown mount bit is set NEVER satisfies
/// [`spec_sandbox_mounts_disjoint`] or [`spec_sandbox_policy_witness_valid`].
pub proof fn lemma_sandbox_rw_overlap_or_protected_write_rejected(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
)
    requires
        (ro_mount_mask & rw_mount_mask) != 0u32
            || (rw_mount_mask & SANDBOX_MOUNT_PROTECTED_RO_MASK) != 0u32
            || (ro_mount_mask & SANDBOX_MOUNT_NIX_STORE) == 0u32
            || (rw_mount_mask & SANDBOX_MOUNT_TMP) == 0u32
            || ((ro_mount_mask | rw_mount_mask) & !SANDBOX_MOUNT_VALID_MASK) != 0u32
            || (has_staged_base && (ro_mount_mask & SANDBOX_MOUNT_BASE) == 0u32),
    ensures
        !spec_sandbox_mounts_disjoint(ro_mount_mask, rw_mount_mask, has_staged_base),
        !spec_sandbox_policy_witness_valid(
            network_disabled,
            userns_disabled,
            caps_dropped_all,
            env_cleared,
            forbidden_env_count,
            seccomp_active,
            seccomp_bpf_len,
            ro_mount_mask,
            rw_mount_mask,
            has_staged_base,
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            custody_blake3,
        ),
{
}

/// Constructive refutation: any sandbox quota with a zero or over-ceiling CPU, memory,
/// nproc, tmpfs, wall-timeout, or export limit NEVER satisfies
/// [`spec_sandbox_limits_bounded`] or [`spec_sandbox_policy_witness_valid`].
pub proof fn lemma_sandbox_unbounded_or_zero_limits_rejected(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
)
    requires
        cpu_seconds_cap == 0u64
            || cpu_seconds_cap > SANDBOX_MAX_CPU_SECONDS
            || address_space_bytes_cap == 0u64
            || address_space_bytes_cap > SANDBOX_MAX_ADDRESS_SPACE_BYTES
            || nproc_cap == 0u64
            || nproc_cap > SANDBOX_MAX_NPROC
            || work_tmpfs_bytes_cap == 0u64
            || work_tmpfs_bytes_cap > SANDBOX_MAX_WORK_TMPFS_BYTES
            || out_tmpfs_bytes_cap == 0u64
            || out_tmpfs_bytes_cap > SANDBOX_MAX_OUT_TMPFS_BYTES
            || wall_timeout_ms == 0u64
            || wall_timeout_ms > SANDBOX_MAX_WALL_TIMEOUT_MS
            || max_export_bytes == 0usize
            || max_export_bytes > SANDBOX_MAX_EXPORT_BYTES,
    ensures
        !spec_sandbox_limits_bounded(
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
        ),
        !spec_sandbox_policy_witness_valid(
            network_disabled,
            userns_disabled,
            caps_dropped_all,
            env_cleared,
            forbidden_env_count,
            seccomp_active,
            seccomp_bpf_len,
            ro_mount_mask,
            rw_mount_mask,
            has_staged_base,
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            custody_blake3,
        ),
{
}

/// Constructive refutation: an all-zero 32-byte receipt custody digest NEVER satisfies
/// [`spec_sandbox_policy_witness_valid`] and can NEVER mint [`VerifiedSandboxPolicyWitness`].
pub proof fn lemma_sandbox_zero_custody_digest_rejected(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
)
    requires
        spec_sandbox_digest32_all_zero(custody_blake3@),
    ensures
        !spec_sandbox_digest32_nonzero(custody_blake3@),
        !spec_sandbox_policy_witness_valid(
            network_disabled,
            userns_disabled,
            caps_dropped_all,
            env_cleared,
            forbidden_env_count,
            seccomp_active,
            seccomp_bpf_len,
            ro_mount_mask,
            rw_mount_mask,
            has_staged_base,
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            custody_blake3,
        ),
{
    lemma_sandbox_all_zero_digest_not_nonzero(custody_blake3@);
}

} // verus!

/// Verus-verified non-zero 32-byte sandbox custody digest validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sandbox_digest32_nonzero(d@),
            match res {
                Ok(()) => spec_sandbox_digest32_nonzero(d@),
                Err(code) => {
                    code == ERR_SANDBOX_ZERO_CUSTODY_DIGEST
                        && !spec_sandbox_digest32_nonzero(d@)
                        && spec_sandbox_digest32_all_zero(d@)
                },
            },
    )
)]
pub fn verify_sandbox_custody_digest_nonzero(d: &[u8; 32]) -> Result<(), u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= SANDBOX_DIGEST_BYTES,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases SANDBOX_DIGEST_BYTES - i,
    ))]
    while i < SANDBOX_DIGEST_BYTES {
        if d[i] != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let idx: int = i as int;
                assert(0 <= idx < SANDBOX_DIGEST_BYTES as int && d@[idx] != 0u8);
            }
            return Ok(());
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_sandbox_all_zero_digest_not_nonzero(d@);
    }
    Err(ERR_SANDBOX_ZERO_CUSTODY_DIGEST)
}

/// Verus-verified Option B sandbox process-isolation & seccomp/env validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sandbox_isolation_strict(
                network_disabled,
                userns_disabled,
                caps_dropped_all,
                env_cleared,
                forbidden_env_count,
                seccomp_active,
                seccomp_bpf_len,
            ),
            match res {
                Ok(()) => {
                    network_disabled
                        && userns_disabled
                        && caps_dropped_all
                        && env_cleared
                        && forbidden_env_count == 0usize
                        && seccomp_active
                        && seccomp_bpf_len > 0usize
                        && seccomp_bpf_len <= SANDBOX_MAX_SECCOMP_BPF_BYTES
                },
                Err(code) => {
                    !spec_sandbox_isolation_strict(
                        network_disabled,
                        userns_disabled,
                        caps_dropped_all,
                        env_cleared,
                        forbidden_env_count,
                        seccomp_active,
                        seccomp_bpf_len,
                    )
                        && (
                            code == ERR_SANDBOX_NETWORK_ENABLED
                            || code == ERR_SANDBOX_USERNS_ENABLED
                            || code == ERR_SANDBOX_CAPS_NOT_DROPPED
                            || code == ERR_SANDBOX_ENV_NOT_CLEAN
                            || code == ERR_SANDBOX_SECCOMP_INACTIVE
                        )
                },
            },
    )
)]
pub fn verify_sandbox_isolation_flags(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
) -> Result<(), u32> {
    if !network_disabled {
        return Err(ERR_SANDBOX_NETWORK_ENABLED);
    }
    if !userns_disabled {
        return Err(ERR_SANDBOX_USERNS_ENABLED);
    }
    if !caps_dropped_all {
        return Err(ERR_SANDBOX_CAPS_NOT_DROPPED);
    }
    if !env_cleared || forbidden_env_count != 0usize {
        return Err(ERR_SANDBOX_ENV_NOT_CLEAN);
    }
    if !seccomp_active || seccomp_bpf_len == 0usize || seccomp_bpf_len > SANDBOX_MAX_SECCOMP_BPF_BYTES {
        return Err(ERR_SANDBOX_SECCOMP_INACTIVE);
    }
    Ok(())
}

/// Verus-verified Option B `bwrap` RO/RW bind-mount disjointness validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sandbox_mounts_disjoint(
                ro_mount_mask,
                rw_mount_mask,
                has_staged_base,
            ),
            match res {
                Ok(()) => {
                    (ro_mount_mask & rw_mount_mask) == 0u32
                        && (rw_mount_mask & SANDBOX_MOUNT_NIX_STORE) == 0u32
                        && (rw_mount_mask & SANDBOX_MOUNT_BASE) == 0u32
                        && (rw_mount_mask & SANDBOX_MOUNT_IN) == 0u32
                        && (ro_mount_mask & SANDBOX_MOUNT_TMP) == 0u32
                },
                Err(code) => {
                    !spec_sandbox_mounts_disjoint(
                        ro_mount_mask,
                        rw_mount_mask,
                        has_staged_base,
                    )
                        && (
                            code == ERR_SANDBOX_UNKNOWN_MOUNT_BIT
                            || code == ERR_SANDBOX_MOUNT_RO_RW_OVERLAP
                            || code == ERR_SANDBOX_PROTECTED_MOUNT_WRITABLE
                            || code == ERR_SANDBOX_MANDATORY_MOUNT_MISSING
                        )
                },
            },
    )
)]
pub fn verify_sandbox_mount_disjointness(
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
) -> Result<(), u32> {
    if ((ro_mount_mask | rw_mount_mask) & !SANDBOX_MOUNT_VALID_MASK) != 0u32 {
        return Err(ERR_SANDBOX_UNKNOWN_MOUNT_BIT);
    }
    if (ro_mount_mask & rw_mount_mask) != 0u32 {
        return Err(ERR_SANDBOX_MOUNT_RO_RW_OVERLAP);
    }
    if (rw_mount_mask & SANDBOX_MOUNT_PROTECTED_RO_MASK) != 0u32 {
        return Err(ERR_SANDBOX_PROTECTED_MOUNT_WRITABLE);
    }
    if (ro_mount_mask & SANDBOX_MOUNT_NIX_STORE) == 0u32
        || (rw_mount_mask & SANDBOX_MOUNT_TMP) == 0u32
        || (has_staged_base && (ro_mount_mask & SANDBOX_MOUNT_BASE) == 0u32)
    {
        return Err(ERR_SANDBOX_MANDATORY_MOUNT_MISSING);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_sandbox_mount_bit_invariants(ro_mount_mask, rw_mount_mask, has_staged_base);
    }
    Ok(())
}

/// Verus-verified Option B sandbox bounded resource-limit validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sandbox_limits_bounded(
                cpu_seconds_cap,
                address_space_bytes_cap,
                nproc_cap,
                work_tmpfs_bytes_cap,
                out_tmpfs_bytes_cap,
                wall_timeout_ms,
                max_export_bytes,
            ),
            match res {
                Ok(()) => spec_sandbox_limits_bounded(
                    cpu_seconds_cap,
                    address_space_bytes_cap,
                    nproc_cap,
                    work_tmpfs_bytes_cap,
                    out_tmpfs_bytes_cap,
                    wall_timeout_ms,
                    max_export_bytes,
                ),
                Err(code) => {
                    !spec_sandbox_limits_bounded(
                        cpu_seconds_cap,
                        address_space_bytes_cap,
                        nproc_cap,
                        work_tmpfs_bytes_cap,
                        out_tmpfs_bytes_cap,
                        wall_timeout_ms,
                        max_export_bytes,
                    )
                        && (
                            code == ERR_SANDBOX_BAD_CPU_CAP
                            || code == ERR_SANDBOX_BAD_AS_CAP
                            || code == ERR_SANDBOX_BAD_NPROC_CAP
                            || code == ERR_SANDBOX_BAD_TMPFS_CAP
                            || code == ERR_SANDBOX_BAD_WALL_TIMEOUT
                            || code == ERR_SANDBOX_BAD_EXPORT_CAP
                        )
                },
            },
    )
)]
pub fn verify_sandbox_resource_limits(
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
) -> Result<(), u32> {
    if cpu_seconds_cap == 0u64 || cpu_seconds_cap > SANDBOX_MAX_CPU_SECONDS {
        return Err(ERR_SANDBOX_BAD_CPU_CAP);
    }
    if address_space_bytes_cap == 0u64 || address_space_bytes_cap > SANDBOX_MAX_ADDRESS_SPACE_BYTES {
        return Err(ERR_SANDBOX_BAD_AS_CAP);
    }
    if nproc_cap == 0u64 || nproc_cap > SANDBOX_MAX_NPROC {
        return Err(ERR_SANDBOX_BAD_NPROC_CAP);
    }
    if work_tmpfs_bytes_cap == 0u64
        || work_tmpfs_bytes_cap > SANDBOX_MAX_WORK_TMPFS_BYTES
        || out_tmpfs_bytes_cap == 0u64
        || out_tmpfs_bytes_cap > SANDBOX_MAX_OUT_TMPFS_BYTES
    {
        return Err(ERR_SANDBOX_BAD_TMPFS_CAP);
    }
    if wall_timeout_ms == 0u64 || wall_timeout_ms > SANDBOX_MAX_WALL_TIMEOUT_MS {
        return Err(ERR_SANDBOX_BAD_WALL_TIMEOUT);
    }
    if max_export_bytes == 0usize || max_export_bytes > SANDBOX_MAX_EXPORT_BYTES {
        return Err(ERR_SANDBOX_BAD_EXPORT_CAP);
    }
    Ok(())
}

/// Verus-verified Option B sandbox policy witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedSandboxPolicyWitness)` is minted IFF:
/// 1. Process isolation holds (network disabled, userns disabled, all caps dropped,
///    env cleared with zero forbidden vars, seccomp cBPF active & bounded),
/// 2. `bwrap` RO and RW mount masks are strictly disjoint with protected RO mounts
///    (`/nix/store`, `/base`, `/in`) never writable,
/// 3. All CPU, memory, nproc, tmpfs, wall-timeout, and export limits are strictly
///    positive and within hard ceilings, AND
/// 4. The 32-byte custody BLAKE3 digest is non-zero.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_sandbox_policy_witness_valid(
                network_disabled,
                userns_disabled,
                caps_dropped_all,
                env_cleared,
                forbidden_env_count,
                seccomp_active,
                seccomp_bpf_len,
                ro_mount_mask,
                rw_mount_mask,
                has_staged_base,
                cpu_seconds_cap,
                address_space_bytes_cap,
                nproc_cap,
                work_tmpfs_bytes_cap,
                out_tmpfs_bytes_cap,
                wall_timeout_ms,
                max_export_bytes,
                custody_blake3,
            ),
            match res {
                Ok(w) => {
                    spec_sandbox_policy_witness_valid(
                        network_disabled,
                        userns_disabled,
                        caps_dropped_all,
                        env_cleared,
                        forbidden_env_count,
                        seccomp_active,
                        seccomp_bpf_len,
                        ro_mount_mask,
                        rw_mount_mask,
                        has_staged_base,
                        cpu_seconds_cap,
                        address_space_bytes_cap,
                        nproc_cap,
                        work_tmpfs_bytes_cap,
                        out_tmpfs_bytes_cap,
                        wall_timeout_ms,
                        max_export_bytes,
                        custody_blake3,
                    )
                        && spec_sandbox_witness_cpu_seconds(w) == cpu_seconds_cap
                        && spec_sandbox_witness_address_space(w) == address_space_bytes_cap
                        && spec_sandbox_witness_nproc(w) == nproc_cap
                        && spec_sandbox_witness_work_tmpfs(w) == work_tmpfs_bytes_cap
                        && spec_sandbox_witness_out_tmpfs(w) == out_tmpfs_bytes_cap
                        && spec_sandbox_witness_wall_timeout_ms(w) == wall_timeout_ms
                        && spec_sandbox_witness_max_export_bytes(w) == max_export_bytes
                        && spec_sandbox_witness_ro_mount_mask(w) == ro_mount_mask
                        && spec_sandbox_witness_rw_mount_mask(w) == rw_mount_mask
                        && (spec_sandbox_witness_ro_mount_mask(w) & spec_sandbox_witness_rw_mount_mask(w)) == 0u32
                        && spec_sandbox_witness_custody_blake3(w) == custody_blake3
                        && spec_sandbox_digest32_nonzero(spec_sandbox_witness_custody_blake3(w)@)
                },
                Err(code) => {
                    !spec_sandbox_policy_witness_valid(
                        network_disabled,
                        userns_disabled,
                        caps_dropped_all,
                        env_cleared,
                        forbidden_env_count,
                        seccomp_active,
                        seccomp_bpf_len,
                        ro_mount_mask,
                        rw_mount_mask,
                        has_staged_base,
                        cpu_seconds_cap,
                        address_space_bytes_cap,
                        nproc_cap,
                        work_tmpfs_bytes_cap,
                        out_tmpfs_bytes_cap,
                        wall_timeout_ms,
                        max_export_bytes,
                        custody_blake3,
                    )
                        && code >= ERR_SANDBOX_NETWORK_ENABLED
                        && code <= ERR_SANDBOX_ZERO_CUSTODY_DIGEST
                },
            },
    )
)]
pub fn verify_sandbox_policy_witness(
    network_disabled: bool,
    userns_disabled: bool,
    caps_dropped_all: bool,
    env_cleared: bool,
    forbidden_env_count: usize,
    seccomp_active: bool,
    seccomp_bpf_len: usize,
    ro_mount_mask: u32,
    rw_mount_mask: u32,
    has_staged_base: bool,
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    custody_blake3: [u8; 32],
) -> Result<VerifiedSandboxPolicyWitness, u32> {
    if let Err(code) = verify_sandbox_isolation_flags(
        network_disabled,
        userns_disabled,
        caps_dropped_all,
        env_cleared,
        forbidden_env_count,
        seccomp_active,
        seccomp_bpf_len,
    ) {
        return Err(code);
    }
    if let Err(code) = verify_sandbox_mount_disjointness(
        ro_mount_mask,
        rw_mount_mask,
        has_staged_base,
    ) {
        return Err(code);
    }
    if let Err(code) = verify_sandbox_resource_limits(
        cpu_seconds_cap,
        address_space_bytes_cap,
        nproc_cap,
        work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
    ) {
        return Err(code);
    }
    if let Err(code) = verify_sandbox_custody_digest_nonzero(&custody_blake3) {
        return Err(code);
    }
    Ok(VerifiedSandboxPolicyWitness {
        cpu_seconds_cap,
        address_space_bytes_cap,
        nproc_cap,
        work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
        ro_mount_mask,
        rw_mount_mask,
        custody_blake3,
    })
}
