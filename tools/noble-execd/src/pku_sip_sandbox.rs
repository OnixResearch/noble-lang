#![forbid(unsafe_code)]
//! Live AMD Zen 5 Hardware PKU (`PKRU`) Multi-Tenant SIP Sandbox & Domain Controller
//! (`pku_sip_sandbox`).
//!
//! Architecture (strictly `#![forbid(unsafe_code)]`, ZERO safety-lint suppressions,
//! ZERO struct-rest wildcards in digest/audit/receipt code, ZERO hardcoded Nix store paths):
//! 1. **Pure Rust PKU Domain Controller (`PkuDomainController`):**
//!    - Sealed newtypes [`PkuKeyId`] (`1..=15`; key `0` reserved for host/kernel) and
//!      [`SipArenaSpan`] (4 KiB page-aligned, bounded `1..=128 KiB`, non-overflowing).
//!    - Closed [`PkuAccessRights`] lattice (`ReadWrite` -> `ReadOnly` -> `NoAccess`) with
//!      strictly monotonic attenuation (`E_PKU_RIGHTS_ESCALATION` on any escalation attempt).
//!    - Bounded capacity (`MAX_PKU_SIP_DOMAINS = 15`), enforcing key uniqueness, SIP ID
//!      uniqueness, and pairwise disjoint address intervals across all tenants.
//!    - Exact pure `PKRU` register word synthesis (`AD`/`WD` bit pairs for keys `0..=15`)
//!      and fail-closed access verification model.
//! 2. **Live Hardware PKU (`PKRU`) Probe Runner (`run_live_pku_hardware_benchmark`):**
//!    - Probes a host C11 compiler dynamically via `NOBLE_CLANG`, `CC`, or `PATH`
//!      (`clang`, `cc`, `gcc`) — ZERO hardcoded Nix store paths, ZERO committed `.c`/binary
//!      files (compiles and executes inside an ephemeral `Drop`-cleaned temp directory).
//!    - Exercises live x86-64 `cpuid` (`PKU`/`OSPKE`), Linux `pkey_alloc` + `pkey_mprotect`,
//!      and inline `wrpkru`/`rdpkru` across `>= 8` (up to `15`) multi-tenant SIP domains at
//!      `<= 128 KiB` each.
//!    - Benchmarks `>= 100,000` live hardware `wrpkru` domain switches (exact `ns/switch`),
//!      cross-verifies every hardware-allocated domain and `rdpkru` word against
//!      [`PkuDomainController`], verifies authorized reads/writes succeed, and proves live
//!      hardware `SIGSEGV` (`si_code == SEGV_PKUERR`, exact `si_pkey` and `si_addr`) traps
//!      for cross-tenant read, cross-tenant write, and read-only attenuated write while
//!      preserving victim memory integrity.
//!    - Emits a commit-bound, canonical-BLAKE3-sealed [`PkuHardwareBenchReceipt`].

use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::microvm_bench::resolve_git_commit;

/// Canonical schema version for hardware PKU multi-tenant SIP benchmark receipts.
pub const PKU_BENCH_SCHEMA: &str = "noble-pku-sip-hardware-bench/v1";

/// Domain tag for canonical BLAKE3-256 digests over [`PkuHardwareBenchReceipt`].
pub const PKU_BENCH_RECEIPT_DOMAIN: &str = "noble-pku-sip-hardware-bench-receipt/v1";

/// Hardware x86-64 PKU supports 16 keys (`0..=15`); key `0` is reserved for host/kernel,
/// leaving at most `15` isolated multi-tenant SIP protection keys (`1..=15`).
pub const MAX_PKU_SIP_DOMAINS: usize = 15;

/// Minimum hardware PKU key assignable to a tenant SIP domain (`1`, reserving `0` for host).
pub const MIN_TENANT_PKU_KEY: u8 = 1;

/// Maximum hardware PKU key assignable to a tenant SIP domain (`15`).
pub const MAX_TENANT_PKU_KEY: u8 = 15;

/// Hardware x86-64 base page size (4 KiB).
pub const PKU_PAGE_SIZE: usize = 4096;

/// Hard upper bound on each SIP domain's PKU-protected arena (`128 KiB`).
pub const MAX_SIP_ARENA_BYTES: usize = 128 * 1024;

/// Minimum required multi-tenant SIP domains for live hardware PKU benchmark admission.
pub const MIN_BENCH_SIP_DOMAINS: usize = 8;

/// Minimum required live hardware `wrpkru` switches for benchmark admission.
pub const MIN_BENCH_WRPKRU_SWITCHES: u64 = 100_000;

/// Linux x86-64 `siginfo_t.si_code` value for a hardware Protection Key fault (`SEGV_PKUERR`).
pub const LINUX_SEGV_PKUERR: i32 = 4;

/// `PKRU` register value enabling ONLY host key `0` (`AD=0, WD=0`) and disabling all 15
/// tenant keys `1..=15` (`AD=1, WD=1` on every key `1..=15`).
pub const PKRU_HOST_ONLY_DENY_ALL_TENANTS: u32 = 0xFFFF_FFFC;

/// Honest residual TCB boundaries disclosed on every hardware PKU benchmark receipt.
pub const PKU_RESIDUAL_TCB_BOUNDARIES: [&str; 5] = [
    "x86_64_pku_hardware_and_cr4_pke_kernel_context_switch_outside_lean_tcb",
    "linux_pkey_alloc_pkey_mprotect_and_sigaction_outside_lean_tcb",
    "pku_protects_against_accidental_or_sandboxed_access_assuming_no_uncontrolled_wrpkru_gadget",
    "ephemeral_c11_hardware_probe_compiled_by_host_compiler_outside_lean_tcb",
    "wrpkru_ns_per_switch_reflects_local_host_cpu_not_wcet_guarantee",
];

/// Fail-closed error returned by the PKU domain controller and live hardware probe runner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PkuSandboxError {
    InvalidPkuKey {
        raw_key: u8,
    },
    KeyExhausted {
        max_domains: usize,
    },
    KeyConflict {
        key: u8,
    },
    SipIdConflict {
        sip_id: u32,
    },
    SipNotFound {
        sip_id: u32,
    },
    ArenaSizeInvalid {
        size_bytes: usize,
        max_bytes: usize,
    },
    ArenaUnaligned {
        base_addr: u64,
        size_bytes: usize,
    },
    ArenaAddressOverflow {
        base_addr: u64,
        size_bytes: usize,
    },
    ArenaOverlap {
        existing_sip_id: u32,
        existing_start: u64,
        existing_end: u64,
        new_start: u64,
        new_end: u64,
    },
    RightsEscalation {
        sip_id: u32,
        current: PkuAccessRights,
        requested: PkuAccessRights,
    },
    AccessDenied {
        active_sip_id: u32,
        target_addr: u64,
        len: usize,
        is_write: bool,
    },
    CompilerNotFound,
    InvalidBenchConfig {
        detail: String,
    },
    ProbeCompileFailed {
        compiler: String,
        detail: String,
    },
    ProbeRunFailed {
        detail: String,
    },
    HardwarePkuUnsupported {
        cpuid_pku: bool,
        cpuid_ospke: bool,
    },
    ProbeVerificationFailed {
        detail: String,
    },
    IoFailed {
        op: &'static str,
        detail: String,
    },
}

impl PkuSandboxError {
    /// Stable machine-readable error code (exhaustive match, ZERO wildcards).
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidPkuKey { raw_key: _ } => "E_PKU_INVALID_KEY",
            Self::KeyExhausted { max_domains: _ } => "E_PKU_KEY_EXHAUSTED",
            Self::KeyConflict { key: _ } => "E_PKU_KEY_CONFLICT",
            Self::SipIdConflict { sip_id: _ } => "E_PKU_SIP_ID_CONFLICT",
            Self::SipNotFound { sip_id: _ } => "E_PKU_SIP_NOT_FOUND",
            Self::ArenaSizeInvalid {
                size_bytes: _,
                max_bytes: _,
            } => "E_PKU_ARENA_SIZE_INVALID",
            Self::ArenaUnaligned {
                base_addr: _,
                size_bytes: _,
            } => "E_PKU_ARENA_UNALIGNED",
            Self::ArenaAddressOverflow {
                base_addr: _,
                size_bytes: _,
            } => "E_PKU_ARENA_OVERFLOW",
            Self::ArenaOverlap {
                existing_sip_id: _,
                existing_start: _,
                existing_end: _,
                new_start: _,
                new_end: _,
            } => "E_PKU_ARENA_OVERLAP",
            Self::RightsEscalation {
                sip_id: _,
                current: _,
                requested: _,
            } => "E_PKU_RIGHTS_ESCALATION",
            Self::AccessDenied {
                active_sip_id: _,
                target_addr: _,
                len: _,
                is_write: _,
            } => "E_PKU_ACCESS_DENIED",
            Self::CompilerNotFound => "E_PKU_COMPILER_NOT_FOUND",
            Self::InvalidBenchConfig { detail: _ } => "E_PKU_INVALID_CONFIG",
            Self::ProbeCompileFailed {
                compiler: _,
                detail: _,
            } => "E_PKU_PROBE_COMPILE_FAILED",
            Self::ProbeRunFailed { detail: _ } => "E_PKU_PROBE_RUN_FAILED",
            Self::HardwarePkuUnsupported {
                cpuid_pku: _,
                cpuid_ospke: _,
            } => "E_PKU_HARDWARE_UNSUPPORTED",
            Self::ProbeVerificationFailed { detail: _ } => "E_PKU_PROBE_VERIFICATION_FAILED",
            Self::IoFailed { op: _, detail: _ } => "E_PKU_IO_FAILED",
        }
    }
}

impl fmt::Display for PkuSandboxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPkuKey { raw_key } => write!(
                f,
                "{}: invalid tenant PKU key {raw_key} (must be in {MIN_TENANT_PKU_KEY}..={MAX_TENANT_PKU_KEY})",
                self.code()
            ),
            Self::KeyExhausted { max_domains } => write!(
                f,
                "{}: all {max_domains} hardware PKU tenant keys are allocated",
                self.code()
            ),
            Self::KeyConflict { key } => {
                write!(f, "{}: PKU key {key} is already assigned", self.code())
            }
            Self::SipIdConflict { sip_id } => {
                write!(f, "{}: SIP id {sip_id} is already registered", self.code())
            }
            Self::SipNotFound { sip_id } => {
                write!(f, "{}: SIP id {sip_id} not registered", self.code())
            }
            Self::ArenaSizeInvalid {
                size_bytes,
                max_bytes,
            } => write!(
                f,
                "{}: SIP arena size {size_bytes} B invalid (must be 1..={max_bytes} B)",
                self.code()
            ),
            Self::ArenaUnaligned {
                base_addr,
                size_bytes,
            } => write!(
                f,
                "{}: SIP arena [{base_addr:#x}, +{size_bytes:#x}] not 4 KiB page-aligned or null base",
                self.code()
            ),
            Self::ArenaAddressOverflow {
                base_addr,
                size_bytes,
            } => write!(
                f,
                "{}: SIP arena {base_addr:#x} + {size_bytes:#x} overflows u64",
                self.code()
            ),
            Self::ArenaOverlap {
                existing_sip_id,
                existing_start,
                existing_end,
                new_start,
                new_end,
            } => write!(
                f,
                "{}: SIP arena [{new_start:#x}..{new_end:#x}) overlaps SIP {existing_sip_id} [{existing_start:#x}..{existing_end:#x})",
                self.code()
            ),
            Self::RightsEscalation {
                sip_id,
                current,
                requested,
            } => write!(
                f,
                "{}: SIP {sip_id} non-monotonic rights escalation {current:?} -> {requested:?} forbidden",
                self.code()
            ),
            Self::AccessDenied {
                active_sip_id,
                target_addr,
                len,
                is_write,
            } => write!(
                f,
                "{}: SIP {active_sip_id} unauthorized {} at {target_addr:#x} (len={len})",
                self.code(),
                if *is_write { "write" } else { "read" }
            ),
            Self::CompilerNotFound => write!(
                f,
                "{}: no C11 compiler found in NOBLE_CLANG, CC, or PATH (clang/cc/gcc)",
                self.code()
            ),
            Self::InvalidBenchConfig { detail } => {
                write!(f, "{}: invalid PKU benchmark config: {detail}", self.code())
            }
            Self::ProbeCompileFailed { compiler, detail } => write!(
                f,
                "{}: failed compiling ephemeral PKU probe with {compiler}: {detail}",
                self.code()
            ),
            Self::ProbeRunFailed { detail } => {
                write!(f, "{}: live PKU hardware probe failed: {detail}", self.code())
            }
            Self::HardwarePkuUnsupported {
                cpuid_pku,
                cpuid_ospke,
            } => write!(
                f,
                "{}: host CPU/OS lacks PKU support (cpuid_pku={cpuid_pku}, cpuid_ospke={cpuid_ospke})",
                self.code()
            ),
            Self::ProbeVerificationFailed { detail } => write!(
                f,
                "{}: live PKU probe failed verification invariant: {detail}",
                self.code()
            ),
            Self::IoFailed { op, detail } => {
                write!(f, "{}: I/O error during {op}: {detail}", self.code())
            }
        }
    }
}

impl std::error::Error for PkuSandboxError {}

/// Sealed private-constructor hardware PKU protection key ID strictly in `1..=15`.
///
/// Key `0` is reserved for the host/kernel default domain and cannot be constructed as a
/// tenant [`PkuKeyId`]. Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct PkuKeyId(u8);

impl PkuKeyId {
    /// Construct a validated tenant hardware PKU key (`1..=15`).
    pub const fn try_new(raw_key: u8) -> Result<Self, PkuSandboxError> {
        if raw_key < MIN_TENANT_PKU_KEY || raw_key > MAX_TENANT_PKU_KEY {
            return Err(PkuSandboxError::InvalidPkuKey { raw_key });
        }
        Ok(Self(raw_key))
    }

    pub const fn raw(self) -> u8 {
        self.0
    }
}

/// Closed monotonic PKU protection-key rights lattice for a SIP domain.
///
/// Ordering of privilege (strictly monotonic attenuation only):
/// `ReadWrite` (rank 2) -> `ReadOnly` (rank 1) -> `NoAccess` (rank 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PkuAccessRights {
    ReadWrite,
    ReadOnly,
    NoAccess,
}

impl PkuAccessRights {
    /// Exact 2-bit x86-64 `PKRU` encoding `(WD << 1) | AD`:
    /// - `ReadWrite`: `0b00` (`AD=0, WD=0`)
    /// - `ReadOnly`:  `0b10` (`AD=0, WD=1`)
    /// - `NoAccess`:  `0b11` (`AD=1, WD=1`)
    pub const fn pkru_bits(self) -> u32 {
        match self {
            Self::ReadWrite => 0b00,
            Self::ReadOnly => 0b10,
            Self::NoAccess => 0b11,
        }
    }

    const fn privilege_rank(self) -> u8 {
        match self {
            Self::NoAccess => 0,
            Self::ReadOnly => 1,
            Self::ReadWrite => 2,
        }
    }

    pub const fn allows_read(self) -> bool {
        match self {
            Self::ReadWrite | Self::ReadOnly => true,
            Self::NoAccess => false,
        }
    }

    pub const fn allows_write(self) -> bool {
        match self {
            Self::ReadWrite => true,
            Self::ReadOnly | Self::NoAccess => false,
        }
    }

    /// Monotonically attenuate rights (`requested <= self`); rejects any escalation.
    pub const fn attenuate(
        self,
        sip_id: u32,
        requested: Self,
    ) -> Result<Self, PkuSandboxError> {
        if requested.privilege_rank() > self.privilege_rank() {
            return Err(PkuSandboxError::RightsEscalation {
                sip_id,
                current: self,
                requested,
            });
        }
        Ok(requested)
    }

    /// Exact 32-bit x86-64 `PKRU` register word enabling host key `0` (`RW`), enabling ONLY
    /// `active_key` with `self` rights, and setting `AD=1, WD=1` (`NoAccess`) on every other
    /// tenant key in `1..=15`.
    pub const fn pkru_word_for_key(self, active_key: PkuKeyId) -> u32 {
        let shift = (active_key.raw() as u32) * 2;
        let cleared = PKRU_HOST_ONLY_DENY_ALL_TENANTS & !(0b11u32 << shift);
        cleared | (self.pkru_bits() << shift)
    }
}

/// Sealed private-constructor bounded, 4 KiB page-aligned, non-overflowing SIP arena span
/// (`1..=128 KiB`). Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SipArenaSpan {
    base_addr: u64,
    size_bytes: usize,
    end_addr: u64,
}

impl SipArenaSpan {
    pub const fn try_new(base_addr: u64, size_bytes: usize) -> Result<Self, PkuSandboxError> {
        if size_bytes == 0 || size_bytes > MAX_SIP_ARENA_BYTES {
            return Err(PkuSandboxError::ArenaSizeInvalid {
                size_bytes,
                max_bytes: MAX_SIP_ARENA_BYTES,
            });
        }
        if base_addr == 0
            || (base_addr % (PKU_PAGE_SIZE as u64)) != 0
            || (size_bytes % PKU_PAGE_SIZE) != 0
        {
            return Err(PkuSandboxError::ArenaUnaligned {
                base_addr,
                size_bytes,
            });
        }
        let Some(end_addr) = base_addr.checked_add(size_bytes as u64) else {
            return Err(PkuSandboxError::ArenaAddressOverflow {
                base_addr,
                size_bytes,
            });
        };
        Ok(Self {
            base_addr,
            size_bytes,
            end_addr,
        })
    }

    pub const fn base_addr(self) -> u64 {
        self.base_addr
    }

    pub const fn size_bytes(self) -> usize {
        self.size_bytes
    }

    pub const fn end_addr(self) -> u64 {
        self.end_addr
    }

    pub const fn overlaps(self, other: Self) -> bool {
        self.base_addr < other.end_addr && other.base_addr < self.end_addr
    }

    pub const fn contains_range(self, addr: u64, len: usize) -> bool {
        if len == 0 {
            return false;
        }
        let Some(end) = addr.checked_add(len as u64) else {
            return false;
        };
        addr >= self.base_addr && end <= self.end_addr
    }
}

/// Sealed registration record for one PKU-isolated SIP domain.
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PkuSipDomain {
    sip_id: u32,
    key: PkuKeyId,
    arena: SipArenaSpan,
    initial_rights: PkuAccessRights,
    current_rights: PkuAccessRights,
}

impl PkuSipDomain {
    pub const fn sip_id(&self) -> u32 {
        self.sip_id
    }

    pub const fn key(&self) -> PkuKeyId {
        self.key
    }

    pub const fn arena(&self) -> SipArenaSpan {
        self.arena
    }

    pub const fn initial_rights(&self) -> PkuAccessRights {
        self.initial_rights
    }

    pub const fn current_rights(&self) -> PkuAccessRights {
        self.current_rights
    }

    pub const fn pkru_word(&self) -> u32 {
        self.current_rights.pkru_word_for_key(self.key)
    }
}

/// Pure `#![forbid(unsafe_code)]` multi-tenant PKU domain controller managing up to
/// [`MAX_PKU_SIP_DOMAINS`] (`15`) hardware PKU protection keys (`1..=15`) with bounded
/// (`<= 128 KiB`), page-aligned, pairwise-disjoint SIP arenas and monotonic rights.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PkuDomainController {
    domains: Vec<PkuSipDomain>,
}

impl PkuDomainController {
    pub fn new() -> Self {
        Self {
            domains: Vec::with_capacity(MAX_PKU_SIP_DOMAINS),
        }
    }

    pub fn domain_count(&self) -> usize {
        self.domains.len()
    }

    pub fn domains(&self) -> &[PkuSipDomain] {
        &self.domains
    }

    /// Register a new PKU-isolated SIP domain, enforcing bounded capacity (`<= 15`),
    /// key uniqueness (`1..=15`), SIP ID uniqueness, bounded arena (`<= 128 KiB`),
    /// 4 KiB page alignment, and pairwise disjoint address intervals.
    pub fn register_domain(
        &mut self,
        sip_id: u32,
        key: PkuKeyId,
        arena: SipArenaSpan,
        initial_rights: PkuAccessRights,
    ) -> Result<&PkuSipDomain, PkuSandboxError> {
        if self.domains.len() >= MAX_PKU_SIP_DOMAINS {
            return Err(PkuSandboxError::KeyExhausted {
                max_domains: MAX_PKU_SIP_DOMAINS,
            });
        }
        for existing in &self.domains {
            if existing.sip_id == sip_id {
                return Err(PkuSandboxError::SipIdConflict { sip_id });
            }
            if existing.key == key {
                return Err(PkuSandboxError::KeyConflict { key: key.raw() });
            }
            if existing.arena.overlaps(arena) {
                return Err(PkuSandboxError::ArenaOverlap {
                    existing_sip_id: existing.sip_id,
                    existing_start: existing.arena.base_addr(),
                    existing_end: existing.arena.end_addr(),
                    new_start: arena.base_addr(),
                    new_end: arena.end_addr(),
                });
            }
        }

        self.domains.push(PkuSipDomain {
            sip_id,
            key,
            arena,
            initial_rights,
            current_rights: initial_rights,
        });
        // Safe: we just pushed onto `self.domains`.
        self.domains
            .last()
            .ok_or(PkuSandboxError::SipNotFound { sip_id })
    }

    pub fn get_domain(&self, sip_id: u32) -> Result<&PkuSipDomain, PkuSandboxError> {
        self.domains
            .iter()
            .find(|d| d.sip_id == sip_id)
            .ok_or(PkuSandboxError::SipNotFound { sip_id })
    }

    /// Monotonically attenuate a SIP domain's rights (`ReadWrite -> ReadOnly -> NoAccess`).
    /// Any attempt to escalate rights fails closed with `E_PKU_RIGHTS_ESCALATION`.
    pub fn attenuate_rights(
        &mut self,
        sip_id: u32,
        new_rights: PkuAccessRights,
    ) -> Result<u32, PkuSandboxError> {
        let domain = self
            .domains
            .iter_mut()
            .find(|d| d.sip_id == sip_id)
            .ok_or(PkuSandboxError::SipNotFound { sip_id })?;
        let attenuated = domain.current_rights.attenuate(sip_id, new_rights)?;
        domain.current_rights = attenuated;
        Ok(domain.pkru_word())
    }

    /// Compute the exact x86-64 `PKRU` register word for entering `sip_id`.
    pub fn pkru_for_sip(&self, sip_id: u32) -> Result<u32, PkuSandboxError> {
        Ok(self.get_domain(sip_id)?.pkru_word())
    }

    /// Pure reference access model mirroring hardware `PKRU` enforcement:
    /// `active_sip_id` may ONLY access `[target_addr, target_addr + len)` if it lies wholly
    /// inside `active_sip_id`'s own arena AND its current rights allow the requested read/write.
    pub fn verify_access(
        &self,
        active_sip_id: u32,
        target_addr: u64,
        len: usize,
        is_write: bool,
    ) -> Result<(), PkuSandboxError> {
        let domain = self.get_domain(active_sip_id)?;
        let rights_ok = if is_write {
            domain.current_rights.allows_write()
        } else {
            domain.current_rights.allows_read()
        };
        if !rights_ok || !domain.arena.contains_range(target_addr, len) {
            return Err(PkuSandboxError::AccessDenied {
                active_sip_id,
                target_addr,
                len,
                is_write,
            });
        }
        Ok(())
    }
}

/// Verified summary of one live hardware-allocated PKU SIP domain.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPkuDomainRecord {
    pub sip_id: u32,
    pub pkey: u8,
    pub base_addr_hex: String,
    pub size_bytes: usize,
    pub pkru_rw_hex: String,
    pub pkru_ro_hex: String,
}

/// Complete auditable receipt from live AMD Zen 5 hardware PKU (`PKRU`) multi-tenant SIP
/// benchmark and `SEGV_PKUERR` fault-isolation verification.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct PkuHardwareBenchReceipt {
    pub schema: String,
    pub git_commit: String,
    pub compiler_used: String,
    pub cpuid_pku: bool,
    pub cpuid_ospke: bool,
    pub allocated_domains: usize,
    pub arena_bytes_per_sip: usize,
    pub wrpkru_switches: u64,
    pub wrpkru_only_elapsed_ns: u64,
    pub wrpkru_only_ns_per_switch: f64,
    pub switch_and_rw_switches: u64,
    pub switch_and_rw_elapsed_ns: u64,
    pub switch_and_rw_ns_per_switch: f64,
    pub authorized_rw_checksum_hex: String,
    pub authorized_rw_verified: bool,
    pub rdpkru_cross_check_verified: bool,
    pub cross_tenant_read_trap_pkuerr: bool,
    pub cross_tenant_read_si_code: i32,
    pub cross_tenant_read_si_pkey: i32,
    pub cross_tenant_write_trap_pkuerr: bool,
    pub cross_tenant_write_si_code: i32,
    pub cross_tenant_write_si_pkey: i32,
    pub readonly_write_trap_pkuerr: bool,
    pub readonly_write_si_code: i32,
    pub readonly_write_si_pkey: i32,
    pub victim_memory_intact_after_trapped_write: bool,
    pub domains: Vec<VerifiedPkuDomainRecord>,
    pub residual_tcb_boundaries: Vec<String>,
    pub receipt_blake3: String,
}

impl PkuHardwareBenchReceipt {
    /// Recompute canonical domain-separated BLAKE3-256 over EVERY non-hash field
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> String {
        let Self {
            schema,
            git_commit,
            compiler_used,
            cpuid_pku,
            cpuid_ospke,
            allocated_domains,
            arena_bytes_per_sip,
            wrpkru_switches,
            wrpkru_only_elapsed_ns,
            wrpkru_only_ns_per_switch,
            switch_and_rw_switches,
            switch_and_rw_elapsed_ns,
            switch_and_rw_ns_per_switch,
            authorized_rw_checksum_hex,
            authorized_rw_verified,
            rdpkru_cross_check_verified,
            cross_tenant_read_trap_pkuerr,
            cross_tenant_read_si_code,
            cross_tenant_read_si_pkey,
            cross_tenant_write_trap_pkuerr,
            cross_tenant_write_si_code,
            cross_tenant_write_si_pkey,
            readonly_write_trap_pkuerr,
            readonly_write_si_code,
            readonly_write_si_pkey,
            victim_memory_intact_after_trapped_write,
            domains,
            residual_tcb_boundaries,
            receipt_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(PKU_BENCH_RECEIPT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(schema.as_bytes());
        h.update(&[0u8]);
        h.update(git_commit.as_bytes());
        h.update(&[0u8]);
        h.update(compiler_used.as_bytes());
        h.update(&[0u8]);
        h.update(&[u8::from(*cpuid_pku), u8::from(*cpuid_ospke)]);
        h.update(&(*allocated_domains as u64).to_le_bytes());
        h.update(&(*arena_bytes_per_sip as u64).to_le_bytes());
        h.update(&wrpkru_switches.to_le_bytes());
        h.update(&wrpkru_only_elapsed_ns.to_le_bytes());
        h.update(&wrpkru_only_ns_per_switch.to_bits().to_le_bytes());
        h.update(&switch_and_rw_switches.to_le_bytes());
        h.update(&switch_and_rw_elapsed_ns.to_le_bytes());
        h.update(&switch_and_rw_ns_per_switch.to_bits().to_le_bytes());
        h.update(authorized_rw_checksum_hex.as_bytes());
        h.update(&[0u8]);
        h.update(&[
            u8::from(*authorized_rw_verified),
            u8::from(*rdpkru_cross_check_verified),
            u8::from(*cross_tenant_read_trap_pkuerr),
        ]);
        h.update(&cross_tenant_read_si_code.to_le_bytes());
        h.update(&cross_tenant_read_si_pkey.to_le_bytes());
        h.update(&[u8::from(*cross_tenant_write_trap_pkuerr)]);
        h.update(&cross_tenant_write_si_code.to_le_bytes());
        h.update(&cross_tenant_write_si_pkey.to_le_bytes());
        h.update(&[u8::from(*readonly_write_trap_pkuerr)]);
        h.update(&readonly_write_si_code.to_le_bytes());
        h.update(&readonly_write_si_pkey.to_le_bytes());
        h.update(&[u8::from(*victim_memory_intact_after_trapped_write)]);
        h.update(&(domains.len() as u64).to_le_bytes());
        for d in domains {
            let VerifiedPkuDomainRecord {
                sip_id,
                pkey,
                base_addr_hex,
                size_bytes,
                pkru_rw_hex,
                pkru_ro_hex,
            } = d;
            h.update(&sip_id.to_le_bytes());
            h.update(&[*pkey]);
            h.update(base_addr_hex.as_bytes());
            h.update(&[0u8]);
            h.update(&(*size_bytes as u64).to_le_bytes());
            h.update(pkru_rw_hex.as_bytes());
            h.update(&[0u8]);
            h.update(pkru_ro_hex.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&(residual_tcb_boundaries.len() as u64).to_le_bytes());
        for boundary in residual_tcb_boundaries {
            h.update(&(boundary.len() as u64).to_le_bytes());
            h.update(boundary.as_bytes());
        }
        h.finalize().to_hex().to_string()
    }
}

/// Untrusted JSON payload emitted by the ephemeral C11 PKU hardware probe.
#[derive(Debug, Deserialize)]
struct UntrustedPkuProbeDomain {
    sip_id: u32,
    pkey: u8,
    base_addr: u64,
    size_bytes: usize,
    observed_rdpkru_rw: u32,
    observed_rdpkru_ro: u32,
}

/// Untrusted JSON output parsed from the ephemeral C11 hardware PKU probe stdout.
#[derive(Debug, Deserialize)]
struct UntrustedPkuProbeOutput {
    cpuid_pku: bool,
    cpuid_ospke: bool,
    segv_pkuerr_const: i32,
    allocated_domains: usize,
    arena_bytes_per_sip: usize,
    wrpkru_switches: u64,
    wrpkru_only_elapsed_ns: u64,
    switch_and_rw_switches: u64,
    switch_and_rw_elapsed_ns: u64,
    authorized_rw_checksum: u64,
    expected_rw_checksum: u64,
    cross_tenant_read_trapped: bool,
    cross_tenant_read_si_code: i32,
    cross_tenant_read_si_pkey: i32,
    cross_tenant_read_addr_match: bool,
    cross_tenant_write_trapped: bool,
    cross_tenant_write_si_code: i32,
    cross_tenant_write_si_pkey: i32,
    cross_tenant_write_addr_match: bool,
    readonly_read_succeeded: bool,
    readonly_write_trapped: bool,
    readonly_write_si_code: i32,
    readonly_write_si_pkey: i32,
    readonly_write_addr_match: bool,
    victim_memory_intact: bool,
    domains: Vec<UntrustedPkuProbeDomain>,
}

/// Drop guard removing the ephemeral C11 probe tempdir (source + binary) unconditionally.
struct EphemeralProbeDirGuard {
    dir: PathBuf,
}

impl Drop for EphemeralProbeDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn is_regular_file(p: &Path) -> bool {
    std::fs::metadata(p).map(|m| m.is_file()).unwrap_or(false)
}

/// Dynamically probe a host C11 compiler via `NOBLE_CLANG`, `CC`, or `PATH` (`clang`, `cc`, `gcc`).
/// ZERO hardcoded Nix store paths.
pub fn probe_c11_compiler() -> Option<PathBuf> {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(raw) = std::env::var(env_key) {
            let trimmed = raw.trim();
            if !trimmed.is_empty() {
                let p = PathBuf::from(trimmed);
                if is_regular_file(&p) {
                    return Some(p);
                }
            }
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for bin_name in ["clang", "cc", "gcc"] {
            for dir in std::env::split_paths(&path_var) {
                let candidate = dir.join(bin_name);
                if is_regular_file(&candidate) {
                    return Some(candidate);
                }
            }
        }
    }
    None
}

fn make_ephemeral_probe_dir() -> Result<EphemeralProbeDirGuard, PkuSandboxError> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("npku-probe-{}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| PkuSandboxError::IoFailed {
        op: "create_pku_probe_dir",
        detail: e.to_string(),
    })?;
    Ok(EphemeralProbeDirGuard { dir })
}

/// Minimal self-contained C11 hardware PKU (`PKRU`) probe compiled ephemerally inside tempdir.
/// Exercises real x86-64 `cpuid`, `pkey_alloc`, `pkey_mprotect`, `wrpkru`/`rdpkru`, and live
/// `SIGSEGV` (`SEGV_PKUERR`) traps via `sigaction(SA_SIGINFO)` + `sigsetjmp`/`siglongjmp`.
const PKU_HARDWARE_PROBE_C11: &str = r#"#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#ifndef SEGV_PKUERR
#define SEGV_PKUERR 4
#endif

#define PKRU_HOST_ONLY 0xFFFFFFFCu
#define MAX_DOMAINS 15

static sigjmp_buf g_fault_env;
static volatile sig_atomic_t g_fault_caught = 0;
static volatile int g_fault_si_code = 0;
static volatile int g_fault_si_pkey = -1;
static volatile uintptr_t g_fault_si_addr = 0;

static inline uint32_t hw_rdpkru(void) {
    uint32_t eax = 0;
    uint32_t edx = 0;
    __asm__ volatile("xor %%ecx, %%ecx\n\trdpkru"
                     : "=a"(eax), "=d"(edx)
                     :
                     : "rcx");
    (void)edx;
    return eax;
}

static inline void hw_wrpkru(uint32_t pkru) {
    __asm__ volatile("xor %%ecx, %%ecx\n\txor %%edx, %%edx\n\twrpkru"
                     :
                     : "a"(pkru)
                     : "rcx", "rdx", "memory");
}

static uint32_t pkru_for_domain(int pkey, uint32_t rights_bits) {
    uint32_t shift = (uint32_t)pkey * 2u;
    return (PKRU_HOST_ONLY & ~(3u << shift)) | ((rights_bits & 3u) << shift);
}

static void query_cpuid_pku(int *has_pku, int *has_ospke) {
    uint32_t eax = 7u, ebx = 0u, ecx = 0u, edx = 0u;
    __asm__ volatile("cpuid"
                     : "+a"(eax), "=b"(ebx), "+c"(ecx), "=d"(edx));
    *has_pku = (int)((ecx >> 3u) & 1u);
    *has_ospke = (int)((ecx >> 4u) & 1u);
}

static uint64_t monotonic_raw_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        return 0;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void pku_sigsegv_handler(int sig, siginfo_t *info, void *ucontext) {
    (void)sig;
    (void)ucontext;
    /* Ensure host-only safe PKRU before siglongjmp bypasses rt_sigreturn. */
    hw_wrpkru(PKRU_HOST_ONLY);
    g_fault_caught = 1;
    g_fault_si_code = info ? info->si_code : -1;
    g_fault_si_addr = info ? (uintptr_t)info->si_addr : 0u;
    g_fault_si_pkey = info ? (int)info->si_pkey : -1;
    siglongjmp(g_fault_env, 1);
}

typedef struct {
    uint32_t sip_id;
    int pkey;
    void *arena;
    size_t size_bytes;
    uint32_t pkru_rw;
    uint32_t pkru_ro;
    uint32_t observed_rdpkru_rw;
    uint32_t observed_rdpkru_ro;
    uint64_t sentinel;
} SipDomain;

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s <domain_count> <arena_bytes> <wrpkru_switches>\n", argv[0]);
        return 2;
    }
    unsigned long req_domains = strtoul(argv[1], NULL, 10);
    unsigned long arena_bytes = strtoul(argv[2], NULL, 10);
    unsigned long long switches = strtoull(argv[3], NULL, 10);

    if (req_domains < 2 || req_domains > MAX_DOMAINS) {
        fprintf(stderr, "invalid domain_count=%lu\n", req_domains);
        return 2;
    }
    if (arena_bytes == 0 || arena_bytes > (128u * 1024u) || (arena_bytes % 4096u) != 0) {
        fprintf(stderr, "invalid arena_bytes=%lu\n", arena_bytes);
        return 2;
    }
    if (switches < 100000ULL) {
        fprintf(stderr, "invalid wrpkru_switches=%llu\n", switches);
        return 2;
    }

    int has_pku = 0;
    int has_ospke = 0;
    query_cpuid_pku(&has_pku, &has_ospke);
    if (!has_pku || !has_ospke) {
        printf("{\"cpuid_pku\":%s,\"cpuid_ospke\":%s,\"segv_pkuerr_const\":%d,"
               "\"allocated_domains\":0,\"arena_bytes_per_sip\":0,\"wrpkru_switches\":0,"
               "\"wrpkru_only_elapsed_ns\":0,\"switch_and_rw_switches\":0,"
               "\"switch_and_rw_elapsed_ns\":0,\"authorized_rw_checksum\":0,"
               "\"expected_rw_checksum\":0,\"cross_tenant_read_trapped\":false,"
               "\"cross_tenant_read_si_code\":0,\"cross_tenant_read_si_pkey\":-1,"
               "\"cross_tenant_read_addr_match\":false,\"cross_tenant_write_trapped\":false,"
               "\"cross_tenant_write_si_code\":0,\"cross_tenant_write_si_pkey\":-1,"
               "\"cross_tenant_write_addr_match\":false,\"readonly_read_succeeded\":false,"
               "\"readonly_write_trapped\":false,\"readonly_write_si_code\":0,"
               "\"readonly_write_si_pkey\":-1,\"readonly_write_addr_match\":false,"
               "\"victim_memory_intact\":false,\"domains\":[]}\n",
               has_pku ? "true" : "false",
               has_ospke ? "true" : "false",
               SEGV_PKUERR);
        return 0;
    }

    uint32_t saved_pkru = hw_rdpkru();
    SipDomain domains[MAX_DOMAINS];
    memset(domains, 0, sizeof(domains));
    size_t allocated = 0;

    for (size_t i = 0; i < (size_t)req_domains; i++) {
        int pk = pkey_alloc(0, 0);
        if (pk < 1 || pk > MAX_DOMAINS) {
            fprintf(stderr, "pkey_alloc failed at domain %zu: pk=%d errno=%d\n", i, pk, errno);
            goto cleanup_fail;
        }
        void *mem = mmap(NULL, arena_bytes, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED) {
            fprintf(stderr, "mmap failed at domain %zu: errno=%d\n", i, errno);
            (void)pkey_free(pk);
            goto cleanup_fail;
        }
        if (pkey_mprotect(mem, arena_bytes, PROT_READ | PROT_WRITE, pk) != 0) {
            fprintf(stderr, "pkey_mprotect failed at domain %zu (pk=%d): errno=%d\n",
                    i, pk, errno);
            (void)munmap(mem, arena_bytes);
            (void)pkey_free(pk);
            goto cleanup_fail;
        }

        domains[i].sip_id = (uint32_t)i;
        domains[i].pkey = pk;
        domains[i].arena = mem;
        domains[i].size_bytes = arena_bytes;
        domains[i].pkru_rw = pkru_for_domain(pk, 0u);
        domains[i].pkru_ro = pkru_for_domain(pk, 2u);
        domains[i].sentinel = 0xA500000000000000ULL | ((uint64_t)i << 32u) | (uint64_t)pk;
        allocated++;

        /* Enter RW domain, verify rdpkru, seed sentinel, verify RO rdpkru, return host-only. */
        hw_wrpkru(domains[i].pkru_rw);
        domains[i].observed_rdpkru_rw = hw_rdpkru();
        volatile uint64_t *slot = (volatile uint64_t *)domains[i].arena;
        slot[0] = domains[i].sentinel;
        slot[1] = 0ULL;
        hw_wrpkru(domains[i].pkru_ro);
        domains[i].observed_rdpkru_ro = hw_rdpkru();
        hw_wrpkru(PKRU_HOST_ONLY);
    }

    /* Warm up CPU boost state across allocated SIP keys before timing. */
    for (uint64_t w = 0; w < 10000ULL; w++) {
        size_t idx = (size_t)(w % allocated);
        hw_wrpkru(domains[idx].pkru_rw);
    }

    /* 1. Benchmark pure live hardware wrpkru domain switches across all SIP keys. */
    uint64_t t0 = monotonic_raw_ns();
    for (uint64_t iter = 0; iter < (uint64_t)switches; iter++) {
        size_t idx = (size_t)(iter % allocated);
        hw_wrpkru(domains[idx].pkru_rw);
    }
    uint64_t t1 = monotonic_raw_ns();
    uint64_t wrpkru_only_elapsed_ns = (t1 > t0) ? (t1 - t0) : 1ULL;
    hw_wrpkru(PKRU_HOST_ONLY);

    /* 2. Benchmark live hardware wrpkru + authorized volatile read/write inside active SIP arena. */
    uint64_t checksum = 0ULL;
    uint64_t expected_checksum = 0ULL;
    uint64_t t2 = monotonic_raw_ns();
    for (uint64_t iter = 0; iter < (uint64_t)switches; iter++) {
        size_t idx = (size_t)(iter % allocated);
        hw_wrpkru(domains[idx].pkru_rw);
        volatile uint64_t *slot = (volatile uint64_t *)domains[idx].arena;
        uint64_t s = slot[0];
        slot[1] = iter;
        checksum ^= (s + iter);
    }
    uint64_t t3 = monotonic_raw_ns();
    uint64_t switch_and_rw_elapsed_ns = (t3 > t2) ? (t3 - t2) : 1ULL;
    hw_wrpkru(PKRU_HOST_ONLY);

    for (uint64_t iter = 0; iter < (uint64_t)switches; iter++) {
        size_t idx = (size_t)(iter % allocated);
        expected_checksum ^= (domains[idx].sentinel + iter);
    }

    /* 3. Install SIGSEGV (SA_SIGINFO) handler to capture live hardware SEGV_PKUERR traps. */
    struct sigaction sa;
    struct sigaction old_sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = pku_sigsegv_handler;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, &old_sa) != 0) {
        fprintf(stderr, "sigaction(SIGSEGV) failed: errno=%d\n", errno);
        goto cleanup_fail;
    }

    /* Trap A: SIP 0 attempts unauthorized cross-tenant READ of SIP 1 arena. */
    int read_trapped = 0;
    int read_si_code = 0;
    int read_si_pkey = -1;
    int read_addr_match = 0;
    g_fault_caught = 0;
    g_fault_si_code = 0;
    g_fault_si_pkey = -1;
    g_fault_si_addr = 0;
    if (sigsetjmp(g_fault_env, 1) == 0) {
        hw_wrpkru(domains[0].pkru_rw);
        volatile uint64_t *victim = (volatile uint64_t *)domains[1].arena;
        volatile uint64_t leaked = victim[0];
        (void)leaked;
        hw_wrpkru(PKRU_HOST_ONLY);
    } else {
        hw_wrpkru(PKRU_HOST_ONLY);
        read_trapped = (g_fault_caught != 0);
        read_si_code = g_fault_si_code;
        read_si_pkey = g_fault_si_pkey;
        read_addr_match = (g_fault_si_addr == (uintptr_t)domains[1].arena);
    }

    /* Trap B: SIP 0 attempts unauthorized cross-tenant WRITE to SIP 1 arena. */
    int write_trapped = 0;
    int write_si_code = 0;
    int write_si_pkey = -1;
    int write_addr_match = 0;
    g_fault_caught = 0;
    g_fault_si_code = 0;
    g_fault_si_pkey = -1;
    g_fault_si_addr = 0;
    if (sigsetjmp(g_fault_env, 1) == 0) {
        hw_wrpkru(domains[0].pkru_rw);
        volatile uint64_t *victim = (volatile uint64_t *)domains[1].arena;
        victim[0] = 0xDEADBEEFCAFEBABEULL;
        hw_wrpkru(PKRU_HOST_ONLY);
    } else {
        hw_wrpkru(PKRU_HOST_ONLY);
        write_trapped = (g_fault_caught != 0);
        write_si_code = g_fault_si_code;
        write_si_pkey = g_fault_si_pkey;
        write_addr_match = (g_fault_si_addr == (uintptr_t)domains[1].arena);
    }

    /* Trap C: SIP 0 attenuated to ReadOnly reads own arena OK, then traps on own WRITE. */
    volatile int ro_read_ok = 0;
    int ro_write_trapped = 0;
    int ro_write_si_code = 0;
    int ro_write_si_pkey = -1;
    int ro_write_addr_match = 0;
    g_fault_caught = 0;
    g_fault_si_code = 0;
    g_fault_si_pkey = -1;
    g_fault_si_addr = 0;
    if (sigsetjmp(g_fault_env, 1) == 0) {
        hw_wrpkru(domains[0].pkru_ro);
        volatile uint64_t *own = (volatile uint64_t *)domains[0].arena;
        uint64_t observed = own[0];
        if (observed == domains[0].sentinel) {
            ro_read_ok = 1;
        }
        own[0] = 0x1122334455667788ULL;
        hw_wrpkru(PKRU_HOST_ONLY);
    } else {
        hw_wrpkru(PKRU_HOST_ONLY);
        ro_write_trapped = (g_fault_caught != 0);
        ro_write_si_code = g_fault_si_code;
        ro_write_si_pkey = g_fault_si_pkey;
        ro_write_addr_match = (g_fault_si_addr == (uintptr_t)domains[0].arena);
    }

    (void)sigaction(SIGSEGV, &old_sa, NULL);

    /* 4. Confirm SIP 1 sentinel memory remained 100% intact after trapped write. */
    hw_wrpkru(domains[1].pkru_ro);
    uint64_t victim_after = ((volatile uint64_t *)domains[1].arena)[0];
    int victim_intact = (victim_after == domains[1].sentinel);
    hw_wrpkru(saved_pkru);

    /* Emit strict JSON summary. */
    printf("{\"cpuid_pku\":true,\"cpuid_ospke\":true,\"segv_pkuerr_const\":%d,"
           "\"allocated_domains\":%zu,\"arena_bytes_per_sip\":%lu,"
           "\"wrpkru_switches\":%llu,\"wrpkru_only_elapsed_ns\":%" PRIu64 ","
           "\"switch_and_rw_switches\":%llu,\"switch_and_rw_elapsed_ns\":%" PRIu64 ","
           "\"authorized_rw_checksum\":%" PRIu64 ",\"expected_rw_checksum\":%" PRIu64 ","
           "\"cross_tenant_read_trapped\":%s,\"cross_tenant_read_si_code\":%d,"
           "\"cross_tenant_read_si_pkey\":%d,\"cross_tenant_read_addr_match\":%s,"
           "\"cross_tenant_write_trapped\":%s,\"cross_tenant_write_si_code\":%d,"
           "\"cross_tenant_write_si_pkey\":%d,\"cross_tenant_write_addr_match\":%s,"
           "\"readonly_read_succeeded\":%s,\"readonly_write_trapped\":%s,"
           "\"readonly_write_si_code\":%d,\"readonly_write_si_pkey\":%d,"
           "\"readonly_write_addr_match\":%s,\"victim_memory_intact\":%s,\"domains\":[",
           SEGV_PKUERR,
           allocated,
           arena_bytes,
           switches,
           wrpkru_only_elapsed_ns,
           switches,
           switch_and_rw_elapsed_ns,
           checksum,
           expected_checksum,
           read_trapped ? "true" : "false",
           read_si_code,
           read_si_pkey,
           read_addr_match ? "true" : "false",
           write_trapped ? "true" : "false",
           write_si_code,
           write_si_pkey,
           write_addr_match ? "true" : "false",
           ro_read_ok ? "true" : "false",
           ro_write_trapped ? "true" : "false",
           ro_write_si_code,
           ro_write_si_pkey,
           ro_write_addr_match ? "true" : "false",
           victim_intact ? "true" : "false");

    for (size_t i = 0; i < allocated; i++) {
        printf("%s{\"sip_id\":%" PRIu32 ",\"pkey\":%d,\"base_addr\":%" PRIu64
               ",\"size_bytes\":%zu,\"observed_rdpkru_rw\":%" PRIu32
               ",\"observed_rdpkru_ro\":%" PRIu32 "}",
               (i == 0) ? "" : ",",
               domains[i].sip_id,
               domains[i].pkey,
               (uint64_t)(uintptr_t)domains[i].arena,
               domains[i].size_bytes,
               domains[i].observed_rdpkru_rw,
               domains[i].observed_rdpkru_ro);
    }
    printf("]}\n");

    for (size_t i = 0; i < allocated; i++) {
        (void)munmap(domains[i].arena, domains[i].size_bytes);
        (void)pkey_free(domains[i].pkey);
    }
    return 0;

cleanup_fail:
    hw_wrpkru(saved_pkru);
    for (size_t i = 0; i < allocated; i++) {
        (void)munmap(domains[i].arena, domains[i].size_bytes);
        (void)pkey_free(domains[i].pkey);
    }
    return 1;
}
"#;

/// Compile and run the ephemeral C11 AMD Zen 5 hardware PKU (`PKRU`) multi-tenant SIP probe,
/// cross-check every hardware-allocated domain and `rdpkru` readback through the pure Rust
/// [`PkuDomainController`], verify live `SEGV_PKUERR` fault traps and victim memory integrity,
/// and return a canonical-BLAKE3-sealed [`PkuHardwareBenchReceipt`].
pub fn run_live_pku_hardware_benchmark(
    repo_root: &Path,
    domain_count: usize,
    arena_bytes_per_sip: usize,
    wrpkru_switches: u64,
) -> Result<PkuHardwareBenchReceipt, PkuSandboxError> {
    if !(MIN_BENCH_SIP_DOMAINS..=MAX_PKU_SIP_DOMAINS).contains(&domain_count) {
        return Err(PkuSandboxError::InvalidBenchConfig {
            detail: format!(
                "domain_count={domain_count} must be in {MIN_BENCH_SIP_DOMAINS}..={MAX_PKU_SIP_DOMAINS}"
            ),
        });
    }
    if arena_bytes_per_sip == 0
        || arena_bytes_per_sip > MAX_SIP_ARENA_BYTES
        || (arena_bytes_per_sip % PKU_PAGE_SIZE) != 0
    {
        return Err(PkuSandboxError::ArenaSizeInvalid {
            size_bytes: arena_bytes_per_sip,
            max_bytes: MAX_SIP_ARENA_BYTES,
        });
    }
    if wrpkru_switches < MIN_BENCH_WRPKRU_SWITCHES {
        return Err(PkuSandboxError::InvalidBenchConfig {
            detail: format!(
                "wrpkru_switches={wrpkru_switches} must be >= {MIN_BENCH_WRPKRU_SWITCHES}"
            ),
        });
    }

    let compiler = probe_c11_compiler().ok_or(PkuSandboxError::CompilerNotFound)?;
    let compiler_display = compiler
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "cc".to_string());

    let probe_dir = make_ephemeral_probe_dir()?;
    let src_path = probe_dir.dir.join("pku_probe.c");
    let bin_path = probe_dir.dir.join("pku_probe");

    std::fs::write(&src_path, PKU_HARDWARE_PROBE_C11).map_err(|e| PkuSandboxError::IoFailed {
        op: "write_pku_probe_c",
        detail: e.to_string(),
    })?;

    let compile_out = Command::new(&compiler)
        .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&bin_path)
        .arg(&src_path)
        .output()
        .map_err(|e| PkuSandboxError::ProbeCompileFailed {
            compiler: compiler_display.clone(),
            detail: e.to_string(),
        })?;
    if !compile_out.status.success() {
        return Err(PkuSandboxError::ProbeCompileFailed {
            compiler: compiler_display,
            detail: format!(
                "status={:?}, stderr={}",
                compile_out.status.code(),
                String::from_utf8_lossy(&compile_out.stderr)
            ),
        });
    }

    let run_out = Command::new(&bin_path)
        .arg(domain_count.to_string())
        .arg(arena_bytes_per_sip.to_string())
        .arg(wrpkru_switches.to_string())
        .output()
        .map_err(|e| PkuSandboxError::ProbeRunFailed {
            detail: e.to_string(),
        })?;

    // Drop ephemeral tempdir immediately after execution so zero temp files linger.
    drop(probe_dir);

    if !run_out.status.success() {
        return Err(PkuSandboxError::ProbeRunFailed {
            detail: format!(
                "status={:?}, stderr={}",
                run_out.status.code(),
                String::from_utf8_lossy(&run_out.stderr)
            ),
        });
    }

    let parsed: UntrustedPkuProbeOutput =
        serde_json::from_slice(&run_out.stdout).map_err(|e| PkuSandboxError::ProbeRunFailed {
            detail: format!(
                "invalid probe JSON: {e} (stdout={:?})",
                String::from_utf8_lossy(&run_out.stdout)
            ),
        })?;

    if !parsed.cpuid_pku || !parsed.cpuid_ospke {
        return Err(PkuSandboxError::HardwarePkuUnsupported {
            cpuid_pku: parsed.cpuid_pku,
            cpuid_ospke: parsed.cpuid_ospke,
        });
    }
    if parsed.segv_pkuerr_const != LINUX_SEGV_PKUERR {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "probe SEGV_PKUERR={} != expected {LINUX_SEGV_PKUERR}",
                parsed.segv_pkuerr_const
            ),
        });
    }
    if parsed.allocated_domains != domain_count || parsed.domains.len() != domain_count {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "allocated_domains={} (records={}) != requested {domain_count}",
                parsed.allocated_domains,
                parsed.domains.len()
            ),
        });
    }
    if parsed.arena_bytes_per_sip != arena_bytes_per_sip {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "arena_bytes_per_sip={} != requested {arena_bytes_per_sip}",
                parsed.arena_bytes_per_sip
            ),
        });
    }
    if parsed.wrpkru_switches != wrpkru_switches || parsed.switch_and_rw_switches != wrpkru_switches
    {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "switch count mismatch: wrpkru={} rw={} expected={wrpkru_switches}",
                parsed.wrpkru_switches, parsed.switch_and_rw_switches
            ),
        });
    }

    // Cross-register EVERY live hardware-allocated domain into pure Rust PkuDomainController
    // to prove key uniqueness (1..=15), <=128 KiB bounds, page alignment, pairwise disjoint
    // address intervals, and exact rdpkru bit-for-bit agreement!
    let mut controller = PkuDomainController::new();
    let mut verified_domains: Vec<VerifiedPkuDomainRecord> = Vec::with_capacity(domain_count);
    for raw in &parsed.domains {
        let key = PkuKeyId::try_new(raw.pkey)?;
        let arena = SipArenaSpan::try_new(raw.base_addr, raw.size_bytes)?;
        let domain =
            controller.register_domain(raw.sip_id, key, arena, PkuAccessRights::ReadWrite)?;
        let expected_rw = domain.pkru_word();
        if raw.observed_rdpkru_rw != expected_rw {
            return Err(PkuSandboxError::ProbeVerificationFailed {
                detail: format!(
                    "SIP {} key {} RW rdpkru {:#010x} != model {:#010x}",
                    raw.sip_id, raw.pkey, raw.observed_rdpkru_rw, expected_rw
                ),
            });
        }
        let expected_ro = PkuAccessRights::ReadOnly.pkru_word_for_key(key);
        if raw.observed_rdpkru_ro != expected_ro {
            return Err(PkuSandboxError::ProbeVerificationFailed {
                detail: format!(
                    "SIP {} key {} RO rdpkru {:#010x} != model {:#010x}",
                    raw.sip_id, raw.pkey, raw.observed_rdpkru_ro, expected_ro
                ),
            });
        }
        verified_domains.push(VerifiedPkuDomainRecord {
            sip_id: raw.sip_id,
            pkey: raw.pkey,
            base_addr_hex: format!("{:#018x}", raw.base_addr),
            size_bytes: raw.size_bytes,
            pkru_rw_hex: format!("{:#010x}", expected_rw),
            pkru_ro_hex: format!("{:#010x}", expected_ro),
        });
    }

    let sip0_pkey = i32::from(controller.get_domain(0)?.key().raw());
    let sip1_pkey = i32::from(controller.get_domain(1)?.key().raw());

    let authorized_rw_verified = parsed.authorized_rw_checksum == parsed.expected_rw_checksum;
    let cross_tenant_read_trap_pkuerr = parsed.cross_tenant_read_trapped
        && parsed.cross_tenant_read_si_code == LINUX_SEGV_PKUERR
        && parsed.cross_tenant_read_si_pkey == sip1_pkey
        && parsed.cross_tenant_read_addr_match;
    let cross_tenant_write_trap_pkuerr = parsed.cross_tenant_write_trapped
        && parsed.cross_tenant_write_si_code == LINUX_SEGV_PKUERR
        && parsed.cross_tenant_write_si_pkey == sip1_pkey
        && parsed.cross_tenant_write_addr_match;
    let readonly_write_trap_pkuerr = parsed.readonly_read_succeeded
        && parsed.readonly_write_trapped
        && parsed.readonly_write_si_code == LINUX_SEGV_PKUERR
        && parsed.readonly_write_si_pkey == sip0_pkey
        && parsed.readonly_write_addr_match;

    if !authorized_rw_verified {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "authorized RW checksum mismatch: got {:#x}, expected {:#x}",
                parsed.authorized_rw_checksum, parsed.expected_rw_checksum
            ),
        });
    }
    if !cross_tenant_read_trap_pkuerr {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "cross-tenant read did not trap with expected SEGV_PKUERR (trapped={}, si_code={}, si_pkey={}, expected_pkey={}, addr_match={})",
                parsed.cross_tenant_read_trapped,
                parsed.cross_tenant_read_si_code,
                parsed.cross_tenant_read_si_pkey,
                sip1_pkey,
                parsed.cross_tenant_read_addr_match
            ),
        });
    }
    if !cross_tenant_write_trap_pkuerr {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "cross-tenant write did not trap with expected SEGV_PKUERR (trapped={}, si_code={}, si_pkey={}, expected_pkey={}, addr_match={})",
                parsed.cross_tenant_write_trapped,
                parsed.cross_tenant_write_si_code,
                parsed.cross_tenant_write_si_pkey,
                sip1_pkey,
                parsed.cross_tenant_write_addr_match
            ),
        });
    }
    if !readonly_write_trap_pkuerr {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: format!(
                "readonly write did not trap with expected SEGV_PKUERR (ro_read_ok={}, trapped={}, si_code={}, si_pkey={}, expected_pkey={}, addr_match={})",
                parsed.readonly_read_succeeded,
                parsed.readonly_write_trapped,
                parsed.readonly_write_si_code,
                parsed.readonly_write_si_pkey,
                sip0_pkey,
                parsed.readonly_write_addr_match
            ),
        });
    }
    if !parsed.victim_memory_intact {
        return Err(PkuSandboxError::ProbeVerificationFailed {
            detail: "victim SIP 1 memory was modified despite SEGV_PKUERR trap".to_string(),
        });
    }

    let wrpkru_only_ns_per_switch =
        (parsed.wrpkru_only_elapsed_ns as f64) / (parsed.wrpkru_switches as f64);
    let switch_and_rw_ns_per_switch =
        (parsed.switch_and_rw_elapsed_ns as f64) / (parsed.switch_and_rw_switches as f64);

    let git_commit = resolve_git_commit(repo_root);
    let mut receipt = PkuHardwareBenchReceipt {
        schema: PKU_BENCH_SCHEMA.to_string(),
        git_commit,
        compiler_used: compiler_display,
        cpuid_pku: parsed.cpuid_pku,
        cpuid_ospke: parsed.cpuid_ospke,
        allocated_domains: controller.domain_count(),
        arena_bytes_per_sip,
        wrpkru_switches: parsed.wrpkru_switches,
        wrpkru_only_elapsed_ns: parsed.wrpkru_only_elapsed_ns,
        wrpkru_only_ns_per_switch,
        switch_and_rw_switches: parsed.switch_and_rw_switches,
        switch_and_rw_elapsed_ns: parsed.switch_and_rw_elapsed_ns,
        switch_and_rw_ns_per_switch,
        authorized_rw_checksum_hex: format!("{:#018x}", parsed.authorized_rw_checksum),
        authorized_rw_verified,
        rdpkru_cross_check_verified: true,
        cross_tenant_read_trap_pkuerr,
        cross_tenant_read_si_code: parsed.cross_tenant_read_si_code,
        cross_tenant_read_si_pkey: parsed.cross_tenant_read_si_pkey,
        cross_tenant_write_trap_pkuerr,
        cross_tenant_write_si_code: parsed.cross_tenant_write_si_code,
        cross_tenant_write_si_pkey: parsed.cross_tenant_write_si_pkey,
        readonly_write_trap_pkuerr,
        readonly_write_si_code: parsed.readonly_write_si_code,
        readonly_write_si_pkey: parsed.readonly_write_si_pkey,
        victim_memory_intact_after_trapped_write: parsed.victim_memory_intact,
        domains: verified_domains,
        residual_tcb_boundaries: PKU_RESIDUAL_TCB_BOUNDARIES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = receipt.compute_canonical_blake3();
    Ok(receipt)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pku_key_id_rejects_host_key_zero_and_out_of_range() {
        assert_eq!(
            PkuKeyId::try_new(0).unwrap_err(),
            PkuSandboxError::InvalidPkuKey { raw_key: 0 }
        );
        assert_eq!(
            PkuKeyId::try_new(16).unwrap_err(),
            PkuSandboxError::InvalidPkuKey { raw_key: 16 }
        );
        for k in 1u8..=15u8 {
            assert_eq!(PkuKeyId::try_new(k).unwrap().raw(), k);
        }
    }

    #[test]
    fn pku_domain_controller_enforces_bounds_disjointness_and_monotonic_rights() {
        let mut ctrl = PkuDomainController::new();
        let k1 = PkuKeyId::try_new(1).unwrap();
        let k2 = PkuKeyId::try_new(2).unwrap();
        let a1 = SipArenaSpan::try_new(0x1000_0000, MAX_SIP_ARENA_BYTES).unwrap();
        let a2 = SipArenaSpan::try_new(0x1002_0000, MAX_SIP_ARENA_BYTES).unwrap();

        // Reject oversized arena (> 128 KiB) and unaligned arena
        assert_eq!(
            SipArenaSpan::try_new(0x1000_0000, MAX_SIP_ARENA_BYTES + PKU_PAGE_SIZE).unwrap_err(),
            PkuSandboxError::ArenaSizeInvalid {
                size_bytes: MAX_SIP_ARENA_BYTES + PKU_PAGE_SIZE,
                max_bytes: MAX_SIP_ARENA_BYTES,
            }
        );
        assert_eq!(
            SipArenaSpan::try_new(0x1000_0001, PKU_PAGE_SIZE).unwrap_err(),
            PkuSandboxError::ArenaUnaligned {
                base_addr: 0x1000_0001,
                size_bytes: PKU_PAGE_SIZE,
            }
        );

        ctrl.register_domain(0, k1, a1, PkuAccessRights::ReadWrite)
            .unwrap();
        // Reject overlapping arena
        let overlapping = SipArenaSpan::try_new(0x1001_F000, PKU_PAGE_SIZE * 2).unwrap();
        assert!(matches!(
            ctrl.register_domain(1, k2, overlapping, PkuAccessRights::ReadWrite),
            Err(PkuSandboxError::ArenaOverlap {
                existing_sip_id: 0,
                existing_start: _,
                existing_end: _,
                new_start: _,
                new_end: _,
            })
        ));
        // Reject duplicate key
        assert_eq!(
            ctrl.register_domain(1, k1, a2, PkuAccessRights::ReadWrite)
                .unwrap_err(),
            PkuSandboxError::KeyConflict { key: 1 }
        );
        ctrl.register_domain(1, k2, a2, PkuAccessRights::ReadWrite)
            .unwrap();

        // Exact PKRU words: host key 0 = 00, active key = rights, all others = 11
        assert_eq!(ctrl.pkru_for_sip(0).unwrap(), 0xFFFF_FFF0);
        assert_eq!(ctrl.pkru_for_sip(1).unwrap(), 0xFFFF_FFCC);

        // Authorized own access passes; cross-tenant access fails closed
        assert!(ctrl.verify_access(0, 0x1000_0000, 8, true).is_ok());
        assert_eq!(
            ctrl.verify_access(0, 0x1002_0000, 8, false).unwrap_err(),
            PkuSandboxError::AccessDenied {
                active_sip_id: 0,
                target_addr: 0x1002_0000,
                len: 8,
                is_write: false,
            }
        );

        // Monotonic attenuation ReadWrite -> ReadOnly -> NoAccess; escalation fails closed
        assert_eq!(
            ctrl.attenuate_rights(0, PkuAccessRights::ReadOnly).unwrap(),
            0xFFFF_FFF8
        );
        assert!(ctrl.verify_access(0, 0x1000_0000, 8, false).is_ok());
        assert!(ctrl.verify_access(0, 0x1000_0000, 8, true).is_err());
        assert_eq!(
            ctrl.attenuate_rights(0, PkuAccessRights::ReadWrite)
                .unwrap_err(),
            PkuSandboxError::RightsEscalation {
                sip_id: 0,
                current: PkuAccessRights::ReadOnly,
                requested: PkuAccessRights::ReadWrite,
            }
        );
        assert_eq!(
            ctrl.attenuate_rights(0, PkuAccessRights::NoAccess).unwrap(),
            PKRU_HOST_ONLY_DENY_ALL_TENANTS
        );
        assert!(ctrl.verify_access(0, 0x1000_0000, 8, false).is_err());
    }

    #[test]
    fn pku_domain_controller_caps_at_15_domains() {
        let mut ctrl = PkuDomainController::new();
        for idx in 0..MAX_PKU_SIP_DOMAINS {
            let key = PkuKeyId::try_new((idx + 1) as u8).unwrap();
            let base = 0x2000_0000u64 + (idx as u64) * (MAX_SIP_ARENA_BYTES as u64);
            let arena = SipArenaSpan::try_new(base, MAX_SIP_ARENA_BYTES).unwrap();
            ctrl.register_domain(idx as u32, key, arena, PkuAccessRights::ReadWrite)
                .unwrap();
        }
        assert_eq!(ctrl.domain_count(), MAX_PKU_SIP_DOMAINS);
        let extra_arena = SipArenaSpan::try_new(0x4000_0000, PKU_PAGE_SIZE).unwrap();
        assert_eq!(
            ctrl.register_domain(
                99,
                PkuKeyId::try_new(1).unwrap(),
                extra_arena,
                PkuAccessRights::ReadWrite,
            )
            .unwrap_err(),
            PkuSandboxError::KeyExhausted {
                max_domains: MAX_PKU_SIP_DOMAINS,
            }
        );
    }
}
