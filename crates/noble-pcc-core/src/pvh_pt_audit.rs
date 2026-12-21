//! Verus-verified `#![no_std]` static PVH ELF64 & 4-level x86-64 embedded
//! page-table auditor (`nx-verus-core-pt`), supporting both the fixed-profile
//! R5-HW entry point ([`audit_r5_boot_image`]) and parameterized boot layouts
//! ([`StaticPvhBootLayout`] + [`audit_static_pvh_boot_image`]).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero duplication, zero heap allocation, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Honest scope: [`audit_r5_boot_image`] and [`audit_static_pvh_boot_image`]
//! prove properties strictly over the **initial embedded page tables** in the
//! static PVH ELF image (from `R5_PML4_VADDR` or `layout.pml4_vaddr`), not
//! dynamic post-boot MMIO mappings or later CR3/PTE mutations.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_pt_load_geometry, validate_pvh_physical_placement, Elf64HeaderInfo, ElfCoreError,
    PtLoadEntry, ELF64_PHENTSIZE, ET_EXEC, PAGE_SIZE, PF_R, PF_W, PF_X,
};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{
    spec_page_end, spec_page_start, spec_pt_load_geometry_valid, spec_pvh_physical_valid,
    spec_u16_le, spec_u32_le, spec_u32_le_bits, spec_u64_le, spec_u64_le_bits, ELF64_EHDR_SIZE,
    ELFCLASS64, ELFDATA2LSB, EM_X86_64, EV_CURRENT, PN_XNUM,
};

// ============================================================================
// Fixed R5-HW Boot Profile Constants (Compiled In — Zero Caller Parameters)
// ============================================================================

/// Fixed R5-HW 32-bit/64-bit PVH physical & virtual boot entry (`RX_LOAD_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_BOOT_ENTRY: u64 = 0x0020_0000;

/// Fixed R5-HW root PML4 physical & virtual address (`R5_PML4_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_PML4_VADDR: u64 = 0x0020_f000;

/// Fixed R5-HW unmapped hardware stack guard page address (`R5_STACK_GUARD_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_GUARD_VADDR: u64 = 0x0023_0000;

/// Fixed R5-HW `PT_LOAD[0]` RX page count (`0x0020_0000..0x0020_f000`, 15 × 4 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_RX_PAGE_COUNT: u64 = 15;

/// Fixed R5-HW pure-Noble linked kernel start VA (`KERNEL_TEXT_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_PURE_KERNEL_VADDR: u64 = 0x0020_1000;

/// Fixed R5-HW pure-Noble linked kernel byte length (`EXPECTED_PURE_OS_KERNEL_LEN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_PURE_KERNEL_LEN: u64 = 41_571;

/// Fixed R5-HW `os_blake3_auth_exec` start VA (`R5_BLAKE3_AUTH_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_BLAKE3_AUTH_VADDR: u64 = 0x0020_c000;

/// Fixed R5-HW `os_blake3_auth_exec` byte length (`EXPECTED_OS_BLAKE3_AUTH_LEN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_BLAKE3_AUTH_LEN: u64 = 4_064;

/// Fixed R5-HW `os_nvme_queue_exec` start VA (`R5_NVME_QUEUE_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_NVME_VADDR: u64 = 0x0020_d000;

/// Fixed R5-HW `os_nvme_queue_exec` byte length (`EXPECTED_OS_NVME_QUEUE_LEN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_NVME_LEN: u64 = 3_433;

/// Fixed R5-HW `os_gpu_compositor_exec` start VA (`R5_GPU_COMPOSITOR_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_GPU_VADDR: u64 = 0x0020_e000;

/// Fixed R5-HW `os_gpu_compositor_exec` byte length (`EXPECTED_OS_GPU_COMPOSITOR_LEN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_GPU_LEN: u64 = 4_070;

// ============================================================================
// Step 2 Wave 2 `--r5-hw-composed` Boot Profile Constants (Exact Measured Map)
// ============================================================================

/// Fixed `--r5-hw-composed` 32-bit/64-bit PVH physical & virtual boot entry (`RX_LOAD_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_BOOT_ENTRY: u64 = 0x0020_0000;

/// Fixed `--r5-hw-composed` root PML4 physical & virtual address (`R5C_PML4_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_PML4_VADDR: u64 = 0x0020_5000;

/// Fixed `--r5-hw-composed` unmapped hardware stack guard page (`R5C_STACK_GUARD_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_GUARD_VADDR: u64 = 0x0021_a000;

/// Fixed `--r5-hw-composed` `PT_LOAD[0]` RX page count (`0x0020_0000..0x0020_5000`, 5 × 4 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_RX_PAGE_COUNT: u64 = 5;

/// Fixed `--r5-hw-composed` `os_step_root_nvme_auth_exec` caller VA (`R5C_OS_STEP_VADDR`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_ROOT_VADDR: u64 = 0x0020_1000;

/// Fixed `--r5-hw-composed` `os_step_root_nvme_auth_exec` caller body length (`CanonicalLinkedPcc`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_ROOT_CALLER_LEN: u64 = 2_966;

/// Fixed `--r5-hw-composed` `os_nvme_boot_init_exec` VA inside linked root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_NVME_BOOT_INIT_VADDR: u64 = 0x0020_1ba0;

/// Fixed `--r5-hw-composed` `os_nvme_boot_init_exec` exact byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_NVME_BOOT_INIT_LEN: u64 = 569;

/// Fixed `--r5-hw-composed` `os_cap_arena_exec` VA inside linked root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_CAP_ARENA_VADDR: u64 = 0x0020_1de0;

/// Fixed `--r5-hw-composed` `os_cap_arena_exec` exact byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_CAP_ARENA_LEN: u64 = 3_088;

/// Fixed `--r5-hw-composed` `os_gpu_compositor_auth_exec` VA inside linked root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_GPU_AUTH_VADDR: u64 = 0x0020_29f0;

/// Fixed `--r5-hw-composed` `os_gpu_compositor_auth_exec` exact byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_GPU_AUTH_LEN: u64 = 4_072;

/// Fixed `--r5-hw-composed` `os_nvme_queue_v2_exec` VA inside linked root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_NVME_QUEUE_V2_VADDR: u64 = 0x0020_39e0;

/// Fixed `--r5-hw-composed` `os_nvme_queue_v2_exec` exact byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_NVME_QUEUE_V2_LEN: u64 = 3_523;

// ============================================================================
// ELF64 & Xen PVH Note Constants
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_LOAD: u32 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_DYNAMIC: u32 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_INTERP: u32 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_NOTE: u32 = 4;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ELF64_SHENTSIZE: u16 = 64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_RELA: u32 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_DYNAMIC: u32 = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_REL: u32 = 9;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SHT_RELR: u32 = 19;

/// Xen PVH 32-bit physical entry note type (`XEN_ELFNOTE_PHYS32_ENTRY`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;

// ============================================================================
// x86-64 4-Level Page Table Constants & Bounded Walk Limits
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PAGE_SIZE_2M: u64 = 2_097_152;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PT_ENTRIES: usize = 512;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_PRESENT: u64 = 1u64 << 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_WRITABLE: u64 = 1u64 << 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_USER: u64 = 1u64 << 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_PS: u64 = 1u64 << 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_NX: u64 = 1u64 << 63;

/// Physical frame address mask for 4 KiB pages / non-leaf table pointers (bits `12..=47`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_ADDR_MASK_4K: u64 = 0x0000_ffff_ffff_f000;
/// Physical frame address mask for 2 MiB large pages (bits `21..=47`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_ADDR_MASK_2M: u64 = 0x0000_ffff_ffe0_0000;
/// Reserved/unsupported high bits `48..=62` (covers `MAXPHYADDR..=51` reserved MBZ + unused/PKU bits).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PTE_RESERVED_HIGH_MASK: u64 = 0x7fff_0000_0000_0000;
/// Architecturally reserved low bits `13..=20` in a 2 MiB PDE (`PS = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PDE_2M_RESERVED_LOW_MASK: u64 = 0x0000_0000_001f_e000;

/// Bounded `#![no_std]` static PVH `PT_LOAD` table capacity.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PT_LOADS: usize = 16;
/// Bounded reachable page-table page count (root PML4 + up to 15 subtables).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_TABLE_PAGES: u16 = 16;
/// Bounded present leaf mapping capacity (R5-HW uses 53 leaves).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_LEAVES: usize = 512;

/// Fixed capacity of active executable intervals in [`StaticPvhBootLayout`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_STATIC_PVH_EXEC_INTERVALS: usize = 8;
/// Exclusive upper bound on low 32-bit identity-mapped PVH guest RAM (`4 GiB`).
///
/// Every address `< STATIC_PVH_LOW_RAM_LIMIT` is canonical low-half x86-64
/// (`(va >> 47) == 0`) and fits losslessly in Xen PVH's 32-bit `PHYS32_ENTRY`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STATIC_PVH_LOW_RAM_LIMIT: u64 = 0x1_0000_0000;

// ============================================================================
// Parameterized Static PVH Boot Layout Descriptor (`#![no_std]`, POD-Only)
// ============================================================================

/// Half-open virtual/physical executable byte interval `[start_vaddr, end_vaddr)`
/// required to be file-backed `PF_R | PF_X` (`!PF_W`) and identity-mapped R+X.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecInterval {
    pub start_vaddr: u64,
    pub end_vaddr: u64,
}

/// Empty placeholder interval for inactive tail slots in
/// [`StaticPvhBootLayout::exec_intervals`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EMPTY_EXEC_INTERVAL: ExecInterval = ExecInterval {
    start_vaddr: 0,
    end_vaddr: 0,
};

/// Fixed-capacity static PVH boot layout descriptor audited by
/// [`audit_static_pvh_boot_image`].
///
/// Only `exec_intervals[0..active_exec_count]` are active; descriptors must
/// satisfy [`is_valid_static_pvh_boot_layout`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvhBootLayout {
    pub entry_vaddr: u64,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub active_exec_count: usize,
    pub exec_intervals: [ExecInterval; MAX_STATIC_PVH_EXEC_INTERVALS],
}

/// Compiled-in [`StaticPvhBootLayout`] matching the legacy R5-HW boot profile
/// audited by [`audit_r5_boot_image`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_BOOT_LAYOUT: StaticPvhBootLayout = StaticPvhBootLayout {
    entry_vaddr: R5_BOOT_ENTRY,
    pml4_vaddr: R5_PML4_VADDR,
    guard_vaddr: R5_GUARD_VADDR,
    active_exec_count: 5,
    exec_intervals: [
        ExecInterval {
            start_vaddr: R5_BOOT_ENTRY,
            end_vaddr: R5_BOOT_ENTRY + PAGE_SIZE,
        },
        ExecInterval {
            start_vaddr: R5_PURE_KERNEL_VADDR,
            end_vaddr: R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN,
        },
        ExecInterval {
            start_vaddr: R5_BLAKE3_AUTH_VADDR,
            end_vaddr: R5_BLAKE3_AUTH_VADDR + R5_BLAKE3_AUTH_LEN,
        },
        ExecInterval {
            start_vaddr: R5_NVME_VADDR,
            end_vaddr: R5_NVME_VADDR + R5_NVME_LEN,
        },
        ExecInterval {
            start_vaddr: R5_GPU_VADDR,
            end_vaddr: R5_GPU_VADDR + R5_GPU_LEN,
        },
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
    ],
};

/// Compiled-in [`StaticPvhBootLayout`] pinning the exact measured Step 2 Wave 2
/// `--r5-hw-composed` shipping PVH boot image (Page 0 hardware bridge + all 5 exact
/// non-padding certified bodies inside the `CanonicalLinkedPcc` root).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const R5_COMPOSED_BOOT_LAYOUT: StaticPvhBootLayout = StaticPvhBootLayout {
    entry_vaddr: R5_COMPOSED_BOOT_ENTRY,
    pml4_vaddr: R5_COMPOSED_PML4_VADDR,
    guard_vaddr: R5_COMPOSED_GUARD_VADDR,
    active_exec_count: 6,
    exec_intervals: [
        ExecInterval {
            start_vaddr: R5_COMPOSED_BOOT_ENTRY,
            end_vaddr: R5_COMPOSED_BOOT_ENTRY + PAGE_SIZE,
        },
        ExecInterval {
            start_vaddr: R5_COMPOSED_ROOT_VADDR,
            end_vaddr: R5_COMPOSED_ROOT_VADDR + R5_COMPOSED_ROOT_CALLER_LEN,
        },
        ExecInterval {
            start_vaddr: R5_COMPOSED_NVME_BOOT_INIT_VADDR,
            end_vaddr: R5_COMPOSED_NVME_BOOT_INIT_VADDR + R5_COMPOSED_NVME_BOOT_INIT_LEN,
        },
        ExecInterval {
            start_vaddr: R5_COMPOSED_CAP_ARENA_VADDR,
            end_vaddr: R5_COMPOSED_CAP_ARENA_VADDR + R5_COMPOSED_CAP_ARENA_LEN,
        },
        ExecInterval {
            start_vaddr: R5_COMPOSED_GPU_AUTH_VADDR,
            end_vaddr: R5_COMPOSED_GPU_AUTH_VADDR + R5_COMPOSED_GPU_AUTH_LEN,
        },
        ExecInterval {
            start_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR,
            end_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR + R5_COMPOSED_NVME_QUEUE_V2_LEN,
        },
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
    ],
};

// ============================================================================
// Public Sealed Output & Error Types
// ============================================================================

/// Sealed proof-witness summary returned exclusively by [`audit_r5_boot_image`]
/// and [`audit_static_pvh_boot_image`].
///
/// `#[non_exhaustive]` prevents external crates from fabricating an
/// `R5BootFacts` literal without passing the verified ELF & page-table audit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct R5BootFacts {
    pub boot_entry_vaddr: u64,
    pub xen_phys32_entry: u32,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub pt_load_count: u16,
    pub table_pages_visited: u16,
    pub present_2m_leaves: u16,
    pub present_4k_leaves: u16,
    pub exec_leaf_count: u16,
    pub writable_leaf_count: u16,
    /// Explicitly true: proves properties only for the initial embedded page tables
    /// in the static ELF image, not dynamic runtime MMIO mappings.
    pub initial_embedded_mappings_only: bool,
}

/// Fail-closed error variants returned by [`audit_r5_boot_image`] and
/// [`audit_static_pvh_boot_image`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootError {
    ElfHeaderInvalid(ElfCoreError),
    NotStaticExecutable,
    DynamicSegmentForbidden,
    ForbiddenSectionHeader,
    TooManyPtLoadSegments,
    PtLoadGeometryInvalid(ElfCoreError),
    PvhPhysicalPlacementInvalid(ElfCoreError),
    MalformedNoteSegment,
    InvalidXenNoteDescriptor,
    MissingXenPhys32Note,
    DuplicateXenPhys32Note,
    BootEntryNoteMismatch,
    UnexpectedBootEntry,
    RequiredExecNotFileBackedRx,
    TablePageNotFileBacked,
    Unsupported1GibPage,
    ReservedPteBits,
    UserPteForbidden,
    RecursivePageTableAlias,
    WritablePageTableFrame,
    UnexpectedTableLayout,
    DirectWxViolation,
    WritableAliasOfExecutablePage,
    GuardPageMapped,
    RequiredExecMappingInvalid,
    UnexpectedExecutableMapping,
    InvalidBootLayout,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TableFrameRecord {
    paddr: u64,
    level: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PhysLeaf {
    va_base: u64,
    pa_base: u64,
    size: u64,
    eff_rw: bool,
    eff_nx: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WalkCounters {
    table_pages_visited: u16,
    present_2m_leaves: u16,
    present_4k_leaves: u16,
    exec_leaf_count: u16,
    writable_leaf_count: u16,
    leaf_count: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SinglePageWalk {
    Unmapped,
    Mapped {
        pa_base: u64,
        eff_rw: bool,
        eff_nx: bool,
        is_2m: bool,
    },
}

// ============================================================================
// Pure Formal Specifications Directly Over `elf: Seq<u8>`
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

/// Exact translation outcome of an x86-64 4-level page-table walk for one byte `va`.
pub ghost struct SpecTranslation {
    pub paddr: int,
    pub eff_rw: bool,
    pub eff_nx: bool,
    pub is_2m: bool,
}

/// Complete architectural outcome of walking `va` from `root_paddr` in `elf`.
pub ghost enum SpecWalkOutcome {
    /// Non-canonical address or `P == 0` at PML4, PDPT, PD, or PT.
    Unmapped,
    /// Valid architectural translation to physical byte `paddr` with effective permissions.
    Mapped(SpecTranslation),
    /// Invalid or unsupported table state (unaligned/non-file-backed table, 1 GiB page, or reserved bits).
    Fault,
}

// --- ELF64 Header & PHDR Specifications Directly on `elf: Seq<u8>` ---

pub open spec fn spec_elf64_exec_header_valid(elf: Seq<u8>) -> bool {
    elf.len() >= ELF64_EHDR_SIZE as int
        && elf[0] == 0x7fu8
        && elf[1] == 0x45u8
        && elf[2] == 0x4cu8
        && elf[3] == 0x46u8
        && elf[4] == ELFCLASS64
        && elf[5] == ELFDATA2LSB
        && elf[6] == EV_CURRENT
        && spec_u16_le(elf, 16) == ET_EXEC as int
        && spec_u16_le(elf, 18) == EM_X86_64 as int
        && spec_u32_le(elf, 20) == EV_CURRENT as int
        && spec_u16_le(elf, 52) == ELF64_EHDR_SIZE as int
        && spec_u16_le(elf, 54) == ELF64_PHENTSIZE as int
        && spec_u16_le(elf, 56) < PN_XNUM as int
        && (spec_u16_le(elf, 56) > 0 ==> spec_u64_le(elf, 32) > 0)
        && spec_u64_le(elf, 32) + spec_u16_le(elf, 56) * (ELF64_PHENTSIZE as int) <= elf.len()
}

pub open spec fn spec_e_entry(elf: Seq<u8>) -> int {
    spec_u64_le(elf, 24)
}

pub open spec fn spec_e_phoff(elf: Seq<u8>) -> int {
    spec_u64_le(elf, 32)
}

pub open spec fn spec_e_shoff(elf: Seq<u8>) -> int {
    spec_u64_le(elf, 40)
}

pub open spec fn spec_e_phnum(elf: Seq<u8>) -> int {
    spec_u16_le(elf, 56)
}

pub open spec fn spec_e_shentsize(elf: Seq<u8>) -> int {
    spec_u16_le(elf, 58)
}

pub open spec fn spec_e_shnum(elf: Seq<u8>) -> int {
    spec_u16_le(elf, 60)
}

pub open spec fn spec_phdr_off(elf: Seq<u8>, idx: int) -> int {
    spec_e_phoff(elf) + idx * (ELF64_PHENTSIZE as int)
}

pub open spec fn spec_phdr_type(elf: Seq<u8>, idx: int) -> int {
    spec_u32_le(elf, spec_phdr_off(elf, idx))
}

pub open spec fn spec_phdr_flags(elf: Seq<u8>, idx: int) -> u32 {
    spec_u32_le_bits(elf, spec_phdr_off(elf, idx) + 4)
}

pub open spec fn spec_phdr_offset(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 8)
}

pub open spec fn spec_phdr_vaddr(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 16)
}

pub open spec fn spec_phdr_paddr(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 24)
}

pub open spec fn spec_phdr_filesz(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 32)
}

pub open spec fn spec_phdr_memsz(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 40)
}

pub open spec fn spec_phdr_align(elf: Seq<u8>, idx: int) -> int {
    spec_u64_le(elf, spec_phdr_off(elf, idx) + 48)
}

pub open spec fn spec_shdr_type(elf: Seq<u8>, idx: int) -> int {
    spec_u32_le(elf, spec_e_shoff(elf) + idx * (ELF64_SHENTSIZE as int) + 4)
}

pub open spec fn spec_sections_static_clean(elf: Seq<u8>) -> bool {
    if spec_e_shnum(elf) == 0 {
        spec_e_shoff(elf) == 0
    } else {
        spec_e_shentsize(elf) == ELF64_SHENTSIZE as int
            && spec_e_shoff(elf) > 0
            && spec_e_shoff(elf) + spec_e_shnum(elf) * (ELF64_SHENTSIZE as int) <= elf.len()
            && forall|s: int|
                0 <= s < spec_e_shnum(elf) ==> {
                    let t = #[trigger] spec_shdr_type(elf, s);
                    t != SHT_RELA as int
                        && t != SHT_DYNAMIC as int
                        && t != SHT_REL as int
                        && t != SHT_RELR as int
                }
    }
}

pub open spec fn spec_phdrs_no_dynamic(elf: Seq<u8>) -> bool {
    forall|i: int|
        0 <= i < spec_e_phnum(elf) ==> {
            let t = #[trigger] spec_phdr_type(elf, i);
            t != PT_DYNAMIC as int && t != PT_INTERP as int
        }
}

pub open spec fn spec_phdr_is_valid_static_pvh_load(elf: Seq<u8>, i: int) -> bool {
    spec_phdr_filesz(elf, i) <= spec_phdr_memsz(elf, i)
        && spec_phdr_offset(elf, i) + spec_phdr_filesz(elf, i) <= elf.len()
        && spec_phdr_vaddr(elf, i) + spec_phdr_memsz(elf, i) <= u64::MAX as int
        && spec_phdr_paddr(elf, i) == spec_phdr_vaddr(elf, i)
        && ((spec_phdr_flags(elf, i) & PF_W) == 0u32 || (spec_phdr_flags(elf, i) & PF_X) == 0u32)
}

pub open spec fn spec_elf_static_pvh_loads_valid(elf: Seq<u8>) -> bool {
    (forall|i: int|
        0 <= i < spec_e_phnum(elf) && #[trigger] spec_phdr_type(elf, i) == PT_LOAD as int ==>
            spec_phdr_is_valid_static_pvh_load(elf, i))
        && (forall|a: int, b: int|
            0 <= a < b < spec_e_phnum(elf)
                && #[trigger] spec_phdr_type(elf, a) == PT_LOAD as int
                && #[trigger] spec_phdr_type(elf, b) == PT_LOAD as int ==> (
                spec_phdr_vaddr(elf, a) < spec_phdr_vaddr(elf, b)
                    && spec_phdr_vaddr(elf, a) + spec_phdr_memsz(elf, a) <= spec_phdr_vaddr(elf, b)
                    && (spec_phdr_memsz(elf, a) > 0 && spec_phdr_memsz(elf, b) > 0 ==>
                        spec_page_end(spec_phdr_vaddr(elf, a), spec_phdr_memsz(elf, a))
                            <= spec_page_start(spec_phdr_vaddr(elf, b)))
            ))
}

/// Complete static PVH ELF64 validity directly on `elf: Seq<u8>`.
pub open spec fn spec_elf64_static_pvh_valid(elf: Seq<u8>) -> bool {
    spec_elf64_exec_header_valid(elf)
        && spec_sections_static_clean(elf)
        && spec_phdrs_no_dynamic(elf)
        && spec_elf_static_pvh_loads_valid(elf)
}

// --- Direct File-Backed `PT_LOAD` Lookup on `elf: Seq<u8>` ---

pub open spec fn spec_phdr_file_backs_range(
    elf: Seq<u8>,
    idx: int,
    addr: int,
    len: int,
) -> bool {
    0 <= idx < spec_e_phnum(elf)
        && spec_phdr_type(elf, idx) == PT_LOAD as int
        && spec_phdr_paddr(elf, idx) == spec_phdr_vaddr(elf, idx)
        && spec_phdr_filesz(elf, idx) <= spec_phdr_memsz(elf, idx)
        && spec_phdr_offset(elf, idx) + spec_phdr_filesz(elf, idx) <= elf.len()
        && len > 0
        && spec_phdr_vaddr(elf, idx) <= addr
        && addr + len <= spec_phdr_vaddr(elf, idx) + spec_phdr_filesz(elf, idx)
}

pub open spec fn spec_phdr_file_backs_rx_range(
    elf: Seq<u8>,
    idx: int,
    addr: int,
    len: int,
) -> bool {
    spec_phdr_file_backs_range(elf, idx, addr, len)
        && (spec_phdr_flags(elf, idx) & (PF_R | PF_X)) == (PF_R | PF_X)
        && (spec_phdr_flags(elf, idx) & PF_W) == 0u32
}

/// True iff `[addr, addr + len)` is wholly backed by a `PF_R | PF_X` (`!PF_W`)
/// file-backed `PT_LOAD` segment in `elf`.
pub open spec fn spec_elf_file_backed_rx_range(elf: Seq<u8>, addr: int, len: int) -> bool {
    exists|idx: int| #[trigger] spec_phdr_file_backs_rx_range(elf, idx, addr, len)
}

/// Deterministic recursive search over PHDRs `0..ph_count` for the `PT_LOAD`
/// file-backing `[addr, addr + len)`. Under `spec_elf_static_pvh_loads_valid`,
/// at most one PHDR matches, so the returned file offset is unique.
pub open spec fn spec_find_file_backed_offset_rec(
    elf: Seq<u8>,
    ph_count: int,
    addr: int,
    len: int,
) -> Option<int>
    decreases ph_count,
{
    if ph_count <= 0 {
        None
    } else {
        let idx = ph_count - 1;
        if spec_phdr_file_backs_range(elf, idx, addr, len) {
            Some(spec_phdr_offset(elf, idx) + (addr - spec_phdr_vaddr(elf, idx)))
        } else {
            spec_find_file_backed_offset_rec(elf, idx, addr, len)
        }
    }
}

pub open spec fn spec_elf_table_page_file_off(elf: Seq<u8>, page_paddr: int) -> Option<int> {
    if page_paddr >= 0 && page_paddr % (PAGE_SIZE as int) == 0 {
        spec_find_file_backed_offset_rec(elf, spec_e_phnum(elf), page_paddr, PAGE_SIZE as int)
    } else {
        None
    }
}

pub open spec fn spec_elf_pte_at(elf: Seq<u8>, table_paddr: int, idx: int) -> Option<u64> {
    if 0 <= idx < PT_ENTRIES as int {
        match spec_elf_table_page_file_off(elf, table_paddr) {
            Some(foff) => Some(spec_u64_le_bits(elf, foff + idx * 8)),
            None => None,
        }
    } else {
        None
    }
}

// --- Direct Xen `XEN_ELFNOTE_PHYS32_ENTRY` (`PT_NOTE`) Specification on `elf: Seq<u8>` ---

pub open spec fn spec_align4(n: int) -> int {
    ((n + 3) / 4) * 4
}

pub open spec fn spec_is_xen_owner(elf: Seq<u8>, name_off: int, namesz: int) -> bool {
    namesz == 4
        && elf[name_off] == 0x58u8
        && elf[name_off + 1] == 0x65u8
        && elf[name_off + 2] == 0x6eu8
        && elf[name_off + 3] == 0u8
}

/// True iff a note name trims to `"Xen"` (starts with `b"Xen"` followed only by
/// zero bytes) while `namesz != 4` (e.g., `namesz == 3` `"Xen"` or `namesz == 5` `"Xen\0\0"`).
pub open spec fn spec_is_malformed_xen_owner(elf: Seq<u8>, name_off: int, namesz: int) -> bool {
    namesz != 4
        && namesz >= 3
        && elf[name_off] == 0x58u8
        && elf[name_off + 1] == 0x65u8
        && elf[name_off + 2] == 0x6eu8
        && (forall|k: int| 3 <= k < namesz ==> #[trigger] elf[name_off + k] == 0u8)
}

/// Parses a 4-byte-aligned ELF note stream `[pos, end)` directly from `elf`,
/// returning `Some(entries)` of all applicable Xen `PHYS32_ENTRY` values, or
/// `None` if any note is truncated, overflows, has a malformed `"Xen"` owner with
/// `namesz != 4` and `n_type == XEN_ELFNOTE_PHYS32_ENTRY`, or has a Xen
/// `PHYS32_ENTRY` note with `descsz != 4`.
pub open spec fn spec_parse_pt_note_stream(
    elf: Seq<u8>,
    pos: int,
    end: int,
) -> Option<Seq<u32>>
    decreases (if end >= pos { end - pos } else { 0 }),
{
    if pos == end {
        Some(Seq::empty())
    } else if pos < 0 || pos > end || end > elf.len() || pos + 12 > end {
        None
    } else {
        let namesz = spec_u32_le(elf, pos);
        let descsz = spec_u32_le(elf, pos + 4);
        let n_type = spec_u32_le(elf, pos + 8);
        let name_pad = spec_align4(namesz);
        let desc_pad = spec_align4(descsz);
        let next = pos + 12 + name_pad + desc_pad;
        if next > end {
            None
        } else {
            let is_xen = spec_is_xen_owner(elf, pos + 12, namesz)
                && n_type == XEN_ELFNOTE_PHYS32_ENTRY as int;
            let is_malformed_xen = spec_is_malformed_xen_owner(elf, pos + 12, namesz)
                && n_type == XEN_ELFNOTE_PHYS32_ENTRY as int;
            if is_malformed_xen || (is_xen && descsz != 4) {
                None
            } else {
                match spec_parse_pt_note_stream(elf, next, end) {
                    None => None,
                    Some(rest) => {
                        if is_xen {
                            let entry = spec_u32_le_bits(elf, pos + 12 + name_pad);
                            Some(seq![entry] + rest)
                        } else {
                            Some(rest)
                        }
                    },
                }
            }
        }
    }
}

/// Collects all applicable Xen `PHYS32_ENTRY` notes across PHDRs `0..ph_count`.
/// Returns `None` if any `PT_NOTE` has `p_align != 4`, unaligned `p_offset`,
/// `p_memsz != p_filesz`, out-of-bounds range, or a malformed note stream.
pub open spec fn spec_collect_xen_phys32_notes(
    elf: Seq<u8>,
    ph_count: int,
) -> Option<Seq<u32>>
    decreases ph_count,
{
    if ph_count <= 0 {
        Some(Seq::empty())
    } else {
        let idx = ph_count - 1;
        match spec_collect_xen_phys32_notes(elf, idx) {
            None => None,
            Some(prev) => {
                if spec_phdr_type(elf, idx) == PT_NOTE as int {
                    let off = spec_phdr_offset(elf, idx);
                    let fsz = spec_phdr_filesz(elf, idx);
                    let msz = spec_phdr_memsz(elf, idx);
                    let align = spec_phdr_align(elf, idx);
                    if align != 4 || off % 4 != 0 || msz != fsz || off + fsz > elf.len() {
                        None
                    } else {
                        match spec_parse_pt_note_stream(elf, off, off + fsz) {
                            None => None,
                            Some(cur) => Some(prev + cur),
                        }
                    }
                } else {
                    Some(prev)
                }
            },
        }
    }
}

/// True iff `elf` has well-formed `PT_NOTE` segments containing EXACTLY ONE
/// applicable Xen `XEN_ELFNOTE_PHYS32_ENTRY` note whose 32-bit descriptor is `entry`.
pub open spec fn spec_unique_xen_phys32_entry(elf: Seq<u8>, entry: u32) -> bool {
    spec_collect_xen_phys32_notes(elf, spec_e_phnum(elf)) == Some(seq![entry])
}

// --- x86-64 4-Level Architectural Page-Table Walk Directly on `elf: Seq<u8>` ---

pub open spec fn spec_is_canonical_vaddr(va: u64) -> bool {
    (va >> 47u64) == 0u64 || (va >> 47u64) == 0x1_ffffu64
}

pub open spec fn spec_va_pml4_idx(va: u64) -> int {
    ((va >> 39u64) & 0x1ffu64) as int
}

pub open spec fn spec_va_pdpt_idx(va: u64) -> int {
    ((va >> 30u64) & 0x1ffu64) as int
}

pub open spec fn spec_va_pd_idx(va: u64) -> int {
    ((va >> 21u64) & 0x1ffu64) as int
}

pub open spec fn spec_va_pt_idx(va: u64) -> int {
    ((va >> 12u64) & 0x1ffu64) as int
}

pub open spec fn spec_va_offset_4k(va: u64) -> int {
    (va & 0xfffu64) as int
}

pub open spec fn spec_va_offset_2m(va: u64) -> int {
    (va & 0x1f_ffffu64) as int
}

pub open spec fn spec_pte_present(e: u64) -> bool {
    (e & PTE_PRESENT) != 0u64
}

pub open spec fn spec_pte_rw(e: u64) -> bool {
    (e & PTE_WRITABLE) != 0u64
}

pub open spec fn spec_pte_user(e: u64) -> bool {
    (e & PTE_USER) != 0u64
}

pub open spec fn spec_pte_ps(e: u64) -> bool {
    (e & PTE_PS) != 0u64
}

pub open spec fn spec_pte_nx(e: u64) -> bool {
    (e & PTE_NX) != 0u64
}

pub open spec fn spec_pte_addr_4k(e: u64) -> u64 {
    e & PTE_ADDR_MASK_4K
}

pub open spec fn spec_pte_addr_2m(e: u64) -> u64 {
    e & PTE_ADDR_MASK_2M
}

pub open spec fn spec_valid_pml4e(e: u64) -> bool {
    !spec_pte_ps(e) && !spec_pte_user(e) && (e & PTE_RESERVED_HIGH_MASK) == 0u64
}

pub open spec fn spec_valid_pdpte_nonleaf(e: u64) -> bool {
    !spec_pte_ps(e) && !spec_pte_user(e) && (e & PTE_RESERVED_HIGH_MASK) == 0u64
}

pub open spec fn spec_valid_pde_nonleaf(e: u64) -> bool {
    !spec_pte_ps(e) && !spec_pte_user(e) && (e & PTE_RESERVED_HIGH_MASK) == 0u64
}

pub open spec fn spec_valid_pde_2m(e: u64) -> bool {
    spec_pte_ps(e)
        && !spec_pte_user(e)
        && (e & PTE_RESERVED_HIGH_MASK) == 0u64
        && (e & PDE_2M_RESERVED_LOW_MASK) == 0u64
}

pub open spec fn spec_valid_pte_4k(e: u64) -> bool {
    !spec_pte_user(e) && (e & PTE_RESERVED_HIGH_MASK) == 0u64
}

/// No visited page-table physical frame is reused at two different paging levels
/// (forbids self-referential / recursive PML4->PML4, PDPT->PML4/PDPT, PD->PML4/PDPT/PD
/// and cross-level frame aliasing).
spec fn spec_table_frames_no_cross_level_alias(
    frames: Seq<TableFrameRecord>,
    count: int,
) -> bool {
    forall|a: int, b: int|
        #![trigger frames[a], frames[b]]
        0 <= a < b < count && frames[a].paddr == frames[b].paddr
            ==> frames[a].level == frames[b].level
}

/// Physical byte-range disjointness between a mapped leaf and a 4 KiB page-table frame.
spec fn spec_leaf_disjoint_from_table_frame(leaf: PhysLeaf, frame_paddr: u64) -> bool {
    (leaf.pa_base as int) + (leaf.size as int) <= (frame_paddr as int)
        || (frame_paddr as int) + (PAGE_SIZE as int) <= (leaf.pa_base as int)
}

/// True iff `frames[0..count]` contains a recorded page-table frame at physical base `frame_paddr`.
spec fn spec_table_frames_contains_paddr(frames: Seq<TableFrameRecord>, count: int, frame_paddr: int) -> bool {
    exists|t: int| 0 <= t < count && (#[trigger] frames[t]).paddr as int == frame_paddr
}

/// True iff entry `i2` of the 4 KiB PD at `pd_paddr` points to a present non-leaf PT frame at `frame_paddr`.
pub open spec fn spec_pd_table_frame_at(elf: Seq<u8>, pd_paddr: int, i2: int, frame_paddr: int) -> bool {
    0 <= i2 < PT_ENTRIES as int && match spec_elf_pte_at(elf, pd_paddr, i2) {
        Some(e2) => spec_pte_present(e2) && !spec_pte_ps(e2) && spec_valid_pde_nonleaf(e2) && spec_pte_addr_4k(e2) as int == frame_paddr,
        None => false,
    }
}

/// True iff `frame_paddr` is a PD or PT frame reachable through entry `i3` of the PDPT at `pdpt_paddr`.
pub open spec fn spec_pdpt_table_frame_at(elf: Seq<u8>, pdpt_paddr: int, i3: int, frame_paddr: int) -> bool {
    0 <= i3 < PT_ENTRIES as int && match spec_elf_pte_at(elf, pdpt_paddr, i3) {
        Some(e3) => spec_pte_present(e3) && spec_valid_pdpte_nonleaf(e3) && (
            spec_pte_addr_4k(e3) as int == frame_paddr
            || (exists|i2: int| #[trigger] spec_pd_table_frame_at(elf, spec_pte_addr_4k(e3) as int, i2, frame_paddr))
        ),
        None => false,
    }
}

/// True iff `frame_paddr` is a PDPT, PD, or PT frame reachable through entry `i4` of the PML4 at `root_paddr`.
pub open spec fn spec_pml4_table_frame_at(elf: Seq<u8>, root_paddr: int, i4: int, frame_paddr: int) -> bool {
    0 <= i4 < PT_ENTRIES as int && match spec_elf_pte_at(elf, root_paddr, i4) {
        Some(e4) => spec_pte_present(e4) && spec_valid_pml4e(e4) && (
            spec_pte_addr_4k(e4) as int == frame_paddr
            || (exists|i3: int| #[trigger] spec_pdpt_table_frame_at(elf, spec_pte_addr_4k(e4) as int, i3, frame_paddr))
        ),
        None => false,
    }
}

/// True iff `frame_paddr` is any reachable 4 KiB paging-structure frame (`PML4`/`PDPT`/`PD`/`PT`) from `root_paddr`.
pub open spec fn spec_is_reachable_pt_frame(elf: Seq<u8>, root_paddr: int, frame_paddr: int) -> bool {
    frame_paddr == root_paddr || (exists|i4: int| #[trigger] spec_pml4_table_frame_at(elf, root_paddr, i4, frame_paddr))
}

/// True iff physical byte address `paddr` lies inside any reachable 4 KiB page-table frame from `root_paddr`.
pub open spec fn spec_paddr_in_pt_frame(elf: Seq<u8>, root_paddr: int, paddr: int) -> bool {
    exists|frame_paddr: int| #[trigger] spec_is_reachable_pt_frame(elf, root_paddr, frame_paddr)
        && frame_paddr <= paddr && paddr < frame_paddr + (PAGE_SIZE as int)
}

pub open spec fn spec_pt_walk_va(
    elf: Seq<u8>,
    pt_paddr: int,
    parent_rw: bool,
    parent_nx: bool,
    va: u64,
) -> SpecWalkOutcome {
    match spec_elf_pte_at(elf, pt_paddr, spec_va_pt_idx(va)) {
        None => SpecWalkOutcome::Fault,
        Some(e1) => {
            if !spec_pte_present(e1) {
                SpecWalkOutcome::Unmapped
            } else if !spec_valid_pte_4k(e1) {
                SpecWalkOutcome::Fault
            } else {
                SpecWalkOutcome::Mapped(SpecTranslation {
                    paddr: (spec_pte_addr_4k(e1) as int) + spec_va_offset_4k(va),
                    eff_rw: parent_rw && spec_pte_rw(e1),
                    eff_nx: parent_nx || spec_pte_nx(e1),
                    is_2m: false,
                })
            }
        },
    }
}

pub open spec fn spec_pd_walk_va(
    elf: Seq<u8>,
    pd_paddr: int,
    parent_rw: bool,
    parent_nx: bool,
    va: u64,
) -> SpecWalkOutcome {
    match spec_elf_pte_at(elf, pd_paddr, spec_va_pd_idx(va)) {
        None => SpecWalkOutcome::Fault,
        Some(e2) => {
            if !spec_pte_present(e2) {
                SpecWalkOutcome::Unmapped
            } else if spec_pte_ps(e2) {
                if !spec_valid_pde_2m(e2) {
                    SpecWalkOutcome::Fault
                } else {
                    SpecWalkOutcome::Mapped(SpecTranslation {
                        paddr: (spec_pte_addr_2m(e2) as int) + spec_va_offset_2m(va),
                        eff_rw: parent_rw && spec_pte_rw(e2),
                        eff_nx: parent_nx || spec_pte_nx(e2),
                        is_2m: true,
                    })
                }
            } else if !spec_valid_pde_nonleaf(e2) {
                SpecWalkOutcome::Fault
            } else {
                spec_pt_walk_va(
                    elf,
                    spec_pte_addr_4k(e2) as int,
                    parent_rw && spec_pte_rw(e2),
                    parent_nx || spec_pte_nx(e2),
                    va,
                )
            }
        },
    }
}

pub open spec fn spec_pdpt_walk_va(
    elf: Seq<u8>,
    pdpt_paddr: int,
    parent_rw: bool,
    parent_nx: bool,
    va: u64,
) -> SpecWalkOutcome {
    match spec_elf_pte_at(elf, pdpt_paddr, spec_va_pdpt_idx(va)) {
        None => SpecWalkOutcome::Fault,
        Some(e3) => {
            if !spec_pte_present(e3) {
                SpecWalkOutcome::Unmapped
            } else if !spec_valid_pdpte_nonleaf(e3) {
                SpecWalkOutcome::Fault
            } else {
                spec_pd_walk_va(
                    elf,
                    spec_pte_addr_4k(e3) as int,
                    parent_rw && spec_pte_rw(e3),
                    parent_nx || spec_pte_nx(e3),
                    va,
                )
            }
        },
    }
}

/// Complete architectural 4-level x86-64 page-table walk from `root_paddr`
/// directly over the raw ELF byte sequence `elf`.
pub open spec fn spec_x86_64_walk_va(
    elf: Seq<u8>,
    root_paddr: int,
    va: u64,
) -> SpecWalkOutcome {
    if !spec_is_canonical_vaddr(va) {
        SpecWalkOutcome::Unmapped
    } else {
        match spec_elf_pte_at(elf, root_paddr, spec_va_pml4_idx(va)) {
            None => SpecWalkOutcome::Fault,
            Some(e4) => {
                if !spec_pte_present(e4) {
                    SpecWalkOutcome::Unmapped
                } else if !spec_valid_pml4e(e4) {
                    SpecWalkOutcome::Fault
                } else {
                    spec_pdpt_walk_va(
                        elf,
                        spec_pte_addr_4k(e4) as int,
                        spec_pte_rw(e4),
                        spec_pte_nx(e4),
                        va,
                    )
                }
            },
        }
    }
}

/// Every required executable virtual byte of the fixed R5-HW profile:
/// boot trampoline page (`R5_BOOT_ENTRY..+4096`), `os_pure_kernel`, `os_blake3_auth`,
/// `os_nvme_queue_exec`, and `os_gpu_compositor_exec` (spanning all 15 RX pages).
pub open spec fn spec_is_r5_required_exec_va(va: u64) -> bool {
    (R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + PAGE_SIZE)
        || (R5_PURE_KERNEL_VADDR <= va && va < R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN)
        || (R5_BLAKE3_AUTH_VADDR <= va && va < R5_BLAKE3_AUTH_VADDR + R5_BLAKE3_AUTH_LEN)
        || (R5_NVME_VADDR <= va && va < R5_NVME_VADDR + R5_NVME_LEN)
        || (R5_GPU_VADDR <= va && va < R5_GPU_VADDR + R5_GPU_LEN)
}

// --- Parameterized `StaticPvhBootLayout` Formal Specifications ---

/// True iff `vaddr` is a canonical, non-null, 4 KiB-aligned page address whose
/// full 4 KiB page `[vaddr, vaddr + 4096)` lies within low identity-mapped RAM
/// `[PAGE_SIZE, STATIC_PVH_LOW_RAM_LIMIT)`.
pub open spec fn spec_is_valid_low_ram_page(vaddr: u64) -> bool {
    spec_is_canonical_vaddr(vaddr)
        && (vaddr & 0xfffu64) == 0u64
        && (vaddr as int) % (PAGE_SIZE as int) == 0
        && PAGE_SIZE <= vaddr
        && (vaddr as int) + (PAGE_SIZE as int) <= STATIC_PVH_LOW_RAM_LIMIT as int
}

/// True iff byte virtual address `va` lies inside half-open executable interval `iv`.
pub open spec fn spec_va_in_exec_interval(iv: ExecInterval, va: u64) -> bool {
    iv.start_vaddr <= va && va < iv.end_vaddr
}

/// True iff byte virtual address `va` lies inside at least one active executable
/// interval of `layout`.
pub open spec fn spec_va_in_layout_exec(layout: StaticPvhBootLayout, va: u64) -> bool {
    exists|i: int|
        0 <= i < layout.active_exec_count
            && #[trigger] spec_va_in_exec_interval(layout.exec_intervals@[i], va)
}

/// True iff byte virtual address `va` lies within the 4 KiB page span covering `iv`.
pub open spec fn spec_va_in_exec_interval_pages(iv: ExecInterval, va: u64) -> bool {
    spec_page_start(iv.start_vaddr as int) <= va as int
        && (va as int)
            < spec_page_end(
                iv.start_vaddr as int,
                (iv.end_vaddr as int) - (iv.start_vaddr as int),
            )
}

/// True iff byte virtual address `va` lies within the 4 KiB page span covering
/// at least one active executable interval of `layout`.
pub open spec fn spec_va_in_layout_exec_pages(layout: StaticPvhBootLayout, va: u64) -> bool {
    exists|i: int|
        0 <= i < layout.active_exec_count
            && #[trigger] spec_va_in_exec_interval_pages(layout.exec_intervals@[i], va)
}

/// True iff half-open interval `iv` is strictly disjoint from the 4 KiB page
/// `[page_vaddr, page_vaddr + 4096)`.
pub open spec fn spec_interval_disjoint_from_page(iv: ExecInterval, page_vaddr: u64) -> bool {
    (iv.end_vaddr as int) <= (page_vaddr as int)
        || (page_vaddr as int) + (PAGE_SIZE as int) <= (iv.start_vaddr as int)
}

/// Complete formal validity predicate for a [`StaticPvhBootLayout`] descriptor:
/// 1. `1 <= active_exec_count <= MAX_STATIC_PVH_EXEC_INTERVALS` (8),
/// 2. `pml4_vaddr` and `guard_vaddr` are distinct canonical non-null 4 KiB-aligned
///    pages within `[PAGE_SIZE, STATIC_PVH_LOW_RAM_LIMIT)`,
/// 3. Every active interval is non-empty, non-wrapping within
///    `[PAGE_SIZE, STATIC_PVH_LOW_RAM_LIMIT]`, strictly ordered and pairwise
///    disjoint, and strictly disjoint from `[guard_vaddr, guard_vaddr + 4096)`,
/// 4. `entry_vaddr` lies inside one of the active executable intervals.
pub open spec fn spec_valid_static_pvh_boot_layout(layout: StaticPvhBootLayout) -> bool {
    1 <= layout.active_exec_count
        && layout.active_exec_count <= MAX_STATIC_PVH_EXEC_INTERVALS
        && spec_is_valid_low_ram_page(layout.pml4_vaddr)
        && spec_is_valid_low_ram_page(layout.guard_vaddr)
        && layout.pml4_vaddr != layout.guard_vaddr
        && (forall|i: int|
            0 <= i < layout.active_exec_count ==> {
                let iv = #[trigger] layout.exec_intervals@[i];
                PAGE_SIZE <= iv.start_vaddr
                    && iv.start_vaddr < iv.end_vaddr
                    && iv.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT
                    && spec_interval_disjoint_from_page(iv, layout.guard_vaddr)
            })
        && (forall|a: int, b: int|
            0 <= a < b < layout.active_exec_count ==>
                (#[trigger] layout.exec_intervals@[a]).end_vaddr
                    <= (#[trigger] layout.exec_intervals@[b]).start_vaddr)
        && spec_va_in_layout_exec(layout, layout.entry_vaddr)
}

/// True iff every active executable interval of `layout` is wholly backed by a
/// file-backed `PF_R | PF_X` (`!PF_W`), `p_paddr == p_vaddr` `PT_LOAD` in `elf`.
pub open spec fn spec_layout_exec_file_backed_rx(
    elf: Seq<u8>,
    layout: StaticPvhBootLayout,
) -> bool {
    forall|i: int|
        0 <= i < layout.active_exec_count ==> {
            let iv = #[trigger] layout.exec_intervals@[i];
            spec_elf_file_backed_rx_range(
                elf,
                iv.start_vaddr as int,
                (iv.end_vaddr as int) - (iv.start_vaddr as int),
            )
        }
}

pub open spec fn spec_pml4_va_prefix(i4: int) -> u64 {
    if i4 < 256 {
        (i4 as u64) << 39u64
    } else {
        0xffff_0000_0000_0000u64 | ((i4 as u64) << 39u64)
    }
}

pub open spec fn spec_canonical_va_2m(i4: int, i3: int, i2: int) -> u64 {
    spec_pml4_va_prefix(i4) | ((i3 as u64) << 30u64) | ((i2 as u64) << 21u64)
}

pub open spec fn spec_canonical_va_4k(i4: int, i3: int, i2: int, i1: int) -> u64 {
    spec_canonical_va_2m(i4, i3, i2) | ((i1 as u64) << 12u64)
}

spec fn spec_leaf_valid(leaf: PhysLeaf) -> bool {
    (leaf.size == PAGE_SIZE || leaf.size == PAGE_SIZE_2M)
        && (leaf.va_base as int) % (leaf.size as int) == 0
        && (leaf.va_base as int) + (leaf.size as int) <= (u64::MAX as int) + 1
        && (leaf.pa_base as int) + (leaf.size as int) <= u64::MAX as int
        && !(leaf.eff_rw && !leaf.eff_nx)
}

spec fn spec_leaf_covers_translation(leaf: PhysLeaf, va: u64, tr: SpecTranslation) -> bool {
    leaf.eff_rw == tr.eff_rw
        && leaf.eff_nx == tr.eff_nx
        && (leaf.size == PAGE_SIZE_2M) == tr.is_2m
        && leaf.va_base <= va
        && (va as int) < (leaf.va_base as int) + (leaf.size as int)
        && (leaf.pa_base as int) <= tr.paddr
        && tr.paddr < (leaf.pa_base as int) + (leaf.size as int)
}

spec fn spec_leaves_cover_translation(
    leaves: Seq<PhysLeaf>,
    count: int,
    va: u64,
    tr: SpecTranslation,
) -> bool {
    exists|k: int|
        0 <= k < count && #[trigger] spec_leaf_covers_translation(leaves[k], va, tr)
}

spec fn spec_outcome_safe_and_covered(
    outcome: SpecWalkOutcome,
    va: u64,
    leaves: Seq<PhysLeaf>,
    count: int,
) -> bool {
    match outcome {
        SpecWalkOutcome::Unmapped => true,
        SpecWalkOutcome::Mapped(tr) => spec_leaves_cover_translation(leaves, count, va, tr),
        SpecWalkOutcome::Fault => false,
    }
}

spec fn spec_phys_ranges_disjoint(a: PhysLeaf, b: PhysLeaf) -> bool {
    (a.pa_base as int) + (a.size as int) <= (b.pa_base as int)
        || (b.pa_base as int) + (b.size as int) <= (a.pa_base as int)
}

pub open spec fn spec_phdr_matches_pt_load(
    elf: Seq<u8>,
    ph_idx: int,
    seg: PtLoadEntry,
) -> bool {
    0 <= ph_idx < spec_e_phnum(elf)
        && spec_phdr_type(elf, ph_idx) == PT_LOAD as int
        && seg.p_flags == spec_phdr_flags(elf, ph_idx)
        && seg.p_offset as int == spec_phdr_offset(elf, ph_idx)
        && seg.p_vaddr as int == spec_phdr_vaddr(elf, ph_idx)
        && seg.p_paddr as int == spec_phdr_paddr(elf, ph_idx)
        && seg.p_filesz as int == spec_phdr_filesz(elf, ph_idx)
        && seg.p_memsz as int == spec_phdr_memsz(elf, ph_idx)
}

pub open spec fn spec_seg_has_matching_phdr(elf: Seq<u8>, seg: PtLoadEntry) -> bool {
    exists|j: int| #[trigger] spec_phdr_matches_pt_load(elf, j, seg)
}

pub open spec fn spec_pt_loads_bind_elf(
    elf: Seq<u8>,
    segs: Seq<PtLoadEntry>,
) -> bool {
    spec_elf64_exec_header_valid(elf)
        && elf.len() <= u64::MAX as int
        && spec_pt_load_geometry_valid(segs, elf.len() as u64)
        && spec_pvh_physical_valid(segs)
        && spec_elf_static_pvh_loads_valid(elf)
        && (forall|k: int|
            0 <= k < segs.len() ==> #[trigger] spec_seg_has_matching_phdr(elf, segs[k]))
}

// ============================================================================
// Bitvector & Structural Proof Lemmas
// ============================================================================

pub proof fn lemma_va_indices_bounds(va: u64)
    ensures
        0 <= spec_va_pml4_idx(va) < 512,
        0 <= spec_va_pdpt_idx(va) < 512,
        0 <= spec_va_pd_idx(va) < 512,
        0 <= spec_va_pt_idx(va) < 512,
        0 <= spec_va_offset_4k(va) < 4096,
        0 <= spec_va_offset_2m(va) < 2_097_152,
{
    assert(((va >> 39u64) & 0x1ffu64) < 512u64) by (bit_vector);
    assert(((va >> 30u64) & 0x1ffu64) < 512u64) by (bit_vector);
    assert(((va >> 21u64) & 0x1ffu64) < 512u64) by (bit_vector);
    assert(((va >> 12u64) & 0x1ffu64) < 512u64) by (bit_vector);
    assert((va & 0xfffu64) < 4096u64) by (bit_vector);
    assert((va & 0x1f_ffffu64) < 2_097_152u64) by (bit_vector);
}

pub proof fn lemma_pte_addr_4k_bounds(e: u64)
    ensures
        (spec_pte_addr_4k(e) as int) % 4096 == 0,
        (spec_pte_addr_4k(e) as int) + 4096 <= u64::MAX as int,
{
    assert(((e & 0x0000_ffff_ffff_f000u64) % 4096u64) == 0u64) by (bit_vector);
    assert((e & 0x0000_ffff_ffff_f000u64) <= 0x0000_ffff_ffff_f000u64) by (bit_vector);
}

pub proof fn lemma_pte_addr_2m_bounds(e: u64)
    ensures
        (spec_pte_addr_2m(e) as int) % 2_097_152 == 0,
        (spec_pte_addr_2m(e) as int) + 2_097_152 <= u64::MAX as int,
{
    assert(((e & 0x0000_ffff_ffe0_0000u64) % 2_097_152u64) == 0u64) by (bit_vector);
    assert((e & 0x0000_ffff_ffe0_0000u64) <= 0x0000_ffff_ffe0_0000u64) by (bit_vector);
}

pub proof fn lemma_same_4k_page_indices(page_va: u64, va: u64)
    requires
        spec_is_canonical_vaddr(page_va),
        (page_va & 0xfffu64) == 0u64,
        page_va <= va,
        (va as int) < (page_va as int) + 4096,
    ensures
        spec_is_canonical_vaddr(va),
        spec_va_pml4_idx(va) == spec_va_pml4_idx(page_va),
        spec_va_pdpt_idx(va) == spec_va_pdpt_idx(page_va),
        spec_va_pd_idx(va) == spec_va_pd_idx(page_va),
        spec_va_pt_idx(va) == spec_va_pt_idx(page_va),
        spec_va_offset_4k(va) == (va as int) - (page_va as int),
        spec_va_offset_2m(va) == spec_va_offset_2m(page_va) + ((va as int) - (page_va as int)),
{
    let delta: u64 = (va - page_va) as u64;
    assert(delta < 4096u64);
    assert(va == page_va + delta);
    assert(
        (((page_va >> 47u64) == 0u64 || (page_va >> 47u64) == 0x1_ffffu64)
            && (page_va & 0xfffu64) == 0u64
            && delta < 4096u64)
            ==> (
                (((add(page_va, delta)) >> 47u64) == (page_va >> 47u64))
                && (((add(page_va, delta)) >> 39u64) & 0x1ffu64) == ((page_va >> 39u64) & 0x1ffu64)
                && (((add(page_va, delta)) >> 30u64) & 0x1ffu64) == ((page_va >> 30u64) & 0x1ffu64)
                && (((add(page_va, delta)) >> 21u64) & 0x1ffu64) == ((page_va >> 21u64) & 0x1ffu64)
                && (((add(page_va, delta)) >> 12u64) & 0x1ffu64) == ((page_va >> 12u64) & 0x1ffu64)
                && ((add(page_va, delta)) & 0xfffu64) == delta
                && ((page_va & 0x1f_ffffu64) <= 0x1f_f000u64)
                && ((add(page_va, delta)) & 0x1f_ffffu64) == add(page_va & 0x1f_ffffu64, delta)
            )
    ) by (bit_vector);
    assert((page_va & 0x1f_ffffu64) as int + (delta as int) <= 0x1f_ffff);
}

pub proof fn lemma_r5_rx_page_aligned_canonical(page_va: u64)
    requires
        page_va == R5_GUARD_VADDR
            || (R5_BOOT_ENTRY <= page_va
                && page_va < R5_BOOT_ENTRY + R5_RX_PAGE_COUNT * PAGE_SIZE
                && (page_va as int) % 4096 == 0),
    ensures
        spec_is_canonical_vaddr(page_va),
        (page_va & 0xfffu64) == 0u64,
{
    assert(
        (page_va <= 0x0040_0000u64 && (page_va % 4096u64) == 0u64)
            ==> ((page_va >> 47u64) == 0u64 && (page_va & 0xfffu64) == 0u64)
    ) by (bit_vector);
}

pub proof fn lemma_va_from_indices_2m(i4: u64, i3: u64, i2: u64, va: u64)
    requires
        i4 < 512u64,
        i3 < 512u64,
        i2 < 512u64,
    ensures
        (spec_canonical_va_2m(i4 as int, i3 as int, i2 as int) as int) % (PAGE_SIZE_2M as int) == 0,
        (spec_canonical_va_2m(i4 as int, i3 as int, i2 as int) as int) + (PAGE_SIZE_2M as int)
            <= (u64::MAX as int) + 1,
        (spec_is_canonical_vaddr(va)
            && spec_va_pml4_idx(va) == i4 as int
            && spec_va_pdpt_idx(va) == i3 as int
            && spec_va_pd_idx(va) == i2 as int) ==> (
            spec_canonical_va_2m(i4 as int, i3 as int, i2 as int) <= va
                && (va as int)
                    < (spec_canonical_va_2m(i4 as int, i3 as int, i2 as int) as int)
                        + (PAGE_SIZE_2M as int)
        ),
{
    let base: u64 = spec_canonical_va_2m(i4 as int, i3 as int, i2 as int);
    if i4 < 256u64 {
        assert(base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64)));
        assert(
            (i4 < 256u64 && i3 < 512u64 && i2 < 512u64
                && base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64)))
                ==> ((base % 2_097_152u64) == 0u64 && base <= 0xffff_ffff_ffe0_0000u64)
        ) by (bit_vector);
        assert(
            (i4 < 256u64 && i3 < 512u64 && i2 < 512u64
                && base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64))
                && ((va >> 47u64) == 0u64 || (va >> 47u64) == 0x1_ffffu64)
                && ((va >> 39u64) & 0x1ffu64) == i4
                && ((va >> 30u64) & 0x1ffu64) == i3
                && ((va >> 21u64) & 0x1ffu64) == i2)
                ==> (base <= va && sub(va, base) < 2_097_152u64)
        ) by (bit_vector);
    } else {
        assert(base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64)));
        assert(
            (256u64 <= i4 && i4 < 512u64 && i3 < 512u64 && i2 < 512u64
                && base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64)))
                ==> ((base % 2_097_152u64) == 0u64 && base <= 0xffff_ffff_ffe0_0000u64)
        ) by (bit_vector);
        assert(
            (256u64 <= i4 && i4 < 512u64 && i3 < 512u64 && i2 < 512u64
                && base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64))
                && ((va >> 47u64) == 0u64 || (va >> 47u64) == 0x1_ffffu64)
                && ((va >> 39u64) & 0x1ffu64) == i4
                && ((va >> 30u64) & 0x1ffu64) == i3
                && ((va >> 21u64) & 0x1ffu64) == i2)
                ==> (base <= va && sub(va, base) < 2_097_152u64)
        ) by (bit_vector);
    }
}

pub proof fn lemma_va_from_indices_4k(i4: u64, i3: u64, i2: u64, i1: u64, va: u64)
    requires
        i4 < 512u64,
        i3 < 512u64,
        i2 < 512u64,
        i1 < 512u64,
    ensures
        (spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int) as int) % (PAGE_SIZE as int) == 0,
        (spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int) as int) + (PAGE_SIZE as int)
            <= (u64::MAX as int) + 1,
        (spec_is_canonical_vaddr(va)
            && spec_va_pml4_idx(va) == i4 as int
            && spec_va_pdpt_idx(va) == i3 as int
            && spec_va_pd_idx(va) == i2 as int
            && spec_va_pt_idx(va) == i1 as int) ==> (
            spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int) <= va
                && (va as int)
                    < (spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int) as int)
                        + (PAGE_SIZE as int)
        ),
{
    let base: u64 = spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int);
    if i4 < 256u64 {
        assert(base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64) | (i1 << 12u64)));
        assert(
            (i4 < 256u64 && i3 < 512u64 && i2 < 512u64 && i1 < 512u64
                && base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64) | (i1 << 12u64)))
                ==> ((base % 4096u64) == 0u64 && base <= 0xffff_ffff_ffff_f000u64)
        ) by (bit_vector);
        assert(
            (i4 < 256u64 && i3 < 512u64 && i2 < 512u64 && i1 < 512u64
                && base == ((i4 << 39u64) | (i3 << 30u64) | (i2 << 21u64) | (i1 << 12u64))
                && ((va >> 47u64) == 0u64 || (va >> 47u64) == 0x1_ffffu64)
                && ((va >> 39u64) & 0x1ffu64) == i4
                && ((va >> 30u64) & 0x1ffu64) == i3
                && ((va >> 21u64) & 0x1ffu64) == i2
                && ((va >> 12u64) & 0x1ffu64) == i1)
                ==> (base <= va && sub(va, base) < 4096u64)
        ) by (bit_vector);
    } else {
        assert(
            base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64)
                | (i1 << 12u64))
        );
        assert(
            (256u64 <= i4 && i4 < 512u64 && i3 < 512u64 && i2 < 512u64 && i1 < 512u64
                && base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64)
                    | (i1 << 12u64)))
                ==> ((base % 4096u64) == 0u64 && base <= 0xffff_ffff_ffff_f000u64)
        ) by (bit_vector);
        assert(
            (256u64 <= i4 && i4 < 512u64 && i3 < 512u64 && i2 < 512u64 && i1 < 512u64
                && base == ((0xffff_0000_0000_0000u64 | (i4 << 39u64)) | (i3 << 30u64) | (i2 << 21u64)
                    | (i1 << 12u64))
                && ((va >> 47u64) == 0u64 || (va >> 47u64) == 0x1_ffffu64)
                && ((va >> 39u64) & 0x1ffu64) == i4
                && ((va >> 30u64) & 0x1ffu64) == i3
                && ((va >> 21u64) & 0x1ffu64) == i2
                && ((va >> 12u64) & 0x1ffu64) == i1)
                ==> (base <= va && sub(va, base) < 4096u64)
        ) by (bit_vector);
    }
}

proof fn lemma_outcome_covered_monotone(
    outcome: SpecWalkOutcome,
    va: u64,
    old_leaves: Seq<PhysLeaf>,
    old_count: int,
    new_leaves: Seq<PhysLeaf>,
    new_count: int,
)
    requires
        0 <= old_count <= new_count <= new_leaves.len(),
        old_count <= old_leaves.len(),
        forall|k: int| 0 <= k < old_count ==> new_leaves[k] == old_leaves[k],
        spec_outcome_safe_and_covered(outcome, va, old_leaves, old_count),
    ensures
        spec_outcome_safe_and_covered(outcome, va, new_leaves, new_count),
{
    match outcome {
        SpecWalkOutcome::Unmapped => {},
        SpecWalkOutcome::Fault => {},
        SpecWalkOutcome::Mapped(tr) => {
            let k = choose|k: int|
                0 <= k < old_count && #[trigger] spec_leaf_covers_translation(old_leaves[k], va, tr);
            assert(new_leaves[k] == old_leaves[k]);
            assert(spec_leaf_covers_translation(new_leaves[k], va, tr));
        },
    }
}

proof fn lemma_elf_static_pvh_loads_from_bound(
    elf: Seq<u8>,
    segs: Seq<PtLoadEntry>,
    ph_idxs: Seq<int>,
)
    requires
        spec_elf64_exec_header_valid(elf),
        elf.len() <= u64::MAX as int,
        segs.len() == ph_idxs.len(),
        spec_pt_load_geometry_valid(segs, elf.len() as u64),
        spec_pvh_physical_valid(segs),
        forall|k: int|
            0 <= k < segs.len() ==>
                spec_phdr_matches_pt_load(elf, #[trigger] ph_idxs[k], segs[k]),
        forall|a: int, b: int|
            0 <= a < b < ph_idxs.len() ==> ph_idxs[a] < ph_idxs[b],
        forall|j: int|
            0 <= j < spec_e_phnum(elf) && #[trigger] spec_phdr_type(elf, j) == PT_LOAD as int ==>
                exists|k: int| 0 <= k < ph_idxs.len() && ph_idxs[k] == j,
    ensures
        spec_elf_static_pvh_loads_valid(elf),
        spec_pt_loads_bind_elf(elf, segs),
{
    assert forall|i: int|
        0 <= i < spec_e_phnum(elf) && #[trigger] spec_phdr_type(elf, i) == PT_LOAD as int
    implies spec_phdr_is_valid_static_pvh_load(elf, i) by {
        let k = choose|k: int| 0 <= k < ph_idxs.len() && ph_idxs[k] == i;
        assert(spec_phdr_matches_pt_load(elf, ph_idxs[k], segs[k]));
        assert(segs[k].p_filesz <= segs[k].p_memsz);
        assert(segs[k].p_paddr == segs[k].p_vaddr);
    };

    assert forall|a: int, b: int|
        0 <= a < b < spec_e_phnum(elf)
            && #[trigger] spec_phdr_type(elf, a) == PT_LOAD as int
            && #[trigger] spec_phdr_type(elf, b) == PT_LOAD as int
    implies (
        spec_phdr_vaddr(elf, a) < spec_phdr_vaddr(elf, b)
            && spec_phdr_vaddr(elf, a) + spec_phdr_memsz(elf, a) <= spec_phdr_vaddr(elf, b)
            && (spec_phdr_memsz(elf, a) > 0 && spec_phdr_memsz(elf, b) > 0 ==>
                spec_page_end(spec_phdr_vaddr(elf, a), spec_phdr_memsz(elf, a))
                    <= spec_page_start(spec_phdr_vaddr(elf, b)))
    ) by {
        let ka = choose|k: int| 0 <= k < ph_idxs.len() && ph_idxs[k] == a;
        let kb = choose|k: int| 0 <= k < ph_idxs.len() && ph_idxs[k] == b;
        assert(spec_phdr_matches_pt_load(elf, ph_idxs[ka], segs[ka]));
        assert(spec_phdr_matches_pt_load(elf, ph_idxs[kb], segs[kb]));
        if ka >= kb {
            if ka > kb {
                assert(ph_idxs[kb] < ph_idxs[ka]);
            }
        }
        assert(ka < kb);
        assert((segs[ka].p_vaddr as int) < (segs[kb].p_vaddr as int));
        if segs[ka].p_memsz > 0 && segs[kb].p_memsz > 0 {
            assert(spec_page_end(segs[ka].p_vaddr as int, segs[ka].p_memsz as int)
                <= spec_page_start(segs[kb].p_vaddr as int));
        }
    };

    assert(spec_elf_static_pvh_loads_valid(elf));

    assert forall|k: int|
        0 <= k < segs.len()
    implies #[trigger] spec_seg_has_matching_phdr(elf, segs[k]) by {
        assert(spec_phdr_matches_pt_load(elf, ph_idxs[k], segs[k]));
    };
}

proof fn lemma_unique_pt_load_file_backing_rec(
    elf: Seq<u8>,
    ph_count: int,
    target_ph: int,
    seg: PtLoadEntry,
    addr: int,
    len: int,
)
    requires
        spec_elf64_exec_header_valid(elf),
        spec_elf_static_pvh_loads_valid(elf),
        spec_phdr_matches_pt_load(elf, target_ph, seg),
        target_ph < ph_count <= spec_e_phnum(elf),
        len > 0,
        (seg.p_vaddr as int) <= addr,
        addr + len <= (seg.p_vaddr as int) + (seg.p_filesz as int),
    ensures
        spec_find_file_backed_offset_rec(elf, ph_count, addr, len)
            == Some((seg.p_offset as int) + (addr - (seg.p_vaddr as int))),
    decreases ph_count,
{
    let idx = ph_count - 1;
    if idx == target_ph {
        assert(spec_phdr_file_backs_range(elf, idx, addr, len));
    } else {
        assert(target_ph < idx);
        if spec_phdr_file_backs_range(elf, idx, addr, len) {
            assert(spec_phdr_type(elf, idx) == PT_LOAD as int);
            assert(spec_phdr_type(elf, target_ph) == PT_LOAD as int);
            assert(spec_phdr_vaddr(elf, target_ph) + spec_phdr_memsz(elf, target_ph)
                <= spec_phdr_vaddr(elf, idx));
            assert(false);
        }
        lemma_unique_pt_load_file_backing_rec(elf, idx, target_ph, seg, addr, len);
    }
}

/// Crown-jewel global zero-alias & direct W^X theorem directly over `elf: Seq<u8>`:
/// from completeness of the 4-level walk over `leaves[..count]` and pairwise
/// physical range disjointness between every executable leaf and every writable leaf,
/// NO pair of virtual addresses `(va_exec, va_write)` in the entire 64-bit address
/// space can map an executable view and a writable view to the same physical byte.
proof fn lemma_global_wx_and_zero_writable_alias(
    elf: Seq<u8>,
    root_paddr: int,
    leaves: Seq<PhysLeaf>,
    count: int,
)
    requires
        0 <= count <= leaves.len(),
        forall|k: int| 0 <= k < count ==> #[trigger] spec_leaf_valid(leaves[k]),
        forall|va: u64|
            spec_outcome_safe_and_covered(
                #[trigger] spec_x86_64_walk_va(elf, root_paddr, va),
                va,
                leaves,
                count,
            ),
        forall|a: int, b: int|
            0 <= a < count && 0 <= b < count
                && !leaves[a].eff_nx
                && leaves[b].eff_rw
                ==> #[trigger] spec_phys_ranges_disjoint(leaves[a], leaves[b]),
    ensures
        forall|va: u64|
            #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) != SpecWalkOutcome::Fault,
        forall|va: u64|
            match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
                SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx),
                _ => true,
            },
        forall|va_exec: u64, va_write: u64|
            match (
                #[trigger] spec_x86_64_walk_va(elf, root_paddr, va_exec),
                #[trigger] spec_x86_64_walk_va(elf, root_paddr, va_write),
            ) {
                (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) =>
                    (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr,
                _ => true,
            },
{
    assert forall|va: u64|
        #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) != SpecWalkOutcome::Fault
    by {
        assert(spec_outcome_safe_and_covered(
            spec_x86_64_walk_va(elf, root_paddr, va),
            va,
            leaves,
            count,
        ));
    };

    assert forall|va: u64|
        match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
            SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx),
            _ => true,
        }
    by {
        let out = spec_x86_64_walk_va(elf, root_paddr, va);
        assert(spec_outcome_safe_and_covered(out, va, leaves, count));
        match out {
            SpecWalkOutcome::Mapped(tr) => {
                let k = choose|k: int|
                    0 <= k < count && #[trigger] spec_leaf_covers_translation(leaves[k], va, tr);
                assert(spec_leaf_valid(leaves[k]));
            },
            _ => {},
        }
    };

    assert forall|va_exec: u64, va_write: u64|
        match (
            #[trigger] spec_x86_64_walk_va(elf, root_paddr, va_exec),
            #[trigger] spec_x86_64_walk_va(elf, root_paddr, va_write),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) =>
                (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr,
            _ => true,
        }
    by {
        let out_e = spec_x86_64_walk_va(elf, root_paddr, va_exec);
        let out_w = spec_x86_64_walk_va(elf, root_paddr, va_write);
        assert(spec_outcome_safe_and_covered(out_e, va_exec, leaves, count));
        assert(spec_outcome_safe_and_covered(out_w, va_write, leaves, count));
        match (out_e, out_w) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw {
                    let a = choose|k: int|
                        0 <= k < count
                            && #[trigger] spec_leaf_covers_translation(leaves[k], va_exec, t_exec);
                    let b = choose|k: int|
                        0 <= k < count
                            && #[trigger] spec_leaf_covers_translation(leaves[k], va_write, t_write);
                    assert(!leaves[a].eff_nx && leaves[b].eff_rw);
                    assert(spec_phys_ranges_disjoint(leaves[a], leaves[b]));
                }
            },
            _ => {},
        }
    };
}

/// Monotonicity of recorded page-table frames across table-frame slice extensions.
proof fn lemma_table_frames_contains_monotone(
    old_frames: Seq<TableFrameRecord>, old_count: int, new_frames: Seq<TableFrameRecord>, new_count: int, frame_paddr: int,
)
    requires
        0 <= old_count <= new_count <= new_frames.len(), old_count <= old_frames.len(),
        forall|k: int| 0 <= k < old_count ==> new_frames[k] == old_frames[k],
        spec_table_frames_contains_paddr(old_frames, old_count, frame_paddr),
    ensures spec_table_frames_contains_paddr(new_frames, new_count, frame_paddr),
{
    let t = choose|t: int| 0 <= t < old_count && (#[trigger] old_frames[t]).paddr as int == frame_paddr;
    assert(0 <= t < new_count && new_frames[t] == old_frames[t]);
}

/// Global read-only page-table (`RO-PT`) theorem directly over `elf: Seq<u8>`:
/// every mapped VA whose translation lands in any reachable 4 KiB PT frame has `eff_rw == false`.
proof fn lemma_global_ro_page_table_frames(
    elf: Seq<u8>, root_paddr: int, leaves: Seq<PhysLeaf>, leaf_count: int,
    table_frames: Seq<TableFrameRecord>, frame_count: int,
)
    requires
        0 <= leaf_count <= leaves.len(), 0 <= frame_count <= table_frames.len(),
        forall|k: int| 0 <= k < leaf_count ==> #[trigger] spec_leaf_valid(leaves[k]),
        forall|va: u64| spec_outcome_safe_and_covered(#[trigger] spec_x86_64_walk_va(elf, root_paddr, va), va, leaves, leaf_count),
        forall|fp: int| #[trigger] spec_is_reachable_pt_frame(elf, root_paddr, fp) ==> spec_table_frames_contains_paddr(table_frames, frame_count, fp),
        forall|l: int, t: int| 0 <= l < leaf_count && 0 <= t < frame_count && leaves[l].eff_rw ==> #[trigger] spec_leaf_disjoint_from_table_frame(leaves[l], table_frames[t].paddr),
    ensures
        forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
            SpecWalkOutcome::Mapped(tr) => spec_paddr_in_pt_frame(elf, root_paddr, tr.paddr) ==> !tr.eff_rw,
            _ => true,
        },
{
    assert forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
        SpecWalkOutcome::Mapped(tr) => spec_paddr_in_pt_frame(elf, root_paddr, tr.paddr) ==> !tr.eff_rw,
        _ => true,
    } by {
        let out = spec_x86_64_walk_va(elf, root_paddr, va);
        assert(spec_outcome_safe_and_covered(out, va, leaves, leaf_count));
        if let SpecWalkOutcome::Mapped(tr) = out {
            if spec_paddr_in_pt_frame(elf, root_paddr, tr.paddr) && tr.eff_rw {
                let fp = choose|fp: int| #[trigger] spec_is_reachable_pt_frame(elf, root_paddr, fp) && fp <= tr.paddr && tr.paddr < fp + (PAGE_SIZE as int);
                let t = choose|t: int| 0 <= t < frame_count && (#[trigger] table_frames[t]).paddr as int == fp;
                let l = choose|l: int| 0 <= l < leaf_count && #[trigger] spec_leaf_covers_translation(leaves[l], va, tr);
                assert(leaves[l].eff_rw && spec_leaf_disjoint_from_table_frame(leaves[l], table_frames[t].paddr));
            }
        }
    };
}

/// Exact executable page closure theorem directly over `elf: Seq<u8>`:
/// every mapped executable translation (`P = 1 && !eff_nx`) anywhere in the
/// entire 64-bit virtual address space MUST be a 4 KiB identity-mapped R+X page
/// covered by an active executable interval in `layout` (eliminating stray
/// read-only executable leaves outside `layout` / `PF_X` segments).
proof fn lemma_exact_exec_page_closure(
    elf: Seq<u8>,
    root_paddr: int,
    layout: StaticPvhBootLayout,
    leaves: Seq<PhysLeaf>,
    count: int,
)
    requires
        0 <= count <= leaves.len(),
        forall|va: u64|
            spec_outcome_safe_and_covered(
                #[trigger] spec_x86_64_walk_va(elf, root_paddr, va),
                va,
                leaves,
                count,
            ),
        forall|k: int|
            0 <= k < count && !(#[trigger] leaves[k]).eff_nx ==> (
                leaves[k].size == PAGE_SIZE
                && (forall|va: u64|
                    leaves[k].va_base <= va
                        && (va as int) < (leaves[k].va_base as int) + (PAGE_SIZE as int) ==>
                        #[trigger] spec_va_in_layout_exec_pages(layout, va))
            ),
        forall|va: u64|
            spec_va_in_layout_exec_pages(layout, va) ==>
                match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
                    SpecWalkOutcome::Mapped(tr) =>
                        tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                    _ => false,
                },
    ensures
        forall|va: u64|
            match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
                SpecWalkOutcome::Mapped(tr) =>
                    !tr.eff_nx ==> (
                        !tr.is_2m
                        && spec_va_in_layout_exec_pages(layout, va)
                        && tr.paddr == va as int
                        && !tr.eff_rw
                    ),
                _ => true,
            },
{
    assert forall|va: u64|
        match #[trigger] spec_x86_64_walk_va(elf, root_paddr, va) {
            SpecWalkOutcome::Mapped(tr) =>
                !tr.eff_nx ==> (
                    !tr.is_2m
                    && spec_va_in_layout_exec_pages(layout, va)
                    && tr.paddr == va as int
                    && !tr.eff_rw
                ),
            _ => true,
        }
    by {
        let out = spec_x86_64_walk_va(elf, root_paddr, va);
        assert(spec_outcome_safe_and_covered(out, va, leaves, count));
        match out {
            SpecWalkOutcome::Mapped(tr) => {
                if !tr.eff_nx {
                    let k = choose|k: int|
                        0 <= k < count
                            && #[trigger] spec_leaf_covers_translation(leaves[k], va, tr);
                    assert(!leaves[k].eff_nx);
                    assert(leaves[k].size == PAGE_SIZE);
                    assert(!tr.is_2m);
                    assert(leaves[k].va_base <= va
                        && (va as int) < (leaves[k].va_base as int) + (PAGE_SIZE as int));
                    assert(spec_va_in_layout_exec_pages(layout, va));
                    assert(tr.paddr == va as int && !tr.eff_rw);
                }
            },
            _ => {},
        }
    };
}

/// Bitvector lemma: any 4 KiB-aligned address strictly below
/// `STATIC_PVH_LOW_RAM_LIMIT` (`4 GiB`) is canonical low-half x86-64, has
/// `(vaddr & 0xfff) == 0`, and its full 4 KiB page stays within `4 GiB`.
pub proof fn lemma_low_ram_page_aligned_canonical(vaddr: u64)
    requires
        (vaddr as int) % (PAGE_SIZE as int) == 0,
        vaddr < STATIC_PVH_LOW_RAM_LIMIT,
    ensures
        spec_is_canonical_vaddr(vaddr),
        (vaddr & 0xfffu64) == 0u64,
        (vaddr as int) + (PAGE_SIZE as int) <= STATIC_PVH_LOW_RAM_LIMIT as int,
{
    assert(
        (vaddr < 0x1_0000_0000u64 && (vaddr % 4096u64) == 0u64)
            ==> ((vaddr >> 47u64) == 0u64
                && (vaddr & 0xfffu64) == 0u64
                && vaddr <= 0xffff_f000u64)
    ) by (bit_vector);
}

/// Lifting lemma: every byte inside an active executable interval of a valid
/// [`StaticPvhBootLayout`] lies inside the 4 KiB page span covering that interval.
pub proof fn lemma_exec_byte_in_exec_pages(layout: StaticPvhBootLayout, va: u64)
    requires
        spec_valid_static_pvh_boot_layout(layout),
        spec_va_in_layout_exec(layout, va),
    ensures
        spec_va_in_layout_exec_pages(layout, va),
{
    let i = choose|i: int|
        0 <= i < layout.active_exec_count
            && #[trigger] spec_va_in_exec_interval(layout.exec_intervals@[i], va);
    let iv = layout.exec_intervals@[i];
    assert(iv.start_vaddr <= va && va < iv.end_vaddr);
    assert(spec_page_start(iv.start_vaddr as int) <= iv.start_vaddr as int);
    assert((va as int) <= (iv.end_vaddr as int) - 1);
    assert(
        ((iv.end_vaddr as int) - 1)
            < spec_page_end(iv.start_vaddr as int, (iv.end_vaddr as int) - (iv.start_vaddr as int))
    );
    assert(spec_va_in_exec_interval_pages(layout.exec_intervals@[i], va));
}

/// Proves that in any valid [`StaticPvhBootLayout`], every 4 KiB page covering
/// any active executable interval is strictly disjoint from the 4 KiB guard page
/// `[layout.guard_vaddr, layout.guard_vaddr + 4096)`.
pub proof fn lemma_valid_layout_exec_pages_disjoint_from_guard(
    layout: StaticPvhBootLayout,
    va: u64,
)
    requires
        spec_valid_static_pvh_boot_layout(layout),
        spec_va_in_layout_exec_pages(layout, va),
    ensures
        !(layout.guard_vaddr <= va
            && (va as int) < (layout.guard_vaddr as int) + (PAGE_SIZE as int)),
{
    let i = choose|i: int|
        0 <= i < layout.active_exec_count
            && #[trigger] spec_va_in_exec_interval_pages(layout.exec_intervals@[i], va);
    let iv = layout.exec_intervals@[i];
    assert(spec_is_valid_low_ram_page(layout.guard_vaddr));
    assert(spec_interval_disjoint_from_page(iv, layout.guard_vaddr));
    let g = layout.guard_vaddr as int;
    assert(g % 4096 == 0);
    if (iv.end_vaddr as int) <= g {
        assert((iv.end_vaddr as int) - 1 < g);
        assert((((iv.end_vaddr as int) - 1) / 4096) + 1 <= g / 4096);
        assert(
            spec_page_end(iv.start_vaddr as int, (iv.end_vaddr as int) - (iv.start_vaddr as int))
                <= g
        );
    } else {
        assert(g + 4096 <= iv.start_vaddr as int);
        assert((g + 4096) % 4096 == 0);
        assert(g + 4096 <= spec_page_start(iv.start_vaddr as int));
    }
}

/// Proves that the compiled-in [`R5_BOOT_LAYOUT`] constant satisfies
/// [`spec_valid_static_pvh_boot_layout`].
pub proof fn lemma_r5_boot_layout_valid()
    ensures
        spec_valid_static_pvh_boot_layout(R5_BOOT_LAYOUT),
{
    lemma_low_ram_page_aligned_canonical(R5_PML4_VADDR);
    lemma_low_ram_page_aligned_canonical(R5_GUARD_VADDR);
    assert(R5_BOOT_LAYOUT.active_exec_count == 5);
    assert(R5_BOOT_LAYOUT.pml4_vaddr == R5_PML4_VADDR);
    assert(R5_BOOT_LAYOUT.guard_vaddr == R5_GUARD_VADDR);
    assert(R5_BOOT_LAYOUT.entry_vaddr == R5_BOOT_ENTRY);
    assert(R5_BOOT_LAYOUT.exec_intervals@[0] == ExecInterval {
        start_vaddr: R5_BOOT_ENTRY,
        end_vaddr: (R5_BOOT_ENTRY + PAGE_SIZE) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[1] == ExecInterval {
        start_vaddr: R5_PURE_KERNEL_VADDR,
        end_vaddr: (R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[2] == ExecInterval {
        start_vaddr: R5_BLAKE3_AUTH_VADDR,
        end_vaddr: (R5_BLAKE3_AUTH_VADDR + R5_BLAKE3_AUTH_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[3] == ExecInterval {
        start_vaddr: R5_NVME_VADDR,
        end_vaddr: (R5_NVME_VADDR + R5_NVME_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[4] == ExecInterval {
        start_vaddr: R5_GPU_VADDR,
        end_vaddr: (R5_GPU_VADDR + R5_GPU_LEN) as u64,
    });
    assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[0], R5_BOOT_LAYOUT.entry_vaddr));
}

/// Proves that the compiled-in [`R5_COMPOSED_BOOT_LAYOUT`] constant satisfies
/// [`spec_valid_static_pvh_boot_layout`].
pub proof fn lemma_r5_composed_boot_layout_valid()
    ensures
        spec_valid_static_pvh_boot_layout(R5_COMPOSED_BOOT_LAYOUT),
{
    lemma_low_ram_page_aligned_canonical(R5_COMPOSED_PML4_VADDR);
    lemma_low_ram_page_aligned_canonical(R5_COMPOSED_GUARD_VADDR);
    assert(R5_COMPOSED_BOOT_LAYOUT.active_exec_count == 6);
    assert(R5_COMPOSED_BOOT_LAYOUT.pml4_vaddr == R5_COMPOSED_PML4_VADDR);
    assert(R5_COMPOSED_BOOT_LAYOUT.guard_vaddr == R5_COMPOSED_GUARD_VADDR);
    assert(R5_COMPOSED_BOOT_LAYOUT.entry_vaddr == R5_COMPOSED_BOOT_ENTRY);
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[0] == ExecInterval {
        start_vaddr: R5_COMPOSED_BOOT_ENTRY,
        end_vaddr: (R5_COMPOSED_BOOT_ENTRY + PAGE_SIZE) as u64,
    });
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[1] == ExecInterval {
        start_vaddr: R5_COMPOSED_ROOT_VADDR,
        end_vaddr: (R5_COMPOSED_ROOT_VADDR + R5_COMPOSED_ROOT_CALLER_LEN) as u64,
    });
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[2] == ExecInterval {
        start_vaddr: R5_COMPOSED_NVME_BOOT_INIT_VADDR,
        end_vaddr: (R5_COMPOSED_NVME_BOOT_INIT_VADDR + R5_COMPOSED_NVME_BOOT_INIT_LEN) as u64,
    });
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[3] == ExecInterval {
        start_vaddr: R5_COMPOSED_CAP_ARENA_VADDR,
        end_vaddr: (R5_COMPOSED_CAP_ARENA_VADDR + R5_COMPOSED_CAP_ARENA_LEN) as u64,
    });
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[4] == ExecInterval {
        start_vaddr: R5_COMPOSED_GPU_AUTH_VADDR,
        end_vaddr: (R5_COMPOSED_GPU_AUTH_VADDR + R5_COMPOSED_GPU_AUTH_LEN) as u64,
    });
    assert(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[5] == ExecInterval {
        start_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR,
        end_vaddr: (R5_COMPOSED_NVME_QUEUE_V2_VADDR + R5_COMPOSED_NVME_QUEUE_V2_LEN) as u64,
    });
    assert(spec_va_in_exec_interval(
        R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[0],
        R5_COMPOSED_BOOT_LAYOUT.entry_vaddr,
    ));
}

/// Proves exact byte-for-byte equivalence between [`R5_BOOT_LAYOUT`]'s active
/// executable intervals and the legacy [`spec_is_r5_required_exec_va`] predicate.
pub proof fn lemma_r5_boot_layout_equiv_r5_exec(va: u64)
    ensures
        spec_va_in_layout_exec(R5_BOOT_LAYOUT, va) <==> spec_is_r5_required_exec_va(va),
{
    assert(R5_BOOT_LAYOUT.active_exec_count == 5);
    assert(R5_BOOT_LAYOUT.exec_intervals@[0] == ExecInterval {
        start_vaddr: R5_BOOT_ENTRY,
        end_vaddr: (R5_BOOT_ENTRY + PAGE_SIZE) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[1] == ExecInterval {
        start_vaddr: R5_PURE_KERNEL_VADDR,
        end_vaddr: (R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[2] == ExecInterval {
        start_vaddr: R5_BLAKE3_AUTH_VADDR,
        end_vaddr: (R5_BLAKE3_AUTH_VADDR + R5_BLAKE3_AUTH_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[3] == ExecInterval {
        start_vaddr: R5_NVME_VADDR,
        end_vaddr: (R5_NVME_VADDR + R5_NVME_LEN) as u64,
    });
    assert(R5_BOOT_LAYOUT.exec_intervals@[4] == ExecInterval {
        start_vaddr: R5_GPU_VADDR,
        end_vaddr: (R5_GPU_VADDR + R5_GPU_LEN) as u64,
    });
    if spec_is_r5_required_exec_va(va) {
        if R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + PAGE_SIZE {
            assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[0], va));
        } else if R5_PURE_KERNEL_VADDR <= va && va < R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN {
            assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[1], va));
        } else if R5_BLAKE3_AUTH_VADDR <= va && va < R5_BLAKE3_AUTH_VADDR + R5_BLAKE3_AUTH_LEN {
            assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[2], va));
        } else if R5_NVME_VADDR <= va && va < R5_NVME_VADDR + R5_NVME_LEN {
            assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[3], va));
        } else {
            assert(spec_va_in_exec_interval(R5_BOOT_LAYOUT.exec_intervals@[4], va));
        }
    }
}

} // verus!

// ============================================================================
// Verified Executable Helper Functions
// ============================================================================

/// Validates section headers if present (`e_shnum > 0`), rejecting relocation
/// and dynamic sections (`SHT_RELA`, `SHT_DYNAMIC`, `SHT_REL`, `SHT_RELR`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_elf64_exec_header_valid(elf@),
        hdr.e_shoff as int == spec_e_shoff(elf@),
        hdr.e_shentsize as int == spec_e_shentsize(elf@),
        hdr.e_shnum as int == spec_e_shnum(elf@),
    ensures
        res.is_ok() ==> spec_sections_static_clean(elf@),
))]
fn check_static_sections(elf: &[u8], hdr: &Elf64HeaderInfo) -> Result<(), BootError> {
    if hdr.e_shnum == 0 {
        if hdr.e_shoff != 0 {
            return Err(BootError::ForbiddenSectionHeader);
        }
        return Ok(());
    }
    if hdr.e_shentsize != ELF64_SHENTSIZE || hdr.e_shoff == 0 {
        return Err(BootError::ForbiddenSectionHeader);
    }
    let sh_bytes: u64 = match (hdr.e_shnum as u64).checked_mul(ELF64_SHENTSIZE as u64) { Some(v) => v, None => return Err(BootError::ForbiddenSectionHeader) };
    let sh_end = match hdr.e_shoff.checked_add(sh_bytes) {
        Some(v) => v,
        None => return Err(BootError::ForbiddenSectionHeader),
    };
    if sh_end > elf.len() as u64 {
        return Err(BootError::ForbiddenSectionHeader);
    }

    let shoff_usize = hdr.e_shoff as usize;
    let mut s: usize = 0;
    let shnum = hdr.e_shnum as usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_elf64_exec_header_valid(elf@),
            shnum as int == spec_e_shnum(elf@),
            hdr.e_shoff as int == spec_e_shoff(elf@),
            shoff_usize as int == spec_e_shoff(elf@),
            hdr.e_shentsize == ELF64_SHENTSIZE,
            hdr.e_shoff > 0,
            (shoff_usize as int) + (shnum as int) * (ELF64_SHENTSIZE as int) <= elf.len() as int,
            0 <= s <= shnum,
            forall|k: int|
                0 <= k < s ==> {
                    let t = #[trigger] spec_shdr_type(elf@, k);
                    t != SHT_RELA as int
                        && t != SHT_DYNAMIC as int
                        && t != SHT_REL as int
                        && t != SHT_RELR as int
                },
        decreases shnum - s,
    ))]
    while s < shnum {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ELF64_SHENTSIZE == 64u16);
            assert((s as int) * 64 + 64 <= (shnum as int) * 64);
        }
        let sh_type_off = shoff_usize.saturating_add(match s.checked_mul(ELF64_SHENTSIZE as usize) { Some(v) => v, None => return Err(BootError::ForbiddenSectionHeader) }).saturating_add(4);
        let sh_type = match read_u32_le(elf, sh_type_off) {
            Some(v) => v,
            None => return Err(BootError::ForbiddenSectionHeader),
        };
        if sh_type == SHT_RELA
            || sh_type == SHT_DYNAMIC
            || sh_type == SHT_REL
            || sh_type == SHT_RELR
        {
            return Err(BootError::ForbiddenSectionHeader);
        }
        s = s.saturating_add(1);
    }

    Ok(())
}

/// Checks whether `elf[name_off..name_off + namesz]` trims to `"Xen"` while `namesz != 4`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        (name_off as int) + (namesz as int) <= elf@.len(),
    ensures
        res <==> spec_is_malformed_xen_owner(elf@, name_off as int, namesz as int),
))]
fn check_malformed_xen_owner(elf: &[u8], name_off: usize, namesz: usize) -> bool {
    if namesz == 4 || namesz < 3 {
        return false;
    }
    if elf[name_off] != 0x58
        || elf[name_off.saturating_add(1)] != 0x65
        || elf[name_off.saturating_add(2)] != 0x6e
    {
        return false;
    }
    let mut k: usize = 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            (name_off as int) + (namesz as int) <= elf@.len(),
            namesz != 4,
            namesz >= 3,
            elf@[name_off as int] == 0x58u8,
            elf@[(name_off as int) + 1] == 0x65u8,
            elf@[(name_off as int) + 2] == 0x6eu8,
            3 <= k <= namesz,
            forall|j: int| 3 <= j < k as int ==> #[trigger] elf@[(name_off as int) + j] == 0u8,
        decreases namesz - k,
    ))]
    while k < namesz {
        if elf[name_off.saturating_add(k)] != 0 {
            return false;
        }
        k = k.saturating_add(1);
    }
    true
}

/// Scans a single 4-byte-aligned `PT_NOTE` byte range `[start, end)` directly
/// inside `elf` for applicable Xen `XEN_ELFNOTE_PHYS32_ENTRY` notes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end <= elf@.len(),
    ensures
        match res {
            Ok((count, entry)) =>
                match spec_parse_pt_note_stream(elf@, start as int, end as int) {
                    Some(notes) =>
                        notes.len() == count as int
                        && (count == 0u8 || (count == 1u8 && notes[0] == entry)),
                    None => false,
                },
            Err(_) => true,
        },
))]
fn scan_pt_note_stream(elf: &[u8], start: usize, end: usize) -> Result<(u8, u32), BootError> {
    let mut pos: usize = start;
    let mut found_count: u8 = 0;
    let mut found_entry: u32 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos <= end <= elf@.len(),
            found_count <= 1u8,
            match spec_parse_pt_note_stream(elf@, pos as int, end as int) {
                Some(tail) => {
                    let prefix = if found_count == 0u8 { Seq::empty() } else { seq![found_entry] };
                    spec_parse_pt_note_stream(elf@, start as int, end as int) == Some(prefix + tail)
                },
                None => spec_parse_pt_note_stream(elf@, start as int, end as int) is None,
            },
        decreases end - pos,
    ))]
    while pos < end {
        if end.saturating_sub(pos) < 12 {
            return Err(BootError::MalformedNoteSegment);
        }
        let namesz = match read_u32_le(elf, pos) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };
        let descsz = match read_u32_le(elf, pos.saturating_add(4)) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };
        let n_type = match read_u32_le(elf, pos.saturating_add(8)) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };

        let name_pad_u64 = match (namesz as u64).checked_add(3) {
            Some(v) => match (v / 4).checked_mul(4) { Some(p) => p, None => return Err(BootError::MalformedNoteSegment) },
            None => return Err(BootError::MalformedNoteSegment),
        };
        let desc_pad_u64 = match (descsz as u64).checked_add(3) {
            Some(v) => match (v / 4).checked_mul(4) { Some(p) => p, None => return Err(BootError::MalformedNoteSegment) },
            None => return Err(BootError::MalformedNoteSegment),
        };
        let hdr_plus_name_u64 = match 12u64.checked_add(name_pad_u64) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };
        let rec_len_u64 = match hdr_plus_name_u64.checked_add(desc_pad_u64) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };
        if rec_len_u64 > end.saturating_sub(pos) as u64 {
            return Err(BootError::MalformedNoteSegment);
        }
        let name_pad_usize = name_pad_u64 as usize;
        let rec_len_usize = rec_len_u64 as usize;
        let name_off = pos.saturating_add(12);
        let desc_off = name_off.saturating_add(name_pad_usize);
        let next_pos = pos.saturating_add(rec_len_usize);

        let is_malformed_xen = n_type == XEN_ELFNOTE_PHYS32_ENTRY
            && check_malformed_xen_owner(elf, name_off, namesz as usize);
        if is_malformed_xen {
            return Err(BootError::InvalidXenNoteDescriptor);
        }

        let is_xen = namesz == 4
            && n_type == XEN_ELFNOTE_PHYS32_ENTRY
            && elf[name_off] == 0x58
            && elf[name_off.saturating_add(1)] == 0x65
            && elf[name_off.saturating_add(2)] == 0x6e
            && elf[name_off.saturating_add(3)] == 0;

        #[cfg(verus_keep_ghost)]
        proof! {
            assert(name_pad_u64 as int == spec_align4(namesz as int));
            assert(desc_pad_u64 as int == spec_align4(descsz as int));
            assert(next_pos as int == pos as int + 12 + spec_align4(namesz as int) + spec_align4(descsz as int));
            assert(next_pos <= end);
            assert(!(spec_is_malformed_xen_owner(elf@, pos as int + 12, namesz as int)
                && n_type as int == XEN_ELFNOTE_PHYS32_ENTRY as int));
            assert(is_xen <==> (spec_is_xen_owner(elf@, pos as int + 12, namesz as int)
                && n_type as int == XEN_ELFNOTE_PHYS32_ENTRY as int));
        }

        if is_xen {
            if descsz != 4 {
                return Err(BootError::InvalidXenNoteDescriptor);
            }
            let entry = match read_u32_le(elf, desc_off) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            if found_count != 0 {
                return Err(BootError::DuplicateXenPhys32Note);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let tail_next = spec_parse_pt_note_stream(elf@, next_pos as int, end as int);
                let tail_cur = spec_parse_pt_note_stream(elf@, pos as int, end as int);
                assert(tail_cur == match tail_next {
                    None => None,
                    Some(rest) => Some(seq![entry] + rest),
                });
                match tail_next {
                    None => {},
                    Some(rest) => {
                        assert(Seq::<u32>::empty() + (seq![entry] + rest) =~= seq![entry] + rest);
                    },
                }
            }
            found_count = 1;
            found_entry = entry;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let tail_next = spec_parse_pt_note_stream(elf@, next_pos as int, end as int);
                let tail_cur = spec_parse_pt_note_stream(elf@, pos as int, end as int);
                assert(tail_cur == tail_next);
            }
        }

        pos = next_pos;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_parse_pt_note_stream(elf@, end as int, end as int) == Some(Seq::<u32>::empty()));
        if found_count == 0u8 {
            assert(Seq::<u32>::empty() + Seq::<u32>::empty() =~= Seq::<u32>::empty());
        } else {
            assert(seq![found_entry] + Seq::<u32>::empty() =~= seq![found_entry]);
        }
    }

    Ok((found_count, found_entry))
}

/// Scans all `PT_NOTE` program headers directly in `elf`, requiring exactly one
/// applicable Xen `XEN_ELFNOTE_PHYS32_ENTRY` note across the entire image.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_elf64_exec_header_valid(elf@),
        hdr.e_phoff as int == spec_e_phoff(elf@),
        hdr.e_phnum as int == spec_e_phnum(elf@),
    ensures
        match res {
            Ok(entry) => spec_unique_xen_phys32_entry(elf@, entry),
            Err(_) => true,
        },
))]
fn find_unique_xen_phys32_note(elf: &[u8], hdr: &Elf64HeaderInfo) -> Result<u32, BootError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(elf@.len() == elf.len() as int);
    }
    let phnum = hdr.e_phnum as usize;
    let phoff_usize = hdr.e_phoff as usize;
    let mut i: usize = 0;
    let mut total_found: u8 = 0;
    let mut found_entry: u32 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_elf64_exec_header_valid(elf@),
            hdr.e_phoff as int == spec_e_phoff(elf@),
            phoff_usize as int == spec_e_phoff(elf@),
            phnum as int == spec_e_phnum(elf@),
            (phoff_usize as int) + (phnum as int) * (ELF64_PHENTSIZE as int) <= elf.len() as int,
            0 <= i <= phnum,
            total_found <= 1u8,
            match spec_collect_xen_phys32_notes(elf@, i as int) {
                Some(notes) =>
                    notes.len() == total_found as int
                    && (total_found == 0u8 || notes == seq![found_entry]),
                None => false,
            },
        decreases phnum - i,
    ))]
    while i < phnum {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ELF64_PHENTSIZE == 56u16);
            assert((i as int) * 56 + 56 <= (phnum as int) * 56);
        }
        let ph_off = phoff_usize.saturating_add(match i.checked_mul(ELF64_PHENTSIZE as usize) { Some(v) => v, None => return Err(BootError::TooManyPtLoadSegments) });
        let p_type = match read_u32_le(elf, ph_off) {
            Some(v) => v,
            None => return Err(BootError::MalformedNoteSegment),
        };
        if p_type == PT_NOTE {
            let p_offset = match read_u64_le(elf, ph_off.saturating_add(8)) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            let p_filesz = match read_u64_le(elf, ph_off.saturating_add(32)) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            let p_memsz = match read_u64_le(elf, ph_off.saturating_add(40)) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            let p_align = match read_u64_le(elf, ph_off.saturating_add(48)) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            if p_align != 4 || (p_offset % 4) != 0 || p_memsz != p_filesz {
                return Err(BootError::MalformedNoteSegment);
            }
            let note_end_u64 = match p_offset.checked_add(p_filesz) {
                Some(v) => v,
                None => return Err(BootError::MalformedNoteSegment),
            };
            if note_end_u64 > elf.len() as u64 {
                return Err(BootError::MalformedNoteSegment);
            }
            let (seg_count, seg_entry) =
                scan_pt_note_stream(elf, p_offset as usize, note_end_u64 as usize)?;
            if seg_count > 0 {
                if total_found != 0 {
                    return Err(BootError::DuplicateXenPhys32Note);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prev = spec_collect_xen_phys32_notes(elf@, i as int)->Some_0;
                    let cur = spec_parse_pt_note_stream(elf@, p_offset as int, note_end_u64 as int)->Some_0;
                    assert(prev =~= Seq::<u32>::empty());
                    assert(cur =~= seq![seg_entry]);
                    assert(prev + cur =~= seq![seg_entry]);
                }
                total_found = 1;
                found_entry = seg_entry;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prev = spec_collect_xen_phys32_notes(elf@, i as int)->Some_0;
                    let cur = spec_parse_pt_note_stream(elf@, p_offset as int, note_end_u64 as int)->Some_0;
                    assert(cur =~= Seq::<u32>::empty());
                    assert(prev + cur =~= prev);
                }
            }
        }
        i = i.saturating_add(1);
    }

    if total_found == 0 {
        return Err(BootError::MissingXenPhys32Note);
    }

    Ok(found_entry)
}

/// Resolves an aligned 4 KiB page-table physical/virtual address to its exact
/// file offset inside `elf`, failing closed unless the entire 4 KiB page is
/// file-backed in a validated `PT_LOAD` segment.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
    ensures
        match res {
            Ok(foff) =>
                (page_paddr as int) % (PAGE_SIZE as int) == 0
                && spec_elf_table_page_file_off(elf@, page_paddr as int) == Some(foff as int)
                && (foff as int) + (PAGE_SIZE as int) <= elf@.len(),
            Err(_) => true,
        },
))]
fn resolve_file_backed_table_page(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    page_paddr: u64,
) -> Result<usize, BootError> {
    let page_rem = page_paddr % PAGE_SIZE;
    if page_rem != 0 {
        return Err(BootError::TablePageNotFileBacked);
    }
    let seg_idx = match find_containing_pt_load(pt_loads, page_paddr, PAGE_SIZE, 0, 0) {
        Ok(idx) => idx,
        Err(_) => return Err(BootError::TablePageNotFileBacked),
    };
    let seg = &pt_loads[seg_idx];
    let delta = page_paddr.saturating_sub(seg.p_vaddr);
    if delta > seg.p_filesz || seg.p_filesz.saturating_sub(delta) < PAGE_SIZE {
        return Err(BootError::TablePageNotFileBacked);
    }
    let foff_u64 = seg.p_offset.saturating_add(delta);
    if foff_u64 > ((elf.len() as u64)).saturating_sub(PAGE_SIZE) {
        return Err(BootError::TablePageNotFileBacked);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_seg_has_matching_phdr(elf@, pt_loads@[seg_idx as int]));
        let target_ph = choose|j: int| #[trigger] spec_phdr_matches_pt_load(elf@, j, pt_loads@[seg_idx as int]);
        lemma_unique_pt_load_file_backing_rec(
            elf@,
            spec_e_phnum(elf@),
            target_ph,
            pt_loads@[seg_idx as int],
            page_paddr as int,
            PAGE_SIZE as int,
        );
    }
    Ok(foff_u64 as usize)
}

/// Checks that `[vaddr, vaddr + len)` AND its entire covering 4 KiB page range
/// `[page_start(vaddr), page_end(vaddr, len))` are wholly contained in a file-backed
/// `PF_R | PF_X` (`!PF_W`) `PT_LOAD` segment directly inside `elf` (eliminating
/// mid-page `p_filesz` / BSS slack on executable pages).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(_elf@, pt_loads@),
        len > 0,
    ensures
        res.is_ok() ==> (
            spec_elf_file_backed_rx_range(_elf@, vaddr as int, len as int)
            && spec_elf_file_backed_rx_range(
                _elf@,
                spec_page_start(vaddr as int),
                spec_page_end(vaddr as int, len as int) - spec_page_start(vaddr as int),
            )
        ),
))]
fn require_file_backed_rx_range(
    _elf: &[u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    len: u64,
) -> Result<(), BootError> {
    let end = match vaddr.checked_add(len) {
        Some(v) => v,
        None => return Err(BootError::RequiredExecNotFileBackedRx),
    };
    let page_lo = (vaddr / PAGE_SIZE) * PAGE_SIZE;
    let last_byte = end.saturating_sub(1);
    let last_page_plus_one = match (last_byte / PAGE_SIZE).checked_add(1) {
        Some(v) => v,
        None => return Err(BootError::RequiredExecNotFileBackedRx),
    };
    let page_hi = match last_page_plus_one.checked_mul(PAGE_SIZE) {
        Some(v) => v,
        None => return Err(BootError::RequiredExecNotFileBackedRx),
    };
    if page_hi <= page_lo {
        return Err(BootError::RequiredExecNotFileBackedRx);
    }
    let page_span_len = page_hi - page_lo;
    let seg_idx = match find_containing_pt_load(pt_loads, page_lo, page_span_len, PF_R | PF_X, PF_W) {
        Ok(idx) => idx,
        Err(_) => return Err(BootError::RequiredExecNotFileBackedRx),
    };
    let seg = &pt_loads[seg_idx];
    let delta = page_lo.saturating_sub(seg.p_vaddr);
    if delta > seg.p_filesz || seg.p_filesz.saturating_sub(delta) < page_span_len {
        return Err(BootError::RequiredExecNotFileBackedRx);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(page_lo as int == spec_page_start(vaddr as int));
        assert(page_hi as int == spec_page_end(vaddr as int, len as int));
        assert(page_lo <= vaddr);
        assert((vaddr as int) + (len as int) <= page_hi as int);
        assert(spec_seg_has_matching_phdr(_elf@, pt_loads@[seg_idx as int]));
        let ph = choose|j: int| #[trigger] spec_phdr_matches_pt_load(_elf@, j, pt_loads@[seg_idx as int]);
        assert(spec_phdr_file_backs_rx_range(_elf@, ph, page_lo as int, page_span_len as int));
        assert(spec_phdr_file_backs_rx_range(_elf@, ph, vaddr as int, len as int));
    }
    Ok(())
}

/// Records a visited page-table physical frame at paging `level` (`4=PML4`, `3=PDPT`,
/// `2=PD`, `1=PT`), failing closed with [`BootError::RecursivePageTableAlias`] if the
/// same physical frame was already visited at a different paging level (forbids
/// self-referential / recursive page-table entries and cross-level aliasing).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(table_frames).len() == MAX_TABLE_PAGES as usize,
        count <= MAX_TABLE_PAGES,
        spec_table_frames_no_cross_level_alias(old(table_frames)@, count as int),
        forall|k: int| 0 <= k < count as int ==>
            ((#[trigger] old(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
        (paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
    ensures
        final(table_frames).len() == MAX_TABLE_PAGES as usize,
        match res {
            Ok(new_count) =>
                new_count as int == (count as int) + 1
                && new_count <= MAX_TABLE_PAGES
                && (forall|k: int| 0 <= k < count as int ==> final(table_frames)@[k] == old(table_frames)@[k])
                && final(table_frames)@[count as int] == (TableFrameRecord { paddr, level })
                && spec_table_frames_no_cross_level_alias(final(table_frames)@, new_count as int)
                && (forall|k: int| 0 <= k < new_count as int ==>
                    ((#[trigger] final(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int),
            Err(_) => true,
        },
))]
fn record_table_frame(
    table_frames: &mut [TableFrameRecord],
    count: u16,
    paddr: u64,
    level: u8,
) -> Result<u16, BootError> {
    let count_usize = count as usize;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            table_frames.len() == MAX_TABLE_PAGES as usize,
            count <= MAX_TABLE_PAGES,
            count_usize == count as usize,
            0 <= k <= count_usize,
            spec_table_frames_no_cross_level_alias(table_frames@, count as int),
            forall|j: int| 0 <= j < k as int && (#[trigger] table_frames@[j]).paddr == paddr
                ==> table_frames@[j].level == level,
        decreases count_usize - k,
    ))]
    while k < count_usize {
        if table_frames[k].paddr == paddr && table_frames[k].level != level {
            return Err(BootError::RecursivePageTableAlias);
        }
        k = k.saturating_add(1);
    }
    if count >= MAX_TABLE_PAGES {
        return Err(BootError::UnexpectedTableLayout);
    }
    table_frames[count_usize] = TableFrameRecord { paddr, level };
    Ok(count.saturating_add(1))
}

/// Parent paging-level path indices and inherited permission bits passed down
/// the 4-level page-table walk (`walk_pml4_root -> walk_pdpt_level -> walk_pd_level -> walk_pt_level`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct WalkLevelCtx {
    i4: usize,
    i3: usize,
    i2: usize,
    parent_rw: bool,
    parent_nx: bool,
}

/// Walks a single 4 KiB PT page (`512` entries), verifying reserved bits,
/// effective permissions (`eff_rw = parent_rw && pt.rw`, `eff_nx = parent_nx || pt.nx`),
/// direct W^X, and recording every present 4 KiB leaf in `leaves` with its exact
/// canonical virtual page base `va_base`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        ctx.i4 < PT_ENTRIES,
        ctx.i3 < PT_ENTRIES,
        ctx.i2 < PT_ENTRIES,
        old(leaves).len() == MAX_LEAVES,
        old(counters).leaf_count <= MAX_LEAVES,
        old(counters).present_2m_leaves as usize <= old(counters).leaf_count,
        old(counters).present_4k_leaves as usize <= old(counters).leaf_count,
        old(counters).exec_leaf_count as usize <= old(counters).leaf_count,
        old(counters).writable_leaf_count as usize <= old(counters).leaf_count,
        old(counters).table_pages_visited <= MAX_TABLE_PAGES,
        forall|k: int| 0 <= k < old(counters).leaf_count ==> #[trigger] spec_leaf_valid(old(leaves)[k]),
    ensures
        final(leaves).len() == MAX_LEAVES,
        res.is_ok() ==> (
            old(counters).leaf_count <= final(counters).leaf_count <= MAX_LEAVES
            && final(counters).present_2m_leaves as usize <= final(counters).leaf_count
            && final(counters).present_4k_leaves as usize <= final(counters).leaf_count
            && final(counters).exec_leaf_count as usize <= final(counters).leaf_count
            && final(counters).writable_leaf_count as usize <= final(counters).leaf_count
            && final(counters).table_pages_visited == old(counters).table_pages_visited
            && final(counters).table_pages_visited <= MAX_TABLE_PAGES
            && (forall|k: int| 0 <= k < old(counters).leaf_count ==> final(leaves)[k] == old(leaves)[k])
            && (forall|k: int| 0 <= k < final(counters).leaf_count ==> #[trigger] spec_leaf_valid(final(leaves)[k]))
            && (forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == ctx.i4 as int
                    && spec_va_pdpt_idx(va) == ctx.i3 as int
                    && spec_va_pd_idx(va) == ctx.i2 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pt_walk_va(elf@, pt_paddr as int, ctx.parent_rw, ctx.parent_nx, va),
                        va,
                        final(leaves)@,
                        final(counters).leaf_count as int,
                    ))
        ),
))]
fn walk_pt_level(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    pt_paddr: u64,
    ctx: WalkLevelCtx,
    leaves: &mut [PhysLeaf],
    counters: &mut WalkCounters,
) -> Result<(), BootError> {
    let WalkLevelCtx {
        i4,
        i3,
        i2,
        parent_rw,
        parent_nx,
    } = ctx;
    let pt_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pt_paddr,
    )?;

    let pml4_prefix: u64 = if i4 < 256 {
        (i4 as u64) << 39
    } else {
        0xffff_0000_0000_0000u64 | ((i4 as u64) << 39)
    };
    let pd_prefix: u64 = pml4_prefix | ((i3 as u64) << 30) | ((i2 as u64) << 21);

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_count: usize = counters.leaf_count;
        let ghost init_leaves: Seq<PhysLeaf> = leaves@;
    }

    let mut i1: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_elf_table_page_file_off(elf@, pt_paddr as int) == Some(pt_foff as int),
            (pt_foff as int) + (PAGE_SIZE as int) <= elf.len() as int,
            i4 < PT_ENTRIES,
            i3 < PT_ENTRIES,
            i2 < PT_ENTRIES,
            pd_prefix == spec_canonical_va_2m(i4 as int, i3 as int, i2 as int),
            leaves.len() == MAX_LEAVES,
            init_leaves.len() == MAX_LEAVES,
            init_count <= counters.leaf_count <= MAX_LEAVES,
            counters.present_2m_leaves as usize <= counters.leaf_count,
            counters.present_4k_leaves as usize <= counters.leaf_count,
            counters.exec_leaf_count as usize <= counters.leaf_count,
            counters.writable_leaf_count as usize <= counters.leaf_count,
            counters.table_pages_visited == old(counters).table_pages_visited,
            counters.table_pages_visited <= MAX_TABLE_PAGES,
            0 <= i1 <= PT_ENTRIES,
            forall|k: int| 0 <= k < init_count ==> #[trigger] leaves[k] == init_leaves[k],
            forall|k: int| 0 <= k < counters.leaf_count ==> #[trigger] spec_leaf_valid(leaves[k]),
            forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == i4 as int
                    && spec_va_pdpt_idx(va) == i3 as int
                    && spec_va_pd_idx(va) == i2 as int
                    && spec_va_pt_idx(va) < i1 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ),
        decreases PT_ENTRIES - i1,
    ))]
    while i1 < PT_ENTRIES {
        let e1 = match read_u64_le(elf, pt_foff.saturating_add(match i1.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
            Some(v) => v,
            None => return Err(BootError::TablePageNotFileBacked),
        };
        if (e1 & PTE_PRESENT) != 0 {
            if (e1 & PTE_USER) != 0 {
                return Err(BootError::UserPteForbidden);
            }
            if (e1 & PTE_RESERVED_HIGH_MASK) != 0 {
                return Err(BootError::ReservedPteBits);
            }
            let eff_rw = parent_rw && ((e1 & PTE_WRITABLE) != 0);
            let eff_nx = parent_nx || ((e1 & PTE_NX) != 0);
            if eff_rw && !eff_nx {
                return Err(BootError::DirectWxViolation);
            }
            if counters.leaf_count >= MAX_LEAVES {
                return Err(BootError::UnexpectedTableLayout);
            }
            let va_base = pd_prefix | ((i1 as u64) << 12);
            let pa_base = e1 & PTE_ADDR_MASK_4K;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_leaves: Seq<PhysLeaf> = leaves@;
                let ghost prev_count: int = counters.leaf_count as int;
            }

            let leaf = PhysLeaf {
                va_base,
                pa_base,
                size: PAGE_SIZE,
                eff_rw,
                eff_nx,
            };
            leaves[counters.leaf_count] = leaf;
            counters.leaf_count = counters.leaf_count.saturating_add(1);
            counters.present_4k_leaves = counters.present_4k_leaves.saturating_add(1);
            if !eff_nx {
                counters.exec_leaf_count = counters.exec_leaf_count.saturating_add(1);
            }
            if eff_rw {
                counters.writable_leaf_count = counters.writable_leaf_count.saturating_add(1);
            }

            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_pte_addr_4k_bounds(e1);
                lemma_va_from_indices_4k(i4 as u64, i3 as u64, i2 as u64, i1 as u64, 0u64);
                assert(va_base == spec_canonical_va_4k(i4 as int, i3 as int, i2 as int, i1 as int));
                assert(spec_leaf_valid(leaf));
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va)
                        && spec_va_pml4_idx(va) == i4 as int
                        && spec_va_pdpt_idx(va) == i3 as int
                        && spec_va_pd_idx(va) == i2 as int
                        && spec_va_pt_idx(va) < (i1 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pt_idx(va) < i1 as int {
                        lemma_outcome_covered_monotone(
                            spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va),
                            va,
                            prev_leaves,
                            prev_count,
                            leaves@,
                            counters.leaf_count as int,
                        );
                    } else {
                        assert(spec_va_pt_idx(va) == i1 as int);
                        lemma_va_indices_bounds(va);
                        lemma_va_from_indices_4k(i4 as u64, i3 as u64, i2 as u64, i1 as u64, va);
                        assert(spec_elf_pte_at(elf@, pt_paddr as int, i1 as int) == Some(e1));
                        let out = spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va);
                        match out {
                            SpecWalkOutcome::Mapped(tr) => {
                                assert(spec_leaf_covers_translation(leaves[prev_count], va, tr));
                            },
                            _ => {},
                        }
                    }
                };
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va)
                        && spec_va_pml4_idx(va) == i4 as int
                        && spec_va_pdpt_idx(va) == i3 as int
                        && spec_va_pd_idx(va) == i2 as int
                        && spec_va_pt_idx(va) < (i1 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pt_idx(va) == i1 as int {
                        assert(spec_elf_pte_at(elf@, pt_paddr as int, i1 as int) == Some(e1));
                        assert(!spec_pte_present(e1));
                    }
                };
            }
        }
        i1 = i1.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_is_canonical_vaddr(va)
                && spec_va_pml4_idx(va) == i4 as int
                && spec_va_pdpt_idx(va) == i3 as int
                && spec_va_pd_idx(va) == i2 as int
        implies spec_outcome_safe_and_covered(
            #[trigger] spec_pt_walk_va(elf@, pt_paddr as int, parent_rw, parent_nx, va),
            va,
            leaves@,
            counters.leaf_count as int,
        ) by {
            lemma_va_indices_bounds(va);
        };
    }

    Ok(())
}

/// Walks a single 4 KiB PD page (`512` entries), handling BOTH 2 MiB large
/// pages (`PS = 1`, e.g., R5-HW's low `0..2 MiB` RW+NX mapping) AND 4 KiB
/// page tables (`PS = 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        ctx.i4 < PT_ENTRIES,
        ctx.i3 < PT_ENTRIES,
        old(leaves).len() == MAX_LEAVES,
        old(table_frames).len() == MAX_TABLE_PAGES as usize,
        old(counters).leaf_count <= MAX_LEAVES,
        old(counters).present_2m_leaves as usize <= old(counters).leaf_count,
        old(counters).present_4k_leaves as usize <= old(counters).leaf_count,
        old(counters).exec_leaf_count as usize <= old(counters).leaf_count,
        old(counters).writable_leaf_count as usize <= old(counters).leaf_count,
        old(counters).table_pages_visited <= MAX_TABLE_PAGES,
        spec_table_frames_no_cross_level_alias(
            old(table_frames)@,
            old(counters).table_pages_visited as int,
        ),
        forall|k: int| 0 <= k < old(counters).table_pages_visited as int ==>
            ((#[trigger] old(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
        forall|k: int| 0 <= k < old(counters).leaf_count ==> #[trigger] spec_leaf_valid(old(leaves)[k]),
    ensures
        final(leaves).len() == MAX_LEAVES,
        final(table_frames).len() == MAX_TABLE_PAGES as usize,
        res.is_ok() ==> (
            old(counters).leaf_count <= final(counters).leaf_count <= MAX_LEAVES
            && final(counters).present_2m_leaves as usize <= final(counters).leaf_count
            && final(counters).present_4k_leaves as usize <= final(counters).leaf_count
            && final(counters).exec_leaf_count as usize <= final(counters).leaf_count
            && final(counters).writable_leaf_count as usize <= final(counters).leaf_count
            && old(counters).table_pages_visited <= final(counters).table_pages_visited <= MAX_TABLE_PAGES
            && spec_table_frames_no_cross_level_alias(
                final(table_frames)@,
                final(counters).table_pages_visited as int,
            )
            && (forall|k: int| 0 <= k < old(counters).table_pages_visited as int ==>
                final(table_frames)@[k] == old(table_frames)@[k])
            && (forall|k: int| 0 <= k < final(counters).table_pages_visited as int ==>
                ((#[trigger] final(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int)
            && (forall|k: int| 0 <= k < old(counters).leaf_count ==> final(leaves)[k] == old(leaves)[k])
            && (forall|k: int| 0 <= k < final(counters).leaf_count ==> #[trigger] spec_leaf_valid(final(leaves)[k]))
            && (forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == ctx.i4 as int
                    && spec_va_pdpt_idx(va) == ctx.i3 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, ctx.parent_rw, ctx.parent_nx, va),
                        va,
                        final(leaves)@,
                        final(counters).leaf_count as int,
                    ))
            && (forall|j: int, fp: int| #[trigger] spec_pd_table_frame_at(elf@, pd_paddr as int, j, fp) ==>
                spec_table_frames_contains_paddr(final(table_frames)@, final(counters).table_pages_visited as int, fp))
        ),
))]
fn walk_pd_level(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    pd_paddr: u64,
    ctx: WalkLevelCtx,
    leaves: &mut [PhysLeaf],
    table_frames: &mut [TableFrameRecord],
    counters: &mut WalkCounters,
) -> Result<(), BootError> {
    let WalkLevelCtx {
        i4,
        i3,
        i2: _,
        parent_rw,
        parent_nx,
    } = ctx;
    let pd_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pd_paddr,
    )?;

    let pml4_prefix: u64 = if i4 < 256 {
        (i4 as u64) << 39
    } else {
        0xffff_0000_0000_0000u64 | ((i4 as u64) << 39)
    };
    let pdpt_prefix: u64 = pml4_prefix | ((i3 as u64) << 30);

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_count: usize = counters.leaf_count;
        let ghost init_leaves: Seq<PhysLeaf> = leaves@;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_tables: u16 = counters.table_pages_visited;
        let ghost init_frames: Seq<TableFrameRecord> = table_frames@;
    }

    let mut i2: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_elf_table_page_file_off(elf@, pd_paddr as int) == Some(pd_foff as int),
            (pd_foff as int) + (PAGE_SIZE as int) <= elf.len() as int,
            i4 < PT_ENTRIES,
            i3 < PT_ENTRIES,
            pdpt_prefix == (spec_pml4_va_prefix(i4 as int) | ((i3 as u64) << 30u64)),
            leaves.len() == MAX_LEAVES,
            init_leaves.len() == MAX_LEAVES,
            table_frames.len() == MAX_TABLE_PAGES as usize,
            init_frames.len() == MAX_TABLE_PAGES as usize,
            init_count <= counters.leaf_count <= MAX_LEAVES,
            counters.present_2m_leaves as usize <= counters.leaf_count,
            counters.present_4k_leaves as usize <= counters.leaf_count,
            counters.exec_leaf_count as usize <= counters.leaf_count,
            counters.writable_leaf_count as usize <= counters.leaf_count,
            init_tables <= counters.table_pages_visited <= MAX_TABLE_PAGES,
            spec_table_frames_no_cross_level_alias(
                table_frames@,
                counters.table_pages_visited as int,
            ),
            forall|k: int| 0 <= k < init_tables as int ==> #[trigger] table_frames@[k] == init_frames[k],
            forall|k: int| 0 <= k < counters.table_pages_visited as int ==>
                ((#[trigger] table_frames@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
            0 <= i2 <= PT_ENTRIES,
            forall|k: int| 0 <= k < init_count ==> #[trigger] leaves[k] == init_leaves[k],
            forall|k: int| 0 <= k < counters.leaf_count ==> #[trigger] spec_leaf_valid(leaves[k]),
            forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == i4 as int
                    && spec_va_pdpt_idx(va) == i3 as int
                    && spec_va_pd_idx(va) < i2 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ),
            forall|j: int, fp: int| 0 <= j < i2 as int && #[trigger] spec_pd_table_frame_at(elf@, pd_paddr as int, j, fp) ==>
                spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp),
        decreases PT_ENTRIES - i2,
    ))]
    while i2 < PT_ENTRIES {
        let e2 = match read_u64_le(elf, pd_foff.saturating_add(match i2.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
            Some(v) => v,
            None => return Err(BootError::TablePageNotFileBacked),
        };
        if (e2 & PTE_PRESENT) != 0 {
            if (e2 & PTE_USER) != 0 {
                return Err(BootError::UserPteForbidden);
            }
            let eff_rw = parent_rw && ((e2 & PTE_WRITABLE) != 0);
            let eff_nx = parent_nx || ((e2 & PTE_NX) != 0);
            if (e2 & PTE_PS) != 0 {
                // 2 MiB large-page leaf
                if (e2 & PTE_RESERVED_HIGH_MASK) != 0 || (e2 & PDE_2M_RESERVED_LOW_MASK) != 0 {
                    return Err(BootError::ReservedPteBits);
                }
                if eff_rw && !eff_nx {
                    return Err(BootError::DirectWxViolation);
                }
                if counters.leaf_count >= MAX_LEAVES {
                    return Err(BootError::UnexpectedTableLayout);
                }
                let va_base = pdpt_prefix | ((i2 as u64) << 21);
                let pa_base = e2 & PTE_ADDR_MASK_2M;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost prev_leaves: Seq<PhysLeaf> = leaves@;
                    let ghost prev_count: int = counters.leaf_count as int;
                }

                let leaf = PhysLeaf {
                    va_base,
                    pa_base,
                    size: PAGE_SIZE_2M,
                    eff_rw,
                    eff_nx,
                };
                leaves[counters.leaf_count] = leaf;
                counters.leaf_count = counters.leaf_count.saturating_add(1);
                counters.present_2m_leaves = counters.present_2m_leaves.saturating_add(1);
                if !eff_nx {
                    counters.exec_leaf_count = counters.exec_leaf_count.saturating_add(1);
                }
                if eff_rw {
                    counters.writable_leaf_count = counters.writable_leaf_count.saturating_add(1);
                }

                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pte_addr_2m_bounds(e2);
                    lemma_va_from_indices_2m(i4 as u64, i3 as u64, i2 as u64, 0u64);
                    assert(va_base == spec_canonical_va_2m(i4 as int, i3 as int, i2 as int));
                    assert(spec_leaf_valid(leaf));
                    assert forall|va: u64|
                        spec_is_canonical_vaddr(va)
                            && spec_va_pml4_idx(va) == i4 as int
                            && spec_va_pdpt_idx(va) == i3 as int
                            && spec_va_pd_idx(va) < (i2 + 1) as int
                    implies spec_outcome_safe_and_covered(
                        #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ) by {
                        if spec_va_pd_idx(va) < i2 as int {
                            lemma_outcome_covered_monotone(
                                spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                                va,
                                prev_leaves,
                                prev_count,
                                leaves@,
                                counters.leaf_count as int,
                            );
                        } else {
                            assert(spec_va_pd_idx(va) == i2 as int);
                            lemma_va_indices_bounds(va);
                            lemma_va_from_indices_2m(i4 as u64, i3 as u64, i2 as u64, va);
                            assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
                            let out = spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va);
                            match out {
                                SpecWalkOutcome::Mapped(tr) => {
                                    assert(spec_leaf_covers_translation(leaves[prev_count], va, tr));
                                },
                                _ => {},
                            }
                        }
                    };
                }
            } else {
                // Non-leaf PDE pointing to a 4 KiB PT
                if (e2 & PTE_RESERVED_HIGH_MASK) != 0 {
                    return Err(BootError::ReservedPteBits);
                }
                let pt_paddr = e2 & PTE_ADDR_MASK_4K;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pte_addr_4k_bounds(e2);
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost prev_tables: int = counters.table_pages_visited as int;
                    let ghost prev_frames: Seq<TableFrameRecord> = table_frames@;
                }
                let next_tables = record_table_frame(
                    table_frames,
                    counters.table_pages_visited,
                    pt_paddr,
                    1u8,
                )?;
                counters.table_pages_visited = next_tables;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost prev_leaves: Seq<PhysLeaf> = leaves@;
                    let ghost prev_count: int = counters.leaf_count as int;
                }

                walk_pt_level(
                    elf,
                    pt_loads,
                    pt_paddr,
                    WalkLevelCtx {
                        i4,
                        i3,
                        i2,
                        parent_rw: eff_rw,
                        parent_nx: eff_nx,
                    },
                    leaves,
                    counters,
                )?;

                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int, fp: int| 0 <= j < (i2 + 1) as int && #[trigger] spec_pd_table_frame_at(elf@, pd_paddr as int, j, fp)
                    implies spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp) by {
                        if j < i2 as int {
                            lemma_table_frames_contains_monotone(prev_frames, prev_tables, table_frames@, counters.table_pages_visited as int, fp);
                        } else {
                            assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2) && table_frames@[prev_tables].paddr == pt_paddr);
                        }
                    };
                    assert forall|va: u64|
                        spec_is_canonical_vaddr(va)
                            && spec_va_pml4_idx(va) == i4 as int
                            && spec_va_pdpt_idx(va) == i3 as int
                            && spec_va_pd_idx(va) < (i2 + 1) as int
                    implies spec_outcome_safe_and_covered(
                        #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ) by {
                        if spec_va_pd_idx(va) < i2 as int {
                            lemma_outcome_covered_monotone(
                                spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                                va,
                                prev_leaves,
                                prev_count,
                                leaves@,
                                counters.leaf_count as int,
                            );
                        } else {
                            assert(spec_va_pd_idx(va) == i2 as int);
                            assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
                            assert(spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va)
                                == spec_pt_walk_va(elf@, pt_paddr as int, eff_rw, eff_nx, va));
                        }
                    };
                }
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va)
                        && spec_va_pml4_idx(va) == i4 as int
                        && spec_va_pdpt_idx(va) == i3 as int
                        && spec_va_pd_idx(va) < (i2 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pd_idx(va) == i2 as int {
                        assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
                        assert(!spec_pte_present(e2));
                    }
                };
            }
        }
        i2 = i2.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_is_canonical_vaddr(va)
                && spec_va_pml4_idx(va) == i4 as int
                && spec_va_pdpt_idx(va) == i3 as int
        implies spec_outcome_safe_and_covered(
            #[trigger] spec_pd_walk_va(elf@, pd_paddr as int, parent_rw, parent_nx, va),
            va,
            leaves@,
            counters.leaf_count as int,
        ) by {
            lemma_va_indices_bounds(va);
        };
    }

    Ok(())
}

/// Walks a single 4 KiB PDPT page (`512` entries), refusing 1 GiB pages (`PS = 1`)
/// and reserved bits, and descending into every present PD page.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        ctx.i4 < PT_ENTRIES,
        old(leaves).len() == MAX_LEAVES,
        old(table_frames).len() == MAX_TABLE_PAGES as usize,
        old(counters).leaf_count <= MAX_LEAVES,
        old(counters).present_2m_leaves as usize <= old(counters).leaf_count,
        old(counters).present_4k_leaves as usize <= old(counters).leaf_count,
        old(counters).exec_leaf_count as usize <= old(counters).leaf_count,
        old(counters).writable_leaf_count as usize <= old(counters).leaf_count,
        old(counters).table_pages_visited <= MAX_TABLE_PAGES,
        spec_table_frames_no_cross_level_alias(
            old(table_frames)@,
            old(counters).table_pages_visited as int,
        ),
        forall|k: int| 0 <= k < old(counters).table_pages_visited as int ==>
            ((#[trigger] old(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
        forall|k: int| 0 <= k < old(counters).leaf_count ==> #[trigger] spec_leaf_valid(old(leaves)[k]),
    ensures
        final(leaves).len() == MAX_LEAVES,
        final(table_frames).len() == MAX_TABLE_PAGES as usize,
        res.is_ok() ==> (
            old(counters).leaf_count <= final(counters).leaf_count <= MAX_LEAVES
            && final(counters).present_2m_leaves as usize <= final(counters).leaf_count
            && final(counters).present_4k_leaves as usize <= final(counters).leaf_count
            && final(counters).exec_leaf_count as usize <= final(counters).leaf_count
            && final(counters).writable_leaf_count as usize <= final(counters).leaf_count
            && old(counters).table_pages_visited <= final(counters).table_pages_visited <= MAX_TABLE_PAGES
            && spec_table_frames_no_cross_level_alias(
                final(table_frames)@,
                final(counters).table_pages_visited as int,
            )
            && (forall|k: int| 0 <= k < old(counters).table_pages_visited as int ==>
                final(table_frames)@[k] == old(table_frames)@[k])
            && (forall|k: int| 0 <= k < final(counters).table_pages_visited as int ==>
                ((#[trigger] final(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int)
            && (forall|k: int| 0 <= k < old(counters).leaf_count ==> final(leaves)[k] == old(leaves)[k])
            && (forall|k: int| 0 <= k < final(counters).leaf_count ==> #[trigger] spec_leaf_valid(final(leaves)[k]))
            && (forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == ctx.i4 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pdpt_walk_va(elf@, pdpt_paddr as int, ctx.parent_rw, ctx.parent_nx, va),
                        va,
                        final(leaves)@,
                        final(counters).leaf_count as int,
                    ))
            && (forall|j: int, fp: int| #[trigger] spec_pdpt_table_frame_at(elf@, pdpt_paddr as int, j, fp) ==>
                spec_table_frames_contains_paddr(final(table_frames)@, final(counters).table_pages_visited as int, fp))
        ),
))]
fn walk_pdpt_level(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    pdpt_paddr: u64,
    ctx: WalkLevelCtx,
    leaves: &mut [PhysLeaf],
    table_frames: &mut [TableFrameRecord],
    counters: &mut WalkCounters,
) -> Result<(), BootError> {
    let WalkLevelCtx {
        i4,
        i3: _,
        i2: _,
        parent_rw,
        parent_nx,
    } = ctx;
    let pdpt_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pdpt_paddr,
    )?;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_count: usize = counters.leaf_count;
        let ghost init_leaves: Seq<PhysLeaf> = leaves@;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_tables: u16 = counters.table_pages_visited;
        let ghost init_frames: Seq<TableFrameRecord> = table_frames@;
    }

    let mut i3: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_elf_table_page_file_off(elf@, pdpt_paddr as int) == Some(pdpt_foff as int),
            (pdpt_foff as int) + (PAGE_SIZE as int) <= elf.len() as int,
            i4 < PT_ENTRIES,
            leaves.len() == MAX_LEAVES,
            init_leaves.len() == MAX_LEAVES,
            table_frames.len() == MAX_TABLE_PAGES as usize,
            init_frames.len() == MAX_TABLE_PAGES as usize,
            init_count <= counters.leaf_count <= MAX_LEAVES,
            counters.present_2m_leaves as usize <= counters.leaf_count,
            counters.present_4k_leaves as usize <= counters.leaf_count,
            counters.exec_leaf_count as usize <= counters.leaf_count,
            counters.writable_leaf_count as usize <= counters.leaf_count,
            init_tables <= counters.table_pages_visited <= MAX_TABLE_PAGES,
            spec_table_frames_no_cross_level_alias(
                table_frames@,
                counters.table_pages_visited as int,
            ),
            forall|k: int| 0 <= k < init_tables as int ==> #[trigger] table_frames@[k] == init_frames[k],
            forall|k: int| 0 <= k < counters.table_pages_visited as int ==>
                ((#[trigger] table_frames@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
            0 <= i3 <= PT_ENTRIES,
            forall|k: int| 0 <= k < init_count ==> #[trigger] leaves[k] == init_leaves[k],
            forall|k: int| 0 <= k < counters.leaf_count ==> #[trigger] spec_leaf_valid(leaves[k]),
            forall|va: u64|
                spec_is_canonical_vaddr(va)
                    && spec_va_pml4_idx(va) == i4 as int
                    && spec_va_pdpt_idx(va) < i3 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ),
            forall|j: int, fp: int| 0 <= j < i3 as int && #[trigger] spec_pdpt_table_frame_at(elf@, pdpt_paddr as int, j, fp) ==>
                spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp),
        decreases PT_ENTRIES - i3,
    ))]
    while i3 < PT_ENTRIES {
        let e3 = match read_u64_le(elf, pdpt_foff.saturating_add(match i3.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
            Some(v) => v,
            None => return Err(BootError::TablePageNotFileBacked),
        };
        if (e3 & PTE_PRESENT) != 0 {
            if (e3 & PTE_PS) != 0 {
                return Err(BootError::Unsupported1GibPage);
            }
            if (e3 & PTE_USER) != 0 {
                return Err(BootError::UserPteForbidden);
            }
            if (e3 & PTE_RESERVED_HIGH_MASK) != 0 {
                return Err(BootError::ReservedPteBits);
            }
            let pd_paddr = e3 & PTE_ADDR_MASK_4K;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_pte_addr_4k_bounds(e3);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_tables: int = counters.table_pages_visited as int;
                let ghost prev_frames: Seq<TableFrameRecord> = table_frames@;
            }
            let next_tables = record_table_frame(
                table_frames,
                counters.table_pages_visited,
                pd_paddr,
                2u8,
            )?;
            counters.table_pages_visited = next_tables;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost after_rec_tables: int = counters.table_pages_visited as int;
                let ghost after_rec_frames: Seq<TableFrameRecord> = table_frames@;
            }
            let eff_rw = parent_rw && ((e3 & PTE_WRITABLE) != 0);
            let eff_nx = parent_nx || ((e3 & PTE_NX) != 0);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_leaves: Seq<PhysLeaf> = leaves@;
                let ghost prev_count: int = counters.leaf_count as int;
            }

            walk_pd_level(
                elf,
                pt_loads,
                pd_paddr,
                WalkLevelCtx {
                    i4,
                    i3,
                    i2: 0,
                    parent_rw: eff_rw,
                    parent_nx: eff_nx,
                },
                leaves,
                table_frames,
                counters,
            )?;

            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int, fp: int| 0 <= j < (i3 + 1) as int && #[trigger] spec_pdpt_table_frame_at(elf@, pdpt_paddr as int, j, fp)
                implies spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp) by {
                    if j < i3 as int {
                        lemma_table_frames_contains_monotone(prev_frames, prev_tables, after_rec_frames, after_rec_tables, fp);
                        lemma_table_frames_contains_monotone(after_rec_frames, after_rec_tables, table_frames@, counters.table_pages_visited as int, fp);
                    } else {
                        assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                        if fp == pd_paddr as int {
                            assert(table_frames@[prev_tables] == after_rec_frames[prev_tables] && after_rec_frames[prev_tables].paddr == pd_paddr);
                        } else {
                            let i2 = choose|i2: int| #[trigger] spec_pd_table_frame_at(elf@, pd_paddr as int, i2, fp);
                            assert(spec_pd_table_frame_at(elf@, pd_paddr as int, i2, fp));
                        }
                    }
                };
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va)
                        && spec_va_pml4_idx(va) == i4 as int
                        && spec_va_pdpt_idx(va) < (i3 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pdpt_idx(va) < i3 as int {
                        lemma_outcome_covered_monotone(
                            spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va),
                            va,
                            prev_leaves,
                            prev_count,
                            leaves@,
                            counters.leaf_count as int,
                        );
                    } else {
                        assert(spec_va_pdpt_idx(va) == i3 as int);
                        assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                        assert(spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va)
                            == spec_pd_walk_va(elf@, pd_paddr as int, eff_rw, eff_nx, va));
                    }
                };
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va)
                        && spec_va_pml4_idx(va) == i4 as int
                        && spec_va_pdpt_idx(va) < (i3 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pdpt_idx(va) == i3 as int {
                        assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                        assert(!spec_pte_present(e3));
                    }
                };
            }
        }
        i3 = i3.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_is_canonical_vaddr(va)
                && spec_va_pml4_idx(va) == i4 as int
        implies spec_outcome_safe_and_covered(
            #[trigger] spec_pdpt_walk_va(elf@, pdpt_paddr as int, parent_rw, parent_nx, va),
            va,
            leaves@,
            counters.leaf_count as int,
        ) by {
            lemma_va_indices_bounds(va);
        };
    }

    Ok(())
}

/// Walks the entire 4-level page-table hierarchy from `root_paddr`, proving
/// that NO virtual address faults and EVERY mapped virtual address in
/// `0..=u64::MAX` is covered by `leaves[..counters.leaf_count]` with its exact
/// canonical virtual page base.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        old(leaves).len() == MAX_LEAVES,
        old(table_frames).len() == MAX_TABLE_PAGES as usize,
    ensures
        final(leaves).len() == MAX_LEAVES,
        final(table_frames).len() == MAX_TABLE_PAGES as usize,
        match res {
            Ok(counters) =>
                counters.leaf_count <= MAX_LEAVES
                && 1u16 <= counters.table_pages_visited <= MAX_TABLE_PAGES
                && spec_table_frames_no_cross_level_alias(
                    final(table_frames)@,
                    counters.table_pages_visited as int,
                )
                && (forall|k: int| 0 <= k < counters.table_pages_visited as int ==>
                    ((#[trigger] final(table_frames)@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int)
                && (forall|k: int| 0 <= k < counters.leaf_count ==> #[trigger] spec_leaf_valid(final(leaves)[k]))
                && (forall|va: u64|
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va),
                        va,
                        final(leaves)@,
                        counters.leaf_count as int,
                    ))
                && (forall|fp: int| #[trigger] spec_is_reachable_pt_frame(elf@, root_paddr as int, fp) ==>
                    spec_table_frames_contains_paddr(final(table_frames)@, counters.table_pages_visited as int, fp)),
            Err(_) => true,
        },
))]
fn walk_pml4_root(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    root_paddr: u64,
    leaves: &mut [PhysLeaf],
    table_frames: &mut [TableFrameRecord],
) -> Result<WalkCounters, BootError> {
    if root_paddr.checked_add(PAGE_SIZE).is_none() {
        return Err(BootError::TablePageNotFileBacked);
    }
    let pml4_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        root_paddr,
    )?;

    table_frames[0] = TableFrameRecord {
        paddr: root_paddr,
        level: 4u8,
    };

    let mut counters = WalkCounters {
        table_pages_visited: 1,
        present_2m_leaves: 0,
        present_4k_leaves: 0,
        exec_leaf_count: 0,
        writable_leaf_count: 0,
        leaf_count: 0,
    };

    let mut i4: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_elf_table_page_file_off(elf@, root_paddr as int) == Some(pml4_foff as int),
            (pml4_foff as int) + (PAGE_SIZE as int) <= elf.len() as int,
            leaves.len() == MAX_LEAVES,
            table_frames.len() == MAX_TABLE_PAGES as usize,
            counters.leaf_count <= MAX_LEAVES,
            counters.present_2m_leaves as usize <= counters.leaf_count,
            counters.present_4k_leaves as usize <= counters.leaf_count,
            counters.exec_leaf_count as usize <= counters.leaf_count,
            counters.writable_leaf_count as usize <= counters.leaf_count,
            1u16 <= counters.table_pages_visited <= MAX_TABLE_PAGES,
            spec_table_frames_no_cross_level_alias(
                table_frames@,
                counters.table_pages_visited as int,
            ),
            forall|k: int| 0 <= k < counters.table_pages_visited as int ==>
                ((#[trigger] table_frames@[k]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
            0 <= i4 <= PT_ENTRIES,
            forall|k: int| 0 <= k < counters.leaf_count ==> #[trigger] spec_leaf_valid(leaves[k]),
            forall|va: u64|
                spec_is_canonical_vaddr(va) && spec_va_pml4_idx(va) < i4 as int ==>
                    spec_outcome_safe_and_covered(
                        #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va),
                        va,
                        leaves@,
                        counters.leaf_count as int,
                    ),
            table_frames@[0].paddr == root_paddr,
            forall|j: int, fp: int| 0 <= j < i4 as int && #[trigger] spec_pml4_table_frame_at(elf@, root_paddr as int, j, fp) ==>
                spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp),
        decreases PT_ENTRIES - i4,
    ))]
    while i4 < PT_ENTRIES {
        let e4 = match read_u64_le(elf, pml4_foff.saturating_add(match i4.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
            Some(v) => v,
            None => return Err(BootError::TablePageNotFileBacked),
        };
        if (e4 & PTE_PRESENT) != 0 {
            if (e4 & PTE_USER) != 0 {
                return Err(BootError::UserPteForbidden);
            }
            if (e4 & PTE_PS) != 0 || (e4 & PTE_RESERVED_HIGH_MASK) != 0 {
                return Err(BootError::ReservedPteBits);
            }
            let pdpt_paddr = e4 & PTE_ADDR_MASK_4K;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_pte_addr_4k_bounds(e4);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_tables: int = counters.table_pages_visited as int;
                let ghost prev_frames: Seq<TableFrameRecord> = table_frames@;
            }
            let next_tables = record_table_frame(
                table_frames,
                counters.table_pages_visited,
                pdpt_paddr,
                3u8,
            )?;
            counters.table_pages_visited = next_tables;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost after_rec_tables: int = counters.table_pages_visited as int;
                let ghost after_rec_frames: Seq<TableFrameRecord> = table_frames@;
            }
            let eff_rw = (e4 & PTE_WRITABLE) != 0;
            let eff_nx = (e4 & PTE_NX) != 0;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_leaves: Seq<PhysLeaf> = leaves@;
                let ghost prev_count: int = counters.leaf_count as int;
            }

            walk_pdpt_level(
                elf,
                pt_loads,
                pdpt_paddr,
                WalkLevelCtx {
                    i4,
                    i3: 0,
                    i2: 0,
                    parent_rw: eff_rw,
                    parent_nx: eff_nx,
                },
                leaves,
                table_frames,
                &mut counters,
            )?;

            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int, fp: int| 0 <= j < (i4 + 1) as int && #[trigger] spec_pml4_table_frame_at(elf@, root_paddr as int, j, fp)
                implies spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp) by {
                    if j < i4 as int {
                        lemma_table_frames_contains_monotone(prev_frames, prev_tables, after_rec_frames, after_rec_tables, fp);
                        lemma_table_frames_contains_monotone(after_rec_frames, after_rec_tables, table_frames@, counters.table_pages_visited as int, fp);
                    } else {
                        assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                        if fp == pdpt_paddr as int {
                            assert(table_frames@[prev_tables] == after_rec_frames[prev_tables] && after_rec_frames[prev_tables].paddr == pdpt_paddr);
                        } else {
                            let i3 = choose|i3: int| #[trigger] spec_pdpt_table_frame_at(elf@, pdpt_paddr as int, i3, fp);
                            assert(spec_pdpt_table_frame_at(elf@, pdpt_paddr as int, i3, fp));
                        }
                    }
                };
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va) && spec_va_pml4_idx(va) < (i4 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pml4_idx(va) < i4 as int {
                        lemma_outcome_covered_monotone(
                            spec_x86_64_walk_va(elf@, root_paddr as int, va),
                            va,
                            prev_leaves,
                            prev_count,
                            leaves@,
                            counters.leaf_count as int,
                        );
                    } else {
                        assert(spec_va_pml4_idx(va) == i4 as int);
                        assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                        assert(spec_x86_64_walk_va(elf@, root_paddr as int, va)
                            == spec_pdpt_walk_va(elf@, pdpt_paddr as int, eff_rw, eff_nx, va));
                    }
                };
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|va: u64|
                    spec_is_canonical_vaddr(va) && spec_va_pml4_idx(va) < (i4 + 1) as int
                implies spec_outcome_safe_and_covered(
                    #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va),
                    va,
                    leaves@,
                    counters.leaf_count as int,
                ) by {
                    if spec_va_pml4_idx(va) == i4 as int {
                        assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                        assert(!spec_pte_present(e4));
                    }
                };
            }
        }
        i4 = i4.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_outcome_safe_and_covered(
                #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va),
                va,
                leaves@,
                counters.leaf_count as int,
            ) by {
            if spec_is_canonical_vaddr(va) {
                lemma_va_indices_bounds(va);
            }
        };
        assert forall|fp: int| #[trigger] spec_is_reachable_pt_frame(elf@, root_paddr as int, fp)
        implies spec_table_frames_contains_paddr(table_frames@, counters.table_pages_visited as int, fp) by {
            if fp == root_paddr as int { assert(table_frames@[0].paddr == root_paddr); } else {
                let i4 = choose|i4: int| #[trigger] spec_pml4_table_frame_at(elf@, root_paddr as int, i4, fp);
                assert(0 <= i4 < PT_ENTRIES as int && spec_pml4_table_frame_at(elf@, root_paddr as int, i4, fp));
            }
        };
    }

    Ok(counters)
}

/// Checks pairwise physical byte-range disjointness between every executable
/// leaf (`!eff_nx`) and every writable leaf (`eff_rw`) across all present
/// 2 MiB and 4 KiB mappings.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        count <= leaves@.len(),
        forall|k: int| 0 <= k < count ==> #[trigger] spec_leaf_valid(leaves@[k]),
    ensures
        res.is_ok() ==> (
            forall|a: int, b: int|
                0 <= a < count && 0 <= b < count
                    && !leaves@[a].eff_nx
                    && leaves@[b].eff_rw
                    ==> #[trigger] spec_phys_ranges_disjoint(leaves@[a], leaves@[b])
        ),
))]
fn check_no_writable_exec_aliases(leaves: &[PhysLeaf], count: usize) -> Result<(), BootError> {
    let mut a: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count <= leaves@.len(),
            0 <= a <= count,
            forall|k: int| 0 <= k < count ==> #[trigger] spec_leaf_valid(leaves@[k]),
            forall|p: int, q: int|
                0 <= p < a && 0 <= q < count
                    && !leaves@[p].eff_nx
                    && leaves@[q].eff_rw
                    ==> #[trigger] spec_phys_ranges_disjoint(leaves@[p], leaves@[q]),
        decreases count - a,
    ))]
    while a < count {
        let la = leaves[a];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_leaf_valid(leaves@[a as int]));
        }
        if !la.eff_nx {
            let la_end = la.pa_base.saturating_add(la.size);
            let mut b: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    count <= leaves@.len(),
                    0 <= a < count,
                    0 <= b <= count,
                    la == leaves@[a as int],
                    !la.eff_nx,
                    (la_end as int) == (la.pa_base as int) + (la.size as int),
                    forall|k: int| 0 <= k < count ==> #[trigger] spec_leaf_valid(leaves@[k]),
                    forall|p: int, q: int|
                        0 <= p < a && 0 <= q < count
                            && !leaves@[p].eff_nx
                            && leaves@[q].eff_rw
                            ==> #[trigger] spec_phys_ranges_disjoint(leaves@[p], leaves@[q]),
                    forall|q: int|
                        0 <= q < b && leaves@[q].eff_rw
                            ==> #[trigger] spec_phys_ranges_disjoint(leaves@[a as int], leaves@[q]),
                decreases count - b,
            ))]
            while b < count {
                let lb = leaves[b];
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spec_leaf_valid(leaves@[b as int]));
                }
                if lb.eff_rw {
                    let lb_end = lb.pa_base.saturating_add(lb.size);
                    if !(la_end <= lb.pa_base || lb_end <= la.pa_base) {
                        return Err(BootError::WritableAliasOfExecutablePage);
                    }
                }
                b = b.saturating_add(1);
            }
        }
        a = a.saturating_add(1);
    }

    Ok(())
}

/// Checks pairwise physical byte-range disjointness between every writable leaf
/// (`eff_rw`) and every visited 4 KiB page-table frame recorded during the walk.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        leaf_count <= leaves@.len(),
        frame_count <= table_frames@.len(),
        forall|k: int| 0 <= k < leaf_count ==> #[trigger] spec_leaf_valid(leaves@[k]),
        forall|t: int| 0 <= t < frame_count ==>
            ((#[trigger] table_frames@[t]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
    ensures
        res.is_ok() ==> (
            forall|l: int, t: int|
                0 <= l < leaf_count && 0 <= t < frame_count && leaves@[l].eff_rw
                    ==> #[trigger] spec_leaf_disjoint_from_table_frame(leaves@[l], table_frames@[t].paddr)
        ),
))]
fn check_no_writable_page_table_frames(
    leaves: &[PhysLeaf],
    leaf_count: usize,
    table_frames: &[TableFrameRecord],
    frame_count: usize,
) -> Result<(), BootError> {
    let mut l: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            leaf_count <= leaves@.len(),
            frame_count <= table_frames@.len(),
            0 <= l <= leaf_count,
            forall|k: int| 0 <= k < leaf_count ==> #[trigger] spec_leaf_valid(leaves@[k]),
            forall|t: int| 0 <= t < frame_count ==>
                ((#[trigger] table_frames@[t]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
            forall|p: int, q: int|
                0 <= p < l && 0 <= q < frame_count && leaves@[p].eff_rw
                    ==> #[trigger] spec_leaf_disjoint_from_table_frame(leaves@[p], table_frames@[q].paddr),
        decreases leaf_count - l,
    ))]
    while l < leaf_count {
        let leaf = leaves[l];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_leaf_valid(leaves@[l as int]));
        }
        if leaf.eff_rw {
            let leaf_end = leaf.pa_base.saturating_add(leaf.size);
            let mut t: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    leaf_count <= leaves@.len(),
                    frame_count <= table_frames@.len(),
                    0 <= l < leaf_count,
                    0 <= t <= frame_count,
                    leaf == leaves@[l as int],
                    leaf.eff_rw,
                    (leaf_end as int) == (leaf.pa_base as int) + (leaf.size as int),
                    forall|k: int| 0 <= k < leaf_count ==> #[trigger] spec_leaf_valid(leaves@[k]),
                    forall|q: int| 0 <= q < frame_count ==>
                        ((#[trigger] table_frames@[q]).paddr as int) + (PAGE_SIZE as int) <= u64::MAX as int,
                    forall|p: int, q: int|
                        0 <= p < l && 0 <= q < frame_count && leaves@[p].eff_rw
                            ==> #[trigger] spec_leaf_disjoint_from_table_frame(leaves@[p], table_frames@[q].paddr),
                    forall|q: int|
                        0 <= q < t ==> #[trigger] spec_leaf_disjoint_from_table_frame(leaves@[l as int], table_frames@[q].paddr),
                decreases frame_count - t,
            ))]
            while t < frame_count {
                let frame = table_frames[t];
                let frame_end = frame.paddr.saturating_add(PAGE_SIZE);
                if !(leaf_end <= frame.paddr || frame_end <= leaf.pa_base) {
                    return Err(BootError::WritablePageTableFrame);
                }
                t = t.saturating_add(1);
            }
        }
        l = l.saturating_add(1);
    }
    Ok(())
}

/// Directly translates a canonical 4 KiB-aligned page `[page_va, page_va + 4096)`
/// through the 4-level page tables in `elf`, proving exact agreement with
/// `spec_x86_64_walk_va(elf@, root_paddr, va)` for every byte `va` in that page.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        spec_is_canonical_vaddr(page_va),
        (page_va & 0xfffu64) == 0u64,
        (page_va as int) + (PAGE_SIZE as int) <= u64::MAX as int,
    ensures
        match res {
            Ok(SinglePageWalk::Unmapped) =>
                forall|va: u64|
                    page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int) ==>
                        #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                            == SpecWalkOutcome::Unmapped,
            Ok(SinglePageWalk::Mapped { pa_base, eff_rw, eff_nx, is_2m }) =>
                forall|va: u64|
                    page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int) ==>
                        #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                            == SpecWalkOutcome::Mapped(SpecTranslation {
                                paddr: (pa_base as int) + ((va as int) - (page_va as int)),
                                eff_rw,
                                eff_nx,
                                is_2m,
                            }),
            Err(_) => true,
        },
))]
fn translate_4k_page(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    root_paddr: u64,
    page_va: u64,
) -> Result<SinglePageWalk, BootError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_va_indices_bounds(page_va);
        assert(elf@.len() == elf.len() as int);
    }
    let i4: usize = ((page_va >> 39) & 0x1ff) as usize;
    let i3: usize = ((page_va >> 30) & 0x1ff) as usize;
    let i2: usize = ((page_va >> 21) & 0x1ff) as usize;
    let i1: usize = ((page_va >> 12) & 0x1ff) as usize;

    let pml4_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        root_paddr,
    )?;
    let e4 = match read_u64_le(elf, pml4_foff.saturating_add(match i4.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
        Some(v) => v,
        None => return Err(BootError::TablePageNotFileBacked),
    };
    if (e4 & PTE_PRESENT) == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
            implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                == SpecWalkOutcome::Unmapped by {
                lemma_same_4k_page_indices(page_va, va);
                assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
            };
        }
        return Ok(SinglePageWalk::Unmapped);
    }
    if (e4 & PTE_USER) != 0 {
        return Err(BootError::UserPteForbidden);
    }
    if (e4 & PTE_PS) != 0 || (e4 & PTE_RESERVED_HIGH_MASK) != 0 {
        return Err(BootError::ReservedPteBits);
    }
    let pdpt_paddr = e4 & PTE_ADDR_MASK_4K;
    let rw4 = (e4 & PTE_WRITABLE) != 0;
    let nx4 = (e4 & PTE_NX) != 0;

    let pdpt_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pdpt_paddr,
    )?;
    let e3 = match read_u64_le(elf, pdpt_foff.saturating_add(match i3.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
        Some(v) => v,
        None => return Err(BootError::TablePageNotFileBacked),
    };
    if (e3 & PTE_PRESENT) == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
            implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                == SpecWalkOutcome::Unmapped by {
                lemma_same_4k_page_indices(page_va, va);
                assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
            };
        }
        return Ok(SinglePageWalk::Unmapped);
    }
    if (e3 & PTE_PS) != 0 {
        return Err(BootError::Unsupported1GibPage);
    }
    if (e3 & PTE_USER) != 0 {
        return Err(BootError::UserPteForbidden);
    }
    if (e3 & PTE_RESERVED_HIGH_MASK) != 0 {
        return Err(BootError::ReservedPteBits);
    }
    let pd_paddr = e3 & PTE_ADDR_MASK_4K;
    let rw3 = rw4 && ((e3 & PTE_WRITABLE) != 0);
    let nx3 = nx4 || ((e3 & PTE_NX) != 0);

    let pd_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pd_paddr,
    )?;
    let e2 = match read_u64_le(elf, pd_foff.saturating_add(match i2.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
        Some(v) => v,
        None => return Err(BootError::TablePageNotFileBacked),
    };
    if (e2 & PTE_PRESENT) == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
            implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                == SpecWalkOutcome::Unmapped by {
                lemma_same_4k_page_indices(page_va, va);
                assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
            };
        }
        return Ok(SinglePageWalk::Unmapped);
    }

    if (e2 & PTE_USER) != 0 {
        return Err(BootError::UserPteForbidden);
    }
    let rw2 = rw3 && ((e2 & PTE_WRITABLE) != 0);
    let nx2 = nx3 || ((e2 & PTE_NX) != 0);
    if (e2 & PTE_PS) != 0 {
        if (e2 & PTE_RESERVED_HIGH_MASK) != 0 || (e2 & PDE_2M_RESERVED_LOW_MASK) != 0 {
            return Err(BootError::ReservedPteBits);
        }
        let base_2m = e2 & PTE_ADDR_MASK_2M;
        let off_2m = page_va & 0x1f_ffffu64;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_pte_addr_2m_bounds(e2);
        }
        let pa_base = base_2m.saturating_add(off_2m);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
            implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                == SpecWalkOutcome::Mapped(SpecTranslation {
                    paddr: (pa_base as int) + ((va as int) - (page_va as int)),
                    eff_rw: rw2,
                    eff_nx: nx2,
                    is_2m: true,
                }) by {
                lemma_same_4k_page_indices(page_va, va);
                assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
            };
        }
        return Ok(SinglePageWalk::Mapped {
            pa_base,
            eff_rw: rw2,
            eff_nx: nx2,
            is_2m: true,
        });
    }

    if (e2 & PTE_RESERVED_HIGH_MASK) != 0 {
        return Err(BootError::ReservedPteBits);
    }
    let pt_paddr = e2 & PTE_ADDR_MASK_4K;
    let pt_foff = resolve_file_backed_table_page(
        elf,
        pt_loads,
        pt_paddr,
    )?;
    let e1 = match read_u64_le(elf, pt_foff.saturating_add(match i1.checked_mul(8) { Some(v) => v, None => return Err(BootError::TablePageNotFileBacked) })) {
        Some(v) => v,
        None => return Err(BootError::TablePageNotFileBacked),
    };
    if (e1 & PTE_PRESENT) == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
            implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
                == SpecWalkOutcome::Unmapped by {
                lemma_same_4k_page_indices(page_va, va);
                assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
                assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
                assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
                assert(spec_elf_pte_at(elf@, pt_paddr as int, i1 as int) == Some(e1));
            };
        }
        return Ok(SinglePageWalk::Unmapped);
    }
    if (e1 & PTE_USER) != 0 {
        return Err(BootError::UserPteForbidden);
    }
    if (e1 & PTE_RESERVED_HIGH_MASK) != 0 {
        return Err(BootError::ReservedPteBits);
    }
    let pa_base = e1 & PTE_ADDR_MASK_4K;
    let eff_rw = rw2 && ((e1 & PTE_WRITABLE) != 0);
    let eff_nx = nx2 || ((e1 & PTE_NX) != 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int)
        implies #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va)
            == SpecWalkOutcome::Mapped(SpecTranslation {
                paddr: (pa_base as int) + ((va as int) - (page_va as int)),
                eff_rw,
                eff_nx,
                is_2m: false,
            }) by {
            lemma_same_4k_page_indices(page_va, va);
            assert(spec_elf_pte_at(elf@, root_paddr as int, i4 as int) == Some(e4));
            assert(spec_elf_pte_at(elf@, pdpt_paddr as int, i3 as int) == Some(e3));
            assert(spec_elf_pte_at(elf@, pd_paddr as int, i2 as int) == Some(e2));
            assert(spec_elf_pte_at(elf@, pt_paddr as int, i1 as int) == Some(e1));
        };
    }
    Ok(SinglePageWalk::Mapped {
        pa_base,
        eff_rw,
        eff_nx,
        is_2m: false,
    })
}

/// Audits all 15 fixed R5-HW executable pages (`0x0020_0000..0x0020_f000`) for
/// identity physical translation with strict effective `R+X` (`!eff_rw && !eff_nx`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
    ensures
        res.is_ok() ==> (
            forall|va: u64|
                R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + R5_RX_PAGE_COUNT * PAGE_SIZE ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    }
        ),
))]
fn check_r5_required_exec_translations(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
) -> Result<(), BootError> {
    let mut page_idx: u64 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            0 <= page_idx <= R5_RX_PAGE_COUNT,
            forall|va: u64|
                R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + page_idx * PAGE_SIZE ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    },
        decreases R5_RX_PAGE_COUNT - page_idx,
    ))]
    while page_idx < R5_RX_PAGE_COUNT {
        let page_va = u64::saturating_add(R5_BOOT_ENTRY, match page_idx.checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::RequiredExecMappingInvalid) });
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_r5_rx_page_aligned_canonical(page_va);
        }
        let walk = translate_4k_page(
            elf,
            pt_loads,
            R5_PML4_VADDR,
            page_va,
        )?;
        match walk {
            SinglePageWalk::Mapped {
                pa_base,
                eff_rw,
                eff_nx,
                is_2m: _,
            } => {
                if pa_base != page_va || eff_rw || eff_nx {
                    return Err(BootError::RequiredExecMappingInvalid);
                }
            }
            SinglePageWalk::Unmapped => {
                return Err(BootError::RequiredExecMappingInvalid);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + (page_idx + 1) * PAGE_SIZE
            implies match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                SpecWalkOutcome::Mapped(tr) =>
                    tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                _ => false,
            } by {
                if va >= page_va {
                    assert(page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int));
                }
            };
        }
        page_idx = page_idx.saturating_add(1);
    }

    Ok(())
}

/// Collects all `PT_LOAD` program headers directly from `elf` into `pt_loads_buf`,
/// rejecting `PT_DYNAMIC` / `PT_INTERP` and validating `PT_LOAD` geometry and
/// static PVH physical placement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_elf64_exec_header_valid(elf@),
        hdr.e_phoff as int == spec_e_phoff(elf@),
        hdr.e_phnum as int == spec_e_phnum(elf@),
        old(pt_loads_buf).len() == MAX_PT_LOADS,
    ensures
        final(pt_loads_buf).len() == MAX_PT_LOADS,
        match res {
            Ok(count) =>
                count <= MAX_PT_LOADS
                && spec_phdrs_no_dynamic(elf@)
                && spec_elf_static_pvh_loads_valid(elf@)
                && spec_pt_loads_bind_elf(elf@, final(pt_loads_buf)@.subrange(0, count as int)),
            Err(_) => true,
        },
))]
fn collect_and_validate_pt_loads(
    elf: &[u8],
    hdr: &Elf64HeaderInfo,
    pt_loads_buf: &mut [PtLoadEntry],
) -> Result<usize, BootError> {
    let mut pt_load_count: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut ph_idxs: Seq<int> = Seq::empty();
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(elf@.len() == elf.len() as int);
    }
    let phnum = hdr.e_phnum as usize;
    let phoff_usize = hdr.e_phoff as usize;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_elf64_exec_header_valid(elf@),
            hdr.e_phoff as int == spec_e_phoff(elf@),
            phoff_usize as int == spec_e_phoff(elf@),
            phnum as int == spec_e_phnum(elf@),
            (phoff_usize as int) + (phnum as int) * (ELF64_PHENTSIZE as int) <= elf.len() as int,
            pt_loads_buf.len() == MAX_PT_LOADS,
            0 <= i <= phnum,
            pt_load_count <= MAX_PT_LOADS,
            ph_idxs.len() == pt_load_count,
            forall|j: int|
                0 <= j < i ==> {
                    let t = #[trigger] spec_phdr_type(elf@, j);
                    t != PT_DYNAMIC as int && t != PT_INTERP as int
                },
            forall|k: int|
                0 <= k < pt_load_count ==>
                    0 <= ph_idxs[k] < i
                    && spec_phdr_matches_pt_load(elf@, #[trigger] ph_idxs[k], pt_loads_buf[k]),
            forall|a: int, b: int|
                0 <= a < b < pt_load_count ==> ph_idxs[a] < ph_idxs[b],
            forall|j: int|
                0 <= j < i && #[trigger] spec_phdr_type(elf@, j) == PT_LOAD as int ==>
                    exists|k: int| 0 <= k < pt_load_count && ph_idxs[k] == j,
        decreases phnum - i,
    ))]
    while i < phnum {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ELF64_PHENTSIZE == 56u16);
            assert((i as int) * 56 + 56 <= (phnum as int) * 56);
        }
        let ph_off = phoff_usize.saturating_add(match i.checked_mul(ELF64_PHENTSIZE as usize) { Some(v) => v, None => return Err(BootError::TooManyPtLoadSegments) });
        let p_type = match read_u32_le(elf, ph_off) {
            Some(v) => v,
            None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
        };
        if p_type == PT_DYNAMIC || p_type == PT_INTERP {
            return Err(BootError::DynamicSegmentForbidden);
        }
        if p_type == PT_LOAD {
            if pt_load_count >= MAX_PT_LOADS {
                return Err(BootError::TooManyPtLoadSegments);
            }
            let p_flags = match read_u32_le(elf, ph_off.saturating_add(4)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let p_offset = match read_u64_le(elf, ph_off.saturating_add(8)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let p_vaddr = match read_u64_le(elf, ph_off.saturating_add(16)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let p_paddr = match read_u64_le(elf, ph_off.saturating_add(24)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let p_filesz = match read_u64_le(elf, ph_off.saturating_add(32)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let p_memsz = match read_u64_le(elf, ph_off.saturating_add(40)) {
                Some(v) => v,
                None => return Err(BootError::ElfHeaderInvalid(ElfCoreError::PhdrTableOutOfBounds)),
            };
            let seg = PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_idxs = ph_idxs;
                let ghost prev_cnt = pt_load_count;
            }
            pt_loads_buf[pt_load_count] = seg;
            #[cfg(verus_keep_ghost)]
            proof! {
                ph_idxs = ph_idxs.push(i as int);
                assert forall|j: int|
                    0 <= j < (i + 1) as int && #[trigger] spec_phdr_type(elf@, j) == PT_LOAD as int
                implies exists|k: int| 0 <= k < (prev_cnt + 1) as int && ph_idxs[k] == j by {
                    if j < i as int {
                        let k0 = choose|k: int| 0 <= k < prev_cnt as int && prev_idxs[k] == j;
                        assert(ph_idxs[k0] == j);
                    } else {
                        assert(ph_idxs[prev_cnt as int] == i as int);
                    }
                };
            }
            pt_load_count = pt_load_count.saturating_add(1);
        }
        i = i.saturating_add(1);
    }

    let (pt_loads, _) = pt_loads_buf.split_at(pt_load_count);
    if let Err(e) = validate_pt_load_geometry(pt_loads, elf.len() as u64) {
        return Err(BootError::PtLoadGeometryInvalid(e));
    }
    if let Err(e) = validate_pvh_physical_placement(pt_loads) {
        return Err(BootError::PvhPhysicalPlacementInvalid(e));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pt_loads@ =~= pt_loads_buf@.subrange(0, pt_load_count as int));
        assert forall|k: int| 0 <= k < pt_loads@.len() implies
            spec_phdr_matches_pt_load(elf@, #[trigger] ph_idxs[k], pt_loads@[k]) by {
            assert(pt_loads@[k] == pt_loads_buf[k]);
        };
        lemma_elf_static_pvh_loads_from_bound(elf@, pt_loads@, ph_idxs);
    }

    Ok(pt_load_count)
}

/// Verifies that EVERY mapped executable leaf (`!eff_nx`) across the entire
/// 4-level page-table hierarchy is a 4 KiB page (`size == PAGE_SIZE`) whose
/// entire 4 KiB virtual page `[va_base, va_base + 4096)` is covered by at least
/// one active executable interval in `layout`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_valid_static_pvh_boot_layout(*layout),
        count <= leaves@.len(),
        forall|k: int| 0 <= k < count ==> #[trigger] spec_leaf_valid(leaves@[k]),
    ensures
        res.is_ok() ==> (
            forall|k: int|
                0 <= k < count && !(#[trigger] leaves@[k]).eff_nx ==> (
                    leaves@[k].size == PAGE_SIZE
                    && (forall|va: u64|
                        leaves@[k].va_base <= va
                            && (va as int) < (leaves@[k].va_base as int) + (PAGE_SIZE as int) ==>
                            #[trigger] spec_va_in_layout_exec_pages(*layout, va))
                )
        ),
))]
fn check_exec_leaves_covered_by_layout(
    leaves: &[PhysLeaf],
    count: usize,
    layout: &StaticPvhBootLayout,
) -> Result<(), BootError> {
    let active = layout.active_exec_count;
    let mut k: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_valid_static_pvh_boot_layout(*layout),
            active == layout.active_exec_count,
            count <= leaves@.len(),
            0 <= k <= count,
            forall|j: int| 0 <= j < count ==> #[trigger] spec_leaf_valid(leaves@[j]),
            forall|j: int|
                0 <= j < k && !(#[trigger] leaves@[j]).eff_nx ==> (
                    leaves@[j].size == PAGE_SIZE
                    && (forall|va: u64|
                        leaves@[j].va_base <= va
                            && (va as int) < (leaves@[j].va_base as int) + (PAGE_SIZE as int) ==>
                            #[trigger] spec_va_in_layout_exec_pages(*layout, va))
                ),
        decreases count - k,
    ))]
    while k < count {
        let leaf = leaves[k];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_leaf_valid(leaves@[k as int]));
        }
        if !leaf.eff_nx {
            if leaf.size != PAGE_SIZE {
                return Err(BootError::UnexpectedExecutableMapping);
            }
            let mut covered = false;
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    spec_valid_static_pvh_boot_layout(*layout),
                    active == layout.active_exec_count,
                    leaf == leaves@[k as int],
                    !leaf.eff_nx,
                    leaf.size == PAGE_SIZE,
                    (leaf.va_base as int) % (PAGE_SIZE as int) == 0,
                    (leaf.va_base as int) + (PAGE_SIZE as int) <= (u64::MAX as int) + 1,
                    0 <= i <= active,
                    covered ==> (forall|va: u64|
                        leaf.va_base <= va
                            && (va as int) < (leaf.va_base as int) + (PAGE_SIZE as int) ==>
                            #[trigger] spec_va_in_layout_exec_pages(*layout, va)),
                decreases active - i,
            ))]
            while i < active {
                let iv = layout.exec_intervals[i];
                #[cfg(verus_keep_ghost)]
                proof! {
                    let iv_spec = layout.exec_intervals@[i as int];
                    assert(PAGE_SIZE <= iv_spec.start_vaddr
                        && iv_spec.start_vaddr < iv_spec.end_vaddr
                        && iv_spec.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT);
                }
                let first_page: u64 = match (iv.start_vaddr / PAGE_SIZE).checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::UnexpectedExecutableMapping) };
                let last_page: u64 = match (iv.end_vaddr.saturating_sub(1) / PAGE_SIZE).checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::UnexpectedExecutableMapping) };
                if first_page <= leaf.va_base && leaf.va_base <= last_page {
                    covered = true;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(first_page as int == spec_page_start(iv.start_vaddr as int));
                        assert((last_page as int) + (PAGE_SIZE as int)
                            == spec_page_end(
                                iv.start_vaddr as int,
                                (iv.end_vaddr as int) - (iv.start_vaddr as int),
                            ));
                        assert forall|va: u64|
                            leaf.va_base <= va
                                && (va as int) < (leaf.va_base as int) + (PAGE_SIZE as int)
                        implies #[trigger] spec_va_in_layout_exec_pages(*layout, va) by {
                            assert(spec_va_in_exec_interval_pages(layout.exec_intervals@[i as int], va));
                        };
                    }
                }
                i = i.saturating_add(1);
            }
            if !covered {
                return Err(BootError::UnexpectedExecutableMapping);
            }
        }
        k = k.saturating_add(1);
    }

    Ok(())
}

/// Audits the complete initial embedded 4-level page-table hierarchy of an R5-HW
/// image from fixed root `R5_PML4_VADDR`, proving zero faults, unmapped guard
/// page `R5_GUARD_VADDR`, identity effective R+X on all required executable bytes,
/// direct W^X, and global zero writable aliasing of executable physical memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
    ensures
        match res {
            Ok(counters) =>
                counters.table_pages_visited >= 1u16
                && (forall|va: u64|
                    #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va)
                        != SpecWalkOutcome::Fault)
                && (forall|va: u64|
                    R5_GUARD_VADDR <= va && va < R5_GUARD_VADDR + PAGE_SIZE ==>
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va)
                            == SpecWalkOutcome::Unmapped)
                && (forall|va: u64|
                    spec_is_r5_required_exec_va(va) ==>
                        match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                            SpecWalkOutcome::Mapped(tr) =>
                                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                            _ => false,
                        })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            !tr.eff_nx ==> (
                                !tr.is_2m
                                && spec_va_in_layout_exec_pages(R5_BOOT_LAYOUT, va)
                                && tr.paddr == va as int
                                && !tr.eff_rw
                            ),
                        _ => true,
                    })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx),
                        _ => true,
                    })
                && (forall|va_exec: u64, va_write: u64|
                    match (
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_exec),
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_write),
                    ) {
                        (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) =>
                            (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr,
                        _ => true,
                    }),
            Err(_) => true,
        },
))]
fn audit_r5_embedded_page_tables(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
) -> Result<WalkCounters, BootError> {
    let empty_leaf = PhysLeaf {
        va_base: 0,
        pa_base: 0,
        size: PAGE_SIZE,
        eff_rw: false,
        eff_nx: true,
    };
    let mut leaves_buf: [PhysLeaf; MAX_LEAVES] = [empty_leaf; MAX_LEAVES];
    let empty_frame = TableFrameRecord { paddr: 0, level: 0 };
    let mut table_frames: [TableFrameRecord; MAX_TABLE_PAGES as usize] =
        [empty_frame; MAX_TABLE_PAGES as usize];
    let counters = walk_pml4_root(elf, pt_loads, R5_PML4_VADDR, &mut leaves_buf, &mut table_frames)?;

    check_no_writable_exec_aliases(&leaves_buf, counters.leaf_count)?;

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_global_wx_and_zero_writable_alias(
            elf@,
            R5_PML4_VADDR as int,
            leaves_buf@,
            counters.leaf_count as int,
        );
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_r5_rx_page_aligned_canonical(R5_GUARD_VADDR);
    }
    let guard_walk = translate_4k_page(elf, pt_loads, R5_PML4_VADDR, R5_GUARD_VADDR)?;
    match guard_walk {
        SinglePageWalk::Unmapped => {}
        SinglePageWalk::Mapped {
            pa_base: _,
            eff_rw: _,
            eff_nx: _,
            is_2m: _,
        } => return Err(BootError::GuardPageMapped),
    }

    check_r5_required_exec_translations(elf, pt_loads)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_r5_boot_layout_valid();
    }
    check_exec_leaves_covered_by_layout(&leaves_buf, counters.leaf_count, &R5_BOOT_LAYOUT)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_va_in_layout_exec_pages(R5_BOOT_LAYOUT, va)
        implies match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
            SpecWalkOutcome::Mapped(tr) =>
                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
            _ => false,
        } by {
            lemma_r5_boot_layout_equiv_r5_exec(va);
        };
        lemma_exact_exec_page_closure(
            elf@,
            R5_PML4_VADDR as int,
            R5_BOOT_LAYOUT,
            leaves_buf@,
            counters.leaf_count as int,
        );
        assert forall|va: u64|
            spec_is_r5_required_exec_va(va)
        implies match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
            SpecWalkOutcome::Mapped(tr) =>
                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
            _ => false,
        } by {
            assert(R5_BOOT_ENTRY <= va && va < R5_BOOT_ENTRY + R5_RX_PAGE_COUNT * PAGE_SIZE);
        };
    }

    Ok(counters)
}

// ============================================================================
// Single-Input Fixed-Profile Production Entry Point
// ============================================================================

/// Audits a complete static bare-metal R5-HW PVH ELF64 image from **only** its
/// raw byte slice `elf`, with zero caller-supplied roots, guards, leaves,
/// predecoded notes, or detached page tables.
///
/// Success (`Ok(facts)`) proves directly about `elf@`:
/// 1. Valid ELF64 LE x86-64 `ET_EXEC` with zero `PT_DYNAMIC`/`PT_INTERP` and zero
///    relocation/dynamic sections; all `PT_LOAD` segments satisfy strict W^X,
///    file bounds, static PVH identity physical placement (`p_paddr == p_vaddr`),
///    and pairwise 4 KiB page- and physical-disjointness.
/// 2. Exactly one applicable Xen `XEN_ELFNOTE_PHYS32_ENTRY` (`PT_NOTE`, type `18`,
///    owner `"Xen\0"`, `descsz == 4`) across all well-formed `PT_NOTE` segments,
///    agreeing with both `e_entry` and fixed `R5_BOOT_ENTRY` (`0x0020_0000`).
/// 3. Every required executable region (`R5_BOOT_ENTRY`, `os_pure_kernel`,
///    `os_blake3_auth`, `os_nvme_queue_exec`, `os_gpu_compositor_exec`) lies inside
///    a file-backed `PF_R | PF_X` (`!PF_W`) `PT_LOAD` segment of `elf@`.
/// 4. Complete 4-level page-table walk from fixed `R5_PML4_VADDR` (`0x0020_f000`)
///    over file-backed table pages never faults (zero non-file-backed tables,
///    zero 1 GiB huge pages, zero reserved PTE encodings) across all `va: u64`.
/// 5. Fixed stack guard page `R5_GUARD_VADDR` (`0x0023_0000..0x0023_1000`) has
///    NO translation (neither 4 KiB nor covering 2 MiB large page).
/// 6. Every required executable byte translates identity-mapped (`pa == va`)
///    with strict effective `R+X` (`!eff_rw && !eff_nx`).
/// 7. Global physical W^X & zero-alias isolation across the entire 64-bit virtual
///    address space: NO writable mapping (2 MiB or 4 KiB) reaches ANY physical
///    byte mapped executable anywhere in the initial embedded page tables.
/// 8. Honest scope: `facts.initial_embedded_mappings_only == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(facts) =>
                spec_elf64_static_pvh_valid(elf@)
                && spec_unique_xen_phys32_entry(elf@, R5_BOOT_ENTRY as u32)
                && spec_e_entry(elf@) == R5_BOOT_ENTRY as int
                && spec_elf_file_backed_rx_range(elf@, R5_BOOT_ENTRY as int, PAGE_SIZE as int)
                && spec_elf_file_backed_rx_range(
                    elf@,
                    R5_PURE_KERNEL_VADDR as int,
                    R5_PURE_KERNEL_LEN as int,
                )
                && spec_elf_file_backed_rx_range(
                    elf@,
                    R5_BLAKE3_AUTH_VADDR as int,
                    R5_BLAKE3_AUTH_LEN as int,
                )
                && spec_elf_file_backed_rx_range(
                    elf@,
                    R5_NVME_VADDR as int,
                    R5_NVME_LEN as int,
                )
                && spec_elf_file_backed_rx_range(
                    elf@,
                    R5_GPU_VADDR as int,
                    R5_GPU_LEN as int,
                )
                && (forall|va: u64|
                    #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va)
                        != SpecWalkOutcome::Fault)
                && (forall|va: u64|
                    R5_GUARD_VADDR <= va && va < R5_GUARD_VADDR + PAGE_SIZE ==>
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va)
                            == SpecWalkOutcome::Unmapped)
                && (forall|va: u64|
                    spec_is_r5_required_exec_va(va) ==>
                        match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                            SpecWalkOutcome::Mapped(tr) =>
                                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                            _ => false,
                        })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            !tr.eff_nx ==> (
                                !tr.is_2m
                                && spec_va_in_layout_exec_pages(R5_BOOT_LAYOUT, va)
                                && tr.paddr == va as int
                                && !tr.eff_rw
                            ),
                        _ => true,
                    })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) {
                        SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx),
                        _ => true,
                    })
                && (forall|va_exec: u64, va_write: u64|
                    match (
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_exec),
                        #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_write),
                    ) {
                        (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) =>
                            (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr,
                        _ => true,
                    })
                && facts.boot_entry_vaddr == R5_BOOT_ENTRY
                && facts.xen_phys32_entry == R5_BOOT_ENTRY as u32
                && facts.pml4_vaddr == R5_PML4_VADDR
                && facts.guard_vaddr == R5_GUARD_VADDR
                && facts.table_pages_visited >= 1u16
                && facts.initial_embedded_mappings_only,
            Err(_) => true,
        },
))]
pub fn audit_r5_boot_image(elf: &[u8]) -> Result<R5BootFacts, BootError> {
    // 1. Parse and validate ELF64 header (`ET_EXEC` required for static PVH).
    let hdr = match parse_elf64_header(elf) {
        Ok(h) => h,
        Err(e) => return Err(BootError::ElfHeaderInvalid(e)),
    };
    if hdr.e_type != ET_EXEC {
        return Err(BootError::NotStaticExecutable);
    }

    // 2. Validate section headers (zero dynamic/relocation sections if present).
    check_static_sections(elf, &hdr)?;

    // 3-4. Collect all `PT_LOAD` PHDRs, forbid `PT_DYNAMIC`/`PT_INTERP`, and validate geometry + PVH placement.
    let empty_seg = PtLoadEntry {
        p_flags: 0,
        p_offset: 0,
        p_vaddr: 0,
        p_paddr: 0,
        p_filesz: 0,
        p_memsz: 0,
    };
    let mut pt_loads_buf: [PtLoadEntry; MAX_PT_LOADS] = [empty_seg; MAX_PT_LOADS];
    let pt_load_count = collect_and_validate_pt_loads(elf, &hdr, &mut pt_loads_buf)?;
    let (pt_loads, _) = pt_loads_buf.split_at(pt_load_count);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pt_loads@ =~= pt_loads_buf@.subrange(0, pt_load_count as int));
    }

    // 5. Require exactly one Xen `XEN_ELFNOTE_PHYS32_ENTRY` note agreeing with `e_entry` and `R5_BOOT_ENTRY`.
    let xen_phys32_entry = find_unique_xen_phys32_note(elf, &hdr)?;
    if (xen_phys32_entry as u64) != hdr.e_entry {
        return Err(BootError::BootEntryNoteMismatch);
    }
    if hdr.e_entry != R5_BOOT_ENTRY {
        return Err(BootError::UnexpectedBootEntry);
    }

    // 6. Verify every required R5 executable region is wholly file-backed in `PF_R | PF_X` (`!PF_W`) `PT_LOAD`.
    require_file_backed_rx_range(
        elf,
        pt_loads,
        R5_BOOT_ENTRY,
        PAGE_SIZE,
    )?;
    require_file_backed_rx_range(
        elf,
        pt_loads,
        R5_PURE_KERNEL_VADDR,
        R5_PURE_KERNEL_LEN,
    )?;
    require_file_backed_rx_range(
        elf,
        pt_loads,
        R5_BLAKE3_AUTH_VADDR,
        R5_BLAKE3_AUTH_LEN,
    )?;
    require_file_backed_rx_range(
        elf,
        pt_loads,
        R5_NVME_VADDR,
        R5_NVME_LEN,
    )?;
    require_file_backed_rx_range(
        elf,
        pt_loads,
        R5_GPU_VADDR,
        R5_GPU_LEN,
    )?;

    // 7-10. Walk initial embedded 4-level page tables, prove global zero-alias W^X,
    //       unmapped guard page `0x0023_0000`, and identity R+X on all required exec bytes.
    let counters = audit_r5_embedded_page_tables(elf, pt_loads)?;

    Ok(R5BootFacts {
        boot_entry_vaddr: R5_BOOT_ENTRY,
        xen_phys32_entry,
        pml4_vaddr: R5_PML4_VADDR,
        guard_vaddr: R5_GUARD_VADDR,
        pt_load_count: if pt_load_count <= u16::MAX as usize { pt_load_count as u16 } else { return Err(BootError::TooManyPtLoadSegments); },
        table_pages_visited: counters.table_pages_visited,
        present_2m_leaves: counters.present_2m_leaves,
        present_4k_leaves: counters.present_4k_leaves,
        exec_leaf_count: counters.exec_leaf_count,
        writable_leaf_count: counters.writable_leaf_count,
        initial_embedded_mappings_only: true,
    })
}

// ============================================================================
// Parameterized Static PVH Boot Layout Validator & Generalized Auditor
// ============================================================================

/// Validates a fixed-capacity [`StaticPvhBootLayout`] descriptor, returning
/// `true` iff it satisfies [`spec_valid_static_pvh_boot_layout`]:
/// - `1 <= active_exec_count <= 8`,
/// - `pml4_vaddr` and `guard_vaddr` are distinct canonical non-null 4 KiB-aligned
///   pages within `[PAGE_SIZE, STATIC_PVH_LOW_RAM_LIMIT)`,
/// - Every active interval is non-empty, non-wrapping within
///   `[PAGE_SIZE, STATIC_PVH_LOW_RAM_LIMIT]`, strictly ordered and pairwise
///   disjoint, and strictly disjoint from `[guard_vaddr, guard_vaddr + 4096)`,
/// - `entry_vaddr` lies inside one of the active executable intervals.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_valid_static_pvh_boot_layout(*layout),
))]
pub fn is_valid_static_pvh_boot_layout(layout: &StaticPvhBootLayout) -> bool {
    if layout.active_exec_count == 0 || layout.active_exec_count > MAX_STATIC_PVH_EXEC_INTERVALS {
        return false;
    }

    let pml4_rem = layout.pml4_vaddr % PAGE_SIZE;
    if layout.pml4_vaddr < PAGE_SIZE
        || pml4_rem != 0
        || layout.pml4_vaddr > STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE
    {
        return false;
    }

    let guard_rem = layout.guard_vaddr % PAGE_SIZE;
    if layout.guard_vaddr < PAGE_SIZE
        || guard_rem != 0
        || layout.guard_vaddr > STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE
    {
        return false;
    }

    if layout.pml4_vaddr == layout.guard_vaddr {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_low_ram_page_aligned_canonical(layout.pml4_vaddr);
        lemma_low_ram_page_aligned_canonical(layout.guard_vaddr);
    }

    let guard_end = layout.guard_vaddr.saturating_add(PAGE_SIZE);
    let count = layout.active_exec_count;
    let mut entry_covered = false;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= count <= MAX_STATIC_PVH_EXEC_INTERVALS,
            count == layout.active_exec_count,
            spec_is_valid_low_ram_page(layout.pml4_vaddr),
            spec_is_valid_low_ram_page(layout.guard_vaddr),
            layout.pml4_vaddr != layout.guard_vaddr,
            guard_end as int == (layout.guard_vaddr as int) + (PAGE_SIZE as int),
            0 <= i <= count,
            forall|k: int|
                0 <= k < i ==> {
                    let iv = #[trigger] layout.exec_intervals@[k];
                    PAGE_SIZE <= iv.start_vaddr
                        && iv.start_vaddr < iv.end_vaddr
                        && iv.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT
                        && spec_interval_disjoint_from_page(iv, layout.guard_vaddr)
                },
            forall|a: int, b: int|
                0 <= a < b < i ==>
                    (#[trigger] layout.exec_intervals@[a]).end_vaddr
                        <= (#[trigger] layout.exec_intervals@[b]).start_vaddr,
            entry_covered <==> (exists|k: int|
                0 <= k < i
                    && #[trigger] spec_va_in_exec_interval(layout.exec_intervals@[k], layout.entry_vaddr)),
        decreases count - i,
    ))]
    while i < count {
        let iv = layout.exec_intervals[i];
        if iv.start_vaddr < PAGE_SIZE
            || iv.start_vaddr >= iv.end_vaddr
            || iv.end_vaddr > STATIC_PVH_LOW_RAM_LIMIT
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_valid_static_pvh_boot_layout(*layout) {
                    let iv_spec = layout.exec_intervals@[i as int];
                    assert(PAGE_SIZE <= iv_spec.start_vaddr
                        && iv_spec.start_vaddr < iv_spec.end_vaddr
                        && iv_spec.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT);
                }
            }
            return false;
        }
        if !(iv.end_vaddr <= layout.guard_vaddr || guard_end <= iv.start_vaddr) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_valid_static_pvh_boot_layout(*layout) {
                    let iv_spec = layout.exec_intervals@[i as int];
                    assert(spec_interval_disjoint_from_page(iv_spec, layout.guard_vaddr));
                }
            }
            return false;
        }
        if i > 0 {
            let prev = layout.exec_intervals[i.saturating_sub(1)];
            if prev.end_vaddr > iv.start_vaddr {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if spec_valid_static_pvh_boot_layout(*layout) {
                        assert(layout.exec_intervals@[(i - 1) as int].end_vaddr
                            <= layout.exec_intervals@[i as int].start_vaddr);
                    }
                }
                return false;
            }
        }
        if iv.start_vaddr <= layout.entry_vaddr && layout.entry_vaddr < iv.end_vaddr {
            entry_covered = true;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_va_in_exec_interval(layout.exec_intervals@[i as int], layout.entry_vaddr));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int|
                0 <= a < b < (i + 1) as int
            implies (#[trigger] layout.exec_intervals@[a]).end_vaddr
                <= (#[trigger] layout.exec_intervals@[b]).start_vaddr by {
                if b == i as int {
                    if a == (i - 1) as int {
                        assert(layout.exec_intervals@[(i - 1) as int].end_vaddr
                            <= layout.exec_intervals@[i as int].start_vaddr);
                    } else {
                        assert(0 <= a < (i - 1) as int);
                        assert(layout.exec_intervals@[a].end_vaddr
                            <= layout.exec_intervals@[(i - 1) as int].start_vaddr);
                        let mid = layout.exec_intervals@[(i - 1) as int];
                        assert(mid.start_vaddr < mid.end_vaddr);
                    }
                }
            };
        }
        i = i.saturating_add(1);
    }

    entry_covered
}

/// Checks that every active executable interval in `layout` is wholly file-backed
/// in a `PF_R | PF_X` (`!PF_W`), `p_paddr == p_vaddr` `PT_LOAD` segment of `elf`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        spec_valid_static_pvh_boot_layout(*layout),
    ensures
        res.is_ok() ==> spec_layout_exec_file_backed_rx(elf@, *layout),
))]
fn check_layout_exec_file_backing(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    layout: &StaticPvhBootLayout,
) -> Result<(), BootError> {
    let count = layout.active_exec_count;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_valid_static_pvh_boot_layout(*layout),
            count == layout.active_exec_count,
            0 <= i <= count,
            forall|k: int|
                0 <= k < i ==> {
                    let iv = #[trigger] layout.exec_intervals@[k];
                    spec_elf_file_backed_rx_range(
                        elf@,
                        iv.start_vaddr as int,
                        (iv.end_vaddr as int) - (iv.start_vaddr as int),
                    )
                },
        decreases count - i,
    ))]
    while i < count {
        let iv = layout.exec_intervals[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let iv_spec = layout.exec_intervals@[i as int];
            assert(iv_spec.start_vaddr < iv_spec.end_vaddr);
        }
        let len = iv.end_vaddr.saturating_sub(iv.start_vaddr);
        require_file_backed_rx_range(elf, pt_loads, iv.start_vaddr, len)?;
        i = i.saturating_add(1);
    }

    Ok(())
}

/// Audits every 4 KiB page covering half-open interval `iv` for identity physical
/// translation (`paddr == va`) and strict effective `R+X` (`!eff_rw && !eff_nx`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        PAGE_SIZE <= iv.start_vaddr,
        iv.start_vaddr < iv.end_vaddr,
        iv.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT,
    ensures
        res.is_ok() ==> (
            forall|va: u64|
                spec_va_in_exec_interval_pages(iv, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    }
        ),
))]
fn check_interval_exec_translations(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    root_paddr: u64,
    iv: ExecInterval,
) -> Result<(), BootError> {
    let first_page: u64 = match (iv.start_vaddr / PAGE_SIZE).checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::RequiredExecMappingInvalid) };
    let last_byte: u64 = iv.end_vaddr.saturating_sub(1);
    let last_page: u64 = match (last_byte / PAGE_SIZE).checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::RequiredExecMappingInvalid) };
    let page_count: u64 = ((last_page.saturating_sub(first_page) / PAGE_SIZE)).saturating_add(1);

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(first_page as int == spec_page_start(iv.start_vaddr as int));
        assert((last_page as int) + (PAGE_SIZE as int)
            == spec_page_end(iv.start_vaddr as int, (iv.end_vaddr as int) - (iv.start_vaddr as int)));
        assert((first_page as int) % (PAGE_SIZE as int) == 0);
        assert((last_page as int) % (PAGE_SIZE as int) == 0);
        assert((first_page as int) + (page_count as int) * (PAGE_SIZE as int)
            == (last_page as int) + (PAGE_SIZE as int));
        assert((last_page as int) + (PAGE_SIZE as int) <= STATIC_PVH_LOW_RAM_LIMIT as int);
    }

    let mut page_idx: u64 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            first_page as int == spec_page_start(iv.start_vaddr as int),
            (last_page as int) + (PAGE_SIZE as int)
                == spec_page_end(iv.start_vaddr as int, (iv.end_vaddr as int) - (iv.start_vaddr as int)),
            (first_page as int) % (PAGE_SIZE as int) == 0,
            (first_page as int) + (page_count as int) * (PAGE_SIZE as int)
                == (last_page as int) + (PAGE_SIZE as int),
            (last_page as int) + (PAGE_SIZE as int) <= STATIC_PVH_LOW_RAM_LIMIT as int,
            0 <= page_idx <= page_count,
            forall|va: u64|
                first_page <= va
                    && (va as int) < (first_page as int) + (page_idx as int) * (PAGE_SIZE as int) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    },
        decreases page_count - page_idx,
    ))]
    while page_idx < page_count {
        let page_va = first_page.saturating_add(match page_idx.checked_mul(PAGE_SIZE) { Some(v) => v, None => return Err(BootError::RequiredExecMappingInvalid) });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((page_va as int) % (PAGE_SIZE as int) == 0);
            assert(page_va < STATIC_PVH_LOW_RAM_LIMIT);
            lemma_low_ram_page_aligned_canonical(page_va);
        }
        let walk = translate_4k_page(elf, pt_loads, root_paddr, page_va)?;
        match walk {
            SinglePageWalk::Mapped {
                pa_base,
                eff_rw,
                eff_nx,
                is_2m: _,
            } => {
                if pa_base != page_va || eff_rw || eff_nx {
                    return Err(BootError::RequiredExecMappingInvalid);
                }
            }
            SinglePageWalk::Unmapped => {
                return Err(BootError::RequiredExecMappingInvalid);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|va: u64|
                first_page <= va
                    && (va as int) < (first_page as int) + ((page_idx + 1) as int) * (PAGE_SIZE as int)
            implies match #[trigger] spec_x86_64_walk_va(elf@, root_paddr as int, va) {
                SpecWalkOutcome::Mapped(tr) =>
                    tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                _ => false,
            } by {
                if va >= page_va {
                    assert(page_va <= va && (va as int) < (page_va as int) + (PAGE_SIZE as int));
                }
            };
        }
        page_idx = page_idx.saturating_add(1);
    }

    Ok(())
}

/// Audits every 4 KiB page covering every active executable interval in `layout`,
/// and lifts per-page identity R+X guarantees to every byte in every active interval.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        spec_valid_static_pvh_boot_layout(*layout),
    ensures
        res.is_ok() ==> (
            (forall|va: u64|
                spec_va_in_layout_exec_pages(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    })
            && (forall|va: u64|
                spec_va_in_layout_exec(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    })
        ),
))]
fn check_layout_exec_translations(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    layout: &StaticPvhBootLayout,
) -> Result<(), BootError> {
    let count = layout.active_exec_count;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_pt_loads_bind_elf(elf@, pt_loads@),
            spec_valid_static_pvh_boot_layout(*layout),
            count == layout.active_exec_count,
            0 <= i <= count,
            forall|k: int, va: u64|
                0 <= k < i
                    && #[trigger] spec_va_in_exec_interval_pages(layout.exec_intervals@[k], va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                        _ => false,
                    },
        decreases count - i,
    ))]
    while i < count {
        let iv = layout.exec_intervals[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let iv_spec = layout.exec_intervals@[i as int];
            assert(PAGE_SIZE <= iv_spec.start_vaddr
                && iv_spec.start_vaddr < iv_spec.end_vaddr
                && iv_spec.end_vaddr <= STATIC_PVH_LOW_RAM_LIMIT);
        }
        check_interval_exec_translations(elf, pt_loads, layout.pml4_vaddr, iv)?;
        i = i.saturating_add(1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|va: u64|
            spec_va_in_layout_exec_pages(*layout, va)
        implies match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
            SpecWalkOutcome::Mapped(tr) =>
                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
            _ => false,
        } by {
            let k = choose|k: int|
                0 <= k < layout.active_exec_count
                    && #[trigger] spec_va_in_exec_interval_pages(layout.exec_intervals@[k], va);
            assert(spec_va_in_exec_interval_pages(layout.exec_intervals@[k], va));
        };

        assert forall|va: u64|
            spec_va_in_layout_exec(*layout, va)
        implies match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
            SpecWalkOutcome::Mapped(tr) =>
                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
            _ => false,
        } by {
            lemma_exec_byte_in_exec_pages(*layout, va);
            assert(spec_va_in_layout_exec_pages(*layout, va));
        };
    }

    Ok(())
}

/// Audits the complete initial embedded 4-level page-table hierarchy from
/// `layout.pml4_vaddr`, proving zero faults, unmapped `layout.guard_vaddr`,
/// identity effective R+X on every covering 4 KiB page and every byte in every
/// active executable interval of `layout`, **exact executable page closure**
/// (every mapped executable translation in the entire 64-bit address space is a
/// 4 KiB identity-mapped R+X page covered by `layout`), direct W^X, and global
/// zero writable aliasing of executable physical memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_pt_loads_bind_elf(elf@, pt_loads@),
        spec_valid_static_pvh_boot_layout(*layout),
    ensures
        match res {
            Ok(counters) =>
                counters.table_pages_visited >= 1u16
                && (forall|va: u64|
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va)
                        != SpecWalkOutcome::Fault)
                && (forall|va: u64|
                    layout.guard_vaddr <= va
                        && (va as int) < (layout.guard_vaddr as int) + (PAGE_SIZE as int) ==>
                        #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va)
                            == SpecWalkOutcome::Unmapped)
                && (forall|va: u64|
                    spec_va_in_layout_exec_pages(*layout, va) ==>
                        match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                            SpecWalkOutcome::Mapped(tr) =>
                                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                            _ => false,
                        })
                && (forall|va: u64|
                    spec_va_in_layout_exec(*layout, va) ==>
                        match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                            SpecWalkOutcome::Mapped(tr) =>
                                tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx,
                            _ => false,
                        })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) =>
                            !tr.eff_nx ==> (
                                !tr.is_2m
                                && spec_va_in_layout_exec_pages(*layout, va)
                                && tr.paddr == va as int
                                && !tr.eff_rw
                            ),
                        _ => true,
                    })
                && (forall|va: u64|
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx),
                        _ => true,
                    })
                && (forall|va_exec: u64, va_write: u64|
                    match (
                        #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_exec),
                        #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_write),
                    ) {
                        (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) =>
                            (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr,
                        _ => true,
                    })
                && (forbid_writable_pt_frames ==> (
                    forall|va: u64|
                        match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                            SpecWalkOutcome::Mapped(tr) =>
                                spec_paddr_in_pt_frame(elf@, layout.pml4_vaddr as int, tr.paddr)
                                    ==> !tr.eff_rw,
                            _ => true,
                        }
                )),
            Err(_) => true,
        },
))]
fn audit_static_pvh_embedded_page_tables(
    elf: &[u8],
    pt_loads: &[PtLoadEntry],
    layout: &StaticPvhBootLayout,
    forbid_writable_pt_frames: bool,
) -> Result<WalkCounters, BootError> {
    let empty_leaf = PhysLeaf {
        va_base: 0,
        pa_base: 0,
        size: PAGE_SIZE,
        eff_rw: false,
        eff_nx: true,
    };
    let mut leaves_buf: [PhysLeaf; MAX_LEAVES] = [empty_leaf; MAX_LEAVES];
    let empty_frame = TableFrameRecord { paddr: 0, level: 0 };
    let mut table_frames: [TableFrameRecord; MAX_TABLE_PAGES as usize] =
        [empty_frame; MAX_TABLE_PAGES as usize];
    let counters = walk_pml4_root(elf, pt_loads, layout.pml4_vaddr, &mut leaves_buf, &mut table_frames)?;

    check_no_writable_exec_aliases(&leaves_buf, counters.leaf_count)?;
    if forbid_writable_pt_frames {
        check_no_writable_page_table_frames(&leaves_buf, counters.leaf_count, &table_frames, counters.table_pages_visited as usize)?;
        #[cfg(verus_keep_ghost)]
        proof! { lemma_global_ro_page_table_frames(elf@, layout.pml4_vaddr as int, leaves_buf@, counters.leaf_count as int, table_frames@, counters.table_pages_visited as int); }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_global_wx_and_zero_writable_alias(
            elf@,
            layout.pml4_vaddr as int,
            leaves_buf@,
            counters.leaf_count as int,
        );
    }

    let guard_walk = translate_4k_page(elf, pt_loads, layout.pml4_vaddr, layout.guard_vaddr)?;
    match guard_walk {
        SinglePageWalk::Unmapped => {}
        SinglePageWalk::Mapped {
            pa_base: _,
            eff_rw: _,
            eff_nx: _,
            is_2m: _,
        } => return Err(BootError::GuardPageMapped),
    }

    check_layout_exec_translations(elf, pt_loads, layout)?;
    check_exec_leaves_covered_by_layout(&leaves_buf, counters.leaf_count, layout)?;

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_exact_exec_page_closure(
            elf@,
            layout.pml4_vaddr as int,
            *layout,
            leaves_buf@,
            counters.leaf_count as int,
        );
    }

    Ok(counters)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(facts) =>
                spec_valid_static_pvh_boot_layout(*layout)
                && spec_elf64_static_pvh_valid(elf@)
                && spec_unique_xen_phys32_entry(elf@, layout.entry_vaddr as u32)
                && spec_e_entry(elf@) == layout.entry_vaddr as int
                && spec_layout_exec_file_backed_rx(elf@, *layout)
                && (forall|va: u64| #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) != SpecWalkOutcome::Fault)
                && (forall|va: u64| layout.guard_vaddr <= va && (va as int) < (layout.guard_vaddr as int) + (PAGE_SIZE as int) ==>
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) == SpecWalkOutcome::Unmapped)
                && (forall|va: u64| spec_va_in_layout_exec_pages(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| spec_va_in_layout_exec(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !tr.eff_nx ==> (!tr.is_2m && spec_va_in_layout_exec_pages(*layout, va) && tr.paddr == va as int && !tr.eff_rw),
                    _ => true,
                })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx), _ => true,
                })
                && (forall|va_exec: u64, va_write: u64| match (
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_exec),
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_write),
                ) { (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr, _ => true })
                && (forbid_writable_pt_frames ==> (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => spec_paddr_in_pt_frame(elf@, layout.pml4_vaddr as int, tr.paddr) ==> !tr.eff_rw, _ => true,
                }))
                && facts.boot_entry_vaddr == layout.entry_vaddr && facts.xen_phys32_entry == layout.entry_vaddr as u32
                && (facts.xen_phys32_entry as u64) == layout.entry_vaddr && facts.pml4_vaddr == layout.pml4_vaddr
                && facts.guard_vaddr == layout.guard_vaddr && facts.table_pages_visited >= 1u16 && facts.initial_embedded_mappings_only,
            Err(_) => true,
        },
))]
fn audit_static_pvh_boot_image_impl(
    elf: &[u8],
    layout: &StaticPvhBootLayout,
    forbid_writable_pt_frames: bool,
) -> Result<R5BootFacts, BootError> {
    if !is_valid_static_pvh_boot_layout(layout) { return Err(BootError::InvalidBootLayout); }
    let hdr = match parse_elf64_header(elf) { Ok(h) => h, Err(e) => return Err(BootError::ElfHeaderInvalid(e)) };
    if hdr.e_type != ET_EXEC { return Err(BootError::NotStaticExecutable); }
    check_static_sections(elf, &hdr)?;
    let empty_seg = PtLoadEntry { p_flags: 0, p_offset: 0, p_vaddr: 0, p_paddr: 0, p_filesz: 0, p_memsz: 0 };
    let mut pt_loads_buf: [PtLoadEntry; MAX_PT_LOADS] = [empty_seg; MAX_PT_LOADS];
    let pt_load_count = collect_and_validate_pt_loads(elf, &hdr, &mut pt_loads_buf)?;
    let (pt_loads, _) = pt_loads_buf.split_at(pt_load_count);
    #[cfg(verus_keep_ghost)]
    proof! { assert(pt_loads@ =~= pt_loads_buf@.subrange(0, pt_load_count as int)); }
    let xen_phys32_entry = find_unique_xen_phys32_note(elf, &hdr)?;
    if (xen_phys32_entry as u64) != hdr.e_entry { return Err(BootError::BootEntryNoteMismatch); }
    if hdr.e_entry != layout.entry_vaddr { return Err(BootError::UnexpectedBootEntry); }
    check_layout_exec_file_backing(elf, pt_loads, layout)?;
    let counters = audit_static_pvh_embedded_page_tables(elf, pt_loads, layout, forbid_writable_pt_frames)?;
    Ok(R5BootFacts {
        boot_entry_vaddr: layout.entry_vaddr,
        xen_phys32_entry,
        pml4_vaddr: layout.pml4_vaddr,
        guard_vaddr: layout.guard_vaddr,
        pt_load_count: if pt_load_count <= u16::MAX as usize { pt_load_count as u16 } else { return Err(BootError::TooManyPtLoadSegments); },
        table_pages_visited: counters.table_pages_visited,
        present_2m_leaves: counters.present_2m_leaves,
        present_4k_leaves: counters.present_4k_leaves,
        exec_leaf_count: counters.exec_leaf_count,
        writable_leaf_count: counters.writable_leaf_count,
        initial_embedded_mappings_only: true,
    })
}

/// Audits a complete static bare-metal PVH ELF64 image against a caller-supplied
/// fixed-capacity [`StaticPvhBootLayout`] descriptor, failing closed on any
/// invalid descriptor, malformed ELF/note, non-file-backed exec interval,
/// mapped guard page, non-identity/non-RX exec page, stray executable mapping
/// outside `layout`, or writable exec alias.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(facts) =>
                spec_valid_static_pvh_boot_layout(*layout)
                && spec_elf64_static_pvh_valid(elf@)
                && spec_unique_xen_phys32_entry(elf@, layout.entry_vaddr as u32)
                && spec_e_entry(elf@) == layout.entry_vaddr as int
                && spec_layout_exec_file_backed_rx(elf@, *layout)
                && (forall|va: u64| #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) != SpecWalkOutcome::Fault)
                && (forall|va: u64| layout.guard_vaddr <= va && (va as int) < (layout.guard_vaddr as int) + (PAGE_SIZE as int) ==>
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) == SpecWalkOutcome::Unmapped)
                && (forall|va: u64| spec_va_in_layout_exec_pages(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| spec_va_in_layout_exec(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !tr.eff_nx ==> (!tr.is_2m && spec_va_in_layout_exec_pages(*layout, va) && tr.paddr == va as int && !tr.eff_rw),
                    _ => true,
                })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx), _ => true,
                })
                && (forall|va_exec: u64, va_write: u64| match (
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_exec),
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_write),
                ) { (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr, _ => true })
                && facts.boot_entry_vaddr == layout.entry_vaddr && facts.xen_phys32_entry == layout.entry_vaddr as u32
                && (facts.xen_phys32_entry as u64) == layout.entry_vaddr && facts.pml4_vaddr == layout.pml4_vaddr
                && facts.guard_vaddr == layout.guard_vaddr && facts.table_pages_visited >= 1u16 && facts.initial_embedded_mappings_only,
            Err(_) => true,
        },
))]
pub fn audit_static_pvh_boot_image(
    elf: &[u8],
    layout: &StaticPvhBootLayout,
) -> Result<R5BootFacts, BootError> {
    audit_static_pvh_boot_image_impl(elf, layout, false)
}

/// Strict immutable-page-table static PVH boot image auditor: enforces EVERY
/// invariant of [`audit_static_pvh_boot_image`] AND rejects any ELF whose
/// initial page tables map ANY visited page-table frame (`PML4`/`PDPT`/`PD`/`PT`)
/// as writable (`BootError::WritablePageTableFrame`), proving `eff_rw == false`
/// for every mapped VA translating to a reachable page-table frame.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(facts) =>
                spec_valid_static_pvh_boot_layout(*layout)
                && spec_elf64_static_pvh_valid(elf@)
                && spec_unique_xen_phys32_entry(elf@, layout.entry_vaddr as u32)
                && spec_e_entry(elf@) == layout.entry_vaddr as int
                && spec_layout_exec_file_backed_rx(elf@, *layout)
                && (forall|va: u64| #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) != SpecWalkOutcome::Fault)
                && (forall|va: u64| layout.guard_vaddr <= va && (va as int) < (layout.guard_vaddr as int) + (PAGE_SIZE as int) ==>
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) == SpecWalkOutcome::Unmapped)
                && (forall|va: u64| spec_va_in_layout_exec_pages(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| spec_va_in_layout_exec(*layout, va) ==>
                    match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                        SpecWalkOutcome::Mapped(tr) => tr.paddr == va as int && !tr.eff_rw && !tr.eff_nx, _ => false,
                    })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !tr.eff_nx ==> (!tr.is_2m && spec_va_in_layout_exec_pages(*layout, va) && tr.paddr == va as int && !tr.eff_rw),
                    _ => true,
                })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => !(tr.eff_rw && !tr.eff_nx), _ => true,
                })
                && (forall|va_exec: u64, va_write: u64| match (
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_exec),
                    #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va_write),
                ) { (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => (!t_exec.eff_nx && t_write.eff_rw) ==> t_exec.paddr != t_write.paddr, _ => true })
                && (forall|va: u64| match #[trigger] spec_x86_64_walk_va(elf@, layout.pml4_vaddr as int, va) {
                    SpecWalkOutcome::Mapped(tr) => spec_paddr_in_pt_frame(elf@, layout.pml4_vaddr as int, tr.paddr) ==> !tr.eff_rw, _ => true,
                })
                && facts.boot_entry_vaddr == layout.entry_vaddr && facts.xen_phys32_entry == layout.entry_vaddr as u32
                && (facts.xen_phys32_entry as u64) == layout.entry_vaddr && facts.pml4_vaddr == layout.pml4_vaddr
                && facts.guard_vaddr == layout.guard_vaddr && facts.table_pages_visited >= 1u16 && facts.initial_embedded_mappings_only,
            Err(_) => true,
        },
))]
pub fn audit_static_pvh_boot_image_strict_ro_pt(
    elf: &[u8],
    layout: &StaticPvhBootLayout,
) -> Result<R5BootFacts, BootError> {
    audit_static_pvh_boot_image_impl(elf, layout, true)
}

// ============================================================================
// Comprehensive Positive & Negative Unit Tests (Compiled Under `cargo test`)
// ============================================================================

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    extern crate std;
    use std::vec;
    use std::vec::Vec;

    use super::*;
    use crate::elf64_loader::{
        ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN, EV_CURRENT,
    };

    const RX_FILE_OFF: usize = 0x1000;
    const RX_SIZE: usize = (R5_RX_PAGE_COUNT as usize) * (PAGE_SIZE as usize); // 0xf000
    const RW_VADDR: u64 = R5_PML4_VADDR; // 0x0020_f000
    const RW_FILE_OFF: usize = RX_FILE_OFF + RX_SIZE; // 0x10000
    const RW_FILESZ: usize = 6 * (PAGE_SIZE as usize); // 0x6000
    const RW_MEMSZ: usize = 38 * (PAGE_SIZE as usize); // 0x26000
    const TOTAL_ELF_SIZE: usize = RW_FILE_OFF + RW_FILESZ; // 90_112 B
    const NOTE_OFF_IN_RX: usize = 0x0f00;
    const NOTE_FILE_OFF: usize = RX_FILE_OFF + NOTE_OFF_IN_RX; // 0x1f00
    const NOTE_VADDR: u64 = R5_BOOT_ENTRY + NOTE_OFF_IN_RX as u64; // 0x0020_0f00

    const PDPT_VADDR: u64 = 0x0021_0000;
    const PD_VADDR: u64 = 0x0021_1000;
    const PT_VADDR: u64 = 0x0021_2000;

    fn w16(buf: &mut [u8], off: usize, v: u16) {
        buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
    }

    fn w32(buf: &mut [u8], off: usize, v: u32) {
        buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }

    fn w64(buf: &mut [u8], off: usize, v: u64) {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }

    /// Builds a realistic R5-HW layout PVH ELF64 fixture matching `pure_noble_os.rs:7828-8018`:
    /// - `PT_LOAD[0]` (`PF_R | PF_X`): `0x0020_0000..0x0020_f000` (15 pages)
    /// - `PT_LOAD[1]` (`PF_R | PF_W`): `0x0020_f000..0x0023_5000` (6 file pages, 38 mem pages)
    /// - `PT_NOTE`: Xen `XEN_ELFNOTE_PHYS32_ENTRY = 0x0020_0000`
    /// - `PML4[0] -> PDPT[0] -> PD[0]` (2 MiB RW+NX `0..2 MiB`), `PD[1] -> PT`
    /// - `PT[0..15]`: R+X (`P=1, RW=0, NX=0`), `PT[15..48]` & `PT[49..53]`: RW+NX, `PT[48]`: `0` (guard)
    fn build_valid_r5_fixture() -> Vec<u8> {
        let mut elf = vec![0u8; TOTAL_ELF_SIZE];

        // ELF64 header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        w16(&mut elf, 16, ET_EXEC);
        w16(&mut elf, 18, EM_X86_64);
        w32(&mut elf, 20, EV_CURRENT as u32);
        w64(&mut elf, 24, R5_BOOT_ENTRY);
        w64(&mut elf, 32, 64);
        w64(&mut elf, 40, 0);
        w16(&mut elf, 52, ELF64_EHDR_SIZE as u16);
        w16(&mut elf, 54, ELF64_PHENTSIZE);
        w16(&mut elf, 56, 3);

        // PHDR[0]: PT_LOAD RX
        let ph0 = 64usize;
        w32(&mut elf, ph0, PT_LOAD);
        w32(&mut elf, ph0 + 4, PF_R | PF_X);
        w64(&mut elf, ph0 + 8, RX_FILE_OFF as u64);
        w64(&mut elf, ph0 + 16, R5_BOOT_ENTRY);
        w64(&mut elf, ph0 + 24, R5_BOOT_ENTRY);
        w64(&mut elf, ph0 + 32, RX_SIZE as u64);
        w64(&mut elf, ph0 + 40, RX_SIZE as u64);
        w64(&mut elf, ph0 + 48, PAGE_SIZE);

        // PHDR[1]: PT_LOAD RW
        let ph1 = ph0 + 56;
        w32(&mut elf, ph1, PT_LOAD);
        w32(&mut elf, ph1 + 4, PF_R | PF_W);
        w64(&mut elf, ph1 + 8, RW_FILE_OFF as u64);
        w64(&mut elf, ph1 + 16, RW_VADDR);
        w64(&mut elf, ph1 + 24, RW_VADDR);
        w64(&mut elf, ph1 + 32, RW_FILESZ as u64);
        w64(&mut elf, ph1 + 40, RW_MEMSZ as u64);
        w64(&mut elf, ph1 + 48, PAGE_SIZE);

        // PHDR[2]: PT_NOTE (Xen PHYS32_ENTRY)
        let ph2 = ph1 + 56;
        w32(&mut elf, ph2, PT_NOTE);
        w32(&mut elf, ph2 + 4, PF_R);
        w64(&mut elf, ph2 + 8, NOTE_FILE_OFF as u64);
        w64(&mut elf, ph2 + 16, NOTE_VADDR);
        w64(&mut elf, ph2 + 24, NOTE_VADDR);
        w64(&mut elf, ph2 + 32, 20);
        w64(&mut elf, ph2 + 40, 20);
        w64(&mut elf, ph2 + 48, 4);

        // Xen note payload
        w32(&mut elf, NOTE_FILE_OFF, 4);
        w32(&mut elf, NOTE_FILE_OFF + 4, 4);
        w32(&mut elf, NOTE_FILE_OFF + 8, XEN_ELFNOTE_PHYS32_ENTRY);
        elf[NOTE_FILE_OFF + 12..NOTE_FILE_OFF + 16].copy_from_slice(b"Xen\0");
        w32(&mut elf, NOTE_FILE_OFF + 16, R5_BOOT_ENTRY as u32);

        // Page 0 of RW: PML4 -> PDPT
        w64(&mut elf, RW_FILE_OFF, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
        // Page 1 of RW: PDPT -> PD
        w64(
            &mut elf,
            RW_FILE_OFF + (PAGE_SIZE as usize),
            PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
        );
        // Page 2 of RW: PD[0] = 2 MiB RW+NX low mapping, PD[1] -> PT
        let pd_foff = RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
        w64(
            &mut elf,
            pd_foff,
            PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX,
        );
        w64(
            &mut elf,
            pd_foff + 8,
            PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
        );
        // Page 3 of RW: 4 KiB PT
        let pt_foff = RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
        for i in 0..15usize {
            let paddr = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            w64(&mut elf, pt_foff + i * 8, paddr | PTE_PRESENT);
        }
        for i in 15..48usize {
            let paddr = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            w64(
                &mut elf,
                pt_foff + i * 8,
                paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
            );
        }
        // PT[48] = 0 (unmapped guard page 0x0023_0000)
        w64(&mut elf, pt_foff + 48 * 8, 0);
        for i in 49..53usize {
            let paddr = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            w64(
                &mut elf,
                pt_foff + i * 8,
                paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
            );
        }

        elf
    }

    #[test]
    fn positive_r5_fixture_passes_with_exact_facts() {
        let elf = build_valid_r5_fixture();
        let facts = audit_r5_boot_image(&elf).expect("valid R5-HW fixture must pass");
        assert_eq!(facts.boot_entry_vaddr, R5_BOOT_ENTRY);
        assert_eq!(facts.xen_phys32_entry, R5_BOOT_ENTRY as u32);
        assert_eq!(facts.pml4_vaddr, R5_PML4_VADDR);
        assert_eq!(facts.guard_vaddr, R5_GUARD_VADDR);
        assert_eq!(facts.pt_load_count, 2);
        assert_eq!(facts.table_pages_visited, 4);
        assert_eq!(facts.present_2m_leaves, 1);
        assert_eq!(facts.present_4k_leaves, 52);
        assert_eq!(facts.exec_leaf_count, 15);
        assert_eq!(facts.writable_leaf_count, 38); // 1 (2 MiB) + 33 (15..48) + 4 (49..53)
        assert!(facts.initial_embedded_mappings_only);
    }

    #[test]
    fn positive_effective_permissions_upper_ro_restricts_leaf_rw() {
        // If PD[1] clears RW=0 while PT[13] (NVMe) sets RW=1, NX=0, effective RW is STILL false!
        // Make PT[15..53] non-writable too (just checking effective permission inheritance).
        let mut elf = build_valid_r5_fixture();
        let pd_foff = RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
        let pt_foff = RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
        // Clear RW on PD[1] -> all 4 KiB leaves under PD[1] become effectively read-only
        w64(&mut elf, pd_foff + 8, PT_VADDR | PTE_PRESENT);
        // Set RW bit on PT[13] (NVMe) while NX=0 -> effective RW = false && true = false!
        w64(
            &mut elf,
            pt_foff + 13 * 8,
            R5_NVME_VADDR | PTE_PRESENT | PTE_WRITABLE,
        );
        let facts = audit_r5_boot_image(&elf).expect("upper-level RW=0 makes leaf effectively R+X");
        assert_eq!(facts.exec_leaf_count, 15);
        assert_eq!(facts.writable_leaf_count, 1); // only PD[0] 2 MiB leaf remains writable
    }

    #[test]
    fn negative_missing_and_duplicate_xen_note_rejected() {
        // Missing Xen note (0 PT_NOTE segments)
        let mut no_note = build_valid_r5_fixture();
        w16(&mut no_note, 56, 2);
        assert_eq!(
            audit_r5_boot_image(&no_note),
            Err(BootError::MissingXenPhys32Note)
        );

        // Wrong owner name -> 0 applicable Xen notes
        let mut wrong_owner = build_valid_r5_fixture();
        wrong_owner[NOTE_FILE_OFF + 12..NOTE_FILE_OFF + 16].copy_from_slice(b"GNU\0");
        assert_eq!(
            audit_r5_boot_image(&wrong_owner),
            Err(BootError::MissingXenPhys32Note)
        );

        // Xen note with descsz != 4 rejected fail-closed
        let mut bad_descsz = build_valid_r5_fixture();
        let ph2 = 64 + 2 * 56;
        w64(&mut bad_descsz, ph2 + 32, 24);
        w64(&mut bad_descsz, ph2 + 40, 24);
        w32(&mut bad_descsz, NOTE_FILE_OFF + 4, 8);
        assert_eq!(
            audit_r5_boot_image(&bad_descsz),
            Err(BootError::InvalidXenNoteDescriptor)
        );

        // Duplicate Xen PHYS32_ENTRY notes concatenated inside one PT_NOTE
        let mut dup_note = build_valid_r5_fixture();
        let ph2 = 64 + 2 * 56;
        w64(&mut dup_note, ph2 + 32, 40);
        w64(&mut dup_note, ph2 + 40, 40);
        w32(&mut dup_note, NOTE_FILE_OFF + 20, 4);
        w32(&mut dup_note, NOTE_FILE_OFF + 24, 4);
        w32(&mut dup_note, NOTE_FILE_OFF + 28, XEN_ELFNOTE_PHYS32_ENTRY);
        dup_note[NOTE_FILE_OFF + 32..NOTE_FILE_OFF + 36].copy_from_slice(b"Xen\0");
        w32(&mut dup_note, NOTE_FILE_OFF + 36, R5_BOOT_ENTRY as u32);
        assert_eq!(
            audit_r5_boot_image(&dup_note),
            Err(BootError::DuplicateXenPhys32Note)
        );
    }

    #[test]
    fn negative_entry_mismatch_and_dynamic_elf_rejected() {
        // e_entry != Xen PHYS32_ENTRY
        let mut mismatch = build_valid_r5_fixture();
        w64(&mut mismatch, 24, R5_BOOT_ENTRY + 0x100);
        assert_eq!(
            audit_r5_boot_image(&mismatch),
            Err(BootError::BootEntryNoteMismatch)
        );

        // Both e_entry and Xen note changed to wrong boot address
        let mut wrong_entry = build_valid_r5_fixture();
        w64(&mut wrong_entry, 24, R5_PURE_KERNEL_VADDR);
        w32(
            &mut wrong_entry,
            NOTE_FILE_OFF + 16,
            R5_PURE_KERNEL_VADDR as u32,
        );
        assert_eq!(
            audit_r5_boot_image(&wrong_entry),
            Err(BootError::UnexpectedBootEntry)
        );

        // ET_DYN rejected
        let mut dyn_elf = build_valid_r5_fixture();
        w16(&mut dyn_elf, 16, ET_DYN);
        assert_eq!(
            audit_r5_boot_image(&dyn_elf),
            Err(BootError::NotStaticExecutable)
        );

        // PT_DYNAMIC rejected
        let mut has_dyn = build_valid_r5_fixture();
        w32(&mut has_dyn, 64 + 2 * 56, PT_DYNAMIC);
        assert_eq!(
            audit_r5_boot_image(&has_dyn),
            Err(BootError::DynamicSegmentForbidden)
        );
    }

    #[test]
    fn negative_guard_page_mapped_4k_and_2m_rejected() {
        // Direct 4 KiB mapping on guard page PT[48] (0x0023_0000)
        let mut guard_4k = build_valid_r5_fixture();
        let pt_foff = RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
        w64(
            &mut guard_4k,
            pt_foff + 48 * 8,
            R5_GUARD_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&guard_4k),
            Err(BootError::GuardPageMapped)
        );

        // Covering 2 MiB mapping at PD[1] (maps 0x0020_0000..0x0040_0000 including guard 0x0023_0000!)
        // Make it R+X (not W+X) so direct W^X passes, proving guard check catches 2 MiB coverage!
        let mut guard_2m = build_valid_r5_fixture();
        let pd_foff = RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
        w64(
            &mut guard_2m,
            pd_foff + 8,
            0x0020_0000 | PTE_PRESENT | PTE_PS,
        );
        assert_eq!(
            audit_r5_boot_image(&guard_2m),
            Err(BootError::GuardPageMapped)
        );
    }

    #[test]
    fn negative_writable_aliases_4k_and_2m_and_wx_leaf_rejected() {
        // Direct W+X leaf on PT[13] (NVMe)
        let mut wx_leaf = build_valid_r5_fixture();
        let pt_foff = RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
        w64(
            &mut wx_leaf,
            pt_foff + 13 * 8,
            R5_NVME_VADDR | PTE_PRESENT | PTE_WRITABLE,
        );
        assert_eq!(
            audit_r5_boot_image(&wx_leaf),
            Err(BootError::DirectWxViolation)
        );

        // 4 KiB writable alias: PT[100] (RW+NX, valid in isolation!) points to physical R5_NVME_VADDR (0x0020_d000)!
        let mut alias_4k = build_valid_r5_fixture();
        w64(
            &mut alias_4k,
            pt_foff + 100 * 8,
            R5_NVME_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&alias_4k),
            Err(BootError::WritableAliasOfExecutablePage)
        );

        // 2 MiB writable alias: PD[0] (RW+NX, valid in isolation!) points to physical 0x0020_0000 (covering all RX)!
        let mut alias_2m = build_valid_r5_fixture();
        let pd_foff = RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
        w64(
            &mut alias_2m,
            pd_foff,
            0x0020_0000 | PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&alias_2m),
            Err(BootError::WritableAliasOfExecutablePage)
        );

        // Second PD[2] 2 MiB writable alias pointing to physical 0x0020_0000!
        let mut alias_pd2 = build_valid_r5_fixture();
        w64(
            &mut alias_pd2,
            pd_foff + 16,
            0x0020_0000 | PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&alias_pd2),
            Err(BootError::WritableAliasOfExecutablePage)
        );
    }

    #[test]
    fn negative_reserved_bits_1gib_non_file_backed_and_upper_nx_rejected() {
        // Reserved bit 51 on a 4 KiB PTE
        let mut res_pte = build_valid_r5_fixture();
        let pt_foff = RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
        w64(
            &mut res_pte,
            pt_foff + 15 * 8,
            R5_PML4_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX | (1u64 << 51),
        );
        assert_eq!(
            audit_r5_boot_image(&res_pte),
            Err(BootError::ReservedPteBits)
        );

        // Reserved low bit 13 on 2 MiB PDE
        let mut res_2m = build_valid_r5_fixture();
        let pd_foff = RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
        w64(
            &mut res_2m,
            pd_foff,
            PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX | (1u64 << 13),
        );
        assert_eq!(
            audit_r5_boot_image(&res_2m),
            Err(BootError::ReservedPteBits)
        );

        // Reserved PS=1 bit on PML4E
        let mut res_pml4 = build_valid_r5_fixture();
        w64(
            &mut res_pml4,
            RW_FILE_OFF,
            PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_PS,
        );
        assert_eq!(
            audit_r5_boot_image(&res_pml4),
            Err(BootError::ReservedPteBits)
        );

        // Unsupported 1 GiB page on PDPTE[1]
        let mut page_1g = build_valid_r5_fixture();
        let pdpt_foff = RW_FILE_OFF + (PAGE_SIZE as usize);
        w64(
            &mut page_1g,
            pdpt_foff + 8,
            0x4000_0000 | PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&page_1g),
            Err(BootError::Unsupported1GibPage)
        );

        // Non-file-backed table page (PD[1] points to BSS page 0x0021_6000 past RW filesz 0x6000)
        let mut bss_table = build_valid_r5_fixture();
        w64(
            &mut bss_table,
            pd_foff + 8,
            0x0021_6000 | PTE_PRESENT | PTE_WRITABLE,
        );
        assert_eq!(
            audit_r5_boot_image(&bss_table),
            Err(BootError::TablePageNotFileBacked)
        );

        // Upper-level NX=1 on PML4[0] breaks effective execute permission of required RX pages
        let mut upper_nx = build_valid_r5_fixture();
        w64(
            &mut upper_nx,
            RW_FILE_OFF,
            PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&upper_nx),
            Err(BootError::RequiredExecMappingInvalid)
        );

        // Non-identity physical mapping for GPU compositor page PT[14]
        let mut non_ident_gpu = build_valid_r5_fixture();
        w64(
            &mut non_ident_gpu,
            pt_foff + 14 * 8,
            0x0025_0000 | PTE_PRESENT,
        );
        assert_eq!(
            audit_r5_boot_image(&non_ident_gpu),
            Err(BootError::RequiredExecMappingInvalid)
        );
    }

    #[test]
    fn positive_non_xen_padded_note_before_xen_note_passes() {
        // Build a PT_NOTE containing a non-Xen note with non-4-multiple namesz=5, descsz=3
        // (12 + align4(5)=8 + align4(3)=4 = 24 B) followed by the unique Xen PHYS32_ENTRY note (20 B) = 44 B.
        let mut elf = build_valid_r5_fixture();
        let ph2 = 64 + 2 * 56;
        w64(&mut elf, ph2 + 32, 44);
        w64(&mut elf, ph2 + 40, 44);

        // First note: owner "NOBL\0" (namesz=5 -> padded 8), desc 3 bytes (padded 4), type=1
        w32(&mut elf, NOTE_FILE_OFF, 5);
        w32(&mut elf, NOTE_FILE_OFF + 4, 3);
        w32(&mut elf, NOTE_FILE_OFF + 8, 1);
        elf[NOTE_FILE_OFF + 12..NOTE_FILE_OFF + 17].copy_from_slice(b"NOBL\0");
        elf[NOTE_FILE_OFF + 20..NOTE_FILE_OFF + 23].copy_from_slice(&[1, 2, 3]);

        // Second note at +24: valid Xen PHYS32_ENTRY
        let xen_off = NOTE_FILE_OFF + 24;
        w32(&mut elf, xen_off, 4);
        w32(&mut elf, xen_off + 4, 4);
        w32(&mut elf, xen_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
        elf[xen_off + 12..xen_off + 16].copy_from_slice(b"Xen\0");
        w32(&mut elf, xen_off + 16, R5_BOOT_ENTRY as u32);

        let facts = audit_r5_boot_image(&elf).expect("padded non-Xen + single Xen note must pass");
        assert_eq!(facts.xen_phys32_entry, R5_BOOT_ENTRY as u32);
        assert!(facts.initial_embedded_mappings_only);
    }

    #[test]
    fn negative_cross_pml4_alias_note_malformed_bss_rx_and_rela_section_rejected() {
        // 1. Cross-PML4 (PML4[1]) writable alias pointing to physical NVMe page 0x0020_d000!
        //    Reuse page 4 (0x0021_3000) as a second PDPT/PD/PT chain:
        //    Actually use page 4 (0x0021_3000) as PDPT2, page 5 (0x0021_4000) as PD2 with a 2 MiB RW+NX leaf at pa=0x0020_0000!
        let mut cross_pml4 = build_valid_r5_fixture();
        let pdpt2_va = 0x0021_3000u64;
        let pd2_va = 0x0021_4000u64;
        let pdpt2_foff = RW_FILE_OFF + 4 * (PAGE_SIZE as usize);
        let pd2_foff = RW_FILE_OFF + 5 * (PAGE_SIZE as usize);
        w64(&mut cross_pml4, RW_FILE_OFF + 8, pdpt2_va | PTE_PRESENT | PTE_WRITABLE);
        w64(&mut cross_pml4, pdpt2_foff, pd2_va | PTE_PRESENT | PTE_WRITABLE);
        w64(
            &mut cross_pml4,
            pd2_foff,
            0x0020_0000 | PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX,
        );
        assert_eq!(
            audit_r5_boot_image(&cross_pml4),
            Err(BootError::WritableAliasOfExecutablePage)
        );

        // 2. Malformed PT_NOTE: p_align != 4
        let mut bad_note_align = build_valid_r5_fixture();
        let ph2 = 64 + 2 * 56;
        w64(&mut bad_note_align, ph2 + 48, 8);
        assert_eq!(
            audit_r5_boot_image(&bad_note_align),
            Err(BootError::MalformedNoteSegment)
        );

        // 3. Malformed PT_NOTE: truncated descriptor (filesz=18 < 20)
        let mut trunc_note = build_valid_r5_fixture();
        w64(&mut trunc_note, ph2 + 32, 18);
        w64(&mut trunc_note, ph2 + 40, 18);
        assert_eq!(
            audit_r5_boot_image(&trunc_note),
            Err(BootError::MalformedNoteSegment)
        );

        // 4. Duplicate Xen notes across TWO separate PT_NOTE program headers
        let mut two_pt_notes = build_valid_r5_fixture();
        w16(&mut two_pt_notes, 56, 4);
        let ph3 = ph2 + 56;
        let ph2_bytes: [u8; 56] = two_pt_notes[ph2..ph2 + 56].try_into().expect("56-byte PHDR");
        two_pt_notes[ph3..ph3 + 56].copy_from_slice(&ph2_bytes);
        assert_eq!(
            audit_r5_boot_image(&two_pt_notes),
            Err(BootError::DuplicateXenPhys32Note)
        );

        // 5. Required RX GPU page in non-file-backed BSS tail of PT_LOAD[0]
        let mut bss_rx = build_valid_r5_fixture();
        let ph0 = 64usize;
        w64(&mut bss_rx, ph0 + 32, 14 * PAGE_SIZE); // filesz = 14 pages, memsz = 15 pages
        assert_eq!(
            audit_r5_boot_image(&bss_rx),
            Err(BootError::RequiredExecNotFileBackedRx)
        );

        // 6. Relocation section header SHT_RELA rejected in static PVH image
        let mut rela_elf = build_valid_r5_fixture();
        let sh_off = rela_elf.len() as u64;
        rela_elf.resize(rela_elf.len() + 64, 0);
        w64(&mut rela_elf, 40, sh_off);
        w16(&mut rela_elf, 58, ELF64_SHENTSIZE);
        w16(&mut rela_elf, 60, 1);
        w32(&mut rela_elf, (sh_off as usize) + 4, SHT_RELA);
        assert_eq!(
            audit_r5_boot_image(&rela_elf),
            Err(BootError::ForbiddenSectionHeader)
        );
    }

    #[test]
    fn positive_static_pvh_r5_boot_layout_matches_legacy_audit() {
        assert!(is_valid_static_pvh_boot_layout(&R5_BOOT_LAYOUT));
        let elf = build_valid_r5_fixture();
        let legacy_facts = audit_r5_boot_image(&elf).expect("legacy R5 audit must pass");
        let param_facts = audit_static_pvh_boot_image(&elf, &R5_BOOT_LAYOUT)
            .expect("parameterized audit with R5_BOOT_LAYOUT must pass");
        assert_eq!(param_facts, legacy_facts);
    }

    #[test]
    fn positive_static_pvh_shifted_composed_layout_with_8_intervals_and_tamper_controls() {
        // Simulate a shifted composed PVH layout (19 RX pages, shifted PML4 & guard,
        // non-page-aligned boot entry, and all 8 active exec intervals).
        const BASE_VA: u64 = 0x0020_0000;
        const RX_PAGES: usize = 19;
        const RX_BYTES: usize = RX_PAGES * (PAGE_SIZE as usize);
        const ENTRY_VA: u64 = BASE_VA + 0x40;
        const COMP_PML4_VA: u64 = BASE_VA + (RX_BYTES as u64); // 0x0021_3000
        const COMP_PDPT_VA: u64 = COMP_PML4_VA + PAGE_SIZE; // 0x0021_4000
        const COMP_PD_VA: u64 = COMP_PML4_VA + 2 * PAGE_SIZE; // 0x0021_5000
        const COMP_PT_VA: u64 = COMP_PML4_VA + 3 * PAGE_SIZE; // 0x0021_6000
        const GUARD_IDX: usize = 52;
        const COMP_GUARD_VA: u64 = BASE_VA + (GUARD_IDX as u64) * PAGE_SIZE; // 0x0023_4000
        const TOTAL_PT_PAGES: usize = 57;
        const COMP_RW_FILE_OFF: usize = RX_FILE_OFF + RX_BYTES;
        const COMP_RW_FILESZ: usize = 4 * (PAGE_SIZE as usize);
        const COMP_RW_MEMSZ: usize = (TOTAL_PT_PAGES - RX_PAGES) * (PAGE_SIZE as usize);
        const COMP_TOTAL_SIZE: usize = COMP_RW_FILE_OFF + COMP_RW_FILESZ;

        let layout = StaticPvhBootLayout {
            entry_vaddr: ENTRY_VA,
            pml4_vaddr: COMP_PML4_VA,
            guard_vaddr: COMP_GUARD_VA,
            active_exec_count: MAX_STATIC_PVH_EXEC_INTERVALS,
            exec_intervals: [
                ExecInterval {
                    start_vaddr: BASE_VA,
                    end_vaddr: BASE_VA + PAGE_SIZE,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + PAGE_SIZE,
                    end_vaddr: BASE_VA + 11 * PAGE_SIZE + 512,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 12 * PAGE_SIZE,
                    end_vaddr: BASE_VA + 12 * PAGE_SIZE + 3800,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 13 * PAGE_SIZE,
                    end_vaddr: BASE_VA + 13 * PAGE_SIZE + 3400,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 14 * PAGE_SIZE,
                    end_vaddr: BASE_VA + 14 * PAGE_SIZE + 4000,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 15 * PAGE_SIZE,
                    end_vaddr: BASE_VA + 16 * PAGE_SIZE + 123,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 17 * PAGE_SIZE + 16,
                    end_vaddr: BASE_VA + 17 * PAGE_SIZE + 2048,
                },
                ExecInterval {
                    start_vaddr: BASE_VA + 18 * PAGE_SIZE,
                    end_vaddr: BASE_VA + 18 * PAGE_SIZE + 3072,
                },
            ],
        };
        assert!(is_valid_static_pvh_boot_layout(&layout));

        let build_composed = || -> Vec<u8> {
            let mut elf = vec![0u8; COMP_TOTAL_SIZE];
            elf[0..4].copy_from_slice(&ELF_MAGIC);
            elf[4] = ELFCLASS64;
            elf[5] = ELFDATA2LSB;
            elf[6] = EV_CURRENT;
            w16(&mut elf, 16, ET_EXEC);
            w16(&mut elf, 18, EM_X86_64);
            w32(&mut elf, 20, EV_CURRENT as u32);
            w64(&mut elf, 24, ENTRY_VA);
            w64(&mut elf, 32, 64);
            w64(&mut elf, 40, 0);
            w16(&mut elf, 52, ELF64_EHDR_SIZE as u16);
            w16(&mut elf, 54, ELF64_PHENTSIZE);
            w16(&mut elf, 56, 3);

            // PHDR[0]: PT_LOAD RX (19 pages)
            let ph0 = 64usize;
            w32(&mut elf, ph0, PT_LOAD);
            w32(&mut elf, ph0 + 4, PF_R | PF_X);
            w64(&mut elf, ph0 + 8, RX_FILE_OFF as u64);
            w64(&mut elf, ph0 + 16, BASE_VA);
            w64(&mut elf, ph0 + 24, BASE_VA);
            w64(&mut elf, ph0 + 32, RX_BYTES as u64);
            w64(&mut elf, ph0 + 40, RX_BYTES as u64);
            w64(&mut elf, ph0 + 48, PAGE_SIZE);

            // PHDR[1]: PT_LOAD RW (page tables + data + guard + stack)
            let ph1 = ph0 + 56;
            w32(&mut elf, ph1, PT_LOAD);
            w32(&mut elf, ph1 + 4, PF_R | PF_W);
            w64(&mut elf, ph1 + 8, COMP_RW_FILE_OFF as u64);
            w64(&mut elf, ph1 + 16, COMP_PML4_VA);
            w64(&mut elf, ph1 + 24, COMP_PML4_VA);
            w64(&mut elf, ph1 + 32, COMP_RW_FILESZ as u64);
            w64(&mut elf, ph1 + 40, COMP_RW_MEMSZ as u64);
            w64(&mut elf, ph1 + 48, PAGE_SIZE);

            // PHDR[2]: PT_NOTE (Xen PHYS32_ENTRY = ENTRY_VA)
            let ph2 = ph1 + 56;
            w32(&mut elf, ph2, PT_NOTE);
            w32(&mut elf, ph2 + 4, PF_R);
            w64(&mut elf, ph2 + 8, NOTE_FILE_OFF as u64);
            w64(&mut elf, ph2 + 16, NOTE_VADDR);
            w64(&mut elf, ph2 + 24, NOTE_VADDR);
            w64(&mut elf, ph2 + 32, 20);
            w64(&mut elf, ph2 + 40, 20);
            w64(&mut elf, ph2 + 48, 4);

            w32(&mut elf, NOTE_FILE_OFF, 4);
            w32(&mut elf, NOTE_FILE_OFF + 4, 4);
            w32(&mut elf, NOTE_FILE_OFF + 8, XEN_ELFNOTE_PHYS32_ENTRY);
            elf[NOTE_FILE_OFF + 12..NOTE_FILE_OFF + 16].copy_from_slice(b"Xen\0");
            w32(&mut elf, NOTE_FILE_OFF + 16, ENTRY_VA as u32);

            // PML4 -> PDPT -> PD -> PT
            w64(&mut elf, COMP_RW_FILE_OFF, COMP_PDPT_VA | PTE_PRESENT | PTE_WRITABLE);
            w64(
                &mut elf,
                COMP_RW_FILE_OFF + (PAGE_SIZE as usize),
                COMP_PD_VA | PTE_PRESENT | PTE_WRITABLE,
            );
            let pd_foff = COMP_RW_FILE_OFF + 2 * (PAGE_SIZE as usize);
            w64(&mut elf, pd_foff, PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX);
            w64(&mut elf, pd_foff + 8, COMP_PT_VA | PTE_PRESENT | PTE_WRITABLE);

            let pt_foff = COMP_RW_FILE_OFF + 3 * (PAGE_SIZE as usize);
            for i in 0..RX_PAGES {
                let paddr = BASE_VA + (i as u64) * PAGE_SIZE;
                w64(&mut elf, pt_foff + i * 8, paddr | PTE_PRESENT);
            }
            for i in RX_PAGES..TOTAL_PT_PAGES {
                if i == GUARD_IDX {
                    w64(&mut elf, pt_foff + i * 8, 0);
                } else {
                    let paddr = BASE_VA + (i as u64) * PAGE_SIZE;
                    w64(
                        &mut elf,
                        pt_foff + i * 8,
                        paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
                    );
                }
            }
            elf
        };

        let elf = build_composed();
        let facts = audit_static_pvh_boot_image(&elf, &layout)
            .expect("valid shifted 8-interval composed layout must pass");
        assert_eq!(facts.boot_entry_vaddr, ENTRY_VA);
        assert_eq!(facts.xen_phys32_entry, ENTRY_VA as u32);
        assert_eq!(facts.pml4_vaddr, COMP_PML4_VA);
        assert_eq!(facts.guard_vaddr, COMP_GUARD_VA);
        assert_eq!(facts.pt_load_count, 2);
        assert_eq!(facts.table_pages_visited, 4);
        assert_eq!(facts.present_2m_leaves, 1);
        assert_eq!(facts.present_4k_leaves, (TOTAL_PT_PAGES - 1) as u16);
        assert_eq!(facts.exec_leaf_count, RX_PAGES as u16);
        assert!(facts.initial_embedded_mappings_only);

        let pt_foff = COMP_RW_FILE_OFF + 3 * (PAGE_SIZE as usize);

        // Tamper 1: map shifted guard page -> GuardPageMapped
        let mut mapped_guard = build_composed();
        w64(
            &mut mapped_guard,
            pt_foff + GUARD_IDX * 8,
            COMP_GUARD_VA | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
        assert_eq!(
            audit_static_pvh_boot_image(&mapped_guard, &layout),
            Err(BootError::GuardPageMapped)
        );

        // Tamper 2: unmap 8th exec interval page (PT[18]) -> RequiredExecMappingInvalid
        let mut unmapped_exec = build_composed();
        w64(&mut unmapped_exec, pt_foff + 18 * 8, 0);
        assert_eq!(
            audit_static_pvh_boot_image(&unmapped_exec, &layout),
            Err(BootError::RequiredExecMappingInvalid)
        );

        // Tamper 3: non-identity mapping on 8th exec interval page -> RequiredExecMappingInvalid
        let mut non_ident = build_composed();
        w64(
            &mut non_ident,
            pt_foff + 18 * 8,
            (BASE_VA + 0x5_0000) | PTE_PRESENT,
        );
        assert_eq!(
            audit_static_pvh_boot_image(&non_ident, &layout),
            Err(BootError::RequiredExecMappingInvalid)
        );

        // Tamper 4: writable alias of 8th exec interval page -> WritableAliasOfExecutablePage
        let mut alias_8th = build_composed();
        w64(
            &mut alias_8th,
            pt_foff + 120 * 8,
            (BASE_VA + 18 * PAGE_SIZE) | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
        assert_eq!(
            audit_static_pvh_boot_image(&alias_8th, &layout),
            Err(BootError::WritableAliasOfExecutablePage)
        );

        // Tamper 5: truncate PT_LOAD[0] filesz below 8th interval -> RequiredExecNotFileBackedRx
        let mut trunc_rx = build_composed();
        w64(&mut trunc_rx, 64 + 32, (18 * PAGE_SIZE) + 1024);
        assert_eq!(
            audit_static_pvh_boot_image(&trunc_rx, &layout),
            Err(BootError::RequiredExecNotFileBackedRx)
        );

        // Tamper 6: layout expects different entry_vaddr -> UnexpectedBootEntry
        let mut wrong_entry_layout = layout;
        wrong_entry_layout.entry_vaddr = BASE_VA;
        assert!(is_valid_static_pvh_boot_layout(&wrong_entry_layout));
        assert_eq!(
            audit_static_pvh_boot_image(&elf, &wrong_entry_layout),
            Err(BootError::UnexpectedBootEntry)
        );
    }

    #[test]
    fn negative_static_pvh_boot_layout_descriptors_rejected() {
        let elf = build_valid_r5_fixture();

        let assert_invalid = |bad: StaticPvhBootLayout| {
            assert!(!is_valid_static_pvh_boot_layout(&bad));
            assert_eq!(
                audit_static_pvh_boot_image(&elf, &bad),
                Err(BootError::InvalidBootLayout)
            );
        };

        // 1. active_exec_count == 0 and > 8
        let mut zero_count = R5_BOOT_LAYOUT;
        zero_count.active_exec_count = 0;
        assert_invalid(zero_count);

        let mut over_count = R5_BOOT_LAYOUT;
        over_count.active_exec_count = MAX_STATIC_PVH_EXEC_INTERVALS + 1;
        assert_invalid(over_count);

        let mut max_count = R5_BOOT_LAYOUT;
        max_count.active_exec_count = usize::MAX;
        assert_invalid(max_count);

        // 2. Unaligned, null, or out-of-bounds pml4_vaddr
        let mut unaligned_pml4_1 = R5_BOOT_LAYOUT;
        unaligned_pml4_1.pml4_vaddr = R5_PML4_VADDR + 1;
        assert_invalid(unaligned_pml4_1);

        let mut unaligned_pml4_half = R5_BOOT_LAYOUT;
        unaligned_pml4_half.pml4_vaddr = R5_PML4_VADDR + 0x800;
        assert_invalid(unaligned_pml4_half);

        let mut null_pml4 = R5_BOOT_LAYOUT;
        null_pml4.pml4_vaddr = 0;
        assert_invalid(null_pml4);

        let mut oob_pml4 = R5_BOOT_LAYOUT;
        oob_pml4.pml4_vaddr = STATIC_PVH_LOW_RAM_LIMIT;
        assert_invalid(oob_pml4);

        let mut non_canon_pml4 = R5_BOOT_LAYOUT;
        non_canon_pml4.pml4_vaddr = 0x0001_0000_0000_0000;
        assert_invalid(non_canon_pml4);

        // 3. Unaligned, null, out-of-bounds, or pml4-colliding guard_vaddr
        let mut unaligned_guard_1 = R5_BOOT_LAYOUT;
        unaligned_guard_1.guard_vaddr = R5_GUARD_VADDR + 1;
        assert_invalid(unaligned_guard_1);

        let mut unaligned_guard_end = R5_BOOT_LAYOUT;
        unaligned_guard_end.guard_vaddr = R5_GUARD_VADDR + 0xfff;
        assert_invalid(unaligned_guard_end);

        let mut null_guard = R5_BOOT_LAYOUT;
        null_guard.guard_vaddr = 0;
        assert_invalid(null_guard);

        let mut oob_guard = R5_BOOT_LAYOUT;
        oob_guard.guard_vaddr = STATIC_PVH_LOW_RAM_LIMIT;
        assert_invalid(oob_guard);

        let mut same_pml4_guard = R5_BOOT_LAYOUT;
        same_pml4_guard.guard_vaddr = same_pml4_guard.pml4_vaddr;
        assert_invalid(same_pml4_guard);

        // 4. Empty, inverted, wrapping, null-page, above-RAM, unsorted, and overlapping intervals
        let mut empty_iv = R5_BOOT_LAYOUT;
        empty_iv.exec_intervals[1] = ExecInterval { start_vaddr: R5_PURE_KERNEL_VADDR, end_vaddr: R5_PURE_KERNEL_VADDR };
        assert_invalid(empty_iv);

        let mut inverted_iv = R5_BOOT_LAYOUT;
        inverted_iv.exec_intervals[1] = ExecInterval { start_vaddr: R5_PURE_KERNEL_VADDR + 0x1000, end_vaddr: R5_PURE_KERNEL_VADDR };
        assert_invalid(inverted_iv);

        let mut wrapping_iv = R5_BOOT_LAYOUT;
        wrapping_iv.exec_intervals[4] = ExecInterval { start_vaddr: u64::MAX - 16, end_vaddr: 16 };
        assert_invalid(wrapping_iv);

        let mut above_ram_iv = R5_BOOT_LAYOUT;
        above_ram_iv.exec_intervals[4] = ExecInterval { start_vaddr: STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE, end_vaddr: STATIC_PVH_LOW_RAM_LIMIT + PAGE_SIZE };
        assert_invalid(above_ram_iv);

        let mut near_u64_max_iv = R5_BOOT_LAYOUT;
        near_u64_max_iv.exec_intervals[4] = ExecInterval { start_vaddr: u64::MAX - PAGE_SIZE, end_vaddr: u64::MAX };
        assert_invalid(near_u64_max_iv);

        let mut null_page_iv = R5_BOOT_LAYOUT;
        null_page_iv.active_exec_count = 1;
        null_page_iv.entry_vaddr = 0x100;
        null_page_iv.exec_intervals[0] = ExecInterval { start_vaddr: 0, end_vaddr: PAGE_SIZE };
        assert_invalid(null_page_iv);

        let mut unsorted_iv = R5_BOOT_LAYOUT;
        unsorted_iv.exec_intervals.swap(2, 3);
        assert_invalid(unsorted_iv);

        let mut overlapping_iv = R5_BOOT_LAYOUT;
        overlapping_iv.exec_intervals[1] = ExecInterval { start_vaddr: R5_BOOT_ENTRY + PAGE_SIZE - 1, end_vaddr: R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN };
        assert_invalid(overlapping_iv);

        // 5. Uncovered entry_vaddr (before intervals, at exclusive end, in gap, in inactive tail)
        let mut entry_before = R5_BOOT_LAYOUT; entry_before.entry_vaddr = R5_BOOT_ENTRY - 1; assert_invalid(entry_before);
        let mut entry_at_end = R5_BOOT_LAYOUT; entry_at_end.entry_vaddr = R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN; assert_invalid(entry_at_end);
        let mut entry_in_gap = R5_BOOT_LAYOUT; entry_in_gap.entry_vaddr = R5_BLAKE3_AUTH_VADDR - 1; assert_invalid(entry_in_gap);
        let mut entry_in_inactive_tail = R5_BOOT_LAYOUT; entry_in_inactive_tail.active_exec_count = 1; entry_in_inactive_tail.entry_vaddr = R5_PURE_KERNEL_VADDR; assert_invalid(entry_in_inactive_tail);

        // 6. Active interval overlapping the 4 KiB guard page [guard_vaddr, guard_vaddr + 4096)
        for (start_vaddr, end_vaddr) in [
            (R5_GUARD_VADDR, R5_GUARD_VADDR + PAGE_SIZE),
            (R5_GUARD_VADDR - 0x100, R5_GUARD_VADDR + 1),
            (R5_GUARD_VADDR + PAGE_SIZE - 1, R5_GUARD_VADDR + 2 * PAGE_SIZE),
            (R5_GUARD_VADDR - PAGE_SIZE, R5_GUARD_VADDR + 2 * PAGE_SIZE),
            (R5_GUARD_VADDR + 0x100, R5_GUARD_VADDR + 0x200),
        ] {
            let mut g = R5_BOOT_LAYOUT;
            g.active_exec_count = 6;
            g.exec_intervals[5] = ExecInterval { start_vaddr, end_vaddr };
            assert_invalid(g);
        }

        // 7. Boundary-adjacent descriptors (disjoint from guard page) MUST be valid
        let mut adj_before_guard = R5_BOOT_LAYOUT;
        adj_before_guard.active_exec_count = 6;
        adj_before_guard.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR - PAGE_SIZE, end_vaddr: R5_GUARD_VADDR };
        assert!(is_valid_static_pvh_boot_layout(&adj_before_guard));

        let mut adj_after_guard = R5_BOOT_LAYOUT;
        adj_after_guard.active_exec_count = 6;
        adj_after_guard.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR + PAGE_SIZE, end_vaddr: R5_GUARD_VADDR + 2 * PAGE_SIZE };
        assert!(is_valid_static_pvh_boot_layout(&adj_after_guard));

        let mut single_active = R5_BOOT_LAYOUT;
        single_active.active_exec_count = 1;
        assert!(is_valid_static_pvh_boot_layout(&single_active));

        let max_ram_layout = StaticPvhBootLayout {
            entry_vaddr: STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE,
            pml4_vaddr: STATIC_PVH_LOW_RAM_LIMIT - 3 * PAGE_SIZE,
            guard_vaddr: STATIC_PVH_LOW_RAM_LIMIT - 2 * PAGE_SIZE,
            active_exec_count: 1,
            exec_intervals: [
                ExecInterval { start_vaddr: STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE, end_vaddr: STATIC_PVH_LOW_RAM_LIMIT },
                EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL,
                EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL,
            ],
        };
        assert!(is_valid_static_pvh_boot_layout(&max_ram_layout));
    }

    #[test]
    fn r5_composed_boot_layout_is_valid_and_audits_exact_pvh_elf() {
        assert!(is_valid_static_pvh_boot_layout(&R5_COMPOSED_BOOT_LAYOUT));

        // Build an exact R5_COMPOSED_BOOT_LAYOUT PVH ELF64 fixture and verify
        // `audit_static_pvh_boot_image(&elf, &R5_COMPOSED_BOOT_LAYOUT)` succeeds and
        // fails closed when the stack guard page is mapped or an RX page becomes writable.
        let rx_pages: usize = R5_COMPOSED_RX_PAGE_COUNT as usize; // 5
        let rx_size: usize = rx_pages * (PAGE_SIZE as usize); // 0x5000
        let rw_filesz: usize = 5 * (PAGE_SIZE as usize); // 0x5000
        let rw_memsz: usize = 26 * (PAGE_SIZE as usize); // 0x1A000
        let rx_file_off: usize = PAGE_SIZE as usize; // 0x1000
        let rw_file_off: usize = rx_file_off + rx_size; // 0x6000
        let rw_vaddr: u64 = R5_COMPOSED_PML4_VADDR; // 0x0020_5000
        let note_file_off: usize = rx_file_off + 0x0f00;
        let note_vaddr: u64 = R5_COMPOSED_BOOT_ENTRY + 0x0f00;

        let mut elf = vec![0u8; rw_file_off + rw_filesz];
        elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&62u16.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[24..32].copy_from_slice(&R5_COMPOSED_BOOT_ENTRY.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&3u16.to_le_bytes());

        // PHDR 0: RX PT_LOAD
        let ph0 = 64usize;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&(rx_file_off as u64).to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&R5_COMPOSED_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&R5_COMPOSED_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // PHDR 1: RW PT_LOAD
        let ph1 = ph0 + 56;
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&(rw_file_off as u64).to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&(rw_filesz as u64).to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&(rw_memsz as u64).to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // PHDR 2: PT_NOTE XEN_ELFNOTE_PHYS32_ENTRY
        let ph2 = ph1 + 56;
        elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
        elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
        elf[ph2 + 8..ph2 + 16].copy_from_slice(&(note_file_off as u64).to_le_bytes());
        elf[ph2 + 16..ph2 + 24].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 24..ph2 + 32].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 32..ph2 + 40].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 40..ph2 + 48].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());

        elf[note_file_off..note_file_off + 4].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 4..note_file_off + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 8..note_file_off + 12]
            .copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
        elf[note_file_off + 12..note_file_off + 16].copy_from_slice(b"Xen\0");
        elf[note_file_off + 16..note_file_off + 20]
            .copy_from_slice(&(R5_COMPOSED_BOOT_ENTRY as u32).to_le_bytes());

        // 4-level W^X page tables at rw_file_off
        let pml4_off = rw_file_off;
        let pdpt_off = rw_file_off + PAGE_SIZE as usize;
        let pd_off = rw_file_off + 2 * (PAGE_SIZE as usize);
        let pt_off = rw_file_off + 3 * (PAGE_SIZE as usize);
        let pdpt_va = R5_COMPOSED_PML4_VADDR + PAGE_SIZE;
        let pd_va = R5_COMPOSED_PML4_VADDR + 2 * PAGE_SIZE;
        let pt_va = R5_COMPOSED_PML4_VADDR + 3 * PAGE_SIZE;

        elf[pml4_off..pml4_off + 8]
            .copy_from_slice(&(pdpt_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        elf[pdpt_off..pdpt_off + 8]
            .copy_from_slice(&(pd_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        elf[pd_off..pd_off + 8]
            .copy_from_slice(&(PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX).to_le_bytes());
        elf[pd_off + 8..pd_off + 16]
            .copy_from_slice(&(pt_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());

        let guard_idx: usize = ((R5_COMPOSED_GUARD_VADDR - R5_COMPOSED_BOOT_ENTRY) / PAGE_SIZE) as usize;
        let total_pages: usize = rx_pages + 26;
        for i in 0..total_pages {
            let paddr = R5_COMPOSED_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            let pte = if i == guard_idx {
                0u64
            } else if i < rx_pages {
                paddr | PTE_PRESENT
            } else {
                paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX
            };
            elf[pt_off + i * 8..pt_off + i * 8 + 8].copy_from_slice(&pte.to_le_bytes());
        }

        let facts = audit_static_pvh_boot_image(&elf, &R5_COMPOSED_BOOT_LAYOUT)
            .expect("R5_COMPOSED_BOOT_LAYOUT PVH ELF must pass Verus-verified static PT audit");
        assert_eq!(facts.boot_entry_vaddr, R5_COMPOSED_BOOT_ENTRY);
        assert_eq!(facts.pml4_vaddr, R5_COMPOSED_PML4_VADDR);
        assert_eq!(facts.guard_vaddr, R5_COMPOSED_GUARD_VADDR);
        assert!(facts.initial_embedded_mappings_only);

        // Negative control 1: mapping the stack guard page MUST fail closed!
        let mut bad_guard = elf.clone();
        bad_guard[pt_off + guard_idx * 8..pt_off + guard_idx * 8 + 8]
            .copy_from_slice(&(R5_COMPOSED_GUARD_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        assert_eq!(
            audit_static_pvh_boot_image(&bad_guard, &R5_COMPOSED_BOOT_LAYOUT),
            Err(BootError::GuardPageMapped)
        );

        // Negative control 2: making an RX page writable MUST fail closed!
        let mut bad_wx = elf.clone();
        bad_wx[pt_off + 8..pt_off + 16]
            .copy_from_slice(&(R5_COMPOSED_ROOT_VADDR | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        assert_eq!(
            audit_static_pvh_boot_image(&bad_wx, &R5_COMPOSED_BOOT_LAYOUT),
            Err(BootError::DirectWxViolation)
        );

        // Negative control 3 (exact exec closure): adding an extra stray read-only executable
        // 4 KiB leaf outside `layout` (P=1, RW=0, NX=0) MUST fail closed!
        let mut stray_ro_exec = elf.clone();
        let stray_idx: usize = total_pages + 4;
        let stray_paddr: u64 = 0x0028_0000;
        stray_ro_exec[pt_off + stray_idx * 8..pt_off + stray_idx * 8 + 8]
            .copy_from_slice(&(stray_paddr | PTE_PRESENT).to_le_bytes());
        assert_eq!(
            audit_static_pvh_boot_image(&stray_ro_exec, &R5_COMPOSED_BOOT_LAYOUT),
            Err(BootError::UnexpectedExecutableMapping)
        );

        // Negative control 4 (exact exec closure): making the low 2 MiB leaf read-only executable
        // (P=1, RW=0, PS=1, NX=0) outside `layout` MUST fail closed!
        let mut stray_2m_exec = elf.clone();
        stray_2m_exec[pd_off..pd_off + 8]
            .copy_from_slice(&(PTE_PRESENT | PTE_PS).to_le_bytes());
        assert_eq!(
            audit_static_pvh_boot_image(&stray_2m_exec, &R5_COMPOSED_BOOT_LAYOUT),
            Err(BootError::UnexpectedExecutableMapping)
        );

        // Negative control 5 (exact exec closure): mapping a stray read-only executable 4 KiB
        // page in the high canonical half (`PML4[256]`) reusing PDPT/PD/PT MUST fail closed!
        let mut high_half_exec = elf;
        high_half_exec[pml4_off + 256 * 8..pml4_off + 256 * 8 + 8]
            .copy_from_slice(&(pdpt_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        assert_eq!(
            audit_static_pvh_boot_image(&high_half_exec, &R5_COMPOSED_BOOT_LAYOUT),
            Err(BootError::UnexpectedExecutableMapping)
        );

        // If `noble-lower` binary is built alongside this test runner (always true in
        // `cargo test --workspace`), build the REAL `--r5-hw-composed` ELF and verify it directly!
        if let Ok(exe) = std::env::current_exe() {
            if let Some(target_profile_dir) = exe.parent().and_then(std::path::Path::parent) {
                let lower_bin = target_profile_dir.join("noble-lower");
                if lower_bin.is_file() {
                    let tmp_elf = std::env::temp_dir().join(std::format!(
                        "noble-pcc-core-r5-composed-audit-{}.elf",
                        std::process::id()
                    ));
                    let out = std::process::Command::new(&lower_bin)
                        .args(["build-pure-noble-os", "--r5-hw-composed", "--out"])
                        .arg(&tmp_elf)
                        .output()
                        .expect("invoke noble-lower build-pure-noble-os --r5-hw-composed");
                    assert!(
                        out.status.success(),
                        "noble-lower build-pure-noble-os --r5-hw-composed failed: {}",
                        std::string::String::from_utf8_lossy(&out.stderr)
                    );
                    let real_elf = std::fs::read(&tmp_elf).expect("read real --r5-hw-composed ELF");
                    let _ = std::fs::remove_file(&tmp_elf);
                    let real_facts =
                        audit_static_pvh_boot_image(&real_elf, &R5_COMPOSED_BOOT_LAYOUT)
                            .expect("REAL --r5-hw-composed ELF MUST pass Verus audit_static_pvh_boot_image");
                    assert_eq!(real_facts.boot_entry_vaddr, R5_COMPOSED_BOOT_ENTRY);
                    assert_eq!(real_facts.pml4_vaddr, R5_COMPOSED_PML4_VADDR);
                    assert_eq!(real_facts.guard_vaddr, R5_COMPOSED_GUARD_VADDR);
                    assert!(real_facts.initial_embedded_mappings_only);
                }
            }
        }
    }

    #[test]
    fn audit_remediation_recursive_pt_user_bit_malformed_xen_slack_and_ro_pt() {
        let layout = R5_BOOT_LAYOUT;
        let rw_foff = 0x0001_0000usize;
        let pml4_foff = rw_foff;
        let pdpt_foff = rw_foff + (PAGE_SIZE as usize);
        let pd_foff = rw_foff + 2 * (PAGE_SIZE as usize);
        let pt_foff = rw_foff + 3 * (PAGE_SIZE as usize);

        // [P1-7] Self-referential recursive PML4 entry (PML4[10] -> PML4) rejected unconditionally.
        let mut rec_pml4 = build_valid_r5_fixture();
        w64(&mut rec_pml4, pml4_foff + 10 * 8, R5_PML4_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX);
        assert_eq!(audit_static_pvh_boot_image(&rec_pml4, &layout), Err(BootError::RecursivePageTableAlias));

        // [P1-7] Cross-level table frame reuse (PD[2] -> PDPT) rejected unconditionally.
        let mut cross_lvl = build_valid_r5_fixture();
        w64(&mut cross_lvl, pd_foff + 2 * 8, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX);
        assert_eq!(audit_static_pvh_boot_image(&cross_lvl, &layout), Err(BootError::RecursivePageTableAlias));

        // [P2-10] PTE_USER rejected at every level (PML4, PDPT, PD, PT).
        for (off, val) in [
            (pml4_foff, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_USER),
            (pdpt_foff, PD_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_USER),
            (pd_foff, PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX | PTE_USER),
            (pt_foff, 0x0020_0000u64 | PTE_PRESENT | PTE_USER),
        ] {
            let mut u = build_valid_r5_fixture();
            w64(&mut u, off, val);
            assert_eq!(audit_static_pvh_boot_image(&u, &layout), Err(BootError::UserPteForbidden));
        }

        // [P2-10] Malformed "Xen" note with namesz != 4 (namesz=3 "Xen" and namesz=5 "Xen\0\0") fails closed.
        let mut xen_namesz3 = build_valid_r5_fixture();
        w32(&mut xen_namesz3, NOTE_FILE_OFF, 3);
        assert_eq!(audit_static_pvh_boot_image(&xen_namesz3, &layout), Err(BootError::InvalidXenNoteDescriptor));

        let mut xen_namesz5 = build_valid_r5_fixture();
        w32(&mut xen_namesz5, NOTE_FILE_OFF, 5);
        w32(&mut xen_namesz5, NOTE_FILE_OFF + 4, 4);
        w32(&mut xen_namesz5, NOTE_FILE_OFF + 8, XEN_ELFNOTE_PHYS32_ENTRY);
        xen_namesz5[NOTE_FILE_OFF + 12..NOTE_FILE_OFF + 17].copy_from_slice(b"Xen\0\0");
        xen_namesz5[NOTE_FILE_OFF + 17..NOTE_FILE_OFF + 20].copy_from_slice(&[0u8; 3]);
        w32(&mut xen_namesz5, NOTE_FILE_OFF + 20, R5_BOOT_ENTRY as u32);
        w64(&mut xen_namesz5, 176 + 32, 24);
        w64(&mut xen_namesz5, 176 + 40, 24);
        assert_eq!(audit_static_pvh_boot_image(&xen_namesz5, &layout), Err(BootError::InvalidXenNoteDescriptor));

        // [P2-10] Mid-page p_filesz exec slack (p_filesz ends mid-page inside an exec page) rejected.
        let mut mid_page_slack = build_valid_r5_fixture();
        let mut half_page_layout = layout;
        half_page_layout.exec_intervals[0] = ExecInterval { start_vaddr: 0x0020_0000, end_vaddr: 0x0020_e800 };
        half_page_layout.active_exec_count = 1;
        w64(&mut mid_page_slack, 64 + 32, 0x0000_e800);
        assert_eq!(audit_static_pvh_boot_image(&mid_page_slack, &half_page_layout), Err(BootError::RequiredExecNotFileBackedRx));

        // [P1-7] Strict immutable-PT audit rejects RW page-table frames and passes when PT[15..19] are RO+NX.
        let standard_r5 = build_valid_r5_fixture();
        assert_eq!(audit_static_pvh_boot_image_strict_ro_pt(&standard_r5, &layout), Err(BootError::WritablePageTableFrame));
        let mut ro_pt_r5 = build_valid_r5_fixture();
        for idx in 15..19usize {
            let paddr = 0x0020_0000u64 + (idx as u64) * PAGE_SIZE;
            w64(&mut ro_pt_r5, pt_foff + idx * 8, paddr | PTE_PRESENT | PTE_NX);
        }
        let ro_facts = audit_static_pvh_boot_image_strict_ro_pt(&ro_pt_r5, &layout)
            .expect("R5 fixture with RO+NX page-table frames must pass strict RO-PT audit");
        assert_eq!(ro_facts.boot_entry_vaddr, R5_BOOT_ENTRY);
        assert_eq!(ro_facts.table_pages_visited, 4);
    }
}
