#![forbid(unsafe_code)]
//! Track 2: Zero-C11 Pure Noble OS Fastpath PVH Image Builder, Verus Boot Audit &
//! Authoritative Loader-View `PF_X` `PT_LOAD` RX Accounting.
//!
//! Embeds:
//! - Audited `367 B` Pure-Rust PVH + 4 KiB W^X + COM1 + poweroff trampoline (`0x0020_0000`)
//! - Lean-proved `os_pure_kernel_step` + 7 callees (`41,571 B`, `0x0020_1000..0x0020_B263`)
//! - Lean-proved `os_virtio_fastpath_exec` (`0x0020_B400..`) compiled directly from
//!   `kernels/os/os_virtio_fastpath.nssa` via `nssa_fast_codegen::compile_store_world_ssa_fast`
//!   with **ZERO** C11 lines, **ZERO** Clang invocations, and **ZERO** `ld.lld` invocations.
//!
//! Verified fail-closed via Verus-verified `noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`
//! AND `audit_static_pvh_boot_image_strict_ro_pt`, with exact loader-view `PT_LOAD` RX byte
//! accounting (Invariant #10) and exhaustive struct destructuring (zero `..` wildcards, Invariant #16).

use noble_pcc_core::pvh_pt_audit::{
    audit_static_pvh_boot_image, audit_static_pvh_boot_image_strict_ro_pt, ExecInterval,
    R5BootFacts, StaticPvhBootLayout, EMPTY_EXEC_INTERVAL,
};
use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use serde::Serialize;

use crate::nssa_fast_codegen::{compile_store_world_ssa_fast, FastCompiledArtifact};
use crate::store_world_emit::ensure_sw as ensure_fastpath;

use super::asm_bridge::assemble_pvh_trampoline;
use super::elf_layout::{
    read_u16_le, read_u32_le, read_u64_le, write_u16_le, write_u32_le, write_u64_le,
};
use super::layout::*;
use super::PureNobleOsCalleeSummary;

/// Embedded canonical `.nssa` source for `os_virtio_fastpath_exec` (`0` lines of C11).
pub const OS_VIRTIO_FASTPATH_SSA: &str =
    include_str!("../../../../kernels/os/os_virtio_fastpath.nssa");

/// Measured unverified C `.text` baseline of the legacy 9-kernel VirtIO C-glue PVH unikernel
/// (`NSSA-3C`, equal `-O2` build: `48,294 B` unverified C executable text).
pub const LEGACY_C_GLUE_UNVERIFIED_RX_BYTES: usize = 48_294;

/// Fixed 1024-byte-aligned entry VA of `os_virtio_fastpath_exec` inside `PT_LOAD[0]` Page 11
/// (`0x0020_B400`, strictly past `os_pure_kernel_step` ending at `0x0020_B263`).
pub const FASTPATH_KERNEL_VADDR: u64 = 0x0020_B400;
pub const FASTPATH_KERNEL_OFFSET_IN_RX: usize = 0xB400;
pub const FASTPATH_MAX_KERNEL_BYTES: usize = RX_LOAD_SIZE - FASTPATH_KERNEL_OFFSET_IN_RX; // 3,072 B

/// Exact pinned byte length of compiled `os_virtio_fastpath_exec`
/// (`NoblePureMicroVmFastpathProof.lean`).
pub const EXPECTED_OS_VIRTIO_FASTPATH_LEN: usize = 1_228;

const _: () = assert!(
    KERNEL_TEXT_OFFSET_IN_RX + EXPECTED_PURE_OS_KERNEL_LEN < FASTPATH_KERNEL_OFFSET_IN_RX,
    "Pure Noble OS kernel must leave non-empty int3 trap-sled slack before fastpath slot"
);
const _: () = assert!(
    FASTPATH_KERNEL_OFFSET_IN_RX + EXPECTED_OS_VIRTIO_FASTPATH_LEN <= RX_LOAD_SIZE,
    "Fastpath kernel must fit inside PT_LOAD[0]"
);

/// Exact pinned raw `.text` BLAKE3 digest of compiled `os_virtio_fastpath_exec`.
pub const EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3: &str =
    "04cc234f3e85aef900e82465819aa3594a517bc15ec0b1803782b102f6ed9cc2";

/// Authoritative loader-view `PF_X` `PT_LOAD` executable-byte accounting (Invariant #10:
/// computed strictly from ELF64 program headers and loaded `PT_LOAD` bytes, never section headers).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct LoaderViewRxAccounting {
    pub pt_load_rx_segments: usize,
    pub pt_load_wx_segments: usize,
    pub section_header_count: u16,
    pub total_pt_load_rx_bytes: usize,
    pub verified_rx_bytes: usize,
    pub unverified_rx_bytes: usize,
    pub pvh_note_bytes: usize,
    pub int3_trap_sled_bytes: usize,
    pub active_code_rx_bytes: usize,
    pub verified_rx_pct: f64,
    pub legacy_c_glue_unverified_rx_bytes: usize,
    pub unverified_rx_reduction_factor: f64,
    pub unverified_rx_bytes_eliminated: usize,
}

/// Complete Pure Noble Fastpath PVH image audit receipt (zero `..` wildcards when hashing/checking).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct PureNobleFastpathAuditReceipt {
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub verified_kernels_count: usize,
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
    pub pure_os_kernel_blake3: String,
    pub fastpath_kernel_blake3: String,
    pub trampoline_blake3: String,
    pub verus_boot_entry_vaddr: u64,
    pub verus_xen_phys32_entry: u32,
    pub verus_pml4_vaddr: u64,
    pub verus_guard_vaddr: u64,
    pub verus_pt_load_count: u16,
    pub verus_table_pages_visited: u16,
    pub verus_present_2m_leaves: u16,
    pub verus_present_4k_leaves: u16,
    pub verus_exec_leaf_count: u16,
    pub verus_writable_leaf_count: u16,
    pub verus_strict_ro_pt_verified: bool,
    pub rx_accounting: LoaderViewRxAccounting,
    pub receipt_blake3: String,
}

/// Complete in-memory Pure Noble Fastpath PVH ELF64 image + verified components + receipt.
#[derive(Clone, Debug)]
pub struct CompiledPureNobleFastpathImage {
    pub elf_bytes: Vec<u8>,
    pub trampoline_bytes: Vec<u8>,
    pub verified_kernel_bytes: Vec<u8>,
    pub fastpath_kernel_bytes: Vec<u8>,
    pub fastpath_frame_bytes: usize,
    pub fastpath_static_stack_bound_bytes: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
    pub boot_facts: R5BootFacts,
    pub receipt: PureNobleFastpathAuditReceipt,
}

/// Deterministic BLAKE3 digest over every field of [`PureNobleFastpathAuditReceipt`] and
/// [`LoaderViewRxAccounting`] using **exhaustive struct destructuring** (ZERO `..` wildcards,
/// Invariant #16: adding any field is an immediate compile error).
pub fn compute_fastpath_receipt_digest(receipt: &PureNobleFastpathAuditReceipt) -> String {
    let PureNobleFastpathAuditReceipt {
        c_lines,
        clang_invocations,
        lld_invocations,
        verified_kernels_count,
        elf_size_bytes,
        ref elf_blake3,
        ref pure_os_kernel_blake3,
        ref fastpath_kernel_blake3,
        ref trampoline_blake3,
        verus_boot_entry_vaddr,
        verus_xen_phys32_entry,
        verus_pml4_vaddr,
        verus_guard_vaddr,
        verus_pt_load_count,
        verus_table_pages_visited,
        verus_present_2m_leaves,
        verus_present_4k_leaves,
        verus_exec_leaf_count,
        verus_writable_leaf_count,
        verus_strict_ro_pt_verified,
        rx_accounting:
            LoaderViewRxAccounting {
                pt_load_rx_segments,
                pt_load_wx_segments,
                section_header_count,
                total_pt_load_rx_bytes,
                verified_rx_bytes,
                unverified_rx_bytes,
                pvh_note_bytes,
                int3_trap_sled_bytes,
                active_code_rx_bytes,
                verified_rx_pct,
                legacy_c_glue_unverified_rx_bytes,
                unverified_rx_reduction_factor,
                unverified_rx_bytes_eliminated,
            },
        receipt_blake3: _,
    } = *receipt;

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-pure-fastpath-receipt/v1\0");
    hasher.update(&(c_lines as u64).to_le_bytes());
    hasher.update(&(clang_invocations as u64).to_le_bytes());
    hasher.update(&(lld_invocations as u64).to_le_bytes());
    hasher.update(&(verified_kernels_count as u64).to_le_bytes());
    hasher.update(&(elf_size_bytes as u64).to_le_bytes());
    hasher.update(elf_blake3.as_bytes());
    hasher.update(b"\0");
    hasher.update(pure_os_kernel_blake3.as_bytes());
    hasher.update(b"\0");
    hasher.update(fastpath_kernel_blake3.as_bytes());
    hasher.update(b"\0");
    hasher.update(trampoline_blake3.as_bytes());
    hasher.update(b"\0");
    hasher.update(&verus_boot_entry_vaddr.to_le_bytes());
    hasher.update(&verus_xen_phys32_entry.to_le_bytes());
    hasher.update(&verus_pml4_vaddr.to_le_bytes());
    hasher.update(&verus_guard_vaddr.to_le_bytes());
    hasher.update(&verus_pt_load_count.to_le_bytes());
    hasher.update(&verus_table_pages_visited.to_le_bytes());
    hasher.update(&verus_present_2m_leaves.to_le_bytes());
    hasher.update(&verus_present_4k_leaves.to_le_bytes());
    hasher.update(&verus_exec_leaf_count.to_le_bytes());
    hasher.update(&verus_writable_leaf_count.to_le_bytes());
    hasher.update(&[u8::from(verus_strict_ro_pt_verified)]);
    hasher.update(&(pt_load_rx_segments as u64).to_le_bytes());
    hasher.update(&(pt_load_wx_segments as u64).to_le_bytes());
    hasher.update(&section_header_count.to_le_bytes());
    hasher.update(&(total_pt_load_rx_bytes as u64).to_le_bytes());
    hasher.update(&(verified_rx_bytes as u64).to_le_bytes());
    hasher.update(&(unverified_rx_bytes as u64).to_le_bytes());
    hasher.update(&(pvh_note_bytes as u64).to_le_bytes());
    hasher.update(&(int3_trap_sled_bytes as u64).to_le_bytes());
    hasher.update(&(active_code_rx_bytes as u64).to_le_bytes());
    hasher.update(&verified_rx_pct.to_bits().to_le_bytes());
    hasher.update(&(legacy_c_glue_unverified_rx_bytes as u64).to_le_bytes());
    hasher.update(&unverified_rx_reduction_factor.to_bits().to_le_bytes());
    hasher.update(&(unverified_rx_bytes_eliminated as u64).to_le_bytes());
    hasher.finalize().to_hex().to_string()
}

fn ensure_rx_region_eq(
    rx_slice: &[u8],
    start: usize,
    expected: &[u8],
    code: &'static str,
    desc: &str,
) -> Result<(), CallError> {
    ensure_fastpath(
        rx_slice.get(start..start + expected.len()) == Some(expected),
        code,
        || format!("PT_LOAD[0] {desc} bytes mismatch"),
    )
}

fn map_fastpath_pt_range(
    rw_segment: &mut [u8],
    pt_off: usize,
    range: std::ops::Range<usize>,
    flags: u64,
) {
    for i in range {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | flags);
    }
}

/// Compile `kernels/os/os_virtio_fastpath.nssa` directly to x86-64 machine bytes via
/// `nssa_fast_codegen::compile_store_world_ssa_fast` (zero C11, zero Clang, zero `ld.lld`).
pub fn compile_os_virtio_fastpath_x86() -> Result<FastCompiledArtifact, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let art = compile_store_world_ssa_fast(OS_VIRTIO_FASTPATH_SSA, &reg)?;
    ensure_fastpath(
        !art.text_bytes.is_empty() && art.text_bytes.len() <= FASTPATH_MAX_KERNEL_BYTES,
        "E_PURE_FASTPATH_SIZE",
        || {
            format!(
                "os_virtio_fastpath_exec compiled size {} B outside 1..={} B",
                art.text_bytes.len(),
                FASTPATH_MAX_KERNEL_BYTES
            )
        },
    )?;
    ensure_fastpath(
        art.text_bytes.last() == Some(&0xC3),
        "E_PURE_FASTPATH_EPILOGUE",
        || "os_virtio_fastpath_exec compiled machine code must terminate in 0xC3 (ret)".to_string(),
    )?;
    ensure_fastpath(
        EXPECTED_OS_VIRTIO_FASTPATH_LEN == 0
            || art.text_bytes.len() == EXPECTED_OS_VIRTIO_FASTPATH_LEN,
        "E_PURE_FASTPATH_LEN_DRIFT",
        || {
            format!(
                "os_virtio_fastpath_exec len {} != pinned Lean-proved {}",
                art.text_bytes.len(),
                EXPECTED_OS_VIRTIO_FASTPATH_LEN
            )
        },
    )?;
    ensure_fastpath(
        EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3.is_empty()
            || art.raw_text_blake3 == EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3,
        "E_PURE_FASTPATH_HASH_DRIFT",
        || {
            format!(
                "os_virtio_fastpath_exec raw_text_blake3 `{}` != pinned `{}`",
                art.raw_text_blake3, EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3
            )
        },
    )?;
    Ok(art)
}

/// Construct the Verus-verified [`StaticPvhBootLayout`] for the Pure Noble Fastpath PVH image.
pub fn fastpath_pvh_boot_layout(fastpath_len: usize) -> StaticPvhBootLayout {
    StaticPvhBootLayout {
        entry_vaddr: RX_LOAD_VADDR,
        pml4_vaddr: PML4_VADDR,
        guard_vaddr: STACK_GUARD_VADDR,
        active_exec_count: 3,
        exec_intervals: [
            ExecInterval {
                start_vaddr: RX_LOAD_VADDR,
                end_vaddr: RX_LOAD_VADDR + PAGE_SIZE as u64,
            },
            ExecInterval {
                start_vaddr: KERNEL_TEXT_VADDR,
                end_vaddr: KERNEL_TEXT_VADDR + EXPECTED_PURE_OS_KERNEL_LEN as u64,
            },
            ExecInterval {
                start_vaddr: FASTPATH_KERNEL_VADDR,
                end_vaddr: FASTPATH_KERNEL_VADDR + fastpath_len as u64,
            },
            EMPTY_EXEC_INTERVAL,
            EMPTY_EXEC_INTERVAL,
            EMPTY_EXEC_INTERVAL,
            EMPTY_EXEC_INTERVAL,
            EMPTY_EXEC_INTERVAL,
        ],
    }
}

/// Populate static 4-level 4 KiB strict W^X + immutable RO-PT page tables and 64-bit GDT.
fn populate_fastpath_strict_ro_pt_and_gdt(rw_segment: &mut [u8]) {
    debug_assert_eq!(rw_segment.len(), RW_LOAD_FILESZ);

    // Page 0 (0x0020_C000): PML4 -> PDPT
    write_u64_le(rw_segment, 0, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 1 (0x0020_D000): PDPT -> PD
    write_u64_le(rw_segment, PAGE_SIZE, PD_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 2 (0x0020_E000): PD
    // Entry 0: 0x0000_0000..0x0020_0000 (2 MiB identity page, RW+NX for PVH boot info)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 0x0020_0000..0x0040_0000 -> 4 KiB PT
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0020_F000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..12 (0x0020_0000..0x0020_C000): strict hardware R+X (P=1, RW=0, NX=0)
    map_fastpath_pt_range(rw_segment, pt_off, 0..12, PTE_PRESENT);
    // Pages 12..16 (0x0020_C000..0x0021_0000): PML4/PDPT/PD/PT mapped strictly RO+NX (P=1, RW=0, NX=1)
    map_fastpath_pt_range(rw_segment, pt_off, 12..16, PTE_PRESENT | PTE_NX);
    // Pages 16..27 (0x0021_0000..0x0021_B000): GDT + os_world + io_buf + reserved RW+NX
    map_fastpath_pt_range(
        rw_segment,
        pt_off,
        16..27,
        PTE_PRESENT | PTE_WRITABLE | PTE_NX,
    );
    // Page 27 (0x0021_B000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + 27 * 8, 0);
    // Pages 28..32 (0x0021_C000..0x0022_0000): 16 KiB Ring-0 stack, strict RW+NX
    map_fastpath_pt_range(
        rw_segment,
        pt_off,
        28..32,
        PTE_PRESENT | PTE_WRITABLE | PTE_NX,
    );

    // Page 4 (0x0021_0000): 64-bit GDT + GDTR descriptor
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, GDT_VADDR);
}

/// Emit the zero-C11 Pure Noble Fastpath PVH ELF64 image directly in pure Rust.
pub fn emit_fastpath_pvh_elf64(
    trampoline: &[u8],
    verified_kernel: &[u8],
    fastpath_kernel: &[u8],
) -> Result<Vec<u8>, CallError> {
    ensure_fastpath(
        trampoline.len() <= MAX_TRAMPOLINE_BYTES && trampoline.len() <= PVH_NOTE_OFFSET_IN_RX,
        "E_PURE_FASTPATH_LAYOUT",
        || format!("trampoline size {} exceeds page-0 budget", trampoline.len()),
    )?;
    ensure_fastpath(
        KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() <= FASTPATH_KERNEL_OFFSET_IN_RX,
        "E_PURE_FASTPATH_LAYOUT",
        || "pure Noble kernel overlaps fastpath kernel slot".to_string(),
    )?;
    ensure_fastpath(
        !fastpath_kernel.is_empty()
            && FASTPATH_KERNEL_OFFSET_IN_RX + fastpath_kernel.len() <= RX_LOAD_SIZE,
        "E_PURE_FASTPATH_LAYOUT",
        || {
            format!(
                "fastpath kernel size {} overflows PT_LOAD[0] ({})",
                fastpath_kernel.len(),
                RX_LOAD_SIZE
            )
        },
    )?;

    let mut elf = vec![0u8; PURE_OS_ELF_TOTAL_BYTES];

    // ELF64 header (pure loader-view: e_shoff = 0, e_shnum = 0)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W)
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // Fill entire RX segment with 0xCC (int3 trap sled)
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xCC);

    // Trampoline at 0x0020_0000
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    // XEN_ELFNOTE_PHYS32_ENTRY at 0x0020_0F00
    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    // Lean-proved os_pure_kernel_step + 7 callees at 0x0020_1000
    let kernel_file_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kernel_file_off..kernel_file_off + verified_kernel.len()].copy_from_slice(verified_kernel);

    // Lean-proved os_virtio_fastpath_exec at 0x0020_B400
    let fp_file_off = rx_start + FASTPATH_KERNEL_OFFSET_IN_RX;
    elf[fp_file_off..fp_file_off + fastpath_kernel.len()].copy_from_slice(fastpath_kernel);

    // Static 4-level W^X + immutable RO-PT page tables + GDT
    let rw_start = RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + RW_LOAD_FILESZ;
    populate_fastpath_strict_ro_pt_and_gdt(&mut elf[rw_start..rw_end]);

    Ok(elf)
}

/// Audit a Pure Noble Fastpath PVH ELF64 image via Verus `audit_static_pvh_boot_image` +
/// `audit_static_pvh_boot_image_strict_ro_pt`, and compute authoritative loader-view `PF_X`
/// `PT_LOAD` RX accounting directly from program headers and loaded bytes (Invariant #10).
pub fn audit_pure_noble_fastpath_pvh_elf(
    elf_bytes: &[u8],
    expected_trampoline: &[u8],
    expected_pure_kernel: &[u8],
    expected_fastpath_kernel: &[u8],
) -> Result<(R5BootFacts, LoaderViewRxAccounting), CallError> {
    ensure_fastpath(
        !expected_trampoline.is_empty() && expected_trampoline.len() <= MAX_TRAMPOLINE_BYTES,
        "E_PURE_FASTPATH_TRAMPOLINE_SIZE",
        || {
            format!(
                "trampoline length {} outside 1..={}",
                expected_trampoline.len(),
                MAX_TRAMPOLINE_BYTES
            )
        },
    )?;
    ensure_fastpath(
        !expected_fastpath_kernel.is_empty()
            && expected_fastpath_kernel.len() <= FASTPATH_MAX_KERNEL_BYTES,
        "E_PURE_FASTPATH_SIZE",
        || {
            format!(
                "fastpath kernel length {} outside 1..={}",
                expected_fastpath_kernel.len(),
                FASTPATH_MAX_KERNEL_BYTES
            )
        },
    )?;
    let layout = fastpath_pvh_boot_layout(expected_fastpath_kernel.len());

    // 1. Verus-verified static PVH ELF64 + 4-level page-table audit (both standard & strict RO-PT).
    let facts = audit_static_pvh_boot_image(elf_bytes, &layout).map_err(|e| {
        CallError::new(
            "E_PURE_FASTPATH_VERUS_AUDIT",
            format!("Verus audit_static_pvh_boot_image failed: {e:?}"),
        )
    })?;
    let strict_facts =
        audit_static_pvh_boot_image_strict_ro_pt(elf_bytes, &layout).map_err(|e| {
            CallError::new(
                "E_PURE_FASTPATH_VERUS_RO_PT",
                format!("Verus audit_static_pvh_boot_image_strict_ro_pt failed: {e:?}"),
            )
        })?;
    ensure_fastpath(
        facts == strict_facts,
        "E_PURE_FASTPATH_VERUS_MISMATCH",
        || "Verus standard and strict RO-PT boot facts diverged".to_string(),
    )?;

    // 2. Recompute authoritative loader-view PF_X PT_LOAD accounting strictly from program headers.
    let e_phoff = read_u64_le(elf_bytes, 32)? as usize;
    let e_shoff = read_u64_le(elf_bytes, 40)?;
    let e_phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let e_phnum = read_u16_le(elf_bytes, 56)? as usize;
    let e_shnum = read_u16_le(elf_bytes, 60)?;
    ensure_fastpath(
        e_shoff == 0 && e_shnum == 0,
        "E_PURE_FASTPATH_SECTIONS",
        || "loader-view PVH ELF must have zero section headers".to_string(),
    )?;

    let mut pt_load_rx_segments = 0usize;
    let mut pt_load_wx_segments = 0usize;
    let mut total_pt_load_rx_bytes = 0usize;
    let mut rx_seg_file_off = 0usize;
    let mut rx_seg_filesz = 0usize;

    for idx in 0..e_phnum {
        let ph =
            e_phoff
                .checked_add(idx.checked_mul(e_phentsize).ok_or_else(|| {
                    CallError::new("E_PURE_FASTPATH_PHDR", "phdr offset overflow")
                })?)
                .ok_or_else(|| CallError::new("E_PURE_FASTPATH_PHDR", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, ph)?;
        let p_flags = read_u32_le(elf_bytes, ph + 4)?;
        let p_offset = read_u64_le(elf_bytes, ph + 8)? as usize;
        let p_filesz = read_u64_le(elf_bytes, ph + 32)? as usize;
        let p_memsz = read_u64_le(elf_bytes, ph + 40)? as usize;

        if p_type == PT_LOAD && (p_flags & PF_X) != 0 {
            if (p_flags & PF_W) != 0 {
                pt_load_wx_segments += 1;
            }
            ensure_fastpath(p_filesz == p_memsz, "E_PURE_FASTPATH_RX_BSS", || {
                "executable PT_LOAD has non-file-backed memsz".to_string()
            })?;
            pt_load_rx_segments += 1;
            total_pt_load_rx_bytes = total_pt_load_rx_bytes
                .checked_add(p_memsz)
                .ok_or_else(|| CallError::new("E_PURE_FASTPATH_RX_OVERFLOW", "RX sum overflow"))?;
            rx_seg_file_off = p_offset;
            rx_seg_filesz = p_filesz;
        }
    }

    ensure_fastpath(
        pt_load_rx_segments == 1 && pt_load_wx_segments == 0,
        "E_PURE_FASTPATH_RX_SEGMENTS",
        || {
            format!(
                "expected 1 RX PT_LOAD and 0 W+X PT_LOADs, got rx={pt_load_rx_segments} wx={pt_load_wx_segments}"
            )
        },
    )?;

    let rx_slice = elf_bytes
        .get(rx_seg_file_off..rx_seg_file_off + rx_seg_filesz)
        .ok_or_else(|| CallError::new("E_PURE_FASTPATH_RX_SLICE", "RX PT_LOAD out of bounds"))?;

    // Partition every single byte of PT_LOAD[0] fail-closed.
    let tramp_end = expected_trampoline.len();
    let note_start = PVH_NOTE_OFFSET_IN_RX;
    let note_end = PVH_NOTE_OFFSET_IN_RX + PVH_NOTE_SIZE;
    let kern_start = KERNEL_TEXT_OFFSET_IN_RX;
    let kern_end = kern_start + expected_pure_kernel.len();
    let fp_start = FASTPATH_KERNEL_OFFSET_IN_RX;
    let fp_end = fp_start + expected_fastpath_kernel.len();

    ensure_rx_region_eq(
        rx_slice,
        0,
        expected_trampoline,
        "E_PURE_FASTPATH_TRAMPOLINE_MISMATCH",
        "trampoline",
    )?;
    ensure_rx_region_eq(
        rx_slice,
        kern_start,
        expected_pure_kernel,
        "E_PURE_FASTPATH_KERNEL_MISMATCH",
        "Pure Noble kernel",
    )?;
    ensure_rx_region_eq(
        rx_slice,
        fp_start,
        expected_fastpath_kernel,
        "E_PURE_FASTPATH_BODY_MISMATCH",
        "os_virtio_fastpath_exec",
    )?;

    // Verify EVERY remaining byte in PT_LOAD[0] is strictly 0xCC (int3 trap sled).
    let slack_ranges = [
        (tramp_end, note_start),
        (note_end, kern_start),
        (kern_end, fp_start),
        (fp_end, rx_slice.len()),
    ];
    let mut int3_trap_sled_bytes = 0usize;
    for (lo, hi) in slack_ranges {
        let slack = rx_slice.get(lo..hi).ok_or_else(|| {
            CallError::new("E_PURE_FASTPATH_SLACK_RANGE", "invalid RX slack range")
        })?;
        if let Some(pos) = slack.iter().position(|&b| b != 0xCC) {
            return Err(CallError::new(
                "E_PURE_FASTPATH_STRAY_RX_BYTE",
                format!(
                    "non-int3 byte 0x{:02x} at RX offset 0x{:x}",
                    slack[pos],
                    lo + pos
                ),
            ));
        }
        int3_trap_sled_bytes += slack.len();
    }

    let verified_rx_bytes = expected_pure_kernel.len() + expected_fastpath_kernel.len();
    let unverified_rx_bytes = expected_trampoline.len();
    let pvh_note_bytes = PVH_NOTE_SIZE;
    let accounted_total =
        verified_rx_bytes + unverified_rx_bytes + pvh_note_bytes + int3_trap_sled_bytes;
    ensure_fastpath(
        accounted_total == total_pt_load_rx_bytes,
        "E_PURE_FASTPATH_ACCOUNTING_GAP",
        || {
            format!(
                "loader-view RX conservation failed: accounted {accounted_total} != PT_LOAD RX {total_pt_load_rx_bytes}"
            )
        },
    )?;

    let active_code_rx_bytes = verified_rx_bytes + unverified_rx_bytes;
    let verified_rx_pct = (verified_rx_bytes as f64) * 100.0 / (active_code_rx_bytes as f64);
    let unverified_rx_reduction_factor =
        (LEGACY_C_GLUE_UNVERIFIED_RX_BYTES as f64) / (unverified_rx_bytes as f64);
    let unverified_rx_bytes_eliminated =
        LEGACY_C_GLUE_UNVERIFIED_RX_BYTES.saturating_sub(unverified_rx_bytes);

    let accounting = LoaderViewRxAccounting {
        pt_load_rx_segments,
        pt_load_wx_segments,
        section_header_count: e_shnum,
        total_pt_load_rx_bytes,
        verified_rx_bytes,
        unverified_rx_bytes,
        pvh_note_bytes,
        int3_trap_sled_bytes,
        active_code_rx_bytes,
        verified_rx_pct,
        legacy_c_glue_unverified_rx_bytes: LEGACY_C_GLUE_UNVERIFIED_RX_BYTES,
        unverified_rx_reduction_factor,
        unverified_rx_bytes_eliminated,
    };

    Ok((facts, accounting))
}

/// Build and Verus-audit the complete zero-C11 Pure Noble Fastpath PVH ELF64 image
/// (`os_pure_kernel_step` + 7 callees + `os_virtio_fastpath_exec` + 367 B PVH trampoline).
pub fn build_pure_noble_fastpath_image() -> Result<CompiledPureNobleFastpathImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, _linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let fp_art = compile_os_virtio_fastpath_x86()?;
    callees.push(PureNobleOsCalleeSummary {
        name: "os_virtio_fastpath".to_string(),
        fn_name: fp_art.fn_name.clone(),
        byte_len: fp_art.text_bytes.len(),
        raw_text_blake3: fp_art.raw_text_blake3.clone(),
    });

    let trampoline_bytes = assemble_pvh_trampoline()?;
    let elf_bytes = emit_fastpath_pvh_elf64(
        &trampoline_bytes,
        &verified_kernel_bytes,
        &fp_art.text_bytes,
    )?;
    let (boot_facts, rx_accounting) = audit_pure_noble_fastpath_pvh_elf(
        &elf_bytes,
        &trampoline_bytes,
        &verified_kernel_bytes,
        &fp_art.text_bytes,
    )?;

    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();
    let trampoline_blake3 = blake3::hash(&trampoline_bytes).to_hex().to_string();

    let mut receipt = PureNobleFastpathAuditReceipt {
        c_lines: 0,
        clang_invocations: 0,
        lld_invocations: 0,
        verified_kernels_count: 9,
        elf_size_bytes: elf_bytes.len(),
        elf_blake3,
        pure_os_kernel_blake3: raw_linked_text_blake3,
        fastpath_kernel_blake3: fp_art.raw_text_blake3,
        trampoline_blake3,
        verus_boot_entry_vaddr: boot_facts.boot_entry_vaddr,
        verus_xen_phys32_entry: boot_facts.xen_phys32_entry,
        verus_pml4_vaddr: boot_facts.pml4_vaddr,
        verus_guard_vaddr: boot_facts.guard_vaddr,
        verus_pt_load_count: boot_facts.pt_load_count,
        verus_table_pages_visited: boot_facts.table_pages_visited,
        verus_present_2m_leaves: boot_facts.present_2m_leaves,
        verus_present_4k_leaves: boot_facts.present_4k_leaves,
        verus_exec_leaf_count: boot_facts.exec_leaf_count,
        verus_writable_leaf_count: boot_facts.writable_leaf_count,
        verus_strict_ro_pt_verified: true,
        rx_accounting,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_fastpath_receipt_digest(&receipt);

    Ok(CompiledPureNobleFastpathImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        fastpath_kernel_bytes: fp_art.text_bytes,
        fastpath_frame_bytes: fp_art.frame_bytes,
        fastpath_static_stack_bound_bytes: fp_art.static_stack_bound_bytes,
        callees,
        boot_facts,
        receipt,
    })
}
