#![forbid(unsafe_code)]
//! NOS-3 Part B: Zero-C11, Zero-Clang, Zero-`ld.lld` Pure Noble PVH OS Linker.
//!
//! Compiles `kernels/os/os_pure_kernel.nssa` and all 7 certified Pure Noble OS `StoreWorld`
//! callees (`os_cap_arena`, `os_shell_parse`, `os_linear_ring`, `os_cafs_engine`,
//! `os_kv_engine`, `os_mesh_proto`, `os_sip_exec`) directly to exact Lean-proved x86-64
//! machine bytes (`41,219 B`, `raw_linked_text_blake3 =
//! c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191`), prepends a tiny
//! pure-Rust x86-64 PVH + 4 KiB hardware W^X + COM1 serial + VM poweroff trampoline
//! (`< 512 B`), and emits a complete, standalone, loader-view-clean PVH ELF64 binary
//! directly in pure Rust — with **ZERO** C11 lines, **ZERO** Clang invocations, and
//! **ZERO** `ld.lld` invocations.
//!
//! Boots natively on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM.

use std::path::{Path, PathBuf};

use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa_with_sw_store, CodeBodySubrange, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore,
};
use noble_ssa::pcc_ssa::bytes_to_hex;
use serde::{Deserialize, Serialize};

use crate::store_world_emit::compile_store_world_ssa_with_sw_store;

// ============================================================================
// Embedded Pure Noble SSA OS Kernel Sources (0 lines of C11!)
// ============================================================================

const OS_CAP_ARENA_SSA: &str = include_str!("../../../kernels/os/os_cap_arena.nssa");
const OS_SHELL_PARSE_SSA: &str = include_str!("../../../kernels/os/os_shell_parse.nssa");
const OS_LINEAR_RING_SSA: &str = include_str!("../../../kernels/os/os_linear_ring.nssa");
const OS_CAFS_ENGINE_SSA: &str = include_str!("../../../kernels/os/os_cafs_engine.nssa");
const OS_KV_ENGINE_SSA: &str = include_str!("../../../kernels/os/os_kv_engine.nssa");
const OS_MESH_PROTO_SSA: &str = include_str!("../../../kernels/os/os_mesh_proto.nssa");
const OS_SIP_EXEC_SSA: &str = include_str!("../../../kernels/os/os_sip_exec.nssa");
const OS_PURE_KERNEL_SSA: &str = include_str!("../../../kernels/os/os_pure_kernel.nssa");
const OS_NET_FRAME_SSA: &str = include_str!("../../../kernels/os/os_net_frame.nssa");
const OS_VIRTIO_BLK_RING_SSA: &str = include_str!("../../../kernels/os/os_virtio_blk_ring.nssa");

const PURE_OS_CALLEE_SOURCES: [(&str, &str); 7] = [
    ("os_cap_arena", OS_CAP_ARENA_SSA),
    ("os_shell_parse", OS_SHELL_PARSE_SSA),
    ("os_linear_ring", OS_LINEAR_RING_SSA),
    ("os_cafs_engine", OS_CAFS_ENGINE_SSA),
    ("os_kv_engine", OS_KV_ENGINE_SSA),
    ("os_mesh_proto", OS_MESH_PROTO_SSA),
    ("os_sip_exec", OS_SIP_EXEC_SSA),
];

/// Exact byte length of the Lean-proved Pure Noble OS linked kernel (`os_pure_kernel_step` + 7 callees).
pub const EXPECTED_PURE_OS_KERNEL_LEN: usize = 41_219;

/// Exact BLAKE3 digest of the Lean-proved Pure Noble OS linked `.text` bytes (`NOS-3 Part A`).
pub const EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3: &str =
    "c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_net_frame_exec` (`NOS-2 Part A`).
pub const EXPECTED_OS_NET_FRAME_LEN: usize = 3_797;
pub const EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3: &str =
    "066bd3898b653fc3c6da1086edcbb1a3a898aafed90f7c8210b907ed9a74d92d";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_virtio_blk_ring_exec` (`NOS-2 Part A`).
pub const EXPECTED_OS_VIRTIO_BLK_RING_LEN: usize = 3_428;
pub const EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3: &str =
    "bf77bebfa233c9f225bf4484e2d37614e70ba35e7df2763c845ec780c5f5e708";

/// Combined Lean-proved machine-code bytes in NOS-4 (`41,219 + 3,797 + 3,428 = 48,444 B`, 10 kernels).
pub const EXPECTED_NOS4_VERIFIED_BYTES: usize =
    EXPECTED_PURE_OS_KERNEL_LEN + EXPECTED_OS_NET_FRAME_LEN + EXPECTED_OS_VIRTIO_BLK_RING_LEN;

/// Maximum permitted raw trampoline size in bytes (NOS-3).
pub const MAX_TRAMPOLINE_BYTES: usize = 511;

/// Maximum permitted raw hardware-bridge trampoline size in bytes (NOS-4: IDT + VirtIO-blk + VirtIO-net).
pub const MAX_NOS4_TRAMPOLINE_BYTES: usize = 2_500;

/// Number of 64-bit IDT exception vectors wired in NOS-4 (`0..31`).
pub const NOS4_IDT_VECTORS: usize = 32;

// ============================================================================
// Fixed 4 KiB Page-Aligned Hardware W^X Memory Map
// ============================================================================

pub const PAGE_SIZE: usize = 4096;

/// `PT_LOAD[0]` (`PF_R | PF_X`): 12 pages = 49,152 B (`0x0020_0000..0x0020_C000`).
pub const RX_LOAD_VADDR: u64 = 0x0020_0000;
pub const RX_LOAD_FILE_OFFSET: u64 = 0x0000_1000;
pub const RX_LOAD_PAGES: usize = 12;
pub const RX_LOAD_SIZE: usize = RX_LOAD_PAGES * PAGE_SIZE; // 49,152 B

/// Entry point of the Lean-proved 41,219 B Pure Noble OS kernel inside `PT_LOAD[0]`.
pub const KERNEL_TEXT_VADDR: u64 = 0x0020_1000;
pub const KERNEL_TEXT_OFFSET_IN_RX: usize = PAGE_SIZE;

/// `XEN_ELFNOTE_PHYS32_ENTRY` placement inside Page 0 of `PT_LOAD[0]` (well past trampoline).
pub const PVH_NOTE_OFFSET_IN_RX: usize = 0x0F00;
pub const PVH_NOTE_VADDR: u64 = RX_LOAD_VADDR + PVH_NOTE_OFFSET_IN_RX as u64;
pub const PVH_NOTE_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + PVH_NOTE_OFFSET_IN_RX as u64;
pub const PVH_NOTE_SIZE: usize = 20;

/// `PT_LOAD[1]` (`PF_R | PF_W`, non-executable `NX`):
/// - `0x0020_C000..0x0021_0000` (4 pages): Static 4-level 4 KiB W^X page tables (`PML4`, `PDPT`, `PD`, `PT`)
/// - `0x0021_0000..0x0021_1000` (1 page):  64-bit GDT + GDTR descriptor
/// - `0x0021_1000..0x0021_5000` (4 pages): `os_world` (16,384 B zero-initialized)
/// - `0x0021_5000..0x0021_6000` (1 page):  `io_buf` (4,096 B page, 1,024 B used)
/// - `0x0021_6000..0x0021_B000` (5 pages): Reserved RW+NX region
/// - `0x0021_B000..0x0021_C000` (1 page):  UNMAPPED (`P=0`) hardware stack guard page
/// - `0x0021_C000..0x0022_0000` (4 pages): 16 KiB Ring-0 stack (`rsp` starts at `0x0022_0000`)
pub const RW_LOAD_VADDR: u64 = 0x0020_C000;
pub const RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + RX_LOAD_SIZE as u64; // 0x0000_D000
pub const RW_LOAD_FILE_PAGES: usize = 5; // 4 page-table pages + 1 GDT page
pub const RW_LOAD_FILESZ: usize = RW_LOAD_FILE_PAGES * PAGE_SIZE; // 20,480 B
pub const RW_LOAD_MEM_PAGES: usize = 20; // 0x0020_C000..0x0022_0000
pub const RW_LOAD_MEMSZ: usize = RW_LOAD_MEM_PAGES * PAGE_SIZE; // 81,920 B

pub const PML4_VADDR: u64 = 0x0020_C000;
pub const PDPT_VADDR: u64 = 0x0020_D000;
pub const PD_VADDR: u64 = 0x0020_E000;
pub const PT_VADDR: u64 = 0x0020_F000;
pub const GDT_VADDR: u64 = 0x0021_0000;
pub const GDTR_VADDR: u64 = 0x0021_0018;
pub const OS_WORLD_VADDR: u64 = 0x0021_1000;
pub const IO_BUF_VADDR: u64 = 0x0021_5000;
pub const STACK_GUARD_VADDR: u64 = 0x0021_B000;
pub const STACK_TOP_VADDR: u64 = 0x0022_0000;

/// Total emitted ELF64 file size (NOS-3): `0x1000 + 0xC000 + 0x5000 = 0x12000` (`73,728 B`).
pub const PURE_OS_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + RX_LOAD_SIZE + RW_LOAD_FILESZ;

// ============================================================================
// NOS-4 Fixed 4 KiB Page-Aligned Hardware W^X Memory Map (10 Kernels + VirtIO + IDT)
// ============================================================================

/// NOS-4 `PT_LOAD[0]` (`PF_R | PF_X`): 14 pages = 57,344 B (`0x0020_0000..0x0020_E000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust PVH + W^X + 64-bit IDT + VirtIO-blk/net trampoline + XEN note at `+0x0F00`
/// - Pages 1..12 (`0x0020_1000..0x0020_C000`): Lean-proved `os_pure_kernel_step` + 7 callees (`41,219 B`)
/// - Page 12 (`0x0020_C000..0x0020_D000`): Lean-proved `os_net_frame_exec` (`3,797 B`)
/// - Page 13 (`0x0020_D000..0x0020_E000`): Lean-proved `os_virtio_blk_ring_exec` (`3,428 B`)
pub const NOS4_RX_LOAD_PAGES: usize = 14;
pub const NOS4_RX_LOAD_SIZE: usize = NOS4_RX_LOAD_PAGES * PAGE_SIZE; // 57,344 B
pub const NOS4_NET_FRAME_VADDR: u64 = 0x0020_C000;
pub const NOS4_NET_FRAME_OFFSET_IN_RX: usize = 12 * PAGE_SIZE;
pub const NOS4_BLK_RING_VADDR: u64 = 0x0020_D000;
pub const NOS4_BLK_RING_OFFSET_IN_RX: usize = 13 * PAGE_SIZE;

/// NOS-4 `PT_LOAD[1]` (`PF_R | PF_W`, non-executable `NX`):
/// `0x0020_E000..0x0023_B000` (45 pages = 184,320 B memsz; 5 file-backed pages = 20,480 B filesz).
pub const NOS4_RW_LOAD_VADDR: u64 = 0x0020_E000;
pub const NOS4_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + NOS4_RX_LOAD_SIZE as u64; // 0x0000_F000
pub const NOS4_RW_LOAD_FILE_PAGES: usize = 5; // PML4, PDPT, PD, PT, GDT+IDT
pub const NOS4_RW_LOAD_FILESZ: usize = NOS4_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 20,480 B
pub const NOS4_RW_LOAD_MEM_PAGES: usize = 45; // pages 14..59 (0x0020_E000..0x0023_B000)
pub const NOS4_RW_LOAD_MEMSZ: usize = NOS4_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 184,320 B
pub const NOS4_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + NOS4_RX_LOAD_SIZE + NOS4_RW_LOAD_FILESZ; // 81,920 B

pub const NOS4_PML4_VADDR: u64 = 0x0020_E000;
pub const NOS4_PDPT_VADDR: u64 = 0x0020_F000;
pub const NOS4_PD_VADDR: u64 = 0x0021_0000;
pub const NOS4_PT_VADDR: u64 = 0x0021_1000;
pub const NOS4_GDT_VADDR: u64 = 0x0021_2000;
pub const NOS4_GDTR_VADDR: u64 = 0x0021_2018;
pub const NOS4_IDTR_VADDR: u64 = 0x0021_2028;
pub const NOS4_IDT_VADDR: u64 = 0x0021_2100; // 32 * 16 B = 512 B (0x0021_2100..0x0021_2300)

// BSS zeroed at boot (0x0021_3000..0x0023_6000 = 35 pages = 143,360 B = 17,920 qwords)
pub const NOS4_OS_WORLD_VADDR: u64 = 0x0021_3000; // 16 KiB (cafs_fs at 0x0021_4000)
pub const NOS4_CAFS_VADDR: u64 = 0x0021_4000;
pub const NOS4_IO_BUF_VADDR: u64 = 0x0021_7000; // 4 KiB COM1/kernel I/O mailbox
pub const NOS4_ST_VADDR: u64 = 0x0021_8000; // 4 KiB driver state + scratch
pub const NOS4_MMIO_PT_POOL_VADDR: u64 = 0x0021_9000; // 8 pages (32 KiB) for dynamic 2 MiB MMIO mapping
pub const NOS4_BLK_VQ_STATE_VADDR: u64 = 0x0022_1000; // 4 KiB `%vq` for os_virtio_blk_ring_exec
pub const NOS4_BLK_DESC_VADDR: u64 = 0x0022_2000;
pub const NOS4_BLK_AVAIL_VADDR: u64 = 0x0022_3000;
pub const NOS4_BLK_USED_VADDR: u64 = 0x0022_4000;
pub const NOS4_BLK_BOUNCE_VADDR: u64 = 0x0022_5000; // 4 KiB DMA bounce buffer
pub const NOS4_NET_RX_DESC_VADDR: u64 = 0x0022_6000;
pub const NOS4_NET_RX_AVAIL_VADDR: u64 = 0x0022_7000;
pub const NOS4_NET_RX_USED_VADDR: u64 = 0x0022_8000;
pub const NOS4_NET_TX_DESC_VADDR: u64 = 0x0022_9000;
pub const NOS4_NET_TX_AVAIL_VADDR: u64 = 0x0022_A000;
pub const NOS4_NET_TX_USED_VADDR: u64 = 0x0022_B000;
pub const NOS4_NET_RX_BUFS_VADDR: u64 = 0x0022_C000; // 16 * 2048 B = 32 KiB (8 pages)
pub const NOS4_NET_TX_BUF_VADDR: u64 = 0x0023_4000; // 4 KiB (12 B virtio_net_hdr_v1 + 2048 B frame)
pub const NOS4_NET_PKT_BUF_VADDR: u64 = 0x0023_400C; // 2048 B `%pkt` for os_net_frame_exec (zero-copy TX!)
pub const NOS4_NET_KERNEL_IO_VADDR: u64 = 0x0023_5800; // 1024 B disjoint `%io` for remote mesh dispatch
pub const NOS4_NET_IO_VADDR: u64 = 0x0023_5C00; // 64 B `%io` for os_net_frame_exec
pub const NOS4_STACK_GUARD_PAGE_IDX: usize = 54; // 0x0023_6000 UNMAPPED P=0
pub const NOS4_STACK_GUARD_VADDR: u64 = 0x0023_6000;
pub const NOS4_STACK_TOP_VADDR: u64 = 0x0023_B000; // 16 KiB stack: 0x0023_7000..0x0023_B000

// Offsets inside NOS4_ST_VADDR (accessed via [rbp + disp8] / [rbp + disp32])
const ST_MMIO_PT_NEXT: i8 = 0x00;
const ST_BLK_NOTIFY: i8 = 0x08;
const ST_NET_RX_NOTIFY: i8 = 0x10;
const ST_NET_TX_NOTIFY: i8 = 0x18;
const ST_NET_RX_LAST_USED: i8 = 0x20;
const ST_NET_MAC: i8 = 0x28;
const ST_NET_OUR_IP: i8 = 0x30;
const ST_NET_PEER_IP: i8 = 0x38;
const ST_NET_SEQ: i8 = 0x40;
const ST_NET_REPLY_READY: i8 = 0x48;
const ST_NET_REPLY_OP: i8 = 0x50;
const ST_NET_REPLY_LEN: i8 = 0x58;
const ST_PCI_COMMON: i8 = 0x60;
const ST_PCI_NOTIFY: i8 = 0x68;
const ST_PCI_DEVICE: i8 = 0x70;
const ST_PCI_NOTIFY_MUL: i8 = 0x78;
const ST_BLK_REQ_HDR_OFF: i32 = 0x80; // 16 B (+0x10 = status byte, +0x20 = 64 B io)
const ST_BLK_IO_OFF: i32 = 0xA0; // 64 B
const ST_NET_REPLY_BUF_OFF: i32 = 0x200; // 512 B

const NOS4_VIRTIO_QSZ: u16 = 16;
const NOS4_MESH_UDP_PORT: u16 = 4242;
const NOS4_CAFS_MAGIC: u64 = 0x5346_4143_4C42_4F4E; // "NOBLCAFS" LE
const NOS4_NMSH_MAGIC: u32 = 0x4853_4D4E; // "NMSH" LE
const PTE_PWT_PCD: u64 = (1 << 3) | (1 << 4);

// ELF64 constants
const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_NOTE: u32 = 4;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;
const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;
const XEN_NOTE_OWNER: &[u8; 4] = b"Xen\0";

// x86-64 Page Table Flags
const PTE_PRESENT: u64 = 1 << 0;
const PTE_WRITABLE: u64 = 1 << 1;
const PTE_PS_2M: u64 = 1 << 7;
const PTE_NX: u64 = 1 << 63;

// ============================================================================
// Public Arguments, Receipts & Error Types
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildPureNobleOsArgs {
    pub output_path: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PureNobleOsCalleeSummary {
    pub name: String,
    pub fn_name: String,
    pub byte_len: usize,
    pub raw_text_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PureNobleOsBuildReceipt {
    pub status: String,
    pub built: bool,
    pub output_path: String,
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub trampoline_bytes: usize,
    pub verified_noble_os_bytes: usize,
    pub verified_code_pct: f64,
    pub verified_kernels_count: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
    pub pvh_phys32_entry_hex: String,
    pub kernel_entry_vaddr_hex: String,
    pub wx_enforced: bool,
    pub zero_wx_segments: bool,
    pub stack_guard_unmapped: bool,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

/// Complete in-memory compiled Pure Noble OS image + metadata (before/after disk write).
#[derive(Clone, Debug)]
pub struct CompiledPureNobleOsImage {
    pub elf_bytes: Vec<u8>,
    pub trampoline_bytes: Vec<u8>,
    pub verified_kernel_bytes: Vec<u8>,
    pub net_frame_kernel_bytes: Option<Vec<u8>>,
    pub blk_ring_kernel_bytes: Option<Vec<u8>>,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

// ============================================================================
// 1. Pure Noble SSA Compilation of All 8 Verified OS Kernels
// ============================================================================

fn compile_pure_os_kernel_bytes(
) -> Result<(Vec<u8>, String, String, Vec<PureNobleOsCalleeSummary>), CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut sw_store = StoreWorldCalleeStore::new();
    let mut callee_summaries = Vec::with_capacity(PURE_OS_CALLEE_SOURCES.len());

    for (module_label, src) in PURE_OS_CALLEE_SOURCES {
        let parsed = parse_store_world_ssa_with_sw_store(src, &reg, None)?;
        let art = compile_store_world_ssa_with_sw_store(src, None, None)?;

        let mod_name = format!("PureNobleOs_{}", parsed.fn_name());
        let stmt_digest = blake3::hash(
            format!(
                "pure-noble-os-callee-stmt:{}:{}:{}",
                module_label,
                parsed.ssa_blake3(),
                art.raw_linked_text_blake3
            )
            .as_bytes(),
        )
        .to_hex()
        .to_string();
        let export_digest = blake3::hash(
            format!(
                "pure-noble-os-callee-export:{}:{}",
                module_label, art.raw_linked_text_blake3
            )
            .as_bytes(),
        )
        .to_hex()
        .to_string();
        let sem_digest = blake3::hash(b"pure-noble-os-store-world-sem/v1")
            .to_hex()
            .to_string();

        let rec = StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: parsed.depth(),
                lean_module: mod_name.clone(),
                lean_callee_fn: format!("{mod_name}_callee"),
                lean_contract_theorem: format!("{mod_name}_lifted_contract"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: format!("{mod_name}_lifted_resource_sound"),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(parsed.clone()),
            },
            program: format!("ssa:{}", parsed.fn_name()),
            canonical_name: parsed.fn_name().to_string(),
            depth: parsed.depth(),
            arity: parsed.arity(),
            frame_bytes: parsed.frame_bytes(),
            static_stack_bytes: parsed.static_stack_bound_bytes(),
            isa_required: parsed.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(parsed.ssa_blake3())?,
            stmt_blake3: stmt_digest,
            raw_text_blake3: Blake3Hex::parse(&art.raw_linked_text_blake3)?,
            text_blake3: Blake3Hex::parse(&art.linked_text_blake3)?,
            text_bytes: art.linked_text_bytes.clone(),
            text_hex: bytes_to_hex(&art.linked_text_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_bytes.len() as u64,
            }],
            entry_pre: parsed.entry_pre().clone(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(export_digest),
            semantics_closure_blake3: sem_digest,
            dependency_sw_hashes: Vec::new(),
        };

        callee_summaries.push(PureNobleOsCalleeSummary {
            name: module_label.to_string(),
            fn_name: parsed.fn_name().to_string(),
            byte_len: art.linked_text_bytes.len(),
            raw_text_blake3: art.raw_linked_text_blake3.clone(),
        });

        sw_store.register_record(rec)?;
    }

    let kernel_art =
        compile_store_world_ssa_with_sw_store(OS_PURE_KERNEL_SSA, None, Some(&sw_store))?;

    if kernel_art.linked_text_bytes.len() != EXPECTED_PURE_OS_KERNEL_LEN {
        return Err(CallError::new(
            "E_PURE_OS_KERNEL_LEN_DRIFT",
            format!(
                "compiled os_pure_kernel linked_text_bytes len {} != Lean-proved expected {}",
                kernel_art.linked_text_bytes.len(),
                EXPECTED_PURE_OS_KERNEL_LEN
            ),
        ));
    }
    if kernel_art.raw_linked_text_blake3 != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_KERNEL_HASH_DRIFT",
            format!(
                "compiled os_pure_kernel raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                kernel_art.raw_linked_text_blake3, EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
            ),
        ));
    }

    Ok((
        kernel_art.linked_text_bytes,
        kernel_art.raw_linked_text_blake3,
        kernel_art.linked_text_blake3,
        callee_summaries,
    ))
}

/// Compile and fail-closed BLAKE3-check the two additional Lean-proved NOS-4 Pure Noble SSA
/// hardware/network kernels (`os_net_frame_exec` = 3,797 B, `os_virtio_blk_ring_exec` = 3,428 B).
fn compile_nos4_extra_kernels() -> Result<
    (
        Vec<u8>,
        PureNobleOsCalleeSummary,
        Vec<u8>,
        PureNobleOsCalleeSummary,
    ),
    CallError,
> {
    let net_art = compile_store_world_ssa_with_sw_store(OS_NET_FRAME_SSA, None, None)?;
    if net_art.linked_text_bytes.len() != EXPECTED_OS_NET_FRAME_LEN {
        return Err(CallError::new(
            "E_PURE_OS_NET_FRAME_LEN_DRIFT",
            format!(
                "compiled os_net_frame_exec len {} != Lean-proved expected {}",
                net_art.linked_text_bytes.len(),
                EXPECTED_OS_NET_FRAME_LEN
            ),
        ));
    }
    if net_art.raw_linked_text_blake3 != EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_NET_FRAME_HASH_DRIFT",
            format!(
                "compiled os_net_frame_exec raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                net_art.raw_linked_text_blake3, EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3
            ),
        ));
    }
    let net_summary = PureNobleOsCalleeSummary {
        name: "os_net_frame".to_string(),
        fn_name: "os_net_frame_exec".to_string(),
        byte_len: net_art.linked_text_bytes.len(),
        raw_text_blake3: net_art.raw_linked_text_blake3,
    };

    let blk_art = compile_store_world_ssa_with_sw_store(OS_VIRTIO_BLK_RING_SSA, None, None)?;
    if blk_art.linked_text_bytes.len() != EXPECTED_OS_VIRTIO_BLK_RING_LEN {
        return Err(CallError::new(
            "E_PURE_OS_BLK_RING_LEN_DRIFT",
            format!(
                "compiled os_virtio_blk_ring_exec len {} != Lean-proved expected {}",
                blk_art.linked_text_bytes.len(),
                EXPECTED_OS_VIRTIO_BLK_RING_LEN
            ),
        ));
    }
    if blk_art.raw_linked_text_blake3 != EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_BLK_RING_HASH_DRIFT",
            format!(
                "compiled os_virtio_blk_ring_exec raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                blk_art.raw_linked_text_blake3, EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3
            ),
        ));
    }
    let blk_summary = PureNobleOsCalleeSummary {
        name: "os_virtio_blk_ring".to_string(),
        fn_name: "os_virtio_blk_ring_exec".to_string(),
        byte_len: blk_art.linked_text_bytes.len(),
        raw_text_blake3: blk_art.raw_linked_text_blake3,
    };

    Ok((
        net_art.linked_text_bytes,
        net_summary,
        blk_art.linked_text_bytes,
        blk_summary,
    ))
}

// ============================================================================
// 2. Tiny Pure-Rust x86-64 PVH + 4 KiB W^X + COM1 + Poweroff Trampoline
// ============================================================================

/// Minimal, self-checking pure-Rust x86/x86-64 byte emitter with checked label patching.
struct TrampolineAsm {
    code: Vec<u8>,
}

impl TrampolineAsm {
    fn new() -> Self {
        Self {
            code: Vec::with_capacity(384),
        }
    }

    fn with_capacity(cap: usize) -> Self {
        Self {
            code: Vec::with_capacity(cap),
        }
    }

    fn pos(&self) -> usize {
        self.code.len()
    }

    fn emit(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn emit_u16(&mut self, v: u16) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_u32(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_u64(&mut self, v: u64) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_i32(&mut self, v: i32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    /// Emit `mov dx, port; mov al, val; out dx, al`.
    fn emit_outb_imm(&mut self, port: u16, val: u8) {
        self.emit(&[0x66, 0xba]); // mov dx, imm16
        self.emit_u16(port);
        self.emit(&[0xb0, val]); // mov al, imm8
        self.emit(&[0xee]); // out dx, al
    }

    /// Emit `mov dx, port; mov ax, val; out dx, ax`.
    fn emit_outw_imm(&mut self, port: u16, val: u16) {
        self.emit(&[0x66, 0xba]); // mov dx, imm16
        self.emit_u16(port);
        self.emit(&[0x66, 0xb8]); // mov ax, imm16
        self.emit_u16(val);
        self.emit(&[0x66, 0xef]); // out dx, ax
    }

    /// Emit a relative 8-bit jump placeholder and return the index of the rel8 byte.
    fn emit_jcc_rel8_placeholder(&mut self, opcode: u8) -> usize {
        self.emit(&[opcode, 0x00]);
        self.pos() - 1
    }

    /// Emit a relative 8-bit backward jump to `target_off`.
    fn emit_jcc_rel8_to(&mut self, opcode: u8, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 2;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 branch delta {delta} out of i8 range"),
            )
        })?;
        self.emit(&[opcode, rel as u8]);
        Ok(())
    }

    /// Patch a previously emitted rel8 placeholder to jump to the current position.
    fn patch_rel8_here(&mut self, patch_idx: usize) -> Result<(), CallError> {
        let next_ip = patch_idx + 1;
        let delta = (self.pos() as isize) - (next_ip as isize);
        let rel = i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 forward patch delta {delta} out of i8 range"),
            )
        })?;
        self.code[patch_idx] = rel as u8;
        Ok(())
    }

    /// Emit `jmp rel32` placeholder and return displacement index.
    fn emit_jmp_rel32_placeholder(&mut self) -> usize {
        self.emit(&[0xe9, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Emit `jmp rel32` to known `target_off`.
    fn emit_jmp_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 5;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("jmp rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe9]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) placeholder and return displacement index.
    fn emit_jcc_rel32_placeholder(&mut self, cc: u8) -> usize {
        self.emit(&[0x0f, cc, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) to known `target_off`.
    fn emit_jcc_rel32_to(&mut self, cc: u8, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 6;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("jcc rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0x0f, cc]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` to known `target_off` inside the trampoline.
    fn emit_call_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 5;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("call rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe8]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` targeting an absolute virtual address (relative to `RX_LOAD_VADDR`).
    fn emit_call_abs_vaddr(&mut self, target_vaddr: u64) -> Result<(), CallError> {
        let next_vaddr = RX_LOAD_VADDR
            .checked_add((self.pos() + 5) as u64)
            .ok_or_else(|| CallError::new("E_PURE_OS_ASM_RANGE", "call next_vaddr overflow"))?;
        let delta = (target_vaddr as i128) - (next_vaddr as i128);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("call rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe8]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` placeholder and return the offset of the 4-byte displacement.
    fn emit_call_rel32_placeholder(&mut self) -> usize {
        self.emit(&[0xe8, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Patch a previously emitted `rel32` placeholder (`call`/`jmp`/`jcc`) to target the current position.
    fn patch_call_rel32_here(&mut self, disp_idx: usize) -> Result<(), CallError> {
        let next_ip = disp_idx + 4;
        let delta = (self.pos() as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel32 patch delta {delta} out of i32 range"),
            )
        })?;
        self.code[disp_idx..disp_idx + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }
}

/// Assemble the complete pure-Rust x86-64 PVH boot + 4 KiB W^X + COM1 serial + poweroff
/// trampoline placed at `0x0020_0000`.
pub fn assemble_pvh_trampoline() -> Result<Vec<u8>, CallError> {
    let mut a = TrampolineAsm::new();

    // ------------------------------------------------------------------------
    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    //    Entered with CR0.PE=1, CR0.PG=0, flat 32-bit descriptors.
    // ------------------------------------------------------------------------
    a.emit(&[0xfa]); // cli
    a.emit(&[0xfc]); // cld

    // Enable CR4.PAE (bit 5 = 0x20)
    a.emit(&[0x0f, 0x20, 0xe0]); // mov eax, cr4
    a.emit(&[0x83, 0xc8, 0x20]); // or eax, 0x20
    a.emit(&[0x0f, 0x22, 0xe0]); // mov cr4, eax

    // Load CR3 = PML4_VADDR (0x0020_C000) — static 4-level 4 KiB W^X page tables
    a.emit(&[0xb8]); // mov eax, imm32
    a.emit_u32(PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8]); // mov cr3, eax

    // Enable IA32_EFER.LME (bit 8) | IA32_EFER.NXE (bit 11) => 0x0000_0900
    a.emit(&[0xb9]); // mov ecx, 0xC0000080
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32]); // rdmsr
    a.emit(&[0x0d]); // or eax, 0x00000900
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30]); // wrmsr

    // Enable CR0.PG (bit 31) | CR0.WP (bit 16) | CR0.MP (bit 1); clear CR0.EM (bit 2)
    a.emit(&[0x0f, 0x20, 0xc0]); // mov eax, cr0
    a.emit(&[0x83, 0xe0, 0xfb]); // and eax, ~0x04
    a.emit(&[0x0d]); // or eax, 0x80010002
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0]); // mov cr0, eax

    // Load 64-bit GDT from GDTR_VADDR (0x0021_0018)
    a.emit(&[0x0f, 0x01, 0x15]); // lgdt [disp32]
    a.emit_u32(GDTR_VADDR as u32);

    // Far jump to 64-bit Long Mode code segment 0x08 at `_start64` (immediately following)
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]); // jmp far ptr16:32
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // ------------------------------------------------------------------------
    // 2. 64-bit Long Mode Entry (`_start64`)
    // ------------------------------------------------------------------------
    // Load 64-bit data segment selector 0x10 into ds/es/ss/fs/gs
    a.emit(&[0xb8]); // mov eax, 0x10
    a.emit_u32(0x0000_0010);
    a.emit(&[0x8e, 0xd8]); // mov ds, ax
    a.emit(&[0x8e, 0xc0]); // mov es, ax
    a.emit(&[0x8e, 0xd0]); // mov ss, ax
    a.emit(&[0x8e, 0xe0]); // mov fs, ax
    a.emit(&[0x8e, 0xe8]); // mov gs, ax

    // Set 16-byte-aligned Ring-0 stack pointer `rsp = 0x0022_0000`
    // (guarded below by unmapped P=0 page at `0x0021_B000`)
    a.emit(&[0xbc]); // mov esp, 0x00220000 (zero-extends to rsp)
    a.emit_u32(STACK_TOP_VADDR as u32);

    // Zero `os_world` (16 KiB) + `io_buf` (4 KiB) = 20,480 B = 2,560 qwords
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]); // mov ecx, 2560
    a.emit_u32(2560);
    a.emit(&[0x31, 0xc0]); // xor eax, eax
    a.emit(&[0xf3, 0x48, 0xab]); // rep stosq

    // Initialize COM1 UART (0x3F8, 115200 8N1, FIFO enabled)
    a.emit_outb_imm(0x03f9, 0x00); // IER = 0 (polling mode)
    a.emit_outb_imm(0x03fb, 0x80); // LCR = 0x80 (DLAB = 1)
    a.emit_outb_imm(0x03f8, 0x01); // DLL = 1 (115200 baud)
    a.emit_outb_imm(0x03f9, 0x00); // DLM = 0
    a.emit_outb_imm(0x03fb, 0x03); // LCR = 0x03 (8N1, DLAB = 0)
    a.emit_outb_imm(0x03fa, 0xc7); // FCR = 0xC7 (FIFO enable + clear)
    a.emit_outb_imm(0x03fc, 0x03); // MCR = 0x03 (DTR | RTS)

    // Boot Init Call: os_pure_kernel_step(os_world, io_buf, BOOT_INIT=0, 0)
    // `rsp` is 16-byte aligned before `call`, so callee sees `rsp % 16 == 8` (System V ABI + Lean halign).
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2]); // xor edx, edx (op = 0)
    a.emit(&[0x31, 0xc9]); // xor ecx, ecx (arg = 0)
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    let call_drain_boot = a.emit_call_rel32_placeholder();

    // ------------------------------------------------------------------------
    // 3. Main Interactive Serial Loop
    // ------------------------------------------------------------------------
    let main_loop_off = a.pos();
    a.emit(&[0x31, 0xdb]); // xor ebx, ebx (rx_len = 0)
    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);

    let rx_wait_off = a.pos();
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD (COM1 LSR)
    a.emit_u16(0x03fd);
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0xa8, 0x01]); // test al, 0x01 (Data Ready)
    a.emit_jcc_rel8_to(0x74, rx_wait_off)?; // jz rx_wait

    a.emit(&[0x66, 0xba]); // mov dx, 0x03F8 (COM1 RBR)
    a.emit_u16(0x03f8);
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0x3c, 0x0d]); // cmp al, '\r'
    a.emit_jcc_rel8_to(0x74, rx_wait_off)?; // je rx_wait
    a.emit(&[0x3c, 0x0a]); // cmp al, '\n'
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74); // je rx_done

    a.emit(&[0x81, 0xfb]); // cmp ebx, 255
    a.emit_u32(255);
    a.emit_jcc_rel8_to(0x73, rx_wait_off)?; // jae rx_wait (drop overflow until '\n')
    a.emit(&[0x88, 0x44, 0x1e, 0x08]); // mov [rsi + rbx + 8], al
    a.emit(&[0xff, 0xc3]); // inc ebx
    a.emit_jcc_rel8_to(0xeb, rx_wait_off)?; // jmp rx_wait

    // rx_done:
    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // mov [rsi], rbx (io_buf[0] = rx_len)
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    // rsi is already IO_BUF_VADDR
    a.emit(&[0xba]); // mov edx, 1 (op = 1 = SHELL_STEP)
    a.emit_u32(1);
    a.emit(&[0x48, 0x89, 0xd9]); // mov rcx, rbx (arg = rx_len)
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x48, 0x89, 0xc3]); // mov rbx, rax (save action in callee-saved rbx)
    let call_drain_step = a.emit_call_rel32_placeholder();
    a.emit(&[0x48, 0x85, 0xdb]); // test rbx, rbx (0 = continue, 1 = poweroff)
    a.emit_jcc_rel8_to(0x74, main_loop_off)?; // jz main_loop

    // ------------------------------------------------------------------------
    // 4. Clean VM Poweroff (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM)
    // ------------------------------------------------------------------------
    // Wait until COM1 transmitter is completely empty (LSR & 0x60 == 0x60)
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD
    a.emit_u16(0x03fd);
    let flush_wait_off = a.pos();
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0x24, 0x60]); // and al, 0x60
    a.emit(&[0x3c, 0x60]); // cmp al, 0x60
    a.emit_jcc_rel8_to(0x75, flush_wait_off)?; // jne flush_wait

    // ACPI S5 / hypervisor poweroff sequence:
    a.emit_outw_imm(0x0604, 0x2000); // QEMU PIIX4 / Q35 ACPI S5
    a.emit_outb_imm(0x03c0, 0x34); // Cloud Hypervisor 54.0 ACPI GED S5
    a.emit_outb_imm(0x0600, 0x34); // Cloud Hypervisor alternate PM S5
    a.emit_outw_imm(0xb004, 0x2000); // Bochs / legacy QEMU S5
    a.emit_outb_imm(0x0cf9, 0x06); // PCI reset (clean exit on QEMU -no-reboot)
    a.emit_outb_imm(0x0064, 0xfe); // i8042 reset

    let halt_off = a.pos();
    a.emit(&[0xfa, 0xf4]); // cli; hlt
    a.emit_jcc_rel8_to(0xeb, halt_off)?; // jmp halt

    // ------------------------------------------------------------------------
    // 5. `drain_tx` Helper (preserves callee-saved `rbx`)
    //    Reads `tx_len = min([io_buf + 0], 512)` and streams `[io_buf + 8..]` to COM1.
    // ------------------------------------------------------------------------
    a.patch_call_rel32_here(call_drain_boot)?;
    a.patch_call_rel32_here(call_drain_step)?;

    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x0e]); // mov rcx, [rsi]
    a.emit(&[0x48, 0x81, 0xf9]); // cmp rcx, 512
    a.emit_u32(512);
    let jbe_tx_ok = a.emit_jcc_rel8_placeholder(0x76); // jbe tx_ok
    a.emit(&[0xb9]); // mov ecx, 512
    a.emit_u32(512);

    a.patch_rel8_here(jbe_tx_ok)?;
    a.emit(&[0x48, 0x83, 0xc6, 0x08]); // add rsi, 8
    a.emit(&[0x48, 0x85, 0xc9]); // test rcx, rcx
    let jz_tx_done = a.emit_jcc_rel8_placeholder(0x74); // jz tx_done

    let tx_loop_off = a.pos();
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD (COM1 LSR)
    a.emit_u16(0x03fd);
    let tx_wait_off = a.pos();
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0xa8, 0x20]); // test al, 0x20 (THRE)
    a.emit_jcc_rel8_to(0x74, tx_wait_off)?; // jz tx_wait

    a.emit(&[0x8a, 0x06]); // mov al, [rsi]
    a.emit(&[0x48, 0xff, 0xc6]); // inc rsi
    a.emit(&[0x66, 0xba]); // mov dx, 0x03F8 (COM1 THR)
    a.emit_u16(0x03f8);
    a.emit(&[0xee]); // out dx, al
    a.emit(&[0x48, 0xff, 0xc9]); // dec rcx
    a.emit_jcc_rel8_to(0x75, tx_loop_off)?; // jnz tx_loop

    a.patch_rel8_here(jz_tx_done)?;
    a.emit(&[0xc3]); // ret

    if a.code.len() > MAX_TRAMPOLINE_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok(a.code)
}

// ============================================================================
// 2B. NOS-4 Pure-Rust x86-64 Hardware Bridge (IDT + VirtIO-blk + VirtIO-net)
// ============================================================================

/// Helper: emit `com1_putc(al = byte)` (clobbers `dx`; preserves `rax, rbx, rcx, rsi, rdi, rbp`).
fn emit_nos4_com1_putc(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x50, 0x66, 0xba]); // push rax; mov dx, 0x03FD
    a.emit_u16(0x03fd);
    let wait = a.pos();
    a.emit(&[0xec, 0xa8, 0x20]); // in al, dx; test al, 0x20 (THRE)
    a.emit_jcc_rel8_to(0x74, wait)?;
    a.emit(&[0x58, 0xb2, 0xf8, 0xee, 0xc3]); // pop rax; mov dl, 0xf8; out dx, al; ret
    Ok(fn_off)
}

/// Helper: emit `drain_tx` reading `tx_len = min([NOS4_IO_BUF_VADDR], 512)` to COM1.
fn emit_nos4_drain_tx(a: &mut TrampolineAsm, fn_com1_putc: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0xbe]); // mov esi, NOS4_IO_BUF_VADDR
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0xad, 0x89, 0xc1, 0x66, 0x81, 0xf9]); // lodsq; mov ecx, eax; cmp cx, 512
    a.emit_u16(512);
    let jbe_ok = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x66, 0xb9]); // mov cx, 512
    a.emit_u16(512);
    a.patch_rel8_here(jbe_ok)?;
    let jrcxz_done = a.emit_jcc_rel8_placeholder(0xe3);
    let loop_off = a.pos();
    a.emit(&[0xac]); // lodsb
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jcc_rel8_to(0xe2, loop_off)?;
    a.patch_rel8_here(jrcxz_done)?;
    a.emit(&[0xc3]);
    Ok(fn_off)
}

/// Helper: emit shared `vring_kick(rsi=avail_vaddr, dx=desc_id, rdi=notify_addr, ax=q_idx) -> ax=new_avail_idx`.
/// Publishes `desc_id` into `avail.ring[idx & 15]`, increments `avail.idx` with `sfence`/`mfence`,
/// and rings the VirtIO MMIO queue doorbell. Clobbers `rax, rcx, r8`.
fn emit_nos4_vring_kick(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x0f, 0xb7, 0x4e, 2, 0x41, 0x89, 0xc8, 0x41, 0x83, 0xe0, 15]); // movzx ecx,[rsi+2]; r8d=ecx&15
    a.emit(&[0x66, 0x42, 0x89, 0x54, 0x46, 4]); // mov [rsi + r8*2 + 4], dx
    a.emit(&[0x0f, 0xae, 0xf8, 0xff, 0xc1, 0x66, 0x89, 0x4e, 2, 0x0f, 0xae, 0xf0]); // sfence; inc ecx; [rsi+2]=cx; mfence
    a.emit(&[0x66, 0x89, 0x07, 0x89, 0xc8, 0xc3]); // mov [rdi], ax; mov eax, ecx; ret
    Ok(fn_off)
}

/// Helper: emit clean VM poweroff sequence (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM).
fn emit_nos4_poweroff(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    let flush_wait = a.pos();
    a.emit(&[0xec, 0x24, 0x60, 0x3c, 0x60]);
    a.emit_jcc_rel8_to(0x75, flush_wait)?;
    a.emit(&[0xb2, 0xc0, 0xb0, 0x34, 0xee]); // 0x03c0: Cloud Hypervisor ACPI GED S5 (dx=0x03xx!)
    a.emit_outw_imm(0x0604, 0x2000); // QEMU PIIX4/Q35 ACPI S5 (dx=0x0604)
    a.emit(&[0xb2, 0x00, 0xb0, 0x34, 0xee]); // 0x0600: Cloud Hypervisor 54.0 PM S5 (dx=0x06xx!)
    a.emit_outb_imm(0x0cf9, 0x06); // PCI reset (clean exit on QEMU -no-reboot)
    let halt_off = a.pos();
    a.emit(&[0xfa, 0xf4]);
    a.emit_jcc_rel8_to(0xeb, halt_off)?;
    Ok(fn_off)
}

/// Byte offset within the NOS-4 IDT stub table for exception vector `vec` (`0..31`).
/// `#UD` (6), `#GP` (13), and `#PF` (14) get dedicated stubs; all other
/// vectors `0..31` route to the shared fault stub (`'?'`) and perform clean poweroff.
const fn nos4_idt_stub_delta(vec: usize) -> usize {
    match vec {
        6 => 0,
        13 => 4,
        14 => 8,
        _ => 12,
    }
}

/// Helper: emit compact 64-bit IDT exception stubs (`#UD='6'`, `#GP='G'`, `#PF='P'`, `other='?'`)
/// + `fault_common` (logs `!<tag>\n` to COM1 and triggers clean ACPI S5 poweroff).
fn emit_nos4_idt_stubs(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    fn_poweroff: usize,
) -> Result<usize, CallError> {
    let stubs_off = a.pos();
    a.emit(&[0x6a, b'6', 0xeb, 10]); // +0: #UD (6)
    a.emit(&[0x6a, b'G', 0xeb, 6]); // +4: #GP (13)
    a.emit(&[0x6a, b'P', 0xeb, 2]); // +8: #PF (14)
    a.emit(&[0x6a, b'?']); // +12: other vectors 0..31 (falls into common!)
    a.emit(&[0x5b, 0xb0, b'!']); // pop rbx; putc('!')
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit(&[0x88, 0xd8]); // putc(tag)
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit(&[0xb0, b'\n']); // putc('\n')
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;
    Ok(stubs_off)
}

/// Helper: emit compact `map_mmio_2m(rdi = phys_addr)` dynamic 2 MiB UC RW+NX page-table mapper.
/// Single unified loop over PML4 (shift 39) -> PDPT (shift 30) -> PD (shift 21).
/// Requires `rbp = NOS4_ST_VADDR`. Clobbers `rax, rcx, rdx, r8, r9`.
fn emit_nos4_map_mmio_2m(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x48, 0x89, 0xf8, 0x48, 0x25]); // mov rax, rdi; and rax, ~0x1fffff
    a.emit_u32(0xffe0_0000);
    a.emit(&[0x41, 0xb8]); // mov r8d, NOS4_PML4_VADDR
    a.emit_u32(NOS4_PML4_VADDR as u32);
    a.emit(&[0x41, 0xb1, 39]); // r9b = shift (39 -> 30 -> 21)

    let lvl_loop = a.pos();
    a.emit(&[0x48, 0x89, 0xc2, 0x44, 0x88, 0xc9, 0x48, 0xd3, 0xea, 0x81, 0xe2]);
    a.emit_u32(0x1ff);
    a.emit(&[0x41, 0x80, 0xf9, 21]);
    let je_pde = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x49, 0x8b, 0x0c, 0xd0, 0xf6, 0xc1, 1]);
    let jnz_pres = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, ST_MMIO_PT_NEXT as u8, 0x81, 0x45, ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(0x1000);
    a.emit(&[0x48, 0x83, 0xc9, 3, 0x49, 0x89, 0x0c, 0xd0]);
    a.patch_rel8_here(jnz_pres)?;
    a.emit(&[0x66, 0x81, 0xe1, 0x00, 0xf0, 0x49, 0x89, 0xc8, 0x41, 0x80, 0xe9, 9]);
    a.emit_jcc_rel8_to(0xeb, lvl_loop)?;

    a.patch_rel8_here(je_pde)?;
    a.emit(&[0x0c, (PTE_PRESENT | PTE_WRITABLE | PTE_PWT_PCD | PTE_PS_2M) as u8]); // or al, 0x9b (2 MiB aligned!)
    a.emit(&[0x48, 0x0f, 0xba, 0xe8, 63, 0x49, 0x89, 0x04, 0xd0, 0x0f, 0x20, 0xd8, 0x0f, 0x22, 0xd8, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact PCI config helpers using implicit `r12d = 0x8000_0000 | (slot << 11)`:
/// - `pci_read32_r12(al = reg) -> eax` (clobbers `eax, edx`)
/// - `pci_write32_r12(al = reg, edx = val)` (clobbers `eax, edx, r8d`)
fn emit_nos4_pci_helpers(a: &mut TrampolineAsm) -> Result<(usize, usize), CallError> {
    let fn_addr = a.pos();
    a.emit(&[0x0f, 0xb6, 0xc0, 0x24, 0xfc, 0x44, 0x09, 0xe0, 0x66, 0xba]); // movzx; and 0xfc; or eax, r12d; mov dx, 0x0cf8
    a.emit_u16(0x0cf8);
    a.emit(&[0xef, 0xb2, 0xfc, 0xc3]); // out dx, eax; mov dl, 0xfc; ret

    let fn_read32 = a.pos();
    a.emit_call_rel32_to(fn_addr)?;
    a.emit(&[0xed, 0xc3]);

    let fn_write32 = a.pos();
    a.emit(&[0x41, 0x89, 0xd0]);
    a.emit_call_rel32_to(fn_addr)?;
    a.emit(&[0x44, 0x89, 0xc0, 0xef, 0xc3]);

    Ok((fn_read32, fn_write32))
}

/// Helper: emit compact `virtio_setup_queue(r14=common, esi=q_idx, edx=desc_pa) -> rax=notify_addr`.
/// Also sets `avail.flags = 1` (`NO_INT`). Uses consecutive 4 KiB layout (`desc/+0x1000/+0x2000`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned.
fn emit_nos4_virtio_setup_queue(
    a: &mut TrampolineAsm,
    fn_map_mmio: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x4c, 0x89, 0xf3]);
    a.emit(&[0x66, 0x89, 0x73, 0x16]);
    a.emit(&[0x66, 0xc7, 0x43, 0x18]);
    a.emit_u16(NOS4_VIRTIO_QSZ);
    a.emit(&[0xc6, 0x82]); // mov byte ptr [rdx + 0x1000], 1 (avail.flags = NO_INT)
    a.emit_u32(0x1000);
    a.emit(&[1, 0x31, 0xc0, 0x48, 0x8d, 0x7b, 0x20, 0x6a, 3, 0x59]);
    let q_lp = a.pos();
    a.emit(&[0x92, 0xab, 0x92, 0xab, 0x81, 0xc2]);
    a.emit_u32(0x1000);
    a.emit_jcc_rel8_to(0xe2, q_lp)?;
    a.emit(&[0x0f, 0xb7, 0x43, 0x1e, 0x48, 0x0f, 0xaf, 0x45, ST_PCI_NOTIFY_MUL as u8]);
    a.emit(&[0x48, 0x03, 0x45, ST_PCI_NOTIFY as u8, 0x48, 0x97, 0x48, 0x89, 0xfe]); // xchg rax,rdi; mov rsi,rdi
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.emit(&[0x66, 0xc7, 0x43, 0x1c, 1, 0, 0x0f, 0xae, 0xf0, 0x48, 0x89, 0xf0, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact `virtio_init_all()` — scans PCI bus 0 slots `0..31` (func 0) for VirtIO-blk
/// (`1AF4:1042/1001`) and VirtIO-net (`1AF4:1041/1000`), maps 64-bit MMIO BARs, and initializes queues.
/// `r12d = 0x8000_0000 | (slot << 11)`, `r13b = kind` (`0 = net`, `1 = blk`), `r13d >> 8 = 64` cap-walk limit.
/// Pushes 5 regs (`rbx, r12, r13, r14, r15`) -> 16-byte stack aligned.
fn emit_nos4_virtio_init_all(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
    fn_map_mmio: usize,
    fn_setup_q: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]);
    a.emit(&[0x48, 0xc7, 0x45, ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(NOS4_MMIO_PT_POOL_VADDR as u32);

    a.emit(&[0x41, 0xbc]); // mov r12d, 0x8000_0000 (step r12w by 0x0800 -> slots 0..31!)
    a.emit_u32(0x8000_0000);
    let dev_loop = a.pos();

    // Vendor 0x1AF4 + Device 0x1000/1041 (kind=0 net) or 0x1001/1042 (kind=1 blk)
    a.emit(&[0xb0, 0x00]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x66, 0x3d]);
    a.emit_u16(0x1af4);
    let jne_n0 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xc1, 0xe8, 16, 0x66, 0x2d]);
    a.emit_u16(0x1000);
    a.emit(&[0x66, 0x83, 0xf8, 1]);
    let jbe_ok = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x66, 0x83, 0xe8, 0x41, 0x66, 0x83, 0xf8, 1]);
    let ja_n1 = a.emit_jcc_rel32_placeholder(0x87);

    a.patch_rel8_here(jbe_ok)?;
    a.emit(&[0xb4, 64, 0x41, 0x89, 0xc5]);

    // Enable PCI I/O + Mem + BusMaster + IntDisable (0x0407) & clear ST_PCI_COMMON
    a.emit(&[0xba]);
    a.emit_u32(0x0407);
    a.emit(&[0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_write32)?;
    a.emit(&[0x48, 0x83, 0x65, ST_PCI_COMMON as u8, 0, 0xb0, 0x34]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x24, 0xfc, 0x0f, 0xb6, 0xf0]);

    let cap_loop = a.pos();
    a.emit(&[0x83, 0xfe, 0x40]);
    let jb_cap_done = a.emit_jcc_rel32_placeholder(0x82);

    a.emit(&[0x89, 0xf0]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x41, 0x89, 0xc7, 0x3c, 0x09]);
    let jne_cn0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc1, 0xe8, 24, 0x3c, 4]);
    let ja_cn1 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x6a, 0x16, 0x59, 0x0f, 0xa3, 0xc1]);
    let jnc_cn2 = a.emit_jcc_rel8_placeholder(0x73);

    a.emit(&[0x8d, 0x46, 4]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xc0, 0xe0, 2, 0x04, 0x10, 0x89, 0xc3]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xa8, 1]);
    let jnz_cn4 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x89, 0xc1, 0x24, 0xf0, 0x50, 0xf6, 0xc1, 4]); // and al, 0xf0; push rax; test cl, 4 (64-bit BAR?)
    let jz_b32 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x8d, 0x43, 4]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0xc1, 0xe0, 32, 0x48, 0x09, 0x04, 0x24]);
    a.patch_rel8_here(jz_b32)?;
    a.emit(&[0x5b, 0x48, 0x85, 0xdb]);
    let jz_cn5 = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0x8d, 0x46, 8]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0x01, 0xc3, 0x48, 0x89, 0xdf]);
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.emit(&[0x44, 0x89, 0xf8, 0xc1, 0xe8, 24, 0x0f, 0xbc, 0xc8, 0x48, 0x89, 0x5c, 0xcd, ST_PCI_COMMON as u8]);
    a.emit(&[0x3c, 2]);
    let jne_cn6 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x8d, 0x46, 16]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0x89, 0x45, ST_PCI_NOTIFY_MUL as u8]);

    for p in [jne_cn0, ja_cn1, jnc_cn2, jnz_cn4, jz_cn5, jne_cn6] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0x41, 0xc1, 0xef, 8, 0x41, 0x0f, 0xb6, 0xf7, 0x83, 0xe6, 0xfc, 0x41, 0x81, 0xed, 0, 1, 0, 0]);
    a.emit_jcc_rel32_to(0x83, cap_loop)?;

    a.patch_call_rel32_here(jb_cap_done)?;

    // VirtIO 1.0 Modern Handshake on r14 = common_cfg
    a.emit(&[0x4c, 0x8b, 0x75, ST_PCI_COMMON as u8, 0x4d, 0x85, 0xf6]);
    let jz_n2 = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0x31, 0xc0, 0x41, 0x88, 0x46, 0x14, 0x0f, 0xae, 0xf0]);
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 1, 0x41, 0xc6, 0x46, 0x14, 3]);
    a.emit(&[0x6a, 1, 0x5a, 0x41, 0x89, 0x06, 0x41, 0x8b, 0x5e, 4]);
    a.emit(&[0x41, 0x89, 0x16, 0x41, 0x8b, 0x4e, 4, 0xf6, 0xc1, 1]); // 32-bit MMIO read of device_feature!
    let jz_n3 = a.emit_jcc_rel32_placeholder(0x84);

    a.emit(&[0x45, 0x84, 0xed]); // test r13b, r13b (REX.R|REX.B = 0x45!)
    let jz_nf = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x31, 0xdb]);
    a.patch_rel8_here(jz_nf)?;
    a.emit(&[0x83, 0xe3, 0x20]);
    a.emit(&[0x41, 0x89, 0x46, 8, 0x41, 0x89, 0x5e, 12, 0x41, 0x89, 0x56, 8, 0x41, 0x89, 0x56, 12]);
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 0x0b, 0x41, 0xf6, 0x46, 0x14, 8]);
    let jz_n4 = a.emit_jcc_rel32_placeholder(0x84);

    a.emit(&[0x45, 0x84, 0xed]); // test r13b, r13b (0=net, 1=blk)
    let jz_net = a.emit_jcc_rel8_placeholder(0x74);

    // ---- VirtIO-Blk Queue 0 ----
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_BLK_VQ_STATE_VADDR as u32);
    a.emit(&[0xc6, 0x00, NOS4_VIRTIO_QSZ as u8, 0x31, 0xf6, 0xba]);
    a.emit_u32(NOS4_BLK_DESC_VADDR as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_BLK_NOTIFY as u8]);
    let jmp_drv_ok = a.emit_jcc_rel8_placeholder(0xeb);

    // ---- VirtIO-Net Queues 0 & 1 ----
    a.patch_rel8_here(jz_net)?;
    a.emit(&[0x48, 0x8b, 0x75, ST_PCI_DEVICE as u8, 0x48, 0x8d, 0x7d, ST_NET_MAC as u8, 0x6a, 6, 0x59, 0xf3, 0xa4]);
    a.emit(&[0x0f, 0xb6, 0x45, (ST_NET_MAC + 5) as u8, 0x0d]);
    a.emit_u32(0x0a2a_0000);
    a.emit(&[0x48, 0x89, 0x45, ST_NET_OUR_IP as u8, 0x34, 3, 0x48, 0x89, 0x45, ST_NET_PEER_IP as u8]);

    // Populate 16 RX descriptors & avail ring (BSS zeroed -> byte [rdi+9]=8 sets len=2048!)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_RX_DESC_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_RX_BUFS_VADDR as u32);
    a.emit(&[0xba]);
    a.emit_u32(NOS4_NET_RX_AVAIL_VADDR as u32);
    a.emit(&[0xc6, 0x42, 2, NOS4_VIRTIO_QSZ as u8, 0x31, 0xc9]);
    let rx_pop = a.pos();
    a.emit(&[0x48, 0x89, 0x37, 0xc6, 0x47, 9, 8, 0xc6, 0x47, 12, 2, 0x66, 0x89, 0x4c, 0x4a, 4]);
    a.emit(&[0x48, 0x83, 0xc7, 16, 0x81, 0xc6]);
    a.emit_u32(2048);
    a.emit(&[0xff, 0xc1, 0x80, 0xf9, NOS4_VIRTIO_QSZ as u8]);
    a.emit_jcc_rel8_to(0x72, rx_pop)?;

    a.emit(&[0x31, 0xf6, 0xba]);
    a.emit_u32(NOS4_NET_RX_DESC_VADDR as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_NET_RX_NOTIFY as u8, 0x6a, 1, 0x5e, 0xba]);
    a.emit_u32(NOS4_NET_TX_DESC_VADDR as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_NET_TX_NOTIFY as u8]);

    // Shared DRIVER_OK (+ ring RX doorbell if net!)
    a.patch_rel8_here(jmp_drv_ok)?;
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 0x0f, 0x0f, 0xae, 0xf0, 0x45, 0x84, 0xed]);
    let jnz_no_rxdb = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x45, ST_NET_RX_NOTIFY as u8, 0x66, 0xc7, 0x00, 0, 0]);
    a.patch_rel8_here(jnz_no_rxdb)?;

    for p in [jne_n0, ja_n1, jz_n2, jz_n3, jz_n4] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0x66, 0x41, 0x81, 0xc4, 0x00, 0x08]); // add r12w, 0x0800 -> CF=1 after slot 31!
    a.emit_jcc_rel32_to(0x83, dev_loop)?;

    a.emit(&[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact `blk_xfer_4k(rdi = is_write: 0=READ / 1=WRITE) -> rax (0 OK, -1 err/absent)`.
/// Uses zero-copy WRITE from `NOS4_CAFS_VADDR` and safe READ via `NOS4_BLK_BOUNCE_VADDR` + magic check.
/// Calls Lean-proved `os_virtio_blk_ring_exec` (`BUILD_3DESC_CHAIN` + `VALIDATE_USED`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned before every `call`.
fn emit_nos4_blk_xfer_4k(a: &mut TrampolineAsm, fn_vring_kick: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x89, 0xfb, 0x48, 0x83, 0x7d, ST_BLK_NOTIFY as u8, 0]);
    let jnz_pres = a.emit_jcc_rel8_placeholder(0x75);
    let ret_m1 = a.pos();
    a.emit(&[0x6a, 0xff, 0x58, 0x5b, 0xc3]); // push -1; pop rax; pop rbx; ret

    a.patch_rel8_here(jnz_pres)?;
    a.emit(&[0x48, 0x8d, 0x95]);
    a.emit_i32(ST_BLK_REQ_HDR_OFF);
    a.emit(&[0x31, 0xc0, 0x89, 0x1a, 0x89, 0x42, 4, 0x48, 0x89, 0x42, 8, 0xc6, 0x42, 16, 0xff]);

    a.emit(&[0x48, 0x8d, 0x7a, 32, 0x48, 0xab, 0x48, 0x89, 0xd0, 0x48, 0xab]); // io[0]=0, io[8]=hdr_gpa
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_BLK_BOUNCE_VADDR as u32);
    a.emit(&[0x85, 0xdb]);
    let jz_rd_buf = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_CAFS_VADDR as u32);
    a.patch_rel8_here(jz_rd_buf)?;
    a.emit(&[0x48, 0xab, 0x31, 0xc0, 0xb4, 16, 0x48, 0xab, 0x48, 0x8d, 0x42, 16, 0x48, 0xab, 0x89, 0xd8, 0x48, 0xab]);

    a.emit(&[0xbf]);
    a.emit_u32(NOS4_BLK_VQ_STATE_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x72, 32, 0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    a.emit_jcc_rel8_to(0x78, ret_m1)?;

    a.emit(&[0xbe]);
    a.emit_u32((NOS4_BLK_VQ_STATE_VADDR + 64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_BLK_DESC_VADDR as u32);
    a.emit(&[0x6a, 6, 0x59, 0xf3, 0x48, 0xa5, 0xbe]);
    a.emit_u32(NOS4_BLK_AVAIL_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x48, 0x8b, 0x7d, ST_BLK_NOTIFY as u8, 0x31, 0xc0]);
    a.emit_call_rel32_to(fn_vring_kick)?;

    a.emit(&[0xb8]);
    a.emit_u32((NOS4_BLK_VQ_STATE_VADDR + 16) as u32);
    a.emit(&[0x48, 0x8b, 0x30, 0xbf]);
    a.emit_u32(NOS4_BLK_USED_VADDR as u32);
    a.emit(&[0x31, 0xc9, 0xff, 0xc9]); // rcx = 0xFFFF_FFFF timeout
    let poll_used = a.pos();
    a.emit(&[0x0f, 0xb7, 0x47, 2, 0x66, 0x39, 0xf0]);
    let jne_used = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xe2, poll_used)?;
    let jmp_f2 = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jne_used)?;
    a.emit(&[0x0f, 0xae, 0xe8, 0x89, 0xf2, 0x83, 0xe2, 15, 0x48, 0x8b, 0x4c, 0xd7, 4, 0xbf]);
    a.emit_u32((NOS4_BLK_VQ_STATE_VADDR + 1280) as u32);
    a.emit(&[0x48, 0x89, 0x0c, 0xd7, 0x29, 0xf0, 0x0f, 0xb7, 0xc0, 0x48, 0x01, 0xf0]);
    a.emit(&[0x48, 0x8d, 0xb5]);
    a.emit_i32(ST_BLK_IO_OFF);
    a.emit(&[0x48, 0x89, 0x06, 0x0f, 0xb6, 0x46, 0xf0, 0x48, 0x89, 0x46, 8]);

    a.emit(&[0xbf]);
    a.emit_u32(NOS4_BLK_VQ_STATE_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.emit(&[0x85, 0xc0]);
    let jnz_f3 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x85, 0xdb]);
    let jnz_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_BLK_BOUNCE_VADDR as u32);
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(NOS4_CAFS_MAGIC);
    a.emit(&[0x48, 0x39, 0x06]);
    let jne_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_CAFS_VADDR as u32);
    a.emit(&[0x31, 0xc9, 0xb5, 2, 0xf3, 0x48, 0xa5]);

    a.patch_rel8_here(jnz_ok)?;
    a.patch_rel8_here(jne_ok)?;
    a.emit(&[0x31, 0xc0, 0x5b, 0xc3]);

    a.patch_rel8_here(jmp_f2)?;
    a.patch_rel8_here(jnz_f3)?;
    a.emit(&[0x6a, 0xff, 0x58, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`.
/// Builds Eth+IPv4+UDP 4242 header directly at `NOS4_NET_PKT_BUF_VADDR` (`NET_TX_BUF + 12`) via
/// Lean-proved `os_net_frame_exec` (`BUILD_UDP_ETH_IP_HDR`), patches RFC 1071 IPv4 checksum, and
/// transmits synchronously on VirtIO-net TX queue 1. Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_tx_nmsh(a: &mut TrampolineAsm, fn_vring_kick: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jnz_tx = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    a.patch_rel8_here(jnz_tx)?;
    a.emit(&[0x49, 0x89, 0xfd, 0x49, 0x89, 0xd4, 0x48, 0x89, 0xf3, 0x85, 0xc9]);
    let jnz_ip = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, ST_NET_PEER_IP as u8]);
    a.patch_rel8_here(jnz_ip)?;

    // Fill NET_IO via stosq (src_ip, dst_ip, 4242, 4242, len+24, 0)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, ST_NET_OUR_IP as u8, 0x48, 0xab, 0x48, 0x89, 0xc8, 0x48, 0xab]);
    a.emit(&[0xb8]);
    a.emit_u32(u32::from(NOS4_MESH_UDP_PORT));
    a.emit(&[0x48, 0xab, 0x48, 0xab, 0x49, 0x8d, 0x44, 0x24, 24, 0x48, 0xab, 0x31, 0xc0, 0x48, 0xab]);

    // Zero 12 B virtio_net_hdr_v1 + write MACs & NMSH v1 at rdi = NET_PKT_BUF
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 0xf4, 0x89, 0x47, 0xfc, 0x4d, 0x85, 0xc0]);
    let jnz_uc = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 0xff, 0x58, 0xab, 0x66, 0xab]);
    let jmp_sm = a.emit_jcc_rel8_placeholder(0xeb);
    a.patch_rel8_here(jnz_uc)?;
    a.emit(&[0x4c, 0x89, 0xc6, 0xa5, 0x66, 0xa5]);
    a.patch_rel8_here(jmp_sm)?;
    a.emit(&[0x48, 0x8d, 0x75, ST_NET_MAC as u8, 0xa5, 0x66, 0xa5]);

    // Jump rdi to NMSH payload at PKT+42 (rdi += 30) and fill 24 B NMSH v1 via stos*
    a.emit(&[0x48, 0x83, 0xc7, 30, 0xb8]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    a.emit(&[0xab, 0xb0, 1, 0xaa, 0x44, 0x89, 0xe8, 0xaa, 0x6a, 0x1f, 0x58, 0x66, 0xab, 0x31, 0xc0, 0xab]);
    a.emit(&[0x4d, 0x85, 0xc9]);
    let jnz_sq = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0xff, 0x45, ST_NET_SEQ as u8, 0x4c, 0x8b, 0x4d, ST_NET_SEQ as u8]);
    a.patch_rel8_here(jnz_sq)?;
    a.emit(&[0x44, 0x89, 0xc8, 0xab, 0x44, 0x89, 0xe0, 0xab]);
    a.emit(&[0x0f, 0xb6, 0x45, (ST_NET_MAC + 5) as u8, 0xab, 0x48, 0x89, 0xde, 0x4c, 0x89, 0xe1, 0xf3, 0xa4]);

    // Call Lean-proved os_net_frame_exec(BUILD_UDP_ETH_IP_HDR, cksum=0)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Exact RFC 1071 IPv4 header checksum over pkt[14..34] -> patch [rsi-10] (pkt[24..26])
    a.emit(&[0xbe]);
    a.emit_u32((NOS4_NET_PKT_BUF_VADDR + 14) as u32);
    a.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x6a, 10, 0x59]);
    let ck_lp = a.pos();
    a.emit(&[0x66, 0xad, 0x86, 0xc4, 0x01, 0xc2]);
    a.emit_jcc_rel8_to(0xe2, ck_lp)?;
    a.emit(&[0x89, 0xd0, 0xc1, 0xe8, 16, 0x66, 0x01, 0xc2, 0x66, 0x83, 0xd2, 0]);
    a.emit(&[0x66, 0xf7, 0xd2, 0x86, 0xd6, 0x66, 0x89, 0x56, 0xf6]);

    // Submit synchronous VirtIO-net TX desc 0 via shared vring_kick (zero-copy from NET_TX_BUF)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_TX_DESC_VADDR as u32);
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_NET_TX_BUF_VADDR as u32);
    a.emit(&[0x48, 0xab, 0x41, 0x8d, 0x44, 0x24, 78, 0xab, 0x31, 0xc0, 0xab, 0xbe]);
    a.emit_u32(NOS4_NET_TX_AVAIL_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x48, 0x8b, 0x7d, ST_NET_TX_NOTIFY as u8, 0xb0, 1]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x81, 0xc6]);
    a.emit_u32(0x1000); // esi = NET_TX_USED
    a.emit(&[0x31, 0xc9, 0xff, 0xc9]);
    let tx_w = a.pos();
    a.emit(&[0x66, 0x39, 0x46, 2]);
    let je_tx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xe2, tx_w)?;
    a.patch_rel8_here(je_tx)?;

    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit zero-copy `net_poll_rx()` — consumes 1 VirtIO-net RX frame directly from
/// `RX_BUFS[desc] + 12`, classifies via Lean-proved `os_net_frame_exec` (`CLASSIFY_RX`),
/// dispatches UDP 4242 `NMSH v1` requests into `os_pure_kernel_step` (PING/KV_GET/KV_SET/MIGRATE)
/// and replies (or latches replies `opcode & 0x80`), then recycles descriptor via `vring_kick`.
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_poll_rx(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    fn_net_tx_nmsh: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]);

    a.emit(&[0x48, 0x83, 0x7d, ST_NET_RX_NOTIFY as u8, 0]);
    let jz_r0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_RX_USED_VADDR as u32);
    a.emit(&[0x0f, 0xb7, 0x46, 2, 0x48, 0x8b, 0x55, ST_NET_RX_LAST_USED as u8, 0x66, 0x39, 0xd0]);
    let je_r1 = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0x0f, 0xae, 0xe8, 0x48, 0xff, 0x45, ST_NET_RX_LAST_USED as u8, 0x83, 0xe2, 15]);
    a.emit(&[0x44, 0x8b, 0x64, 0xd6, 4, 0x8b, 0x4c, 0xd6, 8, 0x41, 0x83, 0xfc, NOS4_VIRTIO_QSZ as u8]);
    let jb_valid_desc = a.emit_jcc_rel8_placeholder(0x72);

    a.patch_rel8_here(jz_r0)?;
    a.patch_rel8_here(je_r1)?;
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // Zero-copy RX pointer: rbx = RX_BUFS + (r12d << 11) + 12; rcx = used_len - 12
    a.patch_rel8_here(jb_valid_desc)?;
    a.emit(&[0x44, 0x89, 0xe3, 0xc1, 0xe3, 11, 0x81, 0xc3]);
    a.emit_u32((NOS4_NET_RX_BUFS_VADDR + 12) as u32);
    a.emit(&[0x83, 0xe9, 12]);
    let jb_rec0 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0xf9]);
    a.emit_u32(1520);
    let ja_rec1 = a.emit_jcc_rel8_placeholder(0x77);

    // Lean-proved os_net_frame_exec(CLASSIFY_RX, pkt=rbx, io=NET_IO, len=rcx)
    a.emit(&[0x48, 0x89, 0xdf, 0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Validate UDP (al==4), dst_port==4242, udp_len>=24, NMSH v1, 24+plen<=udp_len, plen<=255
    a.emit(&[0x3c, 4]);
    let jne_rec2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x66, 0x81, 0x7e, 32]);
    a.emit_u16(NOS4_MESH_UDP_PORT);
    let jne_rec3 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x83, 0x7e, 48, 24]);
    let jb_rec4 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0x7b, 42]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    let jne_rec5 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x7b, 46, 1]);
    let jne_rec6 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x44, 0x0f, 0xb6, 0x6b, 47, 0x8b, 0x4b, 58, 0x8d, 0x41, 24, 0x3b, 0x46, 48]);
    let ja_rec7 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x81, 0xf9]);
    a.emit_u32(255);
    let ja_rec8 = a.emit_jcc_rel8_placeholder(0x77);
    let jmp_valid = a.emit_jcc_rel8_placeholder(0xeb);

    // Mid-function recycle + return pad (keeps ALL rel8 jumps within +-127 B!)
    let recycle_pad = a.pos();
    for p in [
        jb_rec0, ja_rec1, jne_rec2, jne_rec3, jb_rec4, jne_rec5, jne_rec6, ja_rec7, ja_rec8,
    ] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_RX_AVAIL_VADDR as u32);
    a.emit(&[0x44, 0x89, 0xe2, 0x48, 0x8b, 0x7d, ST_NET_RX_NOTIFY as u8, 0x31, 0xc0]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // ---- Valid NMSH v1 packet: reply vs request ----
    a.patch_rel8_here(jmp_valid)?;
    a.emit(&[0x41, 0xf6, 0xc5, 0x80]);
    let jz_req = a.emit_jcc_rel8_placeholder(0x74);

    // REPLY: latch into ST_NET_REPLY_* and jump back to recycle_pad
    a.emit(&[0x4c, 0x89, 0x6d, ST_NET_REPLY_OP as u8, 0x48, 0x89, 0x4d, ST_NET_REPLY_LEN as u8]);
    a.emit(&[0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0xbd]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0xf3, 0xa4, 0xfe, 0x45, ST_NET_REPLY_READY as u8]);
    a.emit_jcc_rel8_to(0xeb, recycle_pad)?;

    // REQUEST: PING(1), KV_GET(2), KV_SET(3), MIGRATE(7)
    a.patch_rel8_here(jz_req)?;
    a.emit(&[0xba]);
    a.emit_u32(NOS4_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x44, 0x89, 0xe8, 0x3c, 1]);
    let jne_kv = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc7, 0x42, 8]);
    a.emit_u32(0x474e_4f50); // "PONG"
    a.emit(&[0x48, 0x8d, 0x72, 8, 0x6a, 4, 0x5a]); // rsi=IO+8, rdx=4
    let jmp_tx_rep = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jne_kv)?;
    a.emit(&[0x2c, 2, 0x3c, 1]);
    let jbe_kv = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x3c, 5]);
    a.emit_jcc_rel8_to(0x75, recycle_pad)?;
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(0x0000_006e_7761_7073); // "spawn"
    a.emit(&[0x48, 0x89, 0x42, 8, 0x48, 0xc7, 0x02, 5, 0, 0, 0]);
    let jmp_kern = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jbe_kv)?;
    a.emit(&[0x48, 0x89, 0x0a, 0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0x7a, 8, 0xf3, 0xa4]);

    a.patch_rel8_here(jmp_kern)?;
    a.emit(&[0x48, 0x89, 0xd6, 0x48, 0x8b, 0x0e, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x48, 0xad, 0x89, 0xc2, 0x83, 0xea, 7]);
    let jae_ns = a.emit_jcc_rel8_placeholder(0x73);
    a.emit(&[0x31, 0xd2]);
    a.patch_rel8_here(jae_ns)?;

    // Reply directly using rx_src_ip=[NET_IO+8], rx_src_mac=rbx+6, rx_seq=[rbx+54]!
    a.patch_rel8_here(jmp_tx_rep)?;
    a.emit(&[0x44, 0x89, 0xe8, 0x0c, 0x80, 0x89, 0xc7, 0xb8]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x48, 8, 0x4c, 0x8d, 0x43, 6, 0x44, 0x8b, 0x4b, 54]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;
    a.emit_jmp_rel32_to(recycle_pad)?;
    Ok(fn_off)
}

/// Helper: emit compact `net_rpc_and_format(rdi=op, rsi=pay, rdx=len, rcx=prefix_mesh_ok)`.
/// Uses inline 36-byte ASCII template (`MESH_OK MESH_NET_RX op=0x80 \nnoble> `).
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_rpc_and_format(
    a: &mut TrampolineAsm,
    fn_net_tx_nmsh: usize,
    fn_net_poll_rx: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]);
    a.emit(&[0x89, 0xcb, 0x31, 0xc9, 0x88, 0x4d, ST_NET_REPLY_READY as u8, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;

    a.emit(&[0x41, 0xbc]);
    a.emit_u32(20_000_000);
    let wait_rep = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_got = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90, 0x41, 0xff, 0xcc]);
    a.emit_jcc_rel8_to(0x75, wait_rep)?;

    a.patch_rel8_here(jnz_got)?;
    // Inline 36-byte template via `call after_str; .ascii "..."; pop rsi`
    let call_str = a.pos();
    a.emit(&[0xe8]);
    a.emit_u32(36);
    a.emit(b"MESH_OK MESH_NET_RX op=0x80 \nnoble> ");
    debug_assert_eq!(a.pos() - call_str, 5 + 36);
    a.emit(&[0x5e, 0xbf]); // pop rsi; mov edi, IO_BUF + 8
    a.emit_u32((NOS4_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x6a, 28, 0x59, 0x85, 0xdb]); // rcx=28; test ebx, ebx
    let jnz_pref = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x83, 0xc6, 8, 0x80, 0xe9, 8]); // skip "MESH_OK " -> rcx=20
    a.patch_rel8_here(jnz_pref)?;
    a.emit(&[0xf3, 0xa4, 0x49, 0x89, 0xf4]); // rep movsb; r12 = &"\nnoble> "!

    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc7, 0x47, 0xf4]); // overwrite "_RX " at [rdi-12] with "_ERR", rdi -= 8
    a.emit_u32(0x5252_455f);
    a.emit(&[0x48, 0x83, 0xef, 8]);
    let jmp_tail = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jnz_ok)?;
    a.emit(&[0x0f, 0xb6, 0x45, ST_NET_REPLY_OP as u8, 0x24, 0x0f, 0x04, b'0', 0x88, 0x47, 0xfe]);
    a.emit(&[0x8b, 0x4d, ST_NET_REPLY_LEN as u8, 0x48, 0x8d, 0xb5]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0xf3, 0xa4]);

    a.patch_rel8_here(jmp_tail)?;
    a.emit(&[0x4c, 0x89, 0xe6, 0x48, 0xa5, 0xbe]); // mov rsi, r12; movsq ("\nnoble> "); mov esi, IO_BUF
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Assemble the complete NOS-4 zero-C11, zero-Clang, zero-`ld.lld` pure-Rust x86-64 hardware
/// bridge trampoline (`< 2,500 B`):
/// - 32-bit PVH entry -> 64-bit Long Mode + 4 KiB W^X + 64-bit IDT (32 vectors `0..31`)
/// - VirtIO 1.0 PCI MMIO discovery (`0x1AF4`: blk `0x1042/1001`, net `0x1041/1000`) + dynamic 2 MiB MMIO mapper
/// - VirtIO-blk persistent CAFS (`os_world[4096..8192)`) via Lean-proved `os_virtio_blk_ring_exec`
/// - VirtIO-net UDP `4242` `NMSH v1` 2-node live mesh via Lean-proved `os_net_frame_exec` + `os_pure_kernel_step`
/// - COM1 serial loop + clean ACPI S5 poweroff
///
/// Returns `(trampoline_bytes, idt_stubs_offset_in_rx)`.
pub fn assemble_nos4_trampoline() -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(2450);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(NOS4_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(NOS4_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // 2. 64-bit Long Mode Entry (set RSP FIRST before any push!) + 64-bit IDT Load + BSS Zero + COM1 Init
    a.emit(&[0xbc]); // mov esp, NOS4_STACK_TOP_VADDR
    a.emit_u32(NOS4_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((NOS4_STACK_GUARD_VADDR - NOS4_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab, 0xbd]);
    a.emit_u32(NOS4_ST_VADDR as u32);

    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Hardware Bridge Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc)?;
    let fn_vring_kick = emit_nos4_vring_kick(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_setup_q = emit_nos4_virtio_setup_queue(&mut a, fn_map_mmio)?;
    let fn_virtio_init = emit_nos4_virtio_init_all(
        &mut a,
        fn_pci_read32,
        fn_pci_write32,
        fn_map_mmio,
        fn_setup_q,
    )?;
    let fn_blk_xfer_4k = emit_nos4_blk_xfer_4k(&mut a, fn_vring_kick)?;
    let fn_net_tx_nmsh = emit_nos4_net_tx_nmsh(&mut a, fn_vring_kick)?;
    let fn_net_poll_rx = emit_nos4_net_poll_rx(&mut a, fn_vring_kick, fn_net_tx_nmsh)?;
    let fn_net_rpc = emit_nos4_net_rpc_and_format(&mut a, fn_net_tx_nmsh, fn_net_poll_rx)?;

    // 4. `_boot_main`: VirtIO Discovery -> BOOT_INIT -> CAFS Restore -> Main Loop
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_virtio_init)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x31, 0xff]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Serial + VirtIO-Net Live Mesh Loop
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]);

    let rx_wait = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    a.emit(&[0xec, 0xa8, 1]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec, 0x3c, 0x0d]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0x3c, 0x0a]);
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0xfb, 255]);
    a.emit_jcc_rel8_to(0x73, rx_wait)?;
    a.emit(&[0x88, 0x44, 0x1e, 8, 0xff, 0xc3]);
    a.emit_jcc_rel8_to(0xeb, rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // [IO_BUF] = rx_len

    // Unified live network mesh dispatcher (`mesh <op>` / `mesh-tx <op>` when VirtIO-net is active)
    a.emit(&[0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jz_sh0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x83, 0xfb, 9]);
    let jb_sh1 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x6873_656d); // "mesh"
    let jne_sh2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 5, 0x5a, 0x80, 0x7e, 12, b' ']);
    let je_pfx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0x7e, 12, b'-']);
    let jne_sh4 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xb2, 8]);

    a.patch_rel8_here(je_pfx)?;
    a.emit(&[0x66, 0x8b, 0x44, 0x16, 8, 0x6a, 1, 0x5f, 0x66, 0x3d]); // ax=2B subcmd, edi=1
    a.emit_u16(0x6970); // "pi"
    let je_rpc0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xff, 0xc7, 0x66, 0x3d]); // edi=2, "ge"
    a.emit_u16(0x6567);
    let je_rpc1 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xff, 0xc7, 0x66, 0x3d]); // edi=3, "se"
    a.emit_u16(0x6573);
    let je_rpc2 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x66, 0x3d]); // "mi"
    a.emit_u16(0x696d);
    let je_mig = a.emit_jcc_rel8_placeholder(0x74);

    for p in [jz_sh0, jb_sh1, jne_sh2, jne_sh4] {
        a.patch_rel8_here(p)?;
    }
    let jmp_shell = a.emit_jcc_rel8_placeholder(0xeb);

    // Live 2-node SIP migration: normalize to "mesh migrate", execute locally, then UDP 4242 MIGRATE (op=7)
    a.patch_rel8_here(je_mig)?;
    a.emit(&[0x48, 0x8b, 0x44, 0x16, 8, 0xc6, 0x46, 12, b' ', 0x48, 0x89, 0x46, 13, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x6a, 12, 0x59, 0x48, 0x89, 0x0e]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x80, 0x7e, 8, b'M']);
    let jne_mig_done = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 7, 0x5f, 0x31, 0xd2, 0x6a, 1, 0x59]);
    let jmp_rpc_go = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(je_rpc0)?;
    a.patch_rel8_here(je_rpc1)?;
    a.patch_rel8_here(je_rpc2)?;
    a.emit(&[0x48, 0x8d, 0x74, 0x16, 8, 0x29, 0xd3, 0x89, 0xda, 0x31, 0xc9]);
    a.patch_rel8_here(jmp_rpc_go)?;
    a.emit_call_rel32_to(fn_net_rpc)?;
    a.patch_rel8_here(jne_mig_done)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    a.patch_rel8_here(jmp_shell)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x89, 0xd9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x93, 0xbe]); // xchg eax, ebx; mov esi, IO_BUF
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);

    // Persist CAFS 4 KiB snapshot to VirtIO-blk on "WRITE_OK" ("WR") or "MKFS_OK" ("MK")
    // (blk_xfer_4k returns immediately if ST_BLK_NOTIFY == 0!)
    a.emit(&[0x66, 0x8b, 0x46, 8, 0x66, 0x3d]);
    a.emit_u16(0x5257); // "WR"
    let je_fl = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x66, 0x3d]);
    a.emit_u16(0x4b4d); // "MK"
    let jne_no_fl2 = a.emit_jcc_rel8_placeholder(0x75);
    a.patch_rel8_here(je_fl)?;
    a.emit(&[0x6a, 1, 0x5f]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;

    a.patch_rel8_here(jne_no_fl2)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit(&[0x85, 0xdb]);
    a.emit_jcc_rel32_to(0x84, main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS4_TRAMPOLINE_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "NOS-4 trampoline size {} exceeds budget {} (putc={}, drain={}, kick={}, pwr={}, idt={}, mmio={}, pci={}, q={}, init={}, blk={}, tx={}, rx={}, rpc={}, main={})",
                a.code.len(),
                MAX_NOS4_TRAMPOLINE_BYTES,
                fn_com1_putc,
                fn_drain_tx,
                fn_vring_kick,
                fn_poweroff,
                idt_stubs_off,
                fn_map_mmio,
                fn_pci_read32,
                fn_setup_q,
                fn_virtio_init,
                fn_blk_xfer_4k,
                fn_net_tx_nmsh,
                fn_net_poll_rx,
                fn_net_rpc,
                main_loop,
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

// ============================================================================
// 3. Static 4-Level 4 KiB W^X Page Tables + 64-bit GDT + PVH ELF64 Emission
// ============================================================================

fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn write_u16_le(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, CallError> {
    let slice = buf
        .get(off..off + 2)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u16 read"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, CallError> {
    let slice = buf
        .get(off..off + 4)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u32 read"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, CallError> {
    let slice = buf
        .get(off..off + 8)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u64 read"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn populate_static_wx_page_tables_and_gdt(rw_segment: &mut [u8]) {
    debug_assert_eq!(rw_segment.len(), RW_LOAD_FILESZ);

    // Page 0 of RW segment (0x0020_C000): PML4
    // Entry 0 -> PDPT at 0x0020_D000 (P=1, RW=1, NX=0; strict W^X enforced at leaf PTEs)
    write_u64_le(rw_segment, 0, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 of RW segment (0x0020_D000): PDPT
    // Entry 0 -> PD at 0x0020_E000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 of RW segment (0x0020_E000): PD
    // Entry 0: 0x0000_0000..0x0020_0000 (2 MiB identity page, P=1, RW=1, PS=1, NX=1) for PVH boot info
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 0x0020_0000..0x0040_0000 -> 4 KiB PT at 0x0020_F000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 of RW segment (0x0020_F000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..12 (0x0020_0000..0x0020_C000): strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..12usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 12..27 (0x0020_C000..0x0021_B000): strict hardware R+W+NX (P=1, RW=1, NX=1)
    for i in 12..27usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 27 (0x0021_B000): UNMAPPED P=0 hardware stack guard page (remains 0)
    write_u64_le(rw_segment, pt_off + 27 * 8, 0);

    // Pages 28..32 (0x0021_C000..0x0022_0000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in 28..32usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 of RW segment (0x0021_0000): 64-bit GDT + GDTR descriptor
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at 0x0021_0018 (limit = 23, base = 0x0021_0000)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, GDT_VADDR);
}

fn emit_pvh_elf64(trampoline: &[u8], verified_kernel: &[u8]) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!("trampoline size {} exceeds page-0 budget", trampoline.len()),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > RX_LOAD_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "verified kernel size {} overflows PT_LOAD[0] ({})",
                verified_kernel.len(),
                RX_LOAD_SIZE
            ),
        ));
    }

    let mut elf = vec![0u8; PURE_OS_ELF_TOTAL_BYTES];

    // ------------------------------------------------------------------------
    // ELF64 Header (64 B)
    // ------------------------------------------------------------------------
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1); // e_version
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR); // e_entry
    write_u64_le(&mut elf, 32, 64); // e_phoff
    write_u64_le(&mut elf, 40, 0); // e_shoff (pure loader-view, zero sections)
    write_u32_le(&mut elf, 48, 0); // e_flags
    write_u16_le(&mut elf, 52, 64); // e_ehsize
    write_u16_le(&mut elf, 54, 56); // e_phentsize
    write_u16_le(&mut elf, 56, 3); // e_phnum: PT_LOAD[0] RX, PT_LOAD[1] RW, PT_NOTE PVH
    write_u16_le(&mut elf, 58, 0); // e_shentsize
    write_u16_le(&mut elf, 60, 0); // e_shnum
    write_u16_le(&mut elf, 62, 0); // e_shstrndx

    // ------------------------------------------------------------------------
    // Program Headers (3 * 56 B starting at offset 64)
    // ------------------------------------------------------------------------
    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + XEN note + 41,219 B Lean-proved kernel
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT + os_world + io_buf + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY (type = 18, owner = "Xen\0", entry = 0x0020_0000)
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // ------------------------------------------------------------------------
    // PT_LOAD[0] Payload (0x1000..0xD000): int3 trap-filled, then trampoline + note + verified kernel
    // ------------------------------------------------------------------------
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc); // int3 trap sled in unused RX space

    // Trampoline at 0x0020_0000
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    // XEN_ELFNOTE_PHYS32_ENTRY at 0x0020_0F00 (file offset 0x1F00)
    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4); // n_namesz = 4 ("Xen\0")
    write_u32_le(&mut elf, note_off + 4, 4); // n_descsz = 4 (u32 phys32 entry)
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY); // type = 18
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    // Lean-proved 41,219 B Pure Noble OS kernel at 0x0020_1000
    let kernel_file_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kernel_file_off..kernel_file_off + verified_kernel.len()].copy_from_slice(verified_kernel);

    // ------------------------------------------------------------------------
    // PT_LOAD[1] Payload (0xD000..0x12000): Static 4-level W^X page tables + 64-bit GDT
    // ------------------------------------------------------------------------
    let rw_start = RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + RW_LOAD_FILESZ;
    populate_static_wx_page_tables_and_gdt(&mut elf[rw_start..rw_end]);

    Ok(elf)
}

// ============================================================================
// 4. Fail-Closed Post-Emission Loader-View & W^X Self-Audit
// ============================================================================

/// Strictly audit the emitted PVH ELF64 binary (loader-view headers, 0 W+X `PT_LOAD`s,
/// valid `XEN_ELFNOTE_PHYS32_ENTRY`, exact 41,219 B Lean-proved kernel payload at
/// `0x0020_1000`, and static 4-level W^X + unmapped stack guard page-table invariants).
pub fn audit_pure_noble_os_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel_bytes: &[u8],
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid ELF64 little-endian identification header",
        ));
    }
    if read_u16_le(elf_bytes, 16)? != ET_EXEC || read_u16_le(elf_bytes, 18)? != EM_X86_64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "expected ET_EXEC + EM_X86_64",
        ));
    }
    if read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected e_entry (expected 0x00200000)",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum == 0 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid program header table geometry",
        ));
    }

    let mut load_ranges: Vec<(u64, u64)> = Vec::new();
    let mut exec_ranges: Vec<(u64, u64, usize)> = Vec::new();
    let mut rw_page_table_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff
            .checked_add(idx * phentsize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let p_align = read_u64_le(elf_bytes, base + 48)?;

        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment file range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                format!("segment {idx} exceeds ELF file bounds"),
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("PT_LOAD[{idx}] violates W^X (flags=0x{p_flags:x})"),
                    ));
                }
                if p_vaddr != p_paddr
                    || !p_vaddr.is_multiple_of(PAGE_SIZE as u64)
                    || !p_offset.is_multiple_of(PAGE_SIZE as u64)
                    || p_align != PAGE_SIZE as u64
                    || p_memsz < p_filesz
                {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("PT_LOAD[{idx}] failed 4 KiB identity alignment/size check"),
                    ));
                }
                let v_end = p_vaddr
                    .checked_add(p_memsz)
                    .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "vaddr overflow"))?;
                for &(prev_lo, prev_hi) in &load_ranges {
                    if p_vaddr < prev_hi && prev_lo < v_end {
                        return Err(CallError::new(
                            "E_PURE_OS_ELF_AUDIT",
                            format!("PT_LOAD[{idx}] overlaps previous PT_LOAD"),
                        ));
                    }
                }
                load_ranges.push((p_vaddr, v_end));
                if (p_flags & PF_X) != 0 {
                    exec_ranges.push((p_vaddr, p_vaddr + p_filesz, p_offset as usize));
                } else if (p_flags & PF_W) != 0 && p_vaddr == PML4_VADDR {
                    rw_page_table_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20 {
                    let namesz = read_u32_le(note, 0)?;
                    let descsz = read_u32_le(note, 4)?;
                    let n_type = read_u32_le(note, 8)?;
                    if namesz == 4
                        && descsz == 4
                        && n_type == XEN_ELFNOTE_PHYS32_ENTRY
                        && &note[12..16] == XEN_NOTE_OWNER
                    {
                        pvh_entry32 = Some(read_u32_le(note, 16)?);
                    }
                }
            }
            _ => {}
        }
    }

    // Verify valid PT_NOTE PVH entry inside executable PT_LOAD
    let entry32 = pvh_entry32.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing XEN_ELFNOTE_PHYS32_ENTRY (type=18, owner=\"Xen\\0\")",
        )
    })?;
    if u64::from(entry32) != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            format!("unexpected PVH phys32 entry 0x{entry32:08x}"),
        ));
    }

    // Extract and verify the exact 41,219 B Lean-proved kernel payload at 0x0020_1000
    let (rx_lo, rx_hi, rx_file_off) = exec_ranges
        .iter()
        .copied()
        .find(|&(lo, hi, _)| {
            KERNEL_TEXT_VADDR >= lo
                && KERNEL_TEXT_VADDR + (expected_kernel_bytes.len() as u64) <= hi
        })
        .ok_or_else(|| {
            CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "executable PT_LOAD missing 0x00201000 kernel range",
            )
        })?;
    let _ = rx_hi;
    let payload_off = rx_file_off + (KERNEL_TEXT_VADDR - rx_lo) as usize;
    let payload = &elf_bytes[payload_off..payload_off + expected_kernel_bytes.len()];
    if payload != expected_kernel_bytes {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "emitted ELF bytes at 0x00201000 do not match Lean-proved kernel bytes",
        ));
    }
    let payload_b3 = blake3::hash(payload).to_hex().to_string();
    if payload_b3 != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            format!(
                "emitted kernel payload BLAKE3 `{payload_b3}` != expected `{EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3}`"
            ),
        ));
    }

    // Verify static 4-level W^X + P=0 stack guard page table invariants
    let pt_base_off = rw_page_table_off.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "missing RW PT_LOAD segment at 0x0020C000 containing static page tables",
        )
    })?;
    let pt_off = pt_base_off + 3 * PAGE_SIZE;
    for i in 0..12usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0 check"),
            ));
        }
    }
    for i in 12..27usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + 27 * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("stack guard page 0x0021B000 PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in 28..32usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4B. NOS-4 Static 4-Level W^X Page Tables + GDT + 64-bit IDT + PVH ELF64
// ============================================================================

fn populate_nos4_static_wx_page_tables_gdt_idt(rw_segment: &mut [u8], idt_stubs_off: usize) {
    debug_assert_eq!(rw_segment.len(), NOS4_RW_LOAD_FILESZ);

    // Page 0 (0x0020_E000): PML4 -> PDPT at 0x0020_F000
    write_u64_le(rw_segment, 0, NOS4_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0020_F000): PDPT -> PD at 0x0021_0000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS4_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_0000): PD
    // Entry 0: 0..2 MiB identity RW+NX (PVH boot info)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 2..4 MiB -> 4 KiB PT at 0x0021_1000
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS4_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_1000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..14 (0x0020_0000..0x0020_E000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS4_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 14..54 (0x0020_E000..0x0023_6000): strict R+W+NX (P=1, RW=1, NX=1)
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 54 (0x0023_6000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 55..59 (0x0023_7000..0x0023_B000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_2000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at +0x18 (0x0021_2018)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS4_GDT_VADDR);
    // IDTR at +0x28 (0x0021_2028): limit = 32*16 - 1 = 511, base = 0x0021_2100
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS4_IDT_VADDR);

    // 32 x 16-byte 64-bit Interrupt Gates at +0x100 (0x0021_2100..0x0021_2300)
    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008); // 64-bit code selector
        rw_segment[off + 4] = 0x00; // IST = 0
        rw_segment[off + 5] = 0x8e; // Present | DPL=0 | 64-bit Interrupt Gate
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }
}

fn emit_nos4_pvh_elf64(
    trampoline: &[u8],
    verified_kernel: &[u8],
    net_frame_kernel: &[u8],
    blk_ring_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_NOS4_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-4 trampoline size {} exceeds page-0 budget",
                trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if net_frame_kernel.len() > PAGE_SIZE || blk_ring_kernel.len() > PAGE_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "extra Lean-proved kernel exceeds 4 KiB page slot",
        ));
    }

    let mut elf = vec![0u8; NOS4_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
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

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 48,444 B Lean-proved kernels (10 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT/IDT + os_world + VirtIO DMA + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS4_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS4_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS4_RW_LOAD_MEMSZ as u64);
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

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + note + 3 Lean-proved kernel images
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS4_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let k_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[k_off..k_off + verified_kernel.len()].copy_from_slice(verified_kernel);
    let nf_off = rx_start + NOS4_NET_FRAME_OFFSET_IN_RX;
    elf[nf_off..nf_off + net_frame_kernel.len()].copy_from_slice(net_frame_kernel);
    let br_off = rx_start + NOS4_BLK_RING_OFFSET_IN_RX;
    elf[br_off..br_off + blk_ring_kernel.len()].copy_from_slice(blk_ring_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 64-bit IDT
    let rw_start = NOS4_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS4_RW_LOAD_FILESZ;
    populate_nos4_static_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], idt_stubs_off);

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 3-kernel BLAKE3, and 64-bit IDT self-audit for NOS-4.
pub fn audit_nos4_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel: &[u8],
    expected_net_frame: &[u8],
    expected_blk_ring: &[u8],
    idt_stubs_off: usize,
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-4 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-4 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-4 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-4 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS4_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RW segment"))?;

    // Verify all 3 Lean-proved kernel payloads & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 3] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            expected_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            expected_net_frame,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            expected_blk_ring,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-4 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs + P=0 guard page
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS4_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-4 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates point to exact exception stubs in Page 0
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-4 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 5. Public Entrypoints
// ============================================================================

/// Compile all 8 verified Pure Noble OS kernels and assemble the complete zero-C11,
/// zero-Clang, zero-`ld.lld` PVH ELF64 image in memory (NOS-3 backwards-compatible mode).
pub fn build_pure_noble_os_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, callees) =
        compile_pure_os_kernel_bytes()?;
    let trampoline_bytes = assemble_pvh_trampoline()?;
    let elf_bytes = emit_pvh_elf64(&trampoline_bytes, &verified_kernel_bytes)?;
    audit_pure_noble_os_pvh_elf(&elf_bytes, &verified_kernel_bytes)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        idt_vectors: 0,
        callees,
    })
}

/// Compile all 10 verified Pure Noble OS kernels (`48,444 B` Lean-proved machine code) and assemble
/// the NOS-4 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with 64-bit IDT + VirtIO-blk
/// persistent CAFS + VirtIO-net UDP `4242` `NMSH v1` live mesh.
pub fn build_pure_noble_os_virtio_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);

    let (trampoline_bytes, idt_stubs_off) = assemble_nos4_trampoline()?;
    let elf_bytes = emit_nos4_pvh_elf64(
        &trampoline_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    audit_nos4_pvh_elf(
        &elf_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: true,
        virtio_net_mesh_enabled: true,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Build and write the standalone Pure Noble OS PVH ELF64 binary to disk (`enable_virtio = false`
/// for NOS-3 8-kernel mode, `enable_virtio = true` for NOS-4 10-kernel VirtIO + IDT mode).
pub fn run_build_pure_noble_os_with_virtio(
    args: &BuildPureNobleOsArgs,
    enable_virtio: bool,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = if enable_virtio {
        build_pure_noble_os_virtio_image()?
    } else {
        build_pure_noble_os_image()?
    };
    if let Some(parent) = args.output_path.parent() {
        if !parent.as_os_str().is_empty() && parent != Path::new(".") {
            std::fs::create_dir_all(parent).map_err(|e| {
                CallError::new(
                    "E_PURE_OS_IO",
                    format!("failed creating parent dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    std::fs::write(&args.output_path, &img.elf_bytes).map_err(|e| {
        CallError::new(
            "E_PURE_OS_IO",
            format!(
                "failed writing Pure Noble OS PVH ELF to {}: {e}",
                args.output_path.display()
            ),
        )
    })?;

    let tramp_len = img.trampoline_bytes.len();
    let extra_len = img.net_frame_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.blk_ring_kernel_bytes.as_ref().map_or(0, Vec::len);
    let verified_total_len = img.verified_kernel_bytes.len() + extra_len;
    let total_code = (tramp_len + verified_total_len) as f64;
    let verified_code_pct = (((verified_total_len as f64) / total_code) * 100_000.0).round() / 1000.0;

    Ok(PureNobleOsBuildReceipt {
        status: "ok".to_string(),
        built: true,
        output_path: args.output_path.display().to_string(),
        c_lines: 0,
        clang_invocations: 0,
        lld_invocations: 0,
        trampoline_bytes: tramp_len,
        verified_noble_os_bytes: verified_total_len,
        verified_code_pct,
        verified_kernels_count: img.callees.len() + 1,
        raw_linked_text_blake3: img.raw_linked_text_blake3,
        linked_text_blake3: img.linked_text_blake3,
        elf_size_bytes: img.elf_bytes.len(),
        elf_blake3: img.elf_blake3,
        pvh_phys32_entry_hex: format!("0x{RX_LOAD_VADDR:08x}"),
        kernel_entry_vaddr_hex: format!("0x{KERNEL_TEXT_VADDR:08x}"),
        wx_enforced: true,
        zero_wx_segments: true,
        stack_guard_unmapped: true,
        virtio_blk_driver_enabled: img.virtio_blk_driver_enabled,
        virtio_net_mesh_enabled: img.virtio_net_mesh_enabled,
        idt_vectors: img.idt_vectors,
        callees: img.callees,
    })
}

/// Build and write the standalone Pure Noble OS PVH ELF64 binary to disk and return a structured receipt.
/// Pass `--virtio` (or `--nos4`) on the CLI to emit the 10-kernel NOS-4 VirtIO-blk + VirtIO-net + IDT image;
/// default stays 100% backwards-compatible with NOS-3 (`41,219 B`, 8 kernels, `< 512 B` trampoline).
pub fn run_build_pure_noble_os(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let enable_virtio = std::env::args().any(|a| a == "--virtio" || a == "--nos4");
    run_build_pure_noble_os_with_virtio(args, enable_virtio)
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn count_call_targets(code: &[u8], target_vaddr: u64) -> usize {
        let mut count = 0usize;
        for idx in 0..code.len().saturating_sub(5) {
            if code[idx] == 0xe8 {
                let rel = i32::from_le_bytes([
                    code[idx + 1],
                    code[idx + 2],
                    code[idx + 3],
                    code[idx + 4],
                ]);
                let target = ((RX_LOAD_VADDR + (idx + 5) as u64) as i64) + i64::from(rel);
                if target == target_vaddr as i64 {
                    count += 1;
                }
            }
        }
        count
    }

    #[test]
    fn trampoline_assembles_under_512_bytes_with_valid_entry_and_calls() {
        let code = assemble_pvh_trampoline().expect("trampoline must assemble cleanly");
        assert!(
            code.len() <= MAX_TRAMPOLINE_BYTES,
            "trampoline {} B exceeds 511 B budget",
            code.len()
        );
        // Starts with cli; cld
        assert_eq!(&code[0..2], &[0xfa, 0xfc]);
        // Ends with ret (drain_tx helper)
        assert_eq!(*code.last().expect("non-empty"), 0xc3);

        // Verify exact two `call 0x0020_1000` sites point precisely to KERNEL_TEXT_VADDR
        let kernel_call_sites = count_call_targets(&code, KERNEL_TEXT_VADDR);
        assert_eq!(
            kernel_call_sites, 2,
            "expected exactly 2 calls to os_pure_kernel_step (BOOT_INIT + SHELL_STEP)"
        );
    }

    #[test]
    fn builds_and_audits_zero_c_pure_noble_os_pvh_elf() {
        let img = build_pure_noble_os_image().expect("pure Noble OS image build must succeed");
        assert_eq!(img.verified_kernel_bytes.len(), EXPECTED_PURE_OS_KERNEL_LEN);
        assert_eq!(
            img.raw_linked_text_blake3,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
        );
        assert_eq!(img.callees.len(), 7);
        assert_eq!(img.elf_bytes.len(), PURE_OS_ELF_TOTAL_BYTES);
        assert!(img.trampoline_bytes.len() <= MAX_TRAMPOLINE_BYTES);

        // Negative control 1: tampering 1 byte in PT_LOAD[0] kernel payload fails audit
        let mut tampered_payload = img.elf_bytes.clone();
        tampered_payload[RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX] ^= 0x01;
        let err = audit_pure_noble_os_pvh_elf(&tampered_payload, &img.verified_kernel_bytes)
            .expect_err("tampered kernel payload must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 2: setting W+X on PT_LOAD[0] fails audit
        let mut wx_elf = img.elf_bytes.clone();
        write_u32_le(&mut wx_elf, 64 + 4, PF_R | PF_W | PF_X);
        let err = audit_pure_noble_os_pvh_elf(&wx_elf, &img.verified_kernel_bytes)
            .expect_err("W+X PT_LOAD must fail audit");
        assert_eq!(err.code, "E_PURE_OS_WX_VIOLATION");

        // Negative control 3: mapping stack guard page 0x0021B000 fails audit
        let mut bad_guard = img.elf_bytes.clone();
        let guard_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 27 * 8;
        write_u64_le(&mut bad_guard, guard_pte_off, STACK_GUARD_VADDR | PTE_PRESENT);
        let err = audit_pure_noble_os_pvh_elf(&bad_guard, &img.verified_kernel_bytes)
            .expect_err("present stack guard page must fail audit");
        assert_eq!(err.code, "E_PURE_OS_GUARD_PAGE");
    }

    #[test]
    fn builds_and_audits_nos4_virtio_mesh_pure_noble_os_pvh_elf() {
        let img =
            build_pure_noble_os_virtio_image().expect("NOS-4 VirtIO Pure Noble OS build must pass");
        let nf = img
            .net_frame_kernel_bytes
            .as_ref()
            .expect("os_net_frame bytes present");
        let br = img
            .blk_ring_kernel_bytes
            .as_ref()
            .expect("os_virtio_blk_ring bytes present");

        let verified_total = img.verified_kernel_bytes.len() + nf.len() + br.len();
        assert_eq!(verified_total, EXPECTED_NOS4_VERIFIED_BYTES);
        assert_eq!(img.callees.len() + 1, 10);
        assert!(img.virtio_blk_driver_enabled);
        assert!(img.virtio_net_mesh_enabled);
        assert_eq!(img.idt_vectors, 32);
        assert!(
            img.trampoline_bytes.len() <= MAX_NOS4_TRAMPOLINE_BYTES,
            "NOS-4 trampoline {} B exceeds {} B budget",
            img.trampoline_bytes.len(),
            MAX_NOS4_TRAMPOLINE_BYTES
        );
        let verified_pct =
            (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
        assert!(
            verified_pct > 95.0,
            "NOS-4 verified code ratio {verified_pct:.3}% must exceed 95%"
        );

        // Verify call sites to all 3 Lean-proved kernel entrypoints
        assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 4);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_NET_FRAME_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_BLK_RING_VADDR) >= 2);

        let (_, idt_stubs_off) = assemble_nos4_trampoline().expect("reassemble");

        // Negative control 1: tampering 1 byte in os_net_frame payload fails audit
        let mut tampered_nf = img.elf_bytes.clone();
        tampered_nf[RX_LOAD_FILE_OFFSET as usize + NOS4_NET_FRAME_OFFSET_IN_RX] ^= 0x01;
        let err = audit_nos4_pvh_elf(&tampered_nf, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("tampered os_net_frame must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 2: tampering 1 byte in os_virtio_blk_ring payload fails audit
        let mut tampered_br = img.elf_bytes.clone();
        tampered_br[RX_LOAD_FILE_OFFSET as usize + NOS4_BLK_RING_OFFSET_IN_RX] ^= 0x01;
        let err = audit_nos4_pvh_elf(&tampered_br, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("tampered os_virtio_blk_ring must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 3: corrupting an IDT gate fails audit
        let mut bad_idt = img.elf_bytes.clone();
        let idt_gate_off = NOS4_RW_LOAD_FILE_OFFSET as usize + 4 * PAGE_SIZE + 0x100 + 13 * 16;
        bad_idt[idt_gate_off + 5] = 0x00; // clear Present bit on #GP gate
        let err = audit_nos4_pvh_elf(&bad_idt, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("corrupted IDT gate must fail audit");
        assert_eq!(err.code, "E_PURE_OS_IDT_AUDIT");
    }
}
