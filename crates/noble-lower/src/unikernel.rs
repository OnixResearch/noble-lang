//! Bare-Metal x86_64 PVH Direct-Boot Unikernel Builder (`GPU-HW-52`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]` via crate root) builder that:
//! 1. Extracts & loader-view-validates verified `.pcc.so` AVX-512BW kernels (`K1` & `K5`)
//!    via `pcc_elf::extract_elf_symbol_text` and `pcc_mem::read_mem_pcc_note_from_elf`.
//! 2. Verifies BLAKE3(`"noble-pcc-text/v1\0" || .text`) against BOTH caller-pinned
//!    expected digests AND the `.note.noble.proof` v3 carrier (`E_UNIKERNEL_TEXT_HASH_MISMATCH`
//!    / `E_UNIKERNEL_UNVERIFIED_PAYLOAD` on any mismatch, missing proof, or non-standard axiom).
//! 3. Emits & links a compact (`< 64 KB`), zero-libc, zero-Linux x86_64 PVH ELF64 executable
//!    containing:
//!    - `PT_NOTE` `XEN_ELFNOTE_PHYS32_ENTRY` (`type = 18`, owner `"Xen"`), booting natively
//!      in both Cloud Hypervisor (`--kernel`) and QEMU KVM (`-kernel`).
//!    - Strict W^X `PT_LOAD` segments (`PF_R|PF_X`, `PF_R`, `PF_R|PF_W`; zero `W+X`).
//!    - 4-level 4 KB hardware W^X page tables (`CR0.WP=1`, `EFER.NXE=1`) + 5 unmapped `P=0`
//!      hardware guard pages (`stack_guard_lo`, `out_guard_lo`, `out_guard_hi`,
//!      `input_guard_lo`, `input_guard_hi`).
//!    - Minimal 64-bit IDT (vectors `0..31`) reporting `#UD`/`#GP`/`#PF` (`CR2`, `err_code`)
//!      over `COM1` (`0x3F8`) and cleanly powering off the VM.
//!    - Standalone no-libc BLAKE3 hashing the finalized hardware-`RX` `.text.noble_verified`
//!      page in-guest prior to executing any verified instruction.
//!    - Live Ring-0 `CPUID` + `xsetbv(0, 0xE7)` AVX-512BW execution of `K1` and full-`u8` `K5`
//!      across 12 `P=0`-guard-flush boundary lengths plus full `1 MB` scans.
//! 4. Post-link verifies the emitted ELF64 (`PT_NOTE` PVH entry, strict W^X, `< 64 KB`,
//!    exact `.text.noble_verified` byte layout) before returning a receipt.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_pcc::pcc_elf::{extract_elf_symbol_text, PccElfError, PCC_TEXT_DOMAIN};
use crate::pcc_mem::{
    read_mem_pcc_note_from_elf, validate_mem_proof_note_carrier, NoblePccMemProofNote,
    PCC_MEM_PROOF_SCHEMA_V3,
};
use crate::avx2_emit::{emit_resp_index_avx512_text, package_pic_text_as_elf64_so};
use crate::emit_kernels::{
    emit_bytes_eq_avx512_text, emit_fnv1a_text, emit_rfc1071_cksum_text, Fnv1aParams,
    FNV1A_STD_OFFSET_BASIS, FNV1A_STD_PRIME,
};
use crate::store_world_emit::compile_store_world_ssa_with_sw_store;
use crate::store_world_regalloc::compile_store_world_regalloc;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use crate::unikernel_blk::{NOBLE_BLK_C, NOBLE_BLK_H};
use crate::unikernel_mesh::{NOBLE_MESH_C, NOBLE_MESH_H};
use crate::unikernel_net::{UNIKERNEL_NET_C, UNIKERNEL_NET_H};
use crate::unikernel_os::{NOBLE_OS_C, NOBLE_OS_H, NOBLE_OS_IDT_ASM};
use crate::unikernel_resp::{UNIKERNEL_RESP_C, UNIKERNEL_RESP_H};
use crate::x86_typed::{
    AluOp, BranchRelaxPolicy, CondCode, DispKind, Gpr, LapInst, MemWidth, RegAllocInst, SibScale,
    SubWidth, SuperoptTypedInst, TypedAsmProgram,
};

pub const DEFAULT_CLANG_BIN: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
pub const DEFAULT_LLD_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/ld.lld";

/// Single compile-time C optimization flag shared unconditionally across ALL unikernel
/// kernel modes (2/4/6/7-kernel) so mode-conditional optimizer divergence is impossible
/// by construction.
pub const UNIKERNEL_C_OPT_FLAG: &str = "-O2";

pub const DEFAULT_K1_FN: &str = "resp_wire_ctrl_scan";
pub const DEFAULT_K5_FN: &str = "utf8_high_ascii_scan";
pub const DEFAULT_RESP_INDEX_FN: &str = "resp_index_lf";
pub const DEFAULT_FNV1A_FN: &str = "fnv1a_hash_u8";
pub const DEFAULT_BYTES_EQ_FN: &str = "noble_bytes_eq_avx512";
pub const DEFAULT_CKSUM_FN: &str = "rfc1071_cksum_u8";
pub const DEFAULT_VIRTIO_CONSUME_FN: &str = "virtio_rx_consume_validate";
pub const DEFAULT_VIRTIO_RECYCLE_FN: &str = "virtio_rx_recycle_avail";
pub const DEFAULT_VIRTIO_TX_RECLAIM_FN: &str = "virtio_tx_reclaim_used";
pub const DEFAULT_VIRTIO_TX_SUBMIT_FN: &str = "virtio_tx_submit_avail";
pub const DEFAULT_RESP_CMD_ROUTER_FN: &str = "resp_cmd_router";
pub const DEFAULT_GUEST_IP: [u8; 4] = [10, 0, 2, 15];
pub const DEFAULT_GATEWAY_IP: [u8; 4] = [10, 0, 2, 2];

/// Emits the exact 119-byte standalone PIC x86_64 machine bytes proved in
/// `verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean` (`virtio_rx_consume_validate_sound`)
/// via LAP typed instructions.
pub fn emit_virtio_rx_consume_text() -> Vec<u8> {
    let mut asm = TypedAsmProgram::<LapInst>::new();
    let ret_zero = asm.new_label();
    let ret_neg1 = asm.new_label();
    let ret_neg2 = asm.new_label();
    let ret_neg3 = asm.new_label();

    asm.push(LapInst::base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U16,
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        disp: DispKind::Disp8(2),
    }));
    asm.push(LapInst::base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U16,
        dst: Gpr::R8,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
    }));
    asm.push(LapInst::Cmp32RR {
        lhs: Gpr::Rax,
        rhs: Gpr::R8,
    });
    asm.jcc(CondCode::Eq, ret_zero);
    asm.push(LapInst::Lfence);
    asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
        dst: Gpr::R9,
        src: Gpr::R8,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm32: 0xff,
    }));
    asm.push(LapInst::LoadMemIdxScaledDisp {
        width: MemWidth::U32,
        dst: Gpr::R10,
        base: Gpr::Rdi,
        idx: Gpr::R9,
        scale: SibScale::Scale8,
        disp: DispKind::Disp8(4),
    });
    asm.push(LapInst::LoadMemIdxScaledDisp {
        width: MemWidth::U32,
        dst: Gpr::R11,
        base: Gpr::Rdi,
        idx: Gpr::R9,
        scale: SibScale::Scale8,
        disp: DispKind::Disp8(8),
    });
    asm.push(LapInst::Cmp32RI32 {
        lhs: Gpr::R10,
        imm32: 256,
    });
    asm.jcc(CondCode::Uge, ret_neg1);
    asm.push(LapInst::base(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U8,
        dst: Gpr::Rax,
        base: Gpr::Rsi,
        idx: Gpr::R10,
    }));
    asm.push(LapInst::Cmp32RI8 {
        lhs: Gpr::Rax,
        imm8: 1,
    });
    asm.jcc(CondCode::Ne, ret_neg2);
    asm.push(LapInst::base(RegAllocInst::CmpRR {
        lhs: Gpr::R11,
        rhs: Gpr::Rcx,
    }));
    asm.jcc(CondCode::Sgt, ret_neg3);
    asm.push(LapInst::StoreMemIdxImm8 {
        base: Gpr::Rsi,
        idx: Gpr::R10,
        imm8: 0,
    });
    asm.push(LapInst::IncReg32(Gpr::R8));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R8,
        imm32: 0xffff,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
        src: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rdx,
        disp: DispKind::Disp8(8),
        src: Gpr::R10,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rdx,
        disp: DispKind::Disp8(16),
        src: Gpr::R11,
    }));
    asm.push(LapInst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::Rax,
        imm: 1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_zero);
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rax }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg1);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg2);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -2,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg3);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -3,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("virtio_rx_consume LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 119);
    out
}

/// Emits the exact 84-byte standalone PIC x86_64 machine bytes proved in
/// `verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean` (`virtio_rx_recycle_avail_sound`)
/// via LAP typed instructions.
pub fn emit_virtio_rx_recycle_text() -> Vec<u8> {
    let mut asm = TypedAsmProgram::<LapInst>::new();
    let ret_neg1 = asm.new_label();
    let ret_neg2 = asm.new_label();

    asm.push(LapInst::base(RegAllocInst::CmpRI32 {
        lhs: Gpr::Rcx,
        imm32: 256,
    }));
    asm.jcc(CondCode::Uge, ret_neg1);
    asm.push(LapInst::base(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U8,
        dst: Gpr::Rax,
        base: Gpr::Rsi,
        idx: Gpr::Rcx,
    }));
    asm.push(LapInst::Test32Self(Gpr::Rax));
    asm.jcc(CondCode::Ne, ret_neg2);
    asm.push(LapInst::StoreMemIdxImm8 {
        base: Gpr::Rsi,
        idx: Gpr::Rcx,
        imm8: 1,
    });
    asm.push(LapInst::base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U16,
        dst: Gpr::R8,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
        dst: Gpr::R9,
        src: Gpr::R8,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm32: 0xff,
    }));
    asm.push(LapInst::StoreMemIdxScaledDisp {
        width: MemWidth::U16,
        base: Gpr::Rdi,
        idx: Gpr::R9,
        scale: SibScale::Scale2,
        disp: DispKind::Disp8(4),
        src: Gpr::Rcx,
    });
    asm.push(LapInst::Sfence);
    asm.push(LapInst::IncReg32(Gpr::R8));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R8,
        imm32: 0xffff,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U16,
        base: Gpr::Rdi,
        disp: DispKind::Disp8(2),
        src: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
        src: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::Rax,
        imm: 1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg1);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg2);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -2,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("virtio_rx_recycle LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 84);
    out
}

/// Emits the exact 96-byte standalone PIC x86_64 machine bytes proved in
/// `verification/gpu-lower/proofs/X86_64VirtioTxSem.lean` (`virtio_tx_reclaim_used_sound`)
/// via LAP typed instructions.
pub fn emit_virtio_tx_reclaim_text() -> Vec<u8> {
    let mut asm = TypedAsmProgram::<LapInst>::new();
    let ret_zero = asm.new_label();
    let ret_neg1 = asm.new_label();
    let ret_neg2 = asm.new_label();

    asm.push(LapInst::base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U16,
        dst: Gpr::Rax,
        base: Gpr::Rdi,
        disp: DispKind::Disp8(2),
    }));
    asm.push(LapInst::base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U16,
        dst: Gpr::R8,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
    }));
    asm.push(LapInst::Cmp32RR {
        lhs: Gpr::Rax,
        rhs: Gpr::R8,
    });
    asm.jcc(CondCode::Eq, ret_zero);
    asm.push(LapInst::Lfence);
    asm.push(LapInst::Superopt(SuperoptTypedInst::Mov32ZextRR {
        dst: Gpr::R9,
        src: Gpr::R8,
    }));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R9,
        imm32: 0xff,
    }));
    asm.push(LapInst::LoadMemIdxScaledDisp {
        width: MemWidth::U32,
        dst: Gpr::R10,
        base: Gpr::Rdi,
        idx: Gpr::R9,
        scale: SibScale::Scale8,
        disp: DispKind::Disp8(4),
    });
    asm.push(LapInst::Cmp32RI32 {
        lhs: Gpr::R10,
        imm32: 256,
    });
    asm.jcc(CondCode::Uge, ret_neg1);
    asm.push(LapInst::base(RegAllocInst::LoadMemIdxSubCompact {
        width: SubWidth::U8,
        dst: Gpr::Rax,
        base: Gpr::Rsi,
        idx: Gpr::R10,
    }));
    asm.push(LapInst::Cmp32RI8 {
        lhs: Gpr::Rax,
        imm8: 1,
    });
    asm.jcc(CondCode::Ne, ret_neg2);
    asm.push(LapInst::StoreMemIdxImm8 {
        base: Gpr::Rsi,
        idx: Gpr::R10,
        imm8: 0,
    });
    asm.push(LapInst::IncReg32(Gpr::R8));
    asm.push(LapInst::Superopt(SuperoptTypedInst::Alu32RI32 {
        op: AluOp::Band,
        dst: Gpr::R8,
        imm32: 0xffff,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rdx,
        disp: DispKind::Zero,
        src: Gpr::R8,
    }));
    asm.push(LapInst::base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rcx,
        disp: DispKind::Zero,
        src: Gpr::R10,
    }));
    asm.push(LapInst::base(RegAllocInst::MovImm32Z {
        dst: Gpr::Rax,
        imm: 1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_zero);
    asm.push(LapInst::base(RegAllocInst::XorSelf32 { dst: Gpr::Rax }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg1);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -1,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    asm.bind_label(ret_neg2);
    asm.push(LapInst::base(RegAllocInst::MovImm32S {
        dst: Gpr::Rax,
        imm: -2,
    }));
    asm.push(LapInst::base(RegAllocInst::Ret));

    let out = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .expect("virtio_tx_reclaim LAP program must encode")
        .bytes;
    debug_assert_eq!(out.len(), 96);
    out
}

/// Emits the exact 84-byte standalone PIC x86_64 machine bytes proved in
/// `verification/gpu-lower/proofs/X86_64VirtioTxSem.lean` (`virtio_tx_submit_avail_sound`)
/// via LAP typed instructions.
pub fn emit_virtio_tx_submit_text() -> Vec<u8> {
    emit_virtio_rx_recycle_text()
}

pub fn parse_ipv4_octets(raw: &str) -> Result<[u8; 4], PccElfError> {
    let parts: Vec<&str> = raw.trim().split('.').collect();
    if parts.len() != 4 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_USAGE",
            format!("invalid IPv4 address `{raw}` (expected a.b.c.d)"),
        ));
    }
    let mut out = [0u8; 4];
    for (i, part) in parts.iter().enumerate() {
        out[i] = part.parse::<u8>().map_err(|_| {
            PccElfError::new(
                "E_UNIKERNEL_USAGE",
                format!("invalid IPv4 octet `{part}` in `{raw}`"),
            )
        })?;
    }
    Ok(out)
}

pub fn format_ipv4_octets(octets: [u8; 4]) -> String {
    format!("{}.{}.{}.{}", octets[0], octets[1], octets[2], octets[3])
}

pub const UNIKERNEL_MAX_ELF_BYTES: usize = 65_536;
pub const UNIKERNEL_RESP_MAX_ELF_BYTES: usize = 81_920;
/// Noble OS ELF budget (256 KiB: OS-1..OS-4 + 9 additional 4 KiB hardware-RX `.text.noble_verified`
/// pages for the 9 Lean-proved Pure Noble SSA OS engines). Standard PVH/RESP budgets are unchanged.
pub const UNIKERNEL_OS_MAX_ELF_BYTES: usize = 262_144;
const EMBEDDED_RESP_CMD_ROUTER_NSSA: &str =
    include_str!("../../../kernels/nssa2/resp_cmd_router.nssa");
const EMBEDDED_PVH_TCP_ARP_TX_NSSA: &str =
    include_str!("../../../kernels/nssa2/pvh_tcp_arp_tx.nssa");
pub const DEFAULT_PVH_TCP_ARP_TX_FN: &str = "pvh_tcp_arp_tx_exec";
const EMBEDDED_OS_CAP_ARENA_NSSA: &str =
    include_str!("../../../kernels/os/os_cap_arena.nssa");
const EMBEDDED_OS_LINEAR_RING_NSSA: &str =
    include_str!("../../../kernels/os/os_linear_ring.nssa");
const EMBEDDED_OS_CAFS_ENGINE_NSSA: &str =
    include_str!("../../../kernels/os/os_cafs_engine.nssa");
const EMBEDDED_OS_SIP_EXEC_NSSA: &str =
    include_str!("../../../kernels/os/os_sip_exec.nssa");
const EMBEDDED_OS_MESH_PROTO_NSSA: &str =
    include_str!("../../../kernels/os/os_mesh_proto.nssa");
const EMBEDDED_OS_NET_FRAME_NSSA: &str =
    include_str!("../../../kernels/os/os_net_frame.nssa");
const EMBEDDED_OS_KV_ENGINE_NSSA: &str =
    include_str!("../../../kernels/os/os_kv_engine.nssa");
const EMBEDDED_OS_VIRTIO_BLK_RING_NSSA: &str =
    include_str!("../../../kernels/os/os_virtio_blk_ring.nssa");
const EMBEDDED_OS_SHELL_PARSE_NSSA: &str =
    include_str!("../../../kernels/os/os_shell_parse.nssa");
pub const DEFAULT_OS_CAP_ARENA_FN: &str = "os_cap_arena_exec";
pub const DEFAULT_OS_LINEAR_RING_FN: &str = "os_linear_ring_exec";
pub const DEFAULT_OS_CAFS_ENGINE_FN: &str = "os_cafs_engine_exec";
pub const DEFAULT_OS_SIP_EXEC_FN: &str = "os_sip_exec_step";
pub const DEFAULT_OS_MESH_PROTO_FN: &str = "os_mesh_proto_exec";
pub const DEFAULT_OS_NET_FRAME_FN: &str = "os_net_frame_exec";
pub const DEFAULT_OS_KV_ENGINE_FN: &str = "os_kv_engine_exec";
pub const DEFAULT_OS_VIRTIO_BLK_RING_FN: &str = "os_virtio_blk_ring_exec";
pub const DEFAULT_OS_SHELL_PARSE_FN: &str = "os_shell_parse_exec";
pub const UNIKERNEL_VERIFIED_SLOT_BYTES: usize = 2_048;
pub const UNIKERNEL_VERIFIED_4SLOT_BYTES: usize = 1_024;
pub const UNIKERNEL_VERIFIED_6SLOT_BYTES: usize = 512;
pub const UNIKERNEL_VERIFIED_PAGE_BYTES: usize = 4_096;
pub const UNIKERNEL_VERIFIED_7SLOT_PAGE_BYTES: usize = 2 * UNIKERNEL_VERIFIED_PAGE_BYTES;
pub const UNIKERNEL_VERIFIED_9SLOT_PAGE_BYTES: usize = 2 * UNIKERNEL_VERIFIED_PAGE_BYTES;
pub const UNIKERNEL_VERIFIED_10SLOT_PAGE_BYTES: usize = 3 * UNIKERNEL_VERIFIED_PAGE_BYTES;
pub const UNIKERNEL_VERIFIED_14SLOT_PAGE_BYTES: usize = 7 * UNIKERNEL_VERIFIED_PAGE_BYTES;
pub const UNIKERNEL_VERIFIED_18SLOT_PAGE_BYTES: usize = 11 * UNIKERNEL_VERIFIED_PAGE_BYTES;
pub const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;
pub const XEN_NOTE_OWNER: &[u8] = b"Xen\0";

const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_NOTE: u32 = 4;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

const STANDARD_LEAN_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnikernelDiagnosticMode {
    Normal,
    WxWriteFault,
    GuardReadFault,
    TamperRxHash,
    StubIndexer,
    StubCksum,
    TamperFnv1a,
    TamperBytesEq,
    TamperCksum,
    StubVirtioConsume,
    TamperVirtioConsume,
    TamperVirtioRecycle,
    TamperRespCmdRouter,
    StubCmdRouter,
    WxWriteFaultPage1,
    TamperVirtioTxReclaim,
    TamperVirtioTxSubmit,
    TamperTcpArpTx,
    StubTcpArpTx,
}

impl UnikernelDiagnosticMode {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "normal" => Ok(Self::Normal),
            "wx-write-fault" => Ok(Self::WxWriteFault),
            "guard-read-fault" => Ok(Self::GuardReadFault),
            "tamper-rx-hash" => Ok(Self::TamperRxHash),
            "stub-indexer" => Ok(Self::StubIndexer),
            "stub-cksum" => Ok(Self::StubCksum),
            "tamper-fnv1a" => Ok(Self::TamperFnv1a),
            "tamper-bytes-eq" => Ok(Self::TamperBytesEq),
            "tamper-cksum" => Ok(Self::TamperCksum),
            "stub-virtio-consume" => Ok(Self::StubVirtioConsume),
            "tamper-virtio-consume" => Ok(Self::TamperVirtioConsume),
            "tamper-virtio-recycle" => Ok(Self::TamperVirtioRecycle),
            "tamper-resp-cmd-router" => Ok(Self::TamperRespCmdRouter),
            "stub-cmd-router" => Ok(Self::StubCmdRouter),
            "wx-write-fault-page1" => Ok(Self::WxWriteFaultPage1),
            "tamper-virtio-tx-reclaim" => Ok(Self::TamperVirtioTxReclaim),
            "tamper-virtio-tx-submit" => Ok(Self::TamperVirtioTxSubmit),
            "tamper-tcp-arp-tx" => Ok(Self::TamperTcpArpTx),
            "stub-tcp-arp-tx" => Ok(Self::StubTcpArpTx),
            other => Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                format!(
                    "unsupported --diagnostic-mode `{other}` (expected normal|wx-write-fault|wx-write-fault-page1|guard-read-fault|tamper-rx-hash|stub-indexer|stub-cksum|tamper-fnv1a|tamper-bytes-eq|tamper-cksum|stub-virtio-consume|tamper-virtio-consume|tamper-virtio-recycle|tamper-virtio-tx-reclaim|tamper-virtio-tx-submit|tamper-resp-cmd-router|stub-cmd-router|tamper-tcp-arp-tx|stub-tcp-arp-tx)"
                ),
            )),
        }
    }

    pub const fn as_c_enum_int(self) -> u32 {
        match self {
            Self::Normal => 0,
            Self::WxWriteFault => 1,
            Self::GuardReadFault => 2,
            Self::TamperRxHash => 3,
            Self::StubIndexer => 4,
            Self::StubCksum => 5,
            Self::TamperFnv1a => 6,
            Self::TamperBytesEq => 7,
            Self::TamperCksum => 8,
            Self::StubVirtioConsume => 9,
            Self::TamperVirtioConsume => 10,
            Self::TamperVirtioRecycle => 11,
            Self::TamperRespCmdRouter => 12,
            Self::StubCmdRouter => 13,
            Self::WxWriteFaultPage1 => 14,
            Self::TamperVirtioTxReclaim => 15,
            Self::TamperVirtioTxSubmit => 16,
            Self::TamperTcpArpTx => 17,
            Self::StubTcpArpTx => 18,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::WxWriteFault => "wx-write-fault",
            Self::GuardReadFault => "guard-read-fault",
            Self::TamperRxHash => "tamper-rx-hash",
            Self::StubIndexer => "stub-indexer",
            Self::StubCksum => "stub-cksum",
            Self::TamperFnv1a => "tamper-fnv1a",
            Self::TamperBytesEq => "tamper-bytes-eq",
            Self::TamperCksum => "tamper-cksum",
            Self::StubVirtioConsume => "stub-virtio-consume",
            Self::TamperVirtioConsume => "tamper-virtio-consume",
            Self::TamperVirtioRecycle => "tamper-virtio-recycle",
            Self::TamperRespCmdRouter => "tamper-resp-cmd-router",
            Self::StubCmdRouter => "stub-cmd-router",
            Self::WxWriteFaultPage1 => "wx-write-fault-page1",
            Self::TamperVirtioTxReclaim => "tamper-virtio-tx-reclaim",
            Self::TamperVirtioTxSubmit => "tamper-virtio-tx-submit",
            Self::TamperTcpArpTx => "tamper-tcp-arp-tx",
            Self::StubTcpArpTx => "stub-tcp-arp-tx",
        }
    }

    pub const fn tampered_slot_index(self) -> Option<usize> {
        match self {
            Self::TamperRxHash => Some(0),
            Self::TamperFnv1a => Some(1),
            Self::TamperBytesEq => Some(2),
            Self::TamperCksum => Some(3),
            Self::TamperVirtioConsume => Some(4),
            Self::TamperVirtioRecycle => Some(5),
            Self::TamperRespCmdRouter => Some(6),
            _ => None,
        }
    }

    pub const fn tampered_slot_index_9slot(self) -> Option<usize> {
        match self {
            Self::TamperRxHash => Some(0),
            Self::TamperFnv1a => Some(1),
            Self::TamperBytesEq => Some(2),
            Self::TamperCksum => Some(3),
            Self::TamperVirtioConsume => Some(4),
            Self::TamperVirtioRecycle => Some(5),
            Self::TamperVirtioTxReclaim => Some(6),
            Self::TamperVirtioTxSubmit => Some(7),
            Self::TamperRespCmdRouter => Some(8),
            _ => None,
        }
    }

    pub const fn tampered_slot_index_10slot(self) -> Option<usize> {
        match self {
            Self::TamperTcpArpTx => Some(9),
            other => other.tampered_slot_index_9slot(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnikernelMode {
    #[default]
    SelfTest,
    RespServer,
    NobleOs,
}

impl UnikernelMode {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "selftest" => Ok(Self::SelfTest),
            "resp-server" => Ok(Self::RespServer),
            "noble-os" => Ok(Self::NobleOs),
            other => Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                format!("unsupported --mode `{other}` (expected selftest|resp-server|noble-os)"),
            )),
        }
    }

    pub const fn as_c_enum_int(self) -> u32 {
        match self {
            Self::SelfTest => 0,
            Self::RespServer | Self::NobleOs => 1,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SelfTest => "selftest",
            Self::RespServer => "resp-server",
            Self::NobleOs => "noble-os",
        }
    }

    pub const fn max_elf_bytes(self) -> usize {
        match self {
            Self::SelfTest => UNIKERNEL_MAX_ELF_BYTES,
            Self::RespServer => UNIKERNEL_RESP_MAX_ELF_BYTES,
            Self::NobleOs => UNIKERNEL_OS_MAX_ELF_BYTES,
        }
    }

    pub const fn uses_net_resp(self) -> bool {
        matches!(self, Self::RespServer | Self::NobleOs)
    }

    pub const fn is_noble_os(self) -> bool {
        matches!(self, Self::NobleOs)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum NobleOsVmmTarget {
    #[default]
    CloudHypervisor,
    Qemu,
}

impl NobleOsVmmTarget {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "cloud-hypervisor" | "chv" => Ok(Self::CloudHypervisor),
            "qemu" | "qemu-kvm" => Ok(Self::Qemu),
            other => Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                format!("unsupported --vmm `{other}` (expected cloud-hypervisor|qemu)"),
            )),
        }
    }

    pub const fn default_guest_ip(self) -> [u8; 4] {
        match self {
            Self::CloudHypervisor => [172, 16, 2, 54],
            Self::Qemu => [10, 0, 2, 15],
        }
    }

    pub const fn default_gateway_ip(self) -> [u8; 4] {
        match self {
            Self::CloudHypervisor => [172, 16, 2, 1],
            Self::Qemu => [10, 0, 2, 2],
        }
    }
}

#[derive(Clone, Debug)]
pub struct BuildNobleOsArgs {
    pub output_path: PathBuf,
    pub vmm: NobleOsVmmTarget,
    pub guest_ip: Option<[u8; 4]>,
    pub gateway_ip: Option<[u8; 4]>,
    pub resp_index_pcc_path: Option<PathBuf>,
    pub resp_index_expected_blake3: Option<String>,
    pub fnv1a_pcc_path: Option<PathBuf>,
    pub fnv1a_expected_blake3: Option<String>,
    pub bytes_eq_pcc_path: Option<PathBuf>,
    pub bytes_eq_expected_blake3: Option<String>,
    pub cksum_pcc_path: Option<PathBuf>,
    pub cksum_expected_blake3: Option<String>,
    pub virtio_consume_pcc_path: Option<PathBuf>,
    pub virtio_consume_expected_blake3: Option<String>,
    pub virtio_recycle_pcc_path: Option<PathBuf>,
    pub virtio_recycle_expected_blake3: Option<String>,
    pub virtio_tx_reclaim_pcc_path: Option<PathBuf>,
    pub virtio_tx_reclaim_expected_blake3: Option<String>,
    pub virtio_tx_submit_pcc_path: Option<PathBuf>,
    pub virtio_tx_submit_expected_blake3: Option<String>,
    pub resp_cmd_router_pcc_path: Option<PathBuf>,
    pub resp_cmd_router_expected_blake3: Option<String>,
    pub diagnostic_mode: UnikernelDiagnosticMode,
    pub clang_bin: PathBuf,
    pub lld_bin: PathBuf,
}

#[derive(Clone, Debug)]
pub struct BuildUnikernelArgs {
    pub k1_pcc_path: Option<PathBuf>,
    pub k1_expected_blake3: Option<String>,
    pub k1_fn_name: String,
    pub k5_pcc_path: Option<PathBuf>,
    pub k5_expected_blake3: Option<String>,
    pub k5_fn_name: String,
    pub resp_index_pcc_path: Option<PathBuf>,
    pub resp_index_expected_blake3: Option<String>,
    pub resp_index_fn_name: String,
    pub fnv1a_pcc_path: Option<PathBuf>,
    pub fnv1a_expected_blake3: Option<String>,
    pub fnv1a_fn_name: String,
    pub bytes_eq_pcc_path: Option<PathBuf>,
    pub bytes_eq_expected_blake3: Option<String>,
    pub bytes_eq_fn_name: String,
    pub cksum_pcc_path: Option<PathBuf>,
    pub cksum_expected_blake3: Option<String>,
    pub cksum_fn_name: String,
    pub virtio_consume_pcc_path: Option<PathBuf>,
    pub virtio_consume_expected_blake3: Option<String>,
    pub virtio_consume_fn_name: String,
    pub virtio_recycle_pcc_path: Option<PathBuf>,
    pub virtio_recycle_expected_blake3: Option<String>,
    pub virtio_recycle_fn_name: String,
    pub virtio_tx_reclaim_pcc_path: Option<PathBuf>,
    pub virtio_tx_reclaim_expected_blake3: Option<String>,
    pub virtio_tx_reclaim_fn_name: String,
    pub virtio_tx_submit_pcc_path: Option<PathBuf>,
    pub virtio_tx_submit_expected_blake3: Option<String>,
    pub virtio_tx_submit_fn_name: String,
    pub resp_cmd_router_pcc_path: Option<PathBuf>,
    pub resp_cmd_router_expected_blake3: Option<String>,
    pub resp_cmd_router_fn_name: String,
    pub guest_ip: [u8; 4],
    pub gateway_ip: [u8; 4],
    pub output_path: PathBuf,
    pub mode: UnikernelMode,
    pub diagnostic_mode: UnikernelDiagnosticMode,
    pub clang_bin: PathBuf,
    pub lld_bin: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedKernelPayload {
    pub fn_name: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
    pub loader_verification_role: String,
    pub proof_schema: String,
    pub verified_axioms: Vec<String>,
    pub requires_avx512bw: bool,
    pub max_admissible_len: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnikernelSegmentInfo {
    pub index: usize,
    pub p_type: u32,
    pub flags: String,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_offset: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnikernelElfAudit {
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
    pub pvh_phys32_entry: u32,
    pub pvh_phys32_entry_hex: String,
    pub pt_note_found: bool,
    pub wx_segments_count: usize,
    pub rx_segments_count: usize,
    pub ro_segments_count: usize,
    pub rw_segments_count: usize,
    pub verified_section_vaddr: u64,
    pub verified_section_vaddr_hex: String,
    pub verified_section_size: u64,
    /// Diagnostic-only ELF `.text` section header `sh_size`.
    /// Authoritative `unverified_text_bytes` is computed strictly from loader-view `PF_X` `PT_LOAD`
    /// segments by `noble-pcc coverage-report`.
    pub elf_text_section_bytes_diagnostic: u64,
    pub verified_k1_exact_match: bool,
    pub verified_k5_exact_match: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_4slot_exact_match: Option<[bool; 4]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_6slot_exact_match: Option<[bool; 6]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_7slot_exact_match: Option<[bool; 7]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_9slot_exact_match: Option<[bool; 9]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_14slot_exact_match: Option<[bool; 14]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verified_18slot_exact_match: Option<[bool; 18]>,
    pub pt_load_segments: Vec<UnikernelSegmentInfo>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NobleOsPccEngineReceipt {
    pub slot: usize,
    pub engine: String,
    pub fn_name: String,
    pub symbol: String,
    pub vaddr: String,
    pub text_bytes: usize,
    pub text_blake3: String,
}

/// Directly re-exported from Verus-verified `noble_pcc_core::boot_attest_core` (zero duplicate
/// Rust definitions or split authority logic).
pub use noble_pcc_core::boot_attest_core::{
    boot_attest_authoritative, boot_attest_authority_error_code, require_authoritative_boot_attest,
    BootAttestAuthority, BootAttestAuthorityError, E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST,
    E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE, E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE,
};

#[derive(Serialize, Deserialize)]
#[serde(
    remote = "BootAttestAuthority",
    tag = "authority_kind",
    rename_all = "snake_case"
)]
enum BootAttestAuthoritySerde {
    HostVmmVerifiedExternal {
        pvh_pt_audit_passed: bool,
        boot_image_blake3_verified: bool,
    },
    HardwareTeeQuote {
        tee_quote_verified: bool,
        pvh_pt_audit_passed: bool,
    },
    InGuestSelfMeasuredNonAuthoritative {
        guest_rx_hash_matched: bool,
    },
}

/// Promotes a PVH build receipt's `boot_attest_authority` ONLY when backed by verified
/// external host/VMM pre-boot checks or a verified hardware TEE quote. Refuses
/// `InGuestSelfMeasuredNonAuthoritative` fail-closed (`E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE`).
pub fn promote_receipt_boot_attest_authority(
    receipt: &BuildUnikernelReceipt,
    authority: BootAttestAuthority,
) -> Result<BuildUnikernelReceipt, BootAttestAuthorityError> {
    require_authoritative_boot_attest(authority)?;
    let mut updated = receipt.clone();
    updated.boot_attest_authority = authority;
    Ok(updated)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildUnikernelReceipt {
    pub status: String,
    pub built: bool,
    pub schema: String,
    pub loader_verification_role: String,
    #[serde(with = "BootAttestAuthoritySerde")]
    pub boot_attest_authority: BootAttestAuthority,
    pub mode: String,
    pub diagnostic_mode: String,
    pub output_path: String,
    pub verified_text_vaddr: String,
    pub guest_ip: String,
    pub gateway_ip: String,
    pub verified_kernels_count: usize,
    pub verified_total_text_bytes: usize,
    pub c_opt_flag: String,
    pub cflags: Vec<String>,
    pub c_text_section_bytes: u64,
    pub verified_section_bytes: u64,
    pub has_verified_cmd_router_only: bool,
    pub has_verified_virtio_tx_only: bool,
    /// Diagnostic-only ELF `.text` section header `sh_size`.
    /// Authoritative `unverified_text_bytes` is reported strictly by `noble-pcc coverage-report`.
    pub elf_text_section_bytes_diagnostic: u64,
    pub k1_fn_name: String,
    pub k1_text_bytes: usize,
    pub k1_text_blake3: String,
    pub k1_ssa_blake3: String,
    pub k1_axioms: Vec<String>,
    pub k5_fn_name: String,
    pub k5_text_bytes: usize,
    pub k5_text_blake3: String,
    pub k5_ssa_blake3: String,
    pub k5_axioms: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_index_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_index_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_index_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_index_ssa_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_index_axioms: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fnv1a_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fnv1a_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fnv1a_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bytes_eq_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bytes_eq_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bytes_eq_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cksum_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cksum_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cksum_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_consume_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_consume_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_consume_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_recycle_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_recycle_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_recycle_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_reclaim_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_reclaim_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_reclaim_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_submit_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_submit_text_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub virtio_tx_submit_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_cmd_router_fn_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_cmd_router_vaddr: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_cmd_router_text_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resp_cmd_router_text_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub noble_os_pcc_engines: Option<Vec<NobleOsPccEngineReceipt>>,
    pub elf_audit: UnikernelElfAudit,
}

impl BuildUnikernelReceipt {
    /// Derived strictly from Verus-verified `boot_attest_authoritative(self.boot_attest_authority)`
    /// so receipt JSON cannot carry split/contradictory `boot_attest_authority` vs `bool` state.
    pub fn boot_attest_authoritative(&self) -> bool {
        boot_attest_authoritative(self.boot_attest_authority)
    }
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let s = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let s = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let s = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn align_up_4(n: usize) -> Option<usize> {
    n.checked_add(3).map(|v| v & !3)
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn hex_to_32_bytes(hex: &str) -> Result<[u8; 32], PccElfError> {
    let clean = hex.trim();
    if clean.len() != 64 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_USAGE",
            format!("expected 64-char hex BLAKE3 digest, got {} chars", clean.len()),
        ));
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let pair = &clean[2 * i..2 * i + 2];
        *slot = u8::from_str_radix(pair, 16).map_err(|_| {
            PccElfError::new(
                "E_UNIKERNEL_USAGE",
                format!("invalid hex byte `{pair}` in BLAKE3 digest"),
            )
        })?;
    }
    Ok(out)
}

fn read_cstr(table: &[u8], off: usize) -> Option<&str> {
    let tail = table.get(off..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    std::str::from_utf8(&tail[..nul]).ok()
}

fn validate_standard_axioms(note: &NoblePccMemProofNote, label: &str) -> Result<(), PccElfError> {
    if note.verified_axioms.is_empty() {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!("{label}: `.note.noble.proof` has empty verified_axioms"),
        ));
    }
    for ax in &note.verified_axioms {
        if !STANDARD_LEAN_AXIOMS.contains(&ax.as_str()) {
            return Err(PccElfError::new(
                "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                format!(
                    "{label}: `.note.noble.proof` contains non-standard axiom `{ax}` (only {:?} allowed)",
                    STANDARD_LEAN_AXIOMS
                ),
            ));
        }
    }
    Ok(())
}

/// Fail-closed extraction and cryptographic + proof-carrier validation of a `.pcc.so` artifact.
pub fn load_and_verify_pcc_kernel(
    elf_bytes: &[u8],
    fn_name: &str,
    expected_text_blake3: &str,
    label: &str,
) -> Result<VerifiedKernelPayload, PccElfError> {
    let expected_norm = expected_text_blake3.trim().to_ascii_lowercase();
    let _ = hex_to_32_bytes(&expected_norm)?;

    // 1. Full loader-view ELF64 extraction & hardening (rejects W+X, TEXTREL, relocs, IFUNC, weak, etc.)
    let extracted = extract_elf_symbol_text(elf_bytes, fn_name)?;
    if extracted.bytes.is_empty() || extracted.bytes.len() > UNIKERNEL_VERIFIED_SLOT_BYTES {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: extracted `.text` length {} outside [1, {UNIKERNEL_VERIFIED_SLOT_BYTES}]",
                extracted.bytes.len()
            ),
        ));
    }

    // 2. Cryptographic digest check against caller-pinned BLAKE3
    let actual_text_blake3 = blake3_domain(PCC_TEXT_DOMAIN, &extracted.bytes);
    if actual_text_blake3 != expected_norm {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TEXT_HASH_MISMATCH",
            format!(
                "{label}: extracted `.text` BLAKE3 `{actual_text_blake3}` != expected `{expected_norm}`"
            ),
        ));
    }

    // 3. Parse & validate `.note.noble.proof` v3 carrier embedded in the `.pcc.so`
    let note = read_mem_pcc_note_from_elf(elf_bytes).map_err(|e| {
        PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: missing or invalid `.note.noble.proof` carrier ({}: {})",
                e.code, e.message
            ),
        )
    })?;
    validate_mem_proof_note_carrier(&note).map_err(|e| {
        PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: `.note.noble.proof` carrier failed grammar check ({}: {})",
                e.code, e.message
            ),
        )
    })?;

    if note.schema != PCC_MEM_PROOF_SCHEMA_V3 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: expected `.note.noble.proof` schema `{PCC_MEM_PROOF_SCHEMA_V3}`, got `{}`",
                note.schema
            ),
        ));
    }
    if note.fn_name != fn_name {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: `.note.noble.proof` fn_name `{}` != requested `{fn_name}`",
                note.fn_name
            ),
        ));
    }
    if !note.btv_proved || !note.frame_condition_proved {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: `.note.noble.proof` does not certify btv_proved && frame_condition_proved"
            ),
        ));
    }
    if note.requires_avx512bw != Some(true) {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!("{label}: `.note.noble.proof` must certify requires_avx512bw == true"),
        ));
    }
    validate_standard_axioms(&note, label)?;

    // 4. Cross-check embedded `.note.noble.proof` text hash & bytes against extracted `.text`
    if note.text_blake3.to_ascii_lowercase() != actual_text_blake3 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TEXT_HASH_MISMATCH",
            format!(
                "{label}: `.note.noble.proof` text_blake3 `{}` != extracted `.text` BLAKE3 `{actual_text_blake3}`",
                note.text_blake3
            ),
        ));
    }
    let actual_hex = bytes_to_hex(&extracted.bytes);
    if !note.text_bytes_hex.eq_ignore_ascii_case(&actual_hex) {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TEXT_HASH_MISMATCH",
            format!("{label}: `.note.noble.proof` text_bytes_hex disagrees with extracted `.text`"),
        ));
    }

    let max_admissible_len = note
        .unbounded_loop_spec
        .as_ref()
        .map(|s| s.max_admissible_len)
        .unwrap_or(4_611_686_018_427_387_903);

    Ok(VerifiedKernelPayload {
        fn_name: fn_name.to_string(),
        text_bytes: extracted.bytes,
        text_blake3: actual_text_blake3,
        ssa_blake3: Some(note.ssa_blake3),
        loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
        proof_schema: note.schema,
        verified_axioms: note.verified_axioms,
        requires_avx512bw: true,
        max_admissible_len,
    })
}

pub struct ProvedExtraKernelSpec<'a> {
    pub fn_name: &'a str,
    pub expected_text_blake3: &'a str,
    pub canonical_proved_bytes: &'a [u8],
    pub canonical_proof_theorem: &'a str,
    pub requires_avx512bw: bool,
    pub max_admissible_len: u64,
    pub label: &'a str,
}

/// Fail-closed byte-integrity & digest loader for additional proved Noble kernels
/// (`fnv1a_hash_u8`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, `virtio_rx_consume_validate`,
/// `virtio_rx_recycle_avail`) packed into the hardware-`RX` `.text.noble_verified` page.
///
/// Trust role: `byte_integrity_and_hash_checked` only (`noble-lower` is untrusted and does NOT
/// run Lean; `noble-pcc` / Lean 4.35 + `nanoda_bin` + `leanchecker-paranoid` own proof
/// certification).
///
/// Enforces unconditionally (whether or not `.note.noble.proof` is present):
/// 1. Full loader-view ELF64 symbol extraction & hardening (`extract_elf_symbol_text`).
/// 2. Length within `[1, UNIKERNEL_VERIFIED_4SLOT_BYTES]`.
/// 3. Exact BLAKE3(`"noble-pcc-text/v1\0" || .text`) match against caller-pinned digest.
/// 4. Byte-for-byte equality and canonical BLAKE3 match against `spec.canonical_proved_bytes`
///    (NEVER bypassed by a self-declared `.note.noble.proof`!).
/// 5. If `.note.noble.proof` is present, additionally validates its carrier grammar, schema,
///    symbol name, standard axioms, and exact byte/digest agreement.
pub fn load_and_verify_proved_extra_kernel(
    elf_bytes: &[u8],
    spec: &ProvedExtraKernelSpec<'_>,
) -> Result<VerifiedKernelPayload, PccElfError> {
    let fn_name = spec.fn_name;
    let expected_text_blake3 = spec.expected_text_blake3;
    let canonical_proved_bytes = spec.canonical_proved_bytes;
    let canonical_proof_theorem = spec.canonical_proof_theorem;
    let requires_avx512bw = spec.requires_avx512bw;
    let max_admissible_len = spec.max_admissible_len;
    let label = spec.label;
    let expected_norm = expected_text_blake3.trim().to_ascii_lowercase();
    let _ = hex_to_32_bytes(&expected_norm)?;

    let extracted = extract_elf_symbol_text(elf_bytes, fn_name)?;
    if extracted.bytes.is_empty() || extracted.bytes.len() > UNIKERNEL_VERIFIED_4SLOT_BYTES {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: extracted `.text` length {} outside [1, {UNIKERNEL_VERIFIED_4SLOT_BYTES}]",
                extracted.bytes.len()
            ),
        ));
    }

    let actual_text_blake3 = blake3_domain(PCC_TEXT_DOMAIN, &extracted.bytes);
    if actual_text_blake3 != expected_norm {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TEXT_HASH_MISMATCH",
            format!(
                "{label}: extracted `.text` BLAKE3 `{actual_text_blake3}` != expected `{expected_norm}`"
            ),
        ));
    }

    // ALWAYS verify exact extracted PT_LOAD bytes AND canonical BLAKE3 against the pinned
    // canonical proved byte sequence across BOTH note-present and no-note branches!
    let canonical_blake3 = blake3_domain(PCC_TEXT_DOMAIN, canonical_proved_bytes);
    if extracted.bytes.as_slice() != canonical_proved_bytes || actual_text_blake3 != canonical_blake3
    {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: extracted `.text` bytes/BLAKE3 do not match canonical proved `{canonical_proof_theorem}` (expected canonical BLAKE3 `{canonical_blake3}`, got `{actual_text_blake3}`)"
            ),
        ));
    }

    if let Ok(note) = read_mem_pcc_note_from_elf(elf_bytes) {
        validate_mem_proof_note_carrier(&note).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                format!(
                    "{label}: `.note.noble.proof` carrier failed grammar check ({}: {})",
                    e.code, e.message
                ),
            )
        })?;
        if note.schema != PCC_MEM_PROOF_SCHEMA_V3 || note.fn_name != fn_name {
            return Err(PccElfError::new(
                "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                format!("{label}: `.note.noble.proof` schema/fn_name mismatch"),
            ));
        }
        if !note.btv_proved || !note.frame_condition_proved {
            return Err(PccElfError::new(
                "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                format!(
                    "{label}: `.note.noble.proof` does not certify btv_proved && frame_condition_proved"
                ),
            ));
        }
        validate_standard_axioms(&note, label)?;
        let actual_hex = bytes_to_hex(&extracted.bytes);
        if note.text_blake3.to_ascii_lowercase() != actual_text_blake3
            || !note.text_bytes_hex.eq_ignore_ascii_case(&actual_hex)
        {
            return Err(PccElfError::new(
                "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                format!("{label}: `.note.noble.proof` disagrees with extracted `.text`"),
            ));
        }
        return Ok(VerifiedKernelPayload {
            fn_name: fn_name.to_string(),
            text_bytes: extracted.bytes,
            text_blake3: actual_text_blake3,
            ssa_blake3: Some(note.ssa_blake3),
            loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
            proof_schema: format!("byte_integrity_and_hash_checked+note:{}", note.schema),
            verified_axioms: note.verified_axioms,
            requires_avx512bw,
            max_admissible_len,
        });
    }

    // No embedded v3 proof note: extracted bytes matched canonical proved bytes & BLAKE3 above.
    // Do NOT fabricate ssa_blake3 or pretend Lean ran inside noble-lower.
    Ok(VerifiedKernelPayload {
        fn_name: fn_name.to_string(),
        text_bytes: extracted.bytes,
        text_blake3: actual_text_blake3,
        ssa_blake3: None,
        loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
        proof_schema: format!(
            "byte_integrity_and_hash_checked (canonical:{canonical_proof_theorem})"
        ),
        verified_axioms: Vec::new(),
        requires_avx512bw,
        max_admissible_len,
    })
}

/// Fail-closed byte-integrity & digest loader for consumer-verified `StoreWorld` kernels
/// (e.g., `resp_cmd_router` compiled from `kernels/nssa2/resp_cmd_router.nssa` via
/// `noble-lower compile-store-world --ssa` and certified on the final PVH ELF by
/// `noble-pcc verify-store-world-pcc --vaddr --independent-kernel`).
///
/// Enforces:
/// 1. Full loader-view ELF64 symbol extraction (`extract_elf_symbol_text`).
/// 2. Length within `[1, UNIKERNEL_VERIFIED_PAGE_BYTES]` (fits in Page 1 of `.text.noble_verified`).
/// 3. Exact BLAKE3(`"noble-pcc-text/v1\0" || .text`) match against caller-pinned digest.
pub fn load_and_verify_store_world_kernel(
    elf_bytes: &[u8],
    fn_name: &str,
    expected_text_blake3: &str,
    label: &str,
) -> Result<VerifiedKernelPayload, PccElfError> {
    let expected_norm = expected_text_blake3.trim().to_ascii_lowercase();
    let _ = hex_to_32_bytes(&expected_norm)?;

    let extracted = extract_elf_symbol_text(elf_bytes, fn_name)?;
    if extracted.bytes.is_empty() || extracted.bytes.len() > UNIKERNEL_VERIFIED_PAGE_BYTES {
        return Err(PccElfError::new(
            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
            format!(
                "{label}: extracted `.text` length {} outside [1, {UNIKERNEL_VERIFIED_PAGE_BYTES}]",
                extracted.bytes.len()
            ),
        ));
    }

    let actual_text_blake3 = blake3_domain(PCC_TEXT_DOMAIN, &extracted.bytes);
    if actual_text_blake3 != expected_norm {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TEXT_HASH_MISMATCH",
            format!(
                "{label}: extracted `.text` BLAKE3 `{actual_text_blake3}` != expected `{expected_norm}`"
            ),
        ));
    }

    Ok(VerifiedKernelPayload {
        fn_name: fn_name.to_string(),
        text_bytes: extracted.bytes,
        text_blake3: actual_text_blake3,
        ssa_blake3: None,
        loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
        proof_schema: "byte_integrity_and_hash_checked (store-world-pcc)".to_string(),
        verified_axioms: Vec::new(),
        requires_avx512bw: false,
        max_admissible_len: 4_096,
    })
}

/// Audits an emitted PVH unikernel ELF64 image for:
/// - `< 64 KB` file size (`E_UNIKERNEL_TOO_LARGE`)
/// - Valid ELF64 `ET_EXEC` `EM_X86_64` header
/// - Strict W^X `PT_LOAD` segments (ZERO `PF_W | PF_X`, no overlapping ranges)
/// - Valid `PT_NOTE` carrying `XEN_ELFNOTE_PHYS32_ENTRY` (`type = 18`, owner `"Xen\0"`)
///   pointing inside an executable `PT_LOAD` segment (`E_UNIKERNEL_MISSING_PVH_NOTE`)
/// - Optional `.text.noble_verified` 4 KB page alignment + byte verification against `expected_k1` / `expected_k5`.
pub fn validate_pvh_unikernel_elf(
    elf_bytes: &[u8],
    expected_k1: Option<&[u8]>,
    expected_k5: Option<&[u8]>,
    diagnostic_mode: UnikernelDiagnosticMode,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_with_limit(
        elf_bytes,
        expected_k1,
        expected_k5,
        diagnostic_mode,
        UNIKERNEL_MAX_ELF_BYTES,
    )
}

enum ExpectedVerifiedSlots<'a> {
    Two {
        k1: Option<&'a [u8]>,
        k5: Option<&'a [u8]>,
    },
    Four([&'a [u8]; 4]),
    Six([&'a [u8]; 6]),
    Seven([&'a [u8]; 7]),
    Nine([&'a [u8]; 9]),
    Ten([&'a [u8]; 10]),
    Eighteen([&'a [u8]; 18]),
}

pub fn validate_pvh_unikernel_elf_with_limit(
    elf_bytes: &[u8],
    expected_k1: Option<&[u8]>,
    expected_k5: Option<&[u8]>,
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Two {
            k1: expected_k1,
            k5: expected_k5,
        },
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_4slot(
    elf_bytes: &[u8],
    expected_4slots: [&[u8]; 4],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Four(expected_4slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_6slot(
    elf_bytes: &[u8],
    expected_6slots: [&[u8]; 6],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Six(expected_6slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_7slot(
    elf_bytes: &[u8],
    expected_7slots: [&[u8]; 7],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Seven(expected_7slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_9slot(
    elf_bytes: &[u8],
    expected_9slots: [&[u8]; 9],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Nine(expected_9slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_10slot(
    elf_bytes: &[u8],
    expected_10slots: [&[u8]; 10],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Ten(expected_10slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_18slot(
    elf_bytes: &[u8],
    expected_18slots: [&[u8]; 18],
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    validate_pvh_unikernel_elf_inner(
        elf_bytes,
        ExpectedVerifiedSlots::Eighteen(expected_18slots),
        diagnostic_mode,
        max_elf_bytes,
    )
}

fn validate_pvh_unikernel_elf_inner(
    elf_bytes: &[u8],
    expected_slots: ExpectedVerifiedSlots<'_>,
    diagnostic_mode: UnikernelDiagnosticMode,
    max_elf_bytes: usize,
) -> Result<UnikernelElfAudit, PccElfError> {
    if elf_bytes.len() >= max_elf_bytes {
        return Err(PccElfError::new(
            "E_UNIKERNEL_TOO_LARGE",
            format!(
                "unikernel ELF size {} bytes exceeds strict < {} byte budget",
                elf_bytes.len(),
                max_elf_bytes
            ),
        ));
    }
    if elf_bytes.len() < 64 || elf_bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            "missing ELF magic header",
        ));
    }
    if elf_bytes[4] != ELFCLASS64 || elf_bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            "expected ELF64 little-endian binary",
        ));
    }
    let e_type = read_u16_le(elf_bytes, 16)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_type"))?;
    let e_machine = read_u16_le(elf_bytes, 18)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_machine"))?;
    if e_type != ET_EXEC || e_machine != EM_X86_64 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            format!(
                "expected ET_EXEC({ET_EXEC})/EM_X86_64({EM_X86_64}), got e_type={e_type}/e_machine={e_machine}"
            ),
        ));
    }

    let e_phoff = read_u64_le(elf_bytes, 32)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_phoff"))?
        as usize;
    let e_shoff = read_u64_le(elf_bytes, 40)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_shoff"))?
        as usize;
    let e_phentsize = read_u16_le(elf_bytes, 54)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_phentsize"))?
        as usize;
    let e_phnum = read_u16_le(elf_bytes, 56)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_phnum"))?
        as usize;
    let e_shentsize = read_u16_le(elf_bytes, 58)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_shentsize"))?
        as usize;
    let e_shnum = read_u16_le(elf_bytes, 60)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_shnum"))?
        as usize;
    let e_shstrndx = read_u16_le(elf_bytes, 62)
        .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "truncated e_shstrndx"))?
        as usize;

    if e_phentsize < 56 || e_phnum == 0 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            "missing ELF64 program headers",
        ));
    }

    let mut pt_load_segments = Vec::new();
    let mut load_ranges: Vec<(usize, u64, u64)> = Vec::new();
    let mut exec_paddr_ranges: Vec<(u64, u64)> = Vec::new();
    let wx_segments_count = 0usize;
    let mut rx_segments_count = 0usize;
    let mut ro_segments_count = 0usize;
    let mut rw_segments_count = 0usize;
    let mut pvh_phys32_entry: Option<u32> = None;

    for idx in 0..e_phnum {
        let off = e_phoff
            .checked_add(idx.checked_mul(e_phentsize).ok_or_else(|| {
                PccElfError::new("E_UNIKERNEL_INVALID_ELF", "phdr offset overflow")
            })?)
            .ok_or_else(|| PccElfError::new("E_UNIKERNEL_INVALID_ELF", "phdr offset overflow"))?;
        if off.checked_add(56).is_none_or(|end| end > elf_bytes.len()) {
            return Err(PccElfError::new(
                "E_UNIKERNEL_INVALID_ELF",
                format!("program header {idx} out of bounds"),
            ));
        }
        let p_type = read_u32_le(elf_bytes, off).unwrap();
        let p_flags = read_u32_le(elf_bytes, off + 4).unwrap();
        let p_offset = read_u64_le(elf_bytes, off + 8).unwrap();
        let p_vaddr = read_u64_le(elf_bytes, off + 16).unwrap();
        let p_paddr = read_u64_le(elf_bytes, off + 24).unwrap();
        let p_filesz = read_u64_le(elf_bytes, off + 32).unwrap();
        let p_memsz = read_u64_le(elf_bytes, off + 40).unwrap();

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_WX_SEGMENT",
                        format!(
                            "unikernel PT_LOAD segment {idx} (vaddr=0x{p_vaddr:x}) violates W^X with flags 0x{p_flags:x}"
                        ),
                    ));
                }
                if p_filesz > p_memsz {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_INVALID_ELF",
                        format!("PT_LOAD {idx} has p_filesz ({p_filesz}) > p_memsz ({p_memsz})"),
                    ));
                }
                let f_end = (p_offset as usize)
                    .checked_add(p_filesz as usize)
                    .ok_or_else(|| {
                        PccElfError::new("E_UNIKERNEL_INVALID_ELF", "PT_LOAD file range overflow")
                    })?;
                if f_end > elf_bytes.len() {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_INVALID_ELF",
                        format!("PT_LOAD {idx} file range exceeds ELF size"),
                    ));
                }
                let v_end = p_vaddr.checked_add(p_memsz).ok_or_else(|| {
                    PccElfError::new("E_UNIKERNEL_INVALID_ELF", "PT_LOAD vaddr range overflow")
                })?;
                for &(prev_idx, prev_lo, prev_hi) in &load_ranges {
                    if p_vaddr < prev_hi && prev_lo < v_end {
                        return Err(PccElfError::new(
                            "E_UNIKERNEL_INVALID_ELF",
                            format!("PT_LOAD {idx} overlaps PT_LOAD {prev_idx}"),
                        ));
                    }
                }
                load_ranges.push((idx, p_vaddr, v_end));

                if (p_flags & PF_X) != 0 {
                    rx_segments_count += 1;
                    let p_end = p_paddr.saturating_add(p_filesz);
                    exec_paddr_ranges.push((p_paddr, p_end));
                } else if (p_flags & PF_W) != 0 {
                    rw_segments_count += 1;
                } else {
                    ro_segments_count += 1;
                }

                let mut flag_str = String::new();
                if (p_flags & PF_R) != 0 {
                    flag_str.push('R');
                }
                if (p_flags & PF_W) != 0 {
                    flag_str.push('W');
                }
                if (p_flags & PF_X) != 0 {
                    flag_str.push('X');
                }
                pt_load_segments.push(UnikernelSegmentInfo {
                    index: idx,
                    p_type,
                    flags: flag_str,
                    p_vaddr,
                    p_paddr,
                    p_offset,
                    p_filesz,
                    p_memsz,
                });
            }
            PT_NOTE => {
                let start = p_offset as usize;
                let end = start.checked_add(p_filesz as usize).ok_or_else(|| {
                    PccElfError::new("E_UNIKERNEL_INVALID_ELF", "PT_NOTE range overflow")
                })?;
                let note_slice = elf_bytes.get(start..end).ok_or_else(|| {
                    PccElfError::new("E_UNIKERNEL_INVALID_ELF", "PT_NOTE exceeds ELF bounds")
                })?;
                if let Some(entry) = find_xen_phys32_entry_in_note(note_slice) {
                    pvh_phys32_entry = Some(entry);
                }
            }
            _ => {}
        }
    }

    if rx_segments_count == 0 {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            "unikernel ELF has no executable PT_LOAD segment",
        ));
    }

    let entry32 = pvh_phys32_entry.ok_or_else(|| {
        PccElfError::new(
            "E_UNIKERNEL_MISSING_PVH_NOTE",
            "unikernel ELF missing PT_NOTE with XEN_ELFNOTE_PHYS32_ENTRY (type=18, owner=\"Xen\")",
        )
    })?;
    let entry_u64 = u64::from(entry32);
    if !exec_paddr_ranges
        .iter()
        .any(|&(lo, hi)| entry_u64 >= lo && entry_u64 < hi)
    {
        return Err(PccElfError::new(
            "E_UNIKERNEL_MISSING_PVH_NOTE",
            format!(
                "XEN_ELFNOTE_PHYS32_ENTRY (0x{entry32:x}) does not point inside any executable PT_LOAD segment"
            ),
        ));
    }

    // Locate diagnostic `.text` section header `sh_size` (non-authoritative; authoritative
    // `unverified_text_bytes` is computed strictly by `noble-pcc coverage-report`) &
    // `.text.noble_verified` when section headers are present.
    let (
        expected_k1,
        expected_k5,
        expected_4slots,
        expected_6slots,
        expected_7slots,
        expected_9slots,
        expected_10slots,
        expected_18slots,
    ) = match expected_slots {
        ExpectedVerifiedSlots::Two { k1, k5 } => (k1, k5, None, None, None, None, None, None),
        ExpectedVerifiedSlots::Four(s) => (None, None, Some(s), None, None, None, None, None),
        ExpectedVerifiedSlots::Six(s) => (None, None, None, Some(s), None, None, None, None),
        ExpectedVerifiedSlots::Seven(s) => (None, None, None, None, Some(s), None, None, None),
        ExpectedVerifiedSlots::Nine(s) => (None, None, None, None, None, Some(s), None, None),
        ExpectedVerifiedSlots::Ten(s) => (None, None, None, None, None, None, Some(s), None),
        ExpectedVerifiedSlots::Eighteen(s) => (None, None, None, None, None, None, None, Some(s)),
    };

    let mut verified_section_vaddr = 0u64;
    let mut verified_section_size = 0u64;
    let mut elf_text_section_bytes_diagnostic = 0u64;
    let mut verified_k1_exact_match = expected_k1.is_none();
    let mut verified_k5_exact_match = expected_k5.is_none();
    let mut verified_4slot_exact_match: Option<[bool; 4]> = expected_4slots.map(|_| [false; 4]);
    let mut verified_6slot_exact_match: Option<[bool; 6]> = expected_6slots.map(|_| [false; 6]);
    let mut verified_7slot_exact_match: Option<[bool; 7]> = expected_7slots.map(|_| [false; 7]);
    let mut verified_9slot_exact_match: Option<[bool; 9]> = expected_9slots.map(|_| [false; 9]);
    let mut verified_14slot_exact_match: Option<[bool; 14]> =
        expected_18slots.map(|_| [false; 14]);
    let mut verified_18slot_exact_match: Option<[bool; 18]> =
        expected_18slots.map(|_| [false; 18]);
    let expected_verified_sec_bytes = if expected_18slots.is_some() {
        UNIKERNEL_VERIFIED_18SLOT_PAGE_BYTES
    } else if expected_10slots.is_some() {
        UNIKERNEL_VERIFIED_10SLOT_PAGE_BYTES
    } else if expected_9slots.is_some() {
        UNIKERNEL_VERIFIED_9SLOT_PAGE_BYTES
    } else if expected_7slots.is_some() {
        UNIKERNEL_VERIFIED_7SLOT_PAGE_BYTES
    } else {
        UNIKERNEL_VERIFIED_PAGE_BYTES
    };

    if e_shoff > 0 && e_shentsize >= 64 && e_shnum > 0 && e_shstrndx < e_shnum {
        let shstr_hdr_off = e_shoff + e_shstrndx * e_shentsize;
        if let (Some(shstr_off), Some(shstr_sz)) = (
            read_u64_le(elf_bytes, shstr_hdr_off + 24),
            read_u64_le(elf_bytes, shstr_hdr_off + 32),
        ) {
            if let Some(shstr_bytes) = elf_bytes
                .get(shstr_off as usize..(shstr_off as usize).saturating_add(shstr_sz as usize))
            {
                for sidx in 0..e_shnum {
                    let sh_off = e_shoff + sidx * e_shentsize;
                    if sh_off + 64 > elf_bytes.len() {
                        break;
                    }
                    let sh_name = read_u32_le(elf_bytes, sh_off).unwrap() as usize;
                    let name = read_cstr(shstr_bytes, sh_name).unwrap_or("");
                    if name == ".text" {
                        elf_text_section_bytes_diagnostic =
                            read_u64_le(elf_bytes, sh_off + 32).unwrap();
                    }
                    if name == ".text.noble_verified" {
                        let sh_flags = read_u64_le(elf_bytes, sh_off + 8).unwrap();
                        let sh_addr = read_u64_le(elf_bytes, sh_off + 16).unwrap();
                        let sh_file_off = read_u64_le(elf_bytes, sh_off + 24).unwrap() as usize;
                        let sh_size = read_u64_le(elf_bytes, sh_off + 32).unwrap();
                        // SHF_WRITE = 1, SHF_ALLOC = 2, SHF_EXECINSTR = 4
                        if (sh_flags & 1) != 0 || (sh_flags & 4) == 0 {
                            return Err(PccElfError::new(
                                "E_UNIKERNEL_WX_SEGMENT",
                                format!(
                                    ".text.noble_verified section flags 0x{sh_flags:x} must be AX (non-writable, executable)"
                                ),
                            ));
                        }
                        if !sh_addr.is_multiple_of(4096)
                            || sh_size != expected_verified_sec_bytes as u64
                        {
                            return Err(PccElfError::new(
                                "E_UNIKERNEL_INVALID_ELF",
                                format!(
                                    ".text.noble_verified must be 4096-aligned with size {expected_verified_sec_bytes} (got addr=0x{sh_addr:x}, size={sh_size})"
                                ),
                            ));
                        }
                        verified_section_vaddr = sh_addr;
                        verified_section_size = sh_size;
                        let sec_bytes = elf_bytes
                            .get(sh_file_off..sh_file_off + expected_verified_sec_bytes)
                            .ok_or_else(|| {
                                PccElfError::new(
                                    "E_UNIKERNEL_INVALID_ELF",
                                    ".text.noble_verified file slice out of bounds",
                                )
                            })?;
                        if let Some(slots) = expected_18slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index_9slot();
                            let mut matches = [false; 18];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate().take(8) {
                                let base = slot_idx * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 18-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 18-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                                let slot_end = base + UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                if sec_bytes[base + expected_bytes.len()..slot_end]
                                    .iter()
                                    .any(|&b| b != 0xCC)
                                {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_INVALID_ELF",
                                        format!(
                                            "emitted .text.noble_verified 18-slot slot {slot_idx} trailing padding is not 0xCC INT3"
                                        ),
                                    ));
                                }
                            }
                            for page_idx in 0..10usize {
                                let slot_idx = 8 + page_idx;
                                let expected_bytes = slots[slot_idx];
                                let page_base = (1 + page_idx) * UNIKERNEL_VERIFIED_PAGE_BYTES;
                                let page_end = page_base + UNIKERNEL_VERIFIED_PAGE_BYTES;
                                let slice = &sec_bytes[page_base..page_base + expected_bytes.len()];
                                let ok = slice == expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 18-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 18-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                                if sec_bytes[page_base + expected_bytes.len()..page_end]
                                    .iter()
                                    .any(|&b| b != 0xCC)
                                {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_INVALID_ELF",
                                        format!(
                                            "emitted .text.noble_verified 18-slot page {} trailing padding is not 0xCC INT3",
                                            1 + page_idx
                                        ),
                                    ));
                                }
                            }
                            verified_18slot_exact_match = Some(matches);
                            verified_14slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[6], matches[7], matches[8], matches[9],
                                matches[10], matches[11], matches[12], matches[13],
                            ]);
                            verified_9slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[6], matches[7], matches[8],
                            ]);
                            verified_7slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[8],
                            ]);
                            verified_6slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5],
                            ]);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(slots) = expected_10slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index_10slot();
                            let mut matches = [false; 10];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate().take(8) {
                                let base = slot_idx * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 10-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 10-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                                let slot_end = base + UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                if sec_bytes[base + expected_bytes.len()..slot_end]
                                    .iter()
                                    .any(|&b| b != 0xCC)
                                {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_INVALID_ELF",
                                        format!(
                                            "emitted .text.noble_verified 10-slot slot {slot_idx} trailing padding is not 0xCC INT3"
                                        ),
                                    ));
                                }
                            }
                            for page_idx in 0..2usize {
                                let slot_idx = 8 + page_idx;
                                let expected_bytes = slots[slot_idx];
                                let page_base = (1 + page_idx) * UNIKERNEL_VERIFIED_PAGE_BYTES;
                                let page_end = page_base + UNIKERNEL_VERIFIED_PAGE_BYTES;
                                let slice = &sec_bytes[page_base..page_base + expected_bytes.len()];
                                let ok = slice == expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 10-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 10-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                                if sec_bytes[page_base + expected_bytes.len()..page_end]
                                    .iter()
                                    .any(|&b| b != 0xCC)
                                {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_INVALID_ELF",
                                        format!(
                                            "emitted .text.noble_verified 10-slot page {} trailing padding is not 0xCC INT3",
                                            1 + page_idx
                                        ),
                                    ));
                                }
                            }
                            verified_9slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[6], matches[7], matches[8],
                            ]);
                            verified_7slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[8],
                            ]);
                            verified_6slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5],
                            ]);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(slots) = expected_9slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index_9slot();
                            let mut matches = [false; 9];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate().take(8) {
                                let base = slot_idx * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 9-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 9-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                                let slot_end = base + UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                if sec_bytes[base + expected_bytes.len()..slot_end]
                                    .iter()
                                    .any(|&b| b != 0xCC)
                                {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_INVALID_ELF",
                                        format!(
                                            "emitted .text.noble_verified 9-slot slot {slot_idx} trailing padding is not 0xCC INT3"
                                        ),
                                    ));
                                }
                            }
                            let slot8_bytes = slots[8];
                            let slot8_base = UNIKERNEL_VERIFIED_PAGE_BYTES;
                            let slot8_slice = &sec_bytes[slot8_base..slot8_base + slot8_bytes.len()];
                            let slot8_ok = slot8_slice == slot8_bytes;
                            matches[8] = slot8_ok;
                            if tampered_slot == Some(8) {
                                if slot8_ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_BUILD_FAILED",
                                        "tamper-resp-cmd-router diagnostic mode failed to mutate Slot 8 RX byte",
                                    ));
                                }
                            } else if !slot8_ok {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                    "emitted .text.noble_verified Slot 8 (resp_cmd_router) bytes do not match verified payload",
                                ));
                            }
                            if sec_bytes[slot8_base + slot8_bytes.len()..]
                                .iter()
                                .any(|&b| b != 0xCC)
                            {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_INVALID_ELF",
                                    "emitted .text.noble_verified page 1 trailing padding is not 0xCC INT3",
                                ));
                            }
                            verified_9slot_exact_match = Some(matches);
                            verified_7slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5], matches[8],
                            ]);
                            verified_6slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5],
                            ]);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(slots) = expected_7slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index();
                            let mut matches = [false; 7];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate().take(6) {
                                let base = slot_idx * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 7-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 7-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                            }
                            let pad0_start = 6 * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                            if sec_bytes[pad0_start..UNIKERNEL_VERIFIED_PAGE_BYTES]
                                .iter()
                                .any(|&b| b != 0xCC)
                            {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_INVALID_ELF",
                                    "emitted .text.noble_verified page 0 trailing padding is not 0xCC INT3",
                                ));
                            }
                            let slot6_bytes = slots[6];
                            let slot6_base = UNIKERNEL_VERIFIED_PAGE_BYTES;
                            let slot6_slice = &sec_bytes[slot6_base..slot6_base + slot6_bytes.len()];
                            let slot6_ok = slot6_slice == slot6_bytes;
                            matches[6] = slot6_ok;
                            if tampered_slot == Some(6) {
                                if slot6_ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_BUILD_FAILED",
                                        "tamper-resp-cmd-router diagnostic mode failed to mutate Slot 6 RX byte",
                                    ));
                                }
                            } else if !slot6_ok {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                    "emitted .text.noble_verified Slot 6 (resp_cmd_router) bytes do not match verified payload",
                                ));
                            }
                            if sec_bytes[slot6_base + slot6_bytes.len()..]
                                .iter()
                                .any(|&b| b != 0xCC)
                            {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_INVALID_ELF",
                                    "emitted .text.noble_verified page 1 trailing padding is not 0xCC INT3",
                                ));
                            }
                            verified_7slot_exact_match = Some(matches);
                            verified_6slot_exact_match = Some([
                                matches[0], matches[1], matches[2], matches[3], matches[4],
                                matches[5],
                            ]);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(slots) = expected_6slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index();
                            let mut matches = [false; 6];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate() {
                                let base = slot_idx * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate 6-slot RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified 6-slot slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                            }
                            let pad_start = 6 * UNIKERNEL_VERIFIED_6SLOT_BYTES;
                            if sec_bytes[pad_start..].iter().any(|&b| b != 0xCC) {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_INVALID_ELF",
                                    "emitted .text.noble_verified trailing padding is not 0xCC INT3",
                                ));
                            }
                            verified_6slot_exact_match = Some(matches);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(slots) = expected_4slots {
                            let tampered_slot = diagnostic_mode.tampered_slot_index();
                            let mut matches = [false; 4];
                            for (slot_idx, expected_bytes) in slots.iter().enumerate() {
                                let base = slot_idx * UNIKERNEL_VERIFIED_4SLOT_BYTES;
                                let slice = &sec_bytes[base..base + expected_bytes.len()];
                                let ok = slice == *expected_bytes;
                                matches[slot_idx] = ok;
                                if tampered_slot == Some(slot_idx) {
                                    if ok {
                                        return Err(PccElfError::new(
                                            "E_UNIKERNEL_BUILD_FAILED",
                                            format!(
                                                "tamper diagnostic mode failed to mutate RX slot {slot_idx} byte"
                                            ),
                                        ));
                                    }
                                } else if !ok {
                                    return Err(PccElfError::new(
                                        "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                        format!(
                                            "emitted .text.noble_verified slot {slot_idx} bytes do not match verified payload"
                                        ),
                                    ));
                                }
                            }
                            verified_4slot_exact_match = Some(matches);
                            verified_k1_exact_match = matches[0];
                            verified_k5_exact_match = matches[1];
                        }
                        if let Some(k1) = expected_k1 {
                            let slice = &sec_bytes[..k1.len()];
                            verified_k1_exact_match = slice == k1;
                            if diagnostic_mode != UnikernelDiagnosticMode::TamperRxHash
                                && !verified_k1_exact_match
                            {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                    "emitted .text.noble_verified K1 bytes do not match verified K1 payload",
                                ));
                            }
                            if diagnostic_mode == UnikernelDiagnosticMode::TamperRxHash
                                && verified_k1_exact_match
                            {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_BUILD_FAILED",
                                    "tamper-rx-hash diagnostic mode failed to mutate RX payload byte",
                                ));
                            }
                        }
                        if let Some(k5) = expected_k5 {
                            let slice = &sec_bytes
                                [UNIKERNEL_VERIFIED_SLOT_BYTES..UNIKERNEL_VERIFIED_SLOT_BYTES + k5.len()];
                            verified_k5_exact_match = slice == k5;
                            if !verified_k5_exact_match {
                                return Err(PccElfError::new(
                                    "E_UNIKERNEL_TEXT_HASH_MISMATCH",
                                    "emitted .text.noble_verified K5 bytes do not match verified K5 payload",
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    if (expected_k1.is_some()
        || expected_k5.is_some()
        || expected_4slots.is_some()
        || expected_6slots.is_some()
        || expected_7slots.is_some()
        || expected_9slots.is_some()
        || expected_18slots.is_some())
        && verified_section_vaddr == 0
    {
        return Err(PccElfError::new(
            "E_UNIKERNEL_INVALID_ELF",
            "emitted unikernel ELF missing .text.noble_verified section",
        ));
    }

    let elf_blake3 = blake3_domain("noble-pvh-unikernel-elf/v1", elf_bytes);

    Ok(UnikernelElfAudit {
        elf_size_bytes: elf_bytes.len(),
        elf_blake3,
        pvh_phys32_entry: entry32,
        pvh_phys32_entry_hex: format!("0x{entry32:08x}"),
        pt_note_found: true,
        wx_segments_count,
        rx_segments_count,
        ro_segments_count,
        rw_segments_count,
        verified_section_vaddr,
        verified_section_vaddr_hex: format!("0x{verified_section_vaddr:08x}"),
        verified_section_size,
        elf_text_section_bytes_diagnostic,
        verified_k1_exact_match,
        verified_k5_exact_match,
        verified_4slot_exact_match,
        verified_6slot_exact_match,
        verified_7slot_exact_match,
        verified_9slot_exact_match,
        verified_14slot_exact_match,
        verified_18slot_exact_match,
        pt_load_segments,
    })
}

fn find_xen_phys32_entry_in_note(note_bytes: &[u8]) -> Option<u32> {
    let mut pos = 0usize;
    while pos + 12 <= note_bytes.len() {
        let namesz = read_u32_le(note_bytes, pos)? as usize;
        let descsz = read_u32_le(note_bytes, pos + 4)? as usize;
        let n_type = read_u32_le(note_bytes, pos + 8)?;

        let name_start = pos.checked_add(12)?;
        let name_end = name_start.checked_add(namesz)?;
        let name = note_bytes.get(name_start..name_end)?;

        let desc_start = name_start.checked_add(align_up_4(namesz)?)?;
        let desc_end = desc_start.checked_add(descsz)?;
        let desc = note_bytes.get(desc_start..desc_end)?;

        let next_pos = desc_start.checked_add(align_up_4(descsz)?)?;
        if next_pos <= pos {
            return None;
        }
        if n_type == XEN_ELFNOTE_PHYS32_ENTRY && name == XEN_NOTE_OWNER && descsz == 4 {
            return Some(u32::from_le_bytes([desc[0], desc[1], desc[2], desc[3]]));
        }
        pos = next_pos;
    }
    None
}

fn format_asm_byte_array(bytes: &[u8], padded_len: usize, pad_byte: u8) -> String {
    let mut out = String::with_capacity(padded_len * 6);
    for idx in 0..padded_len {
        let b = if idx < bytes.len() {
            bytes[idx]
        } else {
            pad_byte
        };
        if idx % 16 == 0 {
            out.push_str("  .byte ");
        } else {
            out.push_str(", ");
        }
        let _ = write!(&mut out, "0x{b:02x}");
        if idx % 16 == 15 || idx + 1 == padded_len {
            out.push('\n');
        }
    }
    out
}

fn format_c_byte_array(bytes: &[u8; 32]) -> String {
    let mut out = String::new();
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(&mut out, "0x{b:02x}u");
    }
    out
}

struct FourKernelBundle<'a> {
    resp_index: &'a VerifiedKernelPayload,
    fnv1a: &'a VerifiedKernelPayload,
    bytes_eq: &'a VerifiedKernelPayload,
    cksum: &'a VerifiedKernelPayload,
}

struct SixKernelBundle<'a> {
    resp_index: &'a VerifiedKernelPayload,
    fnv1a: &'a VerifiedKernelPayload,
    bytes_eq: &'a VerifiedKernelPayload,
    cksum: &'a VerifiedKernelPayload,
    virtio_consume: &'a VerifiedKernelPayload,
    virtio_recycle: &'a VerifiedKernelPayload,
}

struct SevenKernelBundle<'a> {
    resp_index: &'a VerifiedKernelPayload,
    fnv1a: &'a VerifiedKernelPayload,
    bytes_eq: &'a VerifiedKernelPayload,
    cksum: &'a VerifiedKernelPayload,
    virtio_consume: &'a VerifiedKernelPayload,
    virtio_recycle: &'a VerifiedKernelPayload,
    resp_cmd_router: &'a VerifiedKernelPayload,
}

struct NineKernelBundle<'a> {
    resp_index: &'a VerifiedKernelPayload,
    fnv1a: &'a VerifiedKernelPayload,
    bytes_eq: &'a VerifiedKernelPayload,
    cksum: &'a VerifiedKernelPayload,
    virtio_consume: &'a VerifiedKernelPayload,
    virtio_recycle: &'a VerifiedKernelPayload,
    virtio_tx_reclaim: &'a VerifiedKernelPayload,
    virtio_tx_submit: &'a VerifiedKernelPayload,
    resp_cmd_router: &'a VerifiedKernelPayload,
}

struct TenKernelBundle<'a> {
    base: NineKernelBundle<'a>,
    pvh_tcp_arp_tx: &'a VerifiedKernelPayload,
}

struct EighteenKernelBundle<'a> {
    base: NineKernelBundle<'a>,
    os_cap_arena: &'a VerifiedKernelPayload,
    os_linear_ring: &'a VerifiedKernelPayload,
    os_cafs_engine: &'a VerifiedKernelPayload,
    os_sip_exec: &'a VerifiedKernelPayload,
    os_mesh_proto: &'a VerifiedKernelPayload,
    os_net_frame: &'a VerifiedKernelPayload,
    os_kv_engine: &'a VerifiedKernelPayload,
    os_virtio_blk_ring: &'a VerifiedKernelPayload,
    os_shell_parse: &'a VerifiedKernelPayload,
}

struct PayloadAsmParams<'a> {
    k1: Option<&'a VerifiedKernelPayload>,
    k5: Option<&'a VerifiedKernelPayload>,
    resp_index: Option<&'a VerifiedKernelPayload>,
    four_kernels: Option<&'a FourKernelBundle<'a>>,
    six_kernels: Option<&'a SixKernelBundle<'a>>,
    seven_kernels: Option<&'a SevenKernelBundle<'a>>,
    nine_kernels: Option<&'a NineKernelBundle<'a>>,
    ten_kernels: Option<&'a TenKernelBundle<'a>>,
    eighteen_kernels: Option<&'a EighteenKernelBundle<'a>>,
    diagnostic_mode: UnikernelDiagnosticMode,
}

fn generate_verified_payload_asm(params: &PayloadAsmParams<'_>) -> String {
    let k1 = params.k1;
    let k5 = params.k5;
    let resp_index = params.resp_index;
    let four_kernels = params.four_kernels;
    let six_kernels = params.six_kernels;
    let seven_kernels = params.seven_kernels;
    let nine_kernels = params.nine_kernels;
    let ten_kernels = params.ten_kernels;
    let eighteen_kernels = params.eighteen_kernels;
    let diagnostic_mode = params.diagnostic_mode;

    if let Some(ek18) = eighteen_kernels {
        let base_asm = generate_verified_payload_asm(&PayloadAsmParams {
            k1: None,
            k5: None,
            resp_index: None,
            four_kernels: None,
            six_kernels: None,
            seven_kernels: None,
            nine_kernels: Some(&ek18.base),
            ten_kernels: None,
            eighteen_kernels: None,
            diagnostic_mode,
        });
        let cap_asm = format_asm_byte_array(
            &ek18.os_cap_arena.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let ring_asm = format_asm_byte_array(
            &ek18.os_linear_ring.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let cafs_asm = format_asm_byte_array(
            &ek18.os_cafs_engine.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let sip_asm = format_asm_byte_array(
            &ek18.os_sip_exec.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let mesh_asm = format_asm_byte_array(
            &ek18.os_mesh_proto.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let net_asm = format_asm_byte_array(
            &ek18.os_net_frame.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let kv_asm = format_asm_byte_array(
            &ek18.os_kv_engine.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let blk_asm = format_asm_byte_array(
            &ek18.os_virtio_blk_ring.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        let shell_asm = format_asm_byte_array(
            &ek18.os_shell_parse.text_bytes,
            UNIKERNEL_VERIFIED_PAGE_BYTES,
            0xCC,
        );
        return format!(
            r#"{base_asm}
.p2align 12
.globl noble_os_cap_arena_verified_rx
.type noble_os_cap_arena_verified_rx, @function
noble_os_cap_arena_verified_rx:
{cap_asm}
.size noble_os_cap_arena_verified_rx, {page}

.p2align 12
.globl noble_os_linear_ring_verified_rx
.type noble_os_linear_ring_verified_rx, @function
noble_os_linear_ring_verified_rx:
{ring_asm}
.size noble_os_linear_ring_verified_rx, {page}

.p2align 12
.globl noble_os_cafs_engine_verified_rx
.type noble_os_cafs_engine_verified_rx, @function
noble_os_cafs_engine_verified_rx:
{cafs_asm}
.size noble_os_cafs_engine_verified_rx, {page}

.p2align 12
.globl noble_os_sip_exec_verified_rx
.type noble_os_sip_exec_verified_rx, @function
noble_os_sip_exec_verified_rx:
{sip_asm}
.size noble_os_sip_exec_verified_rx, {page}

.p2align 12
.globl noble_os_mesh_proto_verified_rx
.type noble_os_mesh_proto_verified_rx, @function
noble_os_mesh_proto_verified_rx:
{mesh_asm}
.size noble_os_mesh_proto_verified_rx, {page}

.p2align 12
.globl noble_os_net_frame_verified_rx
.type noble_os_net_frame_verified_rx, @function
noble_os_net_frame_verified_rx:
{net_asm}
.size noble_os_net_frame_verified_rx, {page}

.p2align 12
.globl noble_os_kv_engine_verified_rx
.type noble_os_kv_engine_verified_rx, @function
noble_os_kv_engine_verified_rx:
{kv_asm}
.size noble_os_kv_engine_verified_rx, {page}

.p2align 12
.globl noble_os_virtio_blk_ring_verified_rx
.type noble_os_virtio_blk_ring_verified_rx, @function
noble_os_virtio_blk_ring_verified_rx:
{blk_asm}
.size noble_os_virtio_blk_ring_verified_rx, {page}

.p2align 12
.globl noble_os_shell_parse_verified_rx
.type noble_os_shell_parse_verified_rx, @function
noble_os_shell_parse_verified_rx:
{shell_asm}
.size noble_os_shell_parse_verified_rx, {page}
"#,
            page = UNIKERNEL_VERIFIED_PAGE_BYTES,
        );
    }

    if let Some(tk) = ten_kernels {
        let base_asm = generate_verified_payload_asm(&PayloadAsmParams {
            k1: None,
            k5: None,
            resp_index: None,
            four_kernels: None,
            six_kernels: None,
            seven_kernels: None,
            nine_kernels: Some(&tk.base),
            ten_kernels: None,
            eighteen_kernels: None,
            diagnostic_mode,
        });
        let mut tcp_arp_tx_bytes = tk.pvh_tcp_arp_tx.text_bytes.clone();
        if diagnostic_mode.tampered_slot_index_10slot() == Some(9) && !tcp_arp_tx_bytes.is_empty() {
            tcp_arp_tx_bytes[0] ^= 0x01;
        }
        let tcp_arp_tx_asm =
            format_asm_byte_array(&tcp_arp_tx_bytes, UNIKERNEL_VERIFIED_PAGE_BYTES, 0xCC);
        return format!(
            r#"{base_asm}
.p2align 12
.globl noble_pvh_tcp_arp_tx_verified_rx
.type noble_pvh_tcp_arp_tx_verified_rx, @function
noble_pvh_tcp_arp_tx_verified_rx:
{tcp_arp_tx_asm}
.size noble_pvh_tcp_arp_tx_verified_rx, {page}
"#,
            page = UNIKERNEL_VERIFIED_PAGE_BYTES,
        );
    }

    if let Some(nk) = nine_kernels {
        let mut ri_bytes = nk.resp_index.text_bytes.clone();
        let mut fnv_bytes = nk.fnv1a.text_bytes.clone();
        let mut eq_bytes = nk.bytes_eq.text_bytes.clone();
        let mut ck_bytes = nk.cksum.text_bytes.clone();
        let mut vc_bytes = nk.virtio_consume.text_bytes.clone();
        let mut vr_bytes = nk.virtio_recycle.text_bytes.clone();
        let mut tx_rec_bytes = nk.virtio_tx_reclaim.text_bytes.clone();
        let mut tx_sub_bytes = nk.virtio_tx_submit.text_bytes.clone();
        let mut rcr_bytes = nk.resp_cmd_router.text_bytes.clone();
        match diagnostic_mode.tampered_slot_index_9slot() {
            Some(0) if !ri_bytes.is_empty() => ri_bytes[0] ^= 0x01,
            Some(1) if !fnv_bytes.is_empty() => fnv_bytes[0] ^= 0x01,
            Some(2) if !eq_bytes.is_empty() => eq_bytes[0] ^= 0x01,
            Some(3) if !ck_bytes.is_empty() => ck_bytes[0] ^= 0x01,
            Some(4) if !vc_bytes.is_empty() => vc_bytes[0] ^= 0x01,
            Some(5) if !vr_bytes.is_empty() => vr_bytes[0] ^= 0x01,
            Some(6) if !tx_rec_bytes.is_empty() => tx_rec_bytes[0] ^= 0x01,
            Some(7) if !tx_sub_bytes.is_empty() => tx_sub_bytes[0] ^= 0x01,
            Some(8) if !rcr_bytes.is_empty() => rcr_bytes[0] ^= 0x01,
            _ => {}
        }
        let ri_asm = format_asm_byte_array(&ri_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let fnv_asm = format_asm_byte_array(&fnv_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let eq_asm = format_asm_byte_array(&eq_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let ck_asm = format_asm_byte_array(&ck_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vc_asm = format_asm_byte_array(&vc_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vr_asm = format_asm_byte_array(&vr_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let tx_rec_asm = format_asm_byte_array(&tx_rec_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let tx_sub_asm = format_asm_byte_array(&tx_sub_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let rcr_asm = format_asm_byte_array(&rcr_bytes, UNIKERNEL_VERIFIED_PAGE_BYTES, 0xCC);
        return format!(
            r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_resp_index_verified_rx
.type noble_resp_index_verified_rx, @function
noble_resp_index_verified_rx:
{ri_asm}
.size noble_resp_index_verified_rx, {slot}

.globl noble_fnv1a_verified_rx
.type noble_fnv1a_verified_rx, @function
noble_fnv1a_verified_rx:
{fnv_asm}
.size noble_fnv1a_verified_rx, {slot}

.globl noble_bytes_eq_verified_rx
.type noble_bytes_eq_verified_rx, @function
noble_bytes_eq_verified_rx:
{eq_asm}
.size noble_bytes_eq_verified_rx, {slot}

.globl noble_cksum_verified_rx
.type noble_cksum_verified_rx, @function
noble_cksum_verified_rx:
{ck_asm}
.size noble_cksum_verified_rx, {slot}

.globl noble_virtio_consume_verified_rx
.type noble_virtio_consume_verified_rx, @function
noble_virtio_consume_verified_rx:
{vc_asm}
.size noble_virtio_consume_verified_rx, {slot}

.globl noble_virtio_recycle_verified_rx
.type noble_virtio_recycle_verified_rx, @function
noble_virtio_recycle_verified_rx:
{vr_asm}
.size noble_virtio_recycle_verified_rx, {slot}

.globl noble_virtio_tx_reclaim_verified_rx
.type noble_virtio_tx_reclaim_verified_rx, @function
noble_virtio_tx_reclaim_verified_rx:
{tx_rec_asm}
.size noble_virtio_tx_reclaim_verified_rx, {slot}

.globl noble_virtio_tx_submit_verified_rx
.type noble_virtio_tx_submit_verified_rx, @function
noble_virtio_tx_submit_verified_rx:
{tx_sub_asm}
.size noble_virtio_tx_submit_verified_rx, {slot}

.p2align 12
.globl noble_resp_cmd_router_verified_rx
.type noble_resp_cmd_router_verified_rx, @function
noble_resp_cmd_router_verified_rx:
{rcr_asm}
.size noble_resp_cmd_router_verified_rx, {page}
"#,
            slot = UNIKERNEL_VERIFIED_6SLOT_BYTES,
            page = UNIKERNEL_VERIFIED_PAGE_BYTES,
        );
    }

    if let Some(svk) = seven_kernels {
        let mut ri_bytes = svk.resp_index.text_bytes.clone();
        let mut fnv_bytes = svk.fnv1a.text_bytes.clone();
        let mut eq_bytes = svk.bytes_eq.text_bytes.clone();
        let mut ck_bytes = svk.cksum.text_bytes.clone();
        let mut vc_bytes = svk.virtio_consume.text_bytes.clone();
        let mut vr_bytes = svk.virtio_recycle.text_bytes.clone();
        let mut rcr_bytes = svk.resp_cmd_router.text_bytes.clone();
        match diagnostic_mode.tampered_slot_index() {
            Some(0) if !ri_bytes.is_empty() => ri_bytes[0] ^= 0x01,
            Some(1) if !fnv_bytes.is_empty() => fnv_bytes[0] ^= 0x01,
            Some(2) if !eq_bytes.is_empty() => eq_bytes[0] ^= 0x01,
            Some(3) if !ck_bytes.is_empty() => ck_bytes[0] ^= 0x01,
            Some(4) if !vc_bytes.is_empty() => vc_bytes[0] ^= 0x01,
            Some(5) if !vr_bytes.is_empty() => vr_bytes[0] ^= 0x01,
            Some(6) if !rcr_bytes.is_empty() => rcr_bytes[0] ^= 0x01,
            _ => {}
        }
        let ri_asm = format_asm_byte_array(&ri_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let fnv_asm = format_asm_byte_array(&fnv_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let eq_asm = format_asm_byte_array(&eq_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let ck_asm = format_asm_byte_array(&ck_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vc_asm = format_asm_byte_array(&vc_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vr_asm = format_asm_byte_array(&vr_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let rcr_asm = format_asm_byte_array(&rcr_bytes, UNIKERNEL_VERIFIED_PAGE_BYTES, 0xCC);
        let tail_pad = UNIKERNEL_VERIFIED_PAGE_BYTES - 6 * UNIKERNEL_VERIFIED_6SLOT_BYTES;
        return format!(
            r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_resp_index_verified_rx
.type noble_resp_index_verified_rx, @function
noble_resp_index_verified_rx:
{ri_asm}
.size noble_resp_index_verified_rx, {slot}

.globl noble_fnv1a_verified_rx
.type noble_fnv1a_verified_rx, @function
noble_fnv1a_verified_rx:
{fnv_asm}
.size noble_fnv1a_verified_rx, {slot}

.globl noble_bytes_eq_verified_rx
.type noble_bytes_eq_verified_rx, @function
noble_bytes_eq_verified_rx:
{eq_asm}
.size noble_bytes_eq_verified_rx, {slot}

.globl noble_cksum_verified_rx
.type noble_cksum_verified_rx, @function
noble_cksum_verified_rx:
{ck_asm}
.size noble_cksum_verified_rx, {slot}

.globl noble_virtio_consume_verified_rx
.type noble_virtio_consume_verified_rx, @function
noble_virtio_consume_verified_rx:
{vc_asm}
.size noble_virtio_consume_verified_rx, {slot}

.globl noble_virtio_recycle_verified_rx
.type noble_virtio_recycle_verified_rx, @function
noble_virtio_recycle_verified_rx:
{vr_asm}
.size noble_virtio_recycle_verified_rx, {slot}

  .fill {tail_pad}, 1, 0xcc

.p2align 12
.globl noble_resp_cmd_router_verified_rx
.type noble_resp_cmd_router_verified_rx, @function
noble_resp_cmd_router_verified_rx:
{rcr_asm}
.size noble_resp_cmd_router_verified_rx, {page}
"#,
            slot = UNIKERNEL_VERIFIED_6SLOT_BYTES,
            tail_pad = tail_pad,
            page = UNIKERNEL_VERIFIED_PAGE_BYTES,
        );
    }
    if let Some(sk) = six_kernels {
        let mut ri_bytes = sk.resp_index.text_bytes.clone();
        let mut fnv_bytes = sk.fnv1a.text_bytes.clone();
        let mut eq_bytes = sk.bytes_eq.text_bytes.clone();
        let mut ck_bytes = sk.cksum.text_bytes.clone();
        let mut vc_bytes = sk.virtio_consume.text_bytes.clone();
        let mut vr_bytes = sk.virtio_recycle.text_bytes.clone();
        match diagnostic_mode.tampered_slot_index() {
            Some(0) if !ri_bytes.is_empty() => ri_bytes[0] ^= 0x01,
            Some(1) if !fnv_bytes.is_empty() => fnv_bytes[0] ^= 0x01,
            Some(2) if !eq_bytes.is_empty() => eq_bytes[0] ^= 0x01,
            Some(3) if !ck_bytes.is_empty() => ck_bytes[0] ^= 0x01,
            Some(4) if !vc_bytes.is_empty() => vc_bytes[0] ^= 0x01,
            Some(5) if !vr_bytes.is_empty() => vr_bytes[0] ^= 0x01,
            _ => {}
        }
        let ri_asm = format_asm_byte_array(&ri_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let fnv_asm = format_asm_byte_array(&fnv_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let eq_asm = format_asm_byte_array(&eq_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let ck_asm = format_asm_byte_array(&ck_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vc_asm = format_asm_byte_array(&vc_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let vr_asm = format_asm_byte_array(&vr_bytes, UNIKERNEL_VERIFIED_6SLOT_BYTES, 0xCC);
        let tail_pad = UNIKERNEL_VERIFIED_PAGE_BYTES - 6 * UNIKERNEL_VERIFIED_6SLOT_BYTES;
        return format!(
            r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_resp_index_verified_rx
.type noble_resp_index_verified_rx, @function
noble_resp_index_verified_rx:
{ri_asm}
.size noble_resp_index_verified_rx, {slot}

.globl noble_fnv1a_verified_rx
.type noble_fnv1a_verified_rx, @function
noble_fnv1a_verified_rx:
{fnv_asm}
.size noble_fnv1a_verified_rx, {slot}

.globl noble_bytes_eq_verified_rx
.type noble_bytes_eq_verified_rx, @function
noble_bytes_eq_verified_rx:
{eq_asm}
.size noble_bytes_eq_verified_rx, {slot}

.globl noble_cksum_verified_rx
.type noble_cksum_verified_rx, @function
noble_cksum_verified_rx:
{ck_asm}
.size noble_cksum_verified_rx, {slot}

.globl noble_virtio_consume_verified_rx
.type noble_virtio_consume_verified_rx, @function
noble_virtio_consume_verified_rx:
{vc_asm}
.size noble_virtio_consume_verified_rx, {slot}

.globl noble_virtio_recycle_verified_rx
.type noble_virtio_recycle_verified_rx, @function
noble_virtio_recycle_verified_rx:
{vr_asm}
.size noble_virtio_recycle_verified_rx, {slot}

  .fill {tail_pad}, 1, 0xcc
"#,
            slot = UNIKERNEL_VERIFIED_6SLOT_BYTES,
            tail_pad = tail_pad,
        );
    }

    if let Some(fk) = four_kernels {
        let mut ri_bytes = fk.resp_index.text_bytes.clone();
        let mut fnv_bytes = fk.fnv1a.text_bytes.clone();
        let mut eq_bytes = fk.bytes_eq.text_bytes.clone();
        let mut ck_bytes = fk.cksum.text_bytes.clone();
        match diagnostic_mode.tampered_slot_index() {
            Some(0) if !ri_bytes.is_empty() => ri_bytes[0] ^= 0x01,
            Some(1) if !fnv_bytes.is_empty() => fnv_bytes[0] ^= 0x01,
            Some(2) if !eq_bytes.is_empty() => eq_bytes[0] ^= 0x01,
            Some(3) if !ck_bytes.is_empty() => ck_bytes[0] ^= 0x01,
            _ => {}
        }
        let ri_asm = format_asm_byte_array(&ri_bytes, UNIKERNEL_VERIFIED_4SLOT_BYTES, 0xCC);
        let fnv_asm = format_asm_byte_array(&fnv_bytes, UNIKERNEL_VERIFIED_4SLOT_BYTES, 0xCC);
        let eq_asm = format_asm_byte_array(&eq_bytes, UNIKERNEL_VERIFIED_4SLOT_BYTES, 0xCC);
        let ck_asm = format_asm_byte_array(&ck_bytes, UNIKERNEL_VERIFIED_4SLOT_BYTES, 0xCC);
        return format!(
            r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_resp_index_verified_rx
.type noble_resp_index_verified_rx, @function
noble_resp_index_verified_rx:
{ri_asm}
.size noble_resp_index_verified_rx, {slot}

.globl noble_fnv1a_verified_rx
.type noble_fnv1a_verified_rx, @function
noble_fnv1a_verified_rx:
{fnv_asm}
.size noble_fnv1a_verified_rx, {slot}

.globl noble_bytes_eq_verified_rx
.type noble_bytes_eq_verified_rx, @function
noble_bytes_eq_verified_rx:
{eq_asm}
.size noble_bytes_eq_verified_rx, {slot}

.globl noble_cksum_verified_rx
.type noble_cksum_verified_rx, @function
noble_cksum_verified_rx:
{ck_asm}
.size noble_cksum_verified_rx, {slot}
"#,
            slot = UNIKERNEL_VERIFIED_4SLOT_BYTES
        );
    }

    let k1 = k1.expect("k1 payload required in 2-slot mode");
    let k5 = k5.expect("k5 payload required in 2-slot mode");

    if let Some(ri) = resp_index {
        let mut ri_bytes = ri.text_bytes.clone();
        if diagnostic_mode == UnikernelDiagnosticMode::TamperRxHash && !ri_bytes.is_empty() {
            // Flip 1 single bit in the hardware-RX verified resp_index page while keeping expected
            // BLAKE3 intact in .rodata so the live VM proves in-guest RX BLAKE3 tamper detection!
            ri_bytes[0] ^= 0x01;
        }
        let ri_asm = format_asm_byte_array(&ri_bytes, UNIKERNEL_VERIFIED_SLOT_BYTES, 0xCC);
        let k1_asm = format_asm_byte_array(&k1.text_bytes, UNIKERNEL_VERIFIED_SLOT_BYTES, 0xCC);
        return format!(
            r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_resp_index_verified_rx
.type noble_resp_index_verified_rx, @function
noble_resp_index_verified_rx:
{ri_asm}
.size noble_resp_index_verified_rx, {slot}

.globl noble_k1_verified_rx
.type noble_k1_verified_rx, @function
noble_k1_verified_rx:
{k1_asm}
.size noble_k1_verified_rx, {slot}
"#,
            slot = UNIKERNEL_VERIFIED_SLOT_BYTES
        );
    }

    let mut k1_bytes = k1.text_bytes.clone();
    if diagnostic_mode == UnikernelDiagnosticMode::TamperRxHash && !k1_bytes.is_empty() {
        // Flip 1 single bit in the hardware-RX verified code page while keeping expected
        // BLAKE3 intact in .rodata so the live VM proves in-guest RX BLAKE3 tamper detection!
        k1_bytes[0] ^= 0x01;
    }
    let k1_asm = format_asm_byte_array(&k1_bytes, UNIKERNEL_VERIFIED_SLOT_BYTES, 0xCC);
    let k5_asm = format_asm_byte_array(&k5.text_bytes, UNIKERNEL_VERIFIED_SLOT_BYTES, 0xCC);

    format!(
        r#".section .text.noble_verified, "ax", @progbits
.p2align 12
.globl noble_k1_verified_rx
.type noble_k1_verified_rx, @function
noble_k1_verified_rx:
{k1_asm}
.size noble_k1_verified_rx, {slot}

.globl noble_k5_verified_rx
.type noble_k5_verified_rx, @function
noble_k5_verified_rx:
{k5_asm}
.size noble_k5_verified_rx, {slot}
"#,
        slot = UNIKERNEL_VERIFIED_SLOT_BYTES
    )
}

struct ConfigHeaderParams<'a> {
    k1: Option<&'a VerifiedKernelPayload>,
    k5: Option<&'a VerifiedKernelPayload>,
    resp_index: Option<&'a VerifiedKernelPayload>,
    four_kernels: Option<&'a FourKernelBundle<'a>>,
    six_kernels: Option<&'a SixKernelBundle<'a>>,
    seven_kernels: Option<&'a SevenKernelBundle<'a>>,
    nine_kernels: Option<&'a NineKernelBundle<'a>>,
    ten_kernels: Option<&'a TenKernelBundle<'a>>,
    eighteen_kernels: Option<&'a EighteenKernelBundle<'a>>,
    guest_ip: [u8; 4],
    gateway_ip: [u8; 4],
    mode: UnikernelMode,
    diagnostic_mode: UnikernelDiagnosticMode,
}

fn generate_config_header(params: &ConfigHeaderParams<'_>) -> Result<String, PccElfError> {
    let k1 = params.k1;
    let k5 = params.k5;
    let resp_index = params.resp_index;
    let four_kernels = params.four_kernels;
    let six_kernels = params.six_kernels;
    let seven_kernels = params.seven_kernels;
    let ten_kernels = params.ten_kernels;
    let nine_kernels = params
        .eighteen_kernels
        .map(|ek| &ek.base)
        .or_else(|| params.ten_kernels.map(|tk| &tk.base))
        .or(params.nine_kernels);
    let eighteen_kernels = params.eighteen_kernels;
    let guest_ip = params.guest_ip;
    let gateway_ip = params.gateway_ip;
    let mode = params.mode;
    let diagnostic_mode = params.diagnostic_mode;
    let has_10kernels = u32::from(ten_kernels.is_some());
    let has_9kernels = u32::from(nine_kernels.is_some());
    let has_7kernels = u32::from(seven_kernels.is_some() || nine_kernels.is_some());
    let has_6kernels = u32::from(
        six_kernels.is_some() || seven_kernels.is_some() || nine_kernels.is_some(),
    );
    let has_4kernels = u32::from(
        four_kernels.is_some()
            || six_kernels.is_some()
            || seven_kernels.is_some()
            || nine_kernels.is_some(),
    );
    let k1_b3 = match k1 {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let k5_b3 = match k5 {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let active_ri = nine_kernels
        .map(|nk| nk.resp_index)
        .or_else(|| seven_kernels.map(|sk| sk.resp_index))
        .or_else(|| six_kernels.map(|sk| sk.resp_index))
        .or_else(|| four_kernels.map(|fk| fk.resp_index))
        .or(resp_index);
    let active_fnv = nine_kernels
        .map(|nk| nk.fnv1a)
        .or_else(|| seven_kernels.map(|sk| sk.fnv1a))
        .or_else(|| six_kernels.map(|sk| sk.fnv1a))
        .or_else(|| four_kernels.map(|fk| fk.fnv1a));
    let active_eq = nine_kernels
        .map(|nk| nk.bytes_eq)
        .or_else(|| seven_kernels.map(|sk| sk.bytes_eq))
        .or_else(|| six_kernels.map(|sk| sk.bytes_eq))
        .or_else(|| four_kernels.map(|fk| fk.bytes_eq));
    let active_ck = nine_kernels
        .map(|nk| nk.cksum)
        .or_else(|| seven_kernels.map(|sk| sk.cksum))
        .or_else(|| six_kernels.map(|sk| sk.cksum))
        .or_else(|| four_kernels.map(|fk| fk.cksum));
    let active_vc = nine_kernels
        .map(|nk| nk.virtio_consume)
        .or_else(|| seven_kernels.map(|sk| sk.virtio_consume))
        .or_else(|| six_kernels.map(|sk| sk.virtio_consume));
    let active_vr = nine_kernels
        .map(|nk| nk.virtio_recycle)
        .or_else(|| seven_kernels.map(|sk| sk.virtio_recycle))
        .or_else(|| six_kernels.map(|sk| sk.virtio_recycle));
    let active_tx_rec = nine_kernels.map(|nk| nk.virtio_tx_reclaim);
    let active_tx_sub = nine_kernels.map(|nk| nk.virtio_tx_submit);
    let active_rcr = nine_kernels
        .map(|nk| nk.resp_cmd_router)
        .or_else(|| seven_kernels.map(|sk| sk.resp_cmd_router));
    let has_resp_index = u32::from(active_ri.is_some());
    let ri_len = active_ri.map_or(0usize, |r| r.text_bytes.len());
    let ri_fn = active_ri.map_or("", |r| r.fn_name.as_str());
    let ri_b3 = match active_ri {
        Some(r) => hex_to_32_bytes(&r.text_blake3)?,
        None => [0u8; 32],
    };
    let fnv_len = active_fnv.map_or(0usize, |p| p.text_bytes.len());
    let eq_len = active_eq.map_or(0usize, |p| p.text_bytes.len());
    let ck_len = active_ck.map_or(0usize, |p| p.text_bytes.len());
    let vc_len = active_vc.map_or(0usize, |p| p.text_bytes.len());
    let vr_len = active_vr.map_or(0usize, |p| p.text_bytes.len());
    let tx_rec_len = active_tx_rec.map_or(0usize, |p| p.text_bytes.len());
    let tx_sub_len = active_tx_sub.map_or(0usize, |p| p.text_bytes.len());
    let rcr_len = active_rcr.map_or(0usize, |p| p.text_bytes.len());
    let fnv_b3 = match active_fnv {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let eq_b3 = match active_eq {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let ck_b3 = match active_ck {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let vc_b3 = match active_vc {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let vr_b3 = match active_vr {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let tx_rec_b3 = match active_tx_rec {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let tx_sub_b3 = match active_tx_sub {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };
    let rcr_b3 = match active_rcr {
        Some(p) => hex_to_32_bytes(&p.text_blake3)?,
        None => [0u8; 32],
    };

    let guest_ip_be = u32::from_le_bytes(guest_ip);
    let gateway_ip_be = u32::from_le_bytes(gateway_ip);
    let guest_ip_str = format_ipv4_octets(guest_ip);

    let os_extra_block = if let Some(ek18) = eighteen_kernels {
        let cap_b3 = hex_to_32_bytes(&ek18.os_cap_arena.text_blake3)?;
        let ring_b3 = hex_to_32_bytes(&ek18.os_linear_ring.text_blake3)?;
        let cafs_b3 = hex_to_32_bytes(&ek18.os_cafs_engine.text_blake3)?;
        let sip_b3 = hex_to_32_bytes(&ek18.os_sip_exec.text_blake3)?;
        let mesh_b3 = hex_to_32_bytes(&ek18.os_mesh_proto.text_blake3)?;
        let net_b3 = hex_to_32_bytes(&ek18.os_net_frame.text_blake3)?;
        let kv_b3 = hex_to_32_bytes(&ek18.os_kv_engine.text_blake3)?;
        let blk_b3 = hex_to_32_bytes(&ek18.os_virtio_blk_ring.text_blake3)?;
        let shell_b3 = hex_to_32_bytes(&ek18.os_shell_parse.text_blake3)?;
        format!(
            r#"
#ifdef NOBLE_OS_MODE
#define NOBLE_HAS_18KERNELS                  1u
#define NOBLE_OS_CAP_ARENA_TEXT_LEN          {cap_len}u
#define NOBLE_OS_LINEAR_RING_TEXT_LEN        {ring_len}u
#define NOBLE_OS_CAFS_ENGINE_TEXT_LEN        {cafs_len}u
#define NOBLE_OS_SIP_EXEC_TEXT_LEN           {sip_len}u
#define NOBLE_OS_MESH_PROTO_TEXT_LEN         {mesh_len}u
#define NOBLE_OS_NET_FRAME_TEXT_LEN          {net_len}u
#define NOBLE_OS_KV_ENGINE_TEXT_LEN          {kv_len}u
#define NOBLE_OS_VIRTIO_BLK_RING_TEXT_LEN    {blk_len}u
#define NOBLE_OS_SHELL_PARSE_TEXT_LEN        {shell_len}u
static const uint8_t NOBLE_OS_CAP_ARENA_EXPECTED_BLAKE3[32]       = {{ {cap_arr} }};
static const uint8_t NOBLE_OS_LINEAR_RING_EXPECTED_BLAKE3[32]     = {{ {ring_arr} }};
static const uint8_t NOBLE_OS_CAFS_ENGINE_EXPECTED_BLAKE3[32]     = {{ {cafs_arr} }};
static const uint8_t NOBLE_OS_SIP_EXEC_EXPECTED_BLAKE3[32]        = {{ {sip_arr} }};
static const uint8_t NOBLE_OS_MESH_PROTO_EXPECTED_BLAKE3[32]      = {{ {mesh_arr} }};
static const uint8_t NOBLE_OS_NET_FRAME_EXPECTED_BLAKE3[32]       = {{ {net_arr} }};
static const uint8_t NOBLE_OS_KV_ENGINE_EXPECTED_BLAKE3[32]       = {{ {kv_arr} }};
static const uint8_t NOBLE_OS_VIRTIO_BLK_RING_EXPECTED_BLAKE3[32] = {{ {blk_arr} }};
static const uint8_t NOBLE_OS_SHELL_PARSE_EXPECTED_BLAKE3[32]     = {{ {shell_arr} }};
#endif
"#,
            cap_len = ek18.os_cap_arena.text_bytes.len(),
            ring_len = ek18.os_linear_ring.text_bytes.len(),
            cafs_len = ek18.os_cafs_engine.text_bytes.len(),
            sip_len = ek18.os_sip_exec.text_bytes.len(),
            mesh_len = ek18.os_mesh_proto.text_bytes.len(),
            net_len = ek18.os_net_frame.text_bytes.len(),
            kv_len = ek18.os_kv_engine.text_bytes.len(),
            blk_len = ek18.os_virtio_blk_ring.text_bytes.len(),
            shell_len = ek18.os_shell_parse.text_bytes.len(),
            cap_arr = format_c_byte_array(&cap_b3),
            ring_arr = format_c_byte_array(&ring_b3),
            cafs_arr = format_c_byte_array(&cafs_b3),
            sip_arr = format_c_byte_array(&sip_b3),
            mesh_arr = format_c_byte_array(&mesh_b3),
            net_arr = format_c_byte_array(&net_b3),
            kv_arr = format_c_byte_array(&kv_b3),
            blk_arr = format_c_byte_array(&blk_b3),
            shell_arr = format_c_byte_array(&shell_b3),
        )
    } else {
        String::new()
    };

    let tcp_arp_tx_extra_block = if let Some(tk) = ten_kernels {
        let tcp_b3 = hex_to_32_bytes(&tk.pvh_tcp_arp_tx.text_blake3)?;
        format!(
            r#"
#define NOBLE_PVH_TCP_ARP_TX_TEXT_LEN        {tcp_len}u
static const uint8_t NOBLE_PVH_TCP_ARP_TX_EXPECTED_BLAKE3[32] = {{ {tcp_arr} }};
"#,
            tcp_len = tk.pvh_tcp_arp_tx.text_bytes.len(),
            tcp_arr = format_c_byte_array(&tcp_b3),
        )
    } else {
        "#define NOBLE_PVH_TCP_ARP_TX_TEXT_LEN        0u\n".to_string()
    };

    Ok(format!(
        r#"#ifndef NOBLE_UNIKERNEL_CONFIG_H
#define NOBLE_UNIKERNEL_CONFIG_H

#include <stdint.h>

#define NOBLE_MODE_SELFTEST              0u
#define NOBLE_MODE_RESP_SERVER           1u
#define NOBLE_UNIKERNEL_MODE             {mode_int}u

#define NOBLE_DIAG_NORMAL                0u
#define NOBLE_DIAG_WX_WRITE_FAULT        1u
#define NOBLE_DIAG_GUARD_READ_FAULT      2u
#define NOBLE_DIAG_TAMPER_RX_HASH        3u
#define NOBLE_DIAG_STUB_INDEXER          4u
#define NOBLE_DIAG_STUB_CKSUM            5u
#define NOBLE_DIAG_TAMPER_FNV1A          6u
#define NOBLE_DIAG_TAMPER_BYTES_EQ       7u
#define NOBLE_DIAG_TAMPER_CKSUM          8u
#define NOBLE_DIAG_STUB_VIRTIO_CONSUME   9u
#define NOBLE_DIAG_TAMPER_VIRTIO_CONSUME 10u
#define NOBLE_DIAG_TAMPER_VIRTIO_RECYCLE 11u
#define NOBLE_DIAG_TAMPER_RESP_CMD_ROUTER 12u
#define NOBLE_DIAG_STUB_CMD_ROUTER       13u
#define NOBLE_DIAG_WX_WRITE_FAULT_PAGE1  14u
#define NOBLE_DIAG_TAMPER_VIRTIO_TX_RECLAIM 15u
#define NOBLE_DIAG_TAMPER_VIRTIO_TX_SUBMIT  16u
#define NOBLE_DIAG_TAMPER_TCP_ARP_TX     17u
#define NOBLE_DIAG_STUB_TCP_ARP_TX       18u

#define NOBLE_DIAGNOSTIC_MODE            {diag_mode}u
#define NOBLE_HAS_RESP_INDEX             {has_resp_index}u
#define NOBLE_HAS_4KERNELS               {has_4kernels}u
#define NOBLE_HAS_6KERNELS               {has_6kernels}u
#define NOBLE_HAS_7KERNELS               {has_7kernels}u
#define NOBLE_HAS_9KERNELS               {has_9kernels}u
#define NOBLE_HAS_10KERNELS              {has_10kernels}u
#define NOBLE_GUEST_IP_BE                0x{guest_ip_be:08x}u
#define NOBLE_GATEWAY_IP_BE              0x{gateway_ip_be:08x}u
#define NOBLE_GUEST_IP_STR               "{guest_ip_str}"

#define NOBLE_K1_TEXT_LEN                {k1_len}u
#define NOBLE_K5_TEXT_LEN                {k5_len}u
#define NOBLE_RESP_INDEX_TEXT_LEN        {ri_len}u
#define NOBLE_FNV1A_TEXT_LEN             {fnv_len}u
#define NOBLE_BYTES_EQ_TEXT_LEN          {eq_len}u
#define NOBLE_CKSUM_TEXT_LEN             {ck_len}u
#define NOBLE_VIRTIO_CONSUME_TEXT_LEN    {vc_len}u
#define NOBLE_VIRTIO_RECYCLE_TEXT_LEN    {vr_len}u
#define NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN {tx_rec_len}u
#define NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN  {tx_sub_len}u
#define NOBLE_RESP_CMD_ROUTER_TEXT_LEN   {rcr_len}u
#define NOBLE_K1_MAX_LEN                 {k1_max}ULL
#define NOBLE_K5_MAX_LEN                 {k5_max}ULL
#define NOBLE_K1_FN_NAME                 "{k1_fn}"
#define NOBLE_K5_FN_NAME                 "{k5_fn}"
#define NOBLE_RESP_INDEX_FN_NAME         "{ri_fn}"

#if NOBLE_HAS_9KERNELS
static const uint8_t NOBLE_RESP_INDEX_EXPECTED_BLAKE3[32]        = {{ {ri_b3_arr} }};
static const uint8_t NOBLE_FNV1A_EXPECTED_BLAKE3[32]             = {{ {fnv_b3_arr} }};
static const uint8_t NOBLE_BYTES_EQ_EXPECTED_BLAKE3[32]          = {{ {eq_b3_arr} }};
static const uint8_t NOBLE_CKSUM_EXPECTED_BLAKE3[32]             = {{ {ck_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3[32]    = {{ {vc_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3[32]    = {{ {vr_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_TX_RECLAIM_EXPECTED_BLAKE3[32] = {{ {tx_rec_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_TX_SUBMIT_EXPECTED_BLAKE3[32]  = {{ {tx_sub_b3_arr} }};
static const uint8_t NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3[32]   = {{ {rcr_b3_arr} }};
#elif NOBLE_HAS_7KERNELS
static const uint8_t NOBLE_RESP_INDEX_EXPECTED_BLAKE3[32]      = {{ {ri_b3_arr} }};
static const uint8_t NOBLE_FNV1A_EXPECTED_BLAKE3[32]           = {{ {fnv_b3_arr} }};
static const uint8_t NOBLE_BYTES_EQ_EXPECTED_BLAKE3[32]        = {{ {eq_b3_arr} }};
static const uint8_t NOBLE_CKSUM_EXPECTED_BLAKE3[32]           = {{ {ck_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3[32]  = {{ {vc_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3[32]  = {{ {vr_b3_arr} }};
static const uint8_t NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3[32] = {{ {rcr_b3_arr} }};
#elif NOBLE_HAS_6KERNELS
static const uint8_t NOBLE_RESP_INDEX_EXPECTED_BLAKE3[32]     = {{ {ri_b3_arr} }};
static const uint8_t NOBLE_FNV1A_EXPECTED_BLAKE3[32]          = {{ {fnv_b3_arr} }};
static const uint8_t NOBLE_BYTES_EQ_EXPECTED_BLAKE3[32]       = {{ {eq_b3_arr} }};
static const uint8_t NOBLE_CKSUM_EXPECTED_BLAKE3[32]          = {{ {ck_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3[32] = {{ {vc_b3_arr} }};
static const uint8_t NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3[32] = {{ {vr_b3_arr} }};
#elif NOBLE_HAS_4KERNELS
static const uint8_t NOBLE_RESP_INDEX_EXPECTED_BLAKE3[32]     = {{ {ri_b3_arr} }};
static const uint8_t NOBLE_FNV1A_EXPECTED_BLAKE3[32]          = {{ {fnv_b3_arr} }};
static const uint8_t NOBLE_BYTES_EQ_EXPECTED_BLAKE3[32]       = {{ {eq_b3_arr} }};
static const uint8_t NOBLE_CKSUM_EXPECTED_BLAKE3[32]          = {{ {ck_b3_arr} }};
#elif NOBLE_HAS_RESP_INDEX
static const uint8_t NOBLE_K1_EXPECTED_BLAKE3[32]             = {{ {k1_b3_arr} }};
static const uint8_t NOBLE_RESP_INDEX_EXPECTED_BLAKE3[32]     = {{ {ri_b3_arr} }};
#else
static const uint8_t NOBLE_K1_EXPECTED_BLAKE3[32]             = {{ {k1_b3_arr} }};
static const uint8_t NOBLE_K5_EXPECTED_BLAKE3[32]             = {{ {k5_b3_arr} }};
#endif
{os_extra_block}
{tcp_arp_tx_extra_block}
#endif
"#,
        os_extra_block = os_extra_block,
        tcp_arp_tx_extra_block = tcp_arp_tx_extra_block,
        mode_int = mode.as_c_enum_int(),
        diag_mode = diagnostic_mode.as_c_enum_int(),
        has_resp_index = has_resp_index,
        has_4kernels = has_4kernels,
        has_6kernels = has_6kernels,
        has_7kernels = has_7kernels,
        has_9kernels = has_9kernels,
        has_10kernels = has_10kernels,
        guest_ip_be = guest_ip_be,
        gateway_ip_be = gateway_ip_be,
        guest_ip_str = guest_ip_str,
        k1_len = k1.map_or(0usize, |p| p.text_bytes.len()),
        k5_len = k5.map_or(0usize, |p| p.text_bytes.len()),
        ri_len = ri_len,
        fnv_len = fnv_len,
        eq_len = eq_len,
        ck_len = ck_len,
        vc_len = vc_len,
        vr_len = vr_len,
        tx_rec_len = tx_rec_len,
        tx_sub_len = tx_sub_len,
        rcr_len = rcr_len,
        k1_max = k1.map_or(4_611_686_018_427_387_903u64, |p| p.max_admissible_len),
        k5_max = k5.map_or(4_611_686_018_427_387_903u64, |p| p.max_admissible_len),
        k1_fn = k1.map_or("", |p| p.fn_name.as_str()),
        k5_fn = k5.map_or("", |p| p.fn_name.as_str()),
        ri_fn = ri_fn,
        k1_b3_arr = format_c_byte_array(&k1_b3),
        k5_b3_arr = format_c_byte_array(&k5_b3),
        ri_b3_arr = format_c_byte_array(&ri_b3),
        fnv_b3_arr = format_c_byte_array(&fnv_b3),
        eq_b3_arr = format_c_byte_array(&eq_b3),
        ck_b3_arr = format_c_byte_array(&ck_b3),
        vc_b3_arr = format_c_byte_array(&vc_b3),
        vr_b3_arr = format_c_byte_array(&vr_b3),
        tx_rec_b3_arr = format_c_byte_array(&tx_rec_b3),
        tx_sub_b3_arr = format_c_byte_array(&tx_sub_b3),
        rcr_b3_arr = format_c_byte_array(&rcr_b3),
    ))
}

const UNIKERNEL_LINKER_LD: &str = r#"ENTRY(_pvh_start)

PHDRS {
  text   PT_LOAD FLAGS(5); /* PF_R | PF_X */
  rodata PT_LOAD FLAGS(4); /* PF_R */
  data   PT_LOAD FLAGS(6); /* PF_R | PF_W */
  note   PT_NOTE FLAGS(4); /* PF_R */
}

SECTIONS {
  . = 0x00200000;

  __text_start = .;
  .text : ALIGN(4096) {
    KEEP(*(.boot))
    *(EXCLUDE_FILE(*verified_payload.o) .text .text.*)
  } :text

  . = ALIGN(4096);
  __noble_verified_start = .;
  .text.noble_verified : ALIGN(4096) {
    KEEP(*verified_payload.o(.text.noble_verified))
  } :text
  . = ALIGN(4096);
  __noble_verified_end = .;
  __text_end = .;

  . = ALIGN(4096);
  __rodata_start = .;
  .note.Xen : ALIGN(4) {
    KEEP(*(.note.Xen))
  } :rodata :note
  .rodata : ALIGN(16) {
    *(.rodata .rodata.*)
  } :rodata
  . = ALIGN(4096);
  __rodata_end = .;

  . = ALIGN(4096);
  __data_start = .;
  .data : ALIGN(16) {
    *(.data .data.*)
  } :data

  . = ALIGN(4096);
  __bss_start = .;
  .bss (NOLOAD) : ALIGN(4096) {
    *(.bss.pagetables)
    *(.bss.guards)
    *(.bss .bss.* COMMON)
  } :data
  . = ALIGN(4096);
  __bss_end = .;

  /DISCARD/ : {
    *(.comment)
    *(.eh_frame*)
    *(.note.gnu.*)
  }
}
"#;

const UNIKERNEL_BOOT_S: &str = r#"/* Bare-metal x86_64 PVH Direct-Boot Entry + 64-bit Long-Mode Trampoline + 32-vector IDT Stubs */

.section .note.Xen, "a", @note
.p2align 2
  .long 4                   /* n_namesz: "Xen\0" */
  .long 4                   /* n_descsz: uint32_t phys32 entry */
  .long 18                  /* XEN_ELFNOTE_PHYS32_ENTRY */
  .asciz "Xen"
  .long _pvh_start

.section .boot, "ax", @progbits
.code32
.globl _pvh_start
.type _pvh_start, @function
_pvh_start:
  cli
  cld
  /* Preserve PVH hvm_start_info physical pointer passed in %ebx */
  movl %ebx, %ebp

  /* Zero entire .bss (page tables, stack, guard arenas) using rep stosd (no stack required) */
  movl $__bss_start, %edi
  movl $__bss_end, %ecx
  subl %edi, %ecx
  shrl $2, %ecx
  xorl %eax, %eax
  rep stosl

  /* Build temporary 2 MB identity boot page tables covering 0..32 MB (16 x 2 MB PDEs).
   * noble_unikernel_main immediately replaces these with strict 4 KB hardware W^X + P=0 guard page tables! */
  movl $boot_pdpt, %eax
  orl  $0x03, %eax
  movl %eax, boot_pml4

  movl $boot_pd, %eax
  orl  $0x03, %eax
  movl %eax, boot_pdpt

  movl $boot_pd, %edi
  xorl %ecx, %ecx
1:
  movl %ecx, %eax
  shll $21, %eax
  orl  $0x83, %eax          /* P=1, RW=1, PS=1 (2 MB) */
  movl %eax, (%edi)
  movl $0, 4(%edi)
  addl $8, %edi
  incl %ecx
  cmpl $16, %ecx
  jb 1b

  /* Load temporary CR3 */
  movl $boot_pml4, %eax
  movl %eax, %cr3

  /* Enable CR4.PAE (bit 5) */
  movl %cr4, %eax
  orl  $0x20, %eax
  movl %eax, %cr4

  /* Enable IA32_EFER.LME (bit 8) + IA32_EFER.NXE (bit 11) */
  movl $0xC0000080, %ecx
  rdmsr
  orl  $0x900, %eax
  wrmsr

  /* Enable CR0.PG (bit 31) + CR0.WP (bit 16 — Ring-0 enforces RW=0!) + CR0.MP (bit 1); clear CR0.EM (bit 2) */
  movl %cr0, %eax
  andl $~0x04, %eax
  orl  $0x80010002, %eax
  movl %eax, %cr0

  /* Load 64-bit GDT and far-jump into 64-bit Long Mode */
  lgdt gdt64_ptr
  ljmp $0x08, $long_mode_entry

.code64
long_mode_entry:
  movw $0x10, %ax
  movw %ax, %ds
  movw %ax, %es
  movw %ax, %ss
  movw %ax, %fs
  movw %ax, %gs

  /* Switch to guarded 64 KB Ring-0 kernel stack (16-byte aligned) */
  leaq kernel_stack_top(%rip), %rsp
  /* Pass zero-extended hvm_start_info physical address as arg1 (%rdi) */
  movl %ebp, %edi
  call noble_unikernel_main

halt_forever:
  cli
  hlt
  jmp halt_forever

/* Minimal 64-bit IDT exception stubs (vectors 0..31) */
.macro ISR_NOERR vec
.globl isr_stub_\vec
isr_stub_\vec:
  pushq $0
  pushq $\vec
  jmp isr_common
.endm

.macro ISR_ERR vec
.globl isr_stub_\vec
isr_stub_\vec:
  pushq $\vec
  jmp isr_common
.endm

ISR_NOERR 0
ISR_NOERR 1
ISR_NOERR 2
ISR_NOERR 3
ISR_NOERR 4
ISR_NOERR 5
ISR_NOERR 6
ISR_NOERR 7
ISR_ERR   8
ISR_NOERR 9
ISR_ERR   10
ISR_ERR   11
ISR_ERR   12
ISR_ERR   13
ISR_ERR   14
ISR_NOERR 15
ISR_NOERR 16
ISR_ERR   17
ISR_NOERR 18
ISR_NOERR 19
ISR_NOERR 20
ISR_ERR   21
ISR_NOERR 22
ISR_NOERR 23
ISR_NOERR 24
ISR_NOERR 25
ISR_NOERR 26
ISR_NOERR 27
ISR_NOERR 28
ISR_ERR   29
ISR_ERR   30
ISR_NOERR 31

isr_common:
  /* Stack top on entry: [rsp+0]=vector, [rsp+8]=err_code, [rsp+16]=rip */
  movq 0(%rsp), %rdi        /* arg1: vector */
  movq 8(%rsp), %rsi        /* arg2: err_code */
  movq 16(%rsp), %rdx       /* arg3: faulting rip */
  movq %cr2, %rcx           /* arg4: cr2 faulting address */
  /* Ensure 16-byte stack alignment before calling C handler (which never returns) */
  andq $-16, %rsp
  call noble_exception_handler
  jmp halt_forever

.section .rodata, "a", @progbits
.p2align 3
gdt64:
  .quad 0x0000000000000000  /* 0x00: null */
  .quad 0x00AF9A000000FFFF  /* 0x08: 64-bit Ring-0 code (L=1, D=0, P=1, DPL=0, RX) */
  .quad 0x00CF92000000FFFF  /* 0x10: 64-bit Ring-0 data (P=1, DPL=0, RW) */
gdt64_end:

gdt64_ptr:
  .word gdt64_end - gdt64 - 1
  .quad gdt64

.globl isr_stub_table
.p2align 3
isr_stub_table:
  .quad isr_stub_0,  isr_stub_1,  isr_stub_2,  isr_stub_3
  .quad isr_stub_4,  isr_stub_5,  isr_stub_6,  isr_stub_7
  .quad isr_stub_8,  isr_stub_9,  isr_stub_10, isr_stub_11
  .quad isr_stub_12, isr_stub_13, isr_stub_14, isr_stub_15
  .quad isr_stub_16, isr_stub_17, isr_stub_18, isr_stub_19
  .quad isr_stub_20, isr_stub_21, isr_stub_22, isr_stub_23
  .quad isr_stub_24, isr_stub_25, isr_stub_26, isr_stub_27
  .quad isr_stub_28, isr_stub_29, isr_stub_30, isr_stub_31

/* Page-aligned boot + strict 4 KB W^X page tables in .bss (0 bytes on disk!) */
.section .bss.pagetables, "aw", @nobits
.p2align 12
boot_pml4:
  .space 4096
boot_pdpt:
  .space 4096
boot_pd:
  .space 4096

.globl wx_pml4
wx_pml4:
  .space 4096
.globl wx_pdpt
wx_pdpt:
  .space 4096
.globl wx_pd
wx_pd:
  .space 4096
.globl wx_pts
wx_pts:
  .space 16 * 4096         /* 16 page tables = 8192 x 4 KB = 32 MB fine-grained 4 KB mapping */
.globl mmio_pt_pool
mmio_pt_pool:
  .space 16 * 4096         /* On-demand 2 MB uncacheable RW|NX PDPT/PD pages for PCI MMIO BARs */

/* Contiguous page-aligned guarded 1 MB input, 4 KB output, and 64 KB Ring-0 stack arenas (0 bytes on disk!).
 * Stack is separated from output/input by >= 64 KB unmapped padding so [live_rsp - 64KB, live_rsp + 64KB)
 * is strictly disjoint from all input/output arenas! */
.section .bss.guards, "aw", @nobits
.p2align 12
.globl input_guard_lo
input_guard_lo:
  .space 4096
.globl input_buf
input_buf:
  .space 1048576
.globl input_guard_hi
input_guard_hi:
  .space 4096

.globl out_guard_lo
out_guard_lo:
  .space 4096
.globl out_buf
out_buf:
  .space 4096
.globl out_guard_hi
out_guard_hi:
  .space 4096

.globl stack_sep_pad
stack_sep_pad:
  .space 65536
.globl stack_guard_lo
stack_guard_lo:
  .space 4096
.globl kernel_stack
kernel_stack:
  .space 65536
.globl kernel_stack_top
kernel_stack_top:
"#;

const UNIKERNEL_MAIN_C: &str = r#"/* Noble Bare-Metal x86_64 PVH Unikernel (Zero Linux, Zero BIOS, Zero libc, Zero dlopen) */
#include <stddef.h>
#include <stdint.h>
#include "unikernel_config.h"
#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_RESP_SERVER
#include "unikernel_net.h"
#include "unikernel_resp.h"
#ifdef NOBLE_OS_MODE
#include "unikernel_blk.h"
#include "unikernel_mesh.h"
#include "unikernel_os.h"
#endif
#endif

/* Linker symbols */
extern uint8_t __text_start[];
extern uint8_t __text_end[];
extern uint8_t __noble_verified_start[];
extern uint8_t __noble_verified_end[];
extern uint8_t __rodata_start[];
extern uint8_t __rodata_end[];
extern uint8_t __data_start[];
extern uint8_t __bss_start[];
extern uint8_t __bss_end[];

#if NOBLE_HAS_9KERNELS
#define NOBLE_COLD_NOINLINE __attribute__((noinline))
extern uint8_t noble_resp_index_verified_rx[];
extern uint8_t noble_fnv1a_verified_rx[];
extern uint8_t noble_bytes_eq_verified_rx[];
extern uint8_t noble_cksum_verified_rx[];
extern uint8_t noble_virtio_consume_verified_rx[];
extern uint8_t noble_virtio_recycle_verified_rx[];
extern uint8_t noble_virtio_tx_reclaim_verified_rx[];
extern uint8_t noble_virtio_tx_submit_verified_rx[];
extern uint8_t noble_resp_cmd_router_verified_rx[];
#if NOBLE_HAS_10KERNELS
extern uint8_t noble_pvh_tcp_arp_tx_verified_rx[];
#endif
#elif NOBLE_HAS_7KERNELS
#define NOBLE_COLD_NOINLINE __attribute__((noinline))
extern uint8_t noble_resp_index_verified_rx[];
extern uint8_t noble_fnv1a_verified_rx[];
extern uint8_t noble_bytes_eq_verified_rx[];
extern uint8_t noble_cksum_verified_rx[];
extern uint8_t noble_virtio_consume_verified_rx[];
extern uint8_t noble_virtio_recycle_verified_rx[];
extern uint8_t noble_resp_cmd_router_verified_rx[];
#elif NOBLE_HAS_6KERNELS
#define NOBLE_COLD_NOINLINE __attribute__((noinline))
extern uint8_t noble_resp_index_verified_rx[];
extern uint8_t noble_fnv1a_verified_rx[];
extern uint8_t noble_bytes_eq_verified_rx[];
extern uint8_t noble_cksum_verified_rx[];
extern uint8_t noble_virtio_consume_verified_rx[];
extern uint8_t noble_virtio_recycle_verified_rx[];
#elif NOBLE_HAS_4KERNELS
#define NOBLE_COLD_NOINLINE
extern uint8_t noble_resp_index_verified_rx[];
extern uint8_t noble_fnv1a_verified_rx[];
extern uint8_t noble_bytes_eq_verified_rx[];
extern uint8_t noble_cksum_verified_rx[];
#elif NOBLE_HAS_RESP_INDEX
#define NOBLE_COLD_NOINLINE
extern uint8_t noble_resp_index_verified_rx[];
extern uint8_t noble_k1_verified_rx[];
#else
#define NOBLE_COLD_NOINLINE
extern uint8_t noble_k1_verified_rx[];
extern uint8_t noble_k5_verified_rx[];
#endif

#define NOBLE_WX_PT_COUNT 16u
#define NOBLE_MMIO_PT_POOL_COUNT 16u

extern uint64_t wx_pml4[512];
extern uint64_t wx_pdpt[512];
extern uint64_t wx_pd[512];
extern uint64_t wx_pts[NOBLE_WX_PT_COUNT][512];
extern uint64_t mmio_pt_pool[NOBLE_MMIO_PT_POOL_COUNT][512];

extern uint8_t stack_sep_pad[65536];
extern uint8_t stack_guard_lo[4096];
extern uint8_t kernel_stack[65536];
extern uint8_t out_guard_lo[4096];
extern uint8_t out_buf[4096];
extern uint8_t out_guard_hi[4096];
extern uint8_t input_guard_lo[4096];
extern uint8_t input_buf[1048576];
extern uint8_t input_guard_hi[4096];

extern const uint64_t isr_stub_table[32];

static uint64_t g_hvm_start_info_paddr = 0;
static uint64_t g_executed_verified_kernels = 0;

/* ---- Minimal no-libc memory helpers ---- */
static void k_memset(void *dst, uint8_t val, size_t n) {
  uint8_t *p = (uint8_t *)dst;
  for (size_t i = 0; i < n; i++) p[i] = val;
}

static void k_memcpy(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  for (size_t i = 0; i < n; i++) d[i] = s[i];
}

/* ---- Port I/O & COM1 (0x3F8) UART ---- */
static inline void outb(uint16_t port, uint8_t val) {
  __asm__ volatile("outb %0, %1" :: "a"(val), "Nd"(port));
}

static inline void outw(uint16_t port, uint16_t val) {
  __asm__ volatile("outw %0, %1" :: "a"(val), "Nd"(port));
}

static inline uint8_t inb(uint16_t port) {
  uint8_t ret = 0;
  __asm__ volatile("inb %1, %0" : "=a"(ret) : "Nd"(port));
  return ret;
}

static void com1_init(void) {
  outb(0x3F8 + 1, 0x00);
  outb(0x3F8 + 3, 0x80);
  outb(0x3F8 + 0, 0x01);
  outb(0x3F8 + 1, 0x00);
  outb(0x3F8 + 3, 0x03);
  outb(0x3F8 + 2, 0xC7);
  outb(0x3F8 + 4, 0x0B);
}

static void com1_putc(char c) {
  for (uint32_t spin = 0; spin < 100000u; spin++) {
    if ((inb(0x3F8 + 5) & 0x20u) != 0) break;
  }
  outb(0x3F8, (uint8_t)c);
}

static void com1_flush(void) {
  for (uint32_t spin = 0; spin < 200000u; spin++) {
    if ((inb(0x3F8 + 5) & 0x60u) == 0x60u) break;
  }
}

NOBLE_COLD_NOINLINE static void com1_puts(const char *s) {
  while (*s) com1_putc(*s++);
}

NOBLE_COLD_NOINLINE static void com1_put_u64(uint64_t v) {
  char buf[24];
  int n = 0;
  if (v == 0) {
    com1_putc('0');
    return;
  }
  while (v > 0) {
    buf[n++] = (char)('0' + (v % 10ULL));
    v /= 10ULL;
  }
  while (n > 0) com1_putc(buf[--n]);
}

#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_SELFTEST
static void com1_put_i64(int64_t v) {
  if (v < 0) {
    com1_putc('-');
    com1_put_u64((uint64_t)(-(v + 1)) + 1ULL);
  } else {
    com1_put_u64((uint64_t)v);
  }
}
#endif

NOBLE_COLD_NOINLINE static void com1_put_hex64(uint64_t v) {
  static const char HEX[] = "0123456789abcdef";
  com1_puts("0x");
  int started = 0;
  for (int shift = 60; shift >= 0; shift -= 4) {
    uint8_t nib = (uint8_t)((v >> shift) & 0xFu);
    if (nib != 0 || started || shift == 0) {
      com1_putc(HEX[nib]);
      started = 1;
    }
  }
}

NOBLE_COLD_NOINLINE static void com1_put_hex_bytes(const uint8_t *b, size_t n) {
  static const char HEX[] = "0123456789abcdef";
  for (size_t i = 0; i < n; i++) {
    com1_putc(HEX[(b[i] >> 4) & 0xFu]);
    com1_putc(HEX[b[i] & 0xFu]);
  }
}

#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_RESP_SERVER
NOBLE_COLD_NOINLINE static void com1_put_mac(const uint8_t mac[6]) {
  static const char HEX[] = "0123456789abcdef";
  for (size_t i = 0; i < 6u; i++) {
    if (i > 0u) com1_putc(':');
    com1_putc(HEX[(mac[i] >> 4) & 0xFu]);
    com1_putc(HEX[mac[i] & 0xFu]);
  }
}
#endif

/* ---- Control Registers, MSRs, CPUID, XCR0, RDTSC ---- */
static inline uint64_t read_cr0(void) {
  uint64_t v = 0;
  __asm__ volatile("mov %%cr0, %0" : "=r"(v));
  return v;
}

static inline void write_cr0(uint64_t v) {
  __asm__ volatile("mov %0, %%cr0" :: "r"(v) : "memory");
}

static inline uint64_t read_cr4(void) {
  uint64_t v = 0;
  __asm__ volatile("mov %%cr4, %0" : "=r"(v));
  return v;
}

static inline void write_cr4(uint64_t v) {
  __asm__ volatile("mov %0, %%cr4" :: "r"(v) : "memory");
}

static inline void write_cr3(uint64_t v) {
  __asm__ volatile("mov %0, %%cr3" :: "r"(v) : "memory");
}

static inline uint64_t read_efer(void) {
  uint32_t lo = 0, hi = 0;
  __asm__ volatile("rdmsr" : "=a"(lo), "=d"(hi) : "c"(0xC0000080u));
  return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline uint64_t read_rdtsc_serialized(void) {
  uint32_t lo = 0, hi = 0;
  __asm__ volatile("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
  return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline void cpuid_leaf(uint32_t leaf, uint32_t subleaf,
                              uint32_t *eax, uint32_t *ebx, uint32_t *ecx, uint32_t *edx) {
  __asm__ volatile("cpuid"
                   : "=a"(*eax), "=b"(*ebx), "=c"(*ecx), "=d"(*edx)
                   : "a"(leaf), "c"(subleaf));
}

static inline void xsetbv0(uint64_t val) {
  uint32_t lo = (uint32_t)(val & 0xFFFFFFFFULL);
  uint32_t hi = (uint32_t)(val >> 32);
  __asm__ volatile("xsetbv" :: "c"(0u), "a"(lo), "d"(hi));
}

static inline uint64_t xgetbv0(void) {
  uint32_t lo = 0, hi = 0;
  __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0u));
  return ((uint64_t)hi << 32) | (uint64_t)lo;
}

/* ---- Clean VM Power-Off for BOTH Cloud Hypervisor 54.0 AND QEMU 11.1.2 KVM ---- */
typedef struct __attribute__((packed)) {
  uint32_t magic;       /* 0x336ec578 */
  uint32_t version;
  uint32_t flags;
  uint32_t nr_modules;
  uint64_t modlist_paddr;
  uint64_t cmdline_paddr;
  uint64_t rsdp_paddr;
} hvm_start_info_t;

typedef struct __attribute__((packed)) {
  uint8_t sig[8];       /* "RSD PTR " */
  uint8_t checksum;
  uint8_t oem_id[6];
  uint8_t revision;
  uint32_t rsdt_addr;
  uint32_t length;
  uint64_t xsdt_addr;
  uint8_t ext_checksum;
  uint8_t reserved[3];
} acpi_rsdp_t;

typedef struct __attribute__((packed)) {
  uint8_t sig[4];
  uint32_t length;
  uint8_t revision;
  uint8_t checksum;
  uint8_t oem_id[6];
  uint8_t oem_table_id[8];
  uint32_t oem_revision;
  uint32_t creator_id;
  uint32_t creator_revision;
} acpi_sdt_hdr_t;

typedef struct __attribute__((packed)) {
  uint8_t addr_space;   /* 1 = System I/O */
  uint8_t bit_width;
  uint8_t bit_offset;
  uint8_t access_size;
  uint64_t address;
} acpi_gas_t;

static int sig_eq(const uint8_t *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != (uint8_t)b[i]) return 0;
  }
  return 1;
}

static void try_acpi_fadt_poweroff(uint64_t fadt_paddr) {
  /* Only dereference ACPI tables within our mapped low-memory window (4 KB..2 MB) */
  if (fadt_paddr < 4096ULL || fadt_paddr + 256ULL >= 0x00200000ULL) return;
  const uint8_t *fadt = (const uint8_t *)(uintptr_t)fadt_paddr;
  const acpi_sdt_hdr_t *hdr = (const acpi_sdt_hdr_t *)fadt;
  if (!sig_eq(hdr->sig, "FACP", 4)) return;

  /* 1. Hardware-reduced ACPI 5.0+ SLEEP_CONTROL_REG (offset 244) — used by Cloud Hypervisor! */
  if (hdr->length >= 256u) {
    const acpi_gas_t *sleep_ctrl = (const acpi_gas_t *)(fadt + 244u);
    if (sleep_ctrl->addr_space == 1u && sleep_ctrl->address > 0u && sleep_ctrl->address <= 0xFFFFu) {
      /* SLP_TYPa = 5 (S5) in bits 4:2, SLP_EN = 1 in bit 5 => 0x34 */
      outb((uint16_t)sleep_ctrl->address, (uint8_t)((5u << 2) | (1u << 5)));
    }
  }
  /* 2. Legacy PM1a_CNT_BLK (offset 64) — used by QEMU PIIX4/Q35! */
  if (hdr->length >= 68u) {
    uint32_t pm1a = 0;
    k_memcpy(&pm1a, fadt + 64u, 4u);
    if (pm1a > 0u && pm1a <= 0xFFFFu) {
      outw((uint16_t)pm1a, 0x2000u);
    }
  }
  /* 3. FADT RESET_REG (offset 116) + RESET_VALUE (offset 128) */
  if (hdr->length >= 129u) {
    const acpi_gas_t *reset_reg = (const acpi_gas_t *)(fadt + 116u);
    uint8_t reset_val = fadt[128u];
    if (reset_reg->addr_space == 1u && reset_reg->address > 0u && reset_reg->address <= 0xFFFFu) {
      outb((uint16_t)reset_reg->address, reset_val);
    }
  }
}

static void vm_poweroff(void) {
  com1_flush();

  /* Attempt ACPI FADT discovery via PVH hvm_start_info->rsdp_paddr */
  if (g_hvm_start_info_paddr >= 4096ULL && g_hvm_start_info_paddr + sizeof(hvm_start_info_t) < 0x00200000ULL) {
    const hvm_start_info_t *hsi = (const hvm_start_info_t *)(uintptr_t)g_hvm_start_info_paddr;
    if (hsi->magic == 0x336ec578u && hsi->rsdp_paddr >= 4096ULL &&
        hsi->rsdp_paddr + sizeof(acpi_rsdp_t) < 0x00200000ULL) {
      const acpi_rsdp_t *rsdp = (const acpi_rsdp_t *)(uintptr_t)hsi->rsdp_paddr;
      if (sig_eq(rsdp->sig, "RSD PTR ", 8)) {
        if (rsdp->revision >= 2u && rsdp->xsdt_addr >= 4096ULL &&
            rsdp->xsdt_addr + sizeof(acpi_sdt_hdr_t) < 0x00200000ULL) {
          const acpi_sdt_hdr_t *xsdt = (const acpi_sdt_hdr_t *)(uintptr_t)rsdp->xsdt_addr;
          if (sig_eq(xsdt->sig, "XSDT", 4) && xsdt->length >= sizeof(acpi_sdt_hdr_t) &&
              rsdp->xsdt_addr + xsdt->length < 0x00200000ULL) {
            size_t cnt = (xsdt->length - sizeof(acpi_sdt_hdr_t)) / 8u;
            const uint8_t *entries = (const uint8_t *)(uintptr_t)(rsdp->xsdt_addr + sizeof(acpi_sdt_hdr_t));
            for (size_t i = 0; i < cnt && i < 32u; i++) {
              uint64_t tbl = 0;
              k_memcpy(&tbl, entries + i * 8u, 8u);
              try_acpi_fadt_poweroff(tbl);
            }
          }
        }
        if (rsdp->rsdt_addr >= 4096u && (uint64_t)rsdp->rsdt_addr + sizeof(acpi_sdt_hdr_t) < 0x00200000ULL) {
          const acpi_sdt_hdr_t *rsdt = (const acpi_sdt_hdr_t *)(uintptr_t)rsdp->rsdt_addr;
          if (sig_eq(rsdt->sig, "RSDT", 4) && rsdt->length >= sizeof(acpi_sdt_hdr_t) &&
              (uint64_t)rsdp->rsdt_addr + rsdt->length < 0x00200000ULL) {
            size_t cnt = (rsdt->length - sizeof(acpi_sdt_hdr_t)) / 4u;
            const uint8_t *entries = (const uint8_t *)(uintptr_t)((uint64_t)rsdp->rsdt_addr + sizeof(acpi_sdt_hdr_t));
            for (size_t i = 0; i < cnt && i < 32u; i++) {
              uint32_t tbl = 0;
              k_memcpy(&tbl, entries + i * 4u, 4u);
              try_acpi_fadt_poweroff((uint64_t)tbl);
            }
          }
        }
      }
    }
  }

  /* Well-known direct hypervisor power-off fallbacks */
  outw(0x0604u, 0x2000u); /* QEMU PIIX4 / Q35 ACPI S5 */
  outb(0x03C0u, 0x34u);   /* Cloud Hypervisor ACPI sleep control S5 */
  outb(0x0600u, 0x34u);   /* Cloud Hypervisor alternate PM sleep control */
  outw(0xB004u, 0x2000u); /* Bochs / legacy QEMU */
  outb(0x0CF9u, 0x06u);   /* PCI reset (clean exit on QEMU -no-reboot) */
  outb(0x0064u, 0xFEu);   /* 8042 reset */

  /* Last resort: triple-fault triggers KVM_EXIT_SHUTDOWN */
  struct __attribute__((packed)) {
    uint16_t limit;
    uint64_t base;
  } null_idtr = {0, 0};
  __asm__ volatile("lidt %0\n\tint3" :: "m"(null_idtr));

  for (;;) {
    __asm__ volatile("cli\n\thlt");
  }
}

/* ---- Minimal 64-bit IDT (Vectors 0..31) ---- */
typedef struct __attribute__((packed)) {
  uint16_t offset_lo;
  uint16_t selector;
  uint8_t  ist;
  uint8_t  type_attr;
  uint16_t offset_mid;
  uint32_t offset_hi;
  uint32_t zero;
} idt_entry_t;

typedef struct __attribute__((packed)) {
  uint16_t limit;
  uint64_t base;
} idtr_t;

static idt_entry_t g_idt[32];

static void idt_init(void) {
  for (int i = 0; i < 32; i++) {
    uint64_t addr = isr_stub_table[i];
    g_idt[i].offset_lo = (uint16_t)(addr & 0xFFFFu);
    g_idt[i].selector = 0x08u; /* 64-bit Ring-0 code segment */
    g_idt[i].ist = 0u;
    g_idt[i].type_attr = 0x8Eu; /* Present, DPL=0, 64-bit Interrupt Gate */
    g_idt[i].offset_mid = (uint16_t)((addr >> 16) & 0xFFFFu);
    g_idt[i].offset_hi = (uint32_t)((addr >> 32) & 0xFFFFFFFFu);
    g_idt[i].zero = 0u;
  }
  idtr_t idtr;
  idtr.limit = (uint16_t)(sizeof(g_idt) - 1u);
  idtr.base = (uint64_t)(uintptr_t)&g_idt[0];
  __asm__ volatile("lidt %0" :: "m"(idtr));
}

void noble_exception_handler(uint64_t vector, uint64_t err_code, uint64_t rip, uint64_t cr2) {
  uint64_t cr0 = read_cr0();
  uint64_t efer = read_efer();
  com1_puts("\n{\"event\":\"HARDWARE_FAULT\",\"vector\":");
  com1_put_u64(vector);
  com1_puts(",\"err_code\":");
  com1_put_u64(err_code);
  com1_puts(",\"cr2\":\"");
  com1_put_hex64(cr2);
  com1_puts("\",\"rip\":\"");
  com1_put_hex64(rip);
  com1_puts("\",\"cr0_wp\":");
  com1_put_u64((cr0 >> 16) & 1ULL);
  com1_puts(",\"efer_nxe\":");
  com1_put_u64((efer >> 11) & 1ULL);
  com1_puts(",\"noble_verified_rx_addr\":\"");
  com1_put_hex64((uint64_t)(uintptr_t)__noble_verified_start);
  com1_puts("\",\"input_guard_hi\":\"");
  com1_put_hex64((uint64_t)(uintptr_t)input_guard_hi);
  com1_puts("\",\"executed_verified_kernels\":");
  com1_put_u64(g_executed_verified_kernels);
  com1_puts("}\n");
  vm_poweroff();
}

/* ---- Strict 4-Level 4 KB Hardware W^X + P=0 Guard Page Tables (0..32 MB) ---- */
#define PTE_P   (1ULL << 0)
#define PTE_RW  (1ULL << 1)
#define PTE_PWT (1ULL << 3)
#define PTE_PCD (1ULL << 4)
#define PTE_PS  (1ULL << 7)
#define PTE_NX  (1ULL << 63)

#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_RESP_SERVER
static uint32_t g_mmio_pt_used = 0u;

static uint64_t *mmio_alloc_pt_page(void) {
  if (g_mmio_pt_used >= NOBLE_MMIO_PT_POOL_COUNT) {
    return (uint64_t *)0;
  }
  uint64_t *pg = &mmio_pt_pool[g_mmio_pt_used++][0];
  for (size_t i = 0u; i < 512u; i++) {
    pg[i] = 0ULL;
  }
  return pg;
}

/* Dynamically identity-maps PCI MMIO BAR ranges (>= 32 MB, < 256 TB) as 2 MB uncacheable
 * Read-Write + Non-Executable (P|RW|PWT|PCD|PS|NX) pages without disturbing the strict
 * 0..32 MB 4 KB hardware W^X + 5x P=0 guard-page tables! Supports BOTH 32-bit QEMU BARs
 * (e.g. 0xFE000000) and 64-bit Cloud Hypervisor BARs above 4 GB! */
static int noble_map_mmio_region(uint64_t phys_addr, size_t len) {
  const uint64_t min_mmio = (uint64_t)NOBLE_WX_PT_COUNT * 512ULL * 4096ULL; /* 32 MB */
  const uint64_t max_phys = (1ULL << 48);
  if (len == 0u) {
    len = 4096u;
  }
  uint64_t end_addr = 0ULL;
  if (__builtin_add_overflow(phys_addr, (uint64_t)len, &end_addr)) {
    return -1;
  }
  if (phys_addr < min_mmio || end_addr > max_phys) {
    return -1;
  }

  uint64_t page = phys_addr & ~0x1FFFFFULL;
  while (page < end_addr) {
    uint64_t pml4_idx = (page >> 39) & 0x1FFULL;
    uint64_t pdpt_idx = (page >> 30) & 0x1FFULL;
    uint64_t pd_idx   = (page >> 21) & 0x1FFULL;

    uint64_t *pdpt = (uint64_t *)0;
    if ((wx_pml4[pml4_idx] & PTE_P) == 0ULL) {
      pdpt = mmio_alloc_pt_page();
      if (pdpt == (uint64_t *)0) {
        return -2;
      }
      wx_pml4[pml4_idx] = ((uint64_t)(uintptr_t)pdpt) | PTE_P | PTE_RW;
    } else {
      pdpt = (uint64_t *)(uintptr_t)(wx_pml4[pml4_idx] & ~0xFFFULL);
    }

    uint64_t *pd = (uint64_t *)0;
    if ((pdpt[pdpt_idx] & PTE_P) == 0ULL) {
      pd = mmio_alloc_pt_page();
      if (pd == (uint64_t *)0) {
        return -2;
      }
      pdpt[pdpt_idx] = ((uint64_t)(uintptr_t)pd) | PTE_P | PTE_RW;
    } else {
      if ((pdpt[pdpt_idx] & PTE_PS) != 0ULL) {
        return -3;
      }
      pd = (uint64_t *)(uintptr_t)(pdpt[pdpt_idx] & ~0xFFFULL);
    }

    /* Never overwrite a 4 KB W^X page-table pointer */
    if ((pd[pd_idx] & PTE_P) != 0ULL && (pd[pd_idx] & PTE_PS) == 0ULL) {
      return -4;
    }

    pd[pd_idx] = page | PTE_P | PTE_RW | PTE_PWT | PTE_PCD | PTE_PS | PTE_NX;
    page += 0x200000ULL;
  }

  write_cr3((uint64_t)(uintptr_t)&wx_pml4[0]);
  return 0;
}

#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_INDEXER
/* Live ablation negative control: always returns 0 offsets -> live RESP MUST fail (0/13)! */
static int64_t stub_resp_index_zero(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets) {
  (void)input; (void)out_offsets; (void)n; (void)max_offsets;
  return 0;
}
#elif !NOBLE_HAS_RESP_INDEX
/* HW-53 backward-compatibility adapter only compiled when --resp-index-pcc is NOT provided. */
static int64_t legacy_k1_compat_lf_indexer(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets) {
  int64_t cnt = 0;
  for (int64_t i = 0; i < n; i++) {
    if (input[i] == (uint8_t)'\n' && cnt < max_offsets) {
      out_offsets[cnt++] = (uint64_t)i;
    }
  }
  return cnt;
}
#endif

#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CKSUM
/* Live L3/L4 ablation negative control: always returns 0xDEAD -> live TCP/IPv4 MUST fail (0/13)! */
static uint64_t stub_rfc1071_cksum_dead(
    const uint8_t *data,
    int64_t n,
    uint64_t init_sum) {
  (void)data; (void)n; (void)init_sum;
  return 0xDEADULL;
}
#endif

#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_VIRTIO_CONSUME
/* Live VirtIO RX ablation negative control: always returns 0 (empty) -> live RX MUST fail (0/13)! */
static int64_t stub_virtio_rx_consume_empty(
    const volatile void *used_ring,
    uint8_t *owner_table,
    uint64_t *state_out,
    int64_t max_pkt_len) {
  (void)used_ring; (void)owner_table; (void)state_out; (void)max_pkt_len;
  return 0;
}
#endif

#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CMD_ROUTER
/* Live RESP command-router ablation negative control: always returns 0 (cmd_tag=0) ->
 * live PING/SET/GET/DEL/INFO/SHUTDOWN MUST fail with -ERR unknown command! */
static int64_t stub_resp_cmd_router_zero(
    const uint8_t *req,
    uint64_t req_len,
    uint8_t *out_meta,
    uint64_t unused) {
  (void)req; (void)req_len; (void)out_meta; (void)unused;
  return 0;
}
#endif

#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_TCP_ARP_TX
/* Live PVH TCP/ARP TX ablation negative control: always returns -1 (fail-closed) ->
 * proves zero C fallback exists when compiled with -DNOBLE_VERIFIED_TCP_ARP_TX! */
static int64_t stub_pvh_tcp_arp_tx_fail(
    uint8_t *pkt,
    uint8_t *io,
    int64_t op,
    int64_t arg) {
  (void)pkt; (void)io; (void)op; (void)arg;
  return -1;
}
#endif
#endif /* NOBLE_UNIKERNEL_MODE == NOBLE_MODE_RESP_SERVER */

static void setup_strict_wx_4kb_pagetables(void) {
  uint64_t text_lo   = (uint64_t)(uintptr_t)__text_start;
  uint64_t text_hi   = (uint64_t)(uintptr_t)__text_end;
  uint64_t ro_lo     = (uint64_t)(uintptr_t)__rodata_start;
  uint64_t ro_hi     = (uint64_t)(uintptr_t)__rodata_end;
  uint64_t rw_lo     = (uint64_t)(uintptr_t)__data_start;
  uint64_t rw_hi     = (uint64_t)(uintptr_t)__bss_end;

  const uint64_t max_mapped = (uint64_t)NOBLE_WX_PT_COUNT * 512ULL * 4096ULL;
  if (rw_hi > max_mapped) {
    com1_puts("\n{\"event\":\"PAGETABLE_RANGE_EXCEEDED\",\"bss_end\":\"");
    com1_put_hex64(rw_hi);
    com1_puts("\",\"max_mapped\":\"");
    com1_put_hex64(max_mapped);
    com1_puts("\"}\n");
    vm_poweroff();
  }

  uint64_t g_sep_lo   = (uint64_t)(uintptr_t)stack_sep_pad;
  uint64_t g_sep_hi   = g_sep_lo + 65536ULL;
  uint64_t g_stack_lo = (uint64_t)(uintptr_t)stack_guard_lo;
  uint64_t g_out_lo   = (uint64_t)(uintptr_t)out_guard_lo;
  uint64_t g_out_hi   = (uint64_t)(uintptr_t)out_guard_hi;
  uint64_t g_in_lo    = (uint64_t)(uintptr_t)input_guard_lo;
  uint64_t g_in_hi    = (uint64_t)(uintptr_t)input_guard_hi;

  for (size_t i = 0; i < 512; i++) {
    wx_pml4[i] = 0ULL;
    wx_pdpt[i] = 0ULL;
    wx_pd[i]   = 0ULL;
  }

  for (size_t tbl = 0; tbl < NOBLE_WX_PT_COUNT; tbl++) {
    for (size_t ent = 0; ent < 512; ent++) {
      uint64_t addr = ((uint64_t)tbl * 512ULL + (uint64_t)ent) * 4096ULL;
      uint64_t pte = 0ULL;

      if (addr == 0ULL) {
        /* NULL guard page: unmapped P=0 */
        pte = 0ULL;
      } else if (addr == g_stack_lo || addr == g_out_lo || addr == g_out_hi ||
                 addr == g_in_lo || addr == g_in_hi ||
                 (addr >= g_sep_lo && addr < g_sep_hi)) {
        /* Explicit hardware P=0 unmapped guard pages + 64 KB stack isolation gap! */
        pte = 0ULL;
      } else if (addr >= text_lo && addr < text_hi) {
        /* .boot + .text + .text.noble_verified: Hardware Read-Only + Executable (P=1, RW=0, NX=0) */
        pte = addr | PTE_P;
      } else if (addr >= ro_lo && addr < ro_hi) {
        /* .note.Xen + .rodata: Hardware Read-Only + Non-Executable (P=1, RW=0, NX=1) */
        pte = addr | PTE_P | PTE_NX;
      } else if (addr >= rw_lo && addr < rw_hi) {
        /* .data + .bss + stack + arenas: Hardware Read-Write + Non-Executable (P=1, RW=1, NX=1) */
        pte = addr | PTE_P | PTE_RW | PTE_NX;
      } else if (addr < text_lo) {
        /* Low memory (hvm_start_info, ACPI RSDP/XSDT/FADT): Read-Only + Non-Executable */
        pte = addr | PTE_P | PTE_NX;
      } else {
        /* Above unikernel arena: unmapped P=0 */
        pte = 0ULL;
      }
      wx_pts[tbl][ent] = pte;
    }
    wx_pd[tbl] = ((uint64_t)(uintptr_t)&wx_pts[tbl][0]) | PTE_P | PTE_RW;
  }

  wx_pdpt[0] = ((uint64_t)(uintptr_t)&wx_pd[0]) | PTE_P | PTE_RW;
  wx_pml4[0] = ((uint64_t)(uintptr_t)&wx_pdpt[0]) | PTE_P | PTE_RW;

  /* Switch CR3 atomically to strict 4 KB W^X page tables (flushes entire TLB!) */
  write_cr3((uint64_t)(uintptr_t)&wx_pml4[0]);
}

/* ---- Standalone No-Libc BLAKE3 ("noble-pcc-text/v1\0" || rx_bytes) ---- */
static const uint32_t B3_IV[8] = {
  0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_MSG_PERM[16] = {
  2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

#define B3_CHUNK_START 1u
#define B3_CHUNK_END   2u
#define B3_PARENT      4u
#define B3_ROOT        8u

static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32u - n));
}

static inline uint32_t b3_load_le32(const uint8_t *p) {
  return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void b3_store_le32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);
  p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu);
  p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

NOBLE_COLD_NOINLINE static void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
  s[a] = s[a] + s[b] + mx;
  s[d] = b3_rotr32(s[d] ^ s[a], 16u);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr32(s[b] ^ s[c], 12u);
  s[a] = s[a] + s[b] + my;
  s[d] = b3_rotr32(s[d] ^ s[a], 8u);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr32(s[b] ^ s[c], 7u);
}

NOBLE_COLD_NOINLINE static void b3_compress(const uint32_t cv[8], const uint32_t block_words[16],
                        uint64_t counter, uint32_t block_len, uint32_t flags, uint32_t out[16]) {
  uint32_t s[16];
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  s[8]  = B3_IV[0]; s[9]  = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
  s[12] = (uint32_t)(counter & 0xFFFFFFFFu);
  s[13] = (uint32_t)(counter >> 32);
  s[14] = block_len;
  s[15] = flags;
  uint32_t m[16];
  for (int i = 0; i < 16; i++) m[i] = block_words[i];
  for (int r = 0; r < 7; r++) {
    b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
    b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
    b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
    b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
    b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
    b3_g(s, 1, 6, 11, 12, m[10], m[11]);
    b3_g(s, 2, 7,  8, 13, m[12], m[13]);
    b3_g(s, 3, 4,  9, 14, m[14], m[15]);
    if (r < 6) {
      uint32_t perm[16];
      for (int i = 0; i < 16; i++) perm[i] = m[B3_MSG_PERM[i]];
      k_memcpy(m, perm, sizeof(m));
    }
  }
  for (int i = 0; i < 8; i++) {
    out[i] = s[i] ^ s[i + 8];
    out[i + 8] = s[i + 8] ^ cv[i];
  }
}

NOBLE_COLD_NOINLINE static void b3_chunk_cv(const uint8_t *chunk, size_t len, uint64_t chunk_counter,
                        int is_root, uint32_t out_cv[8]) {
  uint32_t cv[8];
  k_memcpy(cv, B3_IV, sizeof(cv));
  uint32_t out16[16];
  if (len == 0) {
    uint32_t words[16];
    k_memset(words, 0, sizeof(words));
    uint32_t flags = B3_CHUNK_START | B3_CHUNK_END | (is_root ? B3_ROOT : 0u);
    b3_compress(cv, words, chunk_counter, 0u, flags, out16);
    k_memcpy(out_cv, out16, 32u);
    return;
  }
  size_t off = 0;
  while (off < len) {
    size_t blen = len - off;
    if (blen > 64u) blen = 64u;
    uint8_t blk[64];
    k_memset(blk, 0, 64u);
    k_memcpy(blk, chunk + off, blen);
    uint32_t words[16];
    for (int i = 0; i < 16; i++) words[i] = b3_load_le32(blk + 4 * i);
    uint32_t flags = 0u;
    if (off == 0) flags |= B3_CHUNK_START;
    if (off + blen == len) {
      flags |= B3_CHUNK_END;
      if (is_root) flags |= B3_ROOT;
    }
    b3_compress(cv, words, chunk_counter, (uint32_t)blen, flags, out16);
    k_memcpy(cv, out16, 32u);
    off += blen;
  }
  k_memcpy(out_cv, cv, 32u);
}

static void noble_blake3_hash(const uint8_t *data, size_t len, uint8_t out32[32]) {
  if (len <= 1024u) {
    uint32_t cv[8];
    b3_chunk_cv(data, len, 0ULL, 1, cv);
    for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, cv[i]);
    return;
  }
  uint32_t stack[16][8];
  size_t sp = 0;
  size_t pos = 0;
  uint64_t chunk_idx = 0;
  while (pos < len) {
    size_t clen = len - pos;
    if (clen > 1024u) clen = 1024u;
    uint32_t cv[8];
    b3_chunk_cv(data + pos, clen, chunk_idx, 0, cv);
    pos += clen;
    chunk_idx++;
    uint64_t total_chunks = chunk_idx;
    if (pos < len) {
      while ((total_chunks & 1ULL) == 0ULL) {
        uint32_t parent_words[16];
        k_memcpy(parent_words, stack[sp - 1], 32u);
        k_memcpy(parent_words + 8, cv, 32u);
        sp--;
        uint32_t out16[16];
        b3_compress(B3_IV, parent_words, 0ULL, 64u, B3_PARENT, out16);
        k_memcpy(cv, out16, 32u);
        total_chunks >>= 1;
      }
      k_memcpy(stack[sp++], cv, 32u);
    } else {
      while (sp > 1u) {
        uint32_t parent_words[16];
        k_memcpy(parent_words, stack[sp - 1], 32u);
        k_memcpy(parent_words + 8, cv, 32u);
        sp--;
        uint32_t out16[16];
        b3_compress(B3_IV, parent_words, 0ULL, 64u, B3_PARENT, out16);
        k_memcpy(cv, out16, 32u);
      }
      uint32_t root_words[16];
      k_memcpy(root_words, stack[0], 32u);
      k_memcpy(root_words + 8, cv, 32u);
      uint32_t out16[16];
      b3_compress(B3_IV, root_words, 0ULL, 64u, B3_PARENT | B3_ROOT, out16);
      for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, out16[i]);
      return;
    }
  }
}

NOBLE_COLD_NOINLINE static void noble_pcc_text_blake3(const uint8_t *rx_bytes, size_t len, uint8_t out32[32]) {
  static const char PCC_DOM[] = "noble-pcc-text/v1";
  const size_t dom_len = sizeof(PCC_DOM); /* includes trailing '\0' */
  static uint8_t dom_buf[4096u + sizeof(PCC_DOM)];
  if (len > 4096u) {
    k_memset(out32, 0u, 32u);
    return;
  }
  k_memcpy(dom_buf, PCC_DOM, dom_len);
  k_memcpy(dom_buf + dom_len, rx_bytes, len);
  noble_blake3_hash(dom_buf, dom_len + len, out32);
}

static int b3_ct_equal(const uint8_t a[32], const uint8_t b[32]) {
  uint8_t diff = 0u;
  for (int i = 0; i < 32; i++) diff |= (uint8_t)(a[i] ^ b[i]);
  return diff == 0u;
}

#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_SELFTEST
/* ---- Deterministic Workload Fillers (Exact Match with milestone-51 JS Oracle) ---- */
static void fill_resp_buf(uint8_t *dst, size_t n) {
  static const char *const pats[6] = {
    "$5\r\nhello\r\n",
    "+OK\r\n",
    ":42\r\n",
    "-ERR bad\r\n",
    "$11\r\nworld_value\r\n",
    "*3\r\n$3\r\nSET\r\n$3\r\nkey\r\n$5\r\nvalue\r\n"
  };
  static const size_t lens[6] = {11u, 5u, 5u, 10u, 18u, 33u};
  size_t pos = 0;
  uint32_t rng = 0x12345678u;
  while (pos < n) {
    rng = rng * 1664525u + 1013904223u;
    size_t idx = (rng >> 24) % 6u;
    size_t take = lens[idx];
    if (pos + take > n) take = n - pos;
    k_memcpy(dst + pos, pats[idx], take);
    pos += take;
  }
}

static void fill_utf8_buf(uint8_t *dst, size_t n) {
  static const uint8_t p0[11] = {0x24, 0x41, 0x5a, 0x7e, 0xc2, 0xa9, 0xf0, 0x9f, 0x98, 0x80, 0xff};
  static const uint8_t p1[11] = {0x00, 0x40, 0x5b, 0x7f, 0x80, 0xc3, 0xa9, 0xf1, 0x80, 0xfe, 0x61};
  static const uint8_t p2[14] = {'A','Z','~','h','e','l','l','o','$','w','o','r','l','d'};
  static const uint8_t p3[12] = {0xc2, 0xb5, 0xf0, 0x90, 0x80, 0x80, 0xff, 0xfe, 0x7e, 0x41, 0x5a, 0x20};
  static const uint8_t p4[12] = {0x10, 0x20, 0x30, 0x42, 0x59, 0x7d, 0x90, 0xa0, 0xb0, 0xd0, 0xe0, 0xef};
  static const uint8_t p5[12] = {0x24, 0x39, 0x41, 0x62, 0x5a, 0x7e, 0xc2, 0x80, 0xf0, 0x9f, 0xff, 0x0a};
  const uint8_t *pats[6] = {p0, p1, p2, p3, p4, p5};
  static const size_t lens[6] = {11u, 11u, 14u, 12u, 12u, 12u};
  size_t pos = 0;
  uint32_t rng = 0x87654321u;
  while (pos < n) {
    rng = rng * 1664525u + 1013904223u;
    size_t idx = (rng >> 24) % 6u;
    size_t take = lens[idx];
    if (pos + take > n) take = n - pos;
    k_memcpy(dst + pos, pats[idx], take);
    pos += take;
  }
}

/* ---- 5 Noble Ring-0 Call Preconditions ---- */
typedef int64_t (*noble_mem_fn_t)(const uint8_t *, int64_t *, int64_t);

static inline int ranges_overlap(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
  if (a_lo == a_hi || b_lo == b_hi) return 0;
  return a_lo < b_hi && b_lo < a_hi;
}

__attribute__((noinline))
static int noble_ring0_checked_call(
    const uint8_t *rx_fn_ptr,
    uint64_t max_admissible_len,
    const uint8_t *in_ptr,
    int64_t *out_ptr,
    uint64_t out_bytes,
    uint64_t n,
    int64_t *ret_out) {
  /* Precondition 1: n < 2^62 (exact Lean proof admissibility scope) */
  if (n > max_admissible_len) return 0;
  /* Precondition 5: out_bytes >= 8 */
  if (out_bytes < 8ULL) return 0;

  uint64_t live_rsp = 0;
  __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
  const uint64_t STACK_GUARD = 65536ULL;
  if (live_rsp < STACK_GUARD || live_rsp > UINT64_MAX - STACK_GUARD) return 0;
  uint64_t stack_lo = live_rsp - STACK_GUARD;
  uint64_t stack_hi = live_rsp + STACK_GUARD;

  /* Precondition 2: noWrap on both buffers */
  uint64_t in_lo = (uint64_t)(uintptr_t)in_ptr;
  uint64_t out_lo = (uint64_t)(uintptr_t)out_ptr;
  uint64_t in_hi = 0, out_hi = 0;
  if (__builtin_add_overflow(in_lo, n, &in_hi) ||
      __builtin_add_overflow(out_lo, out_bytes, &out_hi)) {
    return 0;
  }
  /* Precondition 3: disjoint(in, out) */
  if (ranges_overlap(in_lo, in_hi, out_lo, out_hi)) return 0;
  /* Precondition 4: disjoint(live %rsp +/- 64 KB, in/out) */
  if (ranges_overlap(stack_lo, stack_hi, in_lo, in_hi) ||
      ranges_overlap(stack_lo, stack_hi, out_lo, out_hi)) {
    return 0;
  }

  noble_mem_fn_t fn = (noble_mem_fn_t)(uintptr_t)rx_fn_ptr;
  int64_t ret = fn(in_ptr, out_ptr, (int64_t)n);
  g_executed_verified_kernels++;
  *ret_out = ret;
  return 1;
}
#endif /* NOBLE_UNIKERNEL_MODE == NOBLE_MODE_SELFTEST */

/* ---- Main Ring-0 Bare-Metal Entry ---- */
void noble_unikernel_main(uint64_t hvm_start_info_paddr) {
  uint64_t boot_tsc_start = read_rdtsc_serialized();
  g_hvm_start_info_paddr = hvm_start_info_paddr;

  com1_init();
  idt_init();

  /* 1. Switch to strict 4 KB hardware W^X + 5x P=0 unmapped guard-page tables */
  setup_strict_wx_4kb_pagetables();

  /* 2. Enable Hardware SSE / AVX / AVX-512BW via CR0, CR4, CPUID, XSETBV(0, 0xE7) */
  uint64_t cr0 = read_cr0();
  cr0 &= ~((1ULL << 2) | (1ULL << 3)); /* Clear EM, TS */
  cr0 |= (1ULL << 1) | (1ULL << 16) | (1ULL << 31); /* Ensure MP=1, WP=1, PG=1 */
  write_cr0(cr0);

  uint64_t cr4 = read_cr4();
  cr4 |= (1ULL << 9) | (1ULL << 10) | (1ULL << 18); /* OSFXSR | OSXMMEXCPT | OSXSAVE */
  write_cr4(cr4);

  uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
  cpuid_leaf(0u, 0u, &eax, &ebx, &ecx, &edx);
  uint32_t max_leaf = eax;

  int has_popcnt = 0, has_osxsave = 0, has_avx = 0;
  int has_bmi1 = 0, has_bmi2 = 0;
  int has_avx2 = 0, has_avx512f = 0, has_avx512bw = 0;
  uint64_t xcr0 = 0;

  if (max_leaf >= 1u) {
    cpuid_leaf(1u, 0u, &eax, &ebx, &ecx, &edx);
    has_popcnt  = (ecx & (1u << 23)) != 0u;
    has_osxsave = (ecx & (1u << 27)) != 0u;
    has_avx     = (ecx & (1u << 28)) != 0u;
  }
  if (max_leaf >= 7u) {
    cpuid_leaf(7u, 0u, &eax, &ebx, &ecx, &edx);
    has_bmi1     = (ebx & (1u << 3)) != 0u;
    has_avx2     = (ebx & (1u << 5)) != 0u;
    has_bmi2     = (ebx & (1u << 8)) != 0u;
    has_avx512f  = (ebx & (1u << 16)) != 0u;
    has_avx512bw = (ebx & (1u << 30)) != 0u;
  }
  if (has_osxsave && max_leaf >= 0xDu) {
    cpuid_leaf(0xDu, 0u, &eax, &ebx, &ecx, &edx);
    if ((eax & 0xE7u) == 0xE7u) {
      xsetbv0(0xE7ULL);
      xcr0 = xgetbv0();
    }
  }

  uint64_t final_cr0 = read_cr0();
  uint64_t final_efer = read_efer();

  /* 3. Diagnostic hardware-fault negative controls (proved live in Ring 0!) */
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_WX_WRITE_FAULT
  {
    /* Live Ring-0 write into hardware-RX .text.noble_verified (P=1, RW=0, CR0.WP=1 -> #PF!) */
    volatile uint8_t *rx_target = (volatile uint8_t *)__noble_verified_start;
    *rx_target = 0x90u;
    com1_puts("{\"event\":\"ERROR_NO_WX_FAULT\",\"executed_verified_kernels\":0}\n");
    vm_poweroff();
  }
#elif NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_GUARD_READ_FAULT
  {
    /* Live Ring-0 read from unmapped P=0 input_guard_hi -> #PF! */
    volatile const uint8_t *guard_target = (volatile const uint8_t *)input_guard_hi;
    volatile uint8_t leaked = *guard_target;
    (void)leaked;
    com1_puts("{\"event\":\"ERROR_NO_GUARD_FAULT\",\"executed_verified_kernels\":0}\n");
    vm_poweroff();
  }
#elif NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_WX_WRITE_FAULT_PAGE1
  {
    /* Live Ring-0 write into Page 1 of hardware-RX .text.noble_verified (P=1, RW=0, CR0.WP=1 -> #PF!) */
#if NOBLE_HAS_7KERNELS
    volatile uint8_t *rx_page1_target = (volatile uint8_t *)noble_resp_cmd_router_verified_rx;
#else
    volatile uint8_t *rx_page1_target = (volatile uint8_t *)__noble_verified_start + 4096u;
#endif
    *rx_page1_target = 0x90u;
    com1_puts("{\"event\":\"ERROR_NO_WX_PAGE1_FAULT\",\"executed_verified_kernels\":0}\n");
    vm_poweroff();
  }
#endif

  /* 4. Mandatory In-Guest BLAKE3 Verification of Hardware-RX .text.noble_verified Page(s) */
#if defined(NOBLE_OS_MODE) && defined(NOBLE_HAS_18KERNELS)
  typedef struct {
    const uint8_t *rx_ptr;
    size_t len;
    const uint8_t *expected_b3;
    const char *match_field;
  } rx_slot_desc_t;
  const rx_slot_desc_t rx_slots[18] = {
    { noble_resp_index_verified_rx,                                      NOBLE_RESP_INDEX_TEXT_LEN,          NOBLE_RESP_INDEX_EXPECTED_BLAKE3,          "resp_index_hash_match"          },
    { noble_fnv1a_verified_rx,                                           NOBLE_FNV1A_TEXT_LEN,               NOBLE_FNV1A_EXPECTED_BLAKE3,               "fnv1a_hash_match"               },
    { noble_bytes_eq_verified_rx,                                        NOBLE_BYTES_EQ_TEXT_LEN,            NOBLE_BYTES_EQ_EXPECTED_BLAKE3,            "bytes_eq_hash_match"            },
    { noble_cksum_verified_rx,                                           NOBLE_CKSUM_TEXT_LEN,               NOBLE_CKSUM_EXPECTED_BLAKE3,               "cksum_hash_match"               },
    { noble_virtio_consume_verified_rx,                                  NOBLE_VIRTIO_CONSUME_TEXT_LEN,      NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3,      "virtio_consume_hash_match"      },
    { noble_virtio_recycle_verified_rx,                                  NOBLE_VIRTIO_RECYCLE_TEXT_LEN,      NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3,      "virtio_recycle_hash_match"      },
    { noble_virtio_tx_reclaim_verified_rx,                               NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN,   NOBLE_VIRTIO_TX_RECLAIM_EXPECTED_BLAKE3,   "virtio_tx_reclaim_hash_match"   },
    { noble_virtio_tx_submit_verified_rx,                                NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN,    NOBLE_VIRTIO_TX_SUBMIT_EXPECTED_BLAKE3,    "virtio_tx_submit_hash_match"    },
    { noble_resp_cmd_router_verified_rx,                                 NOBLE_RESP_CMD_ROUTER_TEXT_LEN,     NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3,     "resp_cmd_router_hash_match"     },
    { (const uint8_t *)(uintptr_t)noble_os_cap_arena_verified_rx,        NOBLE_OS_CAP_ARENA_TEXT_LEN,        NOBLE_OS_CAP_ARENA_EXPECTED_BLAKE3,        "os_cap_arena_hash_match"        },
    { (const uint8_t *)(uintptr_t)noble_os_linear_ring_verified_rx,      NOBLE_OS_LINEAR_RING_TEXT_LEN,      NOBLE_OS_LINEAR_RING_EXPECTED_BLAKE3,      "os_linear_ring_hash_match"      },
    { (const uint8_t *)(uintptr_t)noble_os_cafs_engine_verified_rx,      NOBLE_OS_CAFS_ENGINE_TEXT_LEN,      NOBLE_OS_CAFS_ENGINE_EXPECTED_BLAKE3,      "os_cafs_engine_hash_match"      },
    { (const uint8_t *)(uintptr_t)noble_os_sip_exec_verified_rx,         NOBLE_OS_SIP_EXEC_TEXT_LEN,         NOBLE_OS_SIP_EXEC_EXPECTED_BLAKE3,         "os_sip_exec_hash_match"         },
    { (const uint8_t *)(uintptr_t)noble_os_mesh_proto_verified_rx,       NOBLE_OS_MESH_PROTO_TEXT_LEN,       NOBLE_OS_MESH_PROTO_EXPECTED_BLAKE3,       "os_mesh_proto_hash_match"       },
    { (const uint8_t *)(uintptr_t)noble_os_net_frame_verified_rx,        NOBLE_OS_NET_FRAME_TEXT_LEN,        NOBLE_OS_NET_FRAME_EXPECTED_BLAKE3,        "os_net_frame_hash_match"        },
    { (const uint8_t *)(uintptr_t)noble_os_kv_engine_verified_rx,        NOBLE_OS_KV_ENGINE_TEXT_LEN,        NOBLE_OS_KV_ENGINE_EXPECTED_BLAKE3,        "os_kv_engine_hash_match"        },
    { (const uint8_t *)(uintptr_t)noble_os_virtio_blk_ring_verified_rx,  NOBLE_OS_VIRTIO_BLK_RING_TEXT_LEN,  NOBLE_OS_VIRTIO_BLK_RING_EXPECTED_BLAKE3,  "os_virtio_blk_ring_hash_match"  },
    { (const uint8_t *)(uintptr_t)noble_os_shell_parse_verified_rx,      NOBLE_OS_SHELL_PARSE_TEXT_LEN,      NOBLE_OS_SHELL_PARSE_EXPECTED_BLAKE3,      "os_shell_parse_hash_match"      },
  };
  uint8_t actual_rx_b3[18][32];
  int rx_b3_ok[18];
  int all_18_ok = 1;
  for (size_t si = 0u; si < 18u; si++) {
    noble_pcc_text_blake3(rx_slots[si].rx_ptr, rx_slots[si].len, actual_rx_b3[si]);
    rx_b3_ok[si] = b3_ct_equal(actual_rx_b3[si], rx_slots[si].expected_b3);
    if (!rx_b3_ok[si]) all_18_ok = 0;
  }
  if (!all_18_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\"");
    for (size_t si = 0u; si < 18u; si++) {
      com1_puts(",\"");
      com1_puts(rx_slots[si].match_field);
      com1_puts("\":");
      com1_puts(rx_b3_ok[si] ? "true" : "false");
    }
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_10KERNELS
  typedef struct {
    const uint8_t *rx_ptr;
    size_t len;
    const uint8_t *expected_b3;
    const char *match_field;
  } rx_slot_desc_t;
  const rx_slot_desc_t rx_slots[10] = {
    { noble_resp_index_verified_rx,       NOBLE_RESP_INDEX_TEXT_LEN,       NOBLE_RESP_INDEX_EXPECTED_BLAKE3,       "resp_index_hash_match"       },
    { noble_fnv1a_verified_rx,            NOBLE_FNV1A_TEXT_LEN,            NOBLE_FNV1A_EXPECTED_BLAKE3,            "fnv1a_hash_match"            },
    { noble_bytes_eq_verified_rx,         NOBLE_BYTES_EQ_TEXT_LEN,         NOBLE_BYTES_EQ_EXPECTED_BLAKE3,         "bytes_eq_hash_match"         },
    { noble_cksum_verified_rx,            NOBLE_CKSUM_TEXT_LEN,            NOBLE_CKSUM_EXPECTED_BLAKE3,            "cksum_hash_match"            },
    { noble_virtio_consume_verified_rx,   NOBLE_VIRTIO_CONSUME_TEXT_LEN,   NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3,   "virtio_consume_hash_match"   },
    { noble_virtio_recycle_verified_rx,   NOBLE_VIRTIO_RECYCLE_TEXT_LEN,   NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3,   "virtio_recycle_hash_match"   },
    { noble_virtio_tx_reclaim_verified_rx, NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN, NOBLE_VIRTIO_TX_RECLAIM_EXPECTED_BLAKE3, "virtio_tx_reclaim_hash_match" },
    { noble_virtio_tx_submit_verified_rx, NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN, NOBLE_VIRTIO_TX_SUBMIT_EXPECTED_BLAKE3, "virtio_tx_submit_hash_match" },
    { noble_resp_cmd_router_verified_rx,  NOBLE_RESP_CMD_ROUTER_TEXT_LEN,  NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3,  "resp_cmd_router_hash_match"  },
    { noble_pvh_tcp_arp_tx_verified_rx,   NOBLE_PVH_TCP_ARP_TX_TEXT_LEN,   NOBLE_PVH_TCP_ARP_TX_EXPECTED_BLAKE3,   "pvh_tcp_arp_tx_hash_match"   },
  };
  uint8_t actual_rx_b3[10][32];
  int rx_b3_ok[10];
  int all_10_ok = 1;
  for (size_t si = 0u; si < 10u; si++) {
    noble_pcc_text_blake3(rx_slots[si].rx_ptr, rx_slots[si].len, actual_rx_b3[si]);
    rx_b3_ok[si] = b3_ct_equal(actual_rx_b3[si], rx_slots[si].expected_b3);
    if (!rx_b3_ok[si]) all_10_ok = 0;
  }
  if (!all_10_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\"");
    for (size_t si = 0u; si < 10u; si++) {
      com1_puts(",\"");
      com1_puts(rx_slots[si].match_field);
      com1_puts("\":");
      com1_puts(rx_b3_ok[si] ? "true" : "false");
    }
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_9KERNELS
  typedef struct {
    const uint8_t *rx_ptr;
    size_t len;
    const uint8_t *expected_b3;
    const char *match_field;
  } rx_slot_desc_t;
  const rx_slot_desc_t rx_slots[9] = {
    { noble_resp_index_verified_rx,       NOBLE_RESP_INDEX_TEXT_LEN,       NOBLE_RESP_INDEX_EXPECTED_BLAKE3,       "resp_index_hash_match"       },
    { noble_fnv1a_verified_rx,            NOBLE_FNV1A_TEXT_LEN,            NOBLE_FNV1A_EXPECTED_BLAKE3,            "fnv1a_hash_match"            },
    { noble_bytes_eq_verified_rx,         NOBLE_BYTES_EQ_TEXT_LEN,         NOBLE_BYTES_EQ_EXPECTED_BLAKE3,         "bytes_eq_hash_match"         },
    { noble_cksum_verified_rx,            NOBLE_CKSUM_TEXT_LEN,            NOBLE_CKSUM_EXPECTED_BLAKE3,            "cksum_hash_match"            },
    { noble_virtio_consume_verified_rx,   NOBLE_VIRTIO_CONSUME_TEXT_LEN,   NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3,   "virtio_consume_hash_match"   },
    { noble_virtio_recycle_verified_rx,   NOBLE_VIRTIO_RECYCLE_TEXT_LEN,   NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3,   "virtio_recycle_hash_match"   },
    { noble_virtio_tx_reclaim_verified_rx, NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN, NOBLE_VIRTIO_TX_RECLAIM_EXPECTED_BLAKE3, "virtio_tx_reclaim_hash_match" },
    { noble_virtio_tx_submit_verified_rx, NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN, NOBLE_VIRTIO_TX_SUBMIT_EXPECTED_BLAKE3, "virtio_tx_submit_hash_match" },
    { noble_resp_cmd_router_verified_rx,  NOBLE_RESP_CMD_ROUTER_TEXT_LEN,  NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3,  "resp_cmd_router_hash_match"  },
  };
  uint8_t actual_rx_b3[9][32];
  int rx_b3_ok[9];
  int all_9_ok = 1;
  for (size_t si = 0u; si < 9u; si++) {
    noble_pcc_text_blake3(rx_slots[si].rx_ptr, rx_slots[si].len, actual_rx_b3[si]);
    rx_b3_ok[si] = b3_ct_equal(actual_rx_b3[si], rx_slots[si].expected_b3);
    if (!rx_b3_ok[si]) all_9_ok = 0;
  }
  if (!all_9_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\"");
    for (size_t si = 0u; si < 9u; si++) {
      com1_puts(",\"");
      com1_puts(rx_slots[si].match_field);
      com1_puts("\":");
      com1_puts(rx_b3_ok[si] ? "true" : "false");
    }
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_7KERNELS
  typedef struct {
    const uint8_t *rx_ptr;
    size_t len;
    const uint8_t *expected_b3;
    const char *match_field;
  } rx_slot_desc_t;
  const rx_slot_desc_t rx_slots[7] = {
    { noble_resp_index_verified_rx,      NOBLE_RESP_INDEX_TEXT_LEN,      NOBLE_RESP_INDEX_EXPECTED_BLAKE3,      "resp_index_hash_match"      },
    { noble_fnv1a_verified_rx,           NOBLE_FNV1A_TEXT_LEN,           NOBLE_FNV1A_EXPECTED_BLAKE3,           "fnv1a_hash_match"           },
    { noble_bytes_eq_verified_rx,        NOBLE_BYTES_EQ_TEXT_LEN,        NOBLE_BYTES_EQ_EXPECTED_BLAKE3,        "bytes_eq_hash_match"        },
    { noble_cksum_verified_rx,           NOBLE_CKSUM_TEXT_LEN,           NOBLE_CKSUM_EXPECTED_BLAKE3,           "cksum_hash_match"           },
    { noble_virtio_consume_verified_rx,  NOBLE_VIRTIO_CONSUME_TEXT_LEN,  NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3,  "virtio_consume_hash_match"  },
    { noble_virtio_recycle_verified_rx,  NOBLE_VIRTIO_RECYCLE_TEXT_LEN,  NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3,  "virtio_recycle_hash_match"  },
    { noble_resp_cmd_router_verified_rx, NOBLE_RESP_CMD_ROUTER_TEXT_LEN, NOBLE_RESP_CMD_ROUTER_EXPECTED_BLAKE3, "resp_cmd_router_hash_match" },
  };
  uint8_t actual_rx_b3[7][32];
  int rx_b3_ok[7];
  int all_7_ok = 1;
  for (size_t si = 0u; si < 7u; si++) {
    noble_pcc_text_blake3(rx_slots[si].rx_ptr, rx_slots[si].len, actual_rx_b3[si]);
    rx_b3_ok[si] = b3_ct_equal(actual_rx_b3[si], rx_slots[si].expected_b3);
    if (!rx_b3_ok[si]) all_7_ok = 0;
  }
  if (!all_7_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\"");
    for (size_t si = 0u; si < 7u; si++) {
      com1_puts(",\"");
      com1_puts(rx_slots[si].match_field);
      com1_puts("\":");
      com1_puts(rx_b3_ok[si] ? "true" : "false");
    }
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_6KERNELS
  typedef struct {
    const uint8_t *rx_ptr;
    size_t len;
    const uint8_t *expected_b3;
    const char *match_field;
  } rx_slot_desc_t;
  const rx_slot_desc_t rx_slots[6] = {
    { noble_resp_index_verified_rx,     NOBLE_RESP_INDEX_TEXT_LEN,     NOBLE_RESP_INDEX_EXPECTED_BLAKE3,     "resp_index_hash_match"     },
    { noble_fnv1a_verified_rx,          NOBLE_FNV1A_TEXT_LEN,          NOBLE_FNV1A_EXPECTED_BLAKE3,          "fnv1a_hash_match"          },
    { noble_bytes_eq_verified_rx,       NOBLE_BYTES_EQ_TEXT_LEN,       NOBLE_BYTES_EQ_EXPECTED_BLAKE3,       "bytes_eq_hash_match"       },
    { noble_cksum_verified_rx,          NOBLE_CKSUM_TEXT_LEN,          NOBLE_CKSUM_EXPECTED_BLAKE3,          "cksum_hash_match"          },
    { noble_virtio_consume_verified_rx, NOBLE_VIRTIO_CONSUME_TEXT_LEN, NOBLE_VIRTIO_CONSUME_EXPECTED_BLAKE3, "virtio_consume_hash_match" },
    { noble_virtio_recycle_verified_rx, NOBLE_VIRTIO_RECYCLE_TEXT_LEN, NOBLE_VIRTIO_RECYCLE_EXPECTED_BLAKE3, "virtio_recycle_hash_match" },
  };
  uint8_t actual_rx_b3[6][32];
  int rx_b3_ok[6];
  int all_6_ok = 1;
  for (size_t si = 0u; si < 6u; si++) {
    noble_pcc_text_blake3(rx_slots[si].rx_ptr, rx_slots[si].len, actual_rx_b3[si]);
    rx_b3_ok[si] = b3_ct_equal(actual_rx_b3[si], rx_slots[si].expected_b3);
    if (!rx_b3_ok[si]) all_6_ok = 0;
  }
  if (!all_6_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\"");
    for (size_t si = 0u; si < 6u; si++) {
      com1_puts(",\"");
      com1_puts(rx_slots[si].match_field);
      com1_puts("\":");
      com1_puts(rx_b3_ok[si] ? "true" : "false");
    }
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_4KERNELS
  uint8_t actual_ri_b3[32];
  uint8_t actual_fnv_b3[32];
  uint8_t actual_eq_b3[32];
  uint8_t actual_ck_b3[32];
  noble_pcc_text_blake3(noble_resp_index_verified_rx, NOBLE_RESP_INDEX_TEXT_LEN, actual_ri_b3);
  noble_pcc_text_blake3(noble_fnv1a_verified_rx, NOBLE_FNV1A_TEXT_LEN, actual_fnv_b3);
  noble_pcc_text_blake3(noble_bytes_eq_verified_rx, NOBLE_BYTES_EQ_TEXT_LEN, actual_eq_b3);
  noble_pcc_text_blake3(noble_cksum_verified_rx, NOBLE_CKSUM_TEXT_LEN, actual_ck_b3);
  int ri_b3_ok  = b3_ct_equal(actual_ri_b3, NOBLE_RESP_INDEX_EXPECTED_BLAKE3);
  int fnv_b3_ok = b3_ct_equal(actual_fnv_b3, NOBLE_FNV1A_EXPECTED_BLAKE3);
  int eq_b3_ok  = b3_ct_equal(actual_eq_b3, NOBLE_BYTES_EQ_EXPECTED_BLAKE3);
  int ck_b3_ok  = b3_ct_equal(actual_ck_b3, NOBLE_CKSUM_EXPECTED_BLAKE3);

  if (!ri_b3_ok || !fnv_b3_ok || !eq_b3_ok || !ck_b3_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\",\"resp_index_hash_match\":");
    com1_puts(ri_b3_ok ? "true" : "false");
    com1_puts(",\"fnv1a_hash_match\":");
    com1_puts(fnv_b3_ok ? "true" : "false");
    com1_puts(",\"bytes_eq_hash_match\":");
    com1_puts(eq_b3_ok ? "true" : "false");
    com1_puts(",\"cksum_hash_match\":");
    com1_puts(ck_b3_ok ? "true" : "false");
    com1_puts(",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#elif NOBLE_HAS_RESP_INDEX
  uint8_t actual_k1_b3[32];
  noble_pcc_text_blake3(noble_k1_verified_rx, NOBLE_K1_TEXT_LEN, actual_k1_b3);
  int k1_b3_ok = b3_ct_equal(actual_k1_b3, NOBLE_K1_EXPECTED_BLAKE3);

  uint8_t actual_ri_b3[32];
  noble_pcc_text_blake3(noble_resp_index_verified_rx, NOBLE_RESP_INDEX_TEXT_LEN, actual_ri_b3);
  int ri_b3_ok = b3_ct_equal(actual_ri_b3, NOBLE_RESP_INDEX_EXPECTED_BLAKE3);

  if (!ri_b3_ok || !k1_b3_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\",\"resp_index_hash_match\":");
    com1_puts(ri_b3_ok ? "true" : "false");
    com1_puts(",\"k1_hash_match\":");
    com1_puts(k1_b3_ok ? "true" : "false");
    com1_puts(",\"actual_resp_index_blake3\":\"");
    com1_put_hex_bytes(actual_ri_b3, 32u);
    com1_puts("\",\"expected_resp_index_blake3\":\"");
    com1_put_hex_bytes(NOBLE_RESP_INDEX_EXPECTED_BLAKE3, 32u);
    com1_puts("\",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#else
  uint8_t actual_k1_b3[32];
  noble_pcc_text_blake3(noble_k1_verified_rx, NOBLE_K1_TEXT_LEN, actual_k1_b3);
  int k1_b3_ok = b3_ct_equal(actual_k1_b3, NOBLE_K1_EXPECTED_BLAKE3);

  uint8_t actual_k5_b3[32];
  noble_pcc_text_blake3(noble_k5_verified_rx, NOBLE_K5_TEXT_LEN, actual_k5_b3);
  int k5_b3_ok = b3_ct_equal(actual_k5_b3, NOBLE_K5_EXPECTED_BLAKE3);

  if (!k1_b3_ok || !k5_b3_ok) {
    com1_puts("\n{\"event\":\"IN_GUEST_RX_HASH_MISMATCH\",\"k1_hash_match\":");
    com1_puts(k1_b3_ok ? "true" : "false");
    com1_puts(",\"k5_hash_match\":");
    com1_puts(k5_b3_ok ? "true" : "false");
    com1_puts(",\"actual_k1_blake3\":\"");
    com1_put_hex_bytes(actual_k1_b3, 32u);
    com1_puts("\",\"expected_k1_blake3\":\"");
    com1_put_hex_bytes(NOBLE_K1_EXPECTED_BLAKE3, 32u);
    com1_puts("\",\"executed_verified_kernels\":");
    com1_put_u64(g_executed_verified_kernels);
    com1_puts("}\n");
    vm_poweroff();
  }
#endif

  if (!has_popcnt || !has_osxsave || !has_avx || !has_bmi1 || !has_bmi2 ||
      !has_avx2 || !has_avx512f || !has_avx512bw || (xcr0 & 0xE7ULL) != 0xE7ULL) {
    com1_puts("{\"event\":\"HARDWARE_ISA_MISSING\",\"xcr0\":\"");
    com1_put_hex64(xcr0);
    com1_puts("\",\"bmi1\":");
    com1_puts(has_bmi1 ? "true" : "false");
    com1_puts(",\"bmi2\":");
    com1_puts(has_bmi2 ? "true" : "false");
    com1_puts(",\"avx512bw\":");
    com1_puts(has_avx512bw ? "true" : "false");
    com1_puts(",\"executed_verified_kernels\":0}\n");
    vm_poweroff();
  }

#if NOBLE_UNIKERNEL_MODE == NOBLE_MODE_RESP_SERVER
  /* 5. Live Bare-Metal VirtIO-Net TCP RESP2 Server */
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_INDEXER
  noble_resp_engine_init(stub_resp_index_zero, (noble_k1_scan_fn)0, 1);
#elif NOBLE_HAS_RESP_INDEX
  noble_resp_engine_init(
      (noble_resp_index_fn)(uintptr_t)noble_resp_index_verified_rx,
      (noble_k1_scan_fn)0,
      1);
#else
  noble_resp_engine_init(
      legacy_k1_compat_lf_indexer,
      (noble_k1_scan_fn)(uintptr_t)noble_k1_verified_rx,
      0);
#endif
#if NOBLE_HAS_4KERNELS
  noble_resp_register_kv_kernels(
      (noble_fnv1a_hash_fn)(uintptr_t)noble_fnv1a_verified_rx,
      (noble_bytes_eq_fn)(uintptr_t)noble_bytes_eq_verified_rx);
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CKSUM
  noble_net_register_cksum_fn(stub_rfc1071_cksum_dead);
#else
  noble_net_register_cksum_fn((noble_rfc1071_cksum_fn)(uintptr_t)noble_cksum_verified_rx);
#endif
  noble_resp_set_cksum_counter_fn(noble_net_get_cksum_calls);
#if NOBLE_HAS_6KERNELS
#if NOBLE_HAS_9KERNELS
#if NOBLE_HAS_10KERNELS
  noble_resp_set_verified_kernels_count(10u);
#else
  noble_resp_set_verified_kernels_count(9u);
#endif
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CMD_ROUTER
  noble_resp_register_cmd_router(
      stub_resp_cmd_router_zero,
      (uint64_t)(NOBLE_RESP_INDEX_TEXT_LEN + NOBLE_FNV1A_TEXT_LEN + NOBLE_BYTES_EQ_TEXT_LEN +
                 NOBLE_CKSUM_TEXT_LEN + NOBLE_VIRTIO_CONSUME_TEXT_LEN +
                 NOBLE_VIRTIO_RECYCLE_TEXT_LEN + NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN +
                 NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN + NOBLE_RESP_CMD_ROUTER_TEXT_LEN +
                 NOBLE_PVH_TCP_ARP_TX_TEXT_LEN));
#else
  noble_resp_register_cmd_router(
      (noble_resp_cmd_router_fn)(uintptr_t)noble_resp_cmd_router_verified_rx,
      (uint64_t)(NOBLE_RESP_INDEX_TEXT_LEN + NOBLE_FNV1A_TEXT_LEN + NOBLE_BYTES_EQ_TEXT_LEN +
                 NOBLE_CKSUM_TEXT_LEN + NOBLE_VIRTIO_CONSUME_TEXT_LEN +
                 NOBLE_VIRTIO_RECYCLE_TEXT_LEN + NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN +
                 NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN + NOBLE_RESP_CMD_ROUTER_TEXT_LEN +
                 NOBLE_PVH_TCP_ARP_TX_TEXT_LEN));
#endif
  noble_net_register_virtio_tx_kernels(
      (noble_virtio_tx_reclaim_fn)(uintptr_t)noble_virtio_tx_reclaim_verified_rx,
      (noble_virtio_tx_submit_fn)(uintptr_t)noble_virtio_tx_submit_verified_rx);
  noble_resp_set_tx_counter_fns(
      noble_net_get_virtio_tx_reclaim_calls,
      noble_net_get_virtio_tx_submit_calls);
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_TCP_ARP_TX
  noble_net_register_tcp_arp_tx_fn(stub_pvh_tcp_arp_tx_fail);
#else
  noble_net_register_tcp_arp_tx_fn(
      (noble_pvh_tcp_arp_tx_fn)(uintptr_t)noble_pvh_tcp_arp_tx_verified_rx);
#endif
  noble_resp_set_tcp_arp_tx_counter_fn(noble_net_get_tcp_arp_tx_calls);
#endif
#elif NOBLE_HAS_7KERNELS
  noble_resp_set_verified_kernels_count(7u);
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CMD_ROUTER
  noble_resp_register_cmd_router(
      stub_resp_cmd_router_zero,
      (uint64_t)(NOBLE_RESP_INDEX_TEXT_LEN + NOBLE_FNV1A_TEXT_LEN + NOBLE_BYTES_EQ_TEXT_LEN +
                 NOBLE_CKSUM_TEXT_LEN + NOBLE_VIRTIO_CONSUME_TEXT_LEN +
                 NOBLE_VIRTIO_RECYCLE_TEXT_LEN + NOBLE_RESP_CMD_ROUTER_TEXT_LEN));
#else
  noble_resp_register_cmd_router(
      (noble_resp_cmd_router_fn)(uintptr_t)noble_resp_cmd_router_verified_rx,
      (uint64_t)(NOBLE_RESP_INDEX_TEXT_LEN + NOBLE_FNV1A_TEXT_LEN + NOBLE_BYTES_EQ_TEXT_LEN +
                 NOBLE_CKSUM_TEXT_LEN + NOBLE_VIRTIO_CONSUME_TEXT_LEN +
                 NOBLE_VIRTIO_RECYCLE_TEXT_LEN + NOBLE_RESP_CMD_ROUTER_TEXT_LEN));
#endif
#else
  noble_resp_set_verified_kernels_count(6u);
#endif
#if NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_VIRTIO_CONSUME
  noble_net_register_virtio_rx_kernels(
      stub_virtio_rx_consume_empty,
      (noble_virtio_rx_recycle_fn)(uintptr_t)noble_virtio_recycle_verified_rx);
#else
  noble_net_register_virtio_rx_kernels(
      (noble_virtio_rx_consume_fn)(uintptr_t)noble_virtio_consume_verified_rx,
      (noble_virtio_rx_recycle_fn)(uintptr_t)noble_virtio_recycle_verified_rx);
#endif
#else
  noble_resp_set_verified_kernels_count(4u);
#endif
#elif NOBLE_DIAGNOSTIC_MODE == NOBLE_DIAG_STUB_CKSUM
  noble_net_register_cksum_fn(stub_rfc1071_cksum_dead);
  noble_resp_set_cksum_counter_fn(noble_net_get_cksum_calls);
#endif
  noble_net_register_global_close_cb(noble_resp_on_close);
  noble_net_register_mmio_map_cb(noble_map_mmio_region);

  uint8_t mac[6];
  k_memset(mac, 0, sizeof(mac));
  int net_rc = noble_virtio_net_init(mac, com1_puts);
#ifdef NOBLE_OS_MODE
  int net_ready = (net_rc == 0) ? 1 : 0;
  const char *transport = net_ready ? noble_virtio_net_transport() : "none";
#else
  if (net_rc != 0) {
    com1_puts("\n{\"event\":\"VIRTIO_NET_INIT_FAILED\",\"rc\":");
    com1_put_u64((uint64_t)(net_rc < 0 ? -net_rc : net_rc));
    com1_puts("}\n");
    vm_poweroff();
  }

  const char *transport = noble_virtio_net_transport();
#endif
  noble_resp_set_transport(transport);

  uint64_t boot_cycles = read_rdtsc_serialized() - boot_tsc_start;
  com1_puts("\nNOBLE_RESP_READY:{\"mac\":\"");
  com1_put_mac(mac);
  com1_puts("\",\"ip\":\"" NOBLE_GUEST_IP_STR "\",\"port\":6379,\"transport\":\"");
  com1_puts(transport);
#if NOBLE_HAS_9KERNELS
  {
    static const char *const rx_b3_fields[9] = {
      "resp_index_rx_blake3",
      "fnv1a_rx_blake3",
      "bytes_eq_rx_blake3",
      "cksum_rx_blake3",
      "virtio_consume_rx_blake3",
      "virtio_recycle_rx_blake3",
      "virtio_tx_reclaim_rx_blake3",
      "virtio_tx_submit_rx_blake3",
      "resp_cmd_router_rx_blake3",
    };
    com1_puts("\"");
    for (size_t si = 0u; si < 9u; si++) {
      com1_puts(",\"");
      com1_puts(rx_b3_fields[si]);
      com1_puts("\":\"");
      com1_put_hex_bytes(actual_rx_b3[si], 32u);
      com1_puts("\"");
    }
    com1_puts(",\"verified_kernel\":\"nanoda_avx512_resp_index_lf\",\"verified_kernels_count\":9");
    com1_puts(",\"verified_kernels\":[\"resp_index_lf_avx512\",\"fnv1a_hash_u8\",\"bytes_eq_avx512\",\"rfc1071_cksum_u8\",\"virtio_rx_consume_validate\",\"virtio_rx_recycle_avail\",\"virtio_tx_reclaim_used\",\"virtio_tx_submit_avail\",\"resp_cmd_router\"]");
    com1_puts(",\"in_guest_9slot_rx_blake3_verified\":true,\"in_guest_7slot_rx_blake3_verified\":true,\"in_guest_6slot_rx_blake3_verified\":true");
  }
#elif NOBLE_HAS_7KERNELS
  {
    static const char *const rx_b3_fields[7] = {
      "resp_index_rx_blake3",
      "fnv1a_rx_blake3",
      "bytes_eq_rx_blake3",
      "cksum_rx_blake3",
      "virtio_consume_rx_blake3",
      "virtio_recycle_rx_blake3",
      "resp_cmd_router_rx_blake3",
    };
    com1_puts("\"");
    for (size_t si = 0u; si < 7u; si++) {
      com1_puts(",\"");
      com1_puts(rx_b3_fields[si]);
      com1_puts("\":\"");
      com1_put_hex_bytes(actual_rx_b3[si], 32u);
      com1_puts("\"");
    }
    com1_puts(",\"verified_kernel\":\"nanoda_avx512_resp_index_lf\",\"verified_kernels_count\":7");
    com1_puts(",\"verified_kernels\":[\"resp_index_lf_avx512\",\"fnv1a_hash_u8\",\"bytes_eq_avx512\",\"rfc1071_cksum_u8\",\"virtio_rx_consume_validate\",\"virtio_rx_recycle_avail\",\"resp_cmd_router\"]");
    com1_puts(",\"in_guest_7slot_rx_blake3_verified\":true,\"in_guest_6slot_rx_blake3_verified\":true");
  }
#elif NOBLE_HAS_6KERNELS
  {
    static const char *const rx_b3_fields[6] = {
      "resp_index_rx_blake3",
      "fnv1a_rx_blake3",
      "bytes_eq_rx_blake3",
      "cksum_rx_blake3",
      "virtio_consume_rx_blake3",
      "virtio_recycle_rx_blake3",
    };
    com1_puts("\"");
    for (size_t si = 0u; si < 6u; si++) {
      com1_puts(",\"");
      com1_puts(rx_b3_fields[si]);
      com1_puts("\":\"");
      com1_put_hex_bytes(actual_rx_b3[si], 32u);
      com1_puts("\"");
    }
    com1_puts(",\"verified_kernel\":\"nanoda_avx512_resp_index_lf\",\"verified_kernels_count\":6");
    com1_puts(",\"verified_kernels\":[\"resp_index_lf_avx512\",\"fnv1a_hash_u8\",\"bytes_eq_avx512\",\"rfc1071_cksum_u8\",\"virtio_rx_consume_validate\",\"virtio_rx_recycle_avail\"]");
    com1_puts(",\"in_guest_6slot_rx_blake3_verified\":true");
  }
#elif NOBLE_HAS_4KERNELS
  com1_puts("\",\"resp_index_rx_blake3\":\"");
  com1_put_hex_bytes(actual_ri_b3, 32u);
  com1_puts("\",\"fnv1a_rx_blake3\":\"");
  com1_put_hex_bytes(actual_fnv_b3, 32u);
  com1_puts("\",\"bytes_eq_rx_blake3\":\"");
  com1_put_hex_bytes(actual_eq_b3, 32u);
  com1_puts("\",\"cksum_rx_blake3\":\"");
  com1_put_hex_bytes(actual_ck_b3, 32u);
  com1_puts("\",\"verified_kernel\":\"nanoda_avx512_resp_index_lf\",\"verified_kernels_count\":4");
  com1_puts(",\"verified_kernels\":[\"resp_index_lf_avx512\",\"fnv1a_hash_u8\",\"bytes_eq_avx512\",\"rfc1071_cksum_u8\"]");
  com1_puts(",\"in_guest_4slot_rx_blake3_verified\":true");
#elif NOBLE_HAS_RESP_INDEX
  com1_puts("\",\"k1_rx_blake3\":\"");
  com1_put_hex_bytes(actual_k1_b3, 32u);
  com1_puts("\",\"resp_index_rx_blake3\":\"");
  com1_put_hex_bytes(actual_ri_b3, 32u);
  com1_puts("\",\"verified_kernel\":\"nanoda_avx512_resp_index_lf\"");
#else
  com1_puts("\",\"k1_rx_blake3\":\"");
  com1_put_hex_bytes(actual_k1_b3, 32u);
  com1_puts("\",\"verified_kernel\":\"nanoda_avx512_k1\"");
#endif
  com1_puts(",\"cr0_wp\":"); com1_put_u64((final_cr0 >> 16) & 1ULL);
  com1_puts(",\"efer_nxe\":"); com1_put_u64((final_efer >> 11) & 1ULL);
  com1_puts(",\"xcr0\":\""); com1_put_hex64(xcr0);
  com1_puts("\",\"bmi1\":true,\"bmi2\":true,\"wx_4kb_pagetables\":true,\"boot_cycles\":");
  com1_put_u64(boot_cycles);
  com1_puts("}\n");
  com1_flush();

  noble_net_config_t net_cfg;
  net_cfg.guest_ip_be   = NOBLE_GUEST_IP_BE;
  net_cfg.gateway_ip_be = NOBLE_GATEWAY_IP_BE;
  net_cfg.listen_port   = 6379u;
  net_cfg.on_rx         = noble_resp_on_rx;
#ifdef NOBLE_OS_MODE
  net_cfg.log_fn        = (noble_net_log_fn)0;
#else
  net_cfg.log_fn        = com1_puts;
#endif
#ifdef NOBLE_OS_MODE
  noble_os_boot_info_t os_info;
  k_memset(&os_info, 0, sizeof(os_info));
  os_info.text_start             = (uint64_t)(uintptr_t)__text_start;
  os_info.verified_start         = (uint64_t)(uintptr_t)__noble_verified_start;
  os_info.verified_end           = (uint64_t)(uintptr_t)__noble_verified_end;
  os_info.rodata_start           = (uint64_t)(uintptr_t)__rodata_start;
  os_info.rodata_end             = (uint64_t)(uintptr_t)__rodata_end;
  os_info.kernel_stack_start     = (uint64_t)(uintptr_t)kernel_stack;
  os_info.kernel_stack_len       = (uint64_t)sizeof(kernel_stack);
  os_info.verified_exec_bytes    = (uint64_t)(
      NOBLE_RESP_INDEX_TEXT_LEN + NOBLE_FNV1A_TEXT_LEN + NOBLE_BYTES_EQ_TEXT_LEN +
      NOBLE_CKSUM_TEXT_LEN + NOBLE_VIRTIO_CONSUME_TEXT_LEN +
      NOBLE_VIRTIO_RECYCLE_TEXT_LEN + NOBLE_VIRTIO_TX_RECLAIM_TEXT_LEN +
      NOBLE_VIRTIO_TX_SUBMIT_TEXT_LEN + NOBLE_RESP_CMD_ROUTER_TEXT_LEN
#ifdef NOBLE_HAS_18KERNELS
      + NOBLE_OS_CAP_ARENA_TEXT_LEN + NOBLE_OS_LINEAR_RING_TEXT_LEN +
      NOBLE_OS_CAFS_ENGINE_TEXT_LEN + NOBLE_OS_SIP_EXEC_TEXT_LEN +
      NOBLE_OS_MESH_PROTO_TEXT_LEN + NOBLE_OS_NET_FRAME_TEXT_LEN +
      NOBLE_OS_KV_ENGINE_TEXT_LEN + NOBLE_OS_VIRTIO_BLK_RING_TEXT_LEN +
      NOBLE_OS_SHELL_PARSE_TEXT_LEN
#endif
  );
#ifdef NOBLE_HAS_18KERNELS
  os_info.verified_kernels_count = 18u;
#else
  os_info.verified_kernels_count = 9u;
#endif
  os_info.cr0_wp                 = (uint32_t)((final_cr0 >> 16) & 1ULL);
  os_info.efer_nxe               = (uint32_t)((final_efer >> 11) & 1ULL);
  os_info.net_ready              = (uint32_t)net_ready;
  k_memcpy(os_info.mac, mac, 6u);
  os_info.guest_ip_str           = NOBLE_GUEST_IP_STR;
  os_info.transport_name         = transport;
#ifdef NOBLE_HAS_18KERNELS
  for (size_t si = 0u; si < 18u; si++) {
    os_info.slot_hashes[si] = actual_rx_b3[si];
    os_info.slot_rx_ptrs[si] = rx_slots[si].rx_ptr;
    os_info.slot_rx_lens[si] = (uint32_t)rx_slots[si].len;
  }
  os_info.text_blake3_fn         = noble_pcc_text_blake3;
#elif NOBLE_HAS_9KERNELS
  for (size_t si = 0u; si < 9u; si++) {
    os_info.slot_hashes[si] = actual_rx_b3[si];
    os_info.slot_rx_ptrs[si] = rx_slots[si].rx_ptr;
    os_info.slot_rx_lens[si] = (uint32_t)rx_slots[si].len;
  }
  os_info.text_blake3_fn         = noble_pcc_text_blake3;
#endif
  os_info.guest_ip_be            = NOBLE_GUEST_IP_BE;
  os_info.poweroff_fn            = vm_poweroff;

  noble_blk_register_mmio_map_cb(noble_map_mmio_region);
  noble_blk_register_blake3_fn(noble_blake3_hash);
  if (noble_blk_init(com1_puts) == 0) {
    (void)noble_fs_init();
  }

  noble_os_init(&os_info);
  noble_net_register_shell_port(
      NOBLE_OS_SHELL_TCP_PORT,
      noble_os_tcp_shell_on_rx,
      noble_os_tcp_shell_on_close,
      noble_os_tcp_shell_on_open);
  noble_net_register_os_poll_cb(noble_os_poll_serial);

  int serve_rc = 0;
  if (net_ready) {
    serve_rc = noble_net_serve_loop(&net_cfg);
  } else {
    for (;;) {
      int os_rc = noble_os_poll_serial();
      if ((os_rc & 2) != 0) {
        break;
      }
      if ((os_rc & 1) == 0) {
        __asm__ volatile("pause" ::: "memory");
      }
    }
  }
#else
  int serve_rc = noble_net_serve_loop(&net_cfg);
#endif

  noble_resp_stats_t rstats;
  k_memset(&rstats, 0, sizeof(rstats));
  noble_resp_get_stats(&rstats);

  com1_puts("\nNOBLE_RESP_SHUTDOWN:{\"serve_rc\":");
  com1_put_u64((uint64_t)(serve_rc < 0 ? -serve_rc : serve_rc));
  com1_puts(",\"transport\":\""); com1_puts(transport);
  com1_puts("\",\"index_calls\":"); com1_put_u64(rstats.index_calls);
  com1_puts(",\"index_lf_found\":"); com1_put_u64(rstats.index_lf_found);
  com1_puts(",\"index_precond_rejects\":"); com1_put_u64(rstats.index_precond_rejects);
  com1_puts(",\"fnv1a_calls\":"); com1_put_u64(rstats.fnv1a_calls);
  com1_puts(",\"fnv1a_precond_rejects\":"); com1_put_u64(rstats.fnv1a_precond_rejects);
  com1_puts(",\"memeq_calls\":"); com1_put_u64(rstats.memeq_calls);
  com1_puts(",\"memeq_precond_rejects\":"); com1_put_u64(rstats.memeq_precond_rejects);
  com1_puts(",\"cksum_calls\":"); com1_put_u64(noble_net_get_cksum_calls());
  com1_puts(",\"cksum_precond_rejects\":"); com1_put_u64(noble_net_get_cksum_precond_rejects());
  com1_puts(",\"virtio_consume_calls\":"); com1_put_u64(noble_net_get_virtio_consume_calls());
  com1_puts(",\"virtio_recycle_calls\":"); com1_put_u64(noble_net_get_virtio_recycle_calls());
  com1_puts(",\"virtio_consume_rejects\":"); com1_put_u64(noble_net_get_virtio_consume_rejects());
  com1_puts(",\"virtio_recycle_rejects\":"); com1_put_u64(noble_net_get_virtio_recycle_rejects());
#if NOBLE_HAS_9KERNELS
  com1_puts(",\"noble_verified_tx_reclaim_calls\":"); com1_put_u64(noble_net_get_virtio_tx_reclaim_calls());
  com1_puts(",\"noble_verified_tx_submit_calls\":"); com1_put_u64(noble_net_get_virtio_tx_submit_calls());
  com1_puts(",\"virtio_tx_reclaim_calls\":"); com1_put_u64(noble_net_get_virtio_tx_reclaim_calls());
  com1_puts(",\"virtio_tx_submit_calls\":"); com1_put_u64(noble_net_get_virtio_tx_submit_calls());
  com1_puts(",\"virtio_tx_reclaim_rejects\":"); com1_put_u64(noble_net_get_virtio_tx_reclaim_rejects());
  com1_puts(",\"virtio_tx_submit_rejects\":"); com1_put_u64(noble_net_get_virtio_tx_submit_rejects());
#endif
  com1_puts(",\"k1_calls\":"); com1_put_u64(rstats.k1_calls);
  com1_puts(",\"k1_ctrl_bytes\":"); com1_put_u64(rstats.k1_ctrl_bytes);
  com1_puts(",\"rx_bytes\":"); com1_put_u64(rstats.rx_bytes);
  com1_puts(",\"cmds_served\":"); com1_put_u64(rstats.cmds_served);
  com1_puts(",\"live_keys\":"); com1_put_u64(rstats.live_keys);
  com1_puts(",\"k1_fast_skips\":"); com1_put_u64(rstats.k1_fast_skips);
  com1_puts(",\"k1_precond_rejects\":"); com1_put_u64(rstats.k1_precond_rejects);
  com1_puts(",\"slab_compactions\":"); com1_put_u64(rstats.slab_compactions);
  com1_puts(",\"table_rehashes\":"); com1_put_u64(rstats.table_rehashes);
  com1_puts(",\"verified_cmd_router_calls\":"); com1_put_u64(rstats.verified_cmd_router_calls);
  com1_puts(",\"verified_cmd_router_hits\":"); com1_put_u64(rstats.verified_cmd_router_hits);
  com1_puts(",\"cmd_router_precond_rejects\":"); com1_put_u64(rstats.cmd_router_precond_rejects);
  com1_puts("}\n");

  vm_poweroff();
#else
  /* 5. Live Bare-Metal Ring-0 Execution: 12 Page-Boundary P=0 Guard Tests for K1 & K5 */
  static const size_t BOUNDARY_LENGTHS[12] = {
    0u, 1u, 7u, 31u, 32u, 63u, 64u, 65u, 127u, 128u, 129u, 4096u
  };
  int64_t k1_boundary_rets[12];
  int64_t k5_boundary_rets[12];
  int all_out_match = 1;
  int all_preconds_ok = 1;

  /* Position out_stats flush against unmapped P=0 out_guard_hi (1-byte overrun = #PF!) */
  int64_t *out_flush = (int64_t *)(void *)(out_guard_hi - 8u);

  for (size_t i = 0; i < 12u; i++) {
    size_t n = BOUNDARY_LENGTHS[i];
    /* Position input flush against unmapped P=0 input_guard_hi (1-byte overrun = #PF!) */
    uint8_t *in_flush = input_guard_hi - n;

    fill_resp_buf(in_flush, n);
    out_flush[0] = -1LL;
    int64_t r1 = -2LL;
    if (!noble_ring0_checked_call(noble_k1_verified_rx, NOBLE_K1_MAX_LEN,
                                  in_flush, out_flush, 8ULL, (uint64_t)n, &r1)) {
      all_preconds_ok = 0;
    }
    if (out_flush[0] != r1) all_out_match = 0;
    k1_boundary_rets[i] = r1;

    fill_utf8_buf(in_flush, n);
    out_flush[0] = -1LL;
    int64_t r5 = -2LL;
    if (!noble_ring0_checked_call(noble_k5_verified_rx, NOBLE_K5_MAX_LEN,
                                  in_flush, out_flush, 8ULL, (uint64_t)n, &r5)) {
      all_preconds_ok = 0;
    }
    if (out_flush[0] != r5) all_out_match = 0;
    k5_boundary_rets[i] = r5;
  }

  /* 6. Live Bare-Metal Full 1 MB (1,048,576 B) Scans Flush Against input_guard_hi + RDTSC Timing */
  const size_t ONE_MB = 1048576u;
  const uint32_t BENCH_REPS = 64u;
  uint8_t *mb_in = input_guard_hi - ONE_MB; /* == input_buf, bounded by input_guard_lo & input_guard_hi */

  fill_resp_buf(mb_in, ONE_MB);
  int64_t k1_1mb_ret = -1LL;
  out_flush[0] = -1LL;
  if (!noble_ring0_checked_call(noble_k1_verified_rx, NOBLE_K1_MAX_LEN,
                                mb_in, out_flush, 8ULL, (uint64_t)ONE_MB, &k1_1mb_ret)) {
    all_preconds_ok = 0;
  }
  if (out_flush[0] != k1_1mb_ret) all_out_match = 0;

  uint64_t k1_t0 = read_rdtsc_serialized();
  for (uint32_t r = 0; r < BENCH_REPS; r++) {
    int64_t tmp = 0;
    if (!noble_ring0_checked_call(noble_k1_verified_rx, NOBLE_K1_MAX_LEN,
                                  mb_in, out_flush, 8ULL, (uint64_t)ONE_MB, &tmp) ||
        tmp != k1_1mb_ret) {
      all_out_match = 0;
    }
  }
  uint64_t k1_t1 = read_rdtsc_serialized();
  uint64_t k1_1mb_cycles_total = k1_t1 - k1_t0;
  uint64_t k1_1mb_cycles_avg = k1_1mb_cycles_total / (uint64_t)BENCH_REPS;

  fill_utf8_buf(mb_in, ONE_MB);
  int64_t k5_1mb_ret = -1LL;
  out_flush[0] = -1LL;
  if (!noble_ring0_checked_call(noble_k5_verified_rx, NOBLE_K5_MAX_LEN,
                                mb_in, out_flush, 8ULL, (uint64_t)ONE_MB, &k5_1mb_ret)) {
    all_preconds_ok = 0;
  }
  if (out_flush[0] != k5_1mb_ret) all_out_match = 0;

  uint64_t k5_t0 = read_rdtsc_serialized();
  for (uint32_t r = 0; r < BENCH_REPS; r++) {
    int64_t tmp = 0;
    if (!noble_ring0_checked_call(noble_k5_verified_rx, NOBLE_K5_MAX_LEN,
                                  mb_in, out_flush, 8ULL, (uint64_t)ONE_MB, &tmp) ||
        tmp != k5_1mb_ret) {
      all_out_match = 0;
    }
  }
  uint64_t k5_t1 = read_rdtsc_serialized();
  uint64_t k5_1mb_cycles_total = k5_t1 - k5_t0;
  uint64_t k5_1mb_cycles_avg = k5_1mb_cycles_total / (uint64_t)BENCH_REPS;

  uint64_t total_guest_cycles = read_rdtsc_serialized() - boot_tsc_start;

  /* 7. Emit Single-Line Structured JSON Telemetry Over COM1 (0x3F8) */
  com1_puts("\nNOBLE_UNIKERNEL_OK:{");
  com1_puts("\"ring\":0");
  com1_puts(",\"cr0_pg\":"); com1_put_u64((final_cr0 >> 31) & 1ULL);
  com1_puts(",\"cr0_wp\":"); com1_put_u64((final_cr0 >> 16) & 1ULL);
  com1_puts(",\"efer_lme\":"); com1_put_u64((final_efer >> 8) & 1ULL);
  com1_puts(",\"efer_nxe\":"); com1_put_u64((final_efer >> 11) & 1ULL);
  com1_puts(",\"xcr0\":\""); com1_put_hex64(xcr0); com1_puts("\"");
  com1_puts(",\"cpuid\":{\"popcnt\":"); com1_puts(has_popcnt ? "true" : "false");
  com1_puts(",\"osxsave\":"); com1_puts(has_osxsave ? "true" : "false");
  com1_puts(",\"bmi1\":"); com1_puts(has_bmi1 ? "true" : "false");
  com1_puts(",\"bmi2\":"); com1_puts(has_bmi2 ? "true" : "false");
  com1_puts(",\"avx2\":"); com1_puts(has_avx2 ? "true" : "false");
  com1_puts(",\"avx512f\":"); com1_puts(has_avx512f ? "true" : "false");
  com1_puts(",\"avx512bw\":"); com1_puts(has_avx512bw ? "true" : "false");
  com1_puts("}");
  com1_puts(",\"wx_4kb_pagetables\":true");
  com1_puts(",\"guard_pages_p0\":5");
  com1_puts(",\"noble_verified_rx_addr\":\""); com1_put_hex64((uint64_t)(uintptr_t)__noble_verified_start); com1_puts("\"");
  com1_puts(",\"input_guard_hi\":\""); com1_put_hex64((uint64_t)(uintptr_t)input_guard_hi); com1_puts("\"");
  com1_puts(",\"in_guest_k1_rx_blake3\":\""); com1_put_hex_bytes(actual_k1_b3, 32u); com1_puts("\"");
  com1_puts(",\"in_guest_k5_rx_blake3\":\""); com1_put_hex_bytes(actual_k5_b3, 32u); com1_puts("\"");
  com1_puts(",\"in_guest_rx_hash_verified\":true");
  com1_puts(",\"all_preconds_ok\":"); com1_puts(all_preconds_ok ? "true" : "false");
  com1_puts(",\"all_out_stats_match\":"); com1_puts(all_out_match ? "true" : "false");
  com1_puts(",\"executed_verified_kernels\":"); com1_put_u64(g_executed_verified_kernels);
  com1_puts(",\"boundary_lengths\":[");
  for (size_t i = 0; i < 12u; i++) {
    if (i > 0u) com1_putc(',');
    com1_put_u64((uint64_t)BOUNDARY_LENGTHS[i]);
  }
  com1_puts("],\"k1_boundary_counts\":[");
  for (size_t i = 0; i < 12u; i++) {
    if (i > 0u) com1_putc(',');
    com1_put_i64(k1_boundary_rets[i]);
  }
  com1_puts("],\"k5_boundary_counts\":[");
  for (size_t i = 0; i < 12u; i++) {
    if (i > 0u) com1_putc(',');
    com1_put_i64(k5_boundary_rets[i]);
  }
  com1_puts("],\"k1_1mb_count\":"); com1_put_i64(k1_1mb_ret);
  com1_puts(",\"k5_1mb_count\":"); com1_put_i64(k5_1mb_ret);
  com1_puts(",\"bench_reps\":"); com1_put_u64((uint64_t)BENCH_REPS);
  com1_puts(",\"k1_1mb_cycles_avg\":"); com1_put_u64(k1_1mb_cycles_avg);
  com1_puts(",\"k5_1mb_cycles_avg\":"); com1_put_u64(k5_1mb_cycles_avg);
  com1_puts(",\"total_guest_cycles\":"); com1_put_u64(total_guest_cycles);
  com1_puts("}\n");

  vm_poweroff();
#endif
}
"#;

static UNIKERNEL_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn make_private_build_dir() -> Result<PathBuf, PccElfError> {
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = UNIKERNEL_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        let nonce = &h.finalize().to_hex()[..16];
        let base = std::env::temp_dir().join(format!("noble_pvh_build_{pid}_{seq}_{nonce}"));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&base) {
            Ok(()) => return Ok(base),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("failed creating private build dir {}: {e}", base.display()),
                ));
            }
        }
    }
    Err(PccElfError::new(
        "E_UNIKERNEL_BUILD_FAILED",
        "exhausted retries creating private PVH build dir",
    ))
}

fn run_tool(bin: &Path, args: &[&str], label: &str) -> Result<(), PccElfError> {
    let out = Command::new(bin)
        .args(args)
        .env("NIX_HARDENING_ENABLE", "")
        .output()
        .map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("failed spawning {label} ({}): {e}", bin.display()),
            )
        })?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(PccElfError::new(
            "E_UNIKERNEL_BUILD_FAILED",
            format!(
                "{label} exited with {:?}\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
                out.status.code()
            ),
        ));
    }
    Ok(())
}

/// Builds, links, and post-link-audits a bare-metal x86_64 PVH direct-boot unikernel ELF64
/// embedding either 2 verified AVX-512BW kernels (`K1`/`K5` or `resp_index`/`K1`) or ALL 4
/// `nanoda`-proved kernels (`resp_index_lf_avx512`, `fnv1a_hash_u8`, `bytes_eq_avx512`,
/// `rfc1071_cksum_u8`) packed into the 4 KB hardware-`RX` `.text.noble_verified` page.
pub fn run_build_unikernel(
    args: &BuildUnikernelArgs,
) -> Result<BuildUnikernelReceipt, PccElfError> {
    let any_virtio_tx_extra = args.virtio_tx_reclaim_pcc_path.is_some()
        || args.virtio_tx_reclaim_expected_blake3.is_some()
        || args.virtio_tx_submit_pcc_path.is_some()
        || args.virtio_tx_submit_expected_blake3.is_some();
    let any_router_extra = any_virtio_tx_extra
        || args.resp_cmd_router_pcc_path.is_some()
        || args.resp_cmd_router_expected_blake3.is_some();
    let any_virtio_extra = any_router_extra
        || args.virtio_consume_pcc_path.is_some()
        || args.virtio_consume_expected_blake3.is_some()
        || args.virtio_recycle_pcc_path.is_some()
        || args.virtio_recycle_expected_blake3.is_some();
    let any_extra = any_virtio_extra
        || args.fnv1a_pcc_path.is_some()
        || args.fnv1a_expected_blake3.is_some()
        || args.bytes_eq_pcc_path.is_some()
        || args.bytes_eq_expected_blake3.is_some()
        || args.cksum_pcc_path.is_some()
        || args.cksum_expected_blake3.is_some();

    let resp_index = match (&args.resp_index_pcc_path, &args.resp_index_expected_blake3) {
        (Some(p), Some(expected)) => {
            let ri_bytes = std::fs::read(p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading resp-index PCC ELF {}: {e}", p.display()),
                )
            })?;
            Some(load_and_verify_pcc_kernel(
                &ri_bytes,
                &args.resp_index_fn_name,
                expected,
                "RESP_INDEX",
            )?)
        }
        (None, None) => None,
        _ => {
            return Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                "--resp-index-pcc and --resp-index-expected-blake3 must be provided together",
            ));
        }
    };

    let (fnv1a_kernel, bytes_eq_kernel, cksum_kernel, virtio_consume_kernel, virtio_recycle_kernel) =
        if any_extra {
            if !args.mode.uses_net_resp() {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "multi-kernel mode (--fnv1a-pcc / --bytes-eq-pcc / --cksum-pcc / --virtio-*-pcc) requires --mode resp-server|noble-os",
                ));
            }
            let slot_cap = if any_virtio_extra {
                UNIKERNEL_VERIFIED_6SLOT_BYTES
            } else {
                UNIKERNEL_VERIFIED_4SLOT_BYTES
            };
            let ri = resp_index.as_ref().ok_or_else(|| {
                PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "multi-kernel mode requires --resp-index-pcc and --resp-index-expected-blake3 alongside --fnv1a-pcc, --bytes-eq-pcc, and --cksum-pcc",
                )
            })?;
            if ri.text_bytes.len() > slot_cap {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                    format!(
                        "RESP_INDEX length {} exceeds slot limit ({slot_cap} bytes)",
                        ri.text_bytes.len()
                    ),
                ));
            }
            let (fnv_p, fnv_b3) = match (&args.fnv1a_pcc_path, &args.fnv1a_expected_blake3) {
                (Some(p), Some(b)) => (p, b),
                _ => {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_USAGE",
                        "multi-kernel mode requires both --fnv1a-pcc and --fnv1a-expected-blake3",
                    ));
                }
            };
            let (eq_p, eq_b3) = match (&args.bytes_eq_pcc_path, &args.bytes_eq_expected_blake3) {
                (Some(p), Some(b)) => (p, b),
                _ => {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_USAGE",
                        "multi-kernel mode requires both --bytes-eq-pcc and --bytes-eq-expected-blake3",
                    ));
                }
            };
            let (ck_p, ck_b3) = match (&args.cksum_pcc_path, &args.cksum_expected_blake3) {
                (Some(p), Some(b)) => (p, b),
                _ => {
                    return Err(PccElfError::new(
                        "E_UNIKERNEL_USAGE",
                        "multi-kernel mode requires both --cksum-pcc and --cksum-expected-blake3",
                    ));
                }
            };

            let fnv_elf = std::fs::read(fnv_p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading FNV-1a PCC ELF {}: {e}", fnv_p.display()),
                )
            })?;
            let eq_elf = std::fs::read(eq_p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading bytes-eq PCC ELF {}: {e}", eq_p.display()),
                )
            })?;
            let ck_elf = std::fs::read(ck_p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading rfc1071-cksum PCC ELF {}: {e}", ck_p.display()),
                )
            })?;

            let canonical_fnv = emit_fnv1a_text(Fnv1aParams {
                offset_basis: FNV1A_STD_OFFSET_BASIS,
                prime: FNV1A_STD_PRIME,
            });
            let canonical_eq = emit_bytes_eq_avx512_text();
            let canonical_ck = emit_rfc1071_cksum_text();

            let fnv = load_and_verify_proved_extra_kernel(
                &fnv_elf,
                &ProvedExtraKernelSpec {
                    fn_name: &args.fnv1a_fn_name,
                    expected_text_blake3: fnv_b3,
                    canonical_proved_bytes: &canonical_fnv,
                    canonical_proof_theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                    requires_avx512bw: false,
                    max_admissible_len: 4_611_686_018_427_387_903,
                    label: "FNV1A",
                },
            )?;
            let eq = load_and_verify_proved_extra_kernel(
                &eq_elf,
                &ProvedExtraKernelSpec {
                    fn_name: &args.bytes_eq_fn_name,
                    expected_text_blake3: eq_b3,
                    canonical_proved_bytes: &canonical_eq,
                    canonical_proof_theorem: "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
                    requires_avx512bw: true,
                    max_admissible_len: 4_611_686_018_427_387_903,
                    label: "BYTES_EQ",
                },
            )?;
            let ck = load_and_verify_proved_extra_kernel(
                &ck_elf,
                &ProvedExtraKernelSpec {
                    fn_name: &args.cksum_fn_name,
                    expected_text_blake3: ck_b3,
                    canonical_proved_bytes: &canonical_ck,
                    canonical_proof_theorem: "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
                    requires_avx512bw: false,
                    max_admissible_len: (1u64 << 30) - 1,
                    label: "RFC1071_CKSUM",
                },
            )?;

            let (vc, vr) = if any_virtio_extra {
                let (vc_p, vc_b3) = match (
                    &args.virtio_consume_pcc_path,
                    &args.virtio_consume_expected_blake3,
                ) {
                    (Some(p), Some(b)) => (p, b),
                    _ => {
                        return Err(PccElfError::new(
                            "E_UNIKERNEL_USAGE",
                            "6-kernel mode requires both --virtio-consume-pcc and --virtio-consume-expected-blake3",
                        ));
                    }
                };
                let (vr_p, vr_b3) = match (
                    &args.virtio_recycle_pcc_path,
                    &args.virtio_recycle_expected_blake3,
                ) {
                    (Some(p), Some(b)) => (p, b),
                    _ => {
                        return Err(PccElfError::new(
                            "E_UNIKERNEL_USAGE",
                            "6-kernel mode requires both --virtio-recycle-pcc and --virtio-recycle-expected-blake3",
                        ));
                    }
                };
                let vc_elf = std::fs::read(vc_p).map_err(|e| {
                    PccElfError::new(
                        "E_UNIKERNEL_IO",
                        format!("failed reading virtio-consume PCC ELF {}: {e}", vc_p.display()),
                    )
                })?;
                let vr_elf = std::fs::read(vr_p).map_err(|e| {
                    PccElfError::new(
                        "E_UNIKERNEL_IO",
                        format!("failed reading virtio-recycle PCC ELF {}: {e}", vr_p.display()),
                    )
                })?;
                let canonical_vc = emit_virtio_rx_consume_text();
                let canonical_vr = emit_virtio_rx_recycle_text();
                let vc = load_and_verify_proved_extra_kernel(
                    &vc_elf,
                    &ProvedExtraKernelSpec {
                        fn_name: &args.virtio_consume_fn_name,
                        expected_text_blake3: vc_b3,
                        canonical_proved_bytes: &canonical_vc,
                        canonical_proof_theorem:
                            "X86_64VirtioDmaSem.virtio_rx_consume_validate_sound",
                        requires_avx512bw: false,
                        max_admissible_len: 2048,
                        label: "VIRTIO_RX_CONSUME",
                    },
                )?;
                let vr = load_and_verify_proved_extra_kernel(
                    &vr_elf,
                    &ProvedExtraKernelSpec {
                        fn_name: &args.virtio_recycle_fn_name,
                        expected_text_blake3: vr_b3,
                        canonical_proved_bytes: &canonical_vr,
                        canonical_proof_theorem: "X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound",
                        requires_avx512bw: false,
                        max_admissible_len: 256,
                        label: "VIRTIO_RX_RECYCLE",
                    },
                )?;
                for (name, len) in [
                    ("FNV1A", fnv.text_bytes.len()),
                    ("BYTES_EQ", eq.text_bytes.len()),
                    ("RFC1071_CKSUM", ck.text_bytes.len()),
                    ("VIRTIO_RX_CONSUME", vc.text_bytes.len()),
                    ("VIRTIO_RX_RECYCLE", vr.text_bytes.len()),
                ] {
                    if len > UNIKERNEL_VERIFIED_6SLOT_BYTES {
                        return Err(PccElfError::new(
                            "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                            format!(
                                "{name} length {len} exceeds 6-slot limit ({UNIKERNEL_VERIFIED_6SLOT_BYTES} bytes)"
                            ),
                        ));
                    }
                }
                (Some(vc), Some(vr))
            } else {
                (None, None)
            };

            (Some(fnv), Some(eq), Some(ck), vc, vr)
        } else {
            (None, None, None, None, None)
        };

    let k1 = match (&args.k1_pcc_path, &args.k1_expected_blake3) {
        (Some(p), Some(expected)) => {
            let bytes = std::fs::read(p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading K1 PCC ELF {}: {e}", p.display()),
                )
            })?;
            Some(load_and_verify_pcc_kernel(
                &bytes,
                &args.k1_fn_name,
                expected,
                "K1",
            )?)
        }
        (None, None) if any_extra => None,
        _ => {
            return Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                "--k1-pcc and --k1-expected-blake3 are required in 2-slot mode",
            ));
        }
    };
    let k5 = match (&args.k5_pcc_path, &args.k5_expected_blake3) {
        (Some(p), Some(expected)) => {
            let bytes = std::fs::read(p).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_IO",
                    format!("failed reading K5 PCC ELF {}: {e}", p.display()),
                )
            })?;
            Some(load_and_verify_pcc_kernel(
                &bytes,
                &args.k5_fn_name,
                expected,
                "K5",
            )?)
        }
        (None, None) if any_extra => None,
        _ => {
            return Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                "--k5-pcc and --k5-expected-blake3 are required in 2-slot mode",
            ));
        }
    };

    let resp_cmd_router_kernel = if any_router_extra {
        let (rcr_p, rcr_b3) = match (
            &args.resp_cmd_router_pcc_path,
            &args.resp_cmd_router_expected_blake3,
        ) {
            (Some(p), Some(b)) => (p, b),
            _ => {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "7-kernel mode requires both --resp-cmd-router-elf and --resp-cmd-router-expected-blake3",
                ));
            }
        };
        let rcr_elf = std::fs::read(rcr_p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!(
                    "failed reading resp-cmd-router ELF {}: {e}",
                    rcr_p.display()
                ),
            )
        })?;
        Some(load_and_verify_store_world_kernel(
            &rcr_elf,
            &args.resp_cmd_router_fn_name,
            rcr_b3,
            "RESP_CMD_ROUTER",
        )?)
    } else {
        None
    };

    let (virtio_tx_reclaim_kernel, virtio_tx_submit_kernel) = if any_virtio_tx_extra {
        let (tx_rec_p, tx_rec_b3) = match (
            &args.virtio_tx_reclaim_pcc_path,
            &args.virtio_tx_reclaim_expected_blake3,
        ) {
            (Some(p), Some(b)) => (p, b),
            _ => {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "9-kernel mode requires both --virtio-tx-reclaim-pcc and --virtio-tx-reclaim-expected-blake3",
                ));
            }
        };
        let (tx_sub_p, tx_sub_b3) = match (
            &args.virtio_tx_submit_pcc_path,
            &args.virtio_tx_submit_expected_blake3,
        ) {
            (Some(p), Some(b)) => (p, b),
            _ => {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "9-kernel mode requires both --virtio-tx-submit-pcc and --virtio-tx-submit-expected-blake3",
                ));
            }
        };
        let tx_rec_elf = std::fs::read(tx_rec_p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!(
                    "failed reading virtio-tx-reclaim PCC ELF {}: {e}",
                    tx_rec_p.display()
                ),
            )
        })?;
        let tx_sub_elf = std::fs::read(tx_sub_p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!(
                    "failed reading virtio-tx-submit PCC ELF {}: {e}",
                    tx_sub_p.display()
                ),
            )
        })?;
        let canonical_tx_rec = emit_virtio_tx_reclaim_text();
        let canonical_tx_sub = emit_virtio_tx_submit_text();
        let tx_rec = load_and_verify_proved_extra_kernel(
            &tx_rec_elf,
            &ProvedExtraKernelSpec {
                fn_name: &args.virtio_tx_reclaim_fn_name,
                expected_text_blake3: tx_rec_b3,
                canonical_proved_bytes: &canonical_tx_rec,
                canonical_proof_theorem: "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound",
                requires_avx512bw: false,
                max_admissible_len: 256,
                label: "VIRTIO_TX_RECLAIM",
            },
        )?;
        let tx_sub = load_and_verify_proved_extra_kernel(
            &tx_sub_elf,
            &ProvedExtraKernelSpec {
                fn_name: &args.virtio_tx_submit_fn_name,
                expected_text_blake3: tx_sub_b3,
                canonical_proved_bytes: &canonical_tx_sub,
                canonical_proof_theorem: "X86_64VirtioTxSem.virtio_tx_submit_avail_sound",
                requires_avx512bw: false,
                max_admissible_len: 256,
                label: "VIRTIO_TX_SUBMIT",
            },
        )?;
        for (name, len) in [
            ("VIRTIO_TX_RECLAIM", tx_rec.text_bytes.len()),
            ("VIRTIO_TX_SUBMIT", tx_sub.text_bytes.len()),
        ] {
            if len > UNIKERNEL_VERIFIED_6SLOT_BYTES {
                return Err(PccElfError::new(
                    "E_UNIKERNEL_UNVERIFIED_PAYLOAD",
                    format!(
                        "{name} length {len} exceeds 512-byte slot limit ({UNIKERNEL_VERIFIED_6SLOT_BYTES} bytes)"
                    ),
                ));
            }
        }
        (Some(tx_rec), Some(tx_sub))
    } else {
        (None, None)
    };

    let payloads = UnikernelBuildPayloads {
        k1,
        k5,
        resp_index,
        fnv1a: fnv1a_kernel,
        bytes_eq: bytes_eq_kernel,
        cksum: cksum_kernel,
        virtio_consume: virtio_consume_kernel,
        virtio_recycle: virtio_recycle_kernel,
        virtio_tx_reclaim: virtio_tx_reclaim_kernel,
        virtio_tx_submit: virtio_tx_submit_kernel,
        resp_cmd_router: resp_cmd_router_kernel,
        pvh_tcp_arp_tx: None,
        os_cap_arena: None,
        os_linear_ring: None,
        os_cafs_engine: None,
        os_sip_exec: None,
        os_mesh_proto: None,
        os_net_frame: None,
        os_kv_engine: None,
        os_virtio_blk_ring: None,
        os_shell_parse: None,
    };
    build_unikernel_from_payloads(&BuildFromPayloadsCtx {
        payloads: &payloads,
        guest_ip: args.guest_ip,
        gateway_ip: args.gateway_ip,
        output_path: &args.output_path,
        mode: args.mode,
        diagnostic_mode: args.diagnostic_mode,
        clang_bin: &args.clang_bin,
        lld_bin: &args.lld_bin,
    })
}

/// Optional caller-pinned Option-B ELF `.so` or embedded `kernels/nssa2/pvh_tcp_arp_tx.nssa`
/// specification for wiring `pvh_tcp_arp_tx_exec` into the 10-kernel equal-`-O2` PVH unikernel
/// build profile (behind `-DNOBLE_VERIFIED_TCP_ARP_TX` with C fallback compiled out).
#[derive(Clone, Debug)]
pub struct PvhTcpArpTxBuildSpec {
    pub pvh_tcp_arp_tx_pcc_path: Option<PathBuf>,
    pub pvh_tcp_arp_tx_expected_blake3: Option<String>,
    pub pvh_tcp_arp_tx_fn_name: String,
}

impl PvhTcpArpTxBuildSpec {
    pub fn embedded_default() -> Self {
        Self {
            pvh_tcp_arp_tx_pcc_path: None,
            pvh_tcp_arp_tx_expected_blake3: None,
            pvh_tcp_arp_tx_fn_name: DEFAULT_PVH_TCP_ARP_TX_FN.to_string(),
        }
    }
}

/// Build receipt for the 10-kernel PVH unikernel profile with `pvh_tcp_arp_tx.nssa` wired on
/// hardware-RX Page 2 (`noble_pvh_tcp_arp_tx_verified_rx`) under `-DNOBLE_VERIFIED_TCP_ARP_TX`
/// and unconditional `UNIKERNEL_C_OPT_FLAG = "-O2"`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PvhTcpArpTxBuildReceipt {
    pub base: BuildUnikernelReceipt,
    pub pvh_tcp_arp_tx_fn_name: String,
    pub pvh_tcp_arp_tx_vaddr: String,
    pub pvh_tcp_arp_tx_text_len: usize,
    pub pvh_tcp_arp_tx_text_blake3: String,
    pub tcp_arp_tx_c_fallback_compiled_out: bool,
}

/// Builds, links, and post-link-audits the 10-kernel PVH unikernel ELF64 embedding the 9-kernel
/// RESP/VirtIO bundle PLUS `kernels/nssa2/pvh_tcp_arp_tx.nssa` on hardware-RX Page 2
/// (`noble_pvh_tcp_arp_tx_verified_rx`, `.p2align 12`, `0xCC`-padded) with
/// `-DNOBLE_VERIFIED_TCP_ARP_TX` and unconditional `UNIKERNEL_C_OPT_FLAG = "-O2"`.
pub fn run_build_unikernel_with_tcp_arp_tx(
    args: &BuildUnikernelArgs,
    tcp_arp_tx_spec: &PvhTcpArpTxBuildSpec,
) -> Result<PvhTcpArpTxBuildReceipt, PccElfError> {
    if !args.mode.uses_net_resp() || args.mode.is_noble_os() {
        return Err(PccElfError::new(
            "E_UNIKERNEL_USAGE",
            "run_build_unikernel_with_tcp_arp_tx requires UnikernelMode::RespServer",
        ));
    }

    let resp_index_elf = match &args.resp_index_pcc_path {
        Some(p) => std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading resp-index PCC ELF {}: {e}", p.display()),
            )
        })?,
        None => {
            return Err(PccElfError::new(
                "E_UNIKERNEL_USAGE",
                "10-kernel PVH TCP/ARP TX profile requires resp_index_pcc_path",
            ));
        }
    };
    let resp_index_b3 = args.resp_index_expected_blake3.as_deref().ok_or_else(|| {
        PccElfError::new(
            "E_UNIKERNEL_USAGE",
            "10-kernel PVH TCP/ARP TX profile requires resp_index_expected_blake3",
        )
    })?;
    let resp_index = load_and_verify_pcc_kernel(
        &resp_index_elf,
        &args.resp_index_fn_name,
        resp_index_b3,
        "RESP_INDEX",
    )?;

    let canonical_fnv = emit_fnv1a_text(Fnv1aParams {
        offset_basis: FNV1A_STD_OFFSET_BASIS,
        prime: FNV1A_STD_PRIME,
    });
    let canonical_eq = emit_bytes_eq_avx512_text();
    let canonical_ck = emit_rfc1071_cksum_text();
    let canonical_vc = emit_virtio_rx_consume_text();
    let canonical_vr = emit_virtio_rx_recycle_text();
    let canonical_tx_rec = emit_virtio_tx_reclaim_text();
    let canonical_tx_sub = emit_virtio_tx_submit_text();

    let fnv1a = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.fnv1a_pcc_path.as_deref(),
        expected_b3: args.fnv1a_expected_blake3.as_deref(),
        fn_name: DEFAULT_FNV1A_FN,
        canonical_bytes: &canonical_fnv,
        theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
        requires_avx512bw: false,
        max_admissible_len: 4_611_686_018_427_387_903,
        label: "FNV1A",
    })?;
    let bytes_eq = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.bytes_eq_pcc_path.as_deref(),
        expected_b3: args.bytes_eq_expected_blake3.as_deref(),
        fn_name: DEFAULT_BYTES_EQ_FN,
        canonical_bytes: &canonical_eq,
        theorem: "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
        requires_avx512bw: true,
        max_admissible_len: 4_611_686_018_427_387_903,
        label: "BYTES_EQ",
    })?;
    let cksum = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.cksum_pcc_path.as_deref(),
        expected_b3: args.cksum_expected_blake3.as_deref(),
        fn_name: DEFAULT_CKSUM_FN,
        canonical_bytes: &canonical_ck,
        theorem: "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
        requires_avx512bw: false,
        max_admissible_len: (1u64 << 30) - 1,
        label: "RFC1071_CKSUM",
    })?;
    let virtio_consume = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_consume_pcc_path.as_deref(),
        expected_b3: args.virtio_consume_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_CONSUME_FN,
        canonical_bytes: &canonical_vc,
        theorem: "X86_64VirtioDmaSem.virtio_rx_consume_validate_sound",
        requires_avx512bw: false,
        max_admissible_len: 2048,
        label: "VIRTIO_RX_CONSUME",
    })?;
    let virtio_recycle = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_recycle_pcc_path.as_deref(),
        expected_b3: args.virtio_recycle_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_RECYCLE_FN,
        canonical_bytes: &canonical_vr,
        theorem: "X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_RX_RECYCLE",
    })?;
    let virtio_tx_reclaim = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_tx_reclaim_pcc_path.as_deref(),
        expected_b3: args.virtio_tx_reclaim_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN,
        canonical_bytes: &canonical_tx_rec,
        theorem: "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_TX_RECLAIM",
    })?;
    let virtio_tx_submit = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_tx_submit_pcc_path.as_deref(),
        expected_b3: args.virtio_tx_submit_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN,
        canonical_bytes: &canonical_tx_sub,
        theorem: "X86_64VirtioTxSem.virtio_tx_submit_avail_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_TX_SUBMIT",
    })?;
    let resp_cmd_router = if let Some(ref p) = args.resp_cmd_router_pcc_path {
        let elf = std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading resp-cmd-router PCC ELF {}: {e}", p.display()),
            )
        })?;
        let expected = args.resp_cmd_router_expected_blake3.as_deref().ok_or_else(|| {
            PccElfError::new(
                "E_UNIKERNEL_USAGE",
                "resp_cmd_router_pcc_path requires resp_cmd_router_expected_blake3",
            )
        })?;
        load_and_verify_store_world_kernel(
            &elf,
            &args.resp_cmd_router_fn_name,
            expected,
            "RESP_CMD_ROUTER",
        )?
    } else {
        compile_embedded_os_store_world_kernel(
            EMBEDDED_RESP_CMD_ROUTER_NSSA,
            DEFAULT_RESP_CMD_ROUTER_FN,
            "RESP_CMD_ROUTER",
        )?
    };
    let pvh_tcp_arp_tx = if let Some(ref p) = tcp_arp_tx_spec.pvh_tcp_arp_tx_pcc_path {
        let elf = std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading pvh-tcp-arp-tx PCC ELF {}: {e}", p.display()),
            )
        })?;
        let expected = tcp_arp_tx_spec
            .pvh_tcp_arp_tx_expected_blake3
            .as_deref()
            .ok_or_else(|| {
                PccElfError::new(
                    "E_UNIKERNEL_USAGE",
                    "pvh_tcp_arp_tx_pcc_path requires pvh_tcp_arp_tx_expected_blake3",
                )
            })?;
        load_and_verify_store_world_kernel(
            &elf,
            &tcp_arp_tx_spec.pvh_tcp_arp_tx_fn_name,
            expected,
            "PVH_TCP_ARP_TX",
        )?
    } else {
        compile_embedded_regalloc_store_world_kernel(
            EMBEDDED_PVH_TCP_ARP_TX_NSSA,
            &tcp_arp_tx_spec.pvh_tcp_arp_tx_fn_name,
            "PVH_TCP_ARP_TX",
        )?
    };

    let tcp_arp_tx_fn_name = pvh_tcp_arp_tx.fn_name.clone();
    let tcp_arp_tx_text_len = pvh_tcp_arp_tx.text_bytes.len();
    let tcp_arp_tx_text_blake3 = pvh_tcp_arp_tx.text_blake3.clone();

    let payloads = UnikernelBuildPayloads {
        k1: None,
        k5: None,
        resp_index: Some(resp_index),
        fnv1a: Some(fnv1a),
        bytes_eq: Some(bytes_eq),
        cksum: Some(cksum),
        virtio_consume: Some(virtio_consume),
        virtio_recycle: Some(virtio_recycle),
        virtio_tx_reclaim: Some(virtio_tx_reclaim),
        virtio_tx_submit: Some(virtio_tx_submit),
        resp_cmd_router: Some(resp_cmd_router),
        pvh_tcp_arp_tx: Some(pvh_tcp_arp_tx),
        os_cap_arena: None,
        os_linear_ring: None,
        os_cafs_engine: None,
        os_sip_exec: None,
        os_mesh_proto: None,
        os_net_frame: None,
        os_kv_engine: None,
        os_virtio_blk_ring: None,
        os_shell_parse: None,
    };
    let base = build_unikernel_from_payloads(&BuildFromPayloadsCtx {
        payloads: &payloads,
        guest_ip: args.guest_ip,
        gateway_ip: args.gateway_ip,
        output_path: &args.output_path,
        mode: args.mode,
        diagnostic_mode: args.diagnostic_mode,
        clang_bin: &args.clang_bin,
        lld_bin: &args.lld_bin,
    })?;
    let pvh_tcp_arp_tx_vaddr = format!(
        "0x{:08x}",
        base.elf_audit
            .verified_section_vaddr
            .saturating_add(2 * UNIKERNEL_VERIFIED_PAGE_BYTES as u64)
    );
    Ok(PvhTcpArpTxBuildReceipt {
        tcp_arp_tx_c_fallback_compiled_out: base
            .cflags
            .iter()
            .any(|f| f == "-DNOBLE_VERIFIED_TCP_ARP_TX"),
        base,
        pvh_tcp_arp_tx_fn_name: tcp_arp_tx_fn_name,
        pvh_tcp_arp_tx_vaddr,
        pvh_tcp_arp_tx_text_len: tcp_arp_tx_text_len,
        pvh_tcp_arp_tx_text_blake3: tcp_arp_tx_text_blake3,
    })
}

struct BuildFromPayloadsCtx<'a> {
    payloads: &'a UnikernelBuildPayloads,
    guest_ip: [u8; 4],
    gateway_ip: [u8; 4],
    output_path: &'a Path,
    mode: UnikernelMode,
    diagnostic_mode: UnikernelDiagnosticMode,
    clang_bin: &'a Path,
    lld_bin: &'a Path,
}

struct ExtraKernelDefaults<'a> {
    path: Option<&'a Path>,
    expected_b3: Option<&'a str>,
    fn_name: &'a str,
    canonical_bytes: &'a [u8],
    theorem: &'a str,
    requires_avx512bw: bool,
    max_admissible_len: u64,
    label: &'a str,
}

struct UnikernelBuildPayloads {
    k1: Option<VerifiedKernelPayload>,
    k5: Option<VerifiedKernelPayload>,
    resp_index: Option<VerifiedKernelPayload>,
    fnv1a: Option<VerifiedKernelPayload>,
    bytes_eq: Option<VerifiedKernelPayload>,
    cksum: Option<VerifiedKernelPayload>,
    virtio_consume: Option<VerifiedKernelPayload>,
    virtio_recycle: Option<VerifiedKernelPayload>,
    virtio_tx_reclaim: Option<VerifiedKernelPayload>,
    virtio_tx_submit: Option<VerifiedKernelPayload>,
    resp_cmd_router: Option<VerifiedKernelPayload>,
    pvh_tcp_arp_tx: Option<VerifiedKernelPayload>,
    os_cap_arena: Option<VerifiedKernelPayload>,
    os_linear_ring: Option<VerifiedKernelPayload>,
    os_cafs_engine: Option<VerifiedKernelPayload>,
    os_sip_exec: Option<VerifiedKernelPayload>,
    os_mesh_proto: Option<VerifiedKernelPayload>,
    os_net_frame: Option<VerifiedKernelPayload>,
    os_kv_engine: Option<VerifiedKernelPayload>,
    os_virtio_blk_ring: Option<VerifiedKernelPayload>,
    os_shell_parse: Option<VerifiedKernelPayload>,
}

fn compile_embedded_regalloc_store_world_kernel(
    nssa_src: &str,
    fn_name: &str,
    label: &str,
) -> Result<VerifiedKernelPayload, PccElfError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(nssa_src, &reg).map_err(|e| {
        PccElfError::new(
            "E_UNIKERNEL_BUILD_FAILED",
            format!("failed parsing embedded {fn_name} ({}: {})", e.code, e.message),
        )
    })?;
    let art = compile_store_world_regalloc(&parsed).map_err(|e| {
        PccElfError::new(
            "E_UNIKERNEL_BUILD_FAILED",
            format!(
                "failed regalloc-compiling embedded {fn_name} ({}: {})",
                e.code, e.message
            ),
        )
    })?;
    let elf_bytes = package_pic_text_as_elf64_so(fn_name, &art.text_bytes)?;
    let expected_b3 = blake3_domain(PCC_TEXT_DOMAIN, &art.text_bytes);
    load_and_verify_store_world_kernel(&elf_bytes, fn_name, &expected_b3, label)
}

fn compile_embedded_os_store_world_kernel(
    nssa_src: &str,
    fn_name: &str,
    label: &str,
) -> Result<VerifiedKernelPayload, PccElfError> {
    let compiled = compile_store_world_ssa_with_sw_store(nssa_src, Some(fn_name), None).map_err(
        |e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("failed compiling embedded {fn_name} ({}: {})", e.code, e.message),
            )
        },
    )?;
    load_and_verify_store_world_kernel(
        &compiled.elf_bytes,
        fn_name,
        &compiled.linked_text_blake3,
        label,
    )
}

fn embedded_canonical_payload(
    fn_name: &str,
    bytes: Vec<u8>,
    theorem: &str,
    requires_avx512bw: bool,
    max_admissible_len: u64,
) -> VerifiedKernelPayload {
    let text_blake3 = blake3_domain(PCC_TEXT_DOMAIN, &bytes);
    VerifiedKernelPayload {
        fn_name: fn_name.to_string(),
        text_bytes: bytes,
        text_blake3,
        ssa_blake3: None,
        loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
        proof_schema: format!("embedded_canonical_proved_bytes ({theorem})"),
        verified_axioms: Vec::new(),
        requires_avx512bw,
        max_admissible_len,
    }
}

fn load_or_default_extra_kernel(
    spec: &ExtraKernelDefaults<'_>,
) -> Result<VerifiedKernelPayload, PccElfError> {
    if let Some(p) = spec.path {
        let elf = std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading {} PCC ELF {}: {e}", spec.label, p.display()),
            )
        })?;
        let canonical_b3 = blake3_domain(PCC_TEXT_DOMAIN, spec.canonical_bytes);
        let expected = spec.expected_b3.unwrap_or(canonical_b3.as_str());
        load_and_verify_proved_extra_kernel(
            &elf,
            &ProvedExtraKernelSpec {
                fn_name: spec.fn_name,
                expected_text_blake3: expected,
                canonical_proved_bytes: spec.canonical_bytes,
                canonical_proof_theorem: spec.theorem,
                requires_avx512bw: spec.requires_avx512bw,
                max_admissible_len: spec.max_admissible_len,
                label: spec.label,
            },
        )
    } else {
        Ok(embedded_canonical_payload(
            spec.fn_name,
            spec.canonical_bytes.to_vec(),
            spec.theorem,
            spec.requires_avx512bw,
            spec.max_admissible_len,
        ))
    }
}

/// Builds, links, and post-link-audits the bare-metal **Noble OS** Ring-0 PVH microkernel ELF64
/// embedding all 9 PCC-verified Noble kernels alongside the 256-entry x86-64 IDT, monotonic
/// RDTSC timer, 9-SIP disjoint arena/capability table, Redox-style scheme bus (`tty:`, `sys:`,
/// `net:`, `kv:`, `proc:`, `blk:`, `fs:`, `exec:`, `mesh:`), the OS-3 dynamic PCC service loader,
/// the OS-4 UDP port `4242` multi-node mesh, and interactive serial + TCP port `2323` shell!
/// `guest_ip` (`--ip`) is baked per node so multiple Noble OS nodes can share one L2 segment.
pub fn run_build_noble_os(args: &BuildNobleOsArgs) -> Result<BuildUnikernelReceipt, PccElfError> {
    let guest_ip = args.guest_ip.unwrap_or_else(|| args.vmm.default_guest_ip());
    let gateway_ip = args
        .gateway_ip
        .unwrap_or_else(|| args.vmm.default_gateway_ip());

    let canonical_ri = emit_resp_index_avx512_text(10);
    let resp_index = if let Some(ref p) = args.resp_index_pcc_path {
        let elf = std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading resp-index PCC ELF {}: {e}", p.display()),
            )
        })?;
        let default_b3 = blake3_domain(PCC_TEXT_DOMAIN, &canonical_ri);
        let expected = args
            .resp_index_expected_blake3
            .as_deref()
            .unwrap_or(default_b3.as_str());
        load_and_verify_pcc_kernel(&elf, DEFAULT_RESP_INDEX_FN, expected, "RESP_INDEX")?
    } else {
        embedded_canonical_payload(
            DEFAULT_RESP_INDEX_FN,
            canonical_ri,
            "X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines",
            true,
            4_611_686_018_427_387_903,
        )
    };

    let canonical_fnv = emit_fnv1a_text(Fnv1aParams {
        offset_basis: FNV1A_STD_OFFSET_BASIS,
        prime: FNV1A_STD_PRIME,
    });
    let canonical_eq = emit_bytes_eq_avx512_text();
    let canonical_ck = emit_rfc1071_cksum_text();

    let fnv1a = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.fnv1a_pcc_path.as_deref(),
        expected_b3: args.fnv1a_expected_blake3.as_deref(),
        fn_name: DEFAULT_FNV1A_FN,
        canonical_bytes: &canonical_fnv,
        theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
        requires_avx512bw: false,
        max_admissible_len: 4_611_686_018_427_387_903,
        label: "FNV1A",
    })?;
    let bytes_eq = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.bytes_eq_pcc_path.as_deref(),
        expected_b3: args.bytes_eq_expected_blake3.as_deref(),
        fn_name: DEFAULT_BYTES_EQ_FN,
        canonical_bytes: &canonical_eq,
        theorem: "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
        requires_avx512bw: true,
        max_admissible_len: 4_611_686_018_427_387_903,
        label: "BYTES_EQ",
    })?;
    let cksum = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.cksum_pcc_path.as_deref(),
        expected_b3: args.cksum_expected_blake3.as_deref(),
        fn_name: DEFAULT_CKSUM_FN,
        canonical_bytes: &canonical_ck,
        theorem: "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
        requires_avx512bw: false,
        max_admissible_len: (1u64 << 30) - 1,
        label: "RFC1071_CKSUM",
    })?;
    let canonical_vc = emit_virtio_rx_consume_text();
    let canonical_vr = emit_virtio_rx_recycle_text();
    let canonical_tx_rec = emit_virtio_tx_reclaim_text();
    let canonical_tx_sub = emit_virtio_tx_submit_text();
    let virtio_consume = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_consume_pcc_path.as_deref(),
        expected_b3: args.virtio_consume_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_CONSUME_FN,
        canonical_bytes: &canonical_vc,
        theorem: "X86_64VirtioDmaSem.virtio_rx_consume_validate_sound",
        requires_avx512bw: false,
        max_admissible_len: 2048,
        label: "VIRTIO_RX_CONSUME",
    })?;
    let virtio_recycle = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_recycle_pcc_path.as_deref(),
        expected_b3: args.virtio_recycle_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_RECYCLE_FN,
        canonical_bytes: &canonical_vr,
        theorem: "X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_RX_RECYCLE",
    })?;
    let virtio_tx_reclaim = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_tx_reclaim_pcc_path.as_deref(),
        expected_b3: args.virtio_tx_reclaim_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN,
        canonical_bytes: &canonical_tx_rec,
        theorem: "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_TX_RECLAIM",
    })?;
    let virtio_tx_submit = load_or_default_extra_kernel(&ExtraKernelDefaults {
        path: args.virtio_tx_submit_pcc_path.as_deref(),
        expected_b3: args.virtio_tx_submit_expected_blake3.as_deref(),
        fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN,
        canonical_bytes: &canonical_tx_sub,
        theorem: "X86_64VirtioTxSem.virtio_tx_submit_avail_sound",
        requires_avx512bw: false,
        max_admissible_len: 256,
        label: "VIRTIO_TX_SUBMIT",
    })?;

    let resp_cmd_router = if let Some(ref p) = args.resp_cmd_router_pcc_path {
        let elf = std::fs::read(p).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!("failed reading resp-cmd-router ELF {}: {e}", p.display()),
            )
        })?;
        let expected = match args.resp_cmd_router_expected_blake3.as_deref() {
            Some(b3) => b3.to_string(),
            None => {
                let extracted = extract_elf_symbol_text(&elf, DEFAULT_RESP_CMD_ROUTER_FN)?;
                blake3_domain(PCC_TEXT_DOMAIN, &extracted.bytes)
            }
        };
        load_and_verify_store_world_kernel(
            &elf,
            DEFAULT_RESP_CMD_ROUTER_FN,
            &expected,
            "RESP_CMD_ROUTER",
        )?
    } else {
        let compiled = compile_store_world_ssa_with_sw_store(
            EMBEDDED_RESP_CMD_ROUTER_NSSA,
            Some(DEFAULT_RESP_CMD_ROUTER_FN),
            None,
        )
        .map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!(
                    "failed compiling embedded resp_cmd_router.nssa ({}: {})",
                    e.code, e.message
                ),
            )
        })?;
        let expected = args
            .resp_cmd_router_expected_blake3
            .as_deref()
            .unwrap_or(compiled.linked_text_blake3.as_str());
        load_and_verify_store_world_kernel(
            &compiled.elf_bytes,
            DEFAULT_RESP_CMD_ROUTER_FN,
            expected,
            "RESP_CMD_ROUTER",
        )?
    };

    let os_cap_arena = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_CAP_ARENA_NSSA,
        DEFAULT_OS_CAP_ARENA_FN,
        "OS_CAP_ARENA",
    )?;
    let os_linear_ring = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_LINEAR_RING_NSSA,
        DEFAULT_OS_LINEAR_RING_FN,
        "OS_LINEAR_RING",
    )?;
    let os_cafs_engine = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_CAFS_ENGINE_NSSA,
        DEFAULT_OS_CAFS_ENGINE_FN,
        "OS_CAFS_ENGINE",
    )?;
    let os_sip_exec = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_SIP_EXEC_NSSA,
        DEFAULT_OS_SIP_EXEC_FN,
        "OS_SIP_EXEC",
    )?;
    let os_mesh_proto = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_MESH_PROTO_NSSA,
        DEFAULT_OS_MESH_PROTO_FN,
        "OS_MESH_PROTO",
    )?;
    let os_net_frame = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_NET_FRAME_NSSA,
        DEFAULT_OS_NET_FRAME_FN,
        "OS_NET_FRAME",
    )?;
    let os_kv_engine = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_KV_ENGINE_NSSA,
        DEFAULT_OS_KV_ENGINE_FN,
        "OS_KV_ENGINE",
    )?;
    let os_virtio_blk_ring = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_VIRTIO_BLK_RING_NSSA,
        DEFAULT_OS_VIRTIO_BLK_RING_FN,
        "OS_VIRTIO_BLK_RING",
    )?;
    let os_shell_parse = compile_embedded_os_store_world_kernel(
        EMBEDDED_OS_SHELL_PARSE_NSSA,
        DEFAULT_OS_SHELL_PARSE_FN,
        "OS_SHELL_PARSE",
    )?;

    let payloads = UnikernelBuildPayloads {
        k1: None,
        k5: None,
        resp_index: Some(resp_index),
        fnv1a: Some(fnv1a),
        bytes_eq: Some(bytes_eq),
        cksum: Some(cksum),
        virtio_consume: Some(virtio_consume),
        virtio_recycle: Some(virtio_recycle),
        virtio_tx_reclaim: Some(virtio_tx_reclaim),
        virtio_tx_submit: Some(virtio_tx_submit),
        resp_cmd_router: Some(resp_cmd_router),
        pvh_tcp_arp_tx: None,
        os_cap_arena: Some(os_cap_arena),
        os_linear_ring: Some(os_linear_ring),
        os_cafs_engine: Some(os_cafs_engine),
        os_sip_exec: Some(os_sip_exec),
        os_mesh_proto: Some(os_mesh_proto),
        os_net_frame: Some(os_net_frame),
        os_kv_engine: Some(os_kv_engine),
        os_virtio_blk_ring: Some(os_virtio_blk_ring),
        os_shell_parse: Some(os_shell_parse),
    };

    build_unikernel_from_payloads(&BuildFromPayloadsCtx {
        payloads: &payloads,
        guest_ip,
        gateway_ip,
        output_path: &args.output_path,
        mode: UnikernelMode::NobleOs,
        diagnostic_mode: args.diagnostic_mode,
        clang_bin: &args.clang_bin,
        lld_bin: &args.lld_bin,
    })
}

fn build_unikernel_from_payloads(
    ctx: &BuildFromPayloadsCtx<'_>,
) -> Result<BuildUnikernelReceipt, PccElfError> {
    let payloads = ctx.payloads;
    let guest_ip = ctx.guest_ip;
    let gateway_ip = ctx.gateway_ip;
    let output_path = ctx.output_path;
    let mode = ctx.mode;
    let diagnostic_mode = ctx.diagnostic_mode;
    let clang_bin = ctx.clang_bin;
    let lld_bin = ctx.lld_bin;
    let k1 = payloads.k1.as_ref();
    let k5 = payloads.k5.as_ref();
    let resp_index = payloads.resp_index.as_ref();
    let fnv1a_kernel = payloads.fnv1a.as_ref();
    let bytes_eq_kernel = payloads.bytes_eq.as_ref();
    let cksum_kernel = payloads.cksum.as_ref();
    let virtio_consume_kernel = payloads.virtio_consume.as_ref();
    let virtio_recycle_kernel = payloads.virtio_recycle.as_ref();
    let virtio_tx_reclaim_kernel = payloads.virtio_tx_reclaim.as_ref();
    let virtio_tx_submit_kernel = payloads.virtio_tx_submit.as_ref();
    let resp_cmd_router_kernel = payloads.resp_cmd_router.as_ref();
    let pvh_tcp_arp_tx_kernel = payloads.pvh_tcp_arp_tx.as_ref();
    let os_cap_arena_kernel = payloads.os_cap_arena.as_ref();
    let os_linear_ring_kernel = payloads.os_linear_ring.as_ref();
    let os_cafs_engine_kernel = payloads.os_cafs_engine.as_ref();
    let os_sip_exec_kernel = payloads.os_sip_exec.as_ref();
    let os_mesh_proto_kernel = payloads.os_mesh_proto.as_ref();
    let os_net_frame_kernel = payloads.os_net_frame.as_ref();
    let os_kv_engine_kernel = payloads.os_kv_engine.as_ref();
    let os_virtio_blk_ring_kernel = payloads.os_virtio_blk_ring.as_ref();
    let os_shell_parse_kernel = payloads.os_shell_parse.as_ref();

    let eighteen_kernels = match (
        resp_index,
        fnv1a_kernel,
        bytes_eq_kernel,
        cksum_kernel,
        virtio_consume_kernel,
        virtio_recycle_kernel,
        virtio_tx_reclaim_kernel,
        virtio_tx_submit_kernel,
        resp_cmd_router_kernel,
        os_cap_arena_kernel,
        os_linear_ring_kernel,
        os_cafs_engine_kernel,
        os_sip_exec_kernel,
        os_mesh_proto_kernel,
        os_net_frame_kernel,
        os_kv_engine_kernel,
        os_virtio_blk_ring_kernel,
        os_shell_parse_kernel,
    ) {
        (
            Some(ri),
            Some(fnv),
            Some(eq),
            Some(ck),
            Some(vc),
            Some(vr),
            Some(tx_rec),
            Some(tx_sub),
            Some(rcr),
            Some(os_cap),
            Some(os_ring),
            Some(os_cafs),
            Some(os_sip),
            Some(os_mesh),
            Some(os_net),
            Some(os_kv),
            Some(os_blk),
            Some(os_shell),
        ) => Some(EighteenKernelBundle {
            base: NineKernelBundle {
                resp_index: ri,
                fnv1a: fnv,
                bytes_eq: eq,
                cksum: ck,
                virtio_consume: vc,
                virtio_recycle: vr,
                virtio_tx_reclaim: tx_rec,
                virtio_tx_submit: tx_sub,
                resp_cmd_router: rcr,
            },
            os_cap_arena: os_cap,
            os_linear_ring: os_ring,
            os_cafs_engine: os_cafs,
            os_sip_exec: os_sip,
            os_mesh_proto: os_mesh,
            os_net_frame: os_net,
            os_kv_engine: os_kv,
            os_virtio_blk_ring: os_blk,
            os_shell_parse: os_shell,
        }),
        _ => None,
    };

    let ten_kernels = if eighteen_kernels.is_none() {
        match (
            resp_index,
            fnv1a_kernel,
            bytes_eq_kernel,
            cksum_kernel,
            virtio_consume_kernel,
            virtio_recycle_kernel,
            virtio_tx_reclaim_kernel,
            virtio_tx_submit_kernel,
            resp_cmd_router_kernel,
            pvh_tcp_arp_tx_kernel,
        ) {
            (
                Some(ri),
                Some(fnv),
                Some(eq),
                Some(ck),
                Some(vc),
                Some(vr),
                Some(tx_rec),
                Some(tx_sub),
                Some(rcr),
                Some(tcp_arp_tx),
            ) => Some(TenKernelBundle {
                base: NineKernelBundle {
                    resp_index: ri,
                    fnv1a: fnv,
                    bytes_eq: eq,
                    cksum: ck,
                    virtio_consume: vc,
                    virtio_recycle: vr,
                    virtio_tx_reclaim: tx_rec,
                    virtio_tx_submit: tx_sub,
                    resp_cmd_router: rcr,
                },
                pvh_tcp_arp_tx: tcp_arp_tx,
            }),
            _ => None,
        }
    } else {
        None
    };

    let nine_kernels = if eighteen_kernels.is_none() && ten_kernels.is_none() {
        match (
            resp_index,
            fnv1a_kernel,
            bytes_eq_kernel,
            cksum_kernel,
            virtio_consume_kernel,
            virtio_recycle_kernel,
            virtio_tx_reclaim_kernel,
            virtio_tx_submit_kernel,
            resp_cmd_router_kernel,
        ) {
            (
                Some(ri),
                Some(fnv),
                Some(eq),
                Some(ck),
                Some(vc),
                Some(vr),
                Some(tx_rec),
                Some(tx_sub),
                Some(rcr),
            ) => Some(NineKernelBundle {
                resp_index: ri,
                fnv1a: fnv,
                bytes_eq: eq,
                cksum: ck,
                virtio_consume: vc,
                virtio_recycle: vr,
                virtio_tx_reclaim: tx_rec,
                virtio_tx_submit: tx_sub,
                resp_cmd_router: rcr,
            }),
            _ => None,
        }
    } else {
        None
    };

    let has_9_or_more =
        nine_kernels.is_some() || ten_kernels.is_some() || eighteen_kernels.is_some();

    let seven_kernels = if !has_9_or_more {
        match (
            resp_index,
            fnv1a_kernel,
            bytes_eq_kernel,
            cksum_kernel,
            virtio_consume_kernel,
            virtio_recycle_kernel,
            resp_cmd_router_kernel,
        ) {
            (Some(ri), Some(fnv), Some(eq), Some(ck), Some(vc), Some(vr), Some(rcr)) => {
                Some(SevenKernelBundle {
                    resp_index: ri,
                    fnv1a: fnv,
                    bytes_eq: eq,
                    cksum: ck,
                    virtio_consume: vc,
                    virtio_recycle: vr,
                    resp_cmd_router: rcr,
                })
            }
            _ => None,
        }
    } else {
        None
    };

    let six_kernels = if seven_kernels.is_none() && !has_9_or_more {
        match (
            resp_index,
            fnv1a_kernel,
            bytes_eq_kernel,
            cksum_kernel,
            virtio_consume_kernel,
            virtio_recycle_kernel,
        ) {
            (Some(ri), Some(fnv), Some(eq), Some(ck), Some(vc), Some(vr)) => {
                Some(SixKernelBundle {
                    resp_index: ri,
                    fnv1a: fnv,
                    bytes_eq: eq,
                    cksum: ck,
                    virtio_consume: vc,
                    virtio_recycle: vr,
                })
            }
            _ => None,
        }
    } else {
        None
    };

    let four_kernels = if six_kernels.is_none() && seven_kernels.is_none() && !has_9_or_more {
        match (resp_index, fnv1a_kernel, bytes_eq_kernel, cksum_kernel) {
            (Some(ri), Some(fnv), Some(eq), Some(ck)) => Some(FourKernelBundle {
                resp_index: ri,
                fnv1a: fnv,
                bytes_eq: eq,
                cksum: ck,
            }),
            _ => None,
        }
    } else {
        None
    };

    let build_dir = make_private_build_dir()?;
    let res = (|| -> Result<BuildUnikernelReceipt, PccElfError> {
        let boot_s = build_dir.join("boot.S");
        let payload_s = build_dir.join("verified_payload.S");
        let main_c = build_dir.join("unikernel.c");
        let cfg_h = build_dir.join("unikernel_config.h");
        let linker_ld = build_dir.join("linker.ld");

        let boot_o = build_dir.join("boot.o");
        let payload_o = build_dir.join("verified_payload.o");
        let main_o = build_dir.join("unikernel.o");
        let out_elf_tmp = build_dir.join("noble-unikernel.elf");

        std::fs::write(&boot_s, UNIKERNEL_BOOT_S).map_err(|e| {
            PccElfError::new("E_UNIKERNEL_BUILD_FAILED", format!("write boot.S: {e}"))
        })?;
        std::fs::write(
            &payload_s,
            generate_verified_payload_asm(&PayloadAsmParams {
                k1,
                k5,
                resp_index,
                four_kernels: four_kernels.as_ref(),
                six_kernels: six_kernels.as_ref(),
                seven_kernels: seven_kernels.as_ref(),
                nine_kernels: nine_kernels.as_ref(),
                ten_kernels: ten_kernels.as_ref(),
                eighteen_kernels: eighteen_kernels.as_ref(),
                diagnostic_mode,
            }),
        )
        .map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("write verified_payload.S: {e}"),
            )
        })?;
        std::fs::write(
            &cfg_h,
            generate_config_header(&ConfigHeaderParams {
                k1,
                k5,
                resp_index,
                four_kernels: four_kernels.as_ref(),
                six_kernels: six_kernels.as_ref(),
                seven_kernels: seven_kernels.as_ref(),
                nine_kernels: nine_kernels.as_ref(),
                ten_kernels: ten_kernels.as_ref(),
                eighteen_kernels: eighteen_kernels.as_ref(),
                guest_ip,
                gateway_ip,
                mode,
                diagnostic_mode,
            })?,
        )
        .map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("write unikernel_config.h: {e}"),
            )
        })?;
        std::fs::write(&main_c, UNIKERNEL_MAIN_C).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("write unikernel.c: {e}"),
            )
        })?;
        std::fs::write(&linker_ld, UNIKERNEL_LINKER_LD).map_err(|e| {
            PccElfError::new("E_UNIKERNEL_BUILD_FAILED", format!("write linker.ld: {e}"))
        })?;

        let net_h = build_dir.join("unikernel_net.h");
        let net_c = build_dir.join("unikernel_net.c");
        let net_o = build_dir.join("unikernel_net.o");
        let resp_h = build_dir.join("unikernel_resp.h");
        let resp_c = build_dir.join("unikernel_resp.c");
        let resp_o = build_dir.join("unikernel_resp.o");
        let os_h = build_dir.join("unikernel_os.h");
        let os_c = build_dir.join("unikernel_os.c");
        let os_o = build_dir.join("unikernel_os.o");
        let os_idt_s = build_dir.join("noble_os_idt.S");
        let os_idt_o = build_dir.join("noble_os_idt.o");
        let blk_h = build_dir.join("unikernel_blk.h");
        let blk_c = build_dir.join("unikernel_blk.c");
        let blk_o = build_dir.join("unikernel_blk.o");
        let mesh_h = build_dir.join("unikernel_mesh.h");
        let mesh_c = build_dir.join("unikernel_mesh.c");
        let mesh_o = build_dir.join("unikernel_mesh.o");

        if mode.uses_net_resp() {
            std::fs::write(&net_h, UNIKERNEL_NET_H).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_net.h: {e}"),
                )
            })?;
            std::fs::write(&net_c, UNIKERNEL_NET_C).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_net.c: {e}"),
                )
            })?;
            std::fs::write(&resp_h, UNIKERNEL_RESP_H).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_resp.h: {e}"),
                )
            })?;
            std::fs::write(&resp_c, UNIKERNEL_RESP_C).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_resp.c: {e}"),
                )
            })?;
        }

        if mode.is_noble_os() {
            std::fs::write(&os_h, NOBLE_OS_H).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_os.h: {e}"),
                )
            })?;
            std::fs::write(&os_c, NOBLE_OS_C).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_os.c: {e}"),
                )
            })?;
            std::fs::write(&os_idt_s, NOBLE_OS_IDT_ASM).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write noble_os_idt.S: {e}"),
                )
            })?;
            std::fs::write(&blk_h, NOBLE_BLK_H).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_blk.h: {e}"),
                )
            })?;
            std::fs::write(&blk_c, NOBLE_BLK_C).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_blk.c: {e}"),
                )
            })?;
            std::fs::write(&mesh_h, NOBLE_MESH_H).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_mesh.h: {e}"),
                )
            })?;
            std::fs::write(&mesh_c, NOBLE_MESH_C).map_err(|e| {
                PccElfError::new(
                    "E_UNIKERNEL_BUILD_FAILED",
                    format!("write unikernel_mesh.c: {e}"),
                )
            })?;
        }

        let boot_s_str = boot_s.to_string_lossy().to_string();
        let payload_s_str = payload_s.to_string_lossy().to_string();
        let main_c_str = main_c.to_string_lossy().to_string();
        let net_c_str = net_c.to_string_lossy().to_string();
        let resp_c_str = resp_c.to_string_lossy().to_string();
        let os_c_str = os_c.to_string_lossy().to_string();
        let os_idt_s_str = os_idt_s.to_string_lossy().to_string();
        let blk_c_str = blk_c.to_string_lossy().to_string();
        let mesh_c_str = mesh_c.to_string_lossy().to_string();
        let build_dir_str = build_dir.to_string_lossy().to_string();
        let boot_o_str = boot_o.to_string_lossy().to_string();
        let payload_o_str = payload_o.to_string_lossy().to_string();
        let main_o_str = main_o.to_string_lossy().to_string();
        let net_o_str = net_o.to_string_lossy().to_string();
        let resp_o_str = resp_o.to_string_lossy().to_string();
        let os_o_str = os_o.to_string_lossy().to_string();
        let os_idt_o_str = os_idt_o.to_string_lossy().to_string();
        let blk_o_str = blk_o.to_string_lossy().to_string();
        let mesh_o_str = mesh_o.to_string_lossy().to_string();
        let linker_ld_str = linker_ld.to_string_lossy().to_string();
        let out_elf_tmp_str = out_elf_tmp.to_string_lossy().to_string();

        // Assemble boot.S
        run_tool(
            clang_bin,
            &[
                "-ffreestanding",
                "-nostdlib",
                "-fno-pic",
                "-fno-pie",
                "-Wno-unused-command-line-argument",
                "-c",
                &boot_s_str,
                "-o",
                &boot_o_str,
            ],
            "clang(boot.S)",
        )?;

        // Assemble verified_payload.S (verbatim K1 & K5 verified AVX-512BW bytes!)
        run_tool(
            clang_bin,
            &[
                "-ffreestanding",
                "-nostdlib",
                "-fno-pic",
                "-fno-pie",
                "-Wno-unused-command-line-argument",
                "-c",
                &payload_s_str,
                "-o",
                &payload_o_str,
            ],
            "clang(verified_payload.S)",
        )?;

        let base_c_flags = [
            UNIKERNEL_C_OPT_FLAG,
            "-std=c11",
            "-ffreestanding",
            "-nostdlib",
            "-fno-builtin",
            "-fno-stack-protector",
            "-fno-asynchronous-unwind-tables",
            "-fno-unwind-tables",
            "-ffunction-sections",
            "-fdata-sections",
            "-U_FORTIFY_SOURCE",
            "-fno-pic",
            "-fno-pie",
            "-mcmodel=small",
            "-mno-red-zone",
            "-mno-mmx",
            "-mno-sse",
            "-mno-sse2",
            "-mno-avx",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-unused-command-line-argument",
        ];
        let mut freestanding_c_flags: Vec<&str> = base_c_flags.to_vec();
        freestanding_c_flags.extend(["-I", build_dir_str.as_str(), "-c"]);

        let mut recorded_cflags: Vec<String> =
            base_c_flags.iter().map(|s| (*s).to_string()).collect();

        // Compile unikernel.c (strict Ring-0 freestanding: no red-zone, no SSE/AVX in C harness)
        let enable_verified_kv_slab = mode.uses_net_resp() && !mode.is_noble_os() && has_9_or_more;
        let enable_verified_tcp_arp_tx = mode.uses_net_resp() && ten_kernels.is_some();
        let enable_verified_pvh_os_modules = mode.is_noble_os() && eighteen_kernels.is_some();

        let mut main_args: Vec<&str> = freestanding_c_flags.clone();
        if mode.is_noble_os() {
            main_args.push("-DNOBLE_OS_MODE");
            recorded_cflags.push("-DNOBLE_OS_MODE".to_string());
        }
        if enable_verified_kv_slab {
            main_args.push("-DNOBLE_VERIFIED_KV_SLAB");
        }
        if enable_verified_tcp_arp_tx {
            main_args.push("-DNOBLE_VERIFIED_TCP_ARP_TX");
            recorded_cflags.push("-DNOBLE_VERIFIED_TCP_ARP_TX".to_string());
        }
        main_args.extend([main_c_str.as_str(), "-o", main_o_str.as_str()]);
        run_tool(clang_bin, &main_args, "clang(unikernel.c)")?;

        let mut link_objs: Vec<&str> = vec![
            boot_o_str.as_str(),
            payload_o_str.as_str(),
            main_o_str.as_str(),
        ];

        let has_verified_cmd_router_only =
            mode.uses_net_resp() && (seven_kernels.is_some() || has_9_or_more);
        let has_verified_virtio_tx_only = mode.uses_net_resp() && has_9_or_more;

        if mode.uses_net_resp() {
            let mut net_args: Vec<&str> = freestanding_c_flags.clone();
            if four_kernels.is_some()
                || six_kernels.is_some()
                || seven_kernels.is_some()
                || has_9_or_more
            {
                net_args.push("-DNOBLE_VERIFIED_CKSUM_ONLY");
                recorded_cflags.push("-DNOBLE_VERIFIED_CKSUM_ONLY".to_string());
            }
            if six_kernels.is_some() || seven_kernels.is_some() || has_9_or_more {
                net_args.push("-DNOBLE_VERIFIED_VIRTIO_RX_ONLY");
                recorded_cflags.push("-DNOBLE_VERIFIED_VIRTIO_RX_ONLY".to_string());
            }
            if has_9_or_more {
                net_args.push("-DNOBLE_VERIFIED_VIRTIO_TX");
                recorded_cflags.push("-DNOBLE_VERIFIED_VIRTIO_TX".to_string());
            }
            if enable_verified_tcp_arp_tx {
                net_args.push("-DNOBLE_VERIFIED_TCP_ARP_TX");
            }
            if mode.is_noble_os() {
                net_args.push("-DNOBLE_OS_MODE");
            }
            net_args.extend([net_c_str.as_str(), "-o", net_o_str.as_str()]);
            run_tool(clang_bin, &net_args, "clang(unikernel_net.c)")?;

            let mut resp_args: Vec<&str> = freestanding_c_flags.clone();
            if four_kernels.is_some()
                || six_kernels.is_some()
                || seven_kernels.is_some()
                || has_9_or_more
            {
                resp_args.push("-DNOBLE_VERIFIED_KV_ONLY");
                recorded_cflags.push("-DNOBLE_VERIFIED_KV_ONLY".to_string());
            }
            if seven_kernels.is_some() || has_9_or_more {
                resp_args.push("-DNOBLE_VERIFIED_CMD_ROUTER");
                recorded_cflags.push("-DNOBLE_VERIFIED_CMD_ROUTER".to_string());
            }
            if has_9_or_more {
                resp_args.push("-DNOBLE_VERIFIED_VIRTIO_TX");
            }
            if enable_verified_kv_slab {
                resp_args.push("-DNOBLE_VERIFIED_KV_SLAB");
                recorded_cflags.push("-DNOBLE_VERIFIED_KV_SLAB".to_string());
            }
            if enable_verified_tcp_arp_tx {
                resp_args.push("-DNOBLE_VERIFIED_TCP_ARP_TX");
            }
            if mode.is_noble_os() {
                resp_args.push("-DNOBLE_OS_MODE");
            }
            resp_args.extend([resp_c_str.as_str(), "-o", resp_o_str.as_str()]);
            run_tool(clang_bin, &resp_args, "clang(unikernel_resp.c)")?;

            link_objs.push(net_o_str.as_str());
            link_objs.push(resp_o_str.as_str());
        }

        if mode.is_noble_os() {
            run_tool(
                clang_bin,
                &[
                    "-ffreestanding",
                    "-nostdlib",
                    "-fno-pic",
                    "-fno-pie",
                    "-Wno-unused-command-line-argument",
                    "-c",
                    &os_idt_s_str,
                    "-o",
                    &os_idt_o_str,
                ],
                "clang(noble_os_idt.S)",
            )?;

            let mut blk_args: Vec<&str> = freestanding_c_flags.clone();
            blk_args.push("-DNOBLE_OS_MODE");
            if enable_verified_pvh_os_modules {
                blk_args.push("-DNOBLE_VERIFIED_PDDB_AEAD");
                recorded_cflags.push("-DNOBLE_VERIFIED_PDDB_AEAD".to_string());
            }
            blk_args.extend([blk_c_str.as_str(), "-o", blk_o_str.as_str()]);
            run_tool(clang_bin, &blk_args, "clang(unikernel_blk.c)")?;

            let mut os_args: Vec<&str> = freestanding_c_flags.clone();
            os_args.push("-DNOBLE_OS_MODE");
            if enable_verified_pvh_os_modules {
                os_args.push("-DNOBLE_VERIFIED_PVH_NET_FRAME");
                recorded_cflags.push("-DNOBLE_VERIFIED_PVH_NET_FRAME".to_string());
            }
            os_args.extend([os_c_str.as_str(), "-o", os_o_str.as_str()]);
            run_tool(clang_bin, &os_args, "clang(unikernel_os.c)")?;

            let mut mesh_args: Vec<&str> = freestanding_c_flags.clone();
            mesh_args.push("-DNOBLE_OS_MODE");
            mesh_args.extend([mesh_c_str.as_str(), "-o", mesh_o_str.as_str()]);
            run_tool(clang_bin, &mesh_args, "clang(unikernel_mesh.c)")?;

            link_objs.push(os_idt_o_str.as_str());
            link_objs.push(blk_o_str.as_str());
            link_objs.push(os_o_str.as_str());
            link_objs.push(mesh_o_str.as_str());
        }

        // Link strict W^X PVH ELF64 with 4 KB segment alignment via ld.lld
        let mut lld_args: Vec<&str> = vec![
            "-m",
            "elf_x86_64",
            "-static",
            "-nostdlib",
            "--gc-sections",
            "--build-id=none",
            "-z",
            "max-page-size=4096",
            "-T",
            &linker_ld_str,
            "-o",
            &out_elf_tmp_str,
        ];
        lld_args.extend(link_objs);
        run_tool(lld_bin, &lld_args, "ld.lld(noble-unikernel.elf)")?;

        let elf_bytes = std::fs::read(&out_elf_tmp).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_BUILD_FAILED",
                format!("failed reading linked unikernel ELF: {e}"),
            )
        })?;

        // Post-link pure safe Rust ELF64 audit (PVH note, strict W^X, size cap, verified bytes!)
        let elf_audit = if let Some(ref ek18) = eighteen_kernels {
            validate_pvh_unikernel_elf_18slot(
                &elf_bytes,
                [
                    ek18.base.resp_index.text_bytes.as_slice(),
                    ek18.base.fnv1a.text_bytes.as_slice(),
                    ek18.base.bytes_eq.text_bytes.as_slice(),
                    ek18.base.cksum.text_bytes.as_slice(),
                    ek18.base.virtio_consume.text_bytes.as_slice(),
                    ek18.base.virtio_recycle.text_bytes.as_slice(),
                    ek18.base.virtio_tx_reclaim.text_bytes.as_slice(),
                    ek18.base.virtio_tx_submit.text_bytes.as_slice(),
                    ek18.base.resp_cmd_router.text_bytes.as_slice(),
                    ek18.os_cap_arena.text_bytes.as_slice(),
                    ek18.os_linear_ring.text_bytes.as_slice(),
                    ek18.os_cafs_engine.text_bytes.as_slice(),
                    ek18.os_sip_exec.text_bytes.as_slice(),
                    ek18.os_mesh_proto.text_bytes.as_slice(),
                    ek18.os_net_frame.text_bytes.as_slice(),
                    ek18.os_kv_engine.text_bytes.as_slice(),
                    ek18.os_virtio_blk_ring.text_bytes.as_slice(),
                    ek18.os_shell_parse.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else if let Some(ref tk) = ten_kernels {
            validate_pvh_unikernel_elf_10slot(
                &elf_bytes,
                [
                    tk.base.resp_index.text_bytes.as_slice(),
                    tk.base.fnv1a.text_bytes.as_slice(),
                    tk.base.bytes_eq.text_bytes.as_slice(),
                    tk.base.cksum.text_bytes.as_slice(),
                    tk.base.virtio_consume.text_bytes.as_slice(),
                    tk.base.virtio_recycle.text_bytes.as_slice(),
                    tk.base.virtio_tx_reclaim.text_bytes.as_slice(),
                    tk.base.virtio_tx_submit.text_bytes.as_slice(),
                    tk.base.resp_cmd_router.text_bytes.as_slice(),
                    tk.pvh_tcp_arp_tx.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else if let Some(ref nk) = nine_kernels {
            validate_pvh_unikernel_elf_9slot(
                &elf_bytes,
                [
                    nk.resp_index.text_bytes.as_slice(),
                    nk.fnv1a.text_bytes.as_slice(),
                    nk.bytes_eq.text_bytes.as_slice(),
                    nk.cksum.text_bytes.as_slice(),
                    nk.virtio_consume.text_bytes.as_slice(),
                    nk.virtio_recycle.text_bytes.as_slice(),
                    nk.virtio_tx_reclaim.text_bytes.as_slice(),
                    nk.virtio_tx_submit.text_bytes.as_slice(),
                    nk.resp_cmd_router.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else if let Some(ref svk) = seven_kernels {
            validate_pvh_unikernel_elf_7slot(
                &elf_bytes,
                [
                    svk.resp_index.text_bytes.as_slice(),
                    svk.fnv1a.text_bytes.as_slice(),
                    svk.bytes_eq.text_bytes.as_slice(),
                    svk.cksum.text_bytes.as_slice(),
                    svk.virtio_consume.text_bytes.as_slice(),
                    svk.virtio_recycle.text_bytes.as_slice(),
                    svk.resp_cmd_router.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else if let Some(ref sk) = six_kernels {
            validate_pvh_unikernel_elf_6slot(
                &elf_bytes,
                [
                    sk.resp_index.text_bytes.as_slice(),
                    sk.fnv1a.text_bytes.as_slice(),
                    sk.bytes_eq.text_bytes.as_slice(),
                    sk.cksum.text_bytes.as_slice(),
                    sk.virtio_consume.text_bytes.as_slice(),
                    sk.virtio_recycle.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else if let Some(ref fk) = four_kernels {
            validate_pvh_unikernel_elf_4slot(
                &elf_bytes,
                [
                    fk.resp_index.text_bytes.as_slice(),
                    fk.fnv1a.text_bytes.as_slice(),
                    fk.bytes_eq.text_bytes.as_slice(),
                    fk.cksum.text_bytes.as_slice(),
                ],
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        } else {
            let k1_ref = k1.expect("k1 present in 2-slot mode");
            let k5_ref = k5.expect("k5 present in 2-slot mode");
            let (expected_slot0, expected_slot1) = match resp_index {
                Some(ri) => (
                    Some(ri.text_bytes.as_slice()),
                    Some(k1_ref.text_bytes.as_slice()),
                ),
                None => (
                    Some(k1_ref.text_bytes.as_slice()),
                    Some(k5_ref.text_bytes.as_slice()),
                ),
            };
            validate_pvh_unikernel_elf_with_limit(
                &elf_bytes,
                expected_slot0,
                expected_slot1,
                diagnostic_mode,
                mode.max_elf_bytes(),
            )?
        };

        if let Some(parent) = output_path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|e| {
                    PccElfError::new(
                        "E_UNIKERNEL_IO",
                        format!("failed creating output dir {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        std::fs::write(output_path, &elf_bytes).map_err(|e| {
            PccElfError::new(
                "E_UNIKERNEL_IO",
                format!(
                    "failed writing unikernel ELF {}: {e}",
                    output_path.display()
                ),
            )
        })?;

        let verified_text_vaddr = elf_audit.verified_section_vaddr_hex.clone();
        let resp_cmd_router_vaddr = if has_9_or_more || seven_kernels.is_some() {
            Some(format!(
                "0x{:08x}",
                elf_audit.verified_section_vaddr + UNIKERNEL_VERIFIED_PAGE_BYTES as u64
            ))
        } else {
            None
        };
        let noble_os_pcc_engines = eighteen_kernels.as_ref().map(|ek18| {
            let base = elf_audit.verified_section_vaddr;
            let page = UNIKERNEL_VERIFIED_PAGE_BYTES as u64;
            vec![
                NobleOsPccEngineReceipt {
                    slot: 9,
                    engine: "os_cap_arena".to_string(),
                    fn_name: ek18.os_cap_arena.fn_name.clone(),
                    symbol: "noble_os_cap_arena_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 2 * page),
                    text_bytes: ek18.os_cap_arena.text_bytes.len(),
                    text_blake3: ek18.os_cap_arena.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 10,
                    engine: "os_linear_ring".to_string(),
                    fn_name: ek18.os_linear_ring.fn_name.clone(),
                    symbol: "noble_os_linear_ring_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 3 * page),
                    text_bytes: ek18.os_linear_ring.text_bytes.len(),
                    text_blake3: ek18.os_linear_ring.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 11,
                    engine: "os_cafs_engine".to_string(),
                    fn_name: ek18.os_cafs_engine.fn_name.clone(),
                    symbol: "noble_os_cafs_engine_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 4 * page),
                    text_bytes: ek18.os_cafs_engine.text_bytes.len(),
                    text_blake3: ek18.os_cafs_engine.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 12,
                    engine: "os_sip_exec".to_string(),
                    fn_name: ek18.os_sip_exec.fn_name.clone(),
                    symbol: "noble_os_sip_exec_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 5 * page),
                    text_bytes: ek18.os_sip_exec.text_bytes.len(),
                    text_blake3: ek18.os_sip_exec.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 13,
                    engine: "os_mesh_proto".to_string(),
                    fn_name: ek18.os_mesh_proto.fn_name.clone(),
                    symbol: "noble_os_mesh_proto_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 6 * page),
                    text_bytes: ek18.os_mesh_proto.text_bytes.len(),
                    text_blake3: ek18.os_mesh_proto.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 14,
                    engine: "os_net_frame".to_string(),
                    fn_name: ek18.os_net_frame.fn_name.clone(),
                    symbol: "noble_os_net_frame_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 7 * page),
                    text_bytes: ek18.os_net_frame.text_bytes.len(),
                    text_blake3: ek18.os_net_frame.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 15,
                    engine: "os_kv_engine".to_string(),
                    fn_name: ek18.os_kv_engine.fn_name.clone(),
                    symbol: "noble_os_kv_engine_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 8 * page),
                    text_bytes: ek18.os_kv_engine.text_bytes.len(),
                    text_blake3: ek18.os_kv_engine.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 16,
                    engine: "os_virtio_blk_ring".to_string(),
                    fn_name: ek18.os_virtio_blk_ring.fn_name.clone(),
                    symbol: "noble_os_virtio_blk_ring_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 9 * page),
                    text_bytes: ek18.os_virtio_blk_ring.text_bytes.len(),
                    text_blake3: ek18.os_virtio_blk_ring.text_blake3.clone(),
                },
                NobleOsPccEngineReceipt {
                    slot: 17,
                    engine: "os_shell_parse".to_string(),
                    fn_name: ek18.os_shell_parse.fn_name.clone(),
                    symbol: "noble_os_shell_parse_verified_rx".to_string(),
                    vaddr: format!("0x{:08x}", base + 10 * page),
                    text_bytes: ek18.os_shell_parse.text_bytes.len(),
                    text_blake3: ek18.os_shell_parse.text_blake3.clone(),
                },
            ]
        });
        let elf_text_section_bytes_diagnostic = elf_audit.elf_text_section_bytes_diagnostic;
        let c_text_section_bytes = elf_audit.elf_text_section_bytes_diagnostic;
        let verified_section_bytes = elf_audit.verified_section_size;
        let (verified_kernels_count, verified_total_text_bytes) =
            if let Some(ref ek18) = eighteen_kernels {
                (
                    18usize,
                    ek18.base.resp_index.text_bytes.len()
                        + ek18.base.fnv1a.text_bytes.len()
                        + ek18.base.bytes_eq.text_bytes.len()
                        + ek18.base.cksum.text_bytes.len()
                        + ek18.base.virtio_consume.text_bytes.len()
                        + ek18.base.virtio_recycle.text_bytes.len()
                        + ek18.base.virtio_tx_reclaim.text_bytes.len()
                        + ek18.base.virtio_tx_submit.text_bytes.len()
                        + ek18.base.resp_cmd_router.text_bytes.len()
                        + ek18.os_cap_arena.text_bytes.len()
                        + ek18.os_linear_ring.text_bytes.len()
                        + ek18.os_cafs_engine.text_bytes.len()
                        + ek18.os_sip_exec.text_bytes.len()
                        + ek18.os_mesh_proto.text_bytes.len()
                        + ek18.os_net_frame.text_bytes.len()
                        + ek18.os_kv_engine.text_bytes.len()
                        + ek18.os_virtio_blk_ring.text_bytes.len()
                        + ek18.os_shell_parse.text_bytes.len(),
                )
            } else if let Some(ref tk) = ten_kernels {
                (
                    10usize,
                    tk.base.resp_index.text_bytes.len()
                        + tk.base.fnv1a.text_bytes.len()
                        + tk.base.bytes_eq.text_bytes.len()
                        + tk.base.cksum.text_bytes.len()
                        + tk.base.virtio_consume.text_bytes.len()
                        + tk.base.virtio_recycle.text_bytes.len()
                        + tk.base.virtio_tx_reclaim.text_bytes.len()
                        + tk.base.virtio_tx_submit.text_bytes.len()
                        + tk.base.resp_cmd_router.text_bytes.len()
                        + tk.pvh_tcp_arp_tx.text_bytes.len(),
                )
            } else if let Some(ref nk) = nine_kernels {
                (
                    9usize,
                    nk.resp_index.text_bytes.len()
                        + nk.fnv1a.text_bytes.len()
                        + nk.bytes_eq.text_bytes.len()
                        + nk.cksum.text_bytes.len()
                        + nk.virtio_consume.text_bytes.len()
                        + nk.virtio_recycle.text_bytes.len()
                        + nk.virtio_tx_reclaim.text_bytes.len()
                        + nk.virtio_tx_submit.text_bytes.len()
                        + nk.resp_cmd_router.text_bytes.len(),
                )
            } else if let Some(ref svk) = seven_kernels {
                (
                    7usize,
                    svk.resp_index.text_bytes.len()
                        + svk.fnv1a.text_bytes.len()
                        + svk.bytes_eq.text_bytes.len()
                        + svk.cksum.text_bytes.len()
                        + svk.virtio_consume.text_bytes.len()
                        + svk.virtio_recycle.text_bytes.len()
                        + svk.resp_cmd_router.text_bytes.len(),
                )
            } else if let Some(ref sk) = six_kernels {
            (
                6usize,
                sk.resp_index.text_bytes.len()
                    + sk.fnv1a.text_bytes.len()
                    + sk.bytes_eq.text_bytes.len()
                    + sk.cksum.text_bytes.len()
                    + sk.virtio_consume.text_bytes.len()
                    + sk.virtio_recycle.text_bytes.len(),
            )
        } else if let Some(ref fk) = four_kernels {
            (
                4usize,
                fk.resp_index.text_bytes.len()
                    + fk.fnv1a.text_bytes.len()
                    + fk.bytes_eq.text_bytes.len()
                    + fk.cksum.text_bytes.len(),
            )
        } else if let Some(ri) = resp_index {
            (
                2usize,
                ri.text_bytes.len() + k1.map_or(0, |p| p.text_bytes.len()),
            )
        } else {
            (
                2usize,
                k1.map_or(0, |p| p.text_bytes.len())
                    + k5.map_or(0, |p| p.text_bytes.len()),
            )
        };
        let default_boot_attest = BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: elf_audit.pt_note_found && elf_audit.wx_segments_count == 0,
        };
        Ok(BuildUnikernelReceipt {
            status: "ok".to_string(),
            built: true,
            schema: if mode.is_noble_os() {
                "noble-os-pvh/v1".to_string()
            } else {
                "noble-pvh-unikernel/v1".to_string()
            },
            loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
            boot_attest_authority: default_boot_attest,
            mode: mode.as_str().to_string(),
            diagnostic_mode: diagnostic_mode.as_str().to_string(),
            output_path: output_path.display().to_string(),
            verified_text_vaddr,
            guest_ip: format_ipv4_octets(guest_ip),
            gateway_ip: format_ipv4_octets(gateway_ip),
            verified_kernels_count,
            verified_total_text_bytes,
            c_opt_flag: UNIKERNEL_C_OPT_FLAG.to_string(),
            cflags: recorded_cflags,
            c_text_section_bytes,
            verified_section_bytes,
            has_verified_cmd_router_only,
            has_verified_virtio_tx_only,
            elf_text_section_bytes_diagnostic,
            k1_fn_name: k1.map_or_else(String::new, |p| p.fn_name.clone()),
            k1_text_bytes: k1.map_or(0, |p| p.text_bytes.len()),
            k1_text_blake3: k1.map_or_else(String::new, |p| p.text_blake3.clone()),
            k1_ssa_blake3: k1
                .and_then(|p| p.ssa_blake3.clone())
                .unwrap_or_default(),
            k1_axioms: k1
                .map_or_else(Vec::new, |p| p.verified_axioms.clone()),
            k5_fn_name: k5.map_or_else(String::new, |p| p.fn_name.clone()),
            k5_text_bytes: k5.map_or(0, |p| p.text_bytes.len()),
            k5_text_blake3: k5.map_or_else(String::new, |p| p.text_blake3.clone()),
            k5_ssa_blake3: k5
                .and_then(|p| p.ssa_blake3.clone())
                .unwrap_or_default(),
            k5_axioms: k5
                .map_or_else(Vec::new, |p| p.verified_axioms.clone()),
            resp_index_fn_name: resp_index.map(|r| r.fn_name.clone()),
            resp_index_text_bytes: resp_index.map(|r| r.text_bytes.len()),
            resp_index_text_blake3: resp_index.map(|r| r.text_blake3.clone()),
            resp_index_ssa_blake3: resp_index.and_then(|r| r.ssa_blake3.clone()),
            resp_index_axioms: resp_index.map(|r| r.verified_axioms.clone()),
            fnv1a_fn_name: fnv1a_kernel.map(|r| r.fn_name.clone()),
            fnv1a_text_bytes: fnv1a_kernel.map(|r| r.text_bytes.len()),
            fnv1a_text_blake3: fnv1a_kernel.map(|r| r.text_blake3.clone()),
            bytes_eq_fn_name: bytes_eq_kernel.map(|r| r.fn_name.clone()),
            bytes_eq_text_bytes: bytes_eq_kernel.map(|r| r.text_bytes.len()),
            bytes_eq_text_blake3: bytes_eq_kernel.map(|r| r.text_blake3.clone()),
            cksum_fn_name: cksum_kernel.map(|r| r.fn_name.clone()),
            cksum_text_bytes: cksum_kernel.map(|r| r.text_bytes.len()),
            cksum_text_blake3: cksum_kernel.map(|r| r.text_blake3.clone()),
            virtio_consume_fn_name: virtio_consume_kernel.map(|r| r.fn_name.clone()),
            virtio_consume_text_bytes: virtio_consume_kernel.map(|r| r.text_bytes.len()),
            virtio_consume_text_blake3: virtio_consume_kernel
                .map(|r| r.text_blake3.clone()),
            virtio_recycle_fn_name: virtio_recycle_kernel.map(|r| r.fn_name.clone()),
            virtio_recycle_text_bytes: virtio_recycle_kernel.map(|r| r.text_bytes.len()),
            virtio_recycle_text_blake3: virtio_recycle_kernel
                .map(|r| r.text_blake3.clone()),
            virtio_tx_reclaim_fn_name: virtio_tx_reclaim_kernel.map(|r| r.fn_name.clone()),
            virtio_tx_reclaim_text_bytes: virtio_tx_reclaim_kernel
                .map(|r| r.text_bytes.len()),
            virtio_tx_reclaim_text_blake3: virtio_tx_reclaim_kernel
                .map(|r| r.text_blake3.clone()),
            virtio_tx_submit_fn_name: virtio_tx_submit_kernel.map(|r| r.fn_name.clone()),
            virtio_tx_submit_text_bytes: virtio_tx_submit_kernel
                .map(|r| r.text_bytes.len()),
            virtio_tx_submit_text_blake3: virtio_tx_submit_kernel
                .map(|r| r.text_blake3.clone()),
            resp_cmd_router_fn_name: resp_cmd_router_kernel.map(|r| r.fn_name.clone()),
            resp_cmd_router_vaddr,
            resp_cmd_router_text_len: resp_cmd_router_kernel.map(|r| r.text_bytes.len()),
            resp_cmd_router_text_blake3: resp_cmd_router_kernel
                .map(|r| r.text_blake3.clone()),
            noble_os_pcc_engines,
            elf_audit,
        })
    })();

    let _ = std::fs::remove_dir_all(&build_dir);
    res
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::avx2_emit::{
        emit_avx512_nibble_lut_text, package_pic_text_as_elf64_so, synthesize_avx512_nibble_lut,
    };
    use crate::pcc_mem::{embed_mem_pcc_note_in_elf, UnboundedLoopSpec};
    use crate::proof_scope::ProofScope;

    fn make_minimal_pvh_elf(p_flags_exec: u32, include_pvh_note: bool, note_type: u32) -> Vec<u8> {
        let mut buf = vec![0u8; 8192];
        // ELF64 header
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&0x0020_0000u64.to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        let phnum: u16 = if include_pvh_note { 2 } else { 1 };
        buf[56..58].copy_from_slice(&phnum.to_le_bytes());

        // PHDR 0: PT_LOAD at 0x0020_0000 (file offset 0x1000, size 0x1000)
        let ph0 = 64usize;
        buf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[ph0 + 4..ph0 + 8].copy_from_slice(&p_flags_exec.to_le_bytes());
        buf[ph0 + 8..ph0 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 16..ph0 + 24].copy_from_slice(&0x0020_0000u64.to_le_bytes());
        buf[ph0 + 24..ph0 + 32].copy_from_slice(&0x0020_0000u64.to_le_bytes());
        buf[ph0 + 32..ph0 + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 40..ph0 + 48].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 48..ph0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        if include_pvh_note {
            let note_off = 0x1800usize;
            buf[note_off..note_off + 4].copy_from_slice(&4u32.to_le_bytes());
            buf[note_off + 4..note_off + 8].copy_from_slice(&4u32.to_le_bytes());
            buf[note_off + 8..note_off + 12].copy_from_slice(&note_type.to_le_bytes());
            buf[note_off + 12..note_off + 16].copy_from_slice(b"Xen\0");
            buf[note_off + 16..note_off + 20].copy_from_slice(&0x0020_0000u32.to_le_bytes());

            let ph1 = 64 + 56;
            buf[ph1..ph1 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
            buf[ph1 + 4..ph1 + 8].copy_from_slice(&PF_R.to_le_bytes());
            buf[ph1 + 8..ph1 + 16].copy_from_slice(&(note_off as u64).to_le_bytes());
            buf[ph1 + 16..ph1 + 24].copy_from_slice(&0x0020_0800u64.to_le_bytes());
            buf[ph1 + 24..ph1 + 32].copy_from_slice(&0x0020_0800u64.to_le_bytes());
            buf[ph1 + 32..ph1 + 40].copy_from_slice(&20u64.to_le_bytes());
            buf[ph1 + 40..ph1 + 48].copy_from_slice(&20u64.to_le_bytes());
            buf[ph1 + 48..ph1 + 56].copy_from_slice(&4u64.to_le_bytes());
        }
        buf
    }

    fn make_synthetic_pcc_so(
        fn_name: &str,
        matched_bytes: &[u8],
        axioms: Vec<String>,
    ) -> (Vec<u8>, String) {
        let lut = synthesize_avx512_nibble_lut(matched_bytes).unwrap();
        let text = emit_avx512_nibble_lut_text(&lut);
        let raw_so = package_pic_text_as_elf64_so(fn_name, &text).unwrap();
        let text_b3 = blake3_domain(PCC_TEXT_DOMAIN, &text);
        let note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: fn_name.to_string(),
            text_bytes_hex: bytes_to_hex(&text),
            text_blake3: text_b3.clone(),
            ssa_source: format!("fn {fn_name}(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {{ ret 0 }}"),
            ssa_blake3: blake3_domain("noble-pcc-ssa/v1", fn_name.as_bytes()),
            bounded_lengths: vec![],
            max_unroll: 0,
            fuel: 0,
            writable_buf_params: vec!["%out_stats".to_string()],
            lean_version: "4.35.0".to_string(),
            verified_axioms: axioms,
            proof_cache_key: "test".to_string(),
            assurance_tier: "tier0-independent-kernel".to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::Unbounded {
                max_admissible_len: 4_611_686_018_427_387_903,
            }),
            unbounded_loop_spec: Some(UnboundedLoopSpec {
                loop_bound_param: "%n".to_string(),
                invariant_kind: "avx512_nibble_lut_scan".to_string(),
                max_admissible_len: 4_611_686_018_427_387_903,
                max_admissible_len_str: Some("4611686018427387903".to_string()),
                writable_words: 1,
            }),
            requires_avx2_popcnt: Some(false),
            requires_avx512bw: Some(true),
        };
        let pcc_so = embed_mem_pcc_note_in_elf(&raw_so, &note).unwrap();
        (pcc_so, text_b3)
    }

    #[test]
    fn pvh_elf_audit_accepts_valid_wx_and_xen_note() {
        let elf = make_minimal_pvh_elf(PF_R | PF_X, true, XEN_ELFNOTE_PHYS32_ENTRY);
        let audit = validate_pvh_unikernel_elf(&elf, None, None, UnikernelDiagnosticMode::Normal)
            .expect("valid PVH ELF must pass audit");
        assert!(audit.pt_note_found);
        assert_eq!(audit.pvh_phys32_entry, 0x0020_0000);
        assert_eq!(audit.wx_segments_count, 0);
        assert_eq!(audit.rx_segments_count, 1);
    }

    #[test]
    fn pvh_elf_audit_rejects_wx_segment_and_missing_pvh_note_and_oversized() {
        let wx_elf = make_minimal_pvh_elf(PF_R | PF_W | PF_X, true, XEN_ELFNOTE_PHYS32_ENTRY);
        let err = validate_pvh_unikernel_elf(&wx_elf, None, None, UnikernelDiagnosticMode::Normal)
            .unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_WX_SEGMENT");

        let no_note = make_minimal_pvh_elf(PF_R | PF_X, false, XEN_ELFNOTE_PHYS32_ENTRY);
        let err = validate_pvh_unikernel_elf(&no_note, None, None, UnikernelDiagnosticMode::Normal)
            .unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_MISSING_PVH_NOTE");

        let wrong_note = make_minimal_pvh_elf(PF_R | PF_X, true, 99);
        let err =
            validate_pvh_unikernel_elf(&wrong_note, None, None, UnikernelDiagnosticMode::Normal)
                .unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_MISSING_PVH_NOTE");

        let mut big = make_minimal_pvh_elf(PF_R | PF_X, true, XEN_ELFNOTE_PHYS32_ENTRY);
        big.resize(UNIKERNEL_MAX_ELF_BYTES, 0);
        let err = validate_pvh_unikernel_elf(&big, None, None, UnikernelDiagnosticMode::Normal)
            .unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_TOO_LARGE");
    }

    #[test]
    fn pcc_kernel_loader_rejects_tampered_text_missing_proof_and_bad_axioms() {
        let std_axioms = vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ];
        let (pcc_so, text_b3) =
            make_synthetic_pcc_so(DEFAULT_K1_FN, &[10, 13, 36, 42, 43, 45, 58], std_axioms.clone());

        // Positive: valid .pcc.so passes
        let loaded = load_and_verify_pcc_kernel(&pcc_so, DEFAULT_K1_FN, &text_b3, "K1").unwrap();
        assert_eq!(loaded.text_bytes.len(), 283);
        assert_eq!(loaded.text_blake3, text_b3);

        // Tamper 1 bit of the extracted .text inside the ELF -> E_UNIKERNEL_TEXT_HASH_MISMATCH!
        let extracted = extract_elf_symbol_text(&pcc_so, DEFAULT_K1_FN).unwrap();
        let mut tampered = pcc_so.clone();
        tampered[extracted.file_offset as usize] ^= 0x01;
        let err =
            load_and_verify_pcc_kernel(&tampered, DEFAULT_K1_FN, &text_b3, "K1").unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_TEXT_HASH_MISMATCH");

        // Unproved raw .so (missing .note.noble.proof) -> E_UNIKERNEL_UNVERIFIED_PAYLOAD!
        let lut = synthesize_avx512_nibble_lut(&[10, 13, 36, 42, 43, 45, 58]).unwrap();
        let raw_so =
            package_pic_text_as_elf64_so(DEFAULT_K1_FN, &emit_avx512_nibble_lut_text(&lut))
                .unwrap();
        let err = load_and_verify_pcc_kernel(&raw_so, DEFAULT_K1_FN, &text_b3, "K1").unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_UNVERIFIED_PAYLOAD");

        // Non-standard axiom (`sorryAx`) -> E_UNIKERNEL_UNVERIFIED_PAYLOAD!
        let (bad_ax_so, bad_ax_b3) = make_synthetic_pcc_so(
            DEFAULT_K1_FN,
            &[10, 13, 36, 42, 43, 45, 58],
            vec!["propext".to_string(), "sorryAx".to_string()],
        );
        let err =
            load_and_verify_pcc_kernel(&bad_ax_so, DEFAULT_K1_FN, &bad_ax_b3, "K1").unwrap_err();
        assert_eq!(err.code, "E_UNIKERNEL_UNVERIFIED_PAYLOAD");
    }

    #[test]
    fn build_unikernel_end_to_end_produces_compact_wx_pvh_elf() {
        let clang = PathBuf::from(DEFAULT_CLANG_BIN);
        let lld = PathBuf::from(DEFAULT_LLD_BIN);
        if !clang.exists() || !lld.exists() {
            return;
        }
        let std_axioms = vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ];
        let (k1_so, k1_b3) =
            make_synthetic_pcc_so(DEFAULT_K1_FN, &[10, 13, 36, 42, 43, 45, 58], std_axioms.clone());
        let (k5_so, k5_b3) = make_synthetic_pcc_so(
            DEFAULT_K5_FN,
            &[36, 65, 90, 126, 194, 240, 255],
            std_axioms,
        );

        let dir = make_private_build_dir().unwrap();
        let k1_path = dir.join("k1.pcc.so");
        let k5_path = dir.join("k5.pcc.so");
        let out_path = dir.join("noble-unikernel.elf");
        std::fs::write(&k1_path, &k1_so).unwrap();
        std::fs::write(&k5_path, &k5_so).unwrap();

        let receipt = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: Some(k1_path.clone()),
            k1_expected_blake3: Some(k1_b3.clone()),
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: Some(k5_path.clone()),
            k5_expected_blake3: Some(k5_b3.clone()),
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: None,
            resp_index_expected_blake3: None,
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: None,
            fnv1a_expected_blake3: None,
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: None,
            bytes_eq_expected_blake3: None,
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: None,
            cksum_expected_blake3: None,
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: None,
            virtio_consume_expected_blake3: None,
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: None,
            virtio_recycle_expected_blake3: None,
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: None,
            resp_cmd_router_expected_blake3: None,
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: DEFAULT_GUEST_IP,
            gateway_ip: DEFAULT_GATEWAY_IP,
            output_path: out_path.clone(),
            mode: UnikernelMode::SelfTest,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang.clone(),
            lld_bin: lld.clone(),
        })
        .expect("build-unikernel selftest must succeed");

        assert!(receipt.built);
        assert_eq!(receipt.mode, "selftest");
        assert_eq!(receipt.verified_text_vaddr, receipt.elf_audit.verified_section_vaddr_hex);
        assert!(receipt.elf_audit.elf_size_bytes < UNIKERNEL_MAX_ELF_BYTES);
        assert_eq!(receipt.elf_audit.wx_segments_count, 0);
        assert!(receipt.elf_audit.pt_note_found);
        assert!(receipt.elf_audit.verified_k1_exact_match);
        assert!(receipt.elf_audit.verified_k5_exact_match);
        assert_eq!(receipt.k1_text_blake3, k1_b3);
        assert_eq!(receipt.k5_text_blake3, k5_b3);

        // Also test --mode resp-server builds compact (< 80 KB), strict W^X PVH ELF64!
        let resp_out_path = dir.join("noble-resp-unikernel.elf");
        let resp_receipt = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: Some(k1_path),
            k1_expected_blake3: Some(k1_b3.clone()),
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: Some(k5_path),
            k5_expected_blake3: Some(k5_b3.clone()),
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: None,
            resp_index_expected_blake3: None,
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: None,
            fnv1a_expected_blake3: None,
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: None,
            bytes_eq_expected_blake3: None,
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: None,
            cksum_expected_blake3: None,
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: None,
            virtio_consume_expected_blake3: None,
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: None,
            virtio_recycle_expected_blake3: None,
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: None,
            resp_cmd_router_expected_blake3: None,
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: [172, 16, 2, 54],
            gateway_ip: [172, 16, 2, 1],
            output_path: resp_out_path,
            mode: UnikernelMode::RespServer,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang.clone(),
            lld_bin: lld.clone(),
        })
        .expect("build-unikernel resp-server must succeed");

        assert!(resp_receipt.built);
        assert_eq!(resp_receipt.mode, "resp-server");
        assert_eq!(resp_receipt.guest_ip, "172.16.2.54");
        assert_eq!(resp_receipt.gateway_ip, "172.16.2.1");
        assert!(resp_receipt.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
        assert_eq!(resp_receipt.elf_audit.wx_segments_count, 0);
        assert!(resp_receipt.elf_audit.pt_note_found);
        assert!(resp_receipt.elf_audit.verified_k1_exact_match);
        assert!(resp_receipt.elf_audit.verified_k5_exact_match);
        assert_eq!(resp_receipt.k1_text_blake3, k1_b3);
        assert_eq!(resp_receipt.k5_text_blake3, k5_b3);

        // Also test 4-kernel resp-server build (4 x 1,024 B slots in 4 KB RX .text.noble_verified)!
        let ri_bytes = crate::avx2_emit::emit_resp_index_avx512_text(10);
        let ri_raw = package_pic_text_as_elf64_so(DEFAULT_RESP_INDEX_FN, &ri_bytes).unwrap();
        let ri_b3 = blake3_domain(PCC_TEXT_DOMAIN, &ri_bytes);
        let ri_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            text_bytes_hex: bytes_to_hex(&ri_bytes),
            text_blake3: ri_b3.clone(),
            ssa_source: "fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 { ret 0 }".to_string(),
            ssa_blake3: blake3_domain("noble-pcc-ssa/v1", b"resp_index_lf"),
            bounded_lengths: vec![],
            max_unroll: 0,
            fuel: 0,
            writable_buf_params: vec!["%out_offsets".to_string()],
            lean_version: "4.35.0".to_string(),
            verified_axioms: vec![
                "propext".to_string(),
                "Classical.choice".to_string(),
                "Quot.sound".to_string(),
            ],
            proof_cache_key: "test-4kern".to_string(),
            assurance_tier: "tier0-independent-kernel".to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::Unbounded {
                max_admissible_len: 4_611_686_018_427_387_903,
            }),
            unbounded_loop_spec: Some(UnboundedLoopSpec {
                loop_bound_param: "%n".to_string(),
                invariant_kind: "x86_64_avx512_bmi_resp_index_pure_kernel_v1".to_string(),
                max_admissible_len: 4_611_686_018_427_387_903,
                max_admissible_len_str: Some("4611686018427387903".to_string()),
                writable_words: 1,
            }),
            requires_avx2_popcnt: Some(false),
            requires_avx512bw: Some(true),
        };
        let ri_pcc_so = embed_mem_pcc_note_in_elf(&ri_raw, &ri_note).unwrap();
        let fnv_bytes = emit_fnv1a_text(Fnv1aParams {
            offset_basis: FNV1A_STD_OFFSET_BASIS,
            prime: FNV1A_STD_PRIME,
        });
        let fnv_so = package_pic_text_as_elf64_so(DEFAULT_FNV1A_FN, &fnv_bytes).unwrap();
        let fnv_b3 = blake3_domain(PCC_TEXT_DOMAIN, &fnv_bytes);
        let eq_bytes = emit_bytes_eq_avx512_text();
        let eq_so = package_pic_text_as_elf64_so(DEFAULT_BYTES_EQ_FN, &eq_bytes).unwrap();
        let eq_b3 = blake3_domain(PCC_TEXT_DOMAIN, &eq_bytes);
        let ck_bytes = emit_rfc1071_cksum_text();
        let ck_so = package_pic_text_as_elf64_so(DEFAULT_CKSUM_FN, &ck_bytes).unwrap();
        let ck_b3 = blake3_domain(PCC_TEXT_DOMAIN, &ck_bytes);

        let ri_path = dir.join("resp_index.pcc.so");
        let fnv_path = dir.join("fnv1a.so");
        let eq_path = dir.join("bytes_eq.so");
        let ck_path = dir.join("cksum.so");
        let out4_path = dir.join("noble-4kernel.elf");
        std::fs::write(&ri_path, &ri_pcc_so).unwrap();
        std::fs::write(&fnv_path, &fnv_so).unwrap();
        std::fs::write(&eq_path, &eq_so).unwrap();
        std::fs::write(&ck_path, &ck_so).unwrap();

        let rec4 = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: None,
            k1_expected_blake3: None,
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: None,
            k5_expected_blake3: None,
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: Some(ri_path.clone()),
            resp_index_expected_blake3: Some(ri_b3.clone()),
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: Some(fnv_path.clone()),
            fnv1a_expected_blake3: Some(fnv_b3.clone()),
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: Some(eq_path.clone()),
            bytes_eq_expected_blake3: Some(eq_b3.clone()),
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: Some(ck_path.clone()),
            cksum_expected_blake3: Some(ck_b3.clone()),
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: None,
            virtio_consume_expected_blake3: None,
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: None,
            virtio_recycle_expected_blake3: None,
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: None,
            resp_cmd_router_expected_blake3: None,
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: [172, 16, 2, 54],
            gateway_ip: [172, 16, 2, 1],
            output_path: out4_path,
            mode: UnikernelMode::RespServer,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang.clone(),
            lld_bin: lld.clone(),
        })
        .expect("build-unikernel 4-kernel resp-server must succeed");

        assert!(rec4.built);
        assert_eq!(rec4.loader_verification_role, "byte_integrity_and_hash_checked");
        assert_eq!(rec4.verified_kernels_count, 4);
        assert_eq!(rec4.verified_total_text_bytes, 191 + 47 + 134 + 215);
        assert_eq!(rec4.elf_audit.verified_4slot_exact_match, Some([true, true, true, true]));
        assert!(rec4.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
        assert_eq!(rec4.elf_audit.wx_segments_count, 0);
        assert!(rec4.elf_text_section_bytes_diagnostic > 0);
        assert_eq!(rec4.fnv1a_text_blake3.as_deref(), Some(fnv_b3.as_str()));
        assert_eq!(rec4.bytes_eq_text_blake3.as_deref(), Some(eq_b3.as_str()));
        assert_eq!(rec4.cksum_text_blake3.as_deref(), Some(ck_b3.as_str()));

        // Also test 6-kernel resp-server build (6 x 512 B slots + 1,024 B INT3 pad in 4 KB RX page)!
        let vc_bytes = emit_virtio_rx_consume_text();
        let vr_bytes = emit_virtio_rx_recycle_text();
        let vc_so = package_pic_text_as_elf64_so(DEFAULT_VIRTIO_CONSUME_FN, &vc_bytes).unwrap();
        let vc_b3 = blake3_domain(PCC_TEXT_DOMAIN, &vc_bytes);
        let vr_so = package_pic_text_as_elf64_so(DEFAULT_VIRTIO_RECYCLE_FN, &vr_bytes).unwrap();
        let vr_b3 = blake3_domain(PCC_TEXT_DOMAIN, &vr_bytes);
        let vc_path = dir.join("virtio_consume.so");
        let vr_path = dir.join("virtio_recycle.so");
        let out6_path = dir.join("noble-6kernel.elf");
        std::fs::write(&vc_path, &vc_so).unwrap();
        std::fs::write(&vr_path, &vr_so).unwrap();

        let rec6 = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: None,
            k1_expected_blake3: None,
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: None,
            k5_expected_blake3: None,
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: Some(ri_path.clone()),
            resp_index_expected_blake3: Some(ri_b3.clone()),
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: Some(fnv_path.clone()),
            fnv1a_expected_blake3: Some(fnv_b3.clone()),
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: Some(eq_path.clone()),
            bytes_eq_expected_blake3: Some(eq_b3.clone()),
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: Some(ck_path.clone()),
            cksum_expected_blake3: Some(ck_b3.clone()),
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: Some(vc_path.clone()),
            virtio_consume_expected_blake3: Some(vc_b3.clone()),
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: Some(vr_path.clone()),
            virtio_recycle_expected_blake3: Some(vr_b3.clone()),
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: None,
            resp_cmd_router_expected_blake3: None,
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: [172, 16, 2, 54],
            gateway_ip: [172, 16, 2, 1],
            output_path: out6_path,
            mode: UnikernelMode::RespServer,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang.clone(),
            lld_bin: lld.clone(),
        })
        .expect("build-unikernel 6-kernel resp-server must succeed");

        assert!(rec6.built);
        assert_eq!(rec6.loader_verification_role, "byte_integrity_and_hash_checked");
        assert_eq!(rec6.verified_kernels_count, 6);
        assert_eq!(rec6.verified_total_text_bytes, 191 + 47 + 134 + 215 + 119 + 84);
        assert_eq!(
            rec6.elf_audit.verified_6slot_exact_match,
            Some([true, true, true, true, true, true])
        );
        assert!(rec6.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
        assert_eq!(rec6.elf_audit.wx_segments_count, 0);
        assert!(
            rec6.elf_text_section_bytes_diagnostic < rec4.elf_text_section_bytes_diagnostic,
            "6-kernel diagnostic .text ({}) must strictly decrease vs 4-kernel ({})",
            rec6.elf_text_section_bytes_diagnostic,
            rec4.elf_text_section_bytes_diagnostic
        );
        assert_eq!(rec6.virtio_consume_text_blake3.as_deref(), Some(vc_b3.as_str()));
        assert_eq!(rec6.virtio_recycle_text_blake3.as_deref(), Some(vr_b3.as_str()));

        // Also test 7-kernel resp-server build (2-page 8,192 B RX .text.noble_verified with StoreWorld Slot 6)!
        let rcr_bytes = vec![0x90u8; 3984];
        let rcr_so = package_pic_text_as_elf64_so(DEFAULT_RESP_CMD_ROUTER_FN, &rcr_bytes).unwrap();
        let rcr_b3 = blake3_domain(PCC_TEXT_DOMAIN, &rcr_bytes);
        let rcr_path = dir.join("resp_cmd_router.so");
        let out7_path = dir.join("noble-7kernel.elf");
        std::fs::write(&rcr_path, &rcr_so).unwrap();

        let rec7 = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: None,
            k1_expected_blake3: None,
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: None,
            k5_expected_blake3: None,
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: Some(ri_path.clone()),
            resp_index_expected_blake3: Some(ri_b3.clone()),
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: Some(fnv_path.clone()),
            fnv1a_expected_blake3: Some(fnv_b3.clone()),
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: Some(eq_path.clone()),
            bytes_eq_expected_blake3: Some(eq_b3.clone()),
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: Some(ck_path.clone()),
            cksum_expected_blake3: Some(ck_b3.clone()),
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: Some(vc_path.clone()),
            virtio_consume_expected_blake3: Some(vc_b3.clone()),
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: Some(vr_path.clone()),
            virtio_recycle_expected_blake3: Some(vr_b3.clone()),
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: Some(rcr_path.clone()),
            resp_cmd_router_expected_blake3: Some(rcr_b3.clone()),
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: [172, 16, 2, 54],
            gateway_ip: [172, 16, 2, 1],
            output_path: out7_path,
            mode: UnikernelMode::RespServer,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang.clone(),
            lld_bin: lld.clone(),
        })
        .expect("build-unikernel 7-kernel resp-server must succeed");

        assert!(rec7.built);
        assert_eq!(rec7.verified_kernels_count, 7);
        assert_eq!(rec7.verified_total_text_bytes, 790 + 3984);
        assert_eq!(rec7.elf_audit.verified_section_size, 8192);
        assert_eq!(
            rec7.elf_audit.verified_7slot_exact_match,
            Some([true, true, true, true, true, true, true])
        );
        assert_eq!(rec7.resp_cmd_router_text_len, Some(3984));
        assert_eq!(rec7.resp_cmd_router_text_blake3.as_deref(), Some(rcr_b3.as_str()));
        assert!(rec7.resp_cmd_router_vaddr.is_some());
        assert!(rec7.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
        assert_eq!(rec7.elf_audit.wx_segments_count, 0);
        assert_eq!(rec6.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
        assert_eq!(rec7.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
        assert!(!rec6.has_verified_cmd_router_only);
        assert!(rec7.has_verified_cmd_router_only);
        assert!(!rec7.has_verified_virtio_tx_only);
        assert!(rec7.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_CMD_ROUTER"));
        assert!(!rec6.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_CMD_ROUTER"));
        assert_eq!(rec6.verified_section_bytes, 4096);
        assert_eq!(rec7.verified_section_bytes, 8192);
        eprintln!(
            "EQUAL_FLAG_O2_UNIT_TEST: rec6.c_text_section_bytes={} rec7.c_text_section_bytes={} delta={}",
            rec6.c_text_section_bytes,
            rec7.c_text_section_bytes,
            rec7.c_text_section_bytes as i64 - rec6.c_text_section_bytes as i64
        );
        assert!(
            rec7.c_text_section_bytes < rec6.c_text_section_bytes,
            "7-kernel equal-flag -O2 .text ({}) must strictly decrease vs 6-kernel ({})",
            rec7.c_text_section_bytes,
            rec6.c_text_section_bytes
        );
        assert!(
            rec7.c_text_section_bytes < 45056,
            "7-kernel equal-flag -O2 .text ({}) must drop strictly below 45,056 B (11 x 4,096 B) to reclaim 1 page",
            rec7.c_text_section_bytes
        );

        // Also test 9-kernel resp-server build (2-page 8,192 B RX .text.noble_verified:
        // Slots 0..7 = 8 leaf kernels on Page 0 [4,096 B exact] + Slot 8 = resp_cmd_router on Page 1)!
        let tx_rec_bytes = emit_virtio_tx_reclaim_text();
        let tx_sub_bytes = emit_virtio_tx_submit_text();
        let tx_rec_so =
            package_pic_text_as_elf64_so(DEFAULT_VIRTIO_TX_RECLAIM_FN, &tx_rec_bytes).unwrap();
        let tx_rec_b3 = blake3_domain(PCC_TEXT_DOMAIN, &tx_rec_bytes);
        let tx_sub_so =
            package_pic_text_as_elf64_so(DEFAULT_VIRTIO_TX_SUBMIT_FN, &tx_sub_bytes).unwrap();
        let tx_sub_b3 = blake3_domain(PCC_TEXT_DOMAIN, &tx_sub_bytes);
        let tx_rec_path = dir.join("virtio_tx_reclaim.so");
        let tx_sub_path = dir.join("virtio_tx_submit.so");
        let out9_path = dir.join("noble-9kernel.elf");
        std::fs::write(&tx_rec_path, &tx_rec_so).unwrap();
        std::fs::write(&tx_sub_path, &tx_sub_so).unwrap();

        let rec9 = run_build_unikernel(&BuildUnikernelArgs {
            k1_pcc_path: None,
            k1_expected_blake3: None,
            k1_fn_name: DEFAULT_K1_FN.to_string(),
            k5_pcc_path: None,
            k5_expected_blake3: None,
            k5_fn_name: DEFAULT_K5_FN.to_string(),
            resp_index_pcc_path: Some(ri_path.clone()),
            resp_index_expected_blake3: Some(ri_b3.clone()),
            resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
            fnv1a_pcc_path: Some(fnv_path.clone()),
            fnv1a_expected_blake3: Some(fnv_b3.clone()),
            fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
            bytes_eq_pcc_path: Some(eq_path.clone()),
            bytes_eq_expected_blake3: Some(eq_b3.clone()),
            bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
            cksum_pcc_path: Some(ck_path.clone()),
            cksum_expected_blake3: Some(ck_b3.clone()),
            cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
            virtio_consume_pcc_path: Some(vc_path.clone()),
            virtio_consume_expected_blake3: Some(vc_b3.clone()),
            virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
            virtio_recycle_pcc_path: Some(vr_path),
            virtio_recycle_expected_blake3: Some(vr_b3),
            virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
            virtio_tx_reclaim_pcc_path: Some(tx_rec_path),
            virtio_tx_reclaim_expected_blake3: Some(tx_rec_b3.clone()),
            virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
            virtio_tx_submit_pcc_path: Some(tx_sub_path),
            virtio_tx_submit_expected_blake3: Some(tx_sub_b3.clone()),
            virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
            resp_cmd_router_pcc_path: Some(rcr_path),
            resp_cmd_router_expected_blake3: Some(rcr_b3.clone()),
            resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
            guest_ip: [172, 16, 2, 54],
            gateway_ip: [172, 16, 2, 1],
            output_path: out9_path,
            mode: UnikernelMode::RespServer,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang,
            lld_bin: lld,
        })
        .expect("build-unikernel 9-kernel resp-server must succeed");

        assert!(rec9.built);
        assert_eq!(rec9.verified_kernels_count, 9);
        assert_eq!(rec9.verified_total_text_bytes, 4774 + 96 + 84);
        assert_eq!(rec9.elf_audit.verified_section_size, 8192);
        assert_eq!(
            rec9.elf_audit.verified_9slot_exact_match,
            Some([true, true, true, true, true, true, true, true, true])
        );
        assert_eq!(rec9.virtio_tx_reclaim_text_bytes, Some(96));
        assert_eq!(rec9.virtio_tx_reclaim_text_blake3.as_deref(), Some(tx_rec_b3.as_str()));
        assert_eq!(rec9.virtio_tx_submit_text_bytes, Some(84));
        assert_eq!(rec9.virtio_tx_submit_text_blake3.as_deref(), Some(tx_sub_b3.as_str()));
        assert_eq!(rec9.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
        assert!(rec9.has_verified_cmd_router_only);
        assert!(rec9.has_verified_virtio_tx_only);
        assert!(rec9.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_VIRTIO_TX"));
        assert!(rec9.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
        assert_eq!(rec9.elf_audit.wx_segments_count, 0);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn proved_extra_kernel_loader_rejects_forged_note_with_noncanonical_bytes_and_reports_honest_role()
    {
        let canonical_fnv = emit_fnv1a_text(Fnv1aParams {
            offset_basis: FNV1A_STD_OFFSET_BASIS,
            prime: FNV1A_STD_PRIME,
        });
        let canonical_b3 = blake3_domain(PCC_TEXT_DOMAIN, &canonical_fnv);

        // 1. Positive (no note): canonical bytes match -> accepted with honest role, no fake ssa_blake3/axioms
        let raw_so = package_pic_text_as_elf64_so(DEFAULT_FNV1A_FN, &canonical_fnv).unwrap();
        let loaded = load_and_verify_proved_extra_kernel(
            &raw_so,
            &ProvedExtraKernelSpec {
                fn_name: DEFAULT_FNV1A_FN,
                expected_text_blake3: &canonical_b3,
                canonical_proved_bytes: &canonical_fnv,
                canonical_proof_theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                requires_avx512bw: false,
                max_admissible_len: 4_611_686_018_427_387_903,
                label: "FNV1A",
            },
        )
        .expect("canonical FNV1a without note must succeed");
        assert_eq!(loaded.loader_verification_role, "byte_integrity_and_hash_checked");
        assert_eq!(loaded.ssa_blake3, None);
        assert!(loaded.verified_axioms.is_empty());

        // 2. Negative control: forged non-canonical bytes + self-declared valid `.note.noble.proof` v3!
        //    MUST NEVER bypass the canonical proved-bytes check!
        let mut forged_bytes = canonical_fnv.clone();
        forged_bytes[0] ^= 0x01;
        let forged_b3 = blake3_domain(PCC_TEXT_DOMAIN, &forged_bytes);
        let forged_raw_so =
            package_pic_text_as_elf64_so(DEFAULT_FNV1A_FN, &forged_bytes).unwrap();
        let forged_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: DEFAULT_FNV1A_FN.to_string(),
            text_bytes_hex: bytes_to_hex(&forged_bytes),
            text_blake3: forged_b3.clone(),
            ssa_source: "fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 { ret 0 }".to_string(),
            ssa_blake3: blake3_domain("noble-pcc-ssa/v1", b"forged_fnv1a"),
            bounded_lengths: vec![],
            max_unroll: 0,
            fuel: 0,
            writable_buf_params: vec![],
            lean_version: "4.35.0".to_string(),
            verified_axioms: vec![
                "propext".to_string(),
                "Classical.choice".to_string(),
                "Quot.sound".to_string(),
            ],
            proof_cache_key: "forged".to_string(),
            assurance_tier: "tier0-independent-kernel".to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::Unbounded {
                max_admissible_len: 4_611_686_018_427_387_903,
            }),
            unbounded_loop_spec: None,
            requires_avx2_popcnt: Some(false),
            requires_avx512bw: Some(false),
        };
        let forged_pcc_so = embed_mem_pcc_note_in_elf(&forged_raw_so, &forged_note).unwrap();
        let err = load_and_verify_proved_extra_kernel(
            &forged_pcc_so,
            &ProvedExtraKernelSpec {
                fn_name: DEFAULT_FNV1A_FN,
                expected_text_blake3: &forged_b3,
                canonical_proved_bytes: &canonical_fnv,
                canonical_proof_theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                requires_avx512bw: false,
                max_admissible_len: 4_611_686_018_427_387_903,
                label: "FNV1A",
            },
        )
        .expect_err("forged note with non-canonical bytes MUST fail closed");
        assert_eq!(err.code, "E_UNIKERNEL_UNVERIFIED_PAYLOAD");

        // 3. Positive (with note): canonical bytes + valid note -> succeeds with Some(ssa_blake3)
        let mut valid_note = forged_note;
        valid_note.text_bytes_hex = bytes_to_hex(&canonical_fnv);
        valid_note.text_blake3 = canonical_b3.clone();
        let canonical_pcc_so = embed_mem_pcc_note_in_elf(&raw_so, &valid_note).unwrap();
        let loaded_with_note = load_and_verify_proved_extra_kernel(
            &canonical_pcc_so,
            &ProvedExtraKernelSpec {
                fn_name: DEFAULT_FNV1A_FN,
                expected_text_blake3: &canonical_b3,
                canonical_proved_bytes: &canonical_fnv,
                canonical_proof_theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                requires_avx512bw: false,
                max_admissible_len: 4_611_686_018_427_387_903,
                label: "FNV1A",
            },
        )
        .expect("canonical FNV1a with valid note must succeed");
        assert_eq!(
            loaded_with_note.loader_verification_role,
            "byte_integrity_and_hash_checked"
        );
        assert_eq!(loaded_with_note.ssa_blake3, Some(valid_note.ssa_blake3));
    }

    #[test]
    fn build_noble_os_vmm_cli_parsing_and_end_to_end_9kernel_pvh_elf() {
        assert_eq!(
            NobleOsVmmTarget::parse_cli("cloud-hypervisor").unwrap(),
            NobleOsVmmTarget::CloudHypervisor
        );
        assert_eq!(
            NobleOsVmmTarget::parse_cli("qemu").unwrap(),
            NobleOsVmmTarget::Qemu
        );
        assert!(NobleOsVmmTarget::parse_cli("unknown-vmm").is_err());
        assert_eq!(
            UnikernelMode::parse_cli("noble-os").unwrap(),
            UnikernelMode::NobleOs
        );

        let clang = PathBuf::from(DEFAULT_CLANG_BIN);
        let lld = PathBuf::from(DEFAULT_LLD_BIN);
        if !clang.exists() || !lld.exists() {
            return;
        }

        let dir = make_private_build_dir().unwrap();
        let out_os = dir.join("noble-os.elf");
        let rec = run_build_noble_os(&BuildNobleOsArgs {
            output_path: out_os.clone(),
            vmm: NobleOsVmmTarget::CloudHypervisor,
            guest_ip: None,
            gateway_ip: None,
            resp_index_pcc_path: None,
            resp_index_expected_blake3: None,
            fnv1a_pcc_path: None,
            fnv1a_expected_blake3: None,
            bytes_eq_pcc_path: None,
            bytes_eq_expected_blake3: None,
            cksum_pcc_path: None,
            cksum_expected_blake3: None,
            virtio_consume_pcc_path: None,
            virtio_consume_expected_blake3: None,
            virtio_recycle_pcc_path: None,
            virtio_recycle_expected_blake3: None,
            virtio_tx_reclaim_pcc_path: None,
            virtio_tx_reclaim_expected_blake3: None,
            virtio_tx_submit_pcc_path: None,
            virtio_tx_submit_expected_blake3: None,
            resp_cmd_router_pcc_path: None,
            resp_cmd_router_expected_blake3: None,
            diagnostic_mode: UnikernelDiagnosticMode::Normal,
            clang_bin: clang,
            lld_bin: lld,
        })
        .expect("build-noble-os end-to-end build must succeed");

        assert!(rec.built);
        assert_eq!(rec.schema, "noble-os-pvh/v1");
        assert_eq!(rec.mode, "noble-os");
        assert_eq!(rec.guest_ip, "172.16.2.54");
        assert_eq!(rec.gateway_ip, "172.16.2.1");
        assert_eq!(rec.verified_kernels_count, 18);
        assert_eq!(rec.verified_total_text_bytes, 38_237);
        assert_eq!(rec.verified_section_bytes, 45_056);
        assert!(
            rec.c_text_section_bytes < 91_762,
            "expected monotonic c_text_section_bytes drop below 91,762 B, got {}",
            rec.c_text_section_bytes
        );
        assert_eq!(rec.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
        assert!(rec.has_verified_cmd_router_only);
        assert!(rec.has_verified_virtio_tx_only);
        assert!(rec.cflags.iter().any(|f| f == "-DNOBLE_OS_MODE"));
        assert!(rec.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_CMD_ROUTER"));
        assert!(rec.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_VIRTIO_TX"));
        assert_eq!(
            rec.elf_audit.verified_18slot_exact_match,
            Some([true; 18])
        );
        assert_eq!(
            rec.elf_audit.verified_14slot_exact_match,
            Some([true; 14])
        );
        assert_eq!(
            rec.elf_audit.verified_9slot_exact_match,
            Some([true; 9])
        );
        let engines = rec
            .noble_os_pcc_engines
            .as_ref()
            .expect("noble_os_pcc_engines must be populated");
        assert_eq!(engines.len(), 9);
        assert_eq!(engines[0].engine, "os_cap_arena");
        assert_eq!(engines[1].engine, "os_linear_ring");
        assert_eq!(engines[2].engine, "os_cafs_engine");
        assert_eq!(engines[3].engine, "os_sip_exec");
        assert_eq!(engines[4].engine, "os_mesh_proto");
        assert_eq!(engines[5].engine, "os_net_frame");
        assert_eq!(engines[6].engine, "os_kv_engine");
        assert_eq!(engines[7].engine, "os_virtio_blk_ring");
        assert_eq!(engines[8].engine, "os_shell_parse");
        assert_eq!(rec.elf_audit.wx_segments_count, 0);
        assert!(rec.elf_audit.pt_note_found);
        assert!(rec.elf_audit.elf_size_bytes < UNIKERNEL_OS_MAX_ELF_BYTES);
        assert!(out_os.exists());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
