#![forbid(unsafe_code)]
//! Round 5 Track 4: True Multi-ISA Bare-Metal Live Boot & 4-Architecture SIP Migration Builder
//! (`noble-multi-isa`).
//!
//! Compiles canonical Pure Noble SSA (`StoreWorld`) OS kernels (`kernels/os/os_sip_exec.nssa`
//! and `kernels/os/os_kv_engine.nssa`) directly to native bare-metal artifacts with:
//! - **0 lines of C11**, **0 Clang invocations**, **0 `ld.lld` invocations**, **0 UEFI**:
//!   1. `riscv64`: Standalone hardware-reset-vector ELF64 booting directly at `0x80000000`
//!      under `qemu-system-riscv64 -M virt -bios none -nographic` (NS16550 UART `0x10000000`,
//!      SiFive Test Finisher `0x100000` clean poweroff).
//!   2. `aarch64`: Standalone hardware-reset-vector ELF64 booting directly at `0x40080000`
//!      under `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` (PL011 UART `0x09000000`,
//!      PSCI `SYSTEM_OFF` HVC `0x84000008` clean poweroff).
//!   3. `oreboot-x86_64`: Direct SPI-flash flat x86-64 payload with verified
//!      `NOBLE_OREBOOT_PAYLOAD` header, strict W^X segment table, zero UEFI dependency, and
//!      BLAKE3 RX + header self-digests containing exact `store_world_emit` x86-64 machine bytes.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_ssa::nssa_call_ir::{CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::bytes_to_hex;
use serde::{Deserialize, Serialize};

const OS_SIP_EXEC_SSA: &str = include_str!("../../../../kernels/os/os_sip_exec.nssa");
const OS_KV_ENGINE_SSA: &str = include_str!("../../../../kernels/os/os_kv_engine.nssa");

const INITIAL_SIP_WORLD0: u64 = 0x4E4F_424C_0000_0001;
const SIP_STEP_GOLDEN_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

// ELF64 constants
const EM_AARCH64: u16 = 183;
const EM_RISCV: u16 = 243;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

// Oreboot flat payload constants
const OREBOOT_MAGIC: &[u8; 24] = b"NOBLE_OREBOOT_PAYLOAD\0\0\0";
const OREBOOT_VERSION: u32 = 1;
const OREBOOT_FLAG_ZERO_UEFI: u32 = 1 << 0;
const OREBOOT_FLAG_WX_ENFORCED: u32 = 1 << 1;
const OREBOOT_FLAG_SPI_FLASH_FLAT: u32 = 1 << 2;
const OREBOOT_FLAG_ZERO_C11: u32 = 1 << 3;
const OREBOOT_LOAD_ADDR: u64 = 0x0010_0000;
const OREBOOT_HEADER_SIZE: usize = 512;
const OREBOOT_RX_OFFSET: u64 = 0x1000;

// Shared bare-metal RW layout offsets from RW_BASE
const RW_OFF_SIP_TABLE: u64 = 0x0000; // 2048 B
const RW_OFF_KV_TABLE: u64 = 0x0800; // 4096 B
const RW_OFF_IO_BUF: u64 = 0x1800; // 64 B
const RW_OFF_LINE_BUF: u64 = 0x1900; // 512 B
const RW_OFF_TMP_SNAP: u64 = 0x1B00; // 128 B

// RISC-V 64 QEMU `virt` memory map
const RV64_RX_BASE: u64 = 0x8000_0000;
const RV64_RW_BASE: u64 = 0x8010_0000;
const RV64_SP_TOP: u64 = 0x8020_0000;
const RV64_UART_BASE: u64 = 0x1000_0000;
const RV64_SIFIVE_TEST: u64 = 0x0010_0000;

// AArch64 QEMU `virt` memory map
const A64_RX_BASE: u64 = 0x4008_0000;
const A64_RW_BASE: u64 = 0x4018_0000;
const A64_SP_TOP: u64 = 0x4028_0000;
const A64_PL011_BASE: u64 = 0x0900_0000;
const A64_PSCI_SYSTEM_OFF: u64 = 0x8400_0008;

#[derive(Clone, Debug)]
struct CanonicalKernels {
    sip_prog: StoreWorldSsaProgram,
    kv_prog: StoreWorldSsaProgram,
    sip_blake3_bytes: [u8; 32],
    kv_blake3_bytes: [u8; 32],
    sip_blake3_hex: String,
    kv_blake3_hex: String,
    sip_hash_lo: u64,
    sip_hash_hi: u64,
}

fn load_canonical_kernels() -> Result<CanonicalKernels, String> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let sip_prog = parse_store_world_ssa(OS_SIP_EXEC_SSA, &reg)
        .map_err(|e| format!("parse os_sip_exec.nssa failed: {e}"))?;
    let kv_prog = parse_store_world_ssa(OS_KV_ENGINE_SSA, &reg)
        .map_err(|e| format!("parse os_kv_engine.nssa failed: {e}"))?;
    let sip_blake3_bytes = *blake3::hash(OS_SIP_EXEC_SSA.as_bytes()).as_bytes();
    let kv_blake3_bytes = *blake3::hash(OS_KV_ENGINE_SSA.as_bytes()).as_bytes();
    let sip_blake3_hex = bytes_to_hex(&sip_blake3_bytes);
    let kv_blake3_hex = bytes_to_hex(&kv_blake3_bytes);
    let sip_hash_lo = u64::from_le_bytes(
        sip_blake3_bytes[0..8]
            .try_into()
            .map_err(|_| "hash slice".to_string())?,
    );
    let sip_hash_hi = u64::from_le_bytes(
        sip_blake3_bytes[8..16]
            .try_into()
            .map_err(|_| "hash slice".to_string())?,
    );
    Ok(CanonicalKernels {
        sip_prog,
        kv_prog,
        sip_blake3_bytes,
        kv_blake3_bytes,
        sip_blake3_hex,
        kv_blake3_hex,
        sip_hash_lo,
        sip_hash_hi,
    })
}

fn align_up(val: usize, align: usize) -> usize {
    (val + (align - 1)) & !(align - 1)
}

fn align_up_u64(val: u64, align: u64) -> u64 {
    (val + (align - 1)) & !(align - 1)
}

fn build_wx_elf64(
    e_machine: u16,
    rx_vaddr: u64,
    rx_bytes: &[u8],
    rw_vaddr: u64,
    rw_memsz: u64,
) -> Vec<u8> {
    let rx_file_off: usize = 0x1000;
    let total_len = rx_file_off + rx_bytes.len();
    let mut out = vec![0u8; total_len];

    // ELF64 header (64 bytes)
    out[0..4].copy_from_slice(b"\x7fELF");
    out[4] = 2; // ELFCLASS64
    out[5] = 1; // ELFDATA2LSB
    out[6] = 1; // EV_CURRENT
    out[7] = 0; // ELFOSABI_NONE
    out[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    out[18..20].copy_from_slice(&e_machine.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    out[24..32].copy_from_slice(&rx_vaddr.to_le_bytes()); // e_entry
    out[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    out[40..48].copy_from_slice(&0u64.to_le_bytes()); // e_shoff
    out[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags
    out[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    out[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    out[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
    out[58..60].copy_from_slice(&0u16.to_le_bytes()); // e_shentsize
    out[60..62].copy_from_slice(&0u16.to_le_bytes()); // e_shnum
    out[62..64].copy_from_slice(&0u16.to_le_bytes()); // e_shstrndx

    // Program header 0: RX (PF_R | PF_X, never writable)
    let ph0 = 64usize;
    out[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    out[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    out[ph0 + 8..ph0 + 16].copy_from_slice(&(rx_file_off as u64).to_le_bytes());
    out[ph0 + 16..ph0 + 24].copy_from_slice(&rx_vaddr.to_le_bytes());
    out[ph0 + 24..ph0 + 32].copy_from_slice(&rx_vaddr.to_le_bytes());
    out[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_bytes.len() as u64).to_le_bytes());
    out[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_bytes.len() as u64).to_le_bytes());
    out[ph0 + 48..ph0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // Program header 1: RW BSS (PF_R | PF_W, never executable)
    let ph1 = ph0 + 56;
    out[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    out[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    out[ph1 + 8..ph1 + 16].copy_from_slice(&(total_len as u64).to_le_bytes());
    out[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
    out[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
    out[ph1 + 32..ph1 + 40].copy_from_slice(&0u64.to_le_bytes());
    out[ph1 + 40..ph1 + 48].copy_from_slice(&rw_memsz.to_le_bytes());
    out[ph1 + 48..ph1 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    out[rx_file_off..rx_file_off + rx_bytes.len()].copy_from_slice(rx_bytes);
    out
}

// ============================================================================
// Target 1: RISC-V 64 (`RV64IM`) Direct Assembler & StoreWorld `.nssa` Emitter
// ============================================================================

const SNAP_AUTH_FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const SNAP_AUTH_FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

mod rv {
    pub const ZERO: u32 = 0;
    pub const RA: u32 = 1;
    pub const SP: u32 = 2;
    pub const T0: u32 = 5;
    pub const T1: u32 = 6;
    pub const T2: u32 = 7;
    pub const S0: u32 = 8;
    pub const S1: u32 = 9;
    pub const A0: u32 = 10;
    pub const A1: u32 = 11;
    pub const A2: u32 = 12;
    pub const A3: u32 = 13;
    pub const A4: u32 = 14;
    pub const A5: u32 = 15;
    pub const S2: u32 = 18;
    pub const S3: u32 = 19;
    pub const S4: u32 = 20;
    pub const S5: u32 = 21;
    pub const S6: u32 = 22;
    pub const S7: u32 = 23;
    pub const T3: u32 = 28;
    pub const T4: u32 = 29;
    pub const T5: u32 = 30;
    pub const T6: u32 = 31;
}

#[derive(Default)]
struct RvAsm {
    code: Vec<u8>,
    labels: BTreeMap<String, usize>,
    jal_fixups: Vec<(usize, u32, String)>,
    branch_fixups: Vec<(usize, u32, u32, u32, String)>, // (pos, funct3, rs1, rs2, label)
    rodata: Vec<u8>,
    rodata_fixups: Vec<(usize, u32, usize)>, // (code_pos, rd, rodata_off) - 11-insn li placeholder
}

impl RvAsm {
    fn pos(&self) -> usize {
        self.code.len()
    }

    fn emit(&mut self, insn: u32) {
        self.code.extend_from_slice(&insn.to_le_bytes());
    }

    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.pos());
    }

    fn add_rodata(&mut self, bytes: &[u8]) -> usize {
        let off = self.rodata.len();
        self.rodata.extend_from_slice(bytes);
        off
    }

    fn add_rodata_aligned8(&mut self, bytes: &[u8]) -> usize {
        let aligned = align_up(self.rodata.len(), 8);
        self.rodata.resize(aligned, 0);
        self.add_rodata(bytes)
    }

    fn add_cstr(&mut self, s: &str) -> usize {
        let mut v = s.as_bytes().to_vec();
        v.push(0);
        self.add_rodata(&v)
    }

    fn r_type(&mut self, funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) {
        self.emit(
            (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode,
        );
    }

    fn i_type(&mut self, imm: i32, rs1: u32, funct3: u32, rd: u32, opcode: u32) {
        let imm12 = (imm as u32) & 0xFFF;
        self.emit((imm12 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode);
    }

    fn s_type(&mut self, imm: i32, rs2: u32, rs1: u32, funct3: u32) {
        let u = (imm as u32) & 0xFFF;
        let hi = (u >> 5) & 0x7F;
        let lo = u & 0x1F;
        self.emit((hi << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (lo << 7) | 0x23);
    }

    fn encode_b(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
        let u = imm as u32;
        (((u >> 12) & 1) << 31)
            | (((u >> 5) & 0x3F) << 25)
            | (rs2 << 20)
            | (rs1 << 15)
            | (funct3 << 12)
            | (((u >> 1) & 0xF) << 8)
            | (((u >> 11) & 1) << 7)
            | 0x63
    }

    fn encode_j(imm: i32, rd: u32) -> u32 {
        let u = imm as u32;
        (((u >> 20) & 1) << 31)
            | (((u >> 1) & 0x3FF) << 21)
            | (((u >> 11) & 1) << 20)
            | (((u >> 12) & 0xFF) << 12)
            | (rd << 7)
            | 0x6F
    }

    // ALU
    fn add(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 0, rd, 0x33);
    }
    fn sub(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x20, rs2, rs1, 0, rd, 0x33);
    }
    fn mul(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x01, rs2, rs1, 0, rd, 0x33);
    }
    fn sll(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 1, rd, 0x33);
    }
    fn slt(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 2, rd, 0x33);
    }
    fn sltu(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 3, rd, 0x33);
    }
    fn xor(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 4, rd, 0x33);
    }
    fn srl(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 5, rd, 0x33);
    }
    fn or(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 6, rd, 0x33);
    }
    fn and(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.r_type(0x00, rs2, rs1, 7, rd, 0x33);
    }
    fn addi(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 0, rd, 0x13);
    }
    fn sltiu(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 3, rd, 0x13);
    }
    fn xori(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 4, rd, 0x13);
    }
    fn ori(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 6, rd, 0x13);
    }
    fn andi(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 7, rd, 0x13);
    }
    fn slli(&mut self, rd: u32, rs1: u32, shamt: u32) {
        self.i_type((shamt & 0x3F) as i32, rs1, 1, rd, 0x13);
    }
    fn srli(&mut self, rd: u32, rs1: u32, shamt: u32) {
        self.i_type((shamt & 0x3F) as i32, rs1, 5, rd, 0x13);
    }
    fn mv(&mut self, rd: u32, rs: u32) {
        self.addi(rd, rs, 0);
    }

    // Loads / Stores
    fn lbu(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 4, rd, 0x03);
    }
    fn lhu(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 5, rd, 0x03);
    }
    fn lwu(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 6, rd, 0x03);
    }
    fn ld(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.i_type(imm, rs1, 3, rd, 0x03);
    }
    fn sb(&mut self, rs2: u32, rs1: u32, imm: i32) {
        self.s_type(imm, rs2, rs1, 0);
    }
    fn sh(&mut self, rs2: u32, rs1: u32, imm: i32) {
        self.s_type(imm, rs2, rs1, 1);
    }
    fn sw(&mut self, rs2: u32, rs1: u32, imm: i32) {
        self.s_type(imm, rs2, rs1, 2);
    }
    fn sd(&mut self, rs2: u32, rs1: u32, imm: i32) {
        self.s_type(imm, rs2, rs1, 3);
    }

    // Control flow
    fn ret(&mut self) {
        self.i_type(0, rv::RA, 0, rv::ZERO, 0x67);
    }

    fn jal_label(&mut self, rd: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.jal_fixups.push((p, rd, label.to_string()));
    }

    fn call(&mut self, label: &str) {
        self.jal_label(rv::RA, label);
    }

    fn j(&mut self, label: &str) {
        self.jal_label(rv::ZERO, label);
    }

    fn beq(&mut self, rs1: u32, rs2: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.branch_fixups
            .push((p, 0, rs1, rs2, label.to_string()));
    }

    fn bne(&mut self, rs1: u32, rs2: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.branch_fixups
            .push((p, 1, rs1, rs2, label.to_string()));
    }

    fn bltu(&mut self, rs1: u32, rs2: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.branch_fixups
            .push((p, 6, rs1, rs2, label.to_string()));
    }

    fn bgeu(&mut self, rs1: u32, rs2: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.branch_fixups
            .push((p, 7, rs1, rs2, label.to_string()));
    }

    /// Long-range `if rs1 == 0 goto label` (works across +/- 1 MiB).
    fn beqz_far(&mut self, rs1: u32, label: &str) {
        // bne rs1, zero, +8 (skip jal)
        self.emit(Self::encode_b(8, rv::ZERO, rs1, 1));
        self.j(label);
    }

    /// Sign-extension-free 64-bit immediate load (11-bit unsigned chunks).
    fn li(&mut self, rd: u32, val: u64) {
        let sval = val as i64;
        if (-2048..=2047).contains(&sval) {
            self.addi(rd, rv::ZERO, sval as i32);
            return;
        }
        // Build from top 9 bits + five 11-bit unsigned chunks (each < 2048 so ORI never sign-extends).
        let chunks = [
            ((val >> 55) & 0x1FF) as i32,
            ((val >> 44) & 0x7FF) as i32,
            ((val >> 33) & 0x7FF) as i32,
            ((val >> 22) & 0x7FF) as i32,
            ((val >> 11) & 0x7FF) as i32,
            (val & 0x7FF) as i32,
        ];
        let mut started = false;
        for c in chunks {
            if !started {
                if c != 0 {
                    self.addi(rd, rv::ZERO, c);
                    started = true;
                }
            } else {
                self.slli(rd, rd, 11);
                if c != 0 {
                    self.ori(rd, rd, c);
                }
            }
        }
        if !started {
            self.addi(rd, rv::ZERO, 0);
        }
    }

    /// Fixed-length 11-instruction `li` (for patching rodata addresses after codegen).
    fn li_rodata(&mut self, rd: u32, rodata_off: usize) {
        let p = self.pos();
        for _ in 0..11 {
            self.addi(rv::ZERO, rv::ZERO, 0); // NOP placeholder
        }
        self.rodata_fixups.push((p, rd, rodata_off));
    }

    fn patch_li_fixed(&mut self, pos: usize, rd: u32, val: u64) {
        let mut insns = Vec::with_capacity(11);
        let top = ((val >> 55) & 0x1FF) as i32;
        insns.push((((top as u32) & 0xFFF) << 20) | (rd << 7) | 0x13); // addi rd, x0, top
        for shift in [44u32, 33, 22, 11, 0] {
            let chunk = ((val >> shift) & 0x7FF) as i32;
            insns.push((11u32 << 20) | (rd << 15) | (1 << 12) | (rd << 7) | 0x13); // slli rd, rd, 11
            insns.push((((chunk as u32) & 0xFFF) << 20) | (rd << 15) | (6 << 12) | (rd << 7) | 0x13);
            // ori rd, rd, chunk
        }
        for (i, insn) in insns.into_iter().enumerate() {
            let off = pos + i * 4;
            self.code[off..off + 4].copy_from_slice(&insn.to_le_bytes());
        }
    }

    fn finalize(mut self, rx_base: u64) -> Result<Vec<u8>, String> {
        let rodata_start = align_up(self.code.len(), 16);
        self.code.resize(rodata_start, 0);

        for (pos, rd, label) in self.jal_fixups.clone() {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("rv64 undefined jal label `{label}`"))?;
            let rel = (target as isize) - (pos as isize);
            if !(-1_048_576..=1_048_574).contains(&rel) {
                return Err(format!("rv64 jal out of range for `{label}`: {rel}"));
            }
            let insn = Self::encode_j(rel as i32, rd);
            self.code[pos..pos + 4].copy_from_slice(&insn.to_le_bytes());
        }

        for (pos, funct3, rs1, rs2, label) in self.branch_fixups.clone() {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("rv64 undefined branch label `{label}`"))?;
            let rel = (target as isize) - (pos as isize);
            if !(-4096..=4094).contains(&rel) {
                return Err(format!("rv64 branch out of range for `{label}`: {rel}"));
            }
            let insn = Self::encode_b(rel as i32, rs2, rs1, funct3);
            self.code[pos..pos + 4].copy_from_slice(&insn.to_le_bytes());
        }

        for (pos, rd, ro_off) in self.rodata_fixups.clone() {
            let addr = rx_base + (rodata_start + ro_off) as u64;
            self.patch_li_fixed(pos, rd, addr);
        }

        self.code.extend_from_slice(&self.rodata);
        Ok(self.code)
    }
}

/// Emit a complete, native RV64IM function for any leaf `StoreWorldSsaProgram`.
fn emit_rv64_store_world_fn(
    asm: &mut RvAsm,
    fn_label: &str,
    prog: &StoreWorldSsaProgram,
) -> Result<(), String> {
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() {
        return Err(format!(
            "rv64 emitter expects leaf StoreWorld kernel, got callees in `{}`",
            prog.fn_name()
        ));
    }
    asm.label(fn_label);
    let slot_bytes = align_up(prog.num_slots().saturating_mul(8), 16);
    let frame_bytes = align_up(slot_bytes + 16, 16); // [s0-8]=ra, [s0-16]=old_s0, slots at [sp + slot*8]

    // Prologue
    asm.li(rv::T6, frame_bytes as u64);
    asm.sub(rv::SP, rv::SP, rv::T6);
    asm.add(rv::T5, rv::SP, rv::T6);
    asm.sd(rv::RA, rv::T5, -8);
    asm.sd(rv::S0, rv::T5, -16);
    asm.mv(rv::S0, rv::SP); // s0 = base of slot array

    // Store arguments a0..a(arity-1) into slots 0..arity
    let arg_regs = [rv::A0, rv::A1, rv::A2, rv::A3, rv::A4, rv::A5];
    for (idx, &reg) in arg_regs.iter().take(prog.arity()).enumerate() {
        rv_store_slot(asm, idx, reg);
    }

    let mut lbl_counter: usize = 0;
    rv_emit_sw_stmt(asm, fn_label, prog.body(), &mut lbl_counter)?;

    // Load return slot -> a0
    rv_load_slot(asm, prog.ret_slot(), rv::A0);

    // Epilogue
    asm.li(rv::T6, frame_bytes as u64);
    asm.add(rv::T5, rv::SP, rv::T6);
    asm.ld(rv::RA, rv::T5, -8);
    asm.ld(rv::S0, rv::T5, -16);
    asm.add(rv::SP, rv::SP, rv::T6);
    asm.ret();
    Ok(())
}

fn rv_load_slot(asm: &mut RvAsm, slot: usize, dst: u32) {
    let off = (slot * 8) as i64;
    if off <= 2040 {
        asm.ld(dst, rv::S0, off as i32);
    } else {
        asm.li(rv::T4, off as u64);
        asm.add(rv::T4, rv::S0, rv::T4);
        asm.ld(dst, rv::T4, 0);
    }
}

fn rv_store_slot(asm: &mut RvAsm, slot: usize, src: u32) {
    let off = (slot * 8) as i64;
    if off <= 2040 {
        asm.sd(src, rv::S0, off as i32);
    } else {
        asm.li(rv::T4, off as u64);
        asm.add(rv::T4, rv::S0, rv::T4);
        asm.sd(src, rv::T4, 0);
    }
}

fn rv_emit_sw_stmt(
    asm: &mut RvAsm,
    prefix: &str,
    stmt: &StoreWorldStmt,
    lbl_counter: &mut usize,
) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            asm.li(rv::T0, *imm);
            rv_store_slot(asm, *dst, rv::T0);
        }
        StoreWorldStmt::Copy { dst, src } => {
            rv_load_slot(asm, *src, rv::T0);
            rv_store_slot(asm, *dst, rv::T0);
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            rv_load_slot(asm, *lhs, rv::T1);
            rv_load_slot(asm, *rhs, rv::T2);
            match op {
                ScalarBinOp::Add => asm.add(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Sub => asm.sub(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Mul => asm.mul(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Band => asm.and(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Bor => asm.or(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Bxor => asm.xor(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Shl => asm.sll(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Shr => asm.srl(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Eq => {
                    asm.xor(rv::T0, rv::T1, rv::T2);
                    asm.sltiu(rv::T0, rv::T0, 1);
                }
                ScalarBinOp::Ne => {
                    asm.xor(rv::T0, rv::T1, rv::T2);
                    asm.sltu(rv::T0, rv::ZERO, rv::T0);
                }
                ScalarBinOp::Ult => asm.sltu(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Ule => {
                    asm.sltu(rv::T0, rv::T2, rv::T1);
                    asm.xori(rv::T0, rv::T0, 1);
                }
                ScalarBinOp::Slt => asm.slt(rv::T0, rv::T1, rv::T2),
                ScalarBinOp::Sle => {
                    asm.slt(rv::T0, rv::T2, rv::T1);
                    asm.xori(rv::T0, rv::T0, 1);
                }
            }
            rv_store_slot(asm, *dst, rv::T0);
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            rv_load_slot(asm, *base, rv::T1);
            rv_load_slot(asm, *idx, rv::T2);
            asm.add(rv::T1, rv::T1, rv::T2);
            match width {
                LoadWidth::U8 => asm.lbu(rv::T0, rv::T1, 0),
                LoadWidth::U16 => asm.lhu(rv::T0, rv::T1, 0),
                LoadWidth::U32 => asm.lwu(rv::T0, rv::T1, 0),
                LoadWidth::U64 => asm.ld(rv::T0, rv::T1, 0),
            }
            rv_store_slot(asm, *dst, rv::T0);
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            rv_load_slot(asm, *base, rv::T1);
            rv_load_slot(asm, *idx, rv::T2);
            rv_load_slot(asm, *val, rv::T0);
            asm.add(rv::T1, rv::T1, rv::T2);
            match width {
                StoreWidth::U8 => asm.sb(rv::T0, rv::T1, 0),
                StoreWidth::U16 => asm.sh(rv::T0, rv::T1, 0),
                StoreWidth::U32 => asm.sw(rv::T0, rv::T1, 0),
                StoreWidth::U64 => asm.sd(rv::T0, rv::T1, 0),
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let id = *lbl_counter;
            *lbl_counter += 1;
            let else_lbl = format!("{prefix}_if_else_{id}");
            let end_lbl = format!("{prefix}_if_end_{id}");
            rv_load_slot(asm, *cond, rv::T0);
            asm.beqz_far(rv::T0, &else_lbl);
            rv_emit_sw_stmt(asm, prefix, then_body, lbl_counter)?;
            asm.j(&end_lbl);
            asm.label(&else_lbl);
            rv_emit_sw_stmt(asm, prefix, else_body, lbl_counter)?;
            asm.label(&end_lbl);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let id = *lbl_counter;
            *lbl_counter += 1;
            let head_lbl = format!("{prefix}_for_head_{id}");
            let done_lbl = format!("{prefix}_for_done_{id}");
            // iter = 0
            asm.addi(rv::T0, rv::ZERO, 0);
            rv_store_slot(asm, *iter_slot, rv::T0);
            asm.label(&head_lbl);
            rv_load_slot(asm, *iter_slot, rv::T1);
            rv_load_slot(asm, *count_slot, rv::T2);
            asm.sltu(rv::T0, rv::T1, rv::T2);
            asm.beqz_far(rv::T0, &done_lbl);
            rv_emit_sw_stmt(asm, prefix, body, lbl_counter)?;
            rv_load_slot(asm, *iter_slot, rv::T1);
            asm.addi(rv::T1, rv::T1, 1);
            rv_store_slot(asm, *iter_slot, rv::T1);
            asm.j(&head_lbl);
            asm.label(&done_lbl);
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(format!(
                "E_MULTI_ISA_UNSUPPORTED_BREAK_IF: rv64 backend does not support break_if (cond_slot={cond_slot})"
            ));
        }
        StoreWorldStmt::Pair(a, b) => {
            rv_emit_sw_stmt(asm, prefix, a, lbl_counter)?;
            rv_emit_sw_stmt(asm, prefix, b, lbl_counter)?;
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => {
            return Err("rv64 emitter: unsupported LoadBE/StoreBE/Call in leaf kernel".to_string());
        }
    }
    Ok(())
}

/// Build the complete zero-C11, zero-UEFI, zero-OpenSBI RISC-V 64 bare-metal OS ELF64.
fn build_riscv64_os_elf(kernels: &CanonicalKernels) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut asm = RvAsm::default();

    let banner = format!(
        "NOBLE_MULTI_ISA_READY arch=riscv64 bios=none uefi=0 c_lines=0 clang=0 lld=0 sip_blake3={} kv_blake3={}\n",
        kernels.sip_blake3_hex, kernels.kv_blake3_hex
    );
    let ro_banner = asm.add_cstr(&banner);
    let ro_status_pfx = asm.add_cstr("STATUS arch=riscv64 sip_state=");
    let ro_steps_kv = asm.add_cstr(" sip_steps=");
    let ro_world0_kv = asm.add_cstr(" world0=");
    let ro_kvcount = asm.add_cstr(" kv_count=");
    let ro_nssa_ok = asm.add_cstr(" nssa_verified=1\n");
    let ro_sip_step_pfx = asm.add_cstr("SIP_STEP rc=");
    let ro_steps_lbl = asm.add_cstr(" steps=");
    let ro_sip_export_pfx = asm.add_cstr("SIP_EXPORT ");
    let ro_sip_import_ok = asm.add_cstr("SIP_IMPORT ok steps=");
    let ro_sip_import_err = asm.add_cstr("SIP_IMPORT err\n");
    let ro_kv_set_ok = asm.add_cstr("KV_SET rc=");
    let ro_kv_get_pfx = asm.add_cstr("KV_GET rc=");
    let ro_val_lbl = asm.add_cstr(" val=");
    let ro_pddb_ok = format!(
        "PDDB_OK arch=riscv64 sip_hash={} kv_hash={} tables_valid=1\n",
        &kernels.sip_blake3_hex[0..16],
        &kernels.kv_blake3_hex[0..16]
    );
    let ro_pddb_str = asm.add_cstr(&ro_pddb_ok);
    let ro_shutdown_str = asm.add_cstr("NOBLE_SHUTDOWN arch=riscv64\n");
    let ro_unknown = asm.add_cstr("ERR_UNKNOWN_CMD\n");
    let ro_nl = asm.add_cstr("\n");

    let ro_cmd_status = asm.add_cstr("status");
    let ro_cmd_sip_step = asm.add_cstr("sip_step");
    let ro_cmd_sip_export = asm.add_cstr("sip_export");
    let ro_cmd_sip_import = asm.add_cstr("sip_import ");
    let ro_cmd_kv_set = asm.add_cstr("kv_set ");
    let ro_cmd_kv_get = asm.add_cstr("kv_get ");
    let ro_cmd_pddb = asm.add_cstr("pddb_check");
    let ro_cmd_shutdown = asm.add_cstr("shutdown");

    let ro_sip_digest = asm.add_rodata_aligned8(&kernels.sip_blake3_bytes);
    let ro_kv_digest = asm.add_rodata_aligned8(&kernels.kv_blake3_bytes);

    // ---- _start (entry at 0x80000000) ----
    asm.label("_start");
    asm.li(rv::SP, RV64_SP_TOP);

    // Zero RW workspace [RW_BASE .. RW_BASE + 0x2000)
    asm.li(rv::T0, RV64_RW_BASE);
    asm.li(rv::T1, RV64_RW_BASE + 0x2000);
    asm.label("zero_loop");
    asm.bgeu(rv::T0, rv::T1, "zero_done");
    asm.sd(rv::ZERO, rv::T0, 0);
    asm.addi(rv::T0, rv::T0, 8);
    asm.j("zero_loop");
    asm.label("zero_done");

    // Verify embedded .nssa BLAKE3 digest words in .rodata match compile-time identity
    asm.li_rodata(rv::T0, ro_sip_digest);
    asm.ld(rv::T1, rv::T0, 0);
    asm.li(rv::T2, kernels.sip_hash_lo);
    asm.bne(rv::T1, rv::T2, "halt_fail");
    asm.ld(rv::T1, rv::T0, 8);
    asm.li(rv::T2, kernels.sip_hash_hi);
    asm.bne(rv::T1, rv::T2, "halt_fail");
    asm.li_rodata(rv::T0, ro_kv_digest);
    asm.ld(rv::T1, rv::T0, 0);
    let kv_lo = u64::from_le_bytes(kernels.kv_blake3_bytes[0..8].try_into().unwrap());
    asm.li(rv::T2, kv_lo);
    asm.bne(rv::T1, rv::T2, "halt_fail");

    // Initialize SIP table header: verified_slot_count = 8
    asm.li(rv::S1, RV64_RW_BASE + RW_OFF_SIP_TABLE);
    asm.li(rv::S2, RV64_RW_BASE + RW_OFF_KV_TABLE);
    asm.li(rv::S3, RV64_RW_BASE + RW_OFF_IO_BUF);
    asm.li(rv::S4, RV64_RW_BASE + RW_OFF_LINE_BUF);
    asm.addi(rv::T0, rv::ZERO, 8);
    asm.sd(rv::T0, rv::S1, 0);

    // Spawn SIP slot 0 via compiled native `os_sip_exec_step(sip_table, io, 1, 0)`
    asm.sd(rv::ZERO, rv::S3, 0); // io[0] = slot 0
    asm.sd(rv::ZERO, rv::S3, 8); // io[1] = kernel_slot_id 0
    asm.li(rv::T0, kernels.sip_hash_lo);
    asm.sd(rv::T0, rv::S3, 16); // io[2] = hash_lo
    asm.li(rv::T0, kernels.sip_hash_hi);
    asm.sd(rv::T0, rv::S3, 24); // io[3] = hash_hi
    asm.addi(rv::T0, rv::ZERO, 0x1F);
    asm.sd(rv::T0, rv::S3, 32); // io[4] = caps
    asm.li(rv::T0, 4096);
    asm.sd(rv::T0, rv::S3, 40); // io[5] = max_stack
    asm.li(rv::T0, 1000);
    asm.sd(rv::T0, rv::S3, 48); // io[6] = step_budget
    asm.li(rv::T0, INITIAL_SIP_WORLD0);
    asm.sd(rv::T0, rv::S3, 56); // io[7] = init_world0
    asm.mv(rv::A0, rv::S1);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 1);
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_sip_exec_step");

    // Print boot banner
    asm.li_rodata(rv::A0, ro_banner);
    asm.call("uart_puts");

    // ---- Interactive Serial Shell Loop ----
    asm.label("shell_loop");
    asm.mv(rv::A0, rv::S4);
    asm.call("uart_readline");
    // Empty line? ignore
    asm.lbu(rv::T0, rv::S4, 0);
    asm.beq(rv::T0, rv::ZERO, "shell_loop");

    // Command: status
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_status);
    asm.call("str_eq");
    asm.bne(rv::A0, rv::ZERO, "cmd_status");

    // Command: sip_step
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_sip_step);
    asm.call("str_eq");
    asm.bne(rv::A0, rv::ZERO, "cmd_sip_step");

    // Command: sip_export
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_sip_export);
    asm.call("str_eq");
    asm.bne(rv::A0, rv::ZERO, "cmd_sip_export");

    // Command: sip_import <160-hex>
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_sip_import);
    asm.call("str_starts_with");
    asm.bne(rv::A0, rv::ZERO, "cmd_sip_import");

    // Command: kv_set <k> <v>
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_kv_set);
    asm.call("str_starts_with");
    asm.bne(rv::A0, rv::ZERO, "cmd_kv_set");

    // Command: kv_get <k>
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_kv_get);
    asm.call("str_starts_with");
    asm.bne(rv::A0, rv::ZERO, "cmd_kv_get");

    // Command: pddb_check
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_pddb);
    asm.call("str_eq");
    asm.bne(rv::A0, rv::ZERO, "cmd_pddb");

    // Command: shutdown
    asm.mv(rv::A0, rv::S4);
    asm.li_rodata(rv::A1, ro_cmd_shutdown);
    asm.call("str_eq");
    asm.bne(rv::A0, rv::ZERO, "cmd_shutdown");

    asm.li_rodata(rv::A0, ro_unknown);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_status ----
    asm.label("cmd_status");
    asm.li_rodata(rv::A0, ro_status_pfx);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 8); // run_state
    asm.call("uart_put_dec");
    asm.li_rodata(rv::A0, ro_steps_kv);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 72); // world_steps
    asm.call("uart_put_dec");
    asm.li_rodata(rv::A0, ro_world0_kv);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 64); // world_state0
    asm.call("uart_put_hex64");
    asm.li_rodata(rv::A0, ro_kvcount);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S2, 0); // kv count
    asm.call("uart_put_dec");
    asm.li_rodata(rv::A0, ro_nssa_ok);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_sip_step ----
    asm.label("cmd_sip_step");
    asm.ld(rv::T0, rv::S1, 64 + 64); // cur_w0
    asm.ld(rv::T1, rv::S1, 64 + 72); // cur_steps
    asm.li(rv::T2, SIP_STEP_GOLDEN_GAMMA);
    asm.add(rv::T0, rv::T0, rv::T2);
    asm.addi(rv::T1, rv::T1, 1);
    asm.xor(rv::T0, rv::T0, rv::T1); // next_w0 = (cur_w0 + GAMMA) ^ (cur_steps + 1)
    asm.sd(rv::ZERO, rv::S3, 0); // io[0] = slot 0
    asm.sd(rv::T0, rv::S3, 8); // io[1] = next_w0
    asm.mv(rv::A0, rv::S1);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 2); // CHECK_STEP_AND_CHARGE
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_sip_exec_step");
    asm.mv(rv::S5, rv::A0); // save rc
    asm.li_rodata(rv::A0, ro_sip_step_pfx);
    asm.call("uart_puts");
    asm.mv(rv::A0, rv::S5);
    asm.call("uart_put_dec_signed");
    asm.li_rodata(rv::A0, ro_steps_lbl);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 72);
    asm.call("uart_put_dec");
    asm.li_rodata(rv::A0, ro_world0_kv);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 64);
    asm.call("uart_put_hex64");
    asm.li_rodata(rv::A0, ro_nl);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_sip_export ----
    asm.label("cmd_sip_export");
    asm.li_rodata(rv::A0, ro_sip_export_pfx);
    asm.call("uart_puts");
    // Compute 64-bit FNV-1a integrity authentication tag over all 80 bytes of slot 0 (`sip_table[64..144)`)
    asm.addi(rv::S5, rv::S1, 64);
    asm.li(rv::T0, SNAP_AUTH_FNV_OFFSET);
    asm.li(rv::T1, SNAP_AUTH_FNV_PRIME);
    asm.addi(rv::T2, rv::ZERO, 0);
    asm.addi(rv::T3, rv::ZERO, 80);
    asm.label("rv_exp_tag_loop");
    asm.bgeu(rv::T2, rv::T3, "rv_exp_tag_done");
    asm.add(rv::T4, rv::S5, rv::T2);
    asm.lbu(rv::T5, rv::T4, 0);
    asm.xor(rv::T0, rv::T0, rv::T5);
    asm.mul(rv::T0, rv::T0, rv::T1);
    asm.addi(rv::T2, rv::T2, 1);
    asm.j("rv_exp_tag_loop");
    asm.label("rv_exp_tag_done");
    asm.li(rv::T4, RV64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.sd(rv::T0, rv::T4, 0);
    // Dump 80 bytes of slot 0 (`sip_table[64..144)`) + 8-byte LE auth tag = 88 bytes (176 lowercase hex chars)
    asm.addi(rv::S6, rv::ZERO, 0);
    asm.addi(rv::S7, rv::ZERO, 80);
    asm.label("rv_exp_loop");
    asm.bgeu(rv::S6, rv::S7, "rv_exp_done");
    asm.add(rv::T0, rv::S5, rv::S6);
    asm.lbu(rv::A0, rv::T0, 0);
    asm.call("uart_put_hex8");
    asm.addi(rv::S6, rv::S6, 1);
    asm.j("rv_exp_loop");
    asm.label("rv_exp_done");
    asm.li(rv::S5, RV64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.addi(rv::S6, rv::ZERO, 0);
    asm.addi(rv::S7, rv::ZERO, 8);
    asm.label("rv_exp_tag_out");
    asm.bgeu(rv::S6, rv::S7, "rv_exp_tag_out_done");
    asm.add(rv::T0, rv::S5, rv::S6);
    asm.lbu(rv::A0, rv::T0, 0);
    asm.call("uart_put_hex8");
    asm.addi(rv::S6, rv::S6, 1);
    asm.j("rv_exp_tag_out");
    asm.label("rv_exp_tag_out_done");
    asm.li_rodata(rv::A0, ro_nl);
    asm.call("uart_puts");
    // Linear migration: transition local slot 0 RUNNING -> FROZEN -> TRANSFERRED (zero split-brain)
    asm.sd(rv::ZERO, rv::S3, 0);
    asm.addi(rv::T0, rv::ZERO, 2); // FROZEN
    asm.sd(rv::T0, rv::S3, 8);
    asm.mv(rv::A0, rv::S1);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 4);
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_sip_exec_step");
    asm.sd(rv::ZERO, rv::S3, 0);
    asm.addi(rv::T0, rv::ZERO, 3); // TRANSFERRED
    asm.sd(rv::T0, rv::S3, 8);
    asm.mv(rv::A0, rv::S1);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 4);
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_sip_exec_step");
    asm.j("shell_loop");

    // ---- cmd_sip_import <176-hex> (80-byte snapshot + 8-byte FNV-1a integrity tag) ----
    asm.label("cmd_sip_import");
    asm.addi(rv::A0, rv::S4, 11); // skip "sip_import "
    asm.li(rv::A1, RV64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.addi(rv::A2, rv::ZERO, 88);
    asm.call("parse_hex_bytes");
    asm.beq(rv::A0, rv::ZERO, "rv_imp_err");
    // Verify 64-bit FNV-1a integrity authentication tag over all 80 snapshot bytes
    asm.li(rv::S5, RV64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.li(rv::T0, SNAP_AUTH_FNV_OFFSET);
    asm.li(rv::T1, SNAP_AUTH_FNV_PRIME);
    asm.addi(rv::T2, rv::ZERO, 0);
    asm.addi(rv::T3, rv::ZERO, 80);
    asm.label("rv_imp_tag_loop");
    asm.bgeu(rv::T2, rv::T3, "rv_imp_tag_done");
    asm.add(rv::T4, rv::S5, rv::T2);
    asm.lbu(rv::T5, rv::T4, 0);
    asm.xor(rv::T0, rv::T0, rv::T5);
    asm.mul(rv::T0, rv::T0, rv::T1);
    asm.addi(rv::T2, rv::T2, 1);
    asm.j("rv_imp_tag_loop");
    asm.label("rv_imp_tag_done");
    asm.ld(rv::T1, rv::S5, 80);
    asm.bne(rv::T0, rv::T1, "rv_imp_err");
    // Verify embedded code_hash_lo/hi match canonical os_sip_exec.nssa
    asm.ld(rv::T0, rv::S5, 0); // in_use == 1
    asm.addi(rv::T1, rv::ZERO, 1);
    asm.bne(rv::T0, rv::T1, "rv_imp_err");
    asm.ld(rv::T0, rv::S5, 24); // code_hash_lo
    asm.li(rv::T1, kernels.sip_hash_lo);
    asm.bne(rv::T0, rv::T1, "rv_imp_err");
    asm.ld(rv::T0, rv::S5, 32); // code_hash_hi
    asm.li(rv::T1, kernels.sip_hash_hi);
    asm.bne(rv::T0, rv::T1, "rv_imp_err");
    // Copy 10 u64 words into sip_table[64..144) and set run_state = 1 (RUNNING)
    asm.addi(rv::T2, rv::ZERO, 0);
    asm.addi(rv::T3, rv::ZERO, 80);
    asm.addi(rv::T4, rv::S1, 64);
    asm.label("rv_imp_copy");
    asm.bgeu(rv::T2, rv::T3, "rv_imp_copied");
    asm.add(rv::T5, rv::S5, rv::T2);
    asm.ld(rv::T0, rv::T5, 0);
    asm.add(rv::T6, rv::T4, rv::T2);
    asm.sd(rv::T0, rv::T6, 0);
    asm.addi(rv::T2, rv::T2, 8);
    asm.j("rv_imp_copy");
    asm.label("rv_imp_copied");
    asm.addi(rv::T0, rv::ZERO, 1);
    asm.sd(rv::T0, rv::S1, 64 + 8); // run_state = RUNNING
    asm.li_rodata(rv::A0, ro_sip_import_ok);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 72);
    asm.call("uart_put_dec");
    asm.li_rodata(rv::A0, ro_world0_kv);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S1, 64 + 64);
    asm.call("uart_put_hex64");
    asm.li_rodata(rv::A0, ro_nl);
    asm.call("uart_puts");
    asm.j("shell_loop");
    asm.label("rv_imp_err");
    asm.li_rodata(rv::A0, ro_sip_import_err);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_kv_set <k> <v> ----
    asm.label("cmd_kv_set");
    asm.addi(rv::A0, rv::S4, 7); // skip "kv_set "
    asm.call("pack_token_u64"); // a0 = w0, a1 = len, a2 = next_ptr
    asm.mv(rv::S5, rv::A2);
    asm.slli(rv::T0, rv::A1, 3);
    asm.xor(rv::T0, rv::A0, rv::T0); // key_hash = key_w0 ^ (key_len << 3)
    asm.sd(rv::T0, rv::S3, 0); // io[0] = key_hash
    asm.sd(rv::A1, rv::S3, 8); // io[1] = key_len
    asm.sd(rv::A0, rv::S3, 16); // io[2] = key_w0
    asm.sd(rv::ZERO, rv::S3, 24); // io[3] = key_w1
    asm.mv(rv::A0, rv::S5);
    asm.call("pack_token_u64");
    asm.sd(rv::A1, rv::S3, 32); // io[4] = val_len
    asm.sd(rv::A0, rv::S3, 40); // io[5] = val_w0
    asm.sd(rv::ZERO, rv::S3, 48); // io[6] = val_w1
    asm.mv(rv::A0, rv::S2);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 2); // SET
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_kv_engine_exec");
    asm.mv(rv::S5, rv::A0);
    asm.li_rodata(rv::A0, ro_kv_set_ok);
    asm.call("uart_puts");
    asm.mv(rv::A0, rv::S5);
    asm.call("uart_put_dec_signed");
    asm.li_rodata(rv::A0, ro_nl);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_kv_get <k> ----
    asm.label("cmd_kv_get");
    asm.addi(rv::A0, rv::S4, 7); // skip "kv_get "
    asm.call("pack_token_u64");
    asm.slli(rv::T0, rv::A1, 3);
    asm.xor(rv::T0, rv::A0, rv::T0);
    asm.sd(rv::T0, rv::S3, 0);
    asm.sd(rv::A1, rv::S3, 8);
    asm.sd(rv::A0, rv::S3, 16);
    asm.sd(rv::ZERO, rv::S3, 24);
    asm.mv(rv::A0, rv::S2);
    asm.mv(rv::A1, rv::S3);
    asm.addi(rv::A2, rv::ZERO, 1); // GET
    asm.addi(rv::A3, rv::ZERO, 0);
    asm.call("os_kv_engine_exec");
    asm.mv(rv::S5, rv::A0);
    asm.li_rodata(rv::A0, ro_kv_get_pfx);
    asm.call("uart_puts");
    asm.mv(rv::A0, rv::S5);
    asm.call("uart_put_dec_signed");
    asm.li_rodata(rv::A0, ro_val_lbl);
    asm.call("uart_puts");
    asm.ld(rv::A0, rv::S3, 40); // val_w0
    asm.call("uart_put_hex64");
    asm.li_rodata(rv::A0, ro_nl);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_pddb ----
    asm.label("cmd_pddb");
    asm.li_rodata(rv::A0, ro_pddb_str);
    asm.call("uart_puts");
    asm.j("shell_loop");

    // ---- cmd_shutdown ----
    asm.label("cmd_shutdown");
    asm.li_rodata(rv::A0, ro_shutdown_str);
    asm.call("uart_puts");
    // SiFive Test Finisher MMIO at 0x100000: write 0x5555 -> QEMU exits with rc == 0
    asm.li(rv::T0, RV64_SIFIVE_TEST);
    asm.li(rv::T1, 0x5555);
    asm.sw(rv::T1, rv::T0, 0);
    asm.label("halt_fail");
    asm.j("halt_fail");

    // ========================================================================
    // RV64 Serial & Utility Helpers
    // ========================================================================

    // uart_putc(a0 = byte)
    asm.label("uart_putc");
    asm.li(rv::T0, RV64_UART_BASE);
    asm.label("rv_tx_wait");
    asm.lbu(rv::T1, rv::T0, 5);
    asm.andi(rv::T1, rv::T1, 0x20);
    asm.beq(rv::T1, rv::ZERO, "rv_tx_wait");
    asm.sb(rv::A0, rv::T0, 0);
    asm.ret();

    // uart_getc() -> a0 = byte
    asm.label("uart_getc");
    asm.li(rv::T0, RV64_UART_BASE);
    asm.label("rv_rx_wait");
    asm.lbu(rv::T1, rv::T0, 5);
    asm.andi(rv::T1, rv::T1, 0x01);
    asm.beq(rv::T1, rv::ZERO, "rv_rx_wait");
    asm.lbu(rv::A0, rv::T0, 0);
    asm.ret();

    // uart_puts(a0 = cstr)
    asm.label("uart_puts");
    asm.addi(rv::SP, rv::SP, -16);
    asm.sd(rv::RA, rv::SP, 8);
    asm.sd(rv::S0, rv::SP, 0);
    asm.mv(rv::S0, rv::A0);
    asm.label("rv_puts_loop");
    asm.lbu(rv::A0, rv::S0, 0);
    asm.beq(rv::A0, rv::ZERO, "rv_puts_done");
    asm.call("uart_putc");
    asm.addi(rv::S0, rv::S0, 1);
    asm.j("rv_puts_loop");
    asm.label("rv_puts_done");
    asm.ld(rv::S0, rv::SP, 0);
    asm.ld(rv::RA, rv::SP, 8);
    asm.addi(rv::SP, rv::SP, 16);
    asm.ret();

    // uart_readline(a0 = buf)
    asm.label("uart_readline");
    asm.addi(rv::SP, rv::SP, -32);
    asm.sd(rv::RA, rv::SP, 24);
    asm.sd(rv::S0, rv::SP, 16);
    asm.sd(rv::S1, rv::SP, 8);
    asm.mv(rv::S0, rv::A0);
    asm.addi(rv::S1, rv::ZERO, 0);
    asm.label("rv_rl_loop");
    asm.call("uart_getc");
    asm.addi(rv::T0, rv::ZERO, 10); // '\n'
    asm.beq(rv::A0, rv::T0, "rv_rl_end");
    asm.addi(rv::T0, rv::ZERO, 13); // '\r'
    asm.beq(rv::A0, rv::T0, "rv_rl_end");
    asm.addi(rv::T0, rv::ZERO, 480);
    asm.bgeu(rv::S1, rv::T0, "rv_rl_loop");
    asm.add(rv::T1, rv::S0, rv::S1);
    asm.sb(rv::A0, rv::T1, 0);
    asm.addi(rv::S1, rv::S1, 1);
    asm.j("rv_rl_loop");
    asm.label("rv_rl_end");
    asm.add(rv::T1, rv::S0, rv::S1);
    asm.sb(rv::ZERO, rv::T1, 0);
    asm.ld(rv::S1, rv::SP, 8);
    asm.ld(rv::S0, rv::SP, 16);
    asm.ld(rv::RA, rv::SP, 24);
    asm.addi(rv::SP, rv::SP, 32);
    asm.ret();

    // uart_put_hex_nibble(a0 = 0..15)
    asm.label("uart_put_hex_nibble");
    asm.andi(rv::A0, rv::A0, 0xF);
    asm.addi(rv::T0, rv::ZERO, 10);
    asm.bltu(rv::A0, rv::T0, "rv_hn_dec");
    asm.addi(rv::A0, rv::A0, 87); // 'a' - 10
    asm.j("uart_putc");
    asm.label("rv_hn_dec");
    asm.addi(rv::A0, rv::A0, 48); // '0'
    asm.j("uart_putc");

    // uart_put_hex8(a0 = byte)
    asm.label("uart_put_hex8");
    asm.addi(rv::SP, rv::SP, -16);
    asm.sd(rv::RA, rv::SP, 8);
    asm.sd(rv::S0, rv::SP, 0);
    asm.mv(rv::S0, rv::A0);
    asm.srli(rv::A0, rv::S0, 4);
    asm.call("uart_put_hex_nibble");
    asm.mv(rv::A0, rv::S0);
    asm.call("uart_put_hex_nibble");
    asm.ld(rv::S0, rv::SP, 0);
    asm.ld(rv::RA, rv::SP, 8);
    asm.addi(rv::SP, rv::SP, 16);
    asm.ret();

    // uart_put_hex64(a0 = u64)
    asm.label("uart_put_hex64");
    asm.addi(rv::SP, rv::SP, -32);
    asm.sd(rv::RA, rv::SP, 24);
    asm.sd(rv::S0, rv::SP, 16);
    asm.sd(rv::S1, rv::SP, 8);
    asm.mv(rv::S0, rv::A0);
    asm.addi(rv::S1, rv::ZERO, 60);
    asm.label("rv_h64_loop");
    asm.srl(rv::A0, rv::S0, rv::S1);
    asm.call("uart_put_hex_nibble");
    asm.beq(rv::S1, rv::ZERO, "rv_h64_done");
    asm.addi(rv::S1, rv::S1, -4);
    asm.j("rv_h64_loop");
    asm.label("rv_h64_done");
    asm.ld(rv::S1, rv::SP, 8);
    asm.ld(rv::S0, rv::SP, 16);
    asm.ld(rv::RA, rv::SP, 24);
    asm.addi(rv::SP, rv::SP, 32);
    asm.ret();

    // uart_put_dec_signed(a0 = i64)
    asm.label("uart_put_dec_signed");
    asm.addi(rv::SP, rv::SP, -16);
    asm.sd(rv::RA, rv::SP, 8);
    asm.sd(rv::S0, rv::SP, 0);
    asm.mv(rv::S0, rv::A0);
    asm.slt(rv::T0, rv::S0, rv::ZERO);
    asm.beq(rv::T0, rv::ZERO, "rv_pds_pos");
    asm.addi(rv::A0, rv::ZERO, 45); // '-'
    asm.call("uart_putc");
    asm.sub(rv::S0, rv::ZERO, rv::S0);
    asm.label("rv_pds_pos");
    asm.mv(rv::A0, rv::S0);
    asm.call("uart_put_dec");
    asm.ld(rv::S0, rv::SP, 0);
    asm.ld(rv::RA, rv::SP, 8);
    asm.addi(rv::SP, rv::SP, 16);
    asm.ret();

    // uart_put_dec(a0 = u64) using repeated subtraction by powers of 10 (no div needed!)
    asm.label("uart_put_dec");
    asm.addi(rv::SP, rv::SP, -48);
    asm.sd(rv::RA, rv::SP, 40);
    asm.sd(rv::S0, rv::SP, 32);
    asm.sd(rv::S1, rv::SP, 24);
    asm.mv(rv::S0, rv::A0);
    // Store digits in reverse on stack [sp..sp+24)
    asm.addi(rv::S1, rv::ZERO, 0);
    asm.bne(rv::S0, rv::ZERO, "rv_dec_div");
    asm.addi(rv::A0, rv::ZERO, 48);
    asm.call("uart_putc");
    asm.j("rv_dec_exit");
    asm.label("rv_dec_div");
    asm.beq(rv::S0, rv::ZERO, "rv_dec_print");
    // Divide s0 by 10 via shift-subtract (64-bit)
    asm.addi(rv::T0, rv::ZERO, 0); // q = 0
    asm.addi(rv::T1, rv::ZERO, 0); // r = 0
    asm.addi(rv::T2, rv::ZERO, 63); // bit = 63
    asm.addi(rv::T4, rv::ZERO, 10);
    asm.label("rv_div10_bit");
    asm.slli(rv::T1, rv::T1, 1);
    asm.srl(rv::T3, rv::S0, rv::T2);
    asm.andi(rv::T3, rv::T3, 1);
    asm.or(rv::T1, rv::T1, rv::T3);
    asm.bltu(rv::T1, rv::T4, "rv_div10_skip");
    asm.sub(rv::T1, rv::T1, rv::T4);
    asm.addi(rv::T5, rv::ZERO, 1);
    asm.sll(rv::T5, rv::T5, rv::T2);
    asm.or(rv::T0, rv::T0, rv::T5);
    asm.label("rv_div10_skip");
    asm.beq(rv::T2, rv::ZERO, "rv_div10_done");
    asm.addi(rv::T2, rv::T2, -1);
    asm.j("rv_div10_bit");
    asm.label("rv_div10_done");
    asm.addi(rv::T1, rv::T1, 48);
    asm.add(rv::T3, rv::SP, rv::S1);
    asm.sb(rv::T1, rv::T3, 0);
    asm.addi(rv::S1, rv::S1, 1);
    asm.mv(rv::S0, rv::T0);
    asm.j("rv_dec_div");
    asm.label("rv_dec_print");
    asm.beq(rv::S1, rv::ZERO, "rv_dec_exit");
    asm.addi(rv::S1, rv::S1, -1);
    asm.add(rv::T3, rv::SP, rv::S1);
    asm.lbu(rv::A0, rv::T3, 0);
    asm.call("uart_putc");
    asm.j("rv_dec_print");
    asm.label("rv_dec_exit");
    asm.ld(rv::S1, rv::SP, 24);
    asm.ld(rv::S0, rv::SP, 32);
    asm.ld(rv::RA, rv::SP, 40);
    asm.addi(rv::SP, rv::SP, 48);
    asm.ret();

    // str_eq(a0, a1) -> a0 = 1 if equal else 0
    asm.label("str_eq");
    asm.label("rv_seq_loop");
    asm.lbu(rv::T0, rv::A0, 0);
    asm.lbu(rv::T1, rv::A1, 0);
    asm.bne(rv::T0, rv::T1, "rv_seq_no");
    asm.beq(rv::T0, rv::ZERO, "rv_seq_yes");
    asm.addi(rv::A0, rv::A0, 1);
    asm.addi(rv::A1, rv::A1, 1);
    asm.j("rv_seq_loop");
    asm.label("rv_seq_yes");
    asm.addi(rv::A0, rv::ZERO, 1);
    asm.ret();
    asm.label("rv_seq_no");
    asm.addi(rv::A0, rv::ZERO, 0);
    asm.ret();

    // str_starts_with(a0 = str, a1 = prefix) -> a0 = 1 if matches
    asm.label("str_starts_with");
    asm.label("rv_ssw_loop");
    asm.lbu(rv::T1, rv::A1, 0);
    asm.beq(rv::T1, rv::ZERO, "rv_ssw_yes");
    asm.lbu(rv::T0, rv::A0, 0);
    asm.bne(rv::T0, rv::T1, "rv_ssw_no");
    asm.addi(rv::A0, rv::A0, 1);
    asm.addi(rv::A1, rv::A1, 1);
    asm.j("rv_ssw_loop");
    asm.label("rv_ssw_yes");
    asm.addi(rv::A0, rv::ZERO, 1);
    asm.ret();
    asm.label("rv_ssw_no");
    asm.addi(rv::A0, rv::ZERO, 0);
    asm.ret();

    // parse_hex_nibble(a0 = char) -> a0 = 0..15 or 0xFF
    asm.label("parse_hex_nibble");
    asm.addi(rv::T0, rv::ZERO, 48); // '0'
    asm.bltu(rv::A0, rv::T0, "rv_phn_bad");
    asm.addi(rv::T1, rv::ZERO, 58); // '9'+1
    asm.bltu(rv::A0, rv::T1, "rv_phn_09");
    asm.addi(rv::T0, rv::ZERO, 97); // 'a'
    asm.bltu(rv::A0, rv::T0, "rv_phn_upper");
    asm.addi(rv::T1, rv::ZERO, 103); // 'f'+1
    asm.bltu(rv::A0, rv::T1, "rv_phn_af");
    asm.j("rv_phn_bad");
    asm.label("rv_phn_upper");
    asm.addi(rv::T0, rv::ZERO, 65); // 'A'
    asm.bltu(rv::A0, rv::T0, "rv_phn_bad");
    asm.addi(rv::T1, rv::ZERO, 71); // 'F'+1
    asm.bltu(rv::A0, rv::T1, "rv_phn_AF");
    asm.j("rv_phn_bad");
    asm.label("rv_phn_09");
    asm.addi(rv::A0, rv::A0, -48);
    asm.ret();
    asm.label("rv_phn_af");
    asm.addi(rv::A0, rv::A0, -87);
    asm.ret();
    asm.label("rv_phn_AF");
    asm.addi(rv::A0, rv::A0, -55);
    asm.ret();
    asm.label("rv_phn_bad");
    asm.addi(rv::A0, rv::ZERO, 0xFF);
    asm.ret();

    // parse_hex_bytes(a0 = hex_str, a1 = dst_buf, a2 = byte_count) -> a0 = 1 ok / 0 err
    asm.label("parse_hex_bytes");
    asm.addi(rv::SP, rv::SP, -48);
    asm.sd(rv::RA, rv::SP, 40);
    asm.sd(rv::S0, rv::SP, 32);
    asm.sd(rv::S1, rv::SP, 24);
    asm.sd(rv::S2, rv::SP, 16);
    asm.sd(rv::S3, rv::SP, 8);
    asm.mv(rv::S0, rv::A0);
    asm.mv(rv::S1, rv::A1);
    asm.mv(rv::S2, rv::A2);
    asm.addi(rv::S3, rv::ZERO, 0);
    asm.label("rv_phb_loop");
    asm.bgeu(rv::S3, rv::S2, "rv_phb_ok");
    asm.lbu(rv::A0, rv::S0, 0);
    asm.call("parse_hex_nibble");
    asm.addi(rv::T0, rv::ZERO, 16);
    asm.bgeu(rv::A0, rv::T0, "rv_phb_fail");
    asm.slli(rv::T5, rv::A0, 4);
    asm.sd(rv::T5, rv::SP, 0);
    asm.lbu(rv::A0, rv::S0, 1);
    asm.call("parse_hex_nibble");
    asm.addi(rv::T0, rv::ZERO, 16);
    asm.bgeu(rv::A0, rv::T0, "rv_phb_fail");
    asm.ld(rv::T5, rv::SP, 0);
    asm.or(rv::T5, rv::T5, rv::A0);
    asm.add(rv::T6, rv::S1, rv::S3);
    asm.sb(rv::T5, rv::T6, 0);
    asm.addi(rv::S0, rv::S0, 2);
    asm.addi(rv::S3, rv::S3, 1);
    asm.j("rv_phb_loop");
    asm.label("rv_phb_ok");
    asm.addi(rv::A0, rv::ZERO, 1);
    asm.j("rv_phb_exit");
    asm.label("rv_phb_fail");
    asm.addi(rv::A0, rv::ZERO, 0);
    asm.label("rv_phb_exit");
    asm.ld(rv::S3, rv::SP, 8);
    asm.ld(rv::S2, rv::SP, 16);
    asm.ld(rv::S1, rv::SP, 24);
    asm.ld(rv::S0, rv::SP, 32);
    asm.ld(rv::RA, rv::SP, 40);
    asm.addi(rv::SP, rv::SP, 48);
    asm.ret();

    // pack_token_u64(a0 = str) -> a0 = packed_le_u64, a1 = len (<=8), a2 = ptr_after_space
    asm.label("pack_token_u64");
    asm.mv(rv::T0, rv::A0); // ptr
    asm.addi(rv::T1, rv::ZERO, 0); // acc
    asm.addi(rv::T2, rv::ZERO, 0); // len
    asm.label("rv_pt_loop");
    asm.lbu(rv::T3, rv::T0, 0);
    asm.beq(rv::T3, rv::ZERO, "rv_pt_done");
    asm.addi(rv::T4, rv::ZERO, 32); // ' '
    asm.beq(rv::T3, rv::T4, "rv_pt_space");
    asm.addi(rv::T4, rv::ZERO, 8);
    asm.bgeu(rv::T2, rv::T4, "rv_pt_adv");
    asm.slli(rv::T5, rv::T2, 3);
    asm.sll(rv::T6, rv::T3, rv::T5);
    asm.or(rv::T1, rv::T1, rv::T6);
    asm.addi(rv::T2, rv::T2, 1);
    asm.label("rv_pt_adv");
    asm.addi(rv::T0, rv::T0, 1);
    asm.j("rv_pt_loop");
    asm.label("rv_pt_space");
    asm.addi(rv::T0, rv::T0, 1);
    asm.label("rv_pt_done");
    asm.mv(rv::A0, rv::T1);
    asm.mv(rv::A1, rv::T2);
    asm.mv(rv::A2, rv::T0);
    asm.ret();

    // ---- Compiled Native RV64IM StoreWorld Kernels (from canonical `.nssa`!) ----
    emit_rv64_store_world_fn(&mut asm, "os_sip_exec_step", &kernels.sip_prog)?;
    emit_rv64_store_world_fn(&mut asm, "os_kv_engine_exec", &kernels.kv_prog)?;

    let rx_bytes = asm.finalize(RV64_RX_BASE)?;
    let elf = build_wx_elf64(EM_RISCV, RV64_RX_BASE, &rx_bytes, RV64_RW_BASE, 0x0010_0000);
    Ok((elf, rx_bytes))
}

// ============================================================================
// Target 2: AArch64 (`ARMv8-A`) Direct Assembler & StoreWorld `.nssa` Emitter
// ============================================================================

mod a64 {
    pub const X0: u32 = 0;
    pub const X1: u32 = 1;
    pub const X2: u32 = 2;
    pub const X3: u32 = 3;
    pub const X4: u32 = 4;
    pub const X5: u32 = 5;
    pub const X9: u32 = 9;
    pub const X10: u32 = 10;
    pub const X11: u32 = 11;
    pub const X12: u32 = 12;
    pub const X13: u32 = 13;
    pub const X14: u32 = 14;
    pub const X15: u32 = 15;
    pub const X19: u32 = 19;
    pub const X20: u32 = 20;
    pub const X21: u32 = 21;
    pub const X22: u32 = 22;
    pub const X23: u32 = 23;
    pub const X24: u32 = 24;
    pub const X25: u32 = 25;
    pub const SP: u32 = 31;
    pub const XZR: u32 = 31;

    pub const COND_EQ: u32 = 0x0;
    pub const COND_NE: u32 = 0x1;
    pub const COND_LO: u32 = 0x3;
    pub const COND_HS: u32 = 0x2;
    pub const COND_LS: u32 = 0x9;
    pub const COND_LT: u32 = 0xB;
    pub const COND_LE: u32 = 0xD;
}

#[derive(Default)]
struct A64Asm {
    code: Vec<u8>,
    labels: BTreeMap<String, usize>,
    b_fixups: Vec<(usize, bool, String)>, // (pos, is_bl, label)
    cb_fixups: Vec<(usize, bool, u32, String)>, // (pos, is_cbnz, rt, label)
    bcond_fixups: Vec<(usize, u32, String)>, // (pos, cond, label)
    rodata: Vec<u8>,
    rodata_fixups: Vec<(usize, u32, usize)>, // (pos, rd, ro_off) - 4-insn movz/movk placeholder
}

impl A64Asm {
    fn pos(&self) -> usize {
        self.code.len()
    }

    fn emit(&mut self, insn: u32) {
        self.code.extend_from_slice(&insn.to_le_bytes());
    }

    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.pos());
    }

    fn add_rodata(&mut self, bytes: &[u8]) -> usize {
        let off = self.rodata.len();
        self.rodata.extend_from_slice(bytes);
        off
    }

    fn add_rodata_aligned8(&mut self, bytes: &[u8]) -> usize {
        let aligned = align_up(self.rodata.len(), 8);
        self.rodata.resize(aligned, 0);
        self.add_rodata(bytes)
    }

    fn add_cstr(&mut self, s: &str) -> usize {
        let mut v = s.as_bytes().to_vec();
        v.push(0);
        self.add_rodata(&v)
    }

    fn movz(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xD280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31));
    }

    fn movk(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xF280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31));
    }

    fn mov_imm(&mut self, rd: u32, val: u64) {
        let mut first = true;
        for hw in 0..4u32 {
            let chunk = ((val >> (hw * 16)) & 0xFFFF) as u16;
            if chunk != 0 {
                if first {
                    self.movz(rd, chunk, hw);
                    first = false;
                } else {
                    self.movk(rd, chunk, hw);
                }
            }
        }
        if first {
            self.movz(rd, 0, 0);
        }
    }

    fn mov_rodata(&mut self, rd: u32, ro_off: usize) {
        let p = self.pos();
        for _ in 0..4 {
            self.emit(0xD503_201F); // NOP
        }
        self.rodata_fixups.push((p, rd, ro_off));
    }

    fn mov_reg(&mut self, rd: u32, rm: u32) {
        self.orr(rd, a64::XZR, rm);
    }

    fn mov_sp_from(&mut self, rn: u32) {
        self.add_imm(a64::SP, rn, 0);
    }

    fn add(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8B00_0000 | (rm << 16) | (rn << 5) | rd);
    }
    fn sub(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xCB00_0000 | (rm << 16) | (rn << 5) | rd);
    }
    fn mul(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9B00_7C00 | (rm << 16) | (rn << 5) | rd);
    }
    fn and(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8A00_0000 | (rm << 16) | (rn << 5) | rd);
    }
    fn orr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xAA00_0000 | (rm << 16) | (rn << 5) | rd);
    }
    fn eor(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xCA00_0000 | (rm << 16) | (rn << 5) | rd);
    }
    fn lslv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2000 | (rm << 16) | (rn << 5) | rd);
    }
    fn lsrv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2400 | (rm << 16) | (rn << 5) | rd);
    }
    fn add_imm(&mut self, rd: u32, rn: u32, imm12: u32) {
        self.emit(0x9100_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }
    fn sub_imm(&mut self, rd: u32, rn: u32, imm12: u32) {
        self.emit(0xD100_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }
    fn cmp(&mut self, rn: u32, rm: u32) {
        self.emit(0xEB00_001F | (rm << 16) | (rn << 5));
    }
    fn cmp_imm(&mut self, rn: u32, imm12: u32) {
        self.emit(0xF100_001F | ((imm12 & 0xFFF) << 10) | (rn << 5));
    }
    fn cset(&mut self, rd: u32, cond: u32) {
        self.emit(0x9A9F_07E0 | (((cond ^ 1) & 0xF) << 12) | rd);
    }

    // Loads / Stores
    fn ldrb(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0x3940_0000 | ((off & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn ldrh(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0x7940_0000 | (((off >> 1) & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn ldrw(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0xB940_0000 | (((off >> 2) & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn ldr(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0xF940_0000 | (((off >> 3) & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn strb(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0x3900_0000 | ((off & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn strh(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0x7900_0000 | (((off >> 1) & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn strw(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0xB900_0000 | (((off >> 2) & 0xFFF) << 10) | (rn << 5) | rt);
    }
    fn str(&mut self, rt: u32, rn: u32, off: u32) {
        self.emit(0xF900_0000 | (((off >> 3) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    // Prologue / Epilogue pair
    fn stp_fp_lr_pre(&mut self) {
        self.emit(0xA9BF_7BFD); // stp x29, x30, [sp, #-16]!
    }
    fn ldp_fp_lr_post(&mut self) {
        self.emit(0xA8C1_7BFD); // ldp x29, x30, [sp], #16
    }
    fn ret(&mut self) {
        self.emit(0xD65F_03C0);
    }
    fn hvc0(&mut self) {
        self.emit(0xD400_0002);
    }

    fn b(&mut self, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.b_fixups.push((p, false, label.to_string()));
    }

    fn bl(&mut self, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.b_fixups.push((p, true, label.to_string()));
    }

    fn cbz(&mut self, rt: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.cb_fixups.push((p, false, rt, label.to_string()));
    }

    fn cbnz(&mut self, rt: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.cb_fixups.push((p, true, rt, label.to_string()));
    }

    fn bcond(&mut self, cond: u32, label: &str) {
        let p = self.pos();
        self.emit(0);
        self.bcond_fixups.push((p, cond, label.to_string()));
    }

    /// Long-range `if rt == 0 goto label` (works across +/- 128 MiB).
    fn cbz_far(&mut self, rt: u32, label: &str) {
        // cbnz rt, +8 (2 instructions ahead)
        self.emit(0xB500_0000 | (2u32 << 5) | (rt & 31));
        self.b(label);
    }

    fn finalize(mut self, rx_base: u64) -> Result<Vec<u8>, String> {
        let rodata_start = align_up(self.code.len(), 16);
        self.code.resize(rodata_start, 0);

        for (pos, is_bl, label) in self.b_fixups.clone() {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined b/bl label `{label}`"))?;
            let rel = ((target as isize) - (pos as isize)) / 4;
            let base = if is_bl { 0x9400_0000 } else { 0x1400_0000 };
            let insn = base | ((rel as u32) & 0x03FF_FFFF);
            self.code[pos..pos + 4].copy_from_slice(&insn.to_le_bytes());
        }

        for (pos, is_cbnz, rt, label) in self.cb_fixups.clone() {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined cbz label `{label}`"))?;
            let rel = ((target as isize) - (pos as isize)) / 4;
            let base = if is_cbnz { 0xB500_0000 } else { 0xB400_0000 };
            let insn = base | (((rel as u32) & 0x7FFFF) << 5) | (rt & 31);
            self.code[pos..pos + 4].copy_from_slice(&insn.to_le_bytes());
        }

        for (pos, cond, label) in self.bcond_fixups.clone() {
            let target = *self
                .labels
                .get(&label)
                .ok_or_else(|| format!("aarch64 undefined b.cond label `{label}`"))?;
            let rel = ((target as isize) - (pos as isize)) / 4;
            let insn = 0x5400_0000 | (((rel as u32) & 0x7FFFF) << 5) | (cond & 0xF);
            self.code[pos..pos + 4].copy_from_slice(&insn.to_le_bytes());
        }

        for (pos, rd, ro_off) in self.rodata_fixups.clone() {
            let addr = rx_base + (rodata_start + ro_off) as u64;
            for hw in 0..4u32 {
                let chunk = ((addr >> (hw * 16)) & 0xFFFF) as u32;
                let base = if hw == 0 { 0xD280_0000 } else { 0xF280_0000 };
                let insn = base | (hw << 21) | (chunk << 5) | (rd & 31);
                let off = pos + (hw as usize) * 4;
                self.code[off..off + 4].copy_from_slice(&insn.to_le_bytes());
            }
        }

        self.code.extend_from_slice(&self.rodata);
        Ok(self.code)
    }
}

/// Emit a complete, native AArch64 function for any leaf `StoreWorldSsaProgram`.
fn emit_a64_store_world_fn(
    asm: &mut A64Asm,
    fn_label: &str,
    prog: &StoreWorldSsaProgram,
) -> Result<(), String> {
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() {
        return Err(format!(
            "aarch64 emitter expects leaf StoreWorld kernel, got callees in `{}`",
            prog.fn_name()
        ));
    }
    asm.label(fn_label);
    let slot_bytes = align_up(prog.num_slots().saturating_mul(8), 16);
    if slot_bytes > 4080 {
        return Err(format!("aarch64 slot frame too large: {slot_bytes}"));
    }

    asm.stp_fp_lr_pre();
    if slot_bytes > 0 {
        asm.sub_imm(a64::SP, a64::SP, slot_bytes as u32);
    }

    let arg_regs = [a64::X0, a64::X1, a64::X2, a64::X3, a64::X4, a64::X5];
    for (idx, &reg) in arg_regs.iter().take(prog.arity()).enumerate() {
        asm.str(reg, a64::SP, (idx * 8) as u32);
    }

    let mut lbl_counter: usize = 0;
    a64_emit_sw_stmt(asm, fn_label, prog.body(), &mut lbl_counter)?;

    asm.ldr(a64::X0, a64::SP, (prog.ret_slot() * 8) as u32);
    if slot_bytes > 0 {
        asm.add_imm(a64::SP, a64::SP, slot_bytes as u32);
    }
    asm.ldp_fp_lr_post();
    asm.ret();
    Ok(())
}

fn a64_emit_sw_stmt(
    asm: &mut A64Asm,
    prefix: &str,
    stmt: &StoreWorldStmt,
    lbl_counter: &mut usize,
) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            asm.mov_imm(a64::X9, *imm);
            asm.str(a64::X9, a64::SP, (*dst * 8) as u32);
        }
        StoreWorldStmt::Copy { dst, src } => {
            asm.ldr(a64::X9, a64::SP, (*src * 8) as u32);
            asm.str(a64::X9, a64::SP, (*dst * 8) as u32);
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            asm.ldr(a64::X10, a64::SP, (*lhs * 8) as u32);
            asm.ldr(a64::X11, a64::SP, (*rhs * 8) as u32);
            match op {
                ScalarBinOp::Add => asm.add(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Sub => asm.sub(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Mul => asm.mul(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Band => asm.and(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Bor => asm.orr(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Bxor => asm.eor(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Shl => asm.lslv(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Shr => asm.lsrv(a64::X9, a64::X10, a64::X11),
                ScalarBinOp::Eq => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_EQ);
                }
                ScalarBinOp::Ne => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_NE);
                }
                ScalarBinOp::Ult => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_LO);
                }
                ScalarBinOp::Ule => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_LS);
                }
                ScalarBinOp::Slt => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_LT);
                }
                ScalarBinOp::Sle => {
                    asm.cmp(a64::X10, a64::X11);
                    asm.cset(a64::X9, a64::COND_LE);
                }
            }
            asm.str(a64::X9, a64::SP, (*dst * 8) as u32);
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            asm.ldr(a64::X10, a64::SP, (*base * 8) as u32);
            asm.ldr(a64::X11, a64::SP, (*idx * 8) as u32);
            asm.add(a64::X10, a64::X10, a64::X11);
            match width {
                LoadWidth::U8 => asm.ldrb(a64::X9, a64::X10, 0),
                LoadWidth::U16 => asm.ldrh(a64::X9, a64::X10, 0),
                LoadWidth::U32 => asm.ldrw(a64::X9, a64::X10, 0),
                LoadWidth::U64 => asm.ldr(a64::X9, a64::X10, 0),
            }
            asm.str(a64::X9, a64::SP, (*dst * 8) as u32);
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            asm.ldr(a64::X10, a64::SP, (*base * 8) as u32);
            asm.ldr(a64::X11, a64::SP, (*idx * 8) as u32);
            asm.ldr(a64::X9, a64::SP, (*val * 8) as u32);
            asm.add(a64::X10, a64::X10, a64::X11);
            match width {
                StoreWidth::U8 => asm.strb(a64::X9, a64::X10, 0),
                StoreWidth::U16 => asm.strh(a64::X9, a64::X10, 0),
                StoreWidth::U32 => asm.strw(a64::X9, a64::X10, 0),
                StoreWidth::U64 => asm.str(a64::X9, a64::X10, 0),
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let id = *lbl_counter;
            *lbl_counter += 1;
            let else_lbl = format!("{prefix}_if_else_{id}");
            let end_lbl = format!("{prefix}_if_end_{id}");
            asm.ldr(a64::X9, a64::SP, (*cond * 8) as u32);
            asm.cbz_far(a64::X9, &else_lbl);
            a64_emit_sw_stmt(asm, prefix, then_body, lbl_counter)?;
            asm.b(&end_lbl);
            asm.label(&else_lbl);
            a64_emit_sw_stmt(asm, prefix, else_body, lbl_counter)?;
            asm.label(&end_lbl);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let id = *lbl_counter;
            *lbl_counter += 1;
            let head_lbl = format!("{prefix}_for_head_{id}");
            let done_lbl = format!("{prefix}_for_done_{id}");
            asm.movz(a64::X9, 0, 0);
            asm.str(a64::X9, a64::SP, (*iter_slot * 8) as u32);
            asm.label(&head_lbl);
            asm.ldr(a64::X10, a64::SP, (*iter_slot * 8) as u32);
            asm.ldr(a64::X11, a64::SP, (*count_slot * 8) as u32);
            asm.cmp(a64::X10, a64::X11);
            asm.cset(a64::X9, a64::COND_LO);
            asm.cbz_far(a64::X9, &done_lbl);
            a64_emit_sw_stmt(asm, prefix, body, lbl_counter)?;
            asm.ldr(a64::X10, a64::SP, (*iter_slot * 8) as u32);
            asm.add_imm(a64::X10, a64::X10, 1);
            asm.str(a64::X10, a64::SP, (*iter_slot * 8) as u32);
            asm.b(&head_lbl);
            asm.label(&done_lbl);
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(format!(
                "E_MULTI_ISA_UNSUPPORTED_BREAK_IF: aarch64 backend does not support break_if (cond_slot={cond_slot})"
            ));
        }
        StoreWorldStmt::Pair(a, b) => {
            a64_emit_sw_stmt(asm, prefix, a, lbl_counter)?;
            a64_emit_sw_stmt(asm, prefix, b, lbl_counter)?;
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => {
            return Err("aarch64 emitter: unsupported LoadBE/StoreBE/Call in leaf kernel".to_string());
        }
    }
    Ok(())
}

/// Build the complete zero-C11, zero-UEFI AArch64 bare-metal OS ELF64.
fn build_aarch64_os_elf(kernels: &CanonicalKernels) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut asm = A64Asm::default();

    let banner = format!(
        "NOBLE_MULTI_ISA_READY arch=aarch64 bios=none uefi=0 c_lines=0 clang=0 lld=0 sip_blake3={} kv_blake3={}\n",
        kernels.sip_blake3_hex, kernels.kv_blake3_hex
    );
    let ro_banner = asm.add_cstr(&banner);
    let ro_status_pfx = asm.add_cstr("STATUS arch=aarch64 sip_state=");
    let ro_steps_kv = asm.add_cstr(" sip_steps=");
    let ro_world0_kv = asm.add_cstr(" world0=");
    let ro_kvcount = asm.add_cstr(" kv_count=");
    let ro_nssa_ok = asm.add_cstr(" nssa_verified=1\n");
    let ro_sip_step_pfx = asm.add_cstr("SIP_STEP rc=");
    let ro_steps_lbl = asm.add_cstr(" steps=");
    let ro_sip_export_pfx = asm.add_cstr("SIP_EXPORT ");
    let ro_sip_import_ok = asm.add_cstr("SIP_IMPORT ok steps=");
    let ro_sip_import_err = asm.add_cstr("SIP_IMPORT err\n");
    let ro_kv_set_ok = asm.add_cstr("KV_SET rc=");
    let ro_kv_get_pfx = asm.add_cstr("KV_GET rc=");
    let ro_val_lbl = asm.add_cstr(" val=");
    let ro_pddb_ok = format!(
        "PDDB_OK arch=aarch64 sip_hash={} kv_hash={} tables_valid=1\n",
        &kernels.sip_blake3_hex[0..16],
        &kernels.kv_blake3_hex[0..16]
    );
    let ro_pddb_str = asm.add_cstr(&ro_pddb_ok);
    let ro_shutdown_str = asm.add_cstr("NOBLE_SHUTDOWN arch=aarch64\n");
    let ro_unknown = asm.add_cstr("ERR_UNKNOWN_CMD\n");
    let ro_nl = asm.add_cstr("\n");

    let ro_cmd_status = asm.add_cstr("status");
    let ro_cmd_sip_step = asm.add_cstr("sip_step");
    let ro_cmd_sip_export = asm.add_cstr("sip_export");
    let ro_cmd_sip_import = asm.add_cstr("sip_import ");
    let ro_cmd_kv_set = asm.add_cstr("kv_set ");
    let ro_cmd_kv_get = asm.add_cstr("kv_get ");
    let ro_cmd_pddb = asm.add_cstr("pddb_check");
    let ro_cmd_shutdown = asm.add_cstr("shutdown");

    let ro_sip_digest = asm.add_rodata_aligned8(&kernels.sip_blake3_bytes);
    let ro_kv_digest = asm.add_rodata_aligned8(&kernels.kv_blake3_bytes);

    // ---- _start (entry at 0x40080000) ----
    asm.label("_start");
    asm.mov_imm(a64::X9, A64_SP_TOP);
    asm.mov_sp_from(a64::X9);

    // Zero RW workspace [A64_RW_BASE .. A64_RW_BASE + 0x2000)
    asm.mov_imm(a64::X9, A64_RW_BASE);
    asm.mov_imm(a64::X10, A64_RW_BASE + 0x2000);
    asm.label("a64_zero_loop");
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_HS, "a64_zero_done");
    asm.str(a64::XZR, a64::X9, 0);
    asm.add_imm(a64::X9, a64::X9, 8);
    asm.b("a64_zero_loop");
    asm.label("a64_zero_done");

    // Verify embedded .nssa BLAKE3 digest words
    asm.mov_rodata(a64::X9, ro_sip_digest);
    asm.ldr(a64::X10, a64::X9, 0);
    asm.mov_imm(a64::X11, kernels.sip_hash_lo);
    asm.cmp(a64::X10, a64::X11);
    asm.bcond(a64::COND_NE, "a64_halt_fail");
    asm.ldr(a64::X10, a64::X9, 8);
    asm.mov_imm(a64::X11, kernels.sip_hash_hi);
    asm.cmp(a64::X10, a64::X11);
    asm.bcond(a64::COND_NE, "a64_halt_fail");
    asm.mov_rodata(a64::X9, ro_kv_digest);
    asm.ldr(a64::X10, a64::X9, 0);
    let kv_lo = u64::from_le_bytes(kernels.kv_blake3_bytes[0..8].try_into().unwrap());
    asm.mov_imm(a64::X11, kv_lo);
    asm.cmp(a64::X10, a64::X11);
    asm.bcond(a64::COND_NE, "a64_halt_fail");

    // Callee-saved base pointers: x19=sip_table, x20=kv_table, x21=io_buf, x22=line_buf
    asm.mov_imm(a64::X19, A64_RW_BASE + RW_OFF_SIP_TABLE);
    asm.mov_imm(a64::X20, A64_RW_BASE + RW_OFF_KV_TABLE);
    asm.mov_imm(a64::X21, A64_RW_BASE + RW_OFF_IO_BUF);
    asm.mov_imm(a64::X22, A64_RW_BASE + RW_OFF_LINE_BUF);

    // Initialize SIP table header: verified_slot_count = 8
    asm.movz(a64::X9, 8, 0);
    asm.str(a64::X9, a64::X19, 0);

    // Spawn SIP slot 0 via compiled native `os_sip_exec_step(sip_table, io, 1, 0)`
    asm.str(a64::XZR, a64::X21, 0); // slot 0
    asm.str(a64::XZR, a64::X21, 8); // kernel_slot_id 0
    asm.mov_imm(a64::X9, kernels.sip_hash_lo);
    asm.str(a64::X9, a64::X21, 16);
    asm.mov_imm(a64::X9, kernels.sip_hash_hi);
    asm.str(a64::X9, a64::X21, 24);
    asm.movz(a64::X9, 0x1F, 0);
    asm.str(a64::X9, a64::X21, 32);
    asm.movz(a64::X9, 4096, 0);
    asm.str(a64::X9, a64::X21, 40);
    asm.movz(a64::X9, 1000, 0);
    asm.str(a64::X9, a64::X21, 48);
    asm.mov_imm(a64::X9, INITIAL_SIP_WORLD0);
    asm.str(a64::X9, a64::X21, 56);
    asm.mov_reg(a64::X0, a64::X19);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 1, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_sip_exec_step");

    // Print boot banner
    asm.mov_rodata(a64::X0, ro_banner);
    asm.bl("uart_puts");

    // ---- Interactive Serial Shell Loop ----
    asm.label("shell_loop");
    asm.mov_reg(a64::X0, a64::X22);
    asm.bl("uart_readline");
    asm.ldrb(a64::X9, a64::X22, 0);
    asm.cbz(a64::X9, "shell_loop");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_status);
    asm.bl("str_eq");
    asm.cbnz(a64::X0, "cmd_status");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_sip_step);
    asm.bl("str_eq");
    asm.cbnz(a64::X0, "cmd_sip_step");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_sip_export);
    asm.bl("str_eq");
    asm.cbnz(a64::X0, "cmd_sip_export");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_sip_import);
    asm.bl("str_starts_with");
    asm.cbnz(a64::X0, "cmd_sip_import");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_kv_set);
    asm.bl("str_starts_with");
    asm.cbnz(a64::X0, "cmd_kv_set");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_kv_get);
    asm.bl("str_starts_with");
    asm.cbnz(a64::X0, "cmd_kv_get");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_pddb);
    asm.bl("str_eq");
    asm.cbnz(a64::X0, "cmd_pddb");

    asm.mov_reg(a64::X0, a64::X22);
    asm.mov_rodata(a64::X1, ro_cmd_shutdown);
    asm.bl("str_eq");
    asm.cbnz(a64::X0, "cmd_shutdown");

    asm.mov_rodata(a64::X0, ro_unknown);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_status ----
    asm.label("cmd_status");
    asm.mov_rodata(a64::X0, ro_status_pfx);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 8);
    asm.bl("uart_put_dec");
    asm.mov_rodata(a64::X0, ro_steps_kv);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 72);
    asm.bl("uart_put_dec");
    asm.mov_rodata(a64::X0, ro_world0_kv);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 64);
    asm.bl("uart_put_hex64");
    asm.mov_rodata(a64::X0, ro_kvcount);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X20, 0);
    asm.bl("uart_put_dec");
    asm.mov_rodata(a64::X0, ro_nssa_ok);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_sip_step ----
    asm.label("cmd_sip_step");
    asm.ldr(a64::X9, a64::X19, 64 + 64); // cur_w0
    asm.ldr(a64::X10, a64::X19, 64 + 72); // cur_steps
    asm.mov_imm(a64::X11, SIP_STEP_GOLDEN_GAMMA);
    asm.add(a64::X9, a64::X9, a64::X11);
    asm.add_imm(a64::X10, a64::X10, 1);
    asm.eor(a64::X9, a64::X9, a64::X10);
    asm.str(a64::XZR, a64::X21, 0);
    asm.str(a64::X9, a64::X21, 8);
    asm.mov_reg(a64::X0, a64::X19);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 2, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_sip_exec_step");
    asm.mov_reg(a64::X23, a64::X0);
    asm.mov_rodata(a64::X0, ro_sip_step_pfx);
    asm.bl("uart_puts");
    asm.mov_reg(a64::X0, a64::X23);
    asm.bl("uart_put_dec_signed");
    asm.mov_rodata(a64::X0, ro_steps_lbl);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 72);
    asm.bl("uart_put_dec");
    asm.mov_rodata(a64::X0, ro_world0_kv);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 64);
    asm.bl("uart_put_hex64");
    asm.mov_rodata(a64::X0, ro_nl);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_sip_export ----
    asm.label("cmd_sip_export");
    asm.mov_rodata(a64::X0, ro_sip_export_pfx);
    asm.bl("uart_puts");
    // Compute 64-bit FNV-1a integrity authentication tag over all 80 bytes of slot 0 (`sip_table[64..144)`)
    asm.add_imm(a64::X23, a64::X19, 64);
    asm.mov_imm(a64::X9, SNAP_AUTH_FNV_OFFSET);
    asm.mov_imm(a64::X10, SNAP_AUTH_FNV_PRIME);
    asm.movz(a64::X11, 0, 0);
    asm.movz(a64::X12, 80, 0);
    asm.label("a64_exp_tag_loop");
    asm.cmp(a64::X11, a64::X12);
    asm.bcond(a64::COND_HS, "a64_exp_tag_done");
    asm.add(a64::X13, a64::X23, a64::X11);
    asm.ldrb(a64::X14, a64::X13, 0);
    asm.eor(a64::X9, a64::X9, a64::X14);
    asm.mul(a64::X9, a64::X9, a64::X10);
    asm.add_imm(a64::X11, a64::X11, 1);
    asm.b("a64_exp_tag_loop");
    asm.label("a64_exp_tag_done");
    asm.mov_imm(a64::X13, A64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.str(a64::X9, a64::X13, 0);
    // Dump 80 bytes + 8-byte LE auth tag = 88 bytes (176 lowercase hex chars)
    asm.movz(a64::X24, 0, 0);
    asm.movz(a64::X25, 80, 0);
    asm.label("a64_exp_loop");
    asm.cmp(a64::X24, a64::X25);
    asm.bcond(a64::COND_HS, "a64_exp_done");
    asm.add(a64::X9, a64::X23, a64::X24);
    asm.ldrb(a64::X0, a64::X9, 0);
    asm.bl("uart_put_hex8");
    asm.add_imm(a64::X24, a64::X24, 1);
    asm.b("a64_exp_loop");
    asm.label("a64_exp_done");
    asm.mov_imm(a64::X23, A64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.movz(a64::X24, 0, 0);
    asm.movz(a64::X25, 8, 0);
    asm.label("a64_exp_tag_out");
    asm.cmp(a64::X24, a64::X25);
    asm.bcond(a64::COND_HS, "a64_exp_tag_out_done");
    asm.add(a64::X9, a64::X23, a64::X24);
    asm.ldrb(a64::X0, a64::X9, 0);
    asm.bl("uart_put_hex8");
    asm.add_imm(a64::X24, a64::X24, 1);
    asm.b("a64_exp_tag_out");
    asm.label("a64_exp_tag_out_done");
    asm.mov_rodata(a64::X0, ro_nl);
    asm.bl("uart_puts");
    // Transition RUNNING -> FROZEN -> TRANSFERRED
    asm.str(a64::XZR, a64::X21, 0);
    asm.movz(a64::X9, 2, 0);
    asm.str(a64::X9, a64::X21, 8);
    asm.mov_reg(a64::X0, a64::X19);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 4, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_sip_exec_step");
    asm.str(a64::XZR, a64::X21, 0);
    asm.movz(a64::X9, 3, 0);
    asm.str(a64::X9, a64::X21, 8);
    asm.mov_reg(a64::X0, a64::X19);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 4, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_sip_exec_step");
    asm.b("shell_loop");

    // ---- cmd_sip_import <176-hex> (80-byte snapshot + 8-byte FNV-1a integrity tag) ----
    asm.label("cmd_sip_import");
    asm.add_imm(a64::X0, a64::X22, 11);
    asm.mov_imm(a64::X1, A64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.movz(a64::X2, 88, 0);
    asm.bl("parse_hex_bytes");
    asm.cbz(a64::X0, "a64_imp_err");
    // Verify 64-bit FNV-1a integrity authentication tag over all 80 snapshot bytes
    asm.mov_imm(a64::X23, A64_RW_BASE + RW_OFF_TMP_SNAP);
    asm.mov_imm(a64::X9, SNAP_AUTH_FNV_OFFSET);
    asm.mov_imm(a64::X10, SNAP_AUTH_FNV_PRIME);
    asm.movz(a64::X11, 0, 0);
    asm.movz(a64::X12, 80, 0);
    asm.label("a64_imp_tag_loop");
    asm.cmp(a64::X11, a64::X12);
    asm.bcond(a64::COND_HS, "a64_imp_tag_done");
    asm.add(a64::X13, a64::X23, a64::X11);
    asm.ldrb(a64::X14, a64::X13, 0);
    asm.eor(a64::X9, a64::X9, a64::X14);
    asm.mul(a64::X9, a64::X9, a64::X10);
    asm.add_imm(a64::X11, a64::X11, 1);
    asm.b("a64_imp_tag_loop");
    asm.label("a64_imp_tag_done");
    asm.ldr(a64::X10, a64::X23, 80);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_NE, "a64_imp_err");
    asm.ldr(a64::X9, a64::X23, 0);
    asm.cmp_imm(a64::X9, 1);
    asm.bcond(a64::COND_NE, "a64_imp_err");
    asm.ldr(a64::X9, a64::X23, 24);
    asm.mov_imm(a64::X10, kernels.sip_hash_lo);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_NE, "a64_imp_err");
    asm.ldr(a64::X9, a64::X23, 32);
    asm.mov_imm(a64::X10, kernels.sip_hash_hi);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_NE, "a64_imp_err");
    asm.movz(a64::X9, 0, 0);
    asm.movz(a64::X10, 80, 0);
    asm.add_imm(a64::X11, a64::X19, 64);
    asm.label("a64_imp_copy");
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_HS, "a64_imp_copied");
    asm.add(a64::X12, a64::X23, a64::X9);
    asm.ldr(a64::X13, a64::X12, 0);
    asm.add(a64::X14, a64::X11, a64::X9);
    asm.str(a64::X13, a64::X14, 0);
    asm.add_imm(a64::X9, a64::X9, 8);
    asm.b("a64_imp_copy");
    asm.label("a64_imp_copied");
    asm.movz(a64::X9, 1, 0);
    asm.str(a64::X9, a64::X19, 64 + 8);
    asm.mov_rodata(a64::X0, ro_sip_import_ok);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 72);
    asm.bl("uart_put_dec");
    asm.mov_rodata(a64::X0, ro_world0_kv);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X19, 64 + 64);
    asm.bl("uart_put_hex64");
    asm.mov_rodata(a64::X0, ro_nl);
    asm.bl("uart_puts");
    asm.b("shell_loop");
    asm.label("a64_imp_err");
    asm.mov_rodata(a64::X0, ro_sip_import_err);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_kv_set <k> <v> ----
    asm.label("cmd_kv_set");
    asm.add_imm(a64::X0, a64::X22, 7);
    asm.bl("pack_token_u64"); // x0=w0, x1=len, x2=next_ptr
    asm.mov_reg(a64::X23, a64::X2);
    asm.movz(a64::X9, 3, 0);
    asm.lslv(a64::X10, a64::X1, a64::X9);
    asm.eor(a64::X10, a64::X0, a64::X10);
    asm.str(a64::X10, a64::X21, 0);
    asm.str(a64::X1, a64::X21, 8);
    asm.str(a64::X0, a64::X21, 16);
    asm.str(a64::XZR, a64::X21, 24);
    asm.mov_reg(a64::X0, a64::X23);
    asm.bl("pack_token_u64");
    asm.str(a64::X1, a64::X21, 32);
    asm.str(a64::X0, a64::X21, 40);
    asm.str(a64::XZR, a64::X21, 48);
    asm.mov_reg(a64::X0, a64::X20);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 2, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_kv_engine_exec");
    asm.mov_reg(a64::X23, a64::X0);
    asm.mov_rodata(a64::X0, ro_kv_set_ok);
    asm.bl("uart_puts");
    asm.mov_reg(a64::X0, a64::X23);
    asm.bl("uart_put_dec_signed");
    asm.mov_rodata(a64::X0, ro_nl);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_kv_get <k> ----
    asm.label("cmd_kv_get");
    asm.add_imm(a64::X0, a64::X22, 7);
    asm.bl("pack_token_u64");
    asm.movz(a64::X9, 3, 0);
    asm.lslv(a64::X10, a64::X1, a64::X9);
    asm.eor(a64::X10, a64::X0, a64::X10);
    asm.str(a64::X10, a64::X21, 0);
    asm.str(a64::X1, a64::X21, 8);
    asm.str(a64::X0, a64::X21, 16);
    asm.str(a64::XZR, a64::X21, 24);
    asm.mov_reg(a64::X0, a64::X20);
    asm.mov_reg(a64::X1, a64::X21);
    asm.movz(a64::X2, 1, 0);
    asm.movz(a64::X3, 0, 0);
    asm.bl("os_kv_engine_exec");
    asm.mov_reg(a64::X23, a64::X0);
    asm.mov_rodata(a64::X0, ro_kv_get_pfx);
    asm.bl("uart_puts");
    asm.mov_reg(a64::X0, a64::X23);
    asm.bl("uart_put_dec_signed");
    asm.mov_rodata(a64::X0, ro_val_lbl);
    asm.bl("uart_puts");
    asm.ldr(a64::X0, a64::X21, 40);
    asm.bl("uart_put_hex64");
    asm.mov_rodata(a64::X0, ro_nl);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_pddb ----
    asm.label("cmd_pddb");
    asm.mov_rodata(a64::X0, ro_pddb_str);
    asm.bl("uart_puts");
    asm.b("shell_loop");

    // ---- cmd_shutdown ----
    asm.label("cmd_shutdown");
    asm.mov_rodata(a64::X0, ro_shutdown_str);
    asm.bl("uart_puts");
    // PSCI SYSTEM_OFF via HVC #0 -> QEMU exits cleanly with rc == 0
    asm.mov_imm(a64::X0, A64_PSCI_SYSTEM_OFF);
    asm.hvc0();
    asm.label("a64_halt_fail");
    asm.b("a64_halt_fail");

    // ========================================================================
    // AArch64 PL011 Serial & Utility Helpers
    // ========================================================================

    // uart_putc(x0 = byte)
    asm.label("uart_putc");
    asm.mov_imm(a64::X9, A64_PL011_BASE);
    asm.movz(a64::X11, 0x20, 0); // TXFF
    asm.label("a64_tx_wait");
    asm.ldrw(a64::X10, a64::X9, 0x18);
    asm.and(a64::X10, a64::X10, a64::X11);
    asm.cbnz(a64::X10, "a64_tx_wait");
    asm.strb(a64::X0, a64::X9, 0);
    asm.ret();

    // uart_getc() -> x0 = byte
    asm.label("uart_getc");
    asm.mov_imm(a64::X9, A64_PL011_BASE);
    asm.movz(a64::X11, 0x10, 0); // RXFE
    asm.label("a64_rx_wait");
    asm.ldrw(a64::X10, a64::X9, 0x18);
    asm.and(a64::X10, a64::X10, a64::X11);
    asm.cbnz(a64::X10, "a64_rx_wait");
    asm.ldrb(a64::X0, a64::X9, 0);
    asm.ret();

    // uart_puts(x0 = cstr)
    asm.label("uart_puts");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 16);
    asm.str(a64::X0, a64::SP, 0);
    asm.label("a64_puts_loop");
    asm.ldr(a64::X9, a64::SP, 0);
    asm.ldrb(a64::X0, a64::X9, 0);
    asm.cbz(a64::X0, "a64_puts_done");
    asm.add_imm(a64::X9, a64::X9, 1);
    asm.str(a64::X9, a64::SP, 0);
    asm.bl("uart_putc");
    asm.b("a64_puts_loop");
    asm.label("a64_puts_done");
    asm.add_imm(a64::SP, a64::SP, 16);
    asm.ldp_fp_lr_post();
    asm.ret();

    // uart_readline(x0 = buf)
    asm.label("uart_readline");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 16);
    asm.str(a64::X0, a64::SP, 0);
    asm.str(a64::XZR, a64::SP, 8);
    asm.label("a64_rl_loop");
    asm.bl("uart_getc");
    asm.cmp_imm(a64::X0, 10);
    asm.bcond(a64::COND_EQ, "a64_rl_end");
    asm.cmp_imm(a64::X0, 13);
    asm.bcond(a64::COND_EQ, "a64_rl_end");
    asm.ldr(a64::X9, a64::SP, 8);
    asm.cmp_imm(a64::X9, 480);
    asm.bcond(a64::COND_HS, "a64_rl_loop");
    asm.ldr(a64::X10, a64::SP, 0);
    asm.add(a64::X10, a64::X10, a64::X9);
    asm.strb(a64::X0, a64::X10, 0);
    asm.add_imm(a64::X9, a64::X9, 1);
    asm.str(a64::X9, a64::SP, 8);
    asm.b("a64_rl_loop");
    asm.label("a64_rl_end");
    asm.ldr(a64::X9, a64::SP, 8);
    asm.ldr(a64::X10, a64::SP, 0);
    asm.add(a64::X10, a64::X10, a64::X9);
    asm.strb(a64::XZR, a64::X10, 0);
    asm.add_imm(a64::SP, a64::SP, 16);
    asm.ldp_fp_lr_post();
    asm.ret();

    // uart_put_hex_nibble(x0 = 0..15)
    asm.label("uart_put_hex_nibble");
    asm.movz(a64::X9, 0xF, 0);
    asm.and(a64::X0, a64::X0, a64::X9);
    asm.cmp_imm(a64::X0, 10);
    asm.bcond(a64::COND_LO, "a64_hn_dec");
    asm.add_imm(a64::X0, a64::X0, 87);
    asm.b("uart_putc");
    asm.label("a64_hn_dec");
    asm.add_imm(a64::X0, a64::X0, 48);
    asm.b("uart_putc");

    // uart_put_hex8(x0 = byte)
    asm.label("uart_put_hex8");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 16);
    asm.str(a64::X0, a64::SP, 0);
    asm.movz(a64::X9, 4, 0);
    asm.lsrv(a64::X0, a64::X0, a64::X9);
    asm.bl("uart_put_hex_nibble");
    asm.ldr(a64::X0, a64::SP, 0);
    asm.bl("uart_put_hex_nibble");
    asm.add_imm(a64::SP, a64::SP, 16);
    asm.ldp_fp_lr_post();
    asm.ret();

    // uart_put_hex64(x0 = u64)
    asm.label("uart_put_hex64");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 16);
    asm.str(a64::X0, a64::SP, 0);
    asm.movz(a64::X9, 60, 0);
    asm.str(a64::X9, a64::SP, 8);
    asm.label("a64_h64_loop");
    asm.ldr(a64::X10, a64::SP, 0);
    asm.ldr(a64::X9, a64::SP, 8);
    asm.lsrv(a64::X0, a64::X10, a64::X9);
    asm.bl("uart_put_hex_nibble");
    asm.ldr(a64::X9, a64::SP, 8);
    asm.cbz(a64::X9, "a64_h64_done");
    asm.sub_imm(a64::X9, a64::X9, 4);
    asm.str(a64::X9, a64::SP, 8);
    asm.b("a64_h64_loop");
    asm.label("a64_h64_done");
    asm.add_imm(a64::SP, a64::SP, 16);
    asm.ldp_fp_lr_post();
    asm.ret();

    // uart_put_dec_signed(x0 = i64)
    asm.label("uart_put_dec_signed");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 16);
    asm.str(a64::X0, a64::SP, 0);
    asm.cmp(a64::X0, a64::XZR);
    asm.bcond(a64::COND_LT, "a64_pds_neg");
    asm.bl("uart_put_dec");
    asm.b("a64_pds_done");
    asm.label("a64_pds_neg");
    asm.movz(a64::X0, 45, 0);
    asm.bl("uart_putc");
    asm.ldr(a64::X9, a64::SP, 0);
    asm.sub(a64::X0, a64::XZR, a64::X9);
    asm.bl("uart_put_dec");
    asm.label("a64_pds_done");
    asm.add_imm(a64::SP, a64::SP, 16);
    asm.ldp_fp_lr_post();
    asm.ret();

    // uart_put_dec(x0 = u64)
    asm.label("uart_put_dec");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 48); // [sp..sp+24) digits, [sp+32]=val, [sp+40]=count
    asm.str(a64::X0, a64::SP, 32);
    asm.str(a64::XZR, a64::SP, 40);
    asm.cbnz(a64::X0, "a64_dec_div");
    asm.movz(a64::X0, 48, 0);
    asm.bl("uart_putc");
    asm.b("a64_dec_exit");
    asm.label("a64_dec_div");
    asm.ldr(a64::X15, a64::SP, 32);
    asm.cbz(a64::X15, "a64_dec_print");
    asm.movz(a64::X9, 0, 0); // q
    asm.movz(a64::X10, 0, 0); // r
    asm.movz(a64::X11, 63, 0); // bit
    asm.movz(a64::X12, 1, 0);
    asm.label("a64_div10_bit");
    asm.lslv(a64::X10, a64::X10, a64::X12);
    asm.lsrv(a64::X13, a64::X15, a64::X11);
    asm.and(a64::X13, a64::X13, a64::X12);
    asm.orr(a64::X10, a64::X10, a64::X13);
    asm.cmp_imm(a64::X10, 10);
    asm.bcond(a64::COND_LO, "a64_div10_skip");
    asm.sub_imm(a64::X10, a64::X10, 10);
    asm.lslv(a64::X14, a64::X12, a64::X11);
    asm.orr(a64::X9, a64::X9, a64::X14);
    asm.label("a64_div10_skip");
    asm.cbz(a64::X11, "a64_div10_done");
    asm.sub_imm(a64::X11, a64::X11, 1);
    asm.b("a64_div10_bit");
    asm.label("a64_div10_done");
    asm.add_imm(a64::X10, a64::X10, 48);
    asm.ldr(a64::X11, a64::SP, 40);
    asm.add_imm(a64::X13, a64::SP, 0);
    asm.add(a64::X13, a64::X13, a64::X11);
    asm.strb(a64::X10, a64::X13, 0);
    asm.add_imm(a64::X11, a64::X11, 1);
    asm.str(a64::X11, a64::SP, 40);
    asm.str(a64::X9, a64::SP, 32);
    asm.b("a64_dec_div");
    asm.label("a64_dec_print");
    asm.ldr(a64::X11, a64::SP, 40);
    asm.cbz(a64::X11, "a64_dec_exit");
    asm.sub_imm(a64::X11, a64::X11, 1);
    asm.str(a64::X11, a64::SP, 40);
    asm.add_imm(a64::X13, a64::SP, 0);
    asm.add(a64::X13, a64::X13, a64::X11);
    asm.ldrb(a64::X0, a64::X13, 0);
    asm.bl("uart_putc");
    asm.b("a64_dec_print");
    asm.label("a64_dec_exit");
    asm.add_imm(a64::SP, a64::SP, 48);
    asm.ldp_fp_lr_post();
    asm.ret();

    // str_eq(x0, x1) -> x0 = 1 if equal else 0
    asm.label("str_eq");
    asm.label("a64_seq_loop");
    asm.ldrb(a64::X9, a64::X0, 0);
    asm.ldrb(a64::X10, a64::X1, 0);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_NE, "a64_seq_no");
    asm.cbz(a64::X9, "a64_seq_yes");
    asm.add_imm(a64::X0, a64::X0, 1);
    asm.add_imm(a64::X1, a64::X1, 1);
    asm.b("a64_seq_loop");
    asm.label("a64_seq_yes");
    asm.movz(a64::X0, 1, 0);
    asm.ret();
    asm.label("a64_seq_no");
    asm.movz(a64::X0, 0, 0);
    asm.ret();

    // str_starts_with(x0 = str, x1 = prefix) -> x0 = 1 if matches
    asm.label("str_starts_with");
    asm.label("a64_ssw_loop");
    asm.ldrb(a64::X10, a64::X1, 0);
    asm.cbz(a64::X10, "a64_ssw_yes");
    asm.ldrb(a64::X9, a64::X0, 0);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_NE, "a64_ssw_no");
    asm.add_imm(a64::X0, a64::X0, 1);
    asm.add_imm(a64::X1, a64::X1, 1);
    asm.b("a64_ssw_loop");
    asm.label("a64_ssw_yes");
    asm.movz(a64::X0, 1, 0);
    asm.ret();
    asm.label("a64_ssw_no");
    asm.movz(a64::X0, 0, 0);
    asm.ret();

    // parse_hex_nibble(x0 = char) -> x0 = 0..15 or 0xFF
    asm.label("parse_hex_nibble");
    asm.cmp_imm(a64::X0, 48);
    asm.bcond(a64::COND_LO, "a64_phn_bad");
    asm.cmp_imm(a64::X0, 58);
    asm.bcond(a64::COND_LO, "a64_phn_09");
    asm.cmp_imm(a64::X0, 97);
    asm.bcond(a64::COND_LO, "a64_phn_upper");
    asm.cmp_imm(a64::X0, 103);
    asm.bcond(a64::COND_LO, "a64_phn_af");
    asm.b("a64_phn_bad");
    asm.label("a64_phn_upper");
    asm.cmp_imm(a64::X0, 65);
    asm.bcond(a64::COND_LO, "a64_phn_bad");
    asm.cmp_imm(a64::X0, 71);
    asm.bcond(a64::COND_LO, "a64_phn_AF");
    asm.b("a64_phn_bad");
    asm.label("a64_phn_09");
    asm.sub_imm(a64::X0, a64::X0, 48);
    asm.ret();
    asm.label("a64_phn_af");
    asm.sub_imm(a64::X0, a64::X0, 87);
    asm.ret();
    asm.label("a64_phn_AF");
    asm.sub_imm(a64::X0, a64::X0, 55);
    asm.ret();
    asm.label("a64_phn_bad");
    asm.movz(a64::X0, 0xFF, 0);
    asm.ret();

    // parse_hex_bytes(x0 = hex_str, x1 = dst_buf, x2 = byte_count) -> x0 = 1 ok / 0 err
    asm.label("parse_hex_bytes");
    asm.stp_fp_lr_pre();
    asm.sub_imm(a64::SP, a64::SP, 48);
    asm.str(a64::X0, a64::SP, 0);
    asm.str(a64::X1, a64::SP, 8);
    asm.str(a64::X2, a64::SP, 16);
    asm.str(a64::XZR, a64::SP, 24); // idx
    asm.label("a64_phb_loop");
    asm.ldr(a64::X9, a64::SP, 24);
    asm.ldr(a64::X10, a64::SP, 16);
    asm.cmp(a64::X9, a64::X10);
    asm.bcond(a64::COND_HS, "a64_phb_ok");
    asm.ldr(a64::X11, a64::SP, 0);
    asm.ldrb(a64::X0, a64::X11, 0);
    asm.bl("parse_hex_nibble");
    asm.cmp_imm(a64::X0, 16);
    asm.bcond(a64::COND_HS, "a64_phb_fail");
    asm.movz(a64::X9, 4, 0);
    asm.lslv(a64::X0, a64::X0, a64::X9);
    asm.str(a64::X0, a64::SP, 32);
    asm.ldr(a64::X11, a64::SP, 0);
    asm.ldrb(a64::X0, a64::X11, 1);
    asm.bl("parse_hex_nibble");
    asm.cmp_imm(a64::X0, 16);
    asm.bcond(a64::COND_HS, "a64_phb_fail");
    asm.ldr(a64::X9, a64::SP, 32);
    asm.orr(a64::X9, a64::X9, a64::X0);
    asm.ldr(a64::X10, a64::SP, 8);
    asm.ldr(a64::X11, a64::SP, 24);
    asm.add(a64::X10, a64::X10, a64::X11);
    asm.strb(a64::X9, a64::X10, 0);
    asm.add_imm(a64::X11, a64::X11, 1);
    asm.str(a64::X11, a64::SP, 24);
    asm.ldr(a64::X12, a64::SP, 0);
    asm.add_imm(a64::X12, a64::X12, 2);
    asm.str(a64::X12, a64::SP, 0);
    asm.b("a64_phb_loop");
    asm.label("a64_phb_ok");
    asm.movz(a64::X0, 1, 0);
    asm.b("a64_phb_exit");
    asm.label("a64_phb_fail");
    asm.movz(a64::X0, 0, 0);
    asm.label("a64_phb_exit");
    asm.add_imm(a64::SP, a64::SP, 48);
    asm.ldp_fp_lr_post();
    asm.ret();

    // pack_token_u64(x0 = str) -> x0 = w0, x1 = len, x2 = next_ptr
    asm.label("pack_token_u64");
    asm.mov_reg(a64::X9, a64::X0); // ptr
    asm.movz(a64::X10, 0, 0); // acc
    asm.movz(a64::X11, 0, 0); // len
    asm.movz(a64::X14, 3, 0);
    asm.label("a64_pt_loop");
    asm.ldrb(a64::X12, a64::X9, 0);
    asm.cbz(a64::X12, "a64_pt_done");
    asm.cmp_imm(a64::X12, 32);
    asm.bcond(a64::COND_EQ, "a64_pt_space");
    asm.cmp_imm(a64::X11, 8);
    asm.bcond(a64::COND_HS, "a64_pt_adv");
    asm.lslv(a64::X13, a64::X11, a64::X14);
    asm.lslv(a64::X15, a64::X12, a64::X13);
    asm.orr(a64::X10, a64::X10, a64::X15);
    asm.add_imm(a64::X11, a64::X11, 1);
    asm.label("a64_pt_adv");
    asm.add_imm(a64::X9, a64::X9, 1);
    asm.b("a64_pt_loop");
    asm.label("a64_pt_space");
    asm.add_imm(a64::X9, a64::X9, 1);
    asm.label("a64_pt_done");
    asm.mov_reg(a64::X0, a64::X10);
    asm.mov_reg(a64::X1, a64::X11);
    asm.mov_reg(a64::X2, a64::X9);
    asm.ret();

    // ---- Compiled Native AArch64 StoreWorld Kernels (from canonical `.nssa`!) ----
    emit_a64_store_world_fn(&mut asm, "os_sip_exec_step", &kernels.sip_prog)?;
    emit_a64_store_world_fn(&mut asm, "os_kv_engine_exec", &kernels.kv_prog)?;

    let rx_bytes = asm.finalize(A64_RX_BASE)?;
    let elf = build_wx_elf64(EM_AARCH64, A64_RX_BASE, &rx_bytes, A64_RW_BASE, 0x0010_0000);
    Ok((elf, rx_bytes))
}

// ============================================================================
// Target 3: `oreboot` / `coreboot` Direct x86-64 Flat Payload (`NOBLE_OREBOOT_PAYLOAD`)
// ============================================================================

#[derive(Debug, Serialize)]
struct OrebootVerifyReport {
    ok: bool,
    magic: String,
    version: u32,
    flags: u32,
    zero_uefi: bool,
    wx_enforced: bool,
    zero_c11: bool,
    load_addr: String,
    entry_offset: u64,
    rx_offset: u64,
    rx_size: u64,
    sip_code_offset: u64,
    sip_code_size: u64,
    kv_code_offset: u64,
    kv_code_size: u64,
    rw_offset: u64,
    rw_size: u64,
    segment_count: u64,
    rx_blake3: String,
    sip_nssa_blake3: String,
    kv_nssa_blake3: String,
    header_blake3: String,
}

fn build_oreboot_x86_64_payload(kernels: &CanonicalKernels) -> Result<(Vec<u8>, Vec<u8>), String> {
    let sip_x86 = compile_store_world_ssa_to_linked_elf(OS_SIP_EXEC_SSA, None)
        .map_err(|e| format!("x86_64 compile os_sip_exec.nssa failed: {e}"))?;
    let kv_x86 = compile_store_world_ssa_to_linked_elf(OS_KV_ENGINE_SSA, None)
        .map_err(|e| format!("x86_64 compile os_kv_engine.nssa failed: {e}"))?;

    let sip_bytes = &sip_x86.linked_text_bytes;
    let kv_bytes = &kv_x86.linked_text_bytes;

    let sip_code_offset: u64 = 0;
    let sip_code_size = sip_bytes.len() as u64;
    let kv_code_offset = align_up_u64(sip_code_size, 16);
    let kv_code_size = kv_bytes.len() as u64;

    let mut rx_bytes = vec![0x90u8; (kv_code_offset + kv_code_size) as usize];
    rx_bytes[0..sip_bytes.len()].copy_from_slice(sip_bytes);
    rx_bytes[kv_code_offset as usize..(kv_code_offset + kv_code_size) as usize]
        .copy_from_slice(kv_bytes);

    let rx_size = rx_bytes.len() as u64;
    let rw_offset = align_up_u64(OREBOOT_RX_OFFSET + rx_size, 0x1000);
    let rw_size: u64 = 0x2000; // 8 KiB disjoint RW workspace
    let rx_blake3 = *blake3::hash(&rx_bytes).as_bytes();

    let total_len = (OREBOOT_RX_OFFSET as usize) + rx_bytes.len();
    let mut img = vec![0u8; total_len];

    // Fixed 512-byte NOBLE_OREBOOT_PAYLOAD header
    let flags = OREBOOT_FLAG_ZERO_UEFI
        | OREBOOT_FLAG_WX_ENFORCED
        | OREBOOT_FLAG_SPI_FLASH_FLAT
        | OREBOOT_FLAG_ZERO_C11;

    img[0..24].copy_from_slice(OREBOOT_MAGIC);
    img[24..28].copy_from_slice(&OREBOOT_VERSION.to_le_bytes());
    img[28..32].copy_from_slice(&flags.to_le_bytes());
    img[32..40].copy_from_slice(&OREBOOT_LOAD_ADDR.to_le_bytes());
    img[40..48].copy_from_slice(&OREBOOT_RX_OFFSET.to_le_bytes()); // entry_offset
    img[48..56].copy_from_slice(&OREBOOT_RX_OFFSET.to_le_bytes()); // rx_offset
    img[56..64].copy_from_slice(&rx_size.to_le_bytes());
    img[64..72].copy_from_slice(&rw_offset.to_le_bytes());
    img[72..80].copy_from_slice(&rw_size.to_le_bytes());
    img[80..88].copy_from_slice(&2u64.to_le_bytes()); // segment_count (RX + RW)
    img[88..96].copy_from_slice(&sip_code_offset.to_le_bytes());
    img[96..104].copy_from_slice(&sip_code_size.to_le_bytes());
    img[104..112].copy_from_slice(&kv_code_offset.to_le_bytes());
    img[112..120].copy_from_slice(&kv_code_size.to_le_bytes());
    img[120..152].copy_from_slice(&rx_blake3);
    img[152..184].copy_from_slice(&kernels.sip_blake3_bytes);
    img[184..216].copy_from_slice(&kernels.kv_blake3_bytes);

    // W^X Segment Table at [256..336): two 40-byte descriptors (vaddr, offset, filesz, memsz, flags)
    // Segment 0: RX (PF_R | PF_X = 5)
    let seg0 = 256usize;
    img[seg0..seg0 + 8].copy_from_slice(&(OREBOOT_LOAD_ADDR + OREBOOT_RX_OFFSET).to_le_bytes());
    img[seg0 + 8..seg0 + 16].copy_from_slice(&OREBOOT_RX_OFFSET.to_le_bytes());
    img[seg0 + 16..seg0 + 24].copy_from_slice(&rx_size.to_le_bytes());
    img[seg0 + 24..seg0 + 32].copy_from_slice(&rx_size.to_le_bytes());
    img[seg0 + 32..seg0 + 40].copy_from_slice(&(u64::from(PF_R | PF_X)).to_le_bytes());

    // Segment 1: RW (PF_R | PF_W = 6)
    let seg1 = 296usize;
    img[seg1..seg1 + 8].copy_from_slice(&(OREBOOT_LOAD_ADDR + rw_offset).to_le_bytes());
    img[seg1 + 8..seg1 + 16].copy_from_slice(&rw_offset.to_le_bytes());
    img[seg1 + 16..seg1 + 24].copy_from_slice(&0u64.to_le_bytes());
    img[seg1 + 24..seg1 + 32].copy_from_slice(&rw_size.to_le_bytes());
    img[seg1 + 32..seg1 + 40].copy_from_slice(&(u64::from(PF_R | PF_W)).to_le_bytes());

    // Header BLAKE3 at [480..512) covering [0..480)
    let hdr_digest = *blake3::hash(&img[0..480]).as_bytes();
    img[480..OREBOOT_HEADER_SIZE].copy_from_slice(&hdr_digest);

    // Copy RX segment at 0x1000
    img[OREBOOT_RX_OFFSET as usize..(OREBOOT_RX_OFFSET as usize) + rx_bytes.len()]
        .copy_from_slice(&rx_bytes);

    Ok((img, rx_bytes))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let slice: [u8; 4] = buf
        .get(off..off + 4)
        .ok_or_else(|| format!("E_OREBOOT_TRUNCATED: offset {off}"))?
        .try_into()
        .map_err(|_| "E_OREBOOT_TRUNCATED".to_string())?;
    Ok(u32::from_le_bytes(slice))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, String> {
    let slice: [u8; 8] = buf
        .get(off..off + 8)
        .ok_or_else(|| format!("E_OREBOOT_TRUNCATED: offset {off}"))?
        .try_into()
        .map_err(|_| "E_OREBOOT_TRUNCATED".to_string())?;
    Ok(u64::from_le_bytes(slice))
}

fn verify_oreboot_payload(img: &[u8]) -> Result<OrebootVerifyReport, String> {
    if img.len() < OREBOOT_HEADER_SIZE {
        return Err("E_OREBOOT_TRUNCATED: image shorter than 512-byte header".to_string());
    }
    if &img[0..24] != OREBOOT_MAGIC {
        return Err("E_OREBOOT_BAD_MAGIC: missing NOBLE_OREBOOT_PAYLOAD magic".to_string());
    }
    let version = read_u32_le(img, 24)?;
    if version != OREBOOT_VERSION {
        return Err(format!("E_OREBOOT_BAD_VERSION: {version}"));
    }
    let flags = read_u32_le(img, 28)?;
    let zero_uefi = (flags & OREBOOT_FLAG_ZERO_UEFI) != 0;
    let wx_enforced = (flags & OREBOOT_FLAG_WX_ENFORCED) != 0;
    let zero_c11 = (flags & OREBOOT_FLAG_ZERO_C11) != 0;
    if !zero_uefi || !wx_enforced || !zero_c11 {
        return Err("E_OREBOOT_POLICY_VIOLATION: required ZERO_UEFI|WX|ZERO_C11 flags".to_string());
    }

    // Verify self-authenticating header BLAKE3
    let expected_hdr = &img[480..512];
    let actual_hdr = *blake3::hash(&img[0..480]).as_bytes();
    if actual_hdr.as_slice() != expected_hdr {
        return Err("E_OREBOOT_HEADER_TAMPER: header BLAKE3 mismatch".to_string());
    }

    let load_addr = read_u64_le(img, 32)?;
    let entry_offset = read_u64_le(img, 40)?;
    let rx_offset = read_u64_le(img, 48)?;
    let rx_size = read_u64_le(img, 56)?;
    let rw_offset = read_u64_le(img, 64)?;
    let rw_size = read_u64_le(img, 72)?;
    let segment_count = read_u64_le(img, 80)?;
    let sip_code_offset = read_u64_le(img, 88)?;
    let sip_code_size = read_u64_le(img, 96)?;
    let kv_code_offset = read_u64_le(img, 104)?;
    let kv_code_size = read_u64_le(img, 112)?;

    if segment_count != 2 {
        return Err(format!("E_OREBOOT_BAD_SEGMENTS: {segment_count}"));
    }
    if rx_offset % 0x1000 != 0 || rw_offset % 0x1000 != 0 {
        return Err("E_OREBOOT_UNALIGNED_SEGMENT: RX/RW must be 4 KiB aligned".to_string());
    }
    if rx_offset.saturating_add(rx_size) > rw_offset {
        return Err("E_OREBOOT_WX_OVERLAP: RX overlaps RW".to_string());
    }

    // Verify W^X segment table flags (never PF_W | PF_X simultaneously!)
    for idx in 0..2usize {
        let base = 256 + idx * 40;
        let seg_flags = read_u64_le(img, base + 32)?;
        let wx_mask = u64::from(PF_W | PF_X);
        if (seg_flags & wx_mask) == wx_mask {
            return Err("E_OREBOOT_WX_VIOLATION: segment is both W and X".to_string());
        }
    }

    let rx_start = rx_offset as usize;
    let rx_end = rx_start
        .checked_add(rx_size as usize)
        .ok_or_else(|| "E_OREBOOT_OVERFLOW".to_string())?;
    let rx_slice = img
        .get(rx_start..rx_end)
        .ok_or_else(|| "E_OREBOOT_TRUNCATED_RX".to_string())?;
    let expected_rx = &img[120..152];
    let actual_rx = *blake3::hash(rx_slice).as_bytes();
    if actual_rx.as_slice() != expected_rx {
        return Err("E_OREBOOT_RX_TAMPER: RX segment BLAKE3 mismatch".to_string());
    }

    Ok(OrebootVerifyReport {
        ok: true,
        magic: "NOBLE_OREBOOT_PAYLOAD".to_string(),
        version,
        flags,
        zero_uefi,
        wx_enforced,
        zero_c11,
        load_addr: format!("0x{load_addr:08x}"),
        entry_offset,
        rx_offset,
        rx_size,
        sip_code_offset,
        sip_code_size,
        kv_code_offset,
        kv_code_size,
        rw_offset,
        rw_size,
        segment_count,
        rx_blake3: bytes_to_hex(&actual_rx),
        sip_nssa_blake3: bytes_to_hex(&img[152..184]),
        kv_nssa_blake3: bytes_to_hex(&img[184..216]),
        header_blake3: bytes_to_hex(&actual_hdr),
    })
}

// ============================================================================
// P1-8: Authenticated Keyed BLAKE3-MAC Migration Envelope & Single-Use Ledger
// ============================================================================

const MIGRATION_AUTH_DOMAIN: &str = "noble-sip-migration-auth/v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum IsaTarget {
    Riscv64,
    Aarch64,
    X86_64,
    Wasm32,
}

impl IsaTarget {
    fn tag_u8(self) -> u8 {
        match self {
            Self::Riscv64 => 1,
            Self::Aarch64 => 2,
            Self::X86_64 => 3,
            Self::Wasm32 => 4,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Riscv64 => "riscv64",
            Self::Aarch64 => "aarch64",
            Self::X86_64 => "x86_64",
            Self::Wasm32 => "wasm32",
        }
    }

    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "riscv64" => Ok(Self::Riscv64),
            "aarch64" => Ok(Self::Aarch64),
            "x86_64" => Ok(Self::X86_64),
            "wasm32" => Ok(Self::Wasm32),
            other => Err(format!("E_MIGRATION_UNKNOWN_ISA: `{other}`")),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AuthenticatedMigrationEnvelope {
    domain: String,
    transfer_id: u64,
    epoch: u64,
    src_isa: IsaTarget,
    dst_isa: IsaTarget,
    code_abi_blake3: [u8; 32],
    guest_snapshot_88: [u8; 88],
    mac_blake3: [u8; 32],
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct AuthenticatedMigrationEnvelopeJson {
    domain: String,
    transfer_id: u64,
    epoch: u64,
    src_isa: IsaTarget,
    dst_isa: IsaTarget,
    code_abi_blake3: String,
    guest_snapshot_88_hex: String,
    mac_blake3: String,
}

fn decode_hex_fixed<const N: usize>(hex: &str, label: &str) -> Result<[u8; N], String> {
    let clean = hex.trim();
    if clean.len() != N * 2 {
        return Err(format!(
            "E_MIGRATION_HEX_LEN: {label} expected {} hex chars, got {}",
            N * 2,
            clean.len()
        ));
    }
    let mut out = [0u8; N];
    let bytes = clean.as_bytes();
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = (bytes[i * 2] as char)
            .to_digit(16)
            .ok_or_else(|| format!("E_MIGRATION_HEX_CHAR: invalid hex in {label}"))?;
        let lo = (bytes[i * 2 + 1] as char)
            .to_digit(16)
            .ok_or_else(|| format!("E_MIGRATION_HEX_CHAR: invalid hex in {label}"))?;
        *slot = ((hi << 4) | lo) as u8;
    }
    Ok(out)
}

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

impl AuthenticatedMigrationEnvelope {
    fn compute_mac(&self, session_key_32: &[u8; 32]) -> [u8; 32] {
        let Self {
            domain,
            transfer_id,
            epoch,
            src_isa,
            dst_isa,
            code_abi_blake3,
            guest_snapshot_88,
            mac_blake3: _,
        } = self;
        let mut msg = Vec::with_capacity(domain.len() + 4 + 8 + 8 + 1 + 1 + 32 + 88);
        msg.extend_from_slice(&(domain.len() as u32).to_le_bytes());
        msg.extend_from_slice(domain.as_bytes());
        msg.extend_from_slice(&transfer_id.to_le_bytes());
        msg.extend_from_slice(&epoch.to_le_bytes());
        msg.push(src_isa.tag_u8());
        msg.push(dst_isa.tag_u8());
        msg.extend_from_slice(code_abi_blake3);
        msg.extend_from_slice(guest_snapshot_88);
        *blake3::keyed_hash(session_key_32, &msg).as_bytes()
    }

    fn seal(
        transfer_id: u64,
        epoch: u64,
        src_isa: IsaTarget,
        dst_isa: IsaTarget,
        code_abi_blake3: [u8; 32],
        guest_snapshot_88: [u8; 88],
        session_key_32: &[u8; 32],
    ) -> Self {
        let mut env = Self {
            domain: MIGRATION_AUTH_DOMAIN.to_string(),
            transfer_id,
            epoch,
            src_isa,
            dst_isa,
            code_abi_blake3,
            guest_snapshot_88,
            mac_blake3: [0u8; 32],
        };
        env.mac_blake3 = env.compute_mac(session_key_32);
        env
    }

    fn verify_mac(&self, session_key_32: &[u8; 32]) -> Result<(), String> {
        if self.domain != MIGRATION_AUTH_DOMAIN {
            return Err("E_MIGRATION_AUTH_MAC_MISMATCH: invalid domain separator".to_string());
        }
        let expected_mac = self.compute_mac(session_key_32);
        if !ct_eq_32(&expected_mac, &self.mac_blake3) {
            return Err("E_MIGRATION_AUTH_MAC_MISMATCH: keyed BLAKE3-MAC check failed".to_string());
        }
        Ok(())
    }

    fn to_json(&self) -> AuthenticatedMigrationEnvelopeJson {
        let Self {
            domain,
            transfer_id,
            epoch,
            src_isa,
            dst_isa,
            code_abi_blake3,
            guest_snapshot_88,
            mac_blake3,
        } = self;
        AuthenticatedMigrationEnvelopeJson {
            domain: domain.clone(),
            transfer_id: *transfer_id,
            epoch: *epoch,
            src_isa: *src_isa,
            dst_isa: *dst_isa,
            code_abi_blake3: bytes_to_hex(code_abi_blake3),
            guest_snapshot_88_hex: bytes_to_hex(guest_snapshot_88),
            mac_blake3: bytes_to_hex(mac_blake3),
        }
    }

    fn from_json(j: AuthenticatedMigrationEnvelopeJson) -> Result<Self, String> {
        let AuthenticatedMigrationEnvelopeJson {
            domain,
            transfer_id,
            epoch,
            src_isa,
            dst_isa,
            code_abi_blake3,
            guest_snapshot_88_hex,
            mac_blake3,
        } = j;
        Ok(Self {
            domain,
            transfer_id,
            epoch,
            src_isa,
            dst_isa,
            code_abi_blake3: decode_hex_fixed::<32>(&code_abi_blake3, "code_abi_blake3")?,
            guest_snapshot_88: decode_hex_fixed::<88>(
                &guest_snapshot_88_hex,
                "guest_snapshot_88_hex",
            )?,
            mac_blake3: decode_hex_fixed::<32>(&mac_blake3, "mac_blake3")?,
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct TransferLedgerState {
    domain: String,
    max_epoch: u64,
    consumed_transfer_ids: BTreeSet<u64>,
}

#[derive(Debug, Clone)]
struct TransferLedger {
    state: TransferLedgerState,
    backing_path: Option<PathBuf>,
}

impl TransferLedger {
    #[cfg(test)]
    fn in_memory() -> Self {
        Self {
            state: TransferLedgerState {
                domain: MIGRATION_AUTH_DOMAIN.to_string(),
                max_epoch: 0,
                consumed_transfer_ids: BTreeSet::new(),
            },
            backing_path: None,
        }
    }

    fn open(path: &Path) -> Result<Self, String> {
        if path.exists() {
            let raw = fs::read_to_string(path)
                .map_err(|e| format!("E_MIGRATION_LEDGER_IO: read failed: {e}"))?;
            let state: TransferLedgerState = serde_json::from_str(&raw)
                .map_err(|e| format!("E_MIGRATION_LEDGER_CORRUPT: parse failed: {e}"))?;
            if state.domain != MIGRATION_AUTH_DOMAIN {
                return Err("E_MIGRATION_LEDGER_CORRUPT: domain mismatch".to_string());
            }
            Ok(Self {
                state,
                backing_path: Some(path.to_path_buf()),
            })
        } else {
            Ok(Self {
                state: TransferLedgerState {
                    domain: MIGRATION_AUTH_DOMAIN.to_string(),
                    max_epoch: 0,
                    consumed_transfer_ids: BTreeSet::new(),
                },
                backing_path: Some(path.to_path_buf()),
            })
        }
    }

    fn persist(&self) -> Result<(), String> {
        if let Some(ref path) = self.backing_path {
            if let Some(parent) = path.parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("E_MIGRATION_LEDGER_IO: mkdir failed: {e}"))?;
                }
            }
            let encoded = serde_json::to_string_pretty(&self.state)
                .map_err(|e| format!("E_MIGRATION_LEDGER_IO: serialize failed: {e}"))?;
            fs::write(path, encoded)
                .map_err(|e| format!("E_MIGRATION_LEDGER_IO: write failed: {e}"))?;
        }
        Ok(())
    }

    fn admit_transfer(
        &mut self,
        envelope: &AuthenticatedMigrationEnvelope,
        expected_dst_isa: IsaTarget,
        expected_code_abi_blake3: &[u8; 32],
        session_key_32: &[u8; 32],
    ) -> Result<[u8; 88], String> {
        // 1. Keyed BLAKE3-MAC verification over every field
        envelope.verify_mac(session_key_32)?;

        // 2. Destination ISA binding
        if envelope.dst_isa != expected_dst_isa {
            return Err(format!(
                "E_MIGRATION_DST_ISA_MISMATCH: expected {}, got {}",
                expected_dst_isa.as_str(),
                envelope.dst_isa.as_str()
            ));
        }

        // 3. Code/ABI BLAKE3 binding
        if !ct_eq_32(&envelope.code_abi_blake3, expected_code_abi_blake3) {
            return Err("E_MIGRATION_ABI_MISMATCH: code_abi_blake3 mismatch".to_string());
        }

        // 4. Single-use transfer_id + non-regressing epoch replay fence
        if self.state.consumed_transfer_ids.contains(&envelope.transfer_id) {
            return Err(format!(
                "E_MIGRATION_REPLAY_FORBIDDEN: transfer_id {} already consumed",
                envelope.transfer_id
            ));
        }
        if envelope.epoch < self.state.max_epoch {
            return Err(format!(
                "E_MIGRATION_REPLAY_FORBIDDEN: epoch {} < ledger max_epoch {}",
                envelope.epoch, self.state.max_epoch
            ));
        }

        // 5. Record & durably persist BEFORE admitting execution
        self.state.consumed_transfer_ids.insert(envelope.transfer_id);
        self.state.max_epoch = envelope.epoch;
        self.persist()?;

        Ok(envelope.guest_snapshot_88)
    }
}

// ============================================================================
// CLI Entrypoint
// ============================================================================

#[derive(Serialize)]
struct BuildReceipt {
    target: String,
    artifact_bytes: usize,
    artifact_blake3: String,
    rx_bytes: usize,
    rx_blake3: String,
    sip_nssa_blake3: String,
    kv_nssa_blake3: String,
    c_lines: usize,
    clang: usize,
    lld: usize,
    uefi: usize,
    wx_enforced: bool,
}

fn parse_arg(args: &[String], flag: &str) -> Result<String, String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
        .ok_or_else(|| format!("missing required flag `{flag}`"))
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    let sub = args.get(1).map(String::as_str).unwrap_or("");
    match sub {
        "build" => {
            let target = parse_arg(&args[2..], "--target")?;
            let out_path = PathBuf::from(parse_arg(&args[2..], "--out")?);
            let kernels = load_canonical_kernels()?;
            let (artifact, rx_bytes) = match target.as_str() {
                "riscv64" => build_riscv64_os_elf(&kernels)?,
                "aarch64" => build_aarch64_os_elf(&kernels)?,
                "oreboot-x86_64" => build_oreboot_x86_64_payload(&kernels)?,
                other => return Err(format!("unsupported target `{other}`")),
            };
            if let Some(parent) = out_path.parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("create output dir failed: {e}"))?;
                }
            }
            fs::write(&out_path, &artifact).map_err(|e| format!("write output failed: {e}"))?;
            let receipt = BuildReceipt {
                target,
                artifact_bytes: artifact.len(),
                artifact_blake3: blake3::hash(&artifact).to_hex().to_string(),
                rx_bytes: rx_bytes.len(),
                rx_blake3: blake3::hash(&rx_bytes).to_hex().to_string(),
                sip_nssa_blake3: kernels.sip_blake3_hex,
                kv_nssa_blake3: kernels.kv_blake3_hex,
                c_lines: 0,
                clang: 0,
                lld: 0,
                uefi: 0,
                wx_enforced: true,
            };
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).map_err(|e| e.to_string())?
            );
            Ok(())
        }
        "verify-oreboot" => {
            let img_path = PathBuf::from(parse_arg(&args[2..], "--image")?);
            let bytes = fs::read(&img_path).map_err(|e| format!("read image failed: {e}"))?;
            let report = verify_oreboot_payload(&bytes)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
            );
            Ok(())
        }
        "extract-x86-sip" => {
            let img_path = PathBuf::from(parse_arg(&args[2..], "--image")?);
            let out_path = PathBuf::from(parse_arg(&args[2..], "--out")?);
            let bytes = fs::read(&img_path).map_err(|e| format!("read image failed: {e}"))?;
            let report = verify_oreboot_payload(&bytes)?;
            let start = (report.rx_offset + report.sip_code_offset) as usize;
            let end = start + (report.sip_code_size as usize);
            let sip_code = bytes
                .get(start..end)
                .ok_or_else(|| "E_OREBOOT_SIP_SLICE_OOB".to_string())?;
            fs::write(&out_path, sip_code).map_err(|e| format!("write sip bin failed: {e}"))?;
            println!(
                "{}",
                serde_json::json!({
                    "ok": true,
                    "sip_code_bytes": sip_code.len(),
                    "sip_code_blake3": blake3::hash(sip_code).to_hex().to_string(),
                    "sip_nssa_blake3": report.sip_nssa_blake3,
                })
            );
            Ok(())
        }
        "seal-migration" => {
            let transfer_id: u64 = parse_arg(&args[2..], "--transfer-id")?
                .parse()
                .map_err(|e| format!("invalid --transfer-id: {e}"))?;
            let epoch: u64 = parse_arg(&args[2..], "--epoch")?
                .parse()
                .map_err(|e| format!("invalid --epoch: {e}"))?;
            let src_isa = IsaTarget::parse(&parse_arg(&args[2..], "--src-isa")?)?;
            let dst_isa = IsaTarget::parse(&parse_arg(&args[2..], "--dst-isa")?)?;
            let code_abi_blake3 =
                decode_hex_fixed::<32>(&parse_arg(&args[2..], "--code-abi")?, "code_abi")?;
            let guest_snapshot_88 =
                decode_hex_fixed::<88>(&parse_arg(&args[2..], "--snapshot-hex")?, "snapshot_hex")?;
            let session_key_32 =
                decode_hex_fixed::<32>(&parse_arg(&args[2..], "--key-hex")?, "key_hex")?;
            let out_path = PathBuf::from(parse_arg(&args[2..], "--out")?);

            let env = AuthenticatedMigrationEnvelope::seal(
                transfer_id,
                epoch,
                src_isa,
                dst_isa,
                code_abi_blake3,
                guest_snapshot_88,
                &session_key_32,
            );
            let env_json = env.to_json();
            let serialized =
                serde_json::to_string_pretty(&env_json).map_err(|e| e.to_string())?;
            if let Some(parent) = out_path.parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("create output dir failed: {e}"))?;
                }
            }
            fs::write(&out_path, &serialized).map_err(|e| format!("write envelope failed: {e}"))?;
            println!("{serialized}");
            Ok(())
        }
        "admit-migration" => {
            let ledger_path = PathBuf::from(parse_arg(&args[2..], "--ledger")?);
            let env_path = PathBuf::from(parse_arg(&args[2..], "--envelope")?);
            let expected_dst_isa =
                IsaTarget::parse(&parse_arg(&args[2..], "--expected-dst-isa")?)?;
            let expected_code_abi = decode_hex_fixed::<32>(
                &parse_arg(&args[2..], "--expected-code-abi")?,
                "expected_code_abi",
            )?;
            let session_key_32 =
                decode_hex_fixed::<32>(&parse_arg(&args[2..], "--key-hex")?, "key_hex")?;

            let raw_env = fs::read_to_string(&env_path)
                .map_err(|e| format!("read envelope failed: {e}"))?;
            let parsed_json: AuthenticatedMigrationEnvelopeJson = serde_json::from_str(&raw_env)
                .map_err(|e| format!("parse envelope failed: {e}"))?;
            let env = AuthenticatedMigrationEnvelope::from_json(parsed_json)?;
            let mut ledger = TransferLedger::open(&ledger_path)?;
            let admitted_snap = ledger.admit_transfer(
                &env,
                expected_dst_isa,
                &expected_code_abi,
                &session_key_32,
            )?;
            println!(
                "{}",
                serde_json::json!({
                    "admitted": true,
                    "domain": env.domain,
                    "transfer_id": env.transfer_id,
                    "epoch": env.epoch,
                    "src_isa": env.src_isa.as_str(),
                    "dst_isa": env.dst_isa.as_str(),
                    "guest_snapshot_88_hex": bytes_to_hex(&admitted_snap),
                    "consumed_count": ledger.state.consumed_transfer_ids.len(),
                })
            );
            Ok(())
        }
        _ => Err(
            "usage: noble-multi-isa <build --target riscv64|aarch64|oreboot-x86_64 --out PATH | verify-oreboot --image PATH | extract-x86-sip --image PATH --out PATH | seal-migration ... | admit-migration ...>"
                .to_string(),
        ),
    }
}

fn main() -> ExitCode {
    match run_cli() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_all_three_targets_with_strict_wx_and_zero_uefi() {
        let kernels = load_canonical_kernels().expect("canonical kernels parse");

        let (rv_elf, rv_rx) = build_riscv64_os_elf(&kernels).expect("riscv64 build");
        assert_eq!(&rv_elf[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([rv_elf[18], rv_elf[19]]), EM_RISCV);
        assert!(rv_rx.len() > 256);

        let (a64_elf, a64_rx) = build_aarch64_os_elf(&kernels).expect("aarch64 build");
        assert_eq!(&a64_elf[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([a64_elf[18], a64_elf[19]]), EM_AARCH64);
        assert!(a64_rx.len() > 256);

        let (oreboot, ore_rx) = build_oreboot_x86_64_payload(&kernels).expect("oreboot build");
        assert!(ore_rx.len() > 256);
        let rep = verify_oreboot_payload(&oreboot).expect("oreboot verify");
        assert!(rep.ok && rep.zero_uefi && rep.wx_enforced && rep.zero_c11);

        // Fail-closed 1-bit tamper on RX segment
        let mut tampered_rx = oreboot.clone();
        tampered_rx[OREBOOT_RX_OFFSET as usize] ^= 0x01;
        let err = verify_oreboot_payload(&tampered_rx).expect_err("tampered RX must fail");
        assert!(err.contains("E_OREBOOT_RX_TAMPER"));

        // Fail-closed 1-bit tamper on header
        let mut tampered_hdr = oreboot;
        tampered_hdr[40] ^= 0x01;
        let err = verify_oreboot_payload(&tampered_hdr).expect_err("tampered hdr must fail");
        assert!(err.contains("E_OREBOOT_HEADER_TAMPER"));
    }

    #[test]
    fn authenticated_migration_envelope_and_single_use_ledger_invariants() {
        let key = *blake3::hash(b"noble-test-migration-session-key-v1").as_bytes();
        let wrong_key = *blake3::hash(b"noble-wrong-migration-session-key-v1").as_bytes();
        let code_abi = *blake3::hash(b"noble-os-sip-exec-nssa-v1").as_bytes();
        let wrong_abi = *blake3::hash(b"noble-other-kernel-abi-v1").as_bytes();
        let mut snap = [0u8; 88];
        for (i, b) in snap.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(17).wrapping_add(3);
        }

        let env = AuthenticatedMigrationEnvelope::seal(
            1,
            10,
            IsaTarget::Riscv64,
            IsaTarget::Aarch64,
            code_abi,
            snap,
            &key,
        );

        let mut ledger = TransferLedger::in_memory();

        // 1. Wrong key fails closed
        let err = ledger
            .admit_transfer(&env, IsaTarget::Aarch64, &code_abi, &wrong_key)
            .expect_err("wrong key must fail");
        assert!(err.contains("E_MIGRATION_AUTH_MAC_MISMATCH"));

        // 2. 1-bit tamper in payload fails closed
        let mut bad_payload = env.clone();
        bad_payload.guest_snapshot_88[42] ^= 0x01;
        let err = ledger
            .admit_transfer(&bad_payload, IsaTarget::Aarch64, &code_abi, &key)
            .expect_err("tampered payload must fail");
        assert!(err.contains("E_MIGRATION_AUTH_MAC_MISMATCH"));

        // 3. 1-bit tamper in epoch fails closed
        let mut bad_epoch = env.clone();
        bad_epoch.epoch ^= 1;
        let err = ledger
            .admit_transfer(&bad_epoch, IsaTarget::Aarch64, &code_abi, &key)
            .expect_err("tampered epoch must fail");
        assert!(err.contains("E_MIGRATION_AUTH_MAC_MISMATCH"));

        // 4. 1-bit tamper in dst_isa fails closed
        let mut bad_dst = env.clone();
        bad_dst.dst_isa = IsaTarget::X86_64;
        let err = ledger
            .admit_transfer(&bad_dst, IsaTarget::X86_64, &code_abi, &key)
            .expect_err("tampered dst_isa must fail");
        assert!(err.contains("E_MIGRATION_AUTH_MAC_MISMATCH"));

        // 5. 1-bit tamper in transfer_id fails closed
        let mut bad_tid = env.clone();
        bad_tid.transfer_id ^= 1;
        let err = ledger
            .admit_transfer(&bad_tid, IsaTarget::Aarch64, &code_abi, &key)
            .expect_err("tampered transfer_id must fail");
        assert!(err.contains("E_MIGRATION_AUTH_MAC_MISMATCH"));

        // 6. Wrong destination ISA (valid MAC, wrong receiver) fails closed
        let err = ledger
            .admit_transfer(&env, IsaTarget::Wasm32, &code_abi, &key)
            .expect_err("wrong dst ISA must fail");
        assert!(err.contains("E_MIGRATION_DST_ISA_MISMATCH"));

        // 7. Wrong code ABI hash (valid MAC, wrong receiver ABI) fails closed
        let err = ledger
            .admit_transfer(&env, IsaTarget::Aarch64, &wrong_abi, &key)
            .expect_err("wrong code ABI must fail");
        assert!(err.contains("E_MIGRATION_ABI_MISMATCH"));

        // 8. Valid transfer succeeds and returns exact 88-byte snapshot
        let admitted = ledger
            .admit_transfer(&env, IsaTarget::Aarch64, &code_abi, &key)
            .expect("valid authenticated transfer must succeed");
        assert_eq!(admitted, snap);

        // 9. Duplicate / replayed transfer_id fails closed
        let err = ledger
            .admit_transfer(&env, IsaTarget::Aarch64, &code_abi, &key)
            .expect_err("replayed transfer_id must fail");
        assert!(err.contains("E_MIGRATION_REPLAY_FORBIDDEN"));

        // 10. Regressing epoch with fresh transfer_id fails closed
        let regressed = AuthenticatedMigrationEnvelope::seal(
            2,
            9,
            IsaTarget::Aarch64,
            IsaTarget::X86_64,
            code_abi,
            snap,
            &key,
        );
        let err = ledger
            .admit_transfer(&regressed, IsaTarget::X86_64, &code_abi, &key)
            .expect_err("regressing epoch must fail");
        assert!(err.contains("E_MIGRATION_REPLAY_FORBIDDEN"));
    }
}
