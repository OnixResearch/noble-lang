#![forbid(unsafe_code)]
//! NSSA-2A Untrusted `StoreWorld` x86_64 Machine-Code Compiler, Contiguous `call rel32` Linker,
//! and Hardened `-nostdlib` ELF64 `.so` Packager (`noble-lower`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - This module is 100% **UNTRUSTED** and emits **ZERO** Lean source code, **ZERO** proof
//!   tactics, and **ZERO** authoritative theorem statements!
//! - Output is strictly:
//!   1. A loader-view-clean W^X ELF64 `ET_DYN` shared object (`PT_LOAD(R)`, `PT_LOAD(RX)`,
//!      `PT_LOAD(RW)`, `PT_DYNAMIC`, non-exec `PT_GNU_STACK`, zero relocations, zero `DT_NEEDED`),
//!      exporting the entry symbol at `vaddr = 0x1000` (`size = linked_text_bytes.len()`) and
//!      every linked callee at its exact 16-byte-aligned offset.
//!   2. A strictly data-only `StoreWorldWitness` (`noble-store-world-witness/v1`) carrying ONLY
//!      untrusted layout hints (`program`, `fn_name`, `caller_len`, `linked_text_len`,
//!      `frame_bytes`, `static_stack_bound_bytes`, and callee offsets/hashes).
//! - Trusted `noble-pcc verify-store-world-pcc` independently extracts actual machine bytes
//!   from the ELF64 `PT_LOAD` segment, generates its own consumer-owned hash-pinned Lean
//!   statement binding `validateStoreWorldLinked_sound` + `checkStoreWorldSafe_sound`, and
//!   verifies it via SHA-256-pinned Lean 4.35 + `nanoda_bin` (strict 8 MB stack) +
//!   `leanchecker-paranoid --fresh`.

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry, LoadWidth, ScalarBinOp};
pub use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_sw_store, seq_sw_stmts, MemRegionClass,
    StoreWidth, StoreWorldCalleeStore, StoreWorldSsaProgram, StoreWorldStmt,
    UnifiedStoreWorldCallee,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

use crate::nssa_call_emit::{
    package_linked_pic_elf64_so, CallSitePatch, ExportedTextSymbol, EPILOGUE_LEN, PROLOGUE_LEN,
};

/// Canonical schema tag for strictly data-only `StoreWorld` layout witnesses.
pub const STORE_WORLD_WITNESS_SCHEMA: &str = "noble-store-world-witness/v1";

/// Supported canonical `StoreWorld` programs lowered by this untrusted compiler.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StoreWorldProgramKind {
    /// Big-endian round-trip wire echo exercising `loadBE` / `storeBE` across `u8..u64` (`366 B`).
    WireEchoBe,
    /// Packed-BE wire decode + fixed-capacity open-addressed KV `SET`/`GET`/`DEL` transaction
    /// linked with `fnv1a_hash_u8` + `bytes_eq_avx512` (`2,846 B` caller / `3,030 B` linked).
    KvWireTx,
}

impl StoreWorldProgramKind {
    /// Parse CLI selector accepting snake_case or Lean camelCase aliases.
    pub fn parse_cli(raw: &str) -> Result<Self, CallError> {
        match raw.trim() {
            "wire_echo_be" | "wire-echo-be" | "wireEchoBE" => Ok(Self::WireEchoBe),
            "kv_wire_tx" | "kv-wire-tx" | "kvWireTx" => Ok(Self::KvWireTx),
            other => Err(CallError::new(
                "E_STORE_WORLD_UNKNOWN_PROGRAM",
                format!(
                    "unknown StoreWorld program `{other}` (expected `wire_echo_be` or `kv_wire_tx`)"
                ),
            )),
        }
    }

    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wire_echo_be",
            Self::KvWireTx => "kv_wire_tx",
        }
    }
}

/// Untrusted compiler representation of a complete `StoreWorld` function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldProg {
    pub program: String,
    pub fn_name: String,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub ret_slot: usize,
    pub body: StoreWorldStmt,
    pub callee_names: Vec<String>,
    pub ssa_blake3: Option<String>,
}

/// Strictly data-only callee layout entry inside `StoreWorldWitness`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeWitness {
    pub callee_idx: usize,
    pub name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
}

/// Strictly data-only untrusted layout witness (`noble-store-world-witness/v1`).
/// Contains ZERO Lean source, ZERO proof scripts, and ZERO tactics!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldWitness {
    pub schema: String,
    pub program: String,
    pub fn_name: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callees: Vec<StoreWorldCalleeWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
}

/// Full untrusted compiled & linked `StoreWorld` artifact produced by `noble-lower`.
/// Contains ZERO Lean source or proof tactics!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledStoreWorldArtifact {
    pub program: String,
    pub fn_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub caller_blake3: String,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub stmt_count: usize,
    pub call_site_count: usize,
    pub witness: StoreWorldWitness,
    pub call_sites: Vec<CallSitePatch>,
    #[serde(skip)]
    pub caller_bytes: Vec<u8>,
    #[serde(skip)]
    pub linked_text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// Type alias for generic `.nssa` -> linked ELF `StoreWorld` compilation output.
pub type StoreWorldCompiledOutput = CompiledStoreWorldArtifact;

// ============================================================================
// Exact x86_64 Instruction Encoders (System V AMD64 PIC, StoreWorld Extension)
// ============================================================================

const MODRM_RAX: u8 = 0x84;
const MODRM_RCX: u8 = 0x8c;
const MODRM_RDX: u8 = 0x94;
const MODRM_RSI: u8 = 0xb4;
const MODRM_RDI: u8 = 0xbc;

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

fn slot_disp32(slot: usize) -> Result<[u8; 4], CallError> {
    let off = slot.checked_mul(8).ok_or_else(|| {
        CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("slot offset overflow for slot {slot}"),
        )
    })?;
    let off_u32 = u32::try_from(off).map_err(|_| {
        CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("slot offset {off} exceeds u32"),
        )
    })?;
    Ok(off_u32.to_le_bytes())
}

fn emit_load_slot(out: &mut Vec<u8>, modrm_reg: u8, slot: usize) -> Result<(), CallError> {
    let disp = slot_disp32(slot)?;
    out.extend_from_slice(&[0x48, 0x8b, modrm_reg, 0x24]);
    out.extend_from_slice(&disp);
    Ok(())
}

fn emit_store_slot(out: &mut Vec<u8>, modrm_reg: u8, slot: usize) -> Result<(), CallError> {
    let disp = slot_disp32(slot)?;
    out.extend_from_slice(&[0x48, 0x89, modrm_reg, 0x24]);
    out.extend_from_slice(&disp);
    Ok(())
}

fn load_core_bytes(width: LoadWidth) -> &'static [u8] {
    match width {
        LoadWidth::U8 => &[0x48, 0x0f, 0xb6, 0x04, 0x0f],
        LoadWidth::U16 => &[0x48, 0x0f, 0xb7, 0x04, 0x0f],
        LoadWidth::U32 => &[0x8b, 0x04, 0x0f],
        LoadWidth::U64 => &[0x48, 0x8b, 0x04, 0x0f],
    }
}

fn load_be_core_bytes(width: LoadWidth) -> &'static [u8] {
    match width {
        LoadWidth::U8 => &[0x48, 0x0f, 0xb6, 0x04, 0x0f],
        LoadWidth::U16 => &[0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x86, 0xe0],
        LoadWidth::U32 => &[0x8b, 0x04, 0x0f, 0x0f, 0xc8],
        LoadWidth::U64 => &[0x48, 0x8b, 0x04, 0x0f, 0x48, 0x0f, 0xc8],
    }
}

fn store_core_bytes(width: StoreWidth) -> &'static [u8] {
    match width {
        StoreWidth::U8 => &[0x88, 0x04, 0x0f],
        StoreWidth::U16 => &[0x66, 0x89, 0x04, 0x0f],
        StoreWidth::U32 => &[0x89, 0x04, 0x0f],
        StoreWidth::U64 => &[0x48, 0x89, 0x04, 0x0f],
    }
}

fn store_be_core_bytes(width: StoreWidth) -> &'static [u8] {
    match width {
        StoreWidth::U8 => &[0x88, 0x04, 0x0f],
        StoreWidth::U16 => &[0x86, 0xe0, 0x66, 0x89, 0x04, 0x0f],
        StoreWidth::U32 => &[0x0f, 0xc8, 0x89, 0x04, 0x0f],
        StoreWidth::U64 => &[0x48, 0x0f, 0xc8, 0x48, 0x89, 0x04, 0x0f],
    }
}

fn binop_core_bytes(op: ScalarBinOp) -> &'static [u8] {
    match op {
        ScalarBinOp::Add => &[0x48, 0x01, 0xc8],
        ScalarBinOp::Sub => &[0x48, 0x29, 0xc8],
        ScalarBinOp::Mul => &[0x48, 0x0f, 0xaf, 0xc1],
        ScalarBinOp::Band => &[0x48, 0x21, 0xc8],
        ScalarBinOp::Bor => &[0x48, 0x09, 0xc8],
        ScalarBinOp::Bxor => &[0x48, 0x31, 0xc8],
        ScalarBinOp::Shl => &[0x48, 0xd3, 0xe0],
        ScalarBinOp::Shr => &[0x48, 0xd3, 0xe8],
        ScalarBinOp::Eq => &[0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
        ScalarBinOp::Ne => &[0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
        ScalarBinOp::Ult => &[0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
        ScalarBinOp::Ule => &[0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
        ScalarBinOp::Slt => &[0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
        ScalarBinOp::Sle => &[0x48, 0x39, 0xc8, 0x0f, 0x9e, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
    }
}

/// Exact encoded byte length of any `StoreWorldStmt`.
pub fn sw_stmt_encoded_len(stmt: &StoreWorldStmt) -> usize {
    match stmt {
        StoreWorldStmt::Nop => 0,
        StoreWorldStmt::SetConst { .. } => 18,
        StoreWorldStmt::Copy { .. } => 16,
        StoreWorldStmt::BinOp { op, .. } => 16 + binop_core_bytes(*op).len() + 8,
        StoreWorldStmt::Load { width, .. } => 16 + load_core_bytes(*width).len() + 8,
        StoreWorldStmt::LoadBE { width, .. } => 16 + load_be_core_bytes(*width).len() + 8,
        StoreWorldStmt::Store { width, .. } => 24 + store_core_bytes(*width).len(),
        StoreWorldStmt::StoreBE { width, .. } => 24 + store_be_core_bytes(*width).len(),
        StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
            8 * args.len() + 13
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => 22 + sw_stmt_encoded_len(then_body) + sw_stmt_encoded_len(else_body),
        StoreWorldStmt::ForLoop { body, .. } => 59 + sw_stmt_encoded_len(body),
        StoreWorldStmt::Pair(a, b) => sw_stmt_encoded_len(a) + sw_stmt_encoded_len(b),
    }
}

fn emit_sw_stmt(
    stmt: &StoreWorldStmt,
    callees: &[StoreWorldCalleeWitness],
    out: &mut Vec<u8>,
    call_sites: &mut Vec<CallSitePatch>,
) -> Result<(), CallError> {
    let start_len = out.len();
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            out.extend_from_slice(&[0x48, 0xb8]);
            out.extend_from_slice(&imm.to_le_bytes());
            emit_store_slot(out, MODRM_RAX, *dst)?;
        }
        StoreWorldStmt::Copy { dst, src } => {
            emit_load_slot(out, MODRM_RAX, *src)?;
            emit_store_slot(out, MODRM_RAX, *dst)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            emit_load_slot(out, MODRM_RAX, *lhs)?;
            emit_load_slot(out, MODRM_RCX, *rhs)?;
            out.extend_from_slice(binop_core_bytes(*op));
            emit_store_slot(out, MODRM_RAX, *dst)?;
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            emit_load_slot(out, MODRM_RDI, *base)?;
            emit_load_slot(out, MODRM_RCX, *idx)?;
            out.extend_from_slice(load_core_bytes(*width));
            emit_store_slot(out, MODRM_RAX, *dst)?;
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            emit_load_slot(out, MODRM_RDI, *base)?;
            emit_load_slot(out, MODRM_RCX, *idx)?;
            out.extend_from_slice(load_be_core_bytes(*width));
            emit_store_slot(out, MODRM_RAX, *dst)?;
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            emit_load_slot(out, MODRM_RDI, *base)?;
            emit_load_slot(out, MODRM_RCX, *idx)?;
            emit_load_slot(out, MODRM_RAX, *val)?;
            out.extend_from_slice(store_core_bytes(*width));
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            emit_load_slot(out, MODRM_RDI, *base)?;
            emit_load_slot(out, MODRM_RCX, *idx)?;
            emit_load_slot(out, MODRM_RAX, *val)?;
            out.extend_from_slice(store_be_core_bytes(*width));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let entry = callees.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_STORE_WORLD_UNKNOWN_CALLEE",
                    format!("callee index {callee_idx} missing from StoreWorld link table"),
                )
            })?;
            if entry.raw_text_blake3 != callee_hash.as_str() {
                return Err(CallError::new(
                    "E_STORE_WORLD_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != link entry raw BLAKE3 `{}`",
                        entry.raw_text_blake3
                    ),
                ));
            }
            if args.len() != entry.arity || args.len() > 4 {
                return Err(CallError::new(
                    "E_STORE_WORLD_ARITY_MISMATCH",
                    format!(
                        "call to `{}` passes {} args, contract expects {}",
                        entry.name,
                        args.len(),
                        entry.arity
                    ),
                ));
            }
            for (i, &arg_slot) in args.iter().enumerate() {
                let reg = match i {
                    0 => MODRM_RDI,
                    1 => MODRM_RSI,
                    2 => MODRM_RDX,
                    3 => MODRM_RCX,
                    _ => unreachable!(),
                };
                emit_load_slot(out, reg, arg_slot)?;
            }
            let call_site_pc = out.len();
            let rel = (entry.target_offset as i64) - (call_site_pc as i64 + 5);
            let disp32 = i32::try_from(rel).map_err(|_| {
                CallError::new(
                    "E_STORE_WORLD_REL32_RANGE",
                    format!("call rel32 displacement {rel} out of i32 range"),
                )
            })?;
            out.push(0xe8);
            out.extend_from_slice(&disp32.to_le_bytes());
            emit_store_slot(out, MODRM_RAX, *dst)?;
            call_sites.push(CallSitePatch {
                call_site_pc,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.as_str().to_string(),
                target_offset: entry.target_offset,
                disp32,
            });
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let then_len = sw_stmt_encoded_len(then_body);
            let else_len = sw_stmt_encoded_len(else_body);
            let je_disp = i32::try_from(then_len + 5).map_err(|_| {
                CallError::new("E_STORE_WORLD_EMIT", "ifNz then-branch exceeds i32 rel32")
            })?;
            let jmp_disp = i32::try_from(else_len).map_err(|_| {
                CallError::new("E_STORE_WORLD_EMIT", "ifNz else-branch exceeds i32 rel32")
            })?;
            emit_load_slot(out, MODRM_RAX, *cond)?;
            out.extend_from_slice(&[0x48, 0x85, 0xc0, 0x0f, 0x84]);
            out.extend_from_slice(&je_disp.to_le_bytes());
            emit_sw_stmt(then_body, callees, out, call_sites)?;
            out.push(0xe9);
            out.extend_from_slice(&jmp_disp.to_le_bytes());
            emit_sw_stmt(else_body, callees, out, call_sites)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if iter_slot == count_slot {
                return Err(CallError::new(
                    "E_STORE_WORLD_EMIT",
                    format!("forLoop iterSlot ({iter_slot}) must not equal countSlot"),
                ));
            }
            let body_len = sw_stmt_encoded_len(body);
            let exit_disp = i32::try_from(body_len + 24).map_err(|_| {
                CallError::new("E_STORE_WORLD_EMIT", "forLoop body exceeds i32 rel32")
            })?;
            let back_disp = -i32::try_from(body_len + 49).map_err(|_| {
                CallError::new("E_STORE_WORLD_EMIT", "forLoop back-edge exceeds i32 rel32")
            })?;
            out.extend_from_slice(&[0x31, 0xc0]); // xor eax, eax
            emit_store_slot(out, MODRM_RAX, *iter_slot)?;
            emit_load_slot(out, MODRM_RAX, *iter_slot)?;
            emit_load_slot(out, MODRM_RCX, *count_slot)?;
            out.extend_from_slice(&[0x48, 0x39, 0xc8, 0x0f, 0x83]); // cmp rax, rcx; jae
            out.extend_from_slice(&exit_disp.to_le_bytes());
            emit_sw_stmt(body, callees, out, call_sites)?;
            emit_load_slot(out, MODRM_RAX, *iter_slot)?;
            out.extend_from_slice(&[0x48, 0xff, 0xc0]); // inc rax
            emit_store_slot(out, MODRM_RAX, *iter_slot)?;
            out.push(0xe9); // jmp
            out.extend_from_slice(&back_disp.to_le_bytes());
        }
        StoreWorldStmt::Pair(a, b) => {
            emit_sw_stmt(a, callees, out, call_sites)?;
            emit_sw_stmt(b, callees, out, call_sites)?;
        }
    }
    debug_assert_eq!(out.len() - start_len, sw_stmt_encoded_len(stmt));
    Ok(())
}

// ============================================================================
// Canonical `StoreWorld` Program Builders (`wire_echo_be` & `kv_wire_tx`)
// ============================================================================

/// Build the canonical `wire_echo_be` `StoreWorldProg` (`12` slots, `96 B` frame, `366 B` code).
pub fn build_wire_echo_be_prog() -> StoreWorldProg {
    use LoadWidth as LW;
    use MemRegionClass::Ram;
    use StoreWidth as SW;
    use StoreWorldStmt as S;

    let body = seq_sw_stmts(vec![
        S::SetConst { dst: 4, imm: 0 },
        S::SetConst { dst: 5, imm: 1 },
        S::SetConst { dst: 6, imm: 3 },
        S::SetConst { dst: 7, imm: 7 },
        S::LoadBE {
            rc: Ram,
            width: LW::U8,
            dst: 8,
            base: 0,
            idx: 4,
        },
        S::StoreBE {
            rc: Ram,
            width: SW::U8,
            base: 1,
            idx: 4,
            val: 8,
        },
        S::LoadBE {
            rc: Ram,
            width: LW::U16,
            dst: 9,
            base: 0,
            idx: 5,
        },
        S::StoreBE {
            rc: Ram,
            width: SW::U16,
            base: 1,
            idx: 5,
            val: 9,
        },
        S::LoadBE {
            rc: Ram,
            width: LW::U32,
            dst: 10,
            base: 0,
            idx: 6,
        },
        S::StoreBE {
            rc: Ram,
            width: SW::U32,
            base: 1,
            idx: 6,
            val: 10,
        },
        S::LoadBE {
            rc: Ram,
            width: LW::U64,
            dst: 11,
            base: 0,
            idx: 7,
        },
        S::StoreBE {
            rc: Ram,
            width: SW::U64,
            base: 1,
            idx: 7,
            val: 11,
        },
    ]);

    StoreWorldProg {
        program: StoreWorldProgramKind::WireEchoBe.canonical_name().to_string(),
        fn_name: "wire_echo_be".to_string(),
        num_slots: 12,
        frame_bytes: 96,
        ret_slot: 11,
        body,
        callee_names: Vec::new(),
        ssa_blake3: None,
    }
}

/// Build the canonical `kv_wire_tx` `StoreWorldProg` (`44` slots, `352 B` frame,
/// `2,846 B` caller + `fnv1a_hash_u8` + `bytes_eq_avx512` = `3,030 B` linked).
pub fn build_kv_wire_tx_prog(reg: &CalleeRegistry) -> Result<StoreWorldProg, CallError> {
    use LoadWidth as LW;
    use MemRegionClass::Ram;
    use ScalarBinOp as Op;
    use StoreWidth as SW;
    use StoreWorldStmt as S;

    let fnv1a_rec = reg.find_by_name("fnv1a_hash_u8").ok_or_else(|| {
        CallError::new(
            "E_STORE_WORLD_UNKNOWN_CALLEE",
            "builtin callee `fnv1a_hash_u8` missing from registry",
        )
    })?;
    let bytes_eq_rec = reg.find_by_name("bytes_eq_avx512").ok_or_else(|| {
        CallError::new(
            "E_STORE_WORLD_UNKNOWN_CALLEE",
            "builtin callee `bytes_eq_avx512` missing from registry",
        )
    })?;
    let fnv1a_hash = Blake3Hex::parse(&fnv1a_rec.raw_text_blake3)?;
    let bytes_eq_hash = Blake3Hex::parse(&bytes_eq_rec.raw_text_blake3)?;

    const KV_S_TBL: usize = 0;
    const KV_S_MASK: usize = 1;
    const KV_S_FRM: usize = 2;
    const KV_S_LEN: usize = 3;
    const KV_S_RET: usize = 4;
    const KV_S_C0: usize = 5;
    const KV_S_C1: usize = 6;
    const KV_S_C2: usize = 7;
    const KV_S_C3: usize = 8;
    const KV_S_C4: usize = 9;
    const KV_S_C6: usize = 10;
    const KV_S_C8: usize = 11;
    const KV_S_C12: usize = 12;
    const KV_S_C16: usize = 13;
    const KV_S_C24: usize = 14;
    const KV_S_C32: usize = 15;
    const KV_S_CMAGIC: usize = 16;
    const KV_S_CMAXPROBE: usize = 17;
    const KV_S_MAGIC: usize = 18;
    const KV_S_OP: usize = 19;
    const KV_S_KLEN: usize = 20;
    const KV_S_VAL: usize = 21;
    const KV_S_KEYPTR: usize = 22;
    const KV_S_NEEDLEN: usize = 23;
    const KV_S_COND: usize = 24;
    const KV_S_TMP: usize = 25;
    const KV_S_HASH: usize = 27;
    const KV_S_PROBE: usize = 28;
    const KV_S_DONE: usize = 29;
    const KV_S_FOUND: usize = 30;
    const KV_S_FOUNDIDX: usize = 31;
    const KV_S_FOUNDVAL: usize = 32;
    const KV_S_HASFREE: usize = 33;
    const KV_S_FREEIDX: usize = 34;
    const KV_S_ENTRY: usize = 35;
    const KV_S_ENTRYKEY: usize = 36;
    const KV_S_IDX: usize = 37;
    const KV_S_OFF: usize = 38;
    const KV_S_ESTATE: usize = 39;
    const KV_S_EHASH: usize = 40;
    const KV_S_EKLEN: usize = 41;
    const KV_S_EQ: usize = 42;
    const KV_S_KI: usize = 43;

    let if_nz = |cond: usize, t: StoreWorldStmt, e: StoreWorldStmt| S::IfNz {
        cond,
        then_body: Box::new(t),
        else_body: Box::new(e),
    };

    let probe_body = if_nz(
        KV_S_DONE,
        S::Nop,
        seq_sw_stmts(vec![
            S::BinOp {
                op: Op::Add,
                dst: KV_S_TMP,
                lhs: KV_S_HASH,
                rhs: KV_S_PROBE,
            },
            S::BinOp {
                op: Op::Band,
                dst: KV_S_IDX,
                lhs: KV_S_TMP,
                rhs: KV_S_MASK,
            },
            S::BinOp {
                op: Op::Shl,
                dst: KV_S_OFF,
                lhs: KV_S_IDX,
                rhs: KV_S_C6,
            },
            S::BinOp {
                op: Op::Add,
                dst: KV_S_ENTRY,
                lhs: KV_S_TBL,
                rhs: KV_S_OFF,
            },
            S::BinOp {
                op: Op::Add,
                dst: KV_S_ENTRYKEY,
                lhs: KV_S_ENTRY,
                rhs: KV_S_C32,
            },
            S::Load {
                rc: Ram,
                width: LW::U64,
                dst: KV_S_ESTATE,
                base: KV_S_ENTRY,
                idx: KV_S_C0,
            },
            S::BinOp {
                op: Op::Eq,
                dst: KV_S_COND,
                lhs: KV_S_ESTATE,
                rhs: KV_S_C0,
            },
            if_nz(
                KV_S_COND,
                seq_sw_stmts(vec![
                    if_nz(
                        KV_S_HASFREE,
                        S::Nop,
                        seq_sw_stmts(vec![
                            S::SetConst {
                                dst: KV_S_HASFREE,
                                imm: 1,
                            },
                            S::Copy {
                                dst: KV_S_FREEIDX,
                                src: KV_S_IDX,
                            },
                        ]),
                    ),
                    S::SetConst {
                        dst: KV_S_DONE,
                        imm: 1,
                    },
                ]),
                seq_sw_stmts(vec![
                    S::BinOp {
                        op: Op::Eq,
                        dst: KV_S_COND,
                        lhs: KV_S_ESTATE,
                        rhs: KV_S_C1,
                    },
                    if_nz(
                        KV_S_COND,
                        seq_sw_stmts(vec![
                            S::Load {
                                rc: Ram,
                                width: LW::U64,
                                dst: KV_S_EHASH,
                                base: KV_S_ENTRY,
                                idx: KV_S_C8,
                            },
                            S::BinOp {
                                op: Op::Eq,
                                dst: KV_S_COND,
                                lhs: KV_S_EHASH,
                                rhs: KV_S_HASH,
                            },
                            if_nz(
                                KV_S_COND,
                                seq_sw_stmts(vec![
                                    S::Load {
                                        rc: Ram,
                                        width: LW::U64,
                                        dst: KV_S_EKLEN,
                                        base: KV_S_ENTRY,
                                        idx: KV_S_C16,
                                    },
                                    S::BinOp {
                                        op: Op::Eq,
                                        dst: KV_S_COND,
                                        lhs: KV_S_EKLEN,
                                        rhs: KV_S_KLEN,
                                    },
                                    if_nz(
                                        KV_S_COND,
                                        seq_sw_stmts(vec![
                                            S::Call {
                                                dst: KV_S_EQ,
                                                callee_idx: 1,
                                                callee_hash: bytes_eq_hash.clone(),
                                                args: vec![KV_S_ENTRYKEY, KV_S_KEYPTR, KV_S_KLEN],
                                            },
                                            if_nz(
                                                KV_S_EQ,
                                                seq_sw_stmts(vec![
                                                    S::SetConst {
                                                        dst: KV_S_FOUND,
                                                        imm: 1,
                                                    },
                                                    S::Copy {
                                                        dst: KV_S_FOUNDIDX,
                                                        src: KV_S_IDX,
                                                    },
                                                    S::Load {
                                                        rc: Ram,
                                                        width: LW::U64,
                                                        dst: KV_S_FOUNDVAL,
                                                        base: KV_S_ENTRY,
                                                        idx: KV_S_C24,
                                                    },
                                                    S::SetConst {
                                                        dst: KV_S_DONE,
                                                        imm: 1,
                                                    },
                                                ]),
                                                S::Nop,
                                            ),
                                        ]),
                                        S::Nop,
                                    ),
                                ]),
                                S::Nop,
                            ),
                        ]),
                        seq_sw_stmts(vec![if_nz(
                            KV_S_HASFREE,
                            S::Nop,
                            seq_sw_stmts(vec![
                                S::SetConst {
                                    dst: KV_S_HASFREE,
                                    imm: 1,
                                },
                                S::Copy {
                                    dst: KV_S_FREEIDX,
                                    src: KV_S_IDX,
                                },
                            ]),
                        )]),
                    ),
                ]),
            ),
        ]),
    );

    let key_copy_body = seq_sw_stmts(vec![
        S::Load {
            rc: Ram,
            width: LW::U8,
            dst: KV_S_TMP,
            base: KV_S_KEYPTR,
            idx: KV_S_KI,
        },
        S::Store {
            rc: Ram,
            width: SW::U8,
            base: KV_S_ENTRYKEY,
            idx: KV_S_KI,
            val: KV_S_TMP,
        },
    ]);

    let dispatch_stmt = seq_sw_stmts(vec![
        S::BinOp {
            op: Op::Eq,
            dst: KV_S_COND,
            lhs: KV_S_OP,
            rhs: KV_S_C1,
        },
        if_nz(
            KV_S_COND,
            if_nz(
                KV_S_FOUND,
                seq_sw_stmts(vec![
                    S::BinOp {
                        op: Op::Shl,
                        dst: KV_S_TMP,
                        lhs: KV_S_FOUNDVAL,
                        rhs: KV_S_C8,
                    },
                    S::BinOp {
                        op: Op::Bor,
                        dst: KV_S_RET,
                        lhs: KV_S_TMP,
                        rhs: KV_S_C4,
                    },
                ]),
                S::SetConst {
                    dst: KV_S_RET,
                    imm: 0,
                },
            ),
            seq_sw_stmts(vec![
                S::BinOp {
                    op: Op::Eq,
                    dst: KV_S_COND,
                    lhs: KV_S_OP,
                    rhs: KV_S_C2,
                },
                if_nz(
                    KV_S_COND,
                    if_nz(
                        KV_S_FOUND,
                        seq_sw_stmts(vec![
                            S::BinOp {
                                op: Op::Band,
                                dst: KV_S_IDX,
                                lhs: KV_S_FOUNDIDX,
                                rhs: KV_S_MASK,
                            },
                            S::BinOp {
                                op: Op::Shl,
                                dst: KV_S_OFF,
                                lhs: KV_S_IDX,
                                rhs: KV_S_C6,
                            },
                            S::BinOp {
                                op: Op::Add,
                                dst: KV_S_ENTRY,
                                lhs: KV_S_TBL,
                                rhs: KV_S_OFF,
                            },
                            S::Store {
                                rc: Ram,
                                width: SW::U64,
                                base: KV_S_ENTRY,
                                idx: KV_S_C24,
                                val: KV_S_VAL,
                            },
                            S::SetConst {
                                dst: KV_S_RET,
                                imm: 4,
                            },
                        ]),
                        if_nz(
                            KV_S_HASFREE,
                            seq_sw_stmts(vec![
                                S::BinOp {
                                    op: Op::Band,
                                    dst: KV_S_IDX,
                                    lhs: KV_S_FREEIDX,
                                    rhs: KV_S_MASK,
                                },
                                S::BinOp {
                                    op: Op::Shl,
                                    dst: KV_S_OFF,
                                    lhs: KV_S_IDX,
                                    rhs: KV_S_C6,
                                },
                                S::BinOp {
                                    op: Op::Add,
                                    dst: KV_S_ENTRY,
                                    lhs: KV_S_TBL,
                                    rhs: KV_S_OFF,
                                },
                                S::BinOp {
                                    op: Op::Add,
                                    dst: KV_S_ENTRYKEY,
                                    lhs: KV_S_ENTRY,
                                    rhs: KV_S_C32,
                                },
                                S::Store {
                                    rc: Ram,
                                    width: SW::U64,
                                    base: KV_S_ENTRY,
                                    idx: KV_S_C0,
                                    val: KV_S_C1,
                                },
                                S::Store {
                                    rc: Ram,
                                    width: SW::U64,
                                    base: KV_S_ENTRY,
                                    idx: KV_S_C8,
                                    val: KV_S_HASH,
                                },
                                S::Store {
                                    rc: Ram,
                                    width: SW::U64,
                                    base: KV_S_ENTRY,
                                    idx: KV_S_C16,
                                    val: KV_S_KLEN,
                                },
                                S::Store {
                                    rc: Ram,
                                    width: SW::U64,
                                    base: KV_S_ENTRY,
                                    idx: KV_S_C24,
                                    val: KV_S_VAL,
                                },
                                S::ForLoop {
                                    count_slot: KV_S_KLEN,
                                    iter_slot: KV_S_KI,
                                    body: Box::new(key_copy_body),
                                },
                                S::SetConst {
                                    dst: KV_S_RET,
                                    imm: 4,
                                },
                            ]),
                            S::SetConst {
                                dst: KV_S_RET,
                                imm: 3,
                            },
                        ),
                    ),
                    if_nz(
                        KV_S_FOUND,
                        seq_sw_stmts(vec![
                            S::BinOp {
                                op: Op::Band,
                                dst: KV_S_IDX,
                                lhs: KV_S_FOUNDIDX,
                                rhs: KV_S_MASK,
                            },
                            S::BinOp {
                                op: Op::Shl,
                                dst: KV_S_OFF,
                                lhs: KV_S_IDX,
                                rhs: KV_S_C6,
                            },
                            S::BinOp {
                                op: Op::Add,
                                dst: KV_S_ENTRY,
                                lhs: KV_S_TBL,
                                rhs: KV_S_OFF,
                            },
                            S::Store {
                                rc: Ram,
                                width: SW::U64,
                                base: KV_S_ENTRY,
                                idx: KV_S_C0,
                                val: KV_S_C2,
                            },
                            S::SetConst {
                                dst: KV_S_RET,
                                imm: 4,
                            },
                        ]),
                        S::SetConst {
                            dst: KV_S_RET,
                            imm: 0,
                        },
                    ),
                ),
            ]),
        ),
    ]);

    let body = seq_sw_stmts(vec![
        S::SetConst {
            dst: KV_S_RET,
            imm: 0,
        },
        S::SetConst {
            dst: KV_S_C0,
            imm: 0,
        },
        S::SetConst {
            dst: KV_S_C1,
            imm: 1,
        },
        S::SetConst {
            dst: KV_S_C2,
            imm: 2,
        },
        S::SetConst {
            dst: KV_S_C3,
            imm: 3,
        },
        S::SetConst {
            dst: KV_S_C4,
            imm: 4,
        },
        S::SetConst {
            dst: KV_S_C6,
            imm: 6,
        },
        S::SetConst {
            dst: KV_S_C8,
            imm: 8,
        },
        S::SetConst {
            dst: KV_S_C12,
            imm: 12,
        },
        S::SetConst {
            dst: KV_S_C16,
            imm: 16,
        },
        S::SetConst {
            dst: KV_S_C24,
            imm: 24,
        },
        S::SetConst {
            dst: KV_S_C32,
            imm: 32,
        },
        S::SetConst {
            dst: KV_S_CMAGIC,
            imm: 0x4E42,
        },
        S::SetConst {
            dst: KV_S_CMAXPROBE,
            imm: 8,
        },
        S::BinOp {
            op: Op::Ult,
            dst: KV_S_COND,
            lhs: KV_S_LEN,
            rhs: KV_S_C12,
        },
        if_nz(
            KV_S_COND,
            S::SetConst {
                dst: KV_S_RET,
                imm: 1,
            },
            seq_sw_stmts(vec![
                S::LoadBE {
                    rc: Ram,
                    width: LW::U16,
                    dst: KV_S_MAGIC,
                    base: KV_S_FRM,
                    idx: KV_S_C0,
                },
                S::Load {
                    rc: Ram,
                    width: LW::U8,
                    dst: KV_S_OP,
                    base: KV_S_FRM,
                    idx: KV_S_C2,
                },
                S::Load {
                    rc: Ram,
                    width: LW::U8,
                    dst: KV_S_KLEN,
                    base: KV_S_FRM,
                    idx: KV_S_C3,
                },
                S::LoadBE {
                    rc: Ram,
                    width: LW::U64,
                    dst: KV_S_VAL,
                    base: KV_S_FRM,
                    idx: KV_S_C4,
                },
                S::BinOp {
                    op: Op::Ne,
                    dst: KV_S_COND,
                    lhs: KV_S_MAGIC,
                    rhs: KV_S_CMAGIC,
                },
                if_nz(
                    KV_S_COND,
                    S::SetConst {
                        dst: KV_S_RET,
                        imm: 2,
                    },
                    seq_sw_stmts(vec![
                        S::BinOp {
                            op: Op::Ult,
                            dst: KV_S_COND,
                            lhs: KV_S_OP,
                            rhs: KV_S_C1,
                        },
                        if_nz(
                            KV_S_COND,
                            S::SetConst {
                                dst: KV_S_RET,
                                imm: 2,
                            },
                            seq_sw_stmts(vec![
                                S::BinOp {
                                    op: Op::Ult,
                                    dst: KV_S_COND,
                                    lhs: KV_S_C3,
                                    rhs: KV_S_OP,
                                },
                                if_nz(
                                    KV_S_COND,
                                    S::SetConst {
                                        dst: KV_S_RET,
                                        imm: 2,
                                    },
                                    seq_sw_stmts(vec![
                                        S::BinOp {
                                            op: Op::Ult,
                                            dst: KV_S_COND,
                                            lhs: KV_S_KLEN,
                                            rhs: KV_S_C1,
                                        },
                                        if_nz(
                                            KV_S_COND,
                                            S::SetConst {
                                                dst: KV_S_RET,
                                                imm: 2,
                                            },
                                            seq_sw_stmts(vec![
                                                S::BinOp {
                                                    op: Op::Ult,
                                                    dst: KV_S_COND,
                                                    lhs: KV_S_C32,
                                                    rhs: KV_S_KLEN,
                                                },
                                                if_nz(
                                                    KV_S_COND,
                                                    S::SetConst {
                                                        dst: KV_S_RET,
                                                        imm: 2,
                                                    },
                                                    seq_sw_stmts(vec![
                                                        S::BinOp {
                                                            op: Op::Add,
                                                            dst: KV_S_NEEDLEN,
                                                            lhs: KV_S_KLEN,
                                                            rhs: KV_S_C12,
                                                        },
                                                        S::BinOp {
                                                            op: Op::Ult,
                                                            dst: KV_S_COND,
                                                            lhs: KV_S_LEN,
                                                            rhs: KV_S_NEEDLEN,
                                                        },
                                                        if_nz(
                                                            KV_S_COND,
                                                            S::SetConst {
                                                                dst: KV_S_RET,
                                                                imm: 1,
                                                            },
                                                            seq_sw_stmts(vec![
                                                                S::BinOp {
                                                                    op: Op::Add,
                                                                    dst: KV_S_KEYPTR,
                                                                    lhs: KV_S_FRM,
                                                                    rhs: KV_S_C12,
                                                                },
                                                                S::Call {
                                                                    dst: KV_S_HASH,
                                                                    callee_idx: 0,
                                                                    callee_hash: fnv1a_hash.clone(),
                                                                    args: vec![
                                                                        KV_S_KEYPTR,
                                                                        KV_S_KLEN,
                                                                    ],
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_DONE,
                                                                    imm: 0,
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_FOUND,
                                                                    imm: 0,
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_FOUNDIDX,
                                                                    imm: 0,
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_FOUNDVAL,
                                                                    imm: 0,
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_HASFREE,
                                                                    imm: 0,
                                                                },
                                                                S::SetConst {
                                                                    dst: KV_S_FREEIDX,
                                                                    imm: 0,
                                                                },
                                                                S::ForLoop {
                                                                    count_slot: KV_S_CMAXPROBE,
                                                                    iter_slot: KV_S_PROBE,
                                                                    body: Box::new(probe_body),
                                                                },
                                                                dispatch_stmt,
                                                            ]),
                                                        ),
                                                    ]),
                                                ),
                                            ]),
                                        ),
                                    ]),
                                ),
                            ]),
                        ),
                    ]),
                ),
            ]),
        ),
    ]);

    Ok(StoreWorldProg {
        program: StoreWorldProgramKind::KvWireTx.canonical_name().to_string(),
        fn_name: "kv_wire_tx".to_string(),
        num_slots: 44,
        frame_bytes: 352,
        ret_slot: KV_S_RET,
        body,
        callee_names: vec!["fnv1a_hash_u8".to_string(), "bytes_eq_avx512".to_string()],
        ssa_blake3: None,
    })
}

/// Compile and link a canonical `StoreWorld` program (`wire_echo_be` or `kv_wire_tx`)
/// into a standalone `-nostdlib` PIC ELF64 `.so` + strictly data-only `StoreWorldWitness`.
pub fn compile_store_world_program(
    kind: StoreWorldProgramKind,
    fn_name_override: Option<&str>,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut prog = match kind {
        StoreWorldProgramKind::WireEchoBe => build_wire_echo_be_prog(),
        StoreWorldProgramKind::KvWireTx => build_kv_wire_tx_prog(&reg)?,
    };
    if let Some(name) = fn_name_override {
        let trimmed = name.trim();
        if !trimmed.is_empty() {
            prog.fn_name = trimmed.to_string();
        }
    }
    compile_and_link_store_world(&prog, &reg)
}

/// Compile and link ANY valid consumer-authored `StoreWorld` `.nssa` program (including `call_sw`
/// invocations of certified mutable `StoreWorld` callees from `sw_store`) into a standalone
/// `-nostdlib` PIC ELF64 `.so` + strictly data-only `StoreWorldWitness` (zero Lean emission!).
pub fn compile_store_world_ssa_with_sw_store(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<StoreWorldCompiledOutput, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed: StoreWorldSsaProgram = parse_store_world_ssa_with_sw_store(ssa_src, &reg, sw_store)?;
    let fn_name = match fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        Some(custom) => custom.to_string(),
        None => parsed.fn_name().to_string(),
    };
    compile_and_link_parsed_store_world(&parsed, &fn_name, &reg, sw_store)
}

/// Compile and link ANY valid consumer-authored `StoreWorld` `.nssa` program into a standalone
/// `-nostdlib` PIC ELF64 `.so` + strictly data-only `StoreWorldWitness` (zero Lean emission!).
pub fn compile_store_world_ssa_to_linked_elf(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<StoreWorldCompiledOutput, CallError> {
    compile_store_world_ssa_with_sw_store(ssa_src, fn_name_override, None)
}

fn sw_max_callee_call_stack_witness(
    stmt: &StoreWorldStmt,
    callees: &[StoreWorldCalleeWitness],
) -> usize {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. } => 0,
        StoreWorldStmt::Call { callee_idx, .. } | StoreWorldStmt::CallSW { callee_idx, .. } => {
            callees
                .get(*callee_idx)
                .map(|c| 8 + c.static_stack_bytes)
                .unwrap_or(0)
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => sw_max_callee_call_stack_witness(then_body, callees)
            .max(sw_max_callee_call_stack_witness(else_body, callees)),
        StoreWorldStmt::ForLoop { body, .. } => sw_max_callee_call_stack_witness(body, callees),
        StoreWorldStmt::Pair(a, b) => sw_max_callee_call_stack_witness(a, callees)
            .max(sw_max_callee_call_stack_witness(b, callees)),
    }
}

fn compile_and_link_parsed_store_world(
    parsed: &StoreWorldSsaProgram,
    fn_name: &str,
    reg: &CalleeRegistry,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    let unified = parsed.unified_link_callees();
    let caller_len = PROLOGUE_LEN + sw_stmt_encoded_len(parsed.body()) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(unified.len());
    let mut callee_text_blobs = Vec::with_capacity(unified.len());

    for (idx, entry) in unified.iter().enumerate() {
        if entry.callee_idx() != idx {
            return Err(CallError::new(
                "E_STORE_WORLD_EMIT",
                format!(
                    "non-contiguous unified callee index {} (expected {idx})",
                    entry.callee_idx()
                ),
            ));
        }
        match entry {
            UnifiedStoreWorldCallee::Builtin(c) => {
                let rec = reg.find_by_name(&c.canonical_name).ok_or_else(|| {
                    CallError::new(
                        "E_STORE_WORLD_UNKNOWN_CALLEE",
                        format!("builtin callee `{}` not found in registry", c.canonical_name),
                    )
                })?;
                CalleeRegistry::verify_record_integrity(rec)?;
                witness_callees.push(StoreWorldCalleeWitness {
                    callee_idx: idx,
                    name: rec.canonical_name.clone(),
                    ssa_blake3: rec.ssa_blake3.clone(),
                    raw_text_blake3: rec.raw_text_blake3.clone(),
                    text_blake3: rec.text_blake3.clone(),
                    target_offset: cursor,
                    byte_len: rec.text_bytes.len(),
                    arity: rec.arity,
                    static_stack_bytes: rec.static_stack_bytes,
                });
                callee_text_blobs.push(rec.text_bytes.clone());
                cursor = align_up_16(cursor + rec.text_bytes.len());
            }
            UnifiedStoreWorldCallee::StoreWorld(sw) => {
                let store = sw_store.ok_or_else(|| {
                    CallError::new(
                        "E_STORE_WORLD_UNKNOWN_CALLEE",
                        format!(
                            "StoreWorld callee `{}` requires --callee-store",
                            sw.canonical_name
                        ),
                    )
                })?;
                let rec = store
                    .find_by_ssa_and_raw_hash(sw.ssa_blake3.as_str(), sw.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        CallError::new(
                            "E_STORE_WORLD_UNKNOWN_CALLEE",
                            format!(
                                "StoreWorld callee `{}` (ssa={}, raw={}) missing from callee store",
                                sw.canonical_name, sw.ssa_blake3, sw.raw_text_blake3
                            ),
                        )
                    })?;
                StoreWorldCalleeStore::verify_record_integrity(rec)?;
                witness_callees.push(StoreWorldCalleeWitness {
                    callee_idx: idx,
                    name: rec.canonical_name.clone(),
                    ssa_blake3: rec.ssa_blake3.as_str().to_string(),
                    raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
                    text_blake3: rec.text_blake3.as_str().to_string(),
                    target_offset: cursor,
                    byte_len: rec.text_bytes.len(),
                    arity: rec.arity,
                    static_stack_bytes: rec.static_stack_bytes,
                });
                callee_text_blobs.push(rec.text_bytes.clone());
                cursor = align_up_16(cursor + rec.text_bytes.len());
            }
        }
    }

    emit_linked_store_world_artifact(
        &format!("ssa:{}", parsed.fn_name()),
        fn_name,
        Some(parsed.ssa_blake3().to_string()),
        parsed.num_slots(),
        parsed.frame_bytes(),
        parsed.ret_slot(),
        parsed.body(),
        caller_len,
        cursor,
        witness_callees,
        callee_text_blobs,
    )
}

/// Generic untrusted `StoreWorld` x86_64 PIC compiler + `call rel32` linker + ELF64 packager.
pub fn compile_and_link_store_world(
    prog: &StoreWorldProg,
    reg: &CalleeRegistry,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    // Pass 1: Resolve callees and assign strictly ascending 16-byte-aligned target offsets.
    let caller_len = PROLOGUE_LEN + sw_stmt_encoded_len(&prog.body) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(prog.callee_names.len());
    let mut callee_text_blobs = Vec::with_capacity(prog.callee_names.len());

    for (idx, cname) in prog.callee_names.iter().enumerate() {
        let rec = reg.find_by_name(cname).ok_or_else(|| {
            CallError::new(
                "E_STORE_WORLD_UNKNOWN_CALLEE",
                format!("callee `{cname}` not found in builtin callee registry"),
            )
        })?;
        CalleeRegistry::verify_record_integrity(rec)?;
        witness_callees.push(StoreWorldCalleeWitness {
            callee_idx: idx,
            name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            target_offset: cursor,
            byte_len: rec.text_bytes.len(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
        });
        callee_text_blobs.push(rec.text_bytes.clone());
        cursor = align_up_16(cursor + rec.text_bytes.len());
    }

    emit_linked_store_world_artifact(
        &prog.program,
        &prog.fn_name,
        prog.ssa_blake3.clone(),
        prog.num_slots,
        prog.frame_bytes,
        prog.ret_slot,
        &prog.body,
        caller_len,
        cursor,
        witness_callees,
        callee_text_blobs,
    )
}

#[allow(clippy::too_many_arguments)]
fn emit_linked_store_world_artifact(
    program: &str,
    fn_name: &str,
    ssa_blake3: Option<String>,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: &StoreWorldStmt,
    caller_len: usize,
    cursor: usize,
    witness_callees: Vec<StoreWorldCalleeWitness>,
    callee_text_blobs: Vec<Vec<u8>>,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    if num_slots < 4 {
        return Err(CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("num_slots ({num_slots}) must be >= 4"),
        ));
    }
    if !frame_bytes.is_multiple_of(16)
        || frame_bytes < num_slots * 8
        || frame_bytes >= (1usize << 31)
    {
        return Err(CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("invalid frame_bytes {frame_bytes} for {num_slots} slots"),
        ));
    }
    if ret_slot >= num_slots {
        return Err(CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("ret_slot {ret_slot} out of bounds for {num_slots} slots"),
        ));
    }

    // Pass 2: Emit caller bytes (System V Prologue + Body + Epilogue) with patched rel32 calls.
    let mut caller_bytes = Vec::with_capacity(caller_len);
    let frame_u32 = u32::try_from(frame_bytes)
        .map_err(|_| CallError::new("E_STORE_WORLD_EMIT", "frame_bytes exceeds u32"))?;
    caller_bytes.push(0x53); // push rbx
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xec]); // sub rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    emit_store_slot(&mut caller_bytes, MODRM_RDI, 0)?;
    emit_store_slot(&mut caller_bytes, MODRM_RSI, 1)?;
    emit_store_slot(&mut caller_bytes, MODRM_RDX, 2)?;
    emit_store_slot(&mut caller_bytes, MODRM_RCX, 3)?;
    debug_assert_eq!(caller_bytes.len(), PROLOGUE_LEN);

    let mut call_sites = Vec::new();
    emit_sw_stmt(body, &witness_callees, &mut caller_bytes, &mut call_sites)?;

    emit_load_slot(&mut caller_bytes, MODRM_RAX, ret_slot)?;
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xc4]); // add rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    caller_bytes.push(0x5b); // pop rbx
    caller_bytes.push(0xc3); // ret
    debug_assert_eq!(caller_bytes.len(), caller_len);

    // Assemble contiguous linked `.text` image (`0xCC` INT3 trap padding between functions).
    let mut linked_text_bytes = Vec::with_capacity(cursor);
    linked_text_bytes.extend_from_slice(&caller_bytes);
    for (entry, blob) in witness_callees.iter().zip(callee_text_blobs.iter()) {
        debug_assert!(entry.target_offset >= linked_text_bytes.len());
        linked_text_bytes.resize(entry.target_offset, 0xCC);
        linked_text_bytes.extend_from_slice(blob);
    }

    let extra_syms: Vec<ExportedTextSymbol> = witness_callees
        .iter()
        .map(|e| ExportedTextSymbol {
            name: e.name.clone(),
            offset_in_text: e.target_offset,
            size: e.byte_len,
        })
        .collect();
    let elf_bytes = package_linked_pic_elf64_so(fn_name, &linked_text_bytes, &extra_syms)?;

    let max_callee_call_stack = sw_max_callee_call_stack_witness(body, &witness_callees);
    let static_stack_bound_bytes = 8 + frame_bytes + max_callee_call_stack;
    let caller_blake3 = hash_pcc_text_bytes(&caller_bytes);
    let linked_text_blake3 = hash_pcc_text_bytes(&linked_text_bytes);
    let raw_linked_text_blake3 = blake3::hash(&linked_text_bytes).to_hex().to_string();

    let witness = StoreWorldWitness {
        schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
        program: program.to_string(),
        fn_name: fn_name.to_string(),
        caller_len: caller_bytes.len(),
        linked_text_len: linked_text_bytes.len(),
        frame_bytes,
        static_stack_bound_bytes,
        callees: witness_callees,
        ssa_blake3: ssa_blake3.clone(),
    };

    Ok(CompiledStoreWorldArtifact {
        program: program.to_string(),
        fn_name: fn_name.to_string(),
        ssa_blake3,
        num_slots,
        frame_bytes,
        static_stack_bound_bytes,
        caller_len: caller_bytes.len(),
        linked_text_len: linked_text_bytes.len(),
        caller_blake3,
        linked_text_blake3,
        raw_linked_text_blake3,
        stmt_count: body.stmt_count(),
        call_site_count: call_sites.len(),
        witness,
        call_sites,
        caller_bytes,
        linked_text_bytes,
        elf_bytes,
    })
}

/// Format lowercase hex for diagnostic receipts (never authoritative for PCC!).
pub fn store_world_text_hex_diagnostic(art: &CompiledStoreWorldArtifact) -> String {
    bytes_to_hex(&art.linked_text_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn store_world_emit_contains_zero_lean_source_or_tactics() {
        let full_src = include_str!("store_world_emit.rs");
        let prod_src = full_src.split("#[cfg(test)]").next().unwrap_or(full_src);
        for forbidden in [
            "import X86_64StoreWorldSem",
            "validateStoreWorldLinked_sound",
            "checkStoreWorldSafe_sound",
            "#print axioms",
            "theorem ",
            "lean_proof_tactic",
        ] {
            // Strip doc comments (`//!` and `///`) when checking emission code so TCB comments
            // explaining what is forbidden do not self-trigger while code literals are caught.
            let code_only: String = prod_src
                .lines()
                .filter(|line| {
                    let t = line.trim_start();
                    !t.starts_with("//!") && !t.starts_with("///") && !t.starts_with("//")
                })
                .collect::<Vec<_>>()
                .join("\n");
            assert!(
                !code_only.contains(forbidden),
                "TCB VIOLATION: untrusted store_world_emit.rs must NEVER emit Lean token `{forbidden}`!"
            );
        }
    }

    #[test]
    fn compile_wire_echo_be_exact_layout_and_loader_view_elf() {
        let art = compile_store_world_program(StoreWorldProgramKind::WireEchoBe, None)
            .expect("compile wire_echo_be");
        assert_eq!(art.caller_len, 366);
        assert_eq!(art.linked_text_len, 366);
        assert_eq!(art.frame_bytes, 96);
        assert_eq!(art.static_stack_bound_bytes, 104);
        assert_eq!(art.witness.callees.len(), 0);
        assert_eq!(&art.elf_bytes[0..4], b"\x7fELF");

        let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &art.elf_bytes,
            "wire_echo_be",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("loader-view ELF extraction for wire_echo_be");
        assert_eq!(extracted.bytes, art.linked_text_bytes);
    }

    #[test]
    fn compile_kv_wire_tx_exact_layout_and_loader_view_elf() {
        let art = compile_store_world_program(StoreWorldProgramKind::KvWireTx, None)
            .expect("compile kv_wire_tx");
        assert_eq!(art.caller_len, 2846);
        assert_eq!(art.linked_text_len, 3030);
        assert_eq!(art.frame_bytes, 352);
        assert_eq!(art.static_stack_bound_bytes, 368);
        assert_eq!(art.witness.callees.len(), 2);
        assert_eq!(art.witness.callees[0].name, "fnv1a_hash_u8");
        assert_eq!(art.witness.callees[0].target_offset, 2848);
        assert_eq!(art.witness.callees[0].byte_len, 47);
        assert_eq!(art.witness.callees[1].name, "bytes_eq_avx512");
        assert_eq!(art.witness.callees[1].target_offset, 2896);
        assert_eq!(art.witness.callees[1].byte_len, 134);
        assert_eq!(&art.elf_bytes[0..4], b"\x7fELF");

        let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &art.elf_bytes,
            "kv_wire_tx",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("loader-view ELF extraction for kv_wire_tx");
        assert_eq!(extracted.bytes, art.linked_text_bytes);

        // Witness must round-trip cleanly as strictly data-only JSON.
        let json = serde_json::to_string(&art.witness).expect("serialize witness");
        let back: StoreWorldWitness = serde_json::from_str(&json).expect("deserialize witness");
        assert_eq!(back, art.witness);
    }

    #[test]
    fn compile_and_eval_unseen_resp_cmd_router_and_counter_ring_tx_ssa() {
        use noble_ssa::nssa_store_world_ir::eval_store_world_ssa;
        use std::collections::BTreeMap;

        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. RESP2 command router (`kernels/nssa2/resp_cmd_router.nssa`)
        let resp_src = include_str!("../../../kernels/nssa2/resp_cmd_router.nssa");
        let resp_art = compile_store_world_ssa_to_linked_elf(resp_src, None)
            .expect("compile resp_cmd_router.nssa");
        assert_eq!(resp_art.program, "ssa:resp_cmd_router");
        assert_eq!(resp_art.fn_name, "resp_cmd_router");
        assert!(resp_art.ssa_blake3.as_deref().is_some_and(|h| h.len() == 64));
        assert_eq!(resp_art.witness.callees.len(), 0);
        let resp_extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &resp_art.elf_bytes,
            "resp_cmd_router",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract resp_cmd_router ELF");
        assert_eq!(resp_extracted.bytes, resp_art.linked_text_bytes);

        let resp_parsed = parse_store_world_ssa(resp_src, &reg).expect("parse resp_cmd_router");
        let cases: &[(&[u8], u64)] = &[
            (b"*1\r\n$4\r\nPING\r\n", 0x100),
            (b"*2\r\n$3\r\nGET\r\n$1\r\nk\r\n", 0x200),
            (b"*3\r\n$3\r\nSET\r\n$1\r\nk\r\n$1\r\nv\r\n", 0x300),
            (b"*2\r\n$3\r\nDEL\r\n$1\r\nk\r\n", 0x400),
            (b"*1\r\n$4\r\nINFO\r\n", 0x500),
            (b"*1\r\n$8\r\nSHUTDOWN\r\n", 0x600),
            (b"*1\r\n$4\r\nPI", 0x001),        // NEED_MORE
            (b"+OK\r\n\r\n\r\n\r\n", 0x002), // ERR
        ];
        for &(wire, expected) in cases {
            let mut mem = BTreeMap::new();
            let req_addr = 0x10000u64;
            let meta_addr = 0x20000u64;
            for (i, &b) in wire.iter().enumerate() {
                mem.insert(req_addr + i as u64, b);
            }
            let got = eval_store_world_ssa(
                &resp_parsed,
                [req_addr, wire.len() as u64, meta_addr, 0],
                &mut mem,
            )
            .expect("eval resp_cmd_router");
            assert_eq!(got, expected, "RESP wire {:?} mismatch", String::from_utf8_lossy(wire));
            assert_eq!(mem.get(&meta_addr).copied(), Some(0x52));
            assert_eq!(mem.get(&(meta_addr + 1)).copied(), Some(0x50));
        }

        // 2. Counter Ring Wire Transaction (`kernels/nssa2/counter_ring_tx.nssa`)
        let cr_src = include_str!("../../../kernels/nssa2/counter_ring_tx.nssa");
        let cr_art = compile_store_world_ssa_to_linked_elf(cr_src, None)
            .expect("compile counter_ring_tx.nssa");
        assert_eq!(cr_art.program, "ssa:counter_ring_tx");
        assert_eq!(cr_art.fn_name, "counter_ring_tx");
        assert_eq!(cr_art.witness.callees.len(), 2);
        assert_eq!(cr_art.witness.callees[0].name, "fnv1a_hash_u8");
        assert_eq!(cr_art.witness.callees[1].name, "bytes_eq_avx512");
        let cr_extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &cr_art.elf_bytes,
            "counter_ring_tx",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract counter_ring_tx ELF");
        assert_eq!(cr_extracted.bytes, cr_art.linked_text_bytes);

        let cr_parsed = parse_store_world_ssa(cr_src, &reg).expect("parse counter_ring_tx");
        let mut mem = BTreeMap::new();
        let tbl = 0x40000u64;
        let frm = 0x80000u64;
        let mask = 15u64;
        let write_frame = |m: &mut BTreeMap<u64, u8>, magic: u16, op: u8, delta: u64, key: &[u8]| {
            let mut f = Vec::new();
            f.extend_from_slice(&magic.to_be_bytes());
            f.push(op);
            f.push(key.len() as u8);
            f.extend_from_slice(&delta.to_be_bytes());
            f.extend_from_slice(key);
            for (i, &b) in f.iter().enumerate() {
                m.insert(frm + i as u64, b);
            }
            f.len() as u64
        };
        // Rejected frame (bad magic) leaves table completely untouched!
        let bad_len = write_frame(&mut mem, 0x0000, 1, 5, b"hits");
        let before_tbl: BTreeMap<u64, u8> = mem
            .range(tbl..tbl + 1024)
            .map(|(&k, &v)| (k, v))
            .collect();
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, bad_len], &mut mem).unwrap(),
            2
        );
        let after_tbl: BTreeMap<u64, u8> = mem
            .range(tbl..tbl + 1024)
            .map(|(&k, &v)| (k, v))
            .collect();
        assert_eq!(before_tbl, after_tbl, "rejected frame MUST leave table untouched");

        // INC_OR_CREATE (+10), INC_OR_CREATE (+7 -> 17), READ (-> 17), RESET (-> 0), READ (-> 0)
        let l1 = write_frame(&mut mem, 0x4352, 1, 10, b"hits");
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, l1], &mut mem).unwrap(),
            (10 << 8) | 4
        );
        let l2 = write_frame(&mut mem, 0x4352, 1, 7, b"hits");
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, l2], &mut mem).unwrap(),
            (17 << 8) | 4
        );
        let l3 = write_frame(&mut mem, 0x4352, 2, 0, b"hits");
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, l3], &mut mem).unwrap(),
            (17 << 8) | 4
        );
        let l4 = write_frame(&mut mem, 0x4352, 3, 0, b"hits");
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, l4], &mut mem).unwrap(),
            4
        );
        assert_eq!(
            eval_store_world_ssa(&cr_parsed, [tbl, mask, frm, l3], &mut mem).unwrap(),
            4
        );
    }

    #[test]
    fn compile_and_link_two_layer_call_sw_chain_with_rel32_and_loader_view_elf() {
        use noble_ssa::nssa_store_world_ir::{
            eval_store_world_ssa_with_store, parse_store_world_ssa_with_sw_store, CodeBodySubrange,
            StoreWorldCalleeOrigin, StoreWorldCalleeRecord, StoreWorldCalleeStore,
        };
        use std::collections::BTreeMap;

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let inner_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let inner_art = compile_store_world_ssa_to_linked_elf(inner_src, None)
            .expect("compile Layer-1 kv_slot_commit.nssa");
        let inner_parsed = parse_store_world_ssa(inner_src, &reg).expect("parse kv_slot_commit");

        let mod_name = format!("NoblePccSW_{}", &inner_art.raw_linked_text_blake3[..16]);
        let inner_rec = StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: inner_parsed.depth(),
                lean_module: mod_name.clone(),
                lean_callee_fn: format!("{mod_name}_as_sw_callee"),
                lean_contract_theorem: format!("{mod_name}_lifted_contract"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: format!("{mod_name}_lifted_resource_sound"),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(inner_parsed.clone()),
            },
            program: format!("ssa:{}", inner_parsed.fn_name()),
            canonical_name: inner_parsed.fn_name().to_string(),
            depth: inner_parsed.depth(),
            arity: inner_parsed.arity(),
            frame_bytes: inner_parsed.frame_bytes(),
            static_stack_bytes: inner_parsed.static_stack_bound_bytes(),
            isa_required: inner_parsed.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(inner_parsed.ssa_blake3()).expect("valid ssa"),
            stmt_blake3: blake3::hash(
                format!(
                    "test-sw-emit-stmt:{}:{}",
                    inner_parsed.ssa_blake3(),
                    inner_art.raw_linked_text_blake3
                )
                .as_bytes(),
            )
            .to_hex()
            .to_string(),
            raw_text_blake3: Blake3Hex::parse(&inner_art.raw_linked_text_blake3)
                .expect("valid raw"),
            text_blake3: Blake3Hex::parse(&inner_art.linked_text_blake3).expect("valid text"),
            text_bytes: inner_art.linked_text_bytes.clone(),
            text_hex: bytes_to_hex(&inner_art.linked_text_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: inner_art.linked_text_bytes.len() as u64,
            }],
            entry_pre: inner_parsed.entry_pre().clone(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-sw-emit-export").to_hex().to_string()),
            semantics_closure_blake3: "aa".repeat(32),
            dependency_sw_hashes: Vec::new(),
        };
        let mut sw_store = StoreWorldCalleeStore::new();
        sw_store
            .register_record(inner_rec)
            .expect("register Layer-1 kv_slot_commit");

        let outer_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_apply(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  %v1 = call_sw @kv_slot_commit#{}(%slot, %c1, %val, %delta)
  %v2 = call_sw @kv_slot_commit#{}(%slot, %c1, %v1, %delta)
  ret %v2
}}
"#,
            inner_art.raw_linked_text_blake3, inner_art.raw_linked_text_blake3
        );

        let outer_art = compile_store_world_ssa_with_sw_store(&outer_src, None, Some(&sw_store))
            .expect("compile Layer-2 kv_batch_apply");
        assert_eq!(outer_art.witness.callees.len(), 1);
        assert_eq!(outer_art.witness.callees[0].name, "kv_slot_commit");
        assert_eq!(
            outer_art.witness.callees[0].raw_text_blake3,
            inner_art.raw_linked_text_blake3
        );
        assert_eq!(outer_art.call_site_count, 2);
        assert_eq!(
            outer_art.static_stack_bound_bytes,
            8 + outer_art.frame_bytes + 8 + inner_art.static_stack_bound_bytes
        );

        let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &outer_art.elf_bytes,
            "kv_batch_apply",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract Layer-2 ELF");
        assert_eq!(extracted.bytes, outer_art.linked_text_bytes);

        // Evaluate 2-layer chain via reference interpreter
        let outer_parsed =
            parse_store_world_ssa_with_sw_store(&outer_src, &reg, Some(&sw_store))
                .expect("parse outer");
        let mut mem = BTreeMap::new();
        let slot_addr = 0x10000u64;
        let wire_addr = 0x20000u64;
        for (i, &b) in 100u64.to_be_bytes().iter().enumerate() {
            mem.insert(wire_addr + i as u64, b);
        }
        for (i, &b) in 15u64.to_be_bytes().iter().enumerate() {
            mem.insert(wire_addr + 8 + i as u64, b);
        }
        let res = eval_store_world_ssa_with_store(
            &outer_parsed,
            [slot_addr, wire_addr, 0, 0],
            &mut mem,
            Some(&sw_store),
        )
        .expect("eval 2-layer chain");
        assert_eq!(res, 130); // (100 + 15) + 15
    }
}
