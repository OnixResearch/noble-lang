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

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    Blake3Hex, CallError, CalleeOrigin, CalleeRegistry, LoadWidth, ResolvedCallee, ScalarBinOp,
};
pub use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_sw_store, seq_sw_stmts, MemRegionClass,
    StoreWidth, StoreWorldCalleeStore, StoreWorldSsaProgram, StoreWorldStmt, SwLinkCalleeInput,
    SwLinkInputTable, UnifiedStoreWorldCallee, UntrustedSwLinkSpec,
};
use noble_ssa::nssa_store_world_ir::{
    StoreWorldEntryPre, WritableTableExtent, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH,
    MAX_SW_SLOTS, STORE_WORLD_SSA_DOMAIN,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

use crate::nssa_call_emit::{
    package_linked_pic_elf64_so, CallSitePatch, ExportedTextSymbol, EPILOGUE_LEN, PROLOGUE_LEN,
};
use crate::x86_typed::{
    assemble_linked_text, AluOp, BranchRelaxPolicy, CallSiteId, CondCode, DispKind, Gpr, LabelId,
    MemWidth, RegAllocInst, RexWSubWidth, ShiftOp, StoreWorldTypedInst, SubWidth, TypedAsmProgram,
    X86EncodeError,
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
// Typed x86_64 Instruction Stream Emitters (System V AMD64 PIC, Zero Raw Bytes)
// ============================================================================

type SwAsmProgram = TypedAsmProgram<StoreWorldTypedInst>;

struct SwPendingCallSite {
    site_id: CallSiteId,
    callee_idx: usize,
    callee_hash: String,
    target_offset: usize,
}

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

fn slot_disp32_i32(slot: usize) -> Result<i32, CallError> {
    let off = slot.checked_mul(8).ok_or_else(|| {
        CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("slot offset overflow for slot {slot}"),
        )
    })?;
    i32::try_from(off).map_err(|_| {
        CallError::new(
            "E_STORE_WORLD_EMIT",
            format!("slot offset {off} exceeds i32"),
        )
    })
}

fn map_sw_encode_err(err: X86EncodeError) -> CallError {
    let code = match err {
        X86EncodeError::BranchOutOfRange { .. } => "E_STORE_WORLD_REL32_RANGE",
        _ => "E_STORE_WORLD_EMIT",
    };
    CallError::new(code, format!("x86_typed encode error: {err}"))
}

fn emit_load_slot(asm: &mut SwAsmProgram, dst: Gpr, slot: usize) -> Result<(), CallError> {
    let disp = slot_disp32_i32(slot)?;
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::LoadMemDisp {
        width: MemWidth::U64,
        dst,
        base: Gpr::Rsp,
        disp: DispKind::Disp32(disp),
    }));
    Ok(())
}

fn emit_store_slot(asm: &mut SwAsmProgram, src: Gpr, slot: usize) -> Result<(), CallError> {
    let disp = slot_disp32_i32(slot)?;
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::StoreMemDisp {
        width: MemWidth::U64,
        base: Gpr::Rsp,
        disp: DispKind::Disp32(disp),
        src,
    }));
    Ok(())
}

fn load_core_len(width: LoadWidth) -> usize {
    match width {
        LoadWidth::U8 | LoadWidth::U16 => 5,
        LoadWidth::U32 => 3,
        LoadWidth::U64 => 4,
    }
}

fn load_be_core_len(width: LoadWidth) -> usize {
    match width {
        LoadWidth::U8 => 5,
        LoadWidth::U16 => 7,
        LoadWidth::U32 => 5,
        LoadWidth::U64 => 7,
    }
}

fn store_core_len(width: StoreWidth) -> usize {
    match width {
        StoreWidth::U8 | StoreWidth::U32 => 3,
        StoreWidth::U16 | StoreWidth::U64 => 4,
    }
}

fn store_be_core_len(width: StoreWidth) -> usize {
    match width {
        StoreWidth::U8 => 3,
        StoreWidth::U16 => 6,
        StoreWidth::U32 => 5,
        StoreWidth::U64 => 7,
    }
}

fn binop_core_len(op: ScalarBinOp) -> usize {
    match op {
        ScalarBinOp::Add
        | ScalarBinOp::Sub
        | ScalarBinOp::Band
        | ScalarBinOp::Bor
        | ScalarBinOp::Bxor
        | ScalarBinOp::Shl
        | ScalarBinOp::Shr => 3,
        ScalarBinOp::Mul => 4,
        ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => 10,
    }
}

fn emit_load_core(asm: &mut SwAsmProgram, width: LoadWidth) {
    match width {
        LoadWidth::U8 => asm.push(StoreWorldTypedInst::LoadMemIdxSubRexW {
            width: RexWSubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
        }),
        LoadWidth::U16 => asm.push(StoreWorldTypedInst::LoadMemIdxSubRexW {
            width: RexWSubWidth::U16,
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
        }),
        LoadWidth::U32 => asm.push(StoreWorldTypedInst::Base(
            RegAllocInst::LoadMemIdxSubCompact {
                width: SubWidth::U32,
                dst: Gpr::Rax,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
            },
        )),
        LoadWidth::U64 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::LoadMemIdx {
            dst: Gpr::Rax,
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
        })),
    }
}

fn emit_load_be_core(asm: &mut SwAsmProgram, width: LoadWidth) {
    emit_load_core(asm, width);
    match width {
        LoadWidth::U8 => {}
        LoadWidth::U16 => asm.push(StoreWorldTypedInst::XchgAlAh),
        LoadWidth::U32 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::Bswap32Reg(
            Gpr::Rax,
        ))),
        LoadWidth::U64 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::Bswap64Reg(
            Gpr::Rax,
        ))),
    }
}

fn emit_store_core(asm: &mut SwAsmProgram, width: StoreWidth) {
    match width {
        StoreWidth::U8 => asm.push(StoreWorldTypedInst::Base(
            RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U8,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                src: Gpr::Rax,
            },
        )),
        StoreWidth::U16 => asm.push(StoreWorldTypedInst::Base(
            RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U16,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                src: Gpr::Rax,
            },
        )),
        StoreWidth::U32 => asm.push(StoreWorldTypedInst::Base(
            RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U32,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
                src: Gpr::Rax,
            },
        )),
        StoreWidth::U64 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::StoreMemIdx {
            base: Gpr::Rdi,
            idx: Gpr::Rcx,
            src: Gpr::Rax,
        })),
    }
}

fn emit_store_be_core(asm: &mut SwAsmProgram, width: StoreWidth) {
    match width {
        StoreWidth::U8 => {}
        StoreWidth::U16 => asm.push(StoreWorldTypedInst::XchgAlAh),
        StoreWidth::U32 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::Bswap32Reg(
            Gpr::Rax,
        ))),
        StoreWidth::U64 => asm.push(StoreWorldTypedInst::Base(RegAllocInst::Bswap64Reg(
            Gpr::Rax,
        ))),
    }
    emit_store_core(asm, width);
}

fn emit_cmp_setcc(asm: &mut SwAsmProgram, cc: CondCode) {
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::CmpRR {
        lhs: Gpr::Rax,
        rhs: Gpr::Rcx,
    }));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::SetccAl(cc)));
    asm.push(StoreWorldTypedInst::MovzxAl64 { dst: Gpr::Rax });
}

fn emit_binop_core(asm: &mut SwAsmProgram, op: ScalarBinOp) {
    match op {
        ScalarBinOp::Add => asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
            op: AluOp::Add,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Sub => asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
            op: AluOp::Sub,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Mul => asm.push(StoreWorldTypedInst::Base(RegAllocInst::ImulRR {
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Band => asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
            op: AluOp::Band,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Bor => asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
            op: AluOp::Bor,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Bxor => asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
            op: AluOp::Bxor,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        })),
        ScalarBinOp::Shl => asm.push(StoreWorldTypedInst::Base(RegAllocInst::ShiftCl {
            op: ShiftOp::Shl,
            dst: Gpr::Rax,
        })),
        ScalarBinOp::Shr => asm.push(StoreWorldTypedInst::Base(RegAllocInst::ShiftCl {
            op: ShiftOp::Shr,
            dst: Gpr::Rax,
        })),
        ScalarBinOp::Eq => emit_cmp_setcc(asm, CondCode::Eq),
        ScalarBinOp::Ne => emit_cmp_setcc(asm, CondCode::Ne),
        ScalarBinOp::Ult => emit_cmp_setcc(asm, CondCode::Ult),
        ScalarBinOp::Ule => emit_cmp_setcc(asm, CondCode::Ule),
        ScalarBinOp::Slt => emit_cmp_setcc(asm, CondCode::Slt),
        ScalarBinOp::Sle => emit_cmp_setcc(asm, CondCode::Sle),
    }
}

/// Exact encoded byte length of any `StoreWorldStmt`.
pub fn sw_stmt_encoded_len(stmt: &StoreWorldStmt) -> usize {
    match stmt {
        StoreWorldStmt::Nop => 0,
        StoreWorldStmt::SetConst { .. } => 18,
        StoreWorldStmt::Copy { .. } => 16,
        StoreWorldStmt::BinOp { op, .. } => 16 + binop_core_len(*op) + 8,
        StoreWorldStmt::Load { width, .. } => 16 + load_core_len(*width) + 8,
        StoreWorldStmt::LoadBE { width, .. } => 16 + load_be_core_len(*width) + 8,
        StoreWorldStmt::Store { width, .. } => 24 + store_core_len(*width),
        StoreWorldStmt::StoreBE { width, .. } => 24 + store_be_core_len(*width),
        StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
            8 * args.len() + 13
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => 22 + sw_stmt_encoded_len(then_body) + sw_stmt_encoded_len(else_body),
        StoreWorldStmt::ForLoop { body, .. } => 59 + sw_stmt_encoded_len(body),
        StoreWorldStmt::BreakIf { cond_slot: _ } => 17,
        StoreWorldStmt::Pair(a, b) => sw_stmt_encoded_len(a) + sw_stmt_encoded_len(b),
    }
}

fn emit_sw_stmt(
    stmt: &StoreWorldStmt,
    callees: &[StoreWorldCalleeWitness],
    expected_call_hashes: &[String],
    asm: &mut SwAsmProgram,
    pending_calls: &mut Vec<SwPendingCallSite>,
    loop_exit_stack: &mut Vec<LabelId>,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::MovImm64 {
                dst: Gpr::Rax,
                imm: *imm,
            }));
            emit_store_slot(asm, Gpr::Rax, *dst)?;
        }
        StoreWorldStmt::Copy { dst, src } => {
            emit_load_slot(asm, Gpr::Rax, *src)?;
            emit_store_slot(asm, Gpr::Rax, *dst)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            emit_load_slot(asm, Gpr::Rax, *lhs)?;
            emit_load_slot(asm, Gpr::Rcx, *rhs)?;
            emit_binop_core(asm, *op);
            emit_store_slot(asm, Gpr::Rax, *dst)?;
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            emit_load_slot(asm, Gpr::Rdi, *base)?;
            emit_load_slot(asm, Gpr::Rcx, *idx)?;
            emit_load_core(asm, *width);
            emit_store_slot(asm, Gpr::Rax, *dst)?;
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            emit_load_slot(asm, Gpr::Rdi, *base)?;
            emit_load_slot(asm, Gpr::Rcx, *idx)?;
            emit_load_be_core(asm, *width);
            emit_store_slot(asm, Gpr::Rax, *dst)?;
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            emit_load_slot(asm, Gpr::Rdi, *base)?;
            emit_load_slot(asm, Gpr::Rcx, *idx)?;
            emit_load_slot(asm, Gpr::Rax, *val)?;
            emit_store_core(asm, *width);
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            emit_load_slot(asm, Gpr::Rdi, *base)?;
            emit_load_slot(asm, Gpr::Rcx, *idx)?;
            emit_load_slot(asm, Gpr::Rax, *val)?;
            emit_store_be_core(asm, *width);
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
            let expected_hash = expected_call_hashes
                .get(*callee_idx)
                .map(String::as_str)
                .unwrap_or(entry.raw_text_blake3.as_str());
            if expected_hash != callee_hash.as_str() {
                return Err(CallError::new(
                    "E_STORE_WORLD_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != link entry expected hash `{expected_hash}`"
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
            let arg_regs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];
            for (&arg_slot, &reg) in args.iter().zip(arg_regs.iter()) {
                emit_load_slot(asm, reg, arg_slot)?;
            }
            let site_id = asm.call_site();
            emit_store_slot(asm, Gpr::Rax, *dst)?;
            pending_calls.push(SwPendingCallSite {
                site_id,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.as_str().to_string(),
                target_offset: entry.target_offset,
            });
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let else_lbl = asm.new_label();
            let end_lbl = asm.new_label();
            emit_load_slot(asm, Gpr::Rax, *cond)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::TestSelf(Gpr::Rax)));
            asm.jcc(CondCode::Eq, else_lbl);
            emit_sw_stmt(
                then_body,
                callees,
                expected_call_hashes,
                asm,
                pending_calls,
                loop_exit_stack,
            )?;
            asm.jmp(end_lbl);
            asm.bind_label(else_lbl);
            emit_sw_stmt(
                else_body,
                callees,
                expected_call_hashes,
                asm,
                pending_calls,
                loop_exit_stack,
            )?;
            asm.bind_label(end_lbl);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if iter_slot == count_slot
                || !crate::store_world_regalloc::sw_slot_not_written(*count_slot, body)
                || !crate::store_world_regalloc::sw_slot_not_written(*iter_slot, body)
            {
                return Err(CallError::new(
                    "E_STORE_WORLD_EMIT",
                    format!(
                        "forLoop requires distinct unwritten countSlot ({count_slot}) and iterSlot ({iter_slot})"
                    ),
                ));
            }
            let loop_start = asm.new_label();
            let loop_exit = asm.new_label();
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::XorSelf32 {
                dst: Gpr::Rax,
            }));
            emit_store_slot(asm, Gpr::Rax, *iter_slot)?;
            asm.bind_label(loop_start);
            emit_load_slot(asm, Gpr::Rax, *iter_slot)?;
            emit_load_slot(asm, Gpr::Rcx, *count_slot)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::CmpRR {
                lhs: Gpr::Rax,
                rhs: Gpr::Rcx,
            }));
            asm.jcc(CondCode::Uge, loop_exit);
            loop_exit_stack.push(loop_exit);
            let body_res = emit_sw_stmt(
                body,
                callees,
                expected_call_hashes,
                asm,
                pending_calls,
                loop_exit_stack,
            );
            let _ = loop_exit_stack.pop();
            body_res?;
            emit_load_slot(asm, Gpr::Rax, *iter_slot)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::IncReg(Gpr::Rax)));
            emit_store_slot(asm, Gpr::Rax, *iter_slot)?;
            asm.jmp(loop_start);
            asm.bind_label(loop_exit);
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            let Some(&exit_lbl) = loop_exit_stack.last() else {
                return Err(CallError::new(
                    "E_SW_BREAK_OUTSIDE_LOOP",
                    "break_if emitted outside any enclosing `for` loop",
                ));
            };
            emit_load_slot(asm, Gpr::Rax, *cond_slot)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::TestSelf(Gpr::Rax)));
            asm.jcc(CondCode::Ne, exit_lbl);
        }
        StoreWorldStmt::Pair(a, b) => {
            emit_sw_stmt(
                a,
                callees,
                expected_call_hashes,
                asm,
                pending_calls,
                loop_exit_stack,
            )?;
            emit_sw_stmt(
                b,
                callees,
                expected_call_hashes,
                asm,
                pending_calls,
                loop_exit_stack,
            )?;
        }
    }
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

// ============================================================================
// Untrusted Link-Input `.nssa` Parser & Linker (ZERO Proof-Record Authority!)
// ============================================================================

struct LinkResolvedSwEntry<'a> {
    callee_idx: usize,
    is_v2_import: bool,
    expected_call_hash: Blake3Hex,
    input: &'a SwLinkCalleeInput,
}

struct ParsedLinkProgram<'a> {
    fn_name: String,
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: StoreWorldStmt,
    entry_pre: StoreWorldEntryPre,
    builtin_callees: Vec<ResolvedCallee>,
    sw_link_entries: Vec<LinkResolvedSwEntry<'a>>,
    ssa_blake3: String,
}

fn push_checked_u32_emit(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), CallError> {
    let narrow = u32::try_from(val).map_err(|_| {
        CallError::new(
            "E_SW_PARSE",
            format!("StoreWorld canonical encoding {label}={val} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn encode_sw_stmt_for_hash(stmt: &StoreWorldStmt, out: &mut Vec<u8>) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            push_checked_u32_emit(*dst, "dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*src, "src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*lhs, "lhs", out)?;
            push_checked_u32_emit(*rhs, "rhs", out)?;
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(4);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*base, "base", out)?;
            push_checked_u32_emit(*idx, "idx", out)?;
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(5);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*base, "base", out)?;
            push_checked_u32_emit(*idx, "idx", out)?;
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(6);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_emit(*base, "base", out)?;
            push_checked_u32_emit(*idx, "idx", out)?;
            push_checked_u32_emit(*val, "val", out)?;
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(7);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_emit(*base, "base", out)?;
            push_checked_u32_emit(*idx, "idx", out)?;
            push_checked_u32_emit(*val, "val", out)?;
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(8);
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32_emit(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32_emit(a, "arg", out)?;
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(12);
            push_checked_u32_emit(*dst, "dst", out)?;
            push_checked_u32_emit(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32_emit(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32_emit(a, "arg", out)?;
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(9);
            push_checked_u32_emit(*cond, "cond", out)?;
            encode_sw_stmt_for_hash(then_body, out)?;
            encode_sw_stmt_for_hash(else_body, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(10);
            push_checked_u32_emit(*count_slot, "count_slot", out)?;
            push_checked_u32_emit(*iter_slot, "iter_slot", out)?;
            encode_sw_stmt_for_hash(body, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(13);
            push_checked_u32_emit(*cond_slot, "cond_slot", out)?;
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_sw_stmt_for_hash(a, out)?;
            encode_sw_stmt_for_hash(b, out)?;
        }
    }
    Ok(())
}

struct LinkHashInput<'a> {
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: &'a StoreWorldStmt,
    entry_pre: &'a StoreWorldEntryPre,
    builtin_callees: &'a [ResolvedCallee],
    sw_link_entries: &'a [LinkResolvedSwEntry<'a>],
}

fn compute_link_input_ssa_blake3(input: &LinkHashInput<'_>) -> Result<String, CallError> {
    let LinkHashInput {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        builtin_callees,
        sw_link_entries,
    } = input;
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = entry_pre;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32_emit(*arity, "arity", &mut buf)?;
    push_checked_u32_emit(*num_slots, "num_slots", &mut buf)?;
    push_checked_u32_emit(*frame_bytes, "frame_bytes", &mut buf)?;
    push_checked_u32_emit(*ret_slot, "ret_slot", &mut buf)?;

    buf.push(u8::from(*has_world_token));
    push_checked_u32_emit(readable_const.len(), "readable_const.len", &mut buf)?;
    for &(a, n) in readable_const {
        push_checked_u32_emit(a, "readable_const.arg", &mut buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32_emit(writable_const.len(), "writable_const.len", &mut buf)?;
    for &(a, n) in writable_const {
        push_checked_u32_emit(a, "writable_const.arg", &mut buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32_emit(readable_slices.len(), "readable_slices.len", &mut buf)?;
    for &(p, l, m) in readable_slices {
        push_checked_u32_emit(p, "readable_slices.ptr", &mut buf)?;
        push_checked_u32_emit(l, "readable_slices.len_arg", &mut buf)?;
        buf.extend_from_slice(&m.to_le_bytes());
    }
    push_checked_u32_emit(writable_tables.len(), "writable_tables.len", &mut buf)?;
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        push_checked_u32_emit(*ptr_arg, "writable_tables.ptr_arg", &mut buf)?;
        push_checked_u32_emit(*cap_arg, "writable_tables.cap_arg", &mut buf)?;
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    push_checked_u32_emit(arg_bounds.len(), "arg_bounds.len", &mut buf)?;
    for &(a, lo, hi) in arg_bounds {
        push_checked_u32_emit(a, "arg_bounds.arg", &mut buf)?;
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }

    push_checked_u32_emit(builtin_callees.len(), "callees.len", &mut buf)?;
    for c in *builtin_callees {
        let builtin_kind_tag = match c.origin {
            CalleeOrigin::Builtin { kind } => kind.canonical_tag(),
            _ => {
                return Err(CallError::new(
                    "E_SW_BUILTIN_METADATA_MISMATCH",
                    format!(
                        "non-builtin callee `{}` in StoreWorld callees list",
                        c.canonical_name
                    ),
                ));
            }
        };
        buf.push(builtin_kind_tag);
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }

    let v1_entries: Vec<&LinkResolvedSwEntry<'_>> = sw_link_entries
        .iter()
        .filter(|e| !e.is_v2_import)
        .collect();
    if !v1_entries.is_empty() {
        buf.push(0xFE);
        push_checked_u32_emit(v1_entries.len(), "sw_callees.len", &mut buf)?;
        for e in v1_entries {
            push_checked_u32_emit(e.callee_idx, "sw_callees.callee_idx", &mut buf)?;
            buf.extend_from_slice(e.input.ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(e.input.raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }

    let v2_entries: Vec<&LinkResolvedSwEntry<'_>> = sw_link_entries
        .iter()
        .filter(|e| e.is_v2_import)
        .collect();
    if !v2_entries.is_empty() {
        buf.push(0xFD);
        push_checked_u32_emit(v2_entries.len(), "sw_imports.len", &mut buf)?;
        for e in v2_entries {
            push_checked_u32_emit(e.callee_idx, "sw_imports.callee_idx", &mut buf)?;
            push_checked_u32_emit(e.input.arity, "sw_imports.arity", &mut buf)?;
            buf.extend_from_slice(e.expected_call_hash.as_bytes());
            buf.push(0);
        }
    }

    encode_sw_stmt_for_hash(body, &mut buf)?;
    Ok(blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}

fn strip_sw_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn validate_sw_ident(name: &str, line_no: usize) -> Result<String, CallError> {
    let trimmed = name.trim();
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: empty function identifier"),
        ));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: invalid function identifier `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn validate_sw_var(name: &str, line_no: usize) -> Result<String, CallError> {
    let trimmed = name.trim();
    let Some(rest) = trimmed.strip_prefix('%') else {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: expected SSA variable starting with `%`, got `{trimmed}`"),
        ));
    };
    if rest.is_empty()
        || !rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
    {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: invalid SSA variable name `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn parse_sw_u64_imm(tok: &str, line_no: usize) -> Result<u64, CallError> {
    let s = tok.trim().replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid hex immediate `{tok}`: {e}"),
            )
        })
    } else if let Some(neg) = s.strip_prefix('-') {
        let mag = neg.parse::<u64>().map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid negative immediate `{tok}`: {e}"),
            )
        })?;
        Ok(0u64.wrapping_sub(mag))
    } else {
        s.parse::<u64>().map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid integer immediate `{tok}`: {e}"),
            )
        })
    }
}

struct LinkInputSwParser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    link_table: &'a SwLinkInputTable,
    entry_pre: StoreWorldEntryPre,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    builtin_callees: Vec<ResolvedCallee>,
    sw_link_entries: Vec<LinkResolvedSwEntry<'a>>,
    builtin_by_hash: BTreeMap<String, usize>,
    sw_v1_by_key: BTreeMap<(String, String), usize>,
    sw_v2_by_import: BTreeMap<String, usize>,
}

impl<'a> LinkInputSwParser<'a> {
    fn new(src: &str, registry: &'a CalleeRegistry, link_table: &'a SwLinkInputTable) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_sw_comment(raw).trim();
            if !clean.is_empty() {
                lines.push((idx + 1, clean.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            link_table,
            entry_pre: StoreWorldEntryPre::default(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            builtin_callees: Vec::new(),
            sw_link_entries: Vec::new(),
            builtin_by_hash: BTreeMap::new(),
            sw_v1_by_key: BTreeMap::new(),
            sw_v2_by_import: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        self.builtin_callees.len() + self.sw_link_entries.len()
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_sw_var(name, line_no)?;
        let slot = if let Some(&s) = self.slots.get(&key) {
            s
        } else {
            let s = self.next_slot;
            self.next_slot += 1;
            self.slots.insert(key.clone(), s);
            s
        };
        self.defined.insert(key);
        Ok(slot)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_sw_var(name, line_no)?;
        if !self.defined.contains(&key) {
            return Err(CallError::new(
                "E_SW_UNINIT_VAR",
                format!("line {line_no}: read of unassigned SSA variable `{name}`"),
            ));
        }
        self.slots.get(&key).copied().ok_or_else(|| {
            CallError::new(
                "E_SW_UNINIT_VAR",
                format!("line {line_no}: undefined SSA variable `{name}`"),
            )
        })
    }

    fn resolve_operand(
        &mut self,
        tok: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<usize, CallError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_sw_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn resolve_builtin_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        let raw_hex = Blake3Hex::parse(&rec.raw_text_blake3)?;
        if let Some(&idx) = self.builtin_by_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, raw_hex));
        }
        let idx = self.next_unified_callee_idx();
        self.builtin_callees.push(ResolvedCallee {
            callee_idx: idx,
            origin: rec.origin.clone(),
            depth: rec.depth,
            canonical_name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            lean_contract_ident: rec.lean_contract_ident.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            text_bytes: rec.text_bytes.clone(),
            body_subranges: rec.body_subranges.clone(),
            contract_blake3: None,
            contract_max_stack_bytes: None,
            isa_required: rec.isa_required,
        });
        self.builtin_by_hash
            .insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, raw_hex))
    }

    fn resolve_sw_link_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
        line_no: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        let exact = Blake3Hex::parse(hash_selector).map_err(|_| {
            CallError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "line {line_no}: `call_sw` selector `{hash_selector}` rejected (exact 64-char lowercase hex required; prefixes forbidden)"
                ),
            )
        })?;
        let (inp, is_v2_import, call_hash) =
            if self.link_table.find_by_import_id(exact.as_str()).is_some() {
                let inp = self
                    .link_table
                    .resolve_exact_import_id(exact.as_str(), arity)?;
                (inp, true, exact)
            } else {
                let inp = self
                    .link_table
                    .resolve_exact_raw_hash(exact.as_str(), arity)?;
                (inp, false, inp.raw_text_blake3.clone())
            };

        let callee_writes = !inp.entry_pre.writable_const.is_empty()
            || !inp.entry_pre.writable_tables.is_empty();
        if callee_writes {
            let caller_has_writable = !self.entry_pre.writable_const.is_empty()
                || !self.entry_pre.writable_tables.is_empty();
            if !self.entry_pre.has_world_token || !caller_has_writable {
                return Err(CallError::new(
                    "E_SW_WRITABLE_EXTENT_ESCAPE",
                    format!(
                        "line {line_no}: `call_sw` to mutating link input `{}` requires caller world token and writable extent/table",
                        inp.canonical_name
                    ),
                ));
            }
        }

        if is_v2_import {
            if let Some(&idx) = self.sw_v2_by_import.get(call_hash.as_str()) {
                return Ok((idx, call_hash));
            }
            let idx = self.next_unified_callee_idx();
            self.sw_v2_by_import
                .insert(call_hash.as_str().to_string(), idx);
            self.sw_link_entries.push(LinkResolvedSwEntry {
                callee_idx: idx,
                is_v2_import: true,
                expected_call_hash: call_hash.clone(),
                input: inp,
            });
            Ok((idx, call_hash))
        } else {
            let key = (
                inp.ssa_blake3.as_str().to_string(),
                inp.raw_text_blake3.as_str().to_string(),
            );
            if let Some(&idx) = self.sw_v1_by_key.get(&key) {
                return Ok((idx, call_hash));
            }
            let idx = self.next_unified_callee_idx();
            self.sw_v1_by_key.insert(key, idx);
            self.sw_link_entries.push(LinkResolvedSwEntry {
                callee_idx: idx,
                is_v2_import: false,
                expected_call_hash: call_hash.clone(),
                input: inp,
            });
            Ok((idx, call_hash))
        }
    }

    fn parse_pre_directive(
        entry_pre: &mut StoreWorldEntryPre,
        rest: &str,
        line_no: usize,
    ) -> Result<(), CallError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: empty `@pre` directive"),
            ));
        };
        let parse_arg_idx = |tok: &str| -> Result<usize, CallError> {
            let v = parse_sw_u64_imm(tok, line_no)? as usize;
            if v >= 4 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: @pre arg index {v} out of range (0..4)"),
                ));
            }
            Ok(v)
        };
        match kind {
            "readable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre readable_const <arg_idx> <bytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_sw_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: readable_const size {n} must be < 2^62"),
                    ));
                }
                entry_pre.readable_const.push((a, n));
            }
            "writable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre writable_const <arg_idx> <bytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_sw_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: writable_const size {n} must be < 2^62"),
                    ));
                }
                entry_pre.writable_const.push((a, n));
            }
            "readable_slice" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!(
                            "line {line_no}: expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`"
                        ),
                    ));
                }
                let p = parse_arg_idx(tokens[1])?;
                let l = parse_arg_idx(tokens[2])?;
                let m = parse_sw_u64_imm(tokens[3], line_no)?;
                if m >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: readable_slice max_len {m} must be < 2^62"),
                    ));
                }
                entry_pre.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                if tokens.len() != 5 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!(
                            "line {line_no}: expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`"
                        ),
                    ));
                }
                let ptr_arg = parse_arg_idx(tokens[1])?;
                let cap_arg = parse_arg_idx(tokens[2])?;
                let elem_stride = parse_sw_u64_imm(tokens[3], line_no)?;
                let max_cap = parse_sw_u64_imm(tokens[4], line_no)?;
                let ext = WritableTableExtent {
                    ptr_arg,
                    cap_arg,
                    elem_stride,
                    max_cap,
                };
                let _ = ext.stride_shift()?;
                entry_pre.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre arg_bounds <arg_idx> <lo> <hi>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let lo = parse_sw_u64_imm(tokens[2], line_no)?;
                let hi = parse_sw_u64_imm(tokens[3], line_no)?;
                if lo > hi {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: arg_bounds lo ({lo}) > hi ({hi})"),
                    ));
                }
                entry_pre.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                if tokens.len() != 2 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre has_world_token <true|false>`"),
                    ));
                }
                entry_pre.has_world_token = match tokens[1] {
                    "true" => true,
                    "false" => false,
                    other => {
                        return Err(CallError::new(
                            "E_SW_PARSE",
                            format!("line {line_no}: expected true|false, got `{other}`"),
                        ));
                    }
                };
            }
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported `@pre` directive `{other}`"),
                ));
            }
        }
        Ok(())
    }

    fn parse_program(mut self) -> Result<ParsedLinkProgram<'a>, CallError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos += 1;
            } else {
                break;
            }
        }
        self.entry_pre = entry_pre.clone();

        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_SW_PARSE", "empty StoreWorld .nssa source"))?;
        self.pos += 1;

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `fn <name>(...) -> i64 {{`"),
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: missing `(` in fn header"))
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: missing `)` in fn header"))
        })?;
        if close_paren < open_paren {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed parameter list in fn header"),
            ));
        }
        let fn_name = validate_sw_ident(&rest[..open_paren], line_no)?;
        let after_paren = rest[close_paren + 1..].trim();
        let ret_part = after_paren.strip_suffix('{').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: function header must end with `{{`"),
            )
        })?;
        let ret_ty = ret_part
            .trim()
            .strip_prefix("->")
            .map(str::trim)
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: function header must specify `-> i64 {{`"),
                )
            })?;
        if ret_ty != "i64" {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: StoreWorld functions must return `i64`, got `{ret_ty}`"),
            ));
        }

        let params_str = rest[open_paren + 1..close_paren].trim();
        if params_str.is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: function must declare 1..4 parameters"),
            ));
        }
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 4 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: System V ABI supports at most 4 parameters"),
                ));
            }
            arity = slot_idx + 1;
            let p = raw_param.trim();
            let name = if let Some(v) = p.strip_prefix("buf.u8 ") {
                v.trim()
            } else if let Some(v) = p.strip_prefix("buf ") {
                v.trim()
            } else if let Some((v, ty)) = p.split_once(':') {
                let ty = ty.trim();
                if ty != "i64" {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: unsupported parameter type `{ty}`"),
                    ));
                }
                v.trim()
            } else {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: invalid parameter syntax `{p}`"),
                ));
            };
            let vname = validate_sw_var(name, line_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: duplicate parameter `{vname}`"),
                ));
            }
            self.defined.insert(vname);
        }

        let (stmts, ret_opt) = self.parse_block(true)?;
        if let Some((trail_line, trailing)) = self.lines.get(self.pos) {
            return Err(CallError::new(
                "E_SW_TRAILING_SOURCE",
                format!(
                    "line {trail_line}: unexpected trailing source after top-level `}}`: `{trailing}`"
                ),
            ));
        }
        let ret_slot = ret_opt.ok_or_else(|| {
            CallError::new("E_SW_PARSE", "function body missing terminal `ret <operand>`")
        })?;

        let num_slots = self.next_slot.max(4);
        if num_slots > MAX_SW_SLOTS {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("function uses {num_slots} slots (exceeds cap {MAX_SW_SLOTS})"),
            ));
        }
        let frame_bytes = num_slots
            .checked_mul(8)
            .map(|b| b.div_ceil(16) * 16)
            .ok_or_else(|| CallError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_link_input_ssa_blake3(&LinkHashInput {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &entry_pre,
            builtin_callees: &self.builtin_callees,
            sw_link_entries: &self.sw_link_entries,
        })?;

        Ok(ParsedLinkProgram {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body,
            entry_pre,
            builtin_callees: self.builtin_callees,
            sw_link_entries: self.sw_link_entries,
            ssa_blake3,
        })
    }

    fn parse_block(
        &mut self,
        is_top_level: bool,
    ) -> Result<(Vec<StoreWorldStmt>, Option<usize>), CallError> {
        let mut stmts = Vec::new();
        let mut ret_slot: Option<usize> = None;

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos += 1;

            if line == "}" {
                return Ok((stmts, ret_slot));
            }
            if line.starts_with("} else") {
                if is_top_level {
                    return Err(CallError::new(
                        "E_SW_TRAILING_SOURCE",
                        format!(
                            "line {line_no}: unexpected trailing source after top-level `}}`: `{line}`"
                        ),
                    ));
                }
                self.pos -= 1;
                return Ok((stmts, ret_slot));
            }
            if line.starts_with('}') {
                if is_top_level {
                    return Err(CallError::new(
                        "E_SW_TRAILING_SOURCE",
                        format!(
                            "line {line_no}: unexpected trailing source after top-level `}}`: `{line}`"
                        ),
                    ));
                }
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unexpected tokens after `}}`: `{line}`"),
                ));
            }

            if is_top_level && ret_slot.is_some() {
                return Err(CallError::new(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    format!(
                        "line {line_no}: statement `{line}` after terminal `ret` is unreachable"
                    ),
                ));
            }

            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: `ret` is only permitted at function top level"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                ret_slot = Some(s);
                continue;
            }
            if line == "ret" {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `ret` requires a return operand"),
                ));
            }

            if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }
            if let Some(rest) = line.strip_prefix("for ") {
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }
            if line == "break_if" {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `break_if` requires a condition operand"),
                ));
            }
            if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(CallError::new(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        format!("line {line_no}: `break_if` is only permitted inside a `for` loop"),
                    ));
                }
                let cond_slot = self.resolve_operand(arg, line_no, &mut stmts)?;
                stmts.push(StoreWorldStmt::BreakIf { cond_slot });
                continue;
            }
            if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(true, rest, line_no, &mut stmts)?;
                continue;
            }
            if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(false, rest, line_no, &mut stmts)?;
                continue;
            }

            let assign_line = line
                .strip_prefix("let mut ")
                .or_else(|| line.strip_prefix("set "))
                .unwrap_or(&line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                self.parse_assignment(lhs_raw.trim(), rhs_raw.trim(), line_no, &mut stmts)?;
                continue;
            }

            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: unrecognized statement `{line}`"),
            ));
        }

        Err(CallError::new("E_SW_PARSE", "unexpected EOF before closing `}`"))
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let stmt = self.parse_call_sw_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }
        if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }
        if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            return self.parse_buf_load(true, lhs, rest, line_no, stmts);
        }
        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            return self.parse_buf_load(false, lhs, rest, line_no, stmts);
        }
        if let Some(rest) = rhs.strip_prefix("i64.") {
            return self.parse_i64_binop(lhs, rest, line_no, stmts);
        }
        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_sw_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
            return Ok(());
        }
        if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
            return Ok(());
        }
        if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
            return Ok(());
        }
        let imm = parse_sw_u64_imm(rhs, line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        stmts.push(StoreWorldStmt::SetConst { dst, imm });
        Ok(())
    }

    fn parse_call_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `(` in call `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `)` in call `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close + 1..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let args_str = call_expr[open + 1..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        if arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call passes {} args (System V ABI max is 4)",
                    arg_slots.len()
                ),
            ));
        }
        let (callee_idx, callee_hash) =
            self.resolve_builtin_callee(hash_selector.trim(), arg_slots.len())?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_call_sw_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `(` in call_sw `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `)` in call_sw `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close + 1..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call_sw expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            CallError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "line {line_no}: call_sw target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let args_str = call_expr[open + 1..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        if arg_slots.is_empty() || arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call_sw passes {} args (System V ABI requires 1..=4)",
                    arg_slots.len()
                ),
            ));
        }
        let (callee_idx, callee_hash) =
            self.resolve_sw_link_callee(hash_selector.trim(), arg_slots.len(), line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_buf_load(
        &mut self,
        is_be: bool,
        lhs: &str,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (rc, rest) = if let Some(after_vol) = rest.strip_prefix("volatile.") {
            (MemRegionClass::MmioVolatile, after_vol)
        } else {
            (MemRegionClass::Ram, rest)
        };
        let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid load syntax `{rest}`"),
            )
        })?;
        let width = match width_tok.trim() {
            "u8" => LoadWidth::U8,
            "u16" => LoadWidth::U16,
            "u32" => LoadWidth::U32,
            "u64" => LoadWidth::U64,
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported load width `{other}`"),
                ));
            }
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: buf.load expects `<base>, <idx>`"),
            ));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let dst = self.define_var(lhs, line_no)?;
        if is_be {
            stmts.push(StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            });
        } else {
            stmts.push(StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            });
        }
        Ok(())
    }

    fn parse_buf_store(
        &mut self,
        is_be: bool,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (rc, rest) = if let Some(after_vol) = rest.strip_prefix("volatile.") {
            (MemRegionClass::MmioVolatile, after_vol)
        } else {
            (MemRegionClass::Ram, rest)
        };
        let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid store syntax `{rest}`"),
            )
        })?;
        let width = match width_tok.trim() {
            "u8" => StoreWidth::U8,
            "u16" => StoreWidth::U16,
            "u32" => StoreWidth::U32,
            "u64" => StoreWidth::U64,
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported store width `{other}`"),
                ));
            }
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 3 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: buf.store expects `<base>, <idx>, <val>`"),
            ));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let val = self.resolve_operand(parts[2], line_no, stmts)?;
        if is_be {
            stmts.push(StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            });
        } else {
            stmts.push(StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            });
        }
        Ok(())
    }

    fn parse_i64_binop(
        &mut self,
        lhs_var: &str,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: invalid `i64.{rest}`"))
        })?;
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `i64.{op_name}` expects two comma-separated operands"),
            ));
        }
        let lhs = self.resolve_operand(parts[0], line_no, stmts)?;
        let rhs = self.resolve_operand(parts[1], line_no, stmts)?;
        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs),
            "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs),
            "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs),
            "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs),
            "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs),
            "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs),
            "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs),
            "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs),
            "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs),
            "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported binary op `i64.{other}`"),
                ));
            }
        };
        let dst = self.define_var(lhs_var, line_no)?;
        stmts.push(StoreWorldStmt::BinOp {
            op,
            dst,
            lhs: a,
            rhs: b,
        });
        Ok(())
    }

    fn parse_if_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(CallError::new(
                "E_SW_NESTING_TOO_DEEP",
                format!(
                    "line {line_no}: control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                ),
            ));
        }
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `if` header must end with `{{`"),
                )
            })?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        self.nesting_depth += 1;
        let (then_stmts, _) = match self.parse_block(false) {
            Ok(v) => v,
            Err(e) => {
                self.nesting_depth -= 1;
                return Err(e);
            }
        };
        let then_defined = self.defined.clone();
        let else_body = if let Some((_, next_line)) = self.lines.get(self.pos) {
            if next_line == "} else {" {
                self.pos += 1;
                self.defined = pre_defined.clone();
                let (else_stmts, _) = match self.parse_block(false) {
                    Ok(v) => v,
                    Err(e) => {
                        self.nesting_depth -= 1;
                        return Err(e);
                    }
                };
                let else_defined = self.defined.clone();
                self.defined = then_defined
                    .intersection(&else_defined)
                    .cloned()
                    .collect();
                seq_sw_stmts(else_stmts)
            } else {
                self.defined = pre_defined;
                StoreWorldStmt::Nop
            }
        } else {
            self.defined = pre_defined;
            StoreWorldStmt::Nop
        };
        self.nesting_depth -= 1;
        Ok(StoreWorldStmt::IfNz {
            cond,
            then_body: Box::new(seq_sw_stmts(then_stmts)),
            else_body: Box::new(else_body),
        })
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(CallError::new(
                "E_SW_NESTING_TOO_DEEP",
                format!(
                    "line {line_no}: control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                ),
            ));
        }
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `for` header must end with `{{`"),
                )
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `for %i in 0..<count> {{`"),
            )
        })?;
        let count_tok = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `for` range must start with `0..`, got `{range_raw}`"),
            )
        })?;
        let count_slot = self.resolve_operand(count_tok.trim(), line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot {
            self.defined = pre_defined;
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `for` iterator slot must differ from count slot"),
            ));
        }
        self.nesting_depth += 1;
        self.loop_depth += 1;
        let body_res = self.parse_block(false);
        self.loop_depth -= 1;
        self.nesting_depth -= 1;
        let (body_stmts, _) = body_res?;
        self.defined = pre_defined;
        Ok(StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(body_stmts)),
        })
    }
}

/// Compile and link ANY valid consumer-authored `StoreWorld` `.nssa` program (including `call_sw`
/// invocations resolved strictly via untrusted [`SwLinkInputTable`] — ZERO proof digests, ZERO
/// `StoreWorldCalleeRecord` construction, ZERO `independent_kernel_verified` flags!).
pub fn compile_store_world_ssa_with_link_inputs(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    link_table: &SwLinkInputTable,
) -> Result<StoreWorldCompiledOutput, CallError> {
    if ssa_src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!(
                "StoreWorld .nssa source size {} exceeds limit {}",
                ssa_src.len(),
                MAX_STORE_WORLD_SSA_BYTES
            ),
        ));
    }
    link_table.verify_recursive_dependencies()?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = LinkInputSwParser::new(ssa_src, &reg, link_table).parse_program()?;
    let fn_name = match fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        Some(custom) => custom.to_string(),
        None => parsed.fn_name.clone(),
    };

    let total_callees = parsed.builtin_callees.len() + parsed.sw_link_entries.len();
    enum OrderedLinkCallee<'a> {
        Builtin(&'a ResolvedCallee),
        Sw(&'a LinkResolvedSwEntry<'a>),
    }
    let mut ordered: Vec<(usize, OrderedLinkCallee<'_>)> = Vec::with_capacity(total_callees);
    for c in &parsed.builtin_callees {
        ordered.push((c.callee_idx, OrderedLinkCallee::Builtin(c)));
    }
    for e in &parsed.sw_link_entries {
        ordered.push((e.callee_idx, OrderedLinkCallee::Sw(e)));
    }
    ordered.sort_by_key(|&(idx, _)| idx);

    let caller_len = PROLOGUE_LEN + sw_stmt_encoded_len(&parsed.body) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(total_callees);
    let mut expected_call_hashes = Vec::with_capacity(total_callees);
    let mut callee_text_blobs = Vec::with_capacity(total_callees);

    for (idx, (entry_idx, entry)) in ordered.into_iter().enumerate() {
        if entry_idx != idx {
            return Err(CallError::new(
                "E_STORE_WORLD_EMIT",
                format!("non-contiguous unified callee index {entry_idx} (expected {idx})"),
            ));
        }
        match entry {
            OrderedLinkCallee::Builtin(c) => {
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
                expected_call_hashes.push(rec.raw_text_blake3.clone());
                callee_text_blobs.push(rec.text_bytes.clone());
                cursor = align_up_16(cursor + rec.text_bytes.len());
            }
            OrderedLinkCallee::Sw(sw) => {
                sw.input.verify_link_integrity()?;
                witness_callees.push(StoreWorldCalleeWitness {
                    callee_idx: idx,
                    name: sw.input.canonical_name.clone(),
                    ssa_blake3: sw.input.ssa_blake3.as_str().to_string(),
                    raw_text_blake3: sw.input.raw_text_blake3.as_str().to_string(),
                    text_blake3: sw.input.text_blake3.as_str().to_string(),
                    target_offset: cursor,
                    byte_len: sw.input.text_bytes.len(),
                    arity: sw.input.arity,
                    static_stack_bytes: sw.input.static_stack_bytes,
                });
                expected_call_hashes.push(sw.expected_call_hash.as_str().to_string());
                callee_text_blobs.push(sw.input.text_bytes.clone());
                cursor = align_up_16(cursor + sw.input.text_bytes.len());
            }
        }
    }

    let _ = parsed.entry_pre;
    emit_linked_store_world_artifact(EmitLinkedStoreWorldInput {
        program: &format!("ssa:{}", parsed.fn_name),
        fn_name: &fn_name,
        ssa_blake3: Some(parsed.ssa_blake3),
        arity: parsed.arity,
        num_slots: parsed.num_slots,
        frame_bytes: parsed.frame_bytes,
        ret_slot: parsed.ret_slot,
        body: &parsed.body,
        caller_len,
        cursor,
        witness_callees,
        expected_call_hashes,
        callee_text_blobs,
    })
}

/// Compile and link an already-parsed [`StoreWorldSsaProgram`] (including v2 `ExactImportCatalog`
/// `sw_imports` or legacy v1 `sw_callees`) strictly via untrusted [`SwLinkInputTable`].
pub fn compile_parsed_store_world_with_link_inputs(
    parsed: &StoreWorldSsaProgram,
    fn_name_override: Option<&str>,
    link_table: &SwLinkInputTable,
) -> Result<StoreWorldCompiledOutput, CallError> {
    link_table.verify_recursive_dependencies()?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fn_name = match fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        Some(custom) => custom.to_string(),
        None => parsed.fn_name().to_string(),
    };
    let resolved_sw = link_table.resolve_for_program(parsed)?;
    let use_v2_imports = !parsed.sw_imports().is_empty();

    enum OrderedParsedCallee<'a> {
        Builtin(&'a ResolvedCallee),
        Sw(&'a SwLinkCalleeInput, String),
    }

    let mut ordered: Vec<(usize, OrderedParsedCallee<'_>)> =
        Vec::with_capacity(parsed.callees().len() + resolved_sw.len());
    for c in parsed.callees() {
        ordered.push((c.callee_idx, OrderedParsedCallee::Builtin(c)));
    }
    for (idx, inp) in resolved_sw {
        let expected_hash = if use_v2_imports {
            let imp = parsed
                .sw_imports()
                .iter()
                .find(|i| i.callee_idx == idx)
                .ok_or_else(|| {
                    CallError::new(
                        "E_STORE_WORLD_UNKNOWN_CALLEE",
                        format!("missing sw_import metadata for callee_idx {idx}"),
                    )
                })?;
            imp.import_id_hex.as_str().to_string()
        } else {
            inp.raw_text_blake3.as_str().to_string()
        };
        ordered.push((idx, OrderedParsedCallee::Sw(inp, expected_hash)));
    }
    ordered.sort_by_key(|&(idx, _)| idx);

    let caller_len = PROLOGUE_LEN + sw_stmt_encoded_len(parsed.body()) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(ordered.len());
    let mut expected_call_hashes = Vec::with_capacity(ordered.len());
    let mut callee_text_blobs = Vec::with_capacity(ordered.len());

    for (idx, (entry_idx, entry)) in ordered.into_iter().enumerate() {
        if entry_idx != idx {
            return Err(CallError::new(
                "E_STORE_WORLD_EMIT",
                format!("non-contiguous unified callee index {entry_idx} (expected {idx})"),
            ));
        }
        match entry {
            OrderedParsedCallee::Builtin(c) => {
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
                expected_call_hashes.push(rec.raw_text_blake3.clone());
                callee_text_blobs.push(rec.text_bytes.clone());
                cursor = align_up_16(cursor + rec.text_bytes.len());
            }
            OrderedParsedCallee::Sw(inp, expected_hash) => {
                inp.verify_link_integrity()?;
                witness_callees.push(StoreWorldCalleeWitness {
                    callee_idx: idx,
                    name: inp.canonical_name.clone(),
                    ssa_blake3: inp.ssa_blake3.as_str().to_string(),
                    raw_text_blake3: inp.raw_text_blake3.as_str().to_string(),
                    text_blake3: inp.text_blake3.as_str().to_string(),
                    target_offset: cursor,
                    byte_len: inp.text_bytes.len(),
                    arity: inp.arity,
                    static_stack_bytes: inp.static_stack_bytes,
                });
                expected_call_hashes.push(expected_hash);
                callee_text_blobs.push(inp.text_bytes.clone());
                cursor = align_up_16(cursor + inp.text_bytes.len());
            }
        }
    }

    emit_linked_store_world_artifact(EmitLinkedStoreWorldInput {
        program: &format!("ssa:{}", parsed.fn_name()),
        fn_name: &fn_name,
        ssa_blake3: Some(parsed.ssa_blake3().to_string()),
        arity: parsed.arity(),
        num_slots: parsed.num_slots(),
        frame_bytes: parsed.frame_bytes(),
        ret_slot: parsed.ret_slot(),
        body: parsed.body(),
        caller_len,
        cursor,
        witness_callees,
        expected_call_hashes,
        callee_text_blobs,
    })
}

/// Compile and link ANY valid consumer-authored `StoreWorld` `.nssa` program (including legacy
/// `call_sw` invocations projected one-way from a [`StoreWorldCalleeStore`] into untrusted
/// [`SwLinkInputTable`] link material) into a standalone `-nostdlib` PIC ELF64 `.so` + strictly
/// data-only `StoreWorldWitness` (zero Lean emission!).
pub fn compile_store_world_ssa_with_sw_store(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<StoreWorldCompiledOutput, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed: StoreWorldSsaProgram = parse_store_world_ssa_with_sw_store(ssa_src, &reg, sw_store)?;
    let link_table = match sw_store {
        Some(store) => SwLinkInputTable::from_certified_store(store)?,
        None => SwLinkInputTable::new(),
    };
    compile_parsed_store_world_with_link_inputs(&parsed, fn_name_override, &link_table)
}

/// Compile and link ANY valid consumer-authored `StoreWorld` `.nssa` program into a standalone
/// `-nostdlib` PIC ELF64 `.so` + strictly data-only `StoreWorldWitness` (zero Lean emission!).
pub fn compile_store_world_ssa_to_linked_elf(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<StoreWorldCompiledOutput, CallError> {
    let empty = SwLinkInputTable::new();
    compile_store_world_ssa_with_link_inputs(ssa_src, fn_name_override, &empty)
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
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => 0,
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

/// Generic untrusted `StoreWorld` x86_64 PIC compiler + `call rel32` linker + ELF64 packager.
pub fn compile_and_link_store_world(
    prog: &StoreWorldProg,
    reg: &CalleeRegistry,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    // Pass 1: Resolve callees and assign strictly ascending 16-byte-aligned target offsets.
    let caller_len = PROLOGUE_LEN + sw_stmt_encoded_len(&prog.body) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(prog.callee_names.len());
    let mut expected_call_hashes = Vec::with_capacity(prog.callee_names.len());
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
        expected_call_hashes.push(rec.raw_text_blake3.clone());
        callee_text_blobs.push(rec.text_bytes.clone());
        cursor = align_up_16(cursor + rec.text_bytes.len());
    }

    emit_linked_store_world_artifact(EmitLinkedStoreWorldInput {
        program: &prog.program,
        fn_name: &prog.fn_name,
        ssa_blake3: prog.ssa_blake3.clone(),
        arity: 4,
        num_slots: prog.num_slots,
        frame_bytes: prog.frame_bytes,
        ret_slot: prog.ret_slot,
        body: &prog.body,
        caller_len,
        cursor,
        witness_callees,
        expected_call_hashes,
        callee_text_blobs,
    })
}

struct EmitLinkedStoreWorldInput<'a> {
    program: &'a str,
    fn_name: &'a str,
    ssa_blake3: Option<String>,
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: &'a StoreWorldStmt,
    caller_len: usize,
    cursor: usize,
    witness_callees: Vec<StoreWorldCalleeWitness>,
    expected_call_hashes: Vec<String>,
    callee_text_blobs: Vec<Vec<u8>>,
}

fn emit_linked_store_world_artifact(
    input: EmitLinkedStoreWorldInput<'_>,
) -> Result<CompiledStoreWorldArtifact, CallError> {
    let EmitLinkedStoreWorldInput {
        program,
        fn_name,
        ssa_blake3,
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        caller_len,
        cursor,
        witness_callees,
        expected_call_hashes,
        callee_text_blobs,
    } = input;
    if arity > 4 {
        return Err(CallError::new(
            "E_STORE_WORLD_ARITY_EXCEEDED",
            format!(
                "function `{fn_name}` has arity {arity}, exceeding canonical 4-arg StoreWorld stack-slot emitter limit (use SysV6 regalloc/fast/superopt backend)"
            ),
        ));
    }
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

    // Pass 2: Build typed instruction stream (System V Prologue + Body + Epilogue) and finish
    // symbolic layout BEFORE emitting or hashing any machine bytes.
    let frame_i32 = i32::try_from(frame_bytes)
        .map_err(|_| CallError::new("E_STORE_WORLD_EMIT", "frame_bytes exceeds i32"))?;
    let mut asm = SwAsmProgram::new();
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::PushReg(Gpr::Rbx)));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRI32 {
        op: AluOp::Sub,
        dst: Gpr::Rsp,
        imm32: frame_i32,
    }));
    emit_store_slot(&mut asm, Gpr::Rdi, 0)?;
    emit_store_slot(&mut asm, Gpr::Rsi, 1)?;
    emit_store_slot(&mut asm, Gpr::Rdx, 2)?;
    emit_store_slot(&mut asm, Gpr::Rcx, 3)?;

    let mut pending_calls = Vec::new();
    let mut loop_exit_stack = Vec::new();
    emit_sw_stmt(
        body,
        &witness_callees,
        &expected_call_hashes,
        &mut asm,
        &mut pending_calls,
        &mut loop_exit_stack,
    )?;

    emit_load_slot(&mut asm, Gpr::Rax, ret_slot)?;
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRI32 {
        op: AluOp::Add,
        dst: Gpr::Rsp,
        imm32: frame_i32,
    }));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::PopReg(Gpr::Rbx)));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::Ret));

    let layout = asm
        .compute_layout(BranchRelaxPolicy::FixedRel32)
        .map_err(map_sw_encode_err)?;
    debug_assert_eq!(layout.total_bytes, caller_len);

    let mut call_targets = BTreeMap::new();
    for pending in &pending_calls {
        call_targets.insert(pending.site_id, pending.target_offset);
    }
    let encoded = asm
        .encode_with_layout(&layout, &call_targets)
        .map_err(map_sw_encode_err)?;

    let mut call_sites = Vec::with_capacity(pending_calls.len());
    for pending in pending_calls {
        let (call_site_pc, disp32) = encoded
            .call_site(pending.site_id)
            .map_err(map_sw_encode_err)?;
        call_sites.push(CallSitePatch {
            call_site_pc,
            callee_idx: pending.callee_idx,
            callee_hash: pending.callee_hash,
            target_offset: pending.target_offset,
            disp32,
        });
    }
    let caller_bytes = encoded.bytes;
    debug_assert_eq!(caller_bytes.len(), caller_len);

    // Assemble contiguous linked `.text` image via typed `Int3` trap padding.
    let placed_callees: Vec<(usize, &[u8])> = witness_callees
        .iter()
        .zip(callee_text_blobs.iter())
        .map(|(entry, blob)| (entry.target_offset, blob.as_slice()))
        .collect();
    let linked_text_bytes =
        assemble_linked_text(&caller_bytes, &placed_callees, cursor).map_err(map_sw_encode_err)?;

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
pub(crate) fn eval_store_world_ssa_with_link_inputs(
    ssa_src: &str,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
    link_table: &SwLinkInputTable,
    child_asts: &BTreeMap<String, StoreWorldSsaProgram>,
) -> Result<u64, CallError> {
    use noble_ssa::nssa_store_world_ir::eval_store_world_ssa;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = LinkInputSwParser::new(ssa_src, &reg, link_table).parse_program()?;

    let mut sw_hash_by_idx: BTreeMap<usize, String> = BTreeMap::new();
    for e in &parsed.sw_link_entries {
        sw_hash_by_idx.insert(e.callee_idx, e.input.raw_text_blake3.as_str().to_string());
    }

    fn read_mem_le(mem: &BTreeMap<u64, u8>, addr: u64, n: usize) -> u64 {
        let mut out = 0u64;
        for i in 0..n {
            let b = mem.get(&addr.wrapping_add(i as u64)).copied().unwrap_or(0);
            out |= u64::from(b) << (8 * i);
        }
        out
    }

    fn read_mem_be(mem: &BTreeMap<u64, u8>, addr: u64, n: usize) -> u64 {
        let mut out = 0u64;
        for i in 0..n {
            let b = mem.get(&addr.wrapping_add(i as u64)).copied().unwrap_or(0);
            out = (out << 8) | u64::from(b);
        }
        out
    }

    fn write_mem_le(mem: &mut BTreeMap<u64, u8>, addr: u64, n: usize, val: u64) {
        for i in 0..n {
            mem.insert(addr.wrapping_add(i as u64), ((val >> (8 * i)) & 0xff) as u8);
        }
    }

    fn write_mem_be(mem: &mut BTreeMap<u64, u8>, addr: u64, n: usize, val: u64) {
        for i in 0..n {
            let shift = 8 * (n - 1 - i);
            mem.insert(addr.wrapping_add(i as u64), ((val >> shift) & 0xff) as u8);
        }
    }

    fn load_width_bytes(w: LoadWidth) -> usize {
        match w {
            LoadWidth::U8 => 1,
            LoadWidth::U16 => 2,
            LoadWidth::U32 => 4,
            LoadWidth::U64 => 8,
        }
    }

    fn store_width_bytes(w: StoreWidth) -> usize {
        match w {
            StoreWidth::U8 => 1,
            StoreWidth::U16 => 2,
            StoreWidth::U32 => 4,
            StoreWidth::U64 => 8,
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum LinkEvalFlow {
        Continue,
        Break,
    }

    fn eval_stmt(
        stmt: &StoreWorldStmt,
        slots: &mut [u64],
        mem: &mut BTreeMap<u64, u8>,
        sw_hash_by_idx: &BTreeMap<usize, String>,
        child_asts: &BTreeMap<String, StoreWorldSsaProgram>,
    ) -> Result<LinkEvalFlow, CallError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(LinkEvalFlow::Continue),
            StoreWorldStmt::SetConst { dst, imm } => {
                slots[*dst] = *imm;
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::Copy { dst, src } => {
                slots[*dst] = slots[*src];
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::Load {
                rc: _,
                width,
                dst,
                base,
                idx,
            } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                slots[*dst] = read_mem_le(mem, addr, load_width_bytes(*width));
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::LoadBE {
                rc: _,
                width,
                dst,
                base,
                idx,
            } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                slots[*dst] = read_mem_be(mem, addr, load_width_bytes(*width));
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::Store {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                write_mem_le(mem, addr, store_width_bytes(*width), slots[*val]);
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::StoreBE {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                write_mem_be(mem, addr, store_width_bytes(*width), slots[*val]);
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::Call { callee_idx, .. } => Err(CallError::new(
                "E_SW_EVAL",
                format!("builtin call callee_idx {callee_idx} not supported in link-input test eval"),
            )),
            StoreWorldStmt::CallSW {
                dst,
                callee_idx,
                callee_hash: _,
                args,
            } => {
                let raw_b3 = sw_hash_by_idx.get(callee_idx).ok_or_else(|| {
                    CallError::new("E_SW_EVAL", format!("missing sw callee_idx {callee_idx}"))
                })?;
                let child = child_asts.get(raw_b3).ok_or_else(|| {
                    CallError::new("E_SW_EVAL", format!("missing child AST for hash {raw_b3}"))
                })?;
                let mut cargs = [0u64; 4];
                for (i, slot_idx) in args.iter().enumerate().take(4) {
                    cargs[i] = slots[*slot_idx];
                }
                slots[*dst] = eval_store_world_ssa(child, cargs, mem)?;
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                if slots[*cond] != 0 {
                    eval_stmt(then_body, slots, mem, sw_hash_by_idx, child_asts)
                } else {
                    eval_stmt(else_body, slots, mem, sw_hash_by_idx, child_asts)
                }
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let limit = slots[*count_slot];
                slots[*iter_slot] = 0;
                for i in 0..limit {
                    match eval_stmt(body, slots, mem, sw_hash_by_idx, child_asts)? {
                        LinkEvalFlow::Continue => {
                            slots[*iter_slot] = i.wrapping_add(1);
                        }
                        LinkEvalFlow::Break => {
                            break;
                        }
                    }
                }
                Ok(LinkEvalFlow::Continue)
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                if slots[*cond_slot] != 0 {
                    Ok(LinkEvalFlow::Break)
                } else {
                    Ok(LinkEvalFlow::Continue)
                }
            }
            StoreWorldStmt::Pair(a, b) => {
                match eval_stmt(a, slots, mem, sw_hash_by_idx, child_asts)? {
                    LinkEvalFlow::Continue => {
                        eval_stmt(b, slots, mem, sw_hash_by_idx, child_asts)
                    }
                    LinkEvalFlow::Break => Ok(LinkEvalFlow::Break),
                }
            }
        }
    }

    let mut slots = vec![0u64; parsed.num_slots];
    slots[0..4].copy_from_slice(&args);
    match eval_stmt(&parsed.body, &mut slots, mem, &sw_hash_by_idx, child_asts)? {
        LinkEvalFlow::Continue => Ok(slots[parsed.ret_slot]),
        LinkEvalFlow::Break => Err(CallError::new(
            "E_SW_BREAK_OUTSIDE_LOOP",
            "break_if escaped top-level StoreWorld body outside any `for` loop",
        )),
    }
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
            "independent_kernel_verified",
            "StoreWorldCalleeRecord",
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
        use noble_ssa::nssa_store_world_ir::{CodeBodySubrange, SwLinkCalleeInput};

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let inner_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let inner_art = compile_store_world_ssa_to_linked_elf(inner_src, None)
            .expect("compile Layer-1 kv_slot_commit.nssa");
        let inner_parsed = parse_store_world_ssa(inner_src, &reg).expect("parse kv_slot_commit");

        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &inner_parsed,
            text_bytes: inner_art.linked_text_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: inner_art.linked_text_bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })
        .expect("build untrusted SwLinkCalleeInput without proof records");

        let mut link_table = SwLinkInputTable::new();
        link_table
            .register(link_in)
            .expect("register Layer-1 kv_slot_commit in SwLinkInputTable");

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

        let outer_art = compile_store_world_ssa_with_link_inputs(&outer_src, None, &link_table)
            .expect("compile Layer-2 kv_batch_apply via untrusted SwLinkInputTable");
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

        // Verify both call sites patch exact rel32 displacements to callee target_offset
        let target_off = outer_art.witness.callees[0].target_offset;
        assert_eq!(outer_art.call_sites.len(), 2);
        for site in &outer_art.call_sites {
            assert_eq!(site.target_offset, target_off);
            let expected_disp = (target_off as i64) - (site.call_site_pc as i64 + 5);
            assert_eq!(i64::from(site.disp32), expected_disp);
            assert_eq!(outer_art.linked_text_bytes[site.call_site_pc], 0xe8);
        }

        let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &outer_art.elf_bytes,
            "kv_batch_apply",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract Layer-2 ELF");
        assert_eq!(extracted.bytes, outer_art.linked_text_bytes);

        // Negative control 1: short 8-hex prefix selector MUST fail closed
        let prefix_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_prefix(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %val = buf.load_be.u64 %wire, %c0
  %v1 = call_sw @kv_slot_commit#{}(%slot, %c1, %val, %c1)
  ret %v1
}}
"#,
            &inner_art.raw_linked_text_blake3[..8]
        );
        let err_pfx = compile_store_world_ssa_with_link_inputs(&prefix_src, None, &link_table)
            .expect_err("8-hex prefix selector must be rejected");
        assert_eq!(err_pfx.code, "E_OS_INVALID_IMPORT_SELECTOR");

        // Negative control 2: empty link table MUST reject unresolved callee
        let empty_table = SwLinkInputTable::new();
        let err_missing = compile_store_world_ssa_with_link_inputs(&outer_src, None, &empty_table)
            .expect_err("missing callee must fail closed");
        assert_eq!(err_missing.code, "E_SW_LINK_MISSING_DEPENDENCY");
    }

    #[test]
    fn compile_v2_exact_import_id_with_link_inputs_matches_parsed_and_source_paths() {
        use noble_ssa::nssa_store_world_ir::{
            parse_store_world_ssa_with_exact_imports, CodeBodySubrange, SwLinkCalleeInput,
        };
        use noble_ssa::os_roles::{
            ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitProductionSpec,
            PortableSwContract,
        };

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let inner_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let inner_art = compile_store_world_ssa_to_linked_elf(inner_src, None)
            .expect("compile kv_slot_commit");
        let inner_parsed = parse_store_world_ssa(inner_src, &reg).expect("parse kv_slot_commit");

        let spec_id = Blake3Hex::parse(&blake3::hash(b"test-kv-slot-commit-spec/v2").to_hex())
            .expect("valid spec_id");
        let contract = PortableSwContract {
            spec_id,
            contract_name: "kv_slot_commit".to_string(),
            arity: 4,
            param_kinds: vec![
                ParamContractKind::WritableBuffer { byte_len: 64 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ],
            entry_pre: inner_parsed.entry_pre().clone(),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
        };
        let mut catalog = ExactImportCatalog::new();
        let import_id = catalog
            .register(
                "kv_slot_commit",
                &inner_parsed,
                contract,
                OwnedEffectSet::default(),
            )
            .expect("register v2 SwImportId");

        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &inner_parsed,
            text_bytes: inner_art.linked_text_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: inner_art.linked_text_bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: Some(import_id.to_blake3_hex()),
        })
        .expect("untrusted v2 SwLinkCalleeInput");
        let mut link_table = SwLinkInputTable::new();
        link_table.register(link_in).expect("register v2 link input");

        let v2_outer_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_v2(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  %v1 = call_sw @kv_slot_commit#{import_id}(%slot, %c1, %val, %delta)
  ret %v1
}}
"#
        );

        let parsed_v2 = parse_store_world_ssa_with_exact_imports(&v2_outer_src, &reg, &catalog)
            .expect("parse v2 with ExactImportCatalog");
        let art_from_parsed =
            compile_parsed_store_world_with_link_inputs(&parsed_v2, None, &link_table)
                .expect("compile parsed v2 with SwLinkInputTable");
        let art_from_src =
            compile_store_world_ssa_with_link_inputs(&v2_outer_src, None, &link_table)
                .expect("compile source v2 with SwLinkInputTable");

        assert_eq!(art_from_parsed.linked_text_bytes, art_from_src.linked_text_bytes);
        assert_eq!(art_from_parsed.ssa_blake3, art_from_src.ssa_blake3);
        assert_eq!(art_from_parsed.witness.callees.len(), 1);
        assert_eq!(
            art_from_parsed.witness.callees[0].raw_text_blake3,
            inner_art.raw_linked_text_blake3
        );
    }
}
