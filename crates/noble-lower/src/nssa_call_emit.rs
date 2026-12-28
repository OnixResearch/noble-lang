#![forbid(unsafe_code)]
//! Untrusted Scalar-with-`call` x86_64 Machine-Code Compiler, Contiguous `call rel32` Linker,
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
//!   2. A strictly data-only `LinkedCallWitness` (`noble-linked-call-witness/v1`) carrying ONLY
//!      untrusted layout hints (`caller_len`, callee offsets/hashes, `frame_bytes`,
//!      `static_stack_bound_bytes`).
//! - Trusted `noble-pcc verify-linked-pcc` independently parses `.nssa`, extracts actual machine
//!   bytes from the ELF64 `PT_LOAD` segment, generates the consumer-owned hash-pinned Lean
//!   statement, and verifies it via Lean 4.35 + `nanoda_bin` (strict 8 MB stack).

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::store_world_emit::align_up_16;
use crate::x86_typed::{
    assemble_linked_text, AluOp, BranchRelaxPolicy, CallSiteId, CondCode, DispKind, EncodedProgram,
    Gpr, MemWidth, RegAllocInst, RexWSubWidth, ShiftOp, StoreWorldTypedInst, SubWidth,
    TypedAsmProgram, X86EncodeError,
};
use noble_ssa::nssa_call_ir::{
    CallError, LinkedCallWitness, LinkedCalleeWitness, LoadWidth, ParsedScalarCallFn,
    ResolvedCallee, ScalarBinOp, ScalarCallProg, ScalarCallStmt, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

fn scalar_call_slot_not_written(slot: usize, stmt: &ScalarCallStmt) -> bool {
    match stmt {
        ScalarCallStmt::Nop => true,
        ScalarCallStmt::SetConst { dst, .. }
        | ScalarCallStmt::Copy { dst, .. }
        | ScalarCallStmt::BinOp { dst, .. }
        | ScalarCallStmt::Load { dst, .. }
        | ScalarCallStmt::Call { dst, .. } => *dst != slot,
        ScalarCallStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            scalar_call_slot_not_written(slot, then_body)
                && scalar_call_slot_not_written(slot, else_body)
        }
        ScalarCallStmt::ForLoop {
            iter_slot, body, ..
        } => *iter_slot != slot && scalar_call_slot_not_written(slot, body),
        ScalarCallStmt::Pair(a, b) => {
            scalar_call_slot_not_written(slot, a) && scalar_call_slot_not_written(slot, b)
        }
    }
}

/// Exact byte length of the canonical System V prologue (`push rbx; sub rsp, frame; store args 0..3`).
pub const PROLOGUE_LEN: usize = 40;

/// Exact byte length of the canonical System V epilogue (`load ret; add rsp, frame; pop rbx; ret`).
pub const EPILOGUE_LEN: usize = 17;

/// Recorded `call rel32` site inside `caller_bytes` for diagnostics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallSitePatch {
    /// Byte offset of the `0xE8` opcode from caller entry (`0`).
    pub call_site_pc: usize,
    pub callee_idx: usize,
    pub callee_hash: String,
    pub target_offset: usize,
    pub disp32: i32,
}

/// Full untrusted compiled & linked artifact produced by `compile_and_link_scalar_call`.
/// Contains ZERO Lean source or proof tactics!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledLinkedArtifact {
    pub fn_name: String,
    pub canonical_ssa_blake3: String,
    pub depth: usize,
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
    pub witness: LinkedCallWitness,
    pub call_sites: Vec<CallSitePatch>,
    #[serde(skip)]
    pub caller_bytes: Vec<u8>,
    #[serde(skip)]
    pub linked_text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// A symbol exported inside `.dynsym` and `.symtab` pointing into `.text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportedTextSymbol {
    pub name: String,
    pub offset_in_text: usize,
    pub size: usize,
}

pub(crate) fn ensure_or<E>(cond: bool, err: impl FnOnce() -> E) -> Result<(), E> {
    if cond {
        Ok(())
    } else {
        Err(err())
    }
}

pub(crate) fn ensure_call(
    cond: bool,
    code: &'static str,
    msg: impl FnOnce() -> String,
) -> Result<(), CallError> {
    ensure_or(cond, || CallError::new(code, msg()))
}

pub(crate) fn slot_disp32_i32_with_code(
    slot: usize,
    err_code: &'static str,
) -> Result<i32, CallError> {
    let off = slot
        .checked_mul(8)
        .ok_or_else(|| CallError::new(err_code, format!("slot offset overflow for slot {slot}")))?;
    i32::try_from(off)
        .map_err(|_| CallError::new(err_code, format!("slot offset {off} exceeds i32")))
}

fn slot_disp32_i32(slot: usize) -> Result<i32, CallError> {
    slot_disp32_i32_with_code(slot, "E_CALL_EMIT")
}

pub(crate) fn map_typed_encode_err(
    err: X86EncodeError,
    range_code: &'static str,
    emit_code: &'static str,
) -> CallError {
    let code = match err {
        X86EncodeError::BranchOutOfRange { .. } => range_code,
        _ => emit_code,
    };
    CallError::new(code, format!("x86_typed encode error: {err}"))
}

fn map_encode_err(err: X86EncodeError) -> CallError {
    map_typed_encode_err(err, "E_CALL_REL32_RANGE", "E_CALL_EMIT")
}

// ============================================================================
// Typed x86_64 Instruction Stream Emitters (System V AMD64 PIC, Zero Raw Bytes)
// ============================================================================

type CallAsmProgram = TypedAsmProgram<StoreWorldTypedInst>;

pub(crate) struct PendingCallSite {
    pub(crate) site_id: CallSiteId,
    pub(crate) callee_idx: usize,
    pub(crate) callee_hash: String,
    pub(crate) target_offset: usize,
}

pub(crate) fn collect_call_site_patches(
    encoded: &EncodedProgram,
    pending_calls: Vec<PendingCallSite>,
    map_err: impl Fn(X86EncodeError) -> CallError,
) -> Result<Vec<CallSitePatch>, CallError> {
    let mut call_sites = Vec::with_capacity(pending_calls.len());
    for pending in pending_calls {
        let (call_site_pc, disp32) = encoded.call_site(pending.site_id).map_err(&map_err)?;
        call_sites.push(CallSitePatch {
            call_site_pc,
            callee_idx: pending.callee_idx,
            callee_hash: pending.callee_hash,
            target_offset: pending.target_offset,
            disp32,
        });
    }
    Ok(call_sites)
}

#[derive(Clone, Copy)]
enum SlotAccess {
    Load,
    Store,
}

fn emit_slot_mem(
    asm: &mut CallAsmProgram,
    reg: Gpr,
    slot: usize,
    access: SlotAccess,
) -> Result<(), CallError> {
    let disp = DispKind::Disp32(slot_disp32_i32(slot)?);
    let inst = match access {
        SlotAccess::Store => RegAllocInst::StoreMemDisp {
            width: MemWidth::U64,
            base: Gpr::Rsp,
            disp,
            src: reg,
        },
        SlotAccess::Load => RegAllocInst::LoadMemDisp {
            width: MemWidth::U64,
            dst: reg,
            base: Gpr::Rsp,
            disp,
        },
    };
    asm.push(StoreWorldTypedInst::Base(inst));
    Ok(())
}

/// Exact encoded byte length of a `ScalarCallStmt`.
pub fn stmt_encoded_len(stmt: &ScalarCallStmt) -> usize {
    match stmt {
        ScalarCallStmt::Nop => 0,
        ScalarCallStmt::SetConst { .. } => 18,
        ScalarCallStmt::Copy { .. } => 16,
        ScalarCallStmt::BinOp { op, .. } => {
            let op_len = match op {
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
            };
            16 + op_len + 8
        }
        ScalarCallStmt::Load { width, .. } => {
            let load_len = match width {
                LoadWidth::U8 | LoadWidth::U16 => 5,
                LoadWidth::U32 => 3,
                LoadWidth::U64 => 4,
            };
            16 + load_len + 8
        }
        ScalarCallStmt::Call { args, .. } => 8 * args.len() + 5 + 8,
        ScalarCallStmt::IfNz {
            then_body,
            else_body,
            ..
        } => 8 + 3 + 6 + stmt_encoded_len(then_body) + 5 + stmt_encoded_len(else_body),
        ScalarCallStmt::ForLoop { body, .. } => {
            2 + 8 + 8 + 8 + 3 + 6 + stmt_encoded_len(body) + 8 + 3 + 8 + 5
        }
        ScalarCallStmt::Pair(a, b) => stmt_encoded_len(a) + stmt_encoded_len(b),
    }
}

pub(crate) fn emit_cmp_setcc(asm: &mut CallAsmProgram, cc: CondCode) {
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::CmpRR {
        lhs: Gpr::Rax,
        rhs: Gpr::Rcx,
    }));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::SetccAl(cc)));
    asm.push(StoreWorldTypedInst::MovzxAl64 { dst: Gpr::Rax });
}

fn emit_stmt(
    stmt: &ScalarCallStmt,
    callees: &[LinkedCalleeWitness],
    asm: &mut CallAsmProgram,
    pending_calls: &mut Vec<PendingCallSite>,
) -> Result<(), CallError> {
    match stmt {
        ScalarCallStmt::Nop => {}
        ScalarCallStmt::SetConst { dst, imm } => {
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::MovImm64 {
                dst: Gpr::Rax,
                imm: *imm,
            }));
            emit_slot_mem(asm, Gpr::Rax, *dst, SlotAccess::Store)?;
        }
        ScalarCallStmt::Copy { dst, src } => {
            emit_slot_mem(asm, Gpr::Rax, *src, SlotAccess::Load)?;
            emit_slot_mem(asm, Gpr::Rax, *dst, SlotAccess::Store)?;
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            emit_slot_mem(asm, Gpr::Rax, *lhs, SlotAccess::Load)?;
            emit_slot_mem(asm, Gpr::Rcx, *rhs, SlotAccess::Load)?;
            match op {
                ScalarBinOp::Add
                | ScalarBinOp::Sub
                | ScalarBinOp::Band
                | ScalarBinOp::Bor
                | ScalarBinOp::Bxor => {
                    let alu = match op {
                        ScalarBinOp::Add => AluOp::Add,
                        ScalarBinOp::Sub => AluOp::Sub,
                        ScalarBinOp::Band => AluOp::Band,
                        ScalarBinOp::Bor => AluOp::Bor,
                        ScalarBinOp::Bxor => AluOp::Bxor,
                        _ => unreachable!(),
                    };
                    asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRR {
                        op: alu,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    }));
                }
                ScalarBinOp::Mul => asm.push(StoreWorldTypedInst::Base(RegAllocInst::ImulRR {
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                })),
                ScalarBinOp::Shl | ScalarBinOp::Shr => {
                    let shift = if matches!(op, ScalarBinOp::Shl) {
                        ShiftOp::Shl
                    } else {
                        ShiftOp::Shr
                    };
                    asm.push(StoreWorldTypedInst::Base(RegAllocInst::ShiftCl {
                        op: shift,
                        dst: Gpr::Rax,
                    }));
                }
                ScalarBinOp::Eq => emit_cmp_setcc(asm, CondCode::Eq),
                ScalarBinOp::Ne => emit_cmp_setcc(asm, CondCode::Ne),
                ScalarBinOp::Ult => emit_cmp_setcc(asm, CondCode::Ult),
                ScalarBinOp::Ule => emit_cmp_setcc(asm, CondCode::Ule),
                ScalarBinOp::Slt => emit_cmp_setcc(asm, CondCode::Slt),
                ScalarBinOp::Sle => emit_cmp_setcc(asm, CondCode::Sle),
            }
            emit_slot_mem(asm, Gpr::Rax, *dst, SlotAccess::Store)?;
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            emit_slot_mem(asm, Gpr::Rdi, *base, SlotAccess::Load)?;
            emit_slot_mem(asm, Gpr::Rcx, *idx, SlotAccess::Load)?;
            let inst = match width {
                LoadWidth::U8 | LoadWidth::U16 => StoreWorldTypedInst::LoadMemIdxSubRexW {
                    width: if matches!(width, LoadWidth::U8) {
                        RexWSubWidth::U8
                    } else {
                        RexWSubWidth::U16
                    },
                    dst: Gpr::Rax,
                    base: Gpr::Rdi,
                    idx: Gpr::Rcx,
                },
                LoadWidth::U32 => StoreWorldTypedInst::Base(RegAllocInst::LoadMemIdxSubCompact {
                    width: SubWidth::U32,
                    dst: Gpr::Rax,
                    base: Gpr::Rdi,
                    idx: Gpr::Rcx,
                }),
                LoadWidth::U64 => StoreWorldTypedInst::Base(RegAllocInst::LoadMemIdx {
                    dst: Gpr::Rax,
                    base: Gpr::Rdi,
                    idx: Gpr::Rcx,
                }),
            };
            asm.push(inst);
            emit_slot_mem(asm, Gpr::Rax, *dst, SlotAccess::Store)?;
        }
        ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let entry = callees.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_CALL_UNKNOWN_HASH",
                    format!("callee index {callee_idx} missing from link table"),
                )
            })?;
            let expected_hash = entry
                .contract_blake3
                .as_deref()
                .unwrap_or(&entry.raw_text_blake3);
            ensure_call(
                expected_hash == callee_hash,
                "E_CALL_CALLEE_HASH_MISMATCH",
                || format!("call site hash `{callee_hash}` != link entry hash `{expected_hash}`"),
            )?;
            ensure_call(
                args.len() == entry.arity && args.len() <= 4,
                "E_CALL_ARITY_MISMATCH",
                || {
                    format!(
                        "call to `{}` passes {} args, contract expects {}",
                        entry.name,
                        args.len(),
                        entry.arity
                    )
                },
            )?;
            let arg_regs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];
            for (&arg_slot, &reg) in args.iter().zip(arg_regs.iter()) {
                emit_slot_mem(asm, reg, arg_slot, SlotAccess::Load)?;
            }
            let site_id = asm.call_site();
            emit_slot_mem(asm, Gpr::Rax, *dst, SlotAccess::Store)?;
            pending_calls.push(PendingCallSite {
                site_id,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.clone(),
                target_offset: entry.target_offset,
            });
        }
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let else_lbl = asm.new_label();
            let end_lbl = asm.new_label();
            emit_slot_mem(asm, Gpr::Rax, *cond, SlotAccess::Load)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::TestSelf(Gpr::Rax)));
            asm.jcc(CondCode::Eq, else_lbl);
            emit_stmt(then_body, callees, asm, pending_calls)?;
            asm.jmp(end_lbl);
            asm.bind_label(else_lbl);
            emit_stmt(else_body, callees, asm, pending_calls)?;
            asm.bind_label(end_lbl);
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if iter_slot == count_slot
                || !scalar_call_slot_not_written(*count_slot, body)
                || !scalar_call_slot_not_written(*iter_slot, body)
            {
                return Err(CallError::new(
                    "E_CALL_EMIT",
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
            emit_slot_mem(asm, Gpr::Rax, *iter_slot, SlotAccess::Store)?;
            asm.bind_label(loop_start);
            emit_slot_mem(asm, Gpr::Rax, *iter_slot, SlotAccess::Load)?;
            emit_slot_mem(asm, Gpr::Rcx, *count_slot, SlotAccess::Load)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::CmpRR {
                lhs: Gpr::Rax,
                rhs: Gpr::Rcx,
            }));
            asm.jcc(CondCode::Uge, loop_exit);
            emit_stmt(body, callees, asm, pending_calls)?;
            emit_slot_mem(asm, Gpr::Rax, *iter_slot, SlotAccess::Load)?;
            asm.push(StoreWorldTypedInst::Base(RegAllocInst::IncReg(Gpr::Rax)));
            emit_slot_mem(asm, Gpr::Rax, *iter_slot, SlotAccess::Store)?;
            asm.jmp(loop_start);
            asm.bind_label(loop_exit);
        }
        ScalarCallStmt::Pair(a, b) => {
            emit_stmt(a, callees, asm, pending_calls)?;
            emit_stmt(b, callees, asm, pending_calls)?;
        }
    }
    Ok(())
}

/// Compute exact static stack bound in bytes (`8 + frameBytes + maxCalleeCallStack`,
/// where each callee call consumes `8 + callee.static_stack_bytes` bytes of stack).
pub fn compute_static_stack_bound(prog: &ScalarCallProg, callees: &[LinkedCalleeWitness]) -> usize {
    let max_callee_call_stack = callees
        .iter()
        .map(|e| 8 + e.static_stack_bytes)
        .max()
        .unwrap_or(0);
    8 + prog.frame_bytes + max_callee_call_stack
}

fn verify_resolved_callee_integrity(c: &ResolvedCallee) -> Result<(), CallError> {
    let actual_raw = blake3::hash(&c.text_bytes).to_hex().to_string();
    ensure_call(
        actual_raw == c.raw_text_blake3,
        "E_CALL_CALLEE_HASH_MISMATCH",
        || {
            format!(
                "callee `{}` raw BLAKE3 mismatch: expected {}, got {}",
                c.canonical_name, c.raw_text_blake3, actual_raw
            )
        },
    )?;
    let actual_dom = hash_pcc_text_bytes(&c.text_bytes);
    ensure_call(
        actual_dom == c.text_blake3,
        "E_CALL_CALLEE_HASH_MISMATCH",
        || {
            format!(
                "callee `{}` domain BLAKE3 mismatch: expected {}, got {}",
                c.canonical_name, c.text_blake3, actual_dom
            )
        },
    )
}

/// Compile and link a parsed `ParsedScalarCallFn` into:
/// 1. Contiguous linked PIC x86_64 `.text` image `[caller | 0xCC align16 | callee0 | 0xCC align16 | ...]`
/// 2. Hardened `-nostdlib` ELF64 `.so` exposing the entry symbol + linked callees
/// 3. Strictly data-only `LinkedCallWitness` (`noble-linked-call-witness/v1`, ZERO Lean source!)
pub fn compile_and_link_scalar_call(
    parsed: &ParsedScalarCallFn,
) -> Result<CompiledLinkedArtifact, CallError> {
    let prog = &parsed.prog;
    ensure_call(prog.num_slots >= 4, "E_CALL_EMIT", || {
        format!("num_slots ({}) must be >= 4", prog.num_slots)
    })?;
    ensure_call(
        prog.frame_bytes.is_multiple_of(16)
            && prog.frame_bytes >= prog.num_slots * 8
            && prog.frame_bytes < (1usize << 31),
        "E_CALL_EMIT",
        || {
            format!(
                "invalid frame_bytes {} for {} slots",
                prog.frame_bytes, prog.num_slots
            )
        },
    )?;
    ensure_call(prog.ret_slot < prog.num_slots, "E_CALL_EMIT", || {
        format!(
            "ret_slot {} out of bounds for {} slots",
            prog.ret_slot, prog.num_slots
        )
    })?;

    // Pass 1: Assign strictly ascending 16-byte-aligned target offsets after caller.
    let caller_len = PROLOGUE_LEN + stmt_encoded_len(&prog.body) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut witness_callees = Vec::with_capacity(parsed.callees.len());
    for c in &parsed.callees {
        verify_resolved_callee_integrity(c)?;
        witness_callees.push(LinkedCalleeWitness {
            callee_idx: c.callee_idx,
            name: c.canonical_name.clone(),
            ssa_blake3: c.ssa_blake3.clone(),
            raw_text_blake3: c.raw_text_blake3.clone(),
            text_blake3: c.text_blake3.clone(),
            target_offset: cursor,
            byte_len: c.text_bytes.len(),
            arity: c.arity,
            static_stack_bytes: c.static_stack_bytes,
            contract_blake3: c.contract_blake3.clone(),
        });
        cursor = align_up_16(cursor + c.text_bytes.len());
    }

    // Pass 2: Build typed instruction stream (Prologue + Body + Epilogue) and resolve layout
    // BEFORE emitting or hashing any machine bytes.
    let frame_i32 = i32::try_from(prog.frame_bytes)
        .map_err(|_| CallError::new("E_CALL_EMIT", "frame_bytes exceeds i32"))?;
    let mut asm = CallAsmProgram::new();
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::PushReg(Gpr::Rbx)));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRI32 {
        op: AluOp::Sub,
        dst: Gpr::Rsp,
        imm32: frame_i32,
    }));
    for (slot, reg) in [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx]
        .into_iter()
        .enumerate()
    {
        emit_slot_mem(&mut asm, reg, slot, SlotAccess::Store)?;
    }

    let mut pending_calls = Vec::new();
    emit_stmt(&prog.body, &witness_callees, &mut asm, &mut pending_calls)?;

    emit_slot_mem(&mut asm, Gpr::Rax, prog.ret_slot, SlotAccess::Load)?;
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::AluRI32 {
        op: AluOp::Add,
        dst: Gpr::Rsp,
        imm32: frame_i32,
    }));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::PopReg(Gpr::Rbx)));
    asm.push(StoreWorldTypedInst::Base(RegAllocInst::Ret));

    let layout = asm
        .compute_layout(BranchRelaxPolicy::FixedRel32)
        .map_err(map_encode_err)?;
    debug_assert_eq!(layout.total_bytes, caller_len);

    let mut call_targets = BTreeMap::new();
    for pending in &pending_calls {
        call_targets.insert(pending.site_id, pending.target_offset);
    }
    let encoded = asm
        .encode_with_layout(&layout, &call_targets)
        .map_err(map_encode_err)?;
    let call_sites = collect_call_site_patches(&encoded, pending_calls, map_encode_err)?;
    let caller_bytes = encoded.bytes;
    debug_assert_eq!(caller_bytes.len(), caller_len);

    // Assemble contiguous linked `.text` image via typed `Int3` trap padding.
    let placed_callees: Vec<(usize, &[u8])> = witness_callees
        .iter()
        .zip(parsed.callees.iter())
        .map(|(entry, callee)| (entry.target_offset, callee.text_bytes.as_slice()))
        .collect();
    let linked_text_bytes =
        assemble_linked_text(&caller_bytes, &placed_callees, cursor).map_err(map_encode_err)?;

    let extra_syms: Vec<ExportedTextSymbol> = witness_callees
        .iter()
        .map(|e| ExportedTextSymbol {
            name: e.name.clone(),
            offset_in_text: e.target_offset,
            size: e.byte_len,
        })
        .collect();
    let elf_bytes = package_linked_pic_elf64_so(&parsed.fn_name, &linked_text_bytes, &extra_syms)?;

    let max_callee_call_stack = parsed
        .callees
        .iter()
        .map(|c| 8 + c.effective_stack_bytes())
        .max()
        .unwrap_or(0);
    let static_stack_bound_bytes = 8 + prog.frame_bytes + max_callee_call_stack;
    let caller_blake3 = hash_pcc_text_bytes(&caller_bytes);
    let linked_text_blake3 = hash_pcc_text_bytes(&linked_text_bytes);
    let raw_linked_text_blake3 = blake3::hash(&linked_text_bytes).to_hex().to_string();

    let witness = LinkedCallWitness {
        schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
        fn_name: parsed.fn_name.clone(),
        caller_len: caller_bytes.len(),
        linked_text_len: linked_text_bytes.len(),
        frame_bytes: prog.frame_bytes,
        static_stack_bound_bytes,
        callees: witness_callees,
    };

    Ok(CompiledLinkedArtifact {
        fn_name: parsed.fn_name.clone(),
        canonical_ssa_blake3: parsed.canonical_ssa_blake3.clone(),
        depth: parsed.depth,
        num_slots: prog.num_slots,
        frame_bytes: prog.frame_bytes,
        static_stack_bound_bytes,
        caller_len: caller_bytes.len(),
        linked_text_len: linked_text_bytes.len(),
        caller_blake3,
        linked_text_blake3,
        raw_linked_text_blake3,
        stmt_count: prog.body.stmt_count(),
        call_site_count: call_sites.len(),
        witness,
        call_sites,
        caller_bytes,
        linked_text_bytes,
        elf_bytes,
    })
}

// ============================================================================
// Standalone `-nostdlib` ELF64 `ET_DYN` Shared Object Packager
// ============================================================================

fn validate_symbol_name(name: &str) -> Result<(), CallError> {
    ensure_call(
        !name.is_empty() && name.len() <= 128,
        "E_CALL_ELF_SYMBOL",
        || format!("invalid ELF symbol name length for `{name}`"),
    )?;
    let bytes = name.as_bytes();
    ensure_call(
        bytes[0].is_ascii_alphabetic() || bytes[0] == b'_',
        "E_CALL_ELF_SYMBOL",
        || format!("ELF symbol `{name}` must start with ASCII letter or `_`"),
    )?;
    ensure_call(
        bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_'),
        "E_CALL_ELF_SYMBOL",
        || format!("ELF symbol `{name}` contains invalid characters"),
    )
}

/// Package a contiguous linked PIC x86_64 `.text` image into a standalone `-nostdlib`
/// ELF64 `ET_DYN` shared object (W^X segments, zero relocations, zero `DT_NEEDED`).
pub fn package_linked_pic_elf64_so(
    primary_fn_name: &str,
    text_bytes: &[u8],
    extra_symbols: &[ExportedTextSymbol],
) -> Result<Vec<u8>, CallError> {
    validate_symbol_name(primary_fn_name)?;
    ensure_call(
        !text_bytes.is_empty() && text_bytes.len() <= 262_144,
        "E_CALL_ELF_SIZE",
        || {
            format!(
                "invalid linked PIC .text size {} (expected 1..=262144)",
                text_bytes.len()
            )
        },
    )?;

    let mut symbols = Vec::with_capacity(1 + extra_symbols.len());
    symbols.push(ExportedTextSymbol {
        name: primary_fn_name.to_string(),
        offset_in_text: 0,
        size: text_bytes.len(),
    });
    for sym in extra_symbols {
        validate_symbol_name(&sym.name)?;
        ensure_call(
            sym.offset_in_text
                .checked_add(sym.size)
                .is_some_and(|end| end <= text_bytes.len()),
            "E_CALL_ELF_SYMBOL",
            || {
                format!(
                    "symbol `{}` [{}, +{}) exceeds .text length {}",
                    sym.name,
                    sym.offset_in_text,
                    sym.size,
                    text_bytes.len()
                )
            },
        )?;
        if !symbols.iter().any(|s| s.name == sym.name) {
            symbols.push(sym.clone());
        }
    }

    build_pic_elf64_so_bytes(&symbols, text_bytes)
        .map_err(|msg| CallError::new("E_CALL_ELF_LAYOUT", msg))
}

fn align_up_usize(val: usize, align: usize) -> usize {
    debug_assert!(align.is_power_of_two());
    (val + align - 1) & !(align - 1)
}

struct ElfPhdrSpec {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

fn push_phdr(buf: &mut Vec<u8>, spec: &ElfPhdrSpec) {
    buf.extend_from_slice(&spec.p_type.to_le_bytes());
    buf.extend_from_slice(&spec.p_flags.to_le_bytes());
    buf.extend_from_slice(&spec.p_offset.to_le_bytes());
    buf.extend_from_slice(&spec.p_vaddr.to_le_bytes());
    buf.extend_from_slice(&spec.p_vaddr.to_le_bytes()); // p_paddr
    buf.extend_from_slice(&spec.p_filesz.to_le_bytes());
    buf.extend_from_slice(&spec.p_memsz.to_le_bytes());
    buf.extend_from_slice(&spec.p_align.to_le_bytes());
}

struct ElfShdrSpec {
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
}

fn push_shdr(buf: &mut Vec<u8>, spec: &ElfShdrSpec) {
    buf.extend_from_slice(&spec.sh_name.to_le_bytes());
    buf.extend_from_slice(&spec.sh_type.to_le_bytes());
    buf.extend_from_slice(&spec.sh_flags.to_le_bytes());
    buf.extend_from_slice(&spec.sh_addr.to_le_bytes());
    buf.extend_from_slice(&spec.sh_offset.to_le_bytes());
    buf.extend_from_slice(&spec.sh_size.to_le_bytes());
    buf.extend_from_slice(&spec.sh_link.to_le_bytes());
    buf.extend_from_slice(&spec.sh_info.to_le_bytes());
    buf.extend_from_slice(&spec.sh_addralign.to_le_bytes());
    buf.extend_from_slice(&spec.sh_entsize.to_le_bytes());
}

/// Shared `-nostdlib` ELF64 `ET_DYN` serializer for standalone and linked PIC `.text` images.
pub(crate) fn build_pic_elf64_so_bytes(
    symbols: &[ExportedTextSymbol],
    text_bytes: &[u8],
) -> Result<Vec<u8>, &'static str> {
    const ELF64_EHDR_SIZE: usize = 64;
    const ELF64_PHDR_SIZE: usize = 56;
    const ELF64_SHDR_SIZE: usize = 64;
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 0x1;
    const PF_W: u32 = 0x2;
    const PF_R: u32 = 0x4;
    const SHT_PROGBITS: u32 = 1;
    const SHT_SYMTAB: u32 = 2;
    const SHT_STRTAB: u32 = 3;
    const SHT_HASH: u32 = 5;
    const SHT_DYNAMIC: u32 = 6;
    const SHT_DYNSYM: u32 = 11;
    const SHF_WRITE: u64 = 0x1;
    const SHF_ALLOC: u64 = 0x2;
    const SHF_EXECINSTR: u64 = 0x4;
    const DT_NULL: i64 = 0;
    const DT_HASH: i64 = 4;
    const DT_STRTAB: i64 = 5;
    const DT_SYMTAB: i64 = 6;
    const DT_STRSZ: i64 = 10;
    const DT_SYMENT: i64 = 11;

    let mut shstrtab = vec![0u8];
    let mut push_shname = |s: &[u8]| -> u32 {
        let off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(s);
        off
    };
    let sh_dynsym_name = push_shname(b".dynsym\0");
    let sh_dynstr_name = push_shname(b".dynstr\0");
    let sh_text_name = push_shname(b".text\0");
    let sh_dynamic_name = push_shname(b".dynamic\0");
    let sh_symtab_name = push_shname(b".symtab\0");
    let sh_strtab_name = push_shname(b".strtab\0");
    let sh_shstrtab_name = push_shname(b".shstrtab\0");
    let sh_hash_name = push_shname(b".hash\0");

    let text_vaddr: u64 = 0x1000;
    let mut dynstr = vec![0u8];
    let mut sym_entries = vec![0u8; 24]; // STN_UNDEF
    for sym in symbols {
        let name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(sym.name.as_bytes());
        dynstr.push(0);
        sym_entries.extend_from_slice(&name_off.to_le_bytes());
        sym_entries.push((1u8 << 4) | 2u8); // STB_GLOBAL | STT_FUNC
        sym_entries.push(0); // STV_DEFAULT
        sym_entries.extend_from_slice(&3u16.to_le_bytes()); // section 3 = .text
        sym_entries.extend_from_slice(&(text_vaddr + sym.offset_in_text as u64).to_le_bytes());
        sym_entries.extend_from_slice(&(sym.size as u64).to_le_bytes());
    }

    let phnum: u16 = 5;
    let phoff: u64 = ELF64_EHDR_SIZE as u64;
    let mut elf = vec![0u8; ELF64_EHDR_SIZE + (phnum as usize) * ELF64_PHDR_SIZE];

    let dynsym_off = align_up_usize(elf.len(), 8);
    elf.resize(dynsym_off, 0);
    elf.extend_from_slice(&sym_entries);

    let dynstr_off = elf.len();
    elf.extend_from_slice(&dynstr);

    // SysV DT_HASH table (nbucket=1, nchain=sym_count) matching `.dynsym`
    let hash_off = align_up_usize(elf.len(), 4);
    elf.resize(hash_off, 0);
    let nchain =
        u32::try_from(sym_entries.len() / 24).map_err(|_| "dynamic symbol count overflows u32")?;
    let nbucket: u32 = 1;
    let mut hash_bytes = Vec::with_capacity(8 + ((nbucket + nchain) as usize) * 4);
    hash_bytes.extend_from_slice(&nbucket.to_le_bytes());
    hash_bytes.extend_from_slice(&nchain.to_le_bytes());
    let first_sym: u32 = if nchain > 1 { 1 } else { 0 };
    hash_bytes.extend_from_slice(&first_sym.to_le_bytes());
    for i in 0..nchain {
        let next: u32 = if i == 0 || i + 1 >= nchain { 0 } else { i + 1 };
        hash_bytes.extend_from_slice(&next.to_le_bytes());
    }
    elf.extend_from_slice(&hash_bytes);
    let ro_filesz = elf.len() as u64;

    let text_off: usize = 0x1000;
    if elf.len() > text_off {
        return Err("read-only ELF metadata exceeded 0x1000 page boundary");
    }
    elf.resize(text_off, 0);
    elf.extend_from_slice(text_bytes);

    let dynamic_off = align_up_usize(text_off + text_bytes.len(), 0x1000);
    elf.resize(dynamic_off, 0);
    let dyn_entries: [(i64, u64); 6] = [
        (DT_HASH, hash_off as u64),
        (DT_SYMTAB, dynsym_off as u64),
        (DT_STRTAB, dynstr_off as u64),
        (DT_STRSZ, dynstr.len() as u64),
        (DT_SYMENT, 24),
        (DT_NULL, 0),
    ];
    let mut dyn_bytes = Vec::with_capacity(dyn_entries.len() * 16);
    for (tag, val) in dyn_entries {
        dyn_bytes.extend_from_slice(&tag.to_le_bytes());
        dyn_bytes.extend_from_slice(&val.to_le_bytes());
    }
    elf.extend_from_slice(&dyn_bytes);
    let rw_filesz = dyn_bytes.len() as u64;

    let symtab_off = align_up_usize(elf.len(), 8);
    elf.resize(symtab_off, 0);
    elf.extend_from_slice(&sym_entries);

    let strtab_off = elf.len();
    elf.extend_from_slice(&dynstr);

    let shstrtab_off = elf.len();
    elf.extend_from_slice(&shstrtab);

    let shoff = align_up_usize(elf.len(), 8);
    elf.resize(shoff, 0);

    let shdrs = [
        ElfShdrSpec {
            sh_name: 0,
            sh_type: 0,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: 0,
            sh_size: 0,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 0,
            sh_entsize: 0,
        },
        ElfShdrSpec {
            sh_name: sh_dynsym_name,
            sh_type: SHT_DYNSYM,
            sh_flags: SHF_ALLOC,
            sh_addr: dynsym_off as u64,
            sh_offset: dynsym_off as u64,
            sh_size: sym_entries.len() as u64,
            sh_link: 2,
            sh_info: 1,
            sh_addralign: 8,
            sh_entsize: 24,
        },
        ElfShdrSpec {
            sh_name: sh_dynstr_name,
            sh_type: SHT_STRTAB,
            sh_flags: SHF_ALLOC,
            sh_addr: dynstr_off as u64,
            sh_offset: dynstr_off as u64,
            sh_size: dynstr.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
        ElfShdrSpec {
            sh_name: sh_text_name,
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_ALLOC | SHF_EXECINSTR,
            sh_addr: text_vaddr,
            sh_offset: text_off as u64,
            sh_size: text_bytes.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
        },
        ElfShdrSpec {
            sh_name: sh_dynamic_name,
            sh_type: SHT_DYNAMIC,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_addr: dynamic_off as u64,
            sh_offset: dynamic_off as u64,
            sh_size: dyn_bytes.len() as u64,
            sh_link: 2,
            sh_info: 0,
            sh_addralign: 8,
            sh_entsize: 16,
        },
        ElfShdrSpec {
            sh_name: sh_symtab_name,
            sh_type: SHT_SYMTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: symtab_off as u64,
            sh_size: sym_entries.len() as u64,
            sh_link: 6,
            sh_info: 1,
            sh_addralign: 8,
            sh_entsize: 24,
        },
        ElfShdrSpec {
            sh_name: sh_strtab_name,
            sh_type: SHT_STRTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: strtab_off as u64,
            sh_size: dynstr.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
        ElfShdrSpec {
            sh_name: sh_shstrtab_name,
            sh_type: SHT_STRTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: shstrtab_off as u64,
            sh_size: shstrtab.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        },
        ElfShdrSpec {
            sh_name: sh_hash_name,
            sh_type: SHT_HASH,
            sh_flags: SHF_ALLOC,
            sh_addr: hash_off as u64,
            sh_offset: hash_off as u64,
            sh_size: hash_bytes.len() as u64,
            sh_link: 1,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 4,
        },
    ];
    for shdr in &shdrs {
        push_shdr(&mut elf, shdr);
    }

    let phdrs = [
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R,
            p_offset: 0,
            p_vaddr: 0,
            p_filesz: ro_filesz,
            p_memsz: ro_filesz,
            p_align: 0x1000,
        },
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_X,
            p_offset: text_off as u64,
            p_vaddr: text_vaddr,
            p_filesz: text_bytes.len() as u64,
            p_memsz: text_bytes.len() as u64,
            p_align: 0x1000,
        },
        ElfPhdrSpec {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_W,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: rw_filesz,
            p_memsz: rw_filesz,
            p_align: 0x1000,
        },
        ElfPhdrSpec {
            p_type: PT_DYNAMIC,
            p_flags: PF_R | PF_W,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: rw_filesz,
            p_memsz: rw_filesz,
            p_align: 8,
        },
        ElfPhdrSpec {
            p_type: PT_GNU_STACK,
            p_flags: PF_R | PF_W,
            p_offset: 0,
            p_vaddr: 0,
            p_filesz: 0,
            p_memsz: 0,
            p_align: 0x10,
        },
    ];
    let mut ph_buf = Vec::with_capacity((phnum as usize) * ELF64_PHDR_SIZE);
    for phdr in &phdrs {
        push_phdr(&mut ph_buf, phdr);
    }
    elf[ELF64_EHDR_SIZE..ELF64_EHDR_SIZE + ph_buf.len()].copy_from_slice(&ph_buf);

    let shnum = shdrs.len() as u16;
    let shstrndx: u16 = 7;
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[32..40].copy_from_slice(&phoff.to_le_bytes());
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&phnum.to_le_bytes());
    elf[58..60].copy_from_slice(&(ELF64_SHDR_SIZE as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&shnum.to_le_bytes());
    elf[62..64].copy_from_slice(&shstrndx.to_le_bytes());

    Ok(elf)
}

/// Format lowercase hex for diagnostic receipts (never authoritative for PCC!).
pub fn linked_text_hex_diagnostic(art: &CompiledLinkedArtifact) -> String {
    bytes_to_hex(&art.linked_text_bytes)
}
