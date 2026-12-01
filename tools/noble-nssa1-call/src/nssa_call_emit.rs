#![forbid(unsafe_code)]
//! NSSA-1B: Generic Scalar-with-`call` x86_64 Machine-Code Compiler, Contiguous `call rel32`
//! Linker, Fail-Closed Link Verifier, and Consumer-Owned Lean Verification Stub Emitter.
//!
//! Emits 100% byte-for-byte compatible x86_64 PIC machine code matching `X86_64CallLinkSem.lean`:
//! - Prologue (40B): `push rbx`, `sub rsp, frameBytes`, store `rdi/rsi/rdx/rcx` to slots `0..3`
//! - Uniform 8-byte `[rsp + disp32]` slot loads/stores (16B-aligned `rsp` at every `call rel32`)
//! - Exact `call rel32` (`E8 disp32`) patching into contiguous linked image
//!   `[caller_bytes | 0xCC align16 | callee0 | 0xCC align16 | callee1 ...]`
//! - Epilogue (17B): load `retSlot` into `rax`, `add rsp, frameBytes`, `pop rbx`, `ret`
//! - Consumer-owned Lean stub invoking `validateScalarCallProg_sound _ _ _ rfl` with ZERO
//!   hand-written per-function Lean tactics!

use serde::{Deserialize, Serialize};

use crate::callees::BuiltinCalleeKind;
use crate::elf::{package_linked_pic_elf64_so, ExportedTextSymbol};
use crate::error::{bytes_to_hex, hash_pcc_text_bytes, CallError};
use crate::nssa_call_ir::{
    LoadWidth, ParsedScalarCallFn, ResolvedCallee, ScalarBinOp, ScalarCallProg, ScalarCallStmt,
};

/// Exact byte length of the canonical System V prologue (`push rbx; sub rsp, frame; store args 0..3`).
pub const PROLOGUE_LEN: usize = 40;

/// Exact byte length of the canonical System V epilogue (`load ret; add rsp, frame; pop rbx; ret`).
pub const EPILOGUE_LEN: usize = 17;

/// Maximum chunk size for Lean `codeChunks : List (List UInt8)` (ensures `O(N)` `nanoda_bin`
/// checking on strict 8 MB stack!).
pub const LEAN_CODE_CHUNK_BYTES: usize = 32;

/// A linked callee placement inside the contiguous `.text` image.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinkTableEntry {
    pub callee_idx: usize,
    pub canonical_name: String,
    pub kind: BuiltinCalleeKind,
    pub lean_contract_ident: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    /// Exact byte offset of this callee from caller entry (`offset 0`), 16-byte aligned.
    pub target_offset: usize,
    pub byte_len: usize,
}

/// Recorded `call rel32` site inside `caller_bytes` for auditing and negative testing.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallSitePatch {
    /// Byte offset of the `0xE8` opcode from caller entry (`0`).
    pub call_site_pc: usize,
    pub callee_idx: usize,
    pub callee_hash: String,
    pub target_offset: usize,
    pub disp32: i32,
}

/// Full compiled & linked artifact produced by `compile_and_link_scalar_call`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledLinkedArtifact {
    pub fn_name: String,
    pub canonical_ssa_blake3: String,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub caller_blake3: String,
    pub linked_text_blake3: String,
    pub caller_bytes_hex: String,
    pub linked_text_hex: String,
    pub stmt_count: usize,
    pub call_site_count: usize,
    pub link_table: Vec<LinkTableEntry>,
    pub call_sites: Vec<CallSitePatch>,
    #[serde(skip)]
    pub caller_bytes: Vec<u8>,
    #[serde(skip)]
    pub linked_text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
    #[serde(skip)]
    pub lean_stub: String,
}

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

fn slot_disp32(slot: usize) -> Result<[u8; 4], CallError> {
    let off = slot.checked_mul(8).ok_or_else(|| {
        CallError::new("E_CALL_EMIT", format!("slot offset overflow for slot {slot}"))
    })?;
    let off_u32 = u32::try_from(off).map_err(|_| {
        CallError::new("E_CALL_EMIT", format!("slot offset {off} exceeds u32"))
    })?;
    Ok(off_u32.to_le_bytes())
}

// ============================================================================
// Exact x86_64 Instruction Encoders (100% matching `X86_64CallLinkSem.lean`)
// ============================================================================

fn emit_load_slot(out: &mut Vec<u8>, modrm_reg: u8, slot: usize) -> Result<(), CallError> {
    // `48 8b <modrm_reg> 24 <u32le disp32>`: mov r64, [rsp + disp32]
    let disp = slot_disp32(slot)?;
    out.extend_from_slice(&[0x48, 0x8b, modrm_reg, 0x24]);
    out.extend_from_slice(&disp);
    Ok(())
}

fn emit_store_slot(out: &mut Vec<u8>, modrm_reg: u8, slot: usize) -> Result<(), CallError> {
    // `48 89 <modrm_reg> 24 <u32le disp32>`: mov [rsp + disp32], r64
    let disp = slot_disp32(slot)?;
    out.extend_from_slice(&[0x48, 0x89, modrm_reg, 0x24]);
    out.extend_from_slice(&disp);
    Ok(())
}

const MODRM_RAX: u8 = 0x84;
const MODRM_RCX: u8 = 0x8c;
const MODRM_RDX: u8 = 0x94;
const MODRM_RSI: u8 = 0xb4;
const MODRM_RDI: u8 = 0xbc;

fn emit_load_rax(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_load_slot(out, MODRM_RAX, slot)
}
fn emit_load_rcx(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_load_slot(out, MODRM_RCX, slot)
}
fn emit_load_rdx(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_load_slot(out, MODRM_RDX, slot)
}
fn emit_load_rsi(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_load_slot(out, MODRM_RSI, slot)
}
fn emit_load_rdi(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_load_slot(out, MODRM_RDI, slot)
}

fn emit_store_rax(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_store_slot(out, MODRM_RAX, slot)
}
fn emit_store_rcx(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_store_slot(out, MODRM_RCX, slot)
}
fn emit_store_rdx(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_store_slot(out, MODRM_RDX, slot)
}
fn emit_store_rsi(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_store_slot(out, MODRM_RSI, slot)
}
fn emit_store_rdi(out: &mut Vec<u8>, slot: usize) -> Result<(), CallError> {
    emit_store_slot(out, MODRM_RDI, slot)
}

/// Exact encoded byte length of a `ScalarCallStmt` (matches Pass 2 output byte-for-byte!).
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
        ScalarCallStmt::ForLoop { body, .. } => 2 + 8 + 8 + 8 + 3 + 6 + stmt_encoded_len(body) + 8 + 3 + 8 + 5,
        ScalarCallStmt::Pair(a, b) => stmt_encoded_len(a) + stmt_encoded_len(b),
    }
}

fn emit_stmt(
    stmt: &ScalarCallStmt,
    link_table: &[LinkTableEntry],
    out: &mut Vec<u8>,
    call_sites: &mut Vec<CallSitePatch>,
) -> Result<(), CallError> {
    let start_len = out.len();
    match stmt {
        ScalarCallStmt::Nop => {}
        ScalarCallStmt::SetConst { dst, imm } => {
            out.extend_from_slice(&[0x48, 0xb8]);
            out.extend_from_slice(&imm.to_le_bytes());
            emit_store_rax(out, *dst)?;
        }
        ScalarCallStmt::Copy { dst, src } => {
            emit_load_rax(out, *src)?;
            emit_store_rax(out, *dst)?;
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            emit_load_rax(out, *lhs)?;
            emit_load_rcx(out, *rhs)?;
            match op {
                ScalarBinOp::Add => out.extend_from_slice(&[0x48, 0x01, 0xc8]),
                ScalarBinOp::Sub => out.extend_from_slice(&[0x48, 0x29, 0xc8]),
                ScalarBinOp::Mul => out.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]),
                ScalarBinOp::Band => out.extend_from_slice(&[0x48, 0x21, 0xc8]),
                ScalarBinOp::Bor => out.extend_from_slice(&[0x48, 0x09, 0xc8]),
                ScalarBinOp::Bxor => out.extend_from_slice(&[0x48, 0x31, 0xc8]),
                ScalarBinOp::Shl => out.extend_from_slice(&[0x48, 0xd3, 0xe0]),
                ScalarBinOp::Shr => out.extend_from_slice(&[0x48, 0xd3, 0xe8]),
                ScalarBinOp::Eq => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
                ScalarBinOp::Ne => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
                ScalarBinOp::Ult => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
                ScalarBinOp::Ule => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
                ScalarBinOp::Slt => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
                ScalarBinOp::Sle => out.extend_from_slice(&[
                    0x48, 0x39, 0xc8, 0x0f, 0x9e, 0xc0, 0x48, 0x0f, 0xb6, 0xc0,
                ]),
            }
            emit_store_rax(out, *dst)?;
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            emit_load_rdi(out, *base)?;
            emit_load_rcx(out, *idx)?;
            match width {
                LoadWidth::U8 => out.extend_from_slice(&[0x48, 0x0f, 0xb6, 0x04, 0x0f]),
                LoadWidth::U16 => out.extend_from_slice(&[0x48, 0x0f, 0xb7, 0x04, 0x0f]),
                LoadWidth::U32 => out.extend_from_slice(&[0x8b, 0x04, 0x0f]),
                LoadWidth::U64 => out.extend_from_slice(&[0x48, 0x8b, 0x04, 0x0f]),
            }
            emit_store_rax(out, *dst)?;
        }
        ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let entry = link_table.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_CALL_UNKNOWN_HASH",
                    format!("callee index {callee_idx} missing from link table"),
                )
            })?;
            if entry.raw_text_blake3 != *callee_hash {
                return Err(CallError::new(
                    "E_CALL_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != link entry hash `{}`",
                        entry.raw_text_blake3
                    ),
                ));
            }
            if args.len() != entry.arity || args.len() > 4 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!(
                        "call to `{}` passes {} args, contract expects {}",
                        entry.canonical_name,
                        args.len(),
                        entry.arity
                    ),
                ));
            }
            for (i, &arg_slot) in args.iter().enumerate() {
                match i {
                    0 => emit_load_rdi(out, arg_slot)?,
                    1 => emit_load_rsi(out, arg_slot)?,
                    2 => emit_load_rdx(out, arg_slot)?,
                    3 => emit_load_rcx(out, arg_slot)?,
                    _ => unreachable!(),
                }
            }
            let call_site_pc = out.len();
            let rel = (entry.target_offset as i64) - (call_site_pc as i64 + 5);
            let disp32 = i32::try_from(rel).map_err(|_| {
                CallError::new(
                    "E_CALL_REL32_RANGE",
                    format!("call rel32 displacement {rel} out of i32 range"),
                )
            })?;
            out.push(0xe8);
            out.extend_from_slice(&disp32.to_le_bytes());
            emit_store_rax(out, *dst)?;
            call_sites.push(CallSitePatch {
                call_site_pc,
                callee_idx: *callee_idx,
                callee_hash: callee_hash.clone(),
                target_offset: entry.target_offset,
                disp32,
            });
        }
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let then_len = stmt_encoded_len(then_body);
            let else_len = stmt_encoded_len(else_body);
            let je_disp = i32::try_from(then_len + 5).map_err(|_| {
                CallError::new("E_CALL_EMIT", "ifNz then-branch exceeds i32 rel32")
            })?;
            let jmp_disp = i32::try_from(else_len).map_err(|_| {
                CallError::new("E_CALL_EMIT", "ifNz else-branch exceeds i32 rel32")
            })?;
            emit_load_rax(out, *cond)?;
            out.extend_from_slice(&[0x48, 0x85, 0xc0]); // test rax, rax
            out.extend_from_slice(&[0x0f, 0x84]); // je elseStart
            out.extend_from_slice(&je_disp.to_le_bytes());
            emit_stmt(then_body, link_table, out, call_sites)?;
            out.push(0xe9); // jmp afterElse
            out.extend_from_slice(&jmp_disp.to_le_bytes());
            emit_stmt(else_body, link_table, out, call_sites)?;
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if iter_slot == count_slot {
                return Err(CallError::new(
                    "E_CALL_EMIT",
                    format!("forLoop iterSlot ({iter_slot}) must not equal countSlot"),
                ));
            }
            let body_len = stmt_encoded_len(body);
            let exit_disp = i32::try_from(body_len + 24).map_err(|_| {
                CallError::new("E_CALL_EMIT", "forLoop body exceeds i32 rel32")
            })?;
            let back_disp = -i32::try_from(body_len + 49).map_err(|_| {
                CallError::new("E_CALL_EMIT", "forLoop back-edge exceeds i32 rel32")
            })?;
            out.extend_from_slice(&[0x31, 0xc0]); // xor eax, eax
            emit_store_rax(out, *iter_slot)?;
            // loopStart:
            emit_load_rax(out, *iter_slot)?;
            emit_load_rcx(out, *count_slot)?;
            out.extend_from_slice(&[0x48, 0x39, 0xc8]); // cmp rax, rcx
            out.extend_from_slice(&[0x0f, 0x83]); // jae loopExit
            out.extend_from_slice(&exit_disp.to_le_bytes());
            emit_stmt(body, link_table, out, call_sites)?;
            emit_load_rax(out, *iter_slot)?;
            out.extend_from_slice(&[0x48, 0xff, 0xc0]); // inc rax
            emit_store_rax(out, *iter_slot)?;
            out.push(0xe9); // jmp loopStart
            out.extend_from_slice(&back_disp.to_le_bytes());
        }
        ScalarCallStmt::Pair(a, b) => {
            emit_stmt(a, link_table, out, call_sites)?;
            emit_stmt(b, link_table, out, call_sites)?;
        }
    }
    debug_assert_eq!(out.len() - start_len, stmt_encoded_len(stmt));
    Ok(())
}

/// Compute exact static stack bound in bytes (`8 + frameBytes + maxCalleeCallStack`,
/// where each callee call consumes `8 + callee.static_stack_bytes` bytes of stack).
pub fn compute_static_stack_bound(prog: &ScalarCallProg, link_table: &[LinkTableEntry]) -> usize {
    let max_callee_call_stack = link_table
        .iter()
        .map(|e| 8 + e.static_stack_bytes)
        .max()
        .unwrap_or(0);
    8 + prog.frame_bytes + max_callee_call_stack
}

/// Compile a parsed, hash-resolved `ParsedScalarCallFn` into:
/// 1. Exact x86_64 PIC `caller_bytes` matching `X86_64CallLinkSem.validateScalarCallProg`
/// 2. Contiguous linked `.text` image `[caller | 0xCC align16 | callee0 | 0xCC align16 | ...]`
/// 3. Standalone `-nostdlib` ELF64 `.so` exposing caller + all linked callees
/// 4. Consumer-owned Lean verification stub with ZERO bespoke per-function tactics!
pub fn compile_and_link_scalar_call(
    parsed: &ParsedScalarCallFn,
) -> Result<CompiledLinkedArtifact, CallError> {
    let prog = &parsed.prog;
    if prog.num_slots < 4 {
        return Err(CallError::new(
            "E_CALL_EMIT",
            format!("num_slots ({}) must be >= 4", prog.num_slots),
        ));
    }
    if !prog.frame_bytes.is_multiple_of(16)
        || prog.frame_bytes < prog.num_slots * 8
        || prog.frame_bytes >= (1usize << 31)
    {
        return Err(CallError::new(
            "E_CALL_EMIT",
            format!(
                "invalid frame_bytes {} for {} slots",
                prog.frame_bytes, prog.num_slots
            ),
        ));
    }
    if prog.ret_slot >= prog.num_slots {
        return Err(CallError::new(
            "E_CALL_EMIT",
            format!(
                "ret_slot {} out of bounds for {} slots",
                prog.ret_slot, prog.num_slots
            ),
        ));
    }

    // Pass 1: Verify every callee's BLAKE3 integrity and assign exact 16-byte-aligned target offsets.
    let caller_len = PROLOGUE_LEN + stmt_encoded_len(&prog.body) + EPILOGUE_LEN;
    let mut cursor = align_up_16(caller_len);
    let mut link_table = Vec::with_capacity(parsed.callees.len());
    for c in &parsed.callees {
        verify_resolved_callee_integrity(c)?;
        link_table.push(LinkTableEntry {
            callee_idx: c.callee_idx,
            canonical_name: c.canonical_name.clone(),
            kind: c.kind,
            lean_contract_ident: c.lean_contract_ident.clone(),
            ssa_blake3: c.ssa_blake3.clone(),
            raw_text_blake3: c.raw_text_blake3.clone(),
            text_blake3: c.text_blake3.clone(),
            arity: c.arity,
            static_stack_bytes: c.static_stack_bytes,
            target_offset: cursor,
            byte_len: c.text_bytes.len(),
        });
        cursor = align_up_16(cursor + c.text_bytes.len());
    }

    // Pass 2: Emit exact caller bytes (Prologue + Body + Epilogue) with patched `call rel32`.
    let mut caller_bytes = Vec::with_capacity(caller_len);
    let frame_u32 = u32::try_from(prog.frame_bytes)
        .map_err(|_| CallError::new("E_CALL_EMIT", "frame_bytes exceeds u32"))?;
    // Prologue (40B)
    caller_bytes.push(0x53); // push rbx
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xec]); // sub rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    emit_store_rdi(&mut caller_bytes, 0)?;
    emit_store_rsi(&mut caller_bytes, 1)?;
    emit_store_rdx(&mut caller_bytes, 2)?;
    emit_store_rcx(&mut caller_bytes, 3)?;
    debug_assert_eq!(caller_bytes.len(), PROLOGUE_LEN);

    let mut call_sites = Vec::new();
    emit_stmt(&prog.body, &link_table, &mut caller_bytes, &mut call_sites)?;

    // Epilogue (17B)
    emit_load_rax(&mut caller_bytes, prog.ret_slot)?;
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xc4]); // add rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    caller_bytes.push(0x5b); // pop rbx
    caller_bytes.push(0xc3); // ret
    debug_assert_eq!(caller_bytes.len(), caller_len);

    // Assemble contiguous linked `.text` image (`0xCC` INT3 trap padding between functions).
    let mut linked_text_bytes = Vec::with_capacity(cursor);
    linked_text_bytes.extend_from_slice(&caller_bytes);
    for (entry, callee) in link_table.iter().zip(parsed.callees.iter()) {
        debug_assert!(entry.target_offset >= linked_text_bytes.len());
        linked_text_bytes.resize(entry.target_offset, 0xCC);
        linked_text_bytes.extend_from_slice(&callee.text_bytes);
    }

    // Self-verify the assembled linked image fail-closed before packaging!
    verify_linked_image(
        &caller_bytes,
        &linked_text_bytes,
        &link_table,
        &call_sites,
    )?;

    let extra_syms: Vec<ExportedTextSymbol> = link_table
        .iter()
        .map(|e| ExportedTextSymbol {
            name: e.canonical_name.clone(),
            offset_in_text: e.target_offset,
            size: e.byte_len,
        })
        .collect();
    let elf_bytes = package_linked_pic_elf64_so(&parsed.fn_name, &linked_text_bytes, &extra_syms)?;

    let lean_stub = emit_lean_verification_stub(&parsed.fn_name, prog, &link_table, &caller_bytes);
    let static_stack_bound_bytes = compute_static_stack_bound(prog, &link_table);
    let caller_blake3 = hash_pcc_text_bytes(&caller_bytes);
    let linked_text_blake3 = hash_pcc_text_bytes(&linked_text_bytes);

    Ok(CompiledLinkedArtifact {
        fn_name: parsed.fn_name.clone(),
        canonical_ssa_blake3: parsed.canonical_ssa_blake3.clone(),
        num_slots: prog.num_slots,
        frame_bytes: prog.frame_bytes,
        static_stack_bound_bytes,
        caller_len: caller_bytes.len(),
        linked_text_len: linked_text_bytes.len(),
        caller_blake3,
        linked_text_blake3,
        caller_bytes_hex: bytes_to_hex(&caller_bytes),
        linked_text_hex: bytes_to_hex(&linked_text_bytes),
        stmt_count: prog.body.stmt_count(),
        call_site_count: call_sites.len(),
        link_table,
        call_sites,
        caller_bytes,
        linked_text_bytes,
        elf_bytes,
        lean_stub,
    })
}

fn verify_resolved_callee_integrity(c: &ResolvedCallee) -> Result<(), CallError> {
    let actual_raw = blake3::hash(&c.text_bytes).to_hex().to_string();
    if actual_raw != c.raw_text_blake3 {
        return Err(CallError::new(
            "E_CALL_CALLEE_HASH_MISMATCH",
            format!(
                "callee `{}` raw BLAKE3 mismatch: expected {}, got {}",
                c.canonical_name, c.raw_text_blake3, actual_raw
            ),
        ));
    }
    let actual_dom = hash_pcc_text_bytes(&c.text_bytes);
    if actual_dom != c.text_blake3 {
        return Err(CallError::new(
            "E_CALL_CALLEE_HASH_MISMATCH",
            format!(
                "callee `{}` domain BLAKE3 mismatch: expected {}, got {}",
                c.canonical_name, c.text_blake3, actual_dom
            ),
        ));
    }
    Ok(())
}

/// Fail-closed linked image checker: verifies every `call rel32` target in `caller_bytes`
/// points to the exact linked callee offset AND every callee slice in `linked_text_bytes`
/// matches its cryptographic BLAKE3 hash!
pub fn verify_linked_image(
    caller_bytes: &[u8],
    linked_text_bytes: &[u8],
    link_table: &[LinkTableEntry],
    call_sites: &[CallSitePatch],
) -> Result<(), CallError> {
    if linked_text_bytes.len() < caller_bytes.len()
        || &linked_text_bytes[..caller_bytes.len()] != caller_bytes
    {
        return Err(CallError::new(
            "E_CALL_LINK_TAMPERED",
            "linked image prefix does not match caller_bytes",
        ));
    }

    // Verify every callee slice inside `linked_text_bytes` has exact BLAKE3 integrity.
    for entry in link_table {
        let end = entry.target_offset.checked_add(entry.byte_len).ok_or_else(|| {
            CallError::new("E_CALL_LINK_TAMPERED", "callee slice offset overflow")
        })?;
        let slice = linked_text_bytes.get(entry.target_offset..end).ok_or_else(|| {
            CallError::new(
                "E_CALL_LINK_TAMPERED",
                format!(
                    "callee `{}` slice [{}, {}) out of bounds ({})",
                    entry.canonical_name,
                    entry.target_offset,
                    end,
                    linked_text_bytes.len()
                ),
            )
        })?;
        let actual_raw = blake3::hash(slice).to_hex().to_string();
        if actual_raw != entry.raw_text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_TEXT_TAMPERED",
                format!(
                    "linked callee `{}` at 0x{:x} tampered: expected raw BLAKE3 {}, got {}",
                    entry.canonical_name, entry.target_offset, entry.raw_text_blake3, actual_raw
                ),
            ));
        }
        let actual_dom = hash_pcc_text_bytes(slice);
        if actual_dom != entry.text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_TEXT_TAMPERED",
                format!(
                    "linked callee `{}` domain BLAKE3 mismatch: expected {}, got {}",
                    entry.canonical_name, entry.text_blake3, actual_dom
                ),
            ));
        }
    }

    // Verify every recorded `call rel32` instruction resolves to the exact linked callee offset & hash.
    for patch in call_sites {
        let entry = link_table.get(patch.callee_idx).ok_or_else(|| {
            CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!("call site references unknown callee_idx {}", patch.callee_idx),
            )
        })?;
        if entry.raw_text_blake3 != patch.callee_hash {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "call site at 0x{:x} hash `{}` != link table hash `{}`",
                    patch.call_site_pc, patch.callee_hash, entry.raw_text_blake3
                ),
            ));
        }
        let insn = linked_text_bytes
            .get(patch.call_site_pc..patch.call_site_pc + 5)
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_REL32_MISMATCH",
                    format!("call site 0x{:x} truncated", patch.call_site_pc),
                )
            })?;
        if insn[0] != 0xe8 {
            return Err(CallError::new(
                "E_CALL_REL32_MISMATCH",
                format!(
                    "expected opcode 0xE8 at call site 0x{:x}, got 0x{:02x}",
                    patch.call_site_pc, insn[0]
                ),
            ));
        }
        let actual_disp = i32::from_le_bytes([insn[1], insn[2], insn[3], insn[4]]);
        let actual_target = (patch.call_site_pc as i64) + 5 + i64::from(actual_disp);
        if actual_target != entry.target_offset as i64 {
            return Err(CallError::new(
                "E_CALL_REL32_MISMATCH",
                format!(
                    "tampered call rel32 at 0x{:x}: resolves to 0x{:x}, expected 0x{:x} (`{}`)",
                    patch.call_site_pc, actual_target, entry.target_offset, entry.canonical_name
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// Consumer-Owned Lean 4.35 Verification Stub Emitter (ZERO Per-Function Tactics!)
// ============================================================================

/// Emit a standalone Lean 4.35 verification module importing `X86_64CallLinkSem` that
/// certifies the compiled caller bytes solely via `validateScalarCallProg_sound _ _ _ rfl`
/// (ZERO hand-written per-function Lean tactics, `<= 64B` chunked byte lists for `O(N)`
/// `nanoda_bin` 8 MB stack checking!).
pub fn emit_lean_verification_stub(
    fn_name: &str,
    prog: &ScalarCallProg,
    link_table: &[LinkTableEntry],
    caller_bytes: &[u8],
) -> String {
    let mut out = String::with_capacity(caller_bytes.len() * 6 + 1024);
    out.push_str("import X86_64CallLinkSem\n\n");
    out.push_str("/-!\n");
    out.push_str(&format!(
        "  Auto-generated consumer-owned NSSA-1 PCC verification stub for `{fn_name}`.\n"
    ));
    out.push_str("  ZERO bespoke per-function Lean tactics: discharged in ONE line via\n");
    out.push_str("  `X86_64CallLinkSem.validateScalarCallProg_sound`!\n");
    out.push_str("-/\n\n");
    out.push_str("open X86_64CallLinkSem\n\n");

    // Emit `def <fn_name>Prog : ScalarCallProg`
    out.push_str(&format!("def {fn_name}Prog : ScalarCallProg :=\n"));
    out.push_str(&format!("  {{ numSlots := {},\n", prog.num_slots));
    out.push_str(&format!("    frameBytes := {},\n", prog.frame_bytes));
    out.push_str(&format!("    retSlot := {},\n", prog.ret_slot));
    out.push_str("    body := ");
    fmt_lean_stmt(&prog.body, &mut out, 6);
    out.push_str(" }\n\n");

    // Emit `def <fn_name>Links : List LinkEntry`
    out.push_str(&format!("def {fn_name}Links : List LinkEntry := [\n"));
    for (idx, entry) in link_table.iter().enumerate() {
        let comma = if idx + 1 < link_table.len() { "," } else { "" };
        out.push_str(&format!(
            "  {{ targetOff := {}, contract := {} (fnHash := \"{}\") }}{}\n",
            entry.target_offset, entry.lean_contract_ident, entry.raw_text_blake3, comma
        ));
    }
    out.push_str("]\n\n");

    // Emit `def <fn_name>CodeChunks : List (List UInt8)` (`<= 64B` chunks for strict 8 MB stack!)
    out.push_str(&format!(
        "def {fn_name}CodeChunks : List (List UInt8) := [\n"
    ));
    let chunks: Vec<&[u8]> = caller_bytes.chunks(LEAN_CODE_CHUNK_BYTES).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02x}"));
        }
        let comma = if ci + 1 < chunks.len() { "," } else { "" };
        out.push_str(&format!("]{comma}\n"));
    }
    out.push_str("]\n\n");

    // Emit ONE-LINE generic refinement + static stack-bound theorems (ZERO bespoke per-function Lean!)
    let static_stack = compute_static_stack_bound(prog, link_table);
    out.push_str(&format!(
        "theorem {fn_name}_validated :\n  validateScalarCallProg {fn_name}Prog {fn_name}Links {fn_name}CodeChunks = true := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {fn_name}_refines_abstract :\n  CallerRefinesAbstract {fn_name}Prog {fn_name}Links {fn_name}CodeChunks.flatten :=\n  validateScalarCallProg_sound {fn_name}Prog {fn_name}Links {fn_name}CodeChunks {fn_name}_validated\n\n"
    ));
    out.push_str(&format!(
        "theorem {fn_name}_static_stack_bound :\n  staticStackBound {fn_name}Prog {fn_name}Links = {static_stack} := rfl\n\n"
    ));
    out.push_str(&format!("#print axioms {fn_name}_refines_abstract\n"));
    out.push_str(&format!("#print axioms {fn_name}_static_stack_bound\n"));
    out
}

fn fmt_lean_stmt(stmt: &ScalarCallStmt, out: &mut String, indent: usize) {
    match stmt {
        ScalarCallStmt::Nop => out.push_str(".nop"),
        ScalarCallStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        ScalarCallStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(".load {} {dst} {base} {idx}", width.lean_ctor()));
        }
        ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_stmt(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_stmt(body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".pair\n{pad}("));
            fmt_lean_stmt(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}
