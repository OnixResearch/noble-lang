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

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{
    CallError, LinkedCallWitness, LinkedCalleeWitness, LoadWidth, ParsedScalarCallFn,
    ResolvedCallee, ScalarBinOp, ScalarCallProg, ScalarCallStmt, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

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

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

fn align_up_usize(val: usize, align: usize) -> usize {
    debug_assert!(align.is_power_of_two());
    (val + align - 1) & !(align - 1)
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
// Exact x86_64 Instruction Encoders (System V AMD64 PIC)
// ============================================================================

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

fn emit_stmt(
    stmt: &ScalarCallStmt,
    callees: &[LinkedCalleeWitness],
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
            if expected_hash != callee_hash {
                return Err(CallError::new(
                    "E_CALL_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != link entry hash `{expected_hash}`"
                    ),
                ));
            }
            if args.len() != entry.arity || args.len() > 4 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!(
                        "call to `{}` passes {} args, contract expects {}",
                        entry.name,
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
            let je_disp = i32::try_from(then_len + 5)
                .map_err(|_| CallError::new("E_CALL_EMIT", "ifNz then-branch exceeds i32 rel32"))?;
            let jmp_disp = i32::try_from(else_len)
                .map_err(|_| CallError::new("E_CALL_EMIT", "ifNz else-branch exceeds i32 rel32"))?;
            emit_load_rax(out, *cond)?;
            out.extend_from_slice(&[0x48, 0x85, 0xc0]); // test rax, rax
            out.extend_from_slice(&[0x0f, 0x84]); // je elseStart
            out.extend_from_slice(&je_disp.to_le_bytes());
            emit_stmt(then_body, callees, out, call_sites)?;
            out.push(0xe9); // jmp afterElse
            out.extend_from_slice(&jmp_disp.to_le_bytes());
            emit_stmt(else_body, callees, out, call_sites)?;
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
            let exit_disp = i32::try_from(body_len + 24)
                .map_err(|_| CallError::new("E_CALL_EMIT", "forLoop body exceeds i32 rel32"))?;
            let back_disp = -i32::try_from(body_len + 49).map_err(|_| {
                CallError::new("E_CALL_EMIT", "forLoop back-edge exceeds i32 rel32")
            })?;
            out.extend_from_slice(&[0x31, 0xc0]); // xor eax, eax
            emit_store_rax(out, *iter_slot)?;
            emit_load_rax(out, *iter_slot)?;
            emit_load_rcx(out, *count_slot)?;
            out.extend_from_slice(&[0x48, 0x39, 0xc8]); // cmp rax, rcx
            out.extend_from_slice(&[0x0f, 0x83]); // jae loopExit
            out.extend_from_slice(&exit_disp.to_le_bytes());
            emit_stmt(body, callees, out, call_sites)?;
            emit_load_rax(out, *iter_slot)?;
            out.extend_from_slice(&[0x48, 0xff, 0xc0]); // inc rax
            emit_store_rax(out, *iter_slot)?;
            out.push(0xe9); // jmp loopStart
            out.extend_from_slice(&back_disp.to_le_bytes());
        }
        ScalarCallStmt::Pair(a, b) => {
            emit_stmt(a, callees, out, call_sites)?;
            emit_stmt(b, callees, out, call_sites)?;
        }
    }
    debug_assert_eq!(out.len() - start_len, stmt_encoded_len(stmt));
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

/// Compile and link a parsed `ParsedScalarCallFn` into:
/// 1. Contiguous linked PIC x86_64 `.text` image `[caller | 0xCC align16 | callee0 | 0xCC align16 | ...]`
/// 2. Hardened `-nostdlib` ELF64 `.so` exposing the entry symbol + linked callees
/// 3. Strictly data-only `LinkedCallWitness` (`noble-linked-call-witness/v1`, ZERO Lean source!)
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

    // Pass 2: Emit caller bytes (Prologue + Body + Epilogue) with patched `call rel32`.
    let mut caller_bytes = Vec::with_capacity(caller_len);
    let frame_u32 = u32::try_from(prog.frame_bytes)
        .map_err(|_| CallError::new("E_CALL_EMIT", "frame_bytes exceeds u32"))?;
    caller_bytes.push(0x53); // push rbx
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xec]); // sub rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    emit_store_rdi(&mut caller_bytes, 0)?;
    emit_store_rsi(&mut caller_bytes, 1)?;
    emit_store_rdx(&mut caller_bytes, 2)?;
    emit_store_rcx(&mut caller_bytes, 3)?;
    debug_assert_eq!(caller_bytes.len(), PROLOGUE_LEN);

    let mut call_sites = Vec::new();
    emit_stmt(&prog.body, &witness_callees, &mut caller_bytes, &mut call_sites)?;

    emit_load_rax(&mut caller_bytes, prog.ret_slot)?;
    caller_bytes.extend_from_slice(&[0x48, 0x81, 0xc4]); // add rsp, frame_bytes
    caller_bytes.extend_from_slice(&frame_u32.to_le_bytes());
    caller_bytes.push(0x5b); // pop rbx
    caller_bytes.push(0xc3); // ret
    debug_assert_eq!(caller_bytes.len(), caller_len);

    // Assemble contiguous linked `.text` image (`0xCC` INT3 trap padding between functions).
    let mut linked_text_bytes = Vec::with_capacity(cursor);
    linked_text_bytes.extend_from_slice(&caller_bytes);
    for (entry, callee) in witness_callees.iter().zip(parsed.callees.iter()) {
        debug_assert!(entry.target_offset >= linked_text_bytes.len());
        linked_text_bytes.resize(entry.target_offset, 0xCC);
        linked_text_bytes.extend_from_slice(&callee.text_bytes);
    }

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
    if name.is_empty() || name.len() > 128 {
        return Err(CallError::new(
            "E_CALL_ELF_SYMBOL",
            format!("invalid ELF symbol name length for `{name}`"),
        ));
    }
    let bytes = name.as_bytes();
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return Err(CallError::new(
            "E_CALL_ELF_SYMBOL",
            format!("ELF symbol `{name}` must start with ASCII letter or `_`"),
        ));
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(CallError::new(
            "E_CALL_ELF_SYMBOL",
            format!("ELF symbol `{name}` contains invalid characters"),
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn push_phdr(
    buf: &mut Vec<u8>,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    buf.extend_from_slice(&p_type.to_le_bytes());
    buf.extend_from_slice(&p_flags.to_le_bytes());
    buf.extend_from_slice(&p_offset.to_le_bytes());
    buf.extend_from_slice(&p_vaddr.to_le_bytes());
    buf.extend_from_slice(&p_vaddr.to_le_bytes()); // p_paddr
    buf.extend_from_slice(&p_filesz.to_le_bytes());
    buf.extend_from_slice(&p_memsz.to_le_bytes());
    buf.extend_from_slice(&p_align.to_le_bytes());
}

#[allow(clippy::too_many_arguments)]
fn push_shdr(
    buf: &mut Vec<u8>,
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
) {
    buf.extend_from_slice(&sh_name.to_le_bytes());
    buf.extend_from_slice(&sh_type.to_le_bytes());
    buf.extend_from_slice(&sh_flags.to_le_bytes());
    buf.extend_from_slice(&sh_addr.to_le_bytes());
    buf.extend_from_slice(&sh_offset.to_le_bytes());
    buf.extend_from_slice(&sh_size.to_le_bytes());
    buf.extend_from_slice(&sh_link.to_le_bytes());
    buf.extend_from_slice(&sh_info.to_le_bytes());
    buf.extend_from_slice(&sh_addralign.to_le_bytes());
    buf.extend_from_slice(&sh_entsize.to_le_bytes());
}

/// Package a contiguous linked PIC x86_64 `.text` image into a standalone `-nostdlib`
/// ELF64 `ET_DYN` shared object (W^X segments, zero relocations, zero `DT_NEEDED`).
pub fn package_linked_pic_elf64_so(
    primary_fn_name: &str,
    text_bytes: &[u8],
    extra_symbols: &[ExportedTextSymbol],
) -> Result<Vec<u8>, CallError> {
    validate_symbol_name(primary_fn_name)?;
    if text_bytes.is_empty() || text_bytes.len() > 262_144 {
        return Err(CallError::new(
            "E_CALL_ELF_SIZE",
            format!(
                "invalid linked PIC .text size {} (expected 1..=262144)",
                text_bytes.len()
            ),
        ));
    }

    let mut symbols = Vec::with_capacity(1 + extra_symbols.len());
    symbols.push(ExportedTextSymbol {
        name: primary_fn_name.to_string(),
        offset_in_text: 0,
        size: text_bytes.len(),
    });
    for sym in extra_symbols {
        validate_symbol_name(&sym.name)?;
        if sym
            .offset_in_text
            .checked_add(sym.size)
            .is_none_or(|end| end > text_bytes.len())
        {
            return Err(CallError::new(
                "E_CALL_ELF_SYMBOL",
                format!(
                    "symbol `{}` [{}, +{}) exceeds .text length {}",
                    sym.name,
                    sym.offset_in_text,
                    sym.size,
                    text_bytes.len()
                ),
            ));
        }
        if !symbols.iter().any(|s| s.name == sym.name) {
            symbols.push(sym.clone());
        }
    }

    const ELF64_EHDR_SIZE: usize = 64;
    const ELF64_PHDR_SIZE: usize = 56;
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
    let sh_dynsym_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynsym\0");
    let sh_dynstr_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynstr\0");
    let sh_text_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".text\0");
    let sh_dynamic_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynamic\0");
    let sh_symtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".symtab\0");
    let sh_strtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".strtab\0");
    let sh_shstrtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");
    let sh_hash_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".hash\0");

    let text_vaddr: u64 = 0x1000;
    let mut dynstr = vec![0u8];
    let mut sym_entries = vec![0u8; 24]; // STN_UNDEF
    for sym in &symbols {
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
    let nchain = u32::try_from(sym_entries.len() / 24).map_err(|_| {
        CallError::new("E_CALL_ELF_LAYOUT", "dynamic symbol count overflows u32")
    })?;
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
        return Err(CallError::new(
            "E_CALL_ELF_LAYOUT",
            "read-only ELF metadata exceeded 0x1000 page boundary",
        ));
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

    let shnum: u16 = 9;
    let shstrndx: u16 = 7;
    push_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_shdr(
        &mut elf,
        sh_dynsym_name,
        SHT_DYNSYM,
        SHF_ALLOC,
        dynsym_off as u64,
        dynsym_off as u64,
        sym_entries.len() as u64,
        2,
        1,
        8,
        24,
    );
    push_shdr(
        &mut elf,
        sh_dynstr_name,
        SHT_STRTAB,
        SHF_ALLOC,
        dynstr_off as u64,
        dynstr_off as u64,
        dynstr.len() as u64,
        0,
        0,
        1,
        0,
    );
    push_shdr(
        &mut elf,
        sh_text_name,
        SHT_PROGBITS,
        SHF_ALLOC | SHF_EXECINSTR,
        text_vaddr,
        text_off as u64,
        text_bytes.len() as u64,
        0,
        0,
        16,
        0,
    );
    push_shdr(
        &mut elf,
        sh_dynamic_name,
        SHT_DYNAMIC,
        SHF_WRITE | SHF_ALLOC,
        dynamic_off as u64,
        dynamic_off as u64,
        dyn_bytes.len() as u64,
        2,
        0,
        8,
        16,
    );
    push_shdr(
        &mut elf,
        sh_symtab_name,
        SHT_SYMTAB,
        0,
        0,
        symtab_off as u64,
        sym_entries.len() as u64,
        6,
        1,
        8,
        24,
    );
    push_shdr(
        &mut elf,
        sh_strtab_name,
        SHT_STRTAB,
        0,
        0,
        strtab_off as u64,
        dynstr.len() as u64,
        0,
        0,
        1,
        0,
    );
    push_shdr(
        &mut elf,
        sh_shstrtab_name,
        SHT_STRTAB,
        0,
        0,
        shstrtab_off as u64,
        shstrtab.len() as u64,
        0,
        0,
        1,
        0,
    );
    push_shdr(
        &mut elf,
        sh_hash_name,
        SHT_HASH,
        SHF_ALLOC,
        hash_off as u64,
        hash_off as u64,
        hash_bytes.len() as u64,
        1,
        0,
        4,
        4,
    );

    let mut ph_buf = Vec::with_capacity((phnum as usize) * ELF64_PHDR_SIZE);
    push_phdr(&mut ph_buf, PT_LOAD, PF_R, 0, 0, ro_filesz, ro_filesz, 0x1000);
    push_phdr(
        &mut ph_buf,
        PT_LOAD,
        PF_R | PF_X,
        text_off as u64,
        text_vaddr,
        text_bytes.len() as u64,
        text_bytes.len() as u64,
        0x1000,
    );
    push_phdr(
        &mut ph_buf,
        PT_LOAD,
        PF_R | PF_W,
        dynamic_off as u64,
        dynamic_off as u64,
        rw_filesz,
        rw_filesz,
        0x1000,
    );
    push_phdr(
        &mut ph_buf,
        PT_DYNAMIC,
        PF_R | PF_W,
        dynamic_off as u64,
        dynamic_off as u64,
        rw_filesz,
        rw_filesz,
        8,
    );
    push_phdr(&mut ph_buf, PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0x10);
    elf[ELF64_EHDR_SIZE..ELF64_EHDR_SIZE + ph_buf.len()].copy_from_slice(&ph_buf);

    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&phoff.to_le_bytes());
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&phnum.to_le_bytes());
    elf[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf[60..62].copy_from_slice(&shnum.to_le_bytes());
    elf[62..64].copy_from_slice(&shstrndx.to_le_bytes());

    Ok(elf)
}

/// Format lowercase hex for diagnostic receipts (never authoritative for PCC!).
pub fn linked_text_hex_diagnostic(art: &CompiledLinkedArtifact) -> String {
    bytes_to_hex(&art.linked_text_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::{parse_nssa_call_fn, CalleeRegistry};

    #[test]
    fn noble_lower_nssa_call_emit_contains_zero_lean_stub_emission() {
        let full_src = include_str!("nssa_call_emit.rs");
        let prod_src = full_src.split("#[cfg(test)]").next().unwrap_or(full_src);
        // Verify untrusted `noble-lower` NEVER emits Lean verification stubs or theorem statements!
        assert!(
            !prod_src.contains("import X86_64CallLinkSem"),
            "TCB VIOLATION: noble-lower must NEVER emit Lean stubs!"
        );
        assert!(
            !prod_src.contains("validateLinkedBinary_sound"),
            "TCB VIOLATION: noble-lower must NEVER emit Lean theorem statements!"
        );
        assert!(
            !prod_src.contains("validateScalarCallProg_sound"),
            "TCB VIOLATION: noble-lower must NEVER emit Lean theorem statements!"
        );
    }

    #[test]
    fn compile_and_link_produces_valid_elf_and_data_only_witness() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn smoke_caller(buf.u8 %buf, %n: i64, %seed: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b = buf.load.u8 %buf, 0
  %x = i64.xor %h, %seed
  %y = i64.add %x, %b
  ret %y
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse");
        let art = compile_and_link_scalar_call(&parsed).expect("compile");
        assert_eq!(art.witness.schema, LINKED_CALL_WITNESS_SCHEMA);
        assert_eq!(art.witness.callees.len(), 1);
        assert_eq!(art.witness.callees[0].byte_len, 47);
        assert_eq!(&art.elf_bytes[0..4], b"\x7fELF");
        // Verify witness round-trips strictly as data-only JSON.
        let json = serde_json::to_string(&art.witness).expect("serialize witness");
        let back: LinkedCallWitness = serde_json::from_str(&json).expect("deserialize witness");
        assert_eq!(back, art.witness);
    }

    #[test]
    fn compiled_linked_elf_passes_noble_pcc_loader_view_extraction_and_witness_audit() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        for name in ["kv_lookup_caller", "net_hdr_validate_2kb", "depth2_mid"] {
            let nssa_path = repo_root
                .join("kernels")
                .join("nssa1")
                .join(format!("{name}.nssa"));
            let src = std::fs::read_to_string(&nssa_path).expect("read kernel nssa");
            let parsed = parse_nssa_call_fn(&src, &reg).expect("parse kernel");
            let art = compile_and_link_scalar_call(&parsed).expect("compile kernel");
            let extracted = noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only(
                &art.elf_bytes,
                &parsed.fn_name,
                noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
            )
            .expect("noble-pcc loader-view ELF extraction must succeed");
            assert_eq!(extracted.bytes, art.linked_text_bytes);
            // Also verify multi-symbol SysV DT_HASH loader-equivalent lookup for every exported callee.
            for callee in &art.witness.callees {
                let callee_ext =
                    noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only(
                        &art.elf_bytes,
                        &callee.name,
                        noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
                    )
                    .expect("exported callee symbol must pass loader-view DT_HASH lookup");
                assert_eq!(callee_ext.bytes.len(), callee.byte_len);
                assert_eq!(
                    callee_ext.bytes,
                    art.linked_text_bytes[callee.target_offset..callee.target_offset + callee.byte_len]
                );
            }
            let wjson = serde_json::to_string(&art.witness).unwrap();
            let parsed_w = noble_pcc_legacy::pcc_linked::parse_linked_witness_data_only(&wjson)
                .expect("noble-pcc data-only witness parse must succeed");
            assert_eq!(parsed_w, art.witness);
        }
    }
}
