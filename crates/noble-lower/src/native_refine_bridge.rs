#![forbid(unsafe_code)]
//! Untrusted `locations/v2` -> `NobleNativeRefineExt` Eligibility, Bidirectional LAP
//! Decoder Coverage, Structural Completeness, and Proof-Carrying Rewrite-Opt Bridge.
//!
//! **Strict TCB & Honesty Invariants (`AGENTS.md §3`, Never-Regress #1, #15, #16):**
//! - This module lives strictly outside the TCB (`compiler_trust_role: "untrusted"`,
//!   `execution_admitted: false`).
//! - It NEVER emits Lean proof source, proof tactics, or any admission / verification claim.
//! - Cryptographic verification and execution admission remain exclusively consumer-owned in
//!   `noble-pcc` / `noble-witness-check certify-native-refine` / `noble-verify-core`.
//! - Strictly `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]` attributes, ZERO `..` struct
//!   wildcards in digest/binding/structural validation, and ZERO `Deserialize` on report types.

use std::collections::{BTreeMap, BTreeSet};

use noble_isa_lap::rewrite_opt::{
    optimize_x86_stream, RewriteTraceEntry, RewriteTraceLog, DEFAULT_REWRITE_STEP_BUDGET,
};
use noble_isa_lap::x86_typed::{
    decode_stream_regalloc, decode_stream_superopt, AluOp, Gpr, RegAllocInst, SuperoptTypedInst,
};
use noble_ssa::nssa_store_world_ir::{StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt};
use noble_verify_core::pilot_binding::{HintFragment, LocationHints};
use serde::Serialize;

use crate::store_world_locations::{
    LocationReport, LoopHeadReport, SlotLocation, SlotLocationEntry, LOCATIONS_SCHEMA,
};

/// Schema identifier for untrusted `locations/v2 -> NobleNativeRefineExt` bridge reports.
pub const NATIVE_REFINE_BRIDGE_SCHEMA: &str = "noble-native-refine-bridge/v1";

/// Schema identifier for opt-in untrusted proof-carrying `rewrite_opt` emissions.
pub const REWRITE_OPT_EMISSION_SCHEMA: &str = "noble-rewrite-opt-emission/v1";

/// Fixed trust role recorded on every bridge report (strictly untrusted compiler tooling).
pub const COMPILER_TRUST_ROLE_UNTRUSTED: &str = "untrusted";

/// Exact `NobleNativeRefineExt` instruction-subset classification for one decoded x86-64 opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExtOpcodeClass {
    /// Core `NobleNativeRefine` (`X86_64RegAllocSem.X86Inst` + `X86_64ScalarSuperoptSem.Inst`).
    CoreBase,
    /// Extended `NobleNativeRefineExt` (`bswap16/32/64`, `rol64/rol64_one/rol64_cl/rol32`,
    /// `imulImm32`, `imul32Imm32`, `alu32`, `call_sw`).
    ExtOp(&'static str),
    /// Outside `NobleNativeRefineExt.decodeExtInst` (blocks immediate validator replay).
    Blocking(&'static str),
}

/// Exact location of a blocking instruction outside `NobleNativeRefineExt`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BlockingOpSite {
    pub inst_index: usize,
    pub byte_offset: usize,
    pub opcode_tag: &'static str,
    pub detail: String,
}

/// Structural completeness audit of a `noble-store-world-locations/v2` report against
/// the actual decoded x86-64 machine-code image.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LocationsV2StructuralCheck {
    pub schema_ok: bool,
    pub text_hash_ok: bool,
    pub text_len_ok: bool,
    pub slot_table_complete: bool,
    pub live_slots_mapped: bool,
    pub stack_offsets_valid: bool,
    pub saved_regs_covered: bool,
    pub prologue_consistent: bool,
    pub epilogue_consistent: bool,
    pub loop_offsets_aligned: bool,
    pub epilogue_offset_aligned: bool,
    pub all_passed: bool,
    pub issues: Vec<String>,
}

/// Summary of running the proof-carrying `rewrite_opt` optimizer over a LAP-decoded x86-64 stream.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RewriteOptSummary {
    pub attempted: bool,
    pub ok: bool,
    pub byte_len_before: usize,
    pub byte_len_after: usize,
    pub byte_savings: usize,
    pub inst_count_before: usize,
    pub inst_count_after: usize,
    pub inst_savings: usize,
    pub rules_applied: usize,
    pub error: Option<String>,
}

/// Deterministic untrusted bridge report connecting `locations/v2` + compiled x86-64 machine bytes
/// to `NobleNativeRefineExt` / `noble-witness-check certify-native-refine`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NativeRefineBridgeReport {
    pub schema: &'static str,
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub lowering: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub locations_blake3: String,
    pub text_blake3: String,
    pub text_bytes: usize,
    pub decoded_inst_count: usize,
    pub lap_decode_ok: bool,
    pub lap_roundtrip_ok: bool,
    pub lap_decode_error: Option<String>,
    pub core_base_inst_count: usize,
    pub ext_op_inst_count: usize,
    pub ext_ops_used: Vec<&'static str>,
    pub locations_v2_check: LocationsV2StructuralCheck,
    pub safety_preflight_error: Option<String>,
    pub first_blocking_op: Option<BlockingOpSite>,
    pub blocking_ops: Vec<BlockingOpSite>,
    pub rewrite_opt_byte_savings: usize,
    pub rewrite_opt_inst_savings: usize,
    pub rewrite_opt: RewriteOptSummary,
    pub ext_eligible: bool,
}

/// Compute a deterministic domain-separated BLAKE3 digest over every field of a [`LocationReport`]
/// (zero `..` struct wildcards so any new field forces an explicit digest update).
pub fn compute_locations_v2_blake3(locations: &LocationReport) -> String {
    let LocationReport {
        schema,
        trust_role,
        lowering,
        fn_name,
        ssa_blake3,
        raw_text_blake3,
        text_bytes,
        saved_callee_regs,
        frame_pointer,
        frame_bytes,
        arity,
        num_slots,
        ret_slot,
        epilogue_offset,
        slots,
        loops,
        body,
    } = locations;

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-locations-v2-bridge/v1\0");
    hash_str(&mut hasher, schema);
    hash_str(&mut hasher, trust_role);
    hash_str(&mut hasher, lowering);
    hash_str(&mut hasher, fn_name);
    hash_str(&mut hasher, ssa_blake3);
    hash_str(&mut hasher, raw_text_blake3);
    hasher.update(&(*text_bytes as u64).to_le_bytes());
    hasher.update(&(saved_callee_regs.len() as u64).to_le_bytes());
    for reg in saved_callee_regs {
        hash_str(&mut hasher, reg);
    }
    hasher.update(&[u8::from(*frame_pointer)]);
    hasher.update(&(*frame_bytes as u64).to_le_bytes());
    hasher.update(&(*arity as u64).to_le_bytes());
    hasher.update(&(*num_slots as u64).to_le_bytes());
    hasher.update(&(*ret_slot as u64).to_le_bytes());
    hasher.update(&(*epilogue_offset as u64).to_le_bytes());
    hasher.update(&(slots.len() as u64).to_le_bytes());
    for entry in slots {
        let SlotLocationEntry { slot, location } = entry;
        hasher.update(&(*slot as u64).to_le_bytes());
        match location {
            SlotLocation::Reg { reg } => {
                hasher.update(&[1]);
                hash_str(&mut hasher, reg);
            }
            SlotLocation::Stack { rbp_offset } => {
                hasher.update(&[2]);
                hasher.update(&rbp_offset.to_le_bytes());
            }
            SlotLocation::Const { value } => {
                hasher.update(&[3]);
                hasher.update(&value.to_le_bytes());
            }
            SlotLocation::Folded => {
                hasher.update(&[4]);
            }
            SlotLocation::Dead => {
                hasher.update(&[5]);
            }
        }
    }
    hasher.update(&(loops.len() as u64).to_le_bytes());
    for lp in loops {
        let LoopHeadReport {
            ordinal,
            head_offset,
            exit_offset,
            iter_slot,
            count_slot,
            live_slots,
            exit_live_slots,
            written_slots,
        } = lp;
        hasher.update(&(*ordinal as u64).to_le_bytes());
        hasher.update(&(*head_offset as u64).to_le_bytes());
        hasher.update(&(*exit_offset as u64).to_le_bytes());
        hasher.update(&(*iter_slot as u64).to_le_bytes());
        hasher.update(&(*count_slot as u64).to_le_bytes());
        hash_usize_slice(&mut hasher, live_slots);
        hash_usize_slice(&mut hasher, exit_live_slots);
        hash_usize_slice(&mut hasher, written_slots);
    }
    let body_json = serde_json::to_vec(body).unwrap_or_default();
    hasher.update(&(body_json.len() as u64).to_le_bytes());
    hasher.update(&body_json);
    hasher.finalize().to_hex().to_string()
}

fn hash_str(hasher: &mut blake3::Hasher, s: &str) {
    hasher.update(&(s.len() as u64).to_le_bytes());
    hasher.update(s.as_bytes());
}

fn hash_usize_slice(hasher: &mut blake3::Hasher, items: &[usize]) {
    hasher.update(&(items.len() as u64).to_le_bytes());
    for item in items {
        hasher.update(&(*item as u64).to_le_bytes());
    }
}

/// Exhaustive `NobleNativeRefineExt` instruction-subset classifier for [`RegAllocInst`]
/// (zero wildcard arms; exact parity with `NobleNativeRefineExt.decodeExtInst`).
pub const fn classify_regalloc_inst_ext(inst: &RegAllocInst) -> ExtOpcodeClass {
    match inst {
        // Core `NobleNativeRefine` (`X86_64RegAllocSem.X86Inst` + `X86_64ScalarSuperoptSem.Inst`)
        RegAllocInst::PushReg(_)
        | RegAllocInst::PopReg(_)
        | RegAllocInst::MovRR { .. }
        | RegAllocInst::MovImm64 { .. }
        | RegAllocInst::MovImm32Z { .. }
        | RegAllocInst::MovImm32S { .. }
        | RegAllocInst::XorSelf32 { .. }
        | RegAllocInst::AluRR { .. }
        | RegAllocInst::AluRI8 { .. }
        | RegAllocInst::AluRI32 { .. }
        | RegAllocInst::ImulRR { .. }
        | RegAllocInst::ShiftCl { .. }
        | RegAllocInst::ShiftImm8 { .. }
        | RegAllocInst::ShiftOne { .. }
        | RegAllocInst::CmpRR { .. }
        | RegAllocInst::CmpRI8 { .. }
        | RegAllocInst::CmpRI32 { .. }
        | RegAllocInst::TestSelf(_)
        | RegAllocInst::IncReg(_)
        | RegAllocInst::SetccAl(_)
        | RegAllocInst::MovzxAl { .. }
        | RegAllocInst::LoadSpill { .. }
        | RegAllocInst::StoreSpill { .. }
        | RegAllocInst::LoadSpillNeg128 { .. }
        | RegAllocInst::StoreSpillNeg128 { .. }
        | RegAllocInst::LoadSpill32 { .. }
        | RegAllocInst::StoreSpill32 { .. }
        | RegAllocInst::CmpSpillImm8 { .. }
        | RegAllocInst::CmpSpillImm32 { .. }
        | RegAllocInst::LoadMemIdx { .. }
        | RegAllocInst::StoreMemIdx { .. }
        | RegAllocInst::LoadMemIdxSubForcedRex { .. }
        | RegAllocInst::StoreMemIdxSubForcedRex { .. }
        | RegAllocInst::LoadMemIdxSubCompact { .. }
        | RegAllocInst::StoreMemIdxSubCompact { .. }
        | RegAllocInst::LoadMemDisp { .. }
        | RegAllocInst::StoreMemDisp { .. }
        | RegAllocInst::JccRel32 { .. }
        | RegAllocInst::JmpRel32 { .. }
        | RegAllocInst::JccRel8 { .. }
        | RegAllocInst::JmpRel8 { .. }
        | RegAllocInst::Ret => ExtOpcodeClass::CoreBase,

        // Extended `NobleNativeRefineExt` ops
        RegAllocInst::Bswap16Reg(_) => ExtOpcodeClass::ExtOp("bswap16"),
        RegAllocInst::Bswap32Reg(_) => ExtOpcodeClass::ExtOp("bswap32"),
        RegAllocInst::Bswap64Reg(_) => ExtOpcodeClass::ExtOp("bswap64"),
        RegAllocInst::CallRel32 { .. } => ExtOpcodeClass::ExtOp("call_sw"),

        // Blocking ops absent from `NobleNativeRefineExt.decodeExtInst`
        RegAllocInst::Int3 => ExtOpcodeClass::Blocking("int3_trap_pad"),
    }
}

/// Exhaustive `NobleNativeRefineExt` instruction-subset classifier for [`SuperoptTypedInst`]
/// (zero wildcard arms; exact parity with `NobleNativeRefineExt.decodeExtInst`).
pub const fn classify_superopt_inst_ext(inst: &SuperoptTypedInst) -> ExtOpcodeClass {
    match inst {
        SuperoptTypedInst::Base(base) => classify_regalloc_inst_ext(base),
        SuperoptTypedInst::Mov32ZextRR { .. }
        | SuperoptTypedInst::ImulRRI8 { .. }
        | SuperoptTypedInst::LeaDisp { .. }
        | SuperoptTypedInst::LeaIdxDisp { .. }
        | SuperoptTypedInst::LoadMemIdxDisp { .. }
        | SuperoptTypedInst::StoreMemIdxDisp { .. } => ExtOpcodeClass::CoreBase,

        SuperoptTypedInst::ImulRRI32 { .. } => ExtOpcodeClass::ExtOp("imul_imm32"),
        SuperoptTypedInst::Imul32RRI32 { .. } => ExtOpcodeClass::ExtOp("imul32_imm32"),
        SuperoptTypedInst::Alu32RR { .. } => ExtOpcodeClass::ExtOp("alu32"),
        SuperoptTypedInst::Rol64Imm8 { .. } => ExtOpcodeClass::ExtOp("rol64"),
        SuperoptTypedInst::Rol64One(_) => ExtOpcodeClass::ExtOp("rol64_one"),
        SuperoptTypedInst::Rol64Cl(_) => ExtOpcodeClass::ExtOp("rol64_cl"),
        SuperoptTypedInst::Rol32Imm8 { .. } => ExtOpcodeClass::ExtOp("rol32"),
        SuperoptTypedInst::VmovdquLoad { .. } => ExtOpcodeClass::ExtOp("vmovdqu_load"),
        SuperoptTypedInst::VmovdquStore { .. } => ExtOpcodeClass::ExtOp("vmovdqu_store"),
        SuperoptTypedInst::Vpaddd { .. } => ExtOpcodeClass::ExtOp("vpaddd"),
        SuperoptTypedInst::Vzeroupper => ExtOpcodeClass::ExtOp("vzeroupper"),

        SuperoptTypedInst::Imul32RRI8 { .. } => ExtOpcodeClass::Blocking("imul32_rri8"),
        SuperoptTypedInst::Alu32RI8 { .. } => ExtOpcodeClass::Blocking("alu32_ri8"),
        SuperoptTypedInst::Alu32RI32 { .. } => ExtOpcodeClass::Blocking("alu32_ri32"),
        SuperoptTypedInst::Ror64One(_) => ExtOpcodeClass::Blocking("ror64_one"),
        SuperoptTypedInst::Rol32One(_) => ExtOpcodeClass::Blocking("rol32_one"),
        SuperoptTypedInst::Ror32One(_) => ExtOpcodeClass::Blocking("ror32_one"),
        SuperoptTypedInst::Neg64(_) => ExtOpcodeClass::Blocking("neg64"),
        SuperoptTypedInst::VmovdquLoadIdx { .. } => ExtOpcodeClass::Blocking("vmovdqu_load_idx"),
        SuperoptTypedInst::VmovdquStoreIdx { .. } => ExtOpcodeClass::Blocking("vmovdqu_store_idx"),
        SuperoptTypedInst::Vpxor { .. } => ExtOpcodeClass::Blocking("vpxor"),
    }
}

fn parse_gpr_name(name: &str) -> Option<Gpr> {
    match name {
        "rax" => Some(Gpr::Rax),
        "rcx" => Some(Gpr::Rcx),
        "rdx" => Some(Gpr::Rdx),
        "rbx" => Some(Gpr::Rbx),
        "rsp" => Some(Gpr::Rsp),
        "rbp" => Some(Gpr::Rbp),
        "rsi" => Some(Gpr::Rsi),
        "rdi" => Some(Gpr::Rdi),
        "r8" => Some(Gpr::R8),
        "r9" => Some(Gpr::R9),
        "r10" => Some(Gpr::R10),
        "r11" => Some(Gpr::R11),
        "r12" => Some(Gpr::R12),
        "r13" => Some(Gpr::R13),
        "r14" => Some(Gpr::R14),
        "r15" => Some(Gpr::R15),
        _ => None,
    }
}

fn decode_lap_and_offsets(
    lowering: &str,
    text_bytes: &[u8],
) -> Result<(Vec<(usize, usize, SuperoptTypedInst)>, Option<Vec<RegAllocInst>>, bool), String> {
    if lowering != "superopt" {
        if let Ok(reg_insts) = decode_stream_regalloc(text_bytes) {
            let mut reencoded = Vec::with_capacity(text_bytes.len());
            let mut items = Vec::with_capacity(reg_insts.len());
            let mut pc = 0usize;
            for inst in &reg_insts {
                let before = reencoded.len();
                inst.encode(&mut reencoded)
                    .map_err(|e| format!("LAP regalloc re-encode failed: {e}"))?;
                let len = reencoded.len().saturating_sub(before);
                items.push((pc, len, SuperoptTypedInst::Base(*inst)));
                pc = pc.saturating_add(len);
            }
            let roundtrip_ok = reencoded == text_bytes;
            return Ok((items, Some(reg_insts), roundtrip_ok));
        }
    }

    let sup_insts = decode_stream_superopt(text_bytes)
        .map_err(|e| format!("LAP superopt decode failed: {e}"))?;
    let mut reencoded = Vec::with_capacity(text_bytes.len());
    let mut items = Vec::with_capacity(sup_insts.len());
    let mut reg_only = Vec::with_capacity(sup_insts.len());
    let mut all_reg = true;
    let mut pc = 0usize;
    for inst in &sup_insts {
        let before = reencoded.len();
        inst.encode(&mut reencoded)
            .map_err(|e| format!("LAP superopt re-encode failed: {e}"))?;
        let len = reencoded.len().saturating_sub(before);
        if let SuperoptTypedInst::Base(base) = *inst {
            reg_only.push(base);
        } else {
            all_reg = false;
        }
        items.push((pc, len, *inst));
        pc = pc.saturating_add(len);
    }
    let roundtrip_ok = reencoded == text_bytes;
    let reg_opt = if all_reg { Some(reg_only) } else { None };
    Ok((items, reg_opt, roundtrip_ok))
}

fn check_rsp_imm_delta(inst: &SuperoptTypedInst, expected_op: AluOp, expected_bytes: usize) -> bool {
    let Ok(expected_i32) = i32::try_from(expected_bytes) else {
        return false;
    };
    match inst {
        SuperoptTypedInst::Base(RegAllocInst::AluRI8 { op, dst, imm8 }) => {
            *op == expected_op && *dst == Gpr::Rsp && i32::from(*imm8) == expected_i32
        }
        SuperoptTypedInst::Base(RegAllocInst::AluRI32 { op, dst, imm32 }) => {
            *op == expected_op && *dst == Gpr::Rsp && *imm32 == expected_i32
        }
        _ => false,
    }
}

fn audit_locations_v2(
    locations: &LocationReport,
    text_bytes: &[u8],
    actual_text_blake3: &str,
    decoded: Option<&[(usize, usize, SuperoptTypedInst)]>,
) -> LocationsV2StructuralCheck {
    let mut issues = Vec::new();

    let schema_ok = locations.schema == LOCATIONS_SCHEMA;
    if !schema_ok {
        issues.push(format!(
            "schema `{}` != expected `{LOCATIONS_SCHEMA}`",
            locations.schema
        ));
    }

    let text_hash_ok = locations.raw_text_blake3 == actual_text_blake3;
    if !text_hash_ok {
        issues.push(format!(
            "raw_text_blake3 `{}` != actual `{actual_text_blake3}`",
            locations.raw_text_blake3
        ));
    }

    let text_len_ok = locations.text_bytes == text_bytes.len();
    if !text_len_ok {
        issues.push(format!(
            "text_bytes {} != actual {}",
            locations.text_bytes,
            text_bytes.len()
        ));
    }

    // Slot table completeness: exact 0..num_slots indexing and valid ret_slot.
    let mut slot_table_complete = locations.slots.len() == locations.num_slots
        && locations.num_slots > 0
        && locations.ret_slot < locations.num_slots;
    if !slot_table_complete {
        issues.push(format!(
            "slot table header invalid: slots.len()={}, num_slots={}, ret_slot={}",
            locations.slots.len(),
            locations.num_slots,
            locations.ret_slot
        ));
    }

    let mut stack_offsets_valid = locations.frame_pointer == (locations.frame_bytes > 0)
        && locations.frame_bytes.is_multiple_of(8);
    if !stack_offsets_valid {
        issues.push(format!(
            "frame_pointer={} inconsistent with frame_bytes={}",
            locations.frame_pointer, locations.frame_bytes
        ));
    }

    let saved_set: BTreeSet<String> = locations.saved_callee_regs.iter().cloned().collect();
    let mut saved_regs_covered = saved_set.len() == locations.saved_callee_regs.len();
    if !saved_regs_covered {
        issues.push("duplicate register in saved_callee_regs".to_string());
    }
    for reg_name in &locations.saved_callee_regs {
        match parse_gpr_name(reg_name) {
            Some(gpr) if gpr.is_callee_saved() => {}
            _ => {
                saved_regs_covered = false;
                issues.push(format!(
                    "saved_callee_regs contains non-callee-saved or unknown reg `{reg_name}`"
                ));
            }
        }
    }

    let mut slot_map: BTreeMap<usize, &SlotLocation> = BTreeMap::new();
    for (idx, entry) in locations.slots.iter().enumerate() {
        if entry.slot != idx {
            slot_table_complete = false;
            issues.push(format!("slot entry[{idx}] has out-of-order slot {}", entry.slot));
        }
        slot_map.insert(entry.slot, &entry.location);
        match &entry.location {
            SlotLocation::Reg { reg } => match parse_gpr_name(reg) {
                Some(gpr) => {
                    if gpr.is_callee_saved() && !saved_set.contains(reg) {
                        saved_regs_covered = false;
                        issues.push(format!(
                            "slot {idx} uses callee-saved reg `{reg}` missing from saved_callee_regs"
                        ));
                    }
                }
                None => {
                    slot_table_complete = false;
                    issues.push(format!("slot {idx} has unknown register `{reg}`"));
                }
            },
            SlotLocation::Stack { rbp_offset } => {
                if *rbp_offset < 8
                    || !rbp_offset.is_multiple_of(8)
                    || (*rbp_offset as usize) > locations.frame_bytes
                {
                    stack_offsets_valid = false;
                    issues.push(format!(
                        "slot {idx} has invalid stack rbp_offset={rbp_offset} (frame_bytes={})",
                        locations.frame_bytes
                    ));
                }
            }
            SlotLocation::Const { value: _ } | SlotLocation::Folded | SlotLocation::Dead => {}
        }
    }

    // Live slots check: `ret_slot` and every slot live at loop heads/exits must be mapped to
    // Reg / Stack / Const (never Dead; Folded is rejected at live boundaries).
    let mut live_slots_mapped = true;
    let mut required_live: BTreeSet<usize> = BTreeSet::new();
    required_live.insert(locations.ret_slot);
    for lp in &locations.loops {
        required_live.insert(lp.iter_slot);
        required_live.insert(lp.count_slot);
        required_live.extend(lp.live_slots.iter().copied());
        required_live.extend(lp.exit_live_slots.iter().copied());
    }
    for slot in required_live {
        match slot_map.get(&slot) {
            Some(SlotLocation::Reg { .. })
            | Some(SlotLocation::Stack { .. })
            | Some(SlotLocation::Const { .. }) => {}
            Some(SlotLocation::Folded) => {
                // `iter_slot` / `count_slot` or loop-carried values folded into immediate/condition
                // are only flagged if the slot is `ret_slot` (return value must materialize).
                if slot == locations.ret_slot {
                    live_slots_mapped = false;
                    issues.push(format!(
                        "ret_slot {slot} is marked Folded instead of Reg/Stack/Const"
                    ));
                }
            }
            Some(SlotLocation::Dead) => {
                live_slots_mapped = false;
                issues.push(format!(
                    "live slot {slot} is mapped to Dead in locations/v2"
                ));
            }
            None => {
                live_slots_mapped = false;
                issues.push(format!("live slot {slot} missing from slots table"));
            }
        }
    }

    // Instruction-boundary, prologue, and epilogue consistency checks against decoded stream.
    let mut epilogue_offset_aligned = false;
    let mut loop_offsets_aligned = true;
    let mut prologue_consistent = false;
    let mut epilogue_consistent = false;

    if let Some(items) = decoded {
        let mut boundaries: BTreeSet<usize> = items.iter().map(|(pc, _, _)| *pc).collect();
        boundaries.insert(text_bytes.len());

        epilogue_offset_aligned = locations.epilogue_offset < text_bytes.len()
            && boundaries.contains(&locations.epilogue_offset);
        if !epilogue_offset_aligned {
            issues.push(format!(
                "epilogue_offset {} is out of range or not on an instruction boundary (len={})",
                locations.epilogue_offset,
                text_bytes.len()
            ));
        }

        for lp in &locations.loops {
            let head_ok = lp.head_offset < lp.exit_offset
                && lp.exit_offset <= locations.epilogue_offset
                && boundaries.contains(&lp.head_offset)
                && boundaries.contains(&lp.exit_offset);
            if !head_ok {
                loop_offsets_aligned = false;
                issues.push(format!(
                    "loop ordinal {} offsets [head={}, exit={}] misaligned or exceed epilogue {}",
                    lp.ordinal, lp.head_offset, lp.exit_offset, locations.epilogue_offset
                ));
            }
        }

        // Prologue consistency: pushes saved_callee_regs in exact order, plus optional frame setup.
        let mut cursor = 0usize;
        let mut pro_ok = true;
        for reg_name in &locations.saved_callee_regs {
            let expected = parse_gpr_name(reg_name);
            match (expected, items.get(cursor)) {
                (Some(gpr), Some((_, _, SuperoptTypedInst::Base(RegAllocInst::PushReg(r)))))
                    if *r == gpr =>
                {
                    cursor += 1;
                }
                _ => {
                    pro_ok = false;
                    issues.push(format!(
                        "prologue inst[{cursor}] does not push saved_callee_reg `{reg_name}`"
                    ));
                    break;
                }
            }
        }
        if pro_ok && locations.frame_bytes > 0 {
            let push_rbp_ok = matches!(
                items.get(cursor),
                Some((_, _, SuperoptTypedInst::Base(RegAllocInst::PushReg(Gpr::Rbp))))
            );
            let mov_rbp_rsp_ok = matches!(
                items.get(cursor + 1),
                Some((
                    _,
                    _,
                    SuperoptTypedInst::Base(RegAllocInst::MovRR {
                        dst: Gpr::Rbp,
                        src: Gpr::Rsp
                    })
                ))
            );
            let sub_rsp_ok = items
                .get(cursor + 2)
                .is_some_and(|(_, _, inst)| check_rsp_imm_delta(inst, AluOp::Sub, locations.frame_bytes));
            if !(push_rbp_ok && mov_rbp_rsp_ok && sub_rsp_ok) {
                pro_ok = false;
                issues.push(format!(
                    "prologue frame setup mismatch for frame_bytes={} at inst[{cursor}]",
                    locations.frame_bytes
                ));
            }
        }
        prologue_consistent = pro_ok;

        // Epilogue consistency: ends with Ret, preceded by reverse pops of saved_callee_regs,
        // preceded (if frame_bytes > 0) by Pop(Rbp) and Add(Rsp, frame_bytes).
        let mut epi_ok = true;
        let mut tail_idx = items.len();
        if tail_idx == 0 {
            epi_ok = false;
            issues.push("empty decoded instruction stream".to_string());
        } else {
            tail_idx -= 1;
            if !matches!(
                items[tail_idx].2,
                SuperoptTypedInst::Base(RegAllocInst::Ret)
            ) {
                epi_ok = false;
                issues.push("final decoded instruction is not `ret`".to_string());
            }
        }
        if epi_ok {
            // Walking backwards from `ret`: pops were emitted in reverse push order, so the pop
            // immediately preceding `ret` restores `saved_callee_regs[0]`, followed backwards by
            // `saved_callee_regs[1]`, ..., `saved_callee_regs[last]`.
            for reg_name in &locations.saved_callee_regs {
                let expected = parse_gpr_name(reg_name);
                if tail_idx == 0 {
                    epi_ok = false;
                    issues.push(format!(
                        "epilogue truncated before restoring saved_callee_reg `{reg_name}`"
                    ));
                    break;
                }
                tail_idx -= 1;
                match (expected, items[tail_idx].2) {
                    (Some(gpr), SuperoptTypedInst::Base(RegAllocInst::PopReg(r))) if r == gpr => {}
                    _ => {
                        epi_ok = false;
                        issues.push(format!(
                            "epilogue inst[{tail_idx}] does not pop saved_callee_reg `{reg_name}`"
                        ));
                        break;
                    }
                }
            }
        }
        if epi_ok && locations.frame_bytes > 0 {
            if tail_idx < 2 {
                epi_ok = false;
                issues.push("epilogue truncated before frame teardown".to_string());
            } else {
                let pop_rbp_ok = matches!(
                    items[tail_idx - 1].2,
                    SuperoptTypedInst::Base(RegAllocInst::PopReg(Gpr::Rbp))
                );
                let add_rsp_ok =
                    check_rsp_imm_delta(&items[tail_idx - 2].2, AluOp::Add, locations.frame_bytes);
                if !(pop_rbp_ok && add_rsp_ok) {
                    epi_ok = false;
                    issues.push(format!(
                        "epilogue frame teardown mismatch for frame_bytes={}",
                        locations.frame_bytes
                    ));
                }
            }
        }
        epilogue_consistent = epi_ok;
    } else {
        loop_offsets_aligned = false;
        issues.push("cannot audit instruction boundaries: LAP decode failed".to_string());
    }

    let all_passed = schema_ok
        && text_hash_ok
        && text_len_ok
        && slot_table_complete
        && live_slots_mapped
        && stack_offsets_valid
        && saved_regs_covered
        && prologue_consistent
        && epilogue_consistent
        && loop_offsets_aligned
        && epilogue_offset_aligned;

    LocationsV2StructuralCheck {
        schema_ok,
        text_hash_ok,
        text_len_ok,
        slot_table_complete,
        live_slots_mapped,
        stack_offsets_valid,
        saved_regs_covered,
        prologue_consistent,
        epilogue_consistent,
        loop_offsets_aligned,
        epilogue_offset_aligned,
        all_passed,
        issues,
    }
}

/// Advisory constant-offset OOB preflight check over `@pre readable_const` / `@pre writable_const`
/// preconditions. Mirrors consumer bounds checking so negative controls such as
/// `kernels/nssa1/unsafe_oob_caller.nssa` are flagged fail-closed and NEVER marked eligible.
fn check_const_extent_oob(prog: &StoreWorldSsaProgram) -> Option<String> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices: _,
        writable_tables: _,
        arg_bounds: _,
        has_world_token: _,
    } = prog.entry_pre();
    let mut read_ext: BTreeMap<usize, u64> = BTreeMap::new();
    let mut write_ext: BTreeMap<usize, u64> = BTreeMap::new();
    for &(slot, len) in readable_const {
        read_ext.insert(slot, len);
    }
    for &(slot, len) in writable_const {
        write_ext.insert(slot, len);
        read_ext.insert(slot, len);
    }
    if read_ext.is_empty() && write_ext.is_empty() {
        return None;
    }
    let mut consts: Vec<Option<u64>> = vec![None; prog.num_slots()];
    walk_const_bounds(prog.body(), &mut consts, &read_ext, &write_ext).err()
}

fn walk_const_bounds(
    stmt: &StoreWorldStmt,
    consts: &mut [Option<u64>],
    read_ext: &BTreeMap<usize, u64>,
    write_ext: &BTreeMap<usize, u64>,
) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::BreakIf { cond_slot: _ } => Ok(()),
        StoreWorldStmt::SetConst { dst, imm } => {
            if let Some(slot) = consts.get_mut(*dst) {
                *slot = Some(*imm);
            }
            Ok(())
        }
        StoreWorldStmt::Copy { dst, src } => {
            let val = consts.get(*src).copied().flatten();
            if let Some(slot) = consts.get_mut(*dst) {
                *slot = val;
            }
            Ok(())
        }
        StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => {
            if let Some(slot) = consts.get_mut(*dst) {
                *slot = None;
            }
            Ok(())
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            if let (Some(&extent), Some(off)) =
                (read_ext.get(base), consts.get(*idx).copied().flatten())
            {
                let w = width.byte_len() as u64;
                if off.checked_add(w).is_none_or(|end| end > extent) {
                    return Err(format!(
                        "E_PCC_PROG_SAFETY_FAILED: constant load at offset {off}..{} exceeds readable_const extent {extent} on slot {base}",
                        off.saturating_add(w)
                    ));
                }
            }
            if let Some(slot) = consts.get_mut(*dst) {
                *slot = None;
            }
            Ok(())
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val: _,
        } => {
            if let (Some(&extent), Some(off)) =
                (write_ext.get(base), consts.get(*idx).copied().flatten())
            {
                let w = width.byte_len() as u64;
                if off.checked_add(w).is_none_or(|end| end > extent) {
                    return Err(format!(
                        "E_PCC_PROG_SAFETY_FAILED: constant store at offset {off}..{} exceeds writable_const extent {extent} on slot {base}",
                        off.saturating_add(w)
                    ));
                }
            }
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            let mut then_c = consts.to_vec();
            let mut else_c = consts.to_vec();
            walk_const_bounds(then_body, &mut then_c, read_ext, write_ext)?;
            walk_const_bounds(else_body, &mut else_c, read_ext, write_ext)?;
            for i in 0..consts.len() {
                if then_c[i] != else_c[i] {
                    consts[i] = None;
                }
            }
            Ok(())
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot,
            body,
        } => {
            if let Some(slot) = consts.get_mut(*iter_slot) {
                *slot = None;
            }
            let mut loop_c = vec![None; consts.len()];
            walk_const_bounds(body, &mut loop_c, read_ext, write_ext)?;
            for slot in consts.iter_mut() {
                *slot = None;
            }
            Ok(())
        }
        StoreWorldStmt::Pair(a, b) => {
            walk_const_bounds(a, consts, read_ext, write_ext)?;
            walk_const_bounds(b, consts, read_ext, write_ext)
        }
    }
}

/// Analyze a `noble-store-world-locations/v2` report + compiled x86-64 machine bytes for
/// bidirectional LAP decode coverage, `NobleNativeRefineExt` instruction-subset eligibility,
/// `locations/v2` structural completeness, and `rewrite_opt` byte/instruction savings.
pub fn analyze_locations_v2_for_native_refine_ext(
    locations: &LocationReport,
    text_bytes: &[u8],
) -> NativeRefineBridgeReport {
    let locations_blake3 = compute_locations_v2_blake3(locations);
    let text_blake3 = blake3::hash(text_bytes).to_hex().to_string();

    match decode_lap_and_offsets(&locations.lowering, text_bytes) {
        Ok((decoded_items, reg_insts_opt, roundtrip_ok)) => {
            let mut core_base_inst_count = 0usize;
            let mut ext_op_inst_count = 0usize;
            let mut ext_ops_set: BTreeSet<&'static str> = BTreeSet::new();
            let mut blocking_ops: Vec<BlockingOpSite> = Vec::new();

            for (inst_index, (byte_offset, _len, inst)) in decoded_items.iter().enumerate() {
                match classify_superopt_inst_ext(inst) {
                    ExtOpcodeClass::CoreBase => {
                        core_base_inst_count += 1;
                    }
                    ExtOpcodeClass::ExtOp(tag) => {
                        ext_op_inst_count += 1;
                        ext_ops_set.insert(tag);
                    }
                    ExtOpcodeClass::Blocking(tag) => {
                        blocking_ops.push(BlockingOpSite {
                            inst_index,
                            byte_offset: *byte_offset,
                            opcode_tag: tag,
                            detail: format!("{inst:?}"),
                        });
                    }
                }
            }

            let locations_v2_check =
                audit_locations_v2(locations, text_bytes, &text_blake3, Some(&decoded_items));

            let rewrite_opt = match reg_insts_opt {
                Some(ref reg_insts) => {
                    match optimize_x86_stream(reg_insts, DEFAULT_REWRITE_STEP_BUDGET, None) {
                        Ok(res) => RewriteOptSummary {
                            attempted: true,
                            ok: true,
                            byte_len_before: res.trace.byte_len_before,
                            byte_len_after: res.trace.byte_len_after,
                            byte_savings: res.trace.bytes_saved(),
                            inst_count_before: res.trace.inst_count_before,
                            inst_count_after: res.trace.inst_count_after,
                            inst_savings: res.trace.insts_saved(),
                            rules_applied: res.trace.entries.len(),
                            error: None,
                        },
                        Err(e) => RewriteOptSummary {
                            attempted: true,
                            ok: false,
                            byte_len_before: text_bytes.len(),
                            byte_len_after: text_bytes.len(),
                            byte_savings: 0,
                            inst_count_before: reg_insts.len(),
                            inst_count_after: reg_insts.len(),
                            inst_savings: 0,
                            rules_applied: 0,
                            error: Some(e.to_string()),
                        },
                    }
                }
                None => RewriteOptSummary {
                    attempted: false,
                    ok: false,
                    byte_len_before: text_bytes.len(),
                    byte_len_after: text_bytes.len(),
                    byte_savings: 0,
                    inst_count_before: decoded_items.len(),
                    inst_count_after: decoded_items.len(),
                    inst_savings: 0,
                    rules_applied: 0,
                    error: Some(
                        "stream contains superopt-only typed instructions outside RegAllocInst rewrite_opt".to_string(),
                    ),
                },
            };

            let first_blocking_op = blocking_ops.first().cloned();
            let ext_eligible =
                roundtrip_ok && locations_v2_check.all_passed && blocking_ops.is_empty();

            NativeRefineBridgeReport {
                schema: NATIVE_REFINE_BRIDGE_SCHEMA,
                compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
                execution_admitted: false,
                lowering: locations.lowering.clone(),
                fn_name: locations.fn_name.clone(),
                ssa_blake3: locations.ssa_blake3.clone(),
                locations_blake3,
                text_blake3,
                text_bytes: text_bytes.len(),
                decoded_inst_count: decoded_items.len(),
                lap_decode_ok: true,
                lap_roundtrip_ok: roundtrip_ok,
                lap_decode_error: None,
                core_base_inst_count,
                ext_op_inst_count,
                ext_ops_used: ext_ops_set.into_iter().collect(),
                locations_v2_check,
                safety_preflight_error: None,
                first_blocking_op,
                blocking_ops,
                rewrite_opt_byte_savings: rewrite_opt.byte_savings,
                rewrite_opt_inst_savings: rewrite_opt.inst_savings,
                rewrite_opt,
                ext_eligible,
            }
        }
        Err(err) => {
            let locations_v2_check =
                audit_locations_v2(locations, text_bytes, &text_blake3, None);
            NativeRefineBridgeReport {
                schema: NATIVE_REFINE_BRIDGE_SCHEMA,
                compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
                execution_admitted: false,
                lowering: locations.lowering.clone(),
                fn_name: locations.fn_name.clone(),
                ssa_blake3: locations.ssa_blake3.clone(),
                locations_blake3,
                text_blake3,
                text_bytes: text_bytes.len(),
                decoded_inst_count: 0,
                lap_decode_ok: false,
                lap_roundtrip_ok: false,
                lap_decode_error: Some(err),
                core_base_inst_count: 0,
                ext_op_inst_count: 0,
                ext_ops_used: Vec::new(),
                locations_v2_check,
                safety_preflight_error: None,
                first_blocking_op: None,
                blocking_ops: Vec::new(),
                rewrite_opt_byte_savings: 0,
                rewrite_opt_inst_savings: 0,
                rewrite_opt: RewriteOptSummary {
                    attempted: false,
                    ok: false,
                    byte_len_before: text_bytes.len(),
                    byte_len_after: text_bytes.len(),
                    byte_savings: 0,
                    inst_count_before: 0,
                    inst_count_after: 0,
                    inst_savings: 0,
                    rules_applied: 0,
                    error: Some("LAP decode failed".to_string()),
                },
                ext_eligible: false,
            }
        }
    }
}

/// Analyze a parsed [`StoreWorldSsaProgram`] alongside its `locations/v2` report and compiled
/// x86-64 bytes, attaching the advisory constant-extent OOB preflight check.
pub fn analyze_program_for_native_refine_ext(
    prog: &StoreWorldSsaProgram,
    locations: &LocationReport,
    text_bytes: &[u8],
) -> NativeRefineBridgeReport {
    let mut report = analyze_locations_v2_for_native_refine_ext(locations, text_bytes);
    if let Some(oob_err) = check_const_extent_oob(prog) {
        report.safety_preflight_error = Some(oob_err);
        report.ext_eligible = false;
    }
    report
}

fn decode_hex_32(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 {
        return Err(format!(
            "expected 64-char hex BLAKE3 digest, got {} bytes",
            hex.len()
        ));
    }
    let mut out = [0u8; 32];
    let raw = hex.as_bytes();
    for i in 0..32 {
        let hi = hex_nibble(raw[2 * i])?;
        let lo = hex_nibble(raw[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex byte 0x{b:02x}")),
    }
}

fn branch_target_offset(next_pc: usize, inst: &SuperoptTypedInst) -> Option<usize> {
    let rel: i64 = match inst {
        SuperoptTypedInst::Base(RegAllocInst::JccRel8 { cc: _, rel8 }) => i64::from(*rel8),
        SuperoptTypedInst::Base(RegAllocInst::JmpRel8 { rel8 }) => i64::from(*rel8),
        SuperoptTypedInst::Base(RegAllocInst::JccRel32 { cc: _, rel32 }) => i64::from(*rel32),
        SuperoptTypedInst::Base(RegAllocInst::JmpRel32 { rel32 }) => i64::from(*rel32),
        _ => return None,
    };
    let next_i64 = i64::try_from(next_pc).ok()?;
    let target_i64 = next_i64.checked_add(rel)?;
    usize::try_from(target_i64).ok()
}

fn is_fragment_terminator(inst: &SuperoptTypedInst) -> bool {
    matches!(
        inst,
        SuperoptTypedInst::Base(
            RegAllocInst::JccRel8 { .. }
                | RegAllocInst::JmpRel8 { .. }
                | RegAllocInst::JccRel32 { .. }
                | RegAllocInst::JmpRel32 { .. }
                | RegAllocInst::Ret
        )
    )
}

/// Partition a LAP-decoded x86-64 image + `locations/v2` report into contiguous basic-block
/// [`LocationHints`] suitable for consumer-owned `ValidatedImageBinding::check` and
/// `noble-witness-check certify-native-refine`.
pub fn build_untrusted_location_hints(
    locations: &LocationReport,
    text_bytes: &[u8],
) -> Result<LocationHints, String> {
    let (decoded_items, _reg_opt, roundtrip_ok) =
        decode_lap_and_offsets(&locations.lowering, text_bytes)?;
    if !roundtrip_ok {
        return Err("LAP roundtrip mismatch while building LocationHints".to_string());
    }
    if decoded_items.is_empty() {
        return Err("empty instruction stream while building LocationHints".to_string());
    }

    let claimed_ssa_blake3 = decode_hex_32(&locations.ssa_blake3)?;
    let claimed_text_blake3 = decode_hex_32(&locations.raw_text_blake3)?;

    let mut cut_points: BTreeSet<usize> = BTreeSet::new();
    cut_points.insert(0);
    if locations.epilogue_offset < text_bytes.len() {
        cut_points.insert(locations.epilogue_offset);
    }
    for lp in &locations.loops {
        if lp.head_offset < text_bytes.len() {
            cut_points.insert(lp.head_offset);
        }
        if lp.exit_offset < text_bytes.len() {
            cut_points.insert(lp.exit_offset);
        }
    }

    for (pc, len, inst) in &decoded_items {
        let next_pc = pc.saturating_add(*len);
        if let Some(target) = branch_target_offset(next_pc, inst) {
            if target < text_bytes.len() {
                cut_points.insert(target);
            }
        }
        if is_fragment_terminator(inst) && next_pc < text_bytes.len() {
            cut_points.insert(next_pc);
        }
    }

    let starts: Vec<usize> = cut_points.into_iter().collect();
    let mut fragments: Vec<HintFragment> = Vec::with_capacity(starts.len());
    for (idx, &start) in starts.iter().enumerate() {
        let end = starts.get(idx + 1).copied().unwrap_or(text_bytes.len());
        if end <= start || end > text_bytes.len() {
            return Err(format!(
                "invalid fragment slice [{start}..{end}) for image len {}",
                text_bytes.len()
            ));
        }
        let mut jump_targets = Vec::new();
        for (pc, len, inst) in &decoded_items {
            if *pc >= start && *pc < end {
                let next_pc = pc.saturating_add(*len);
                if let Some(target) = branch_target_offset(next_pc, inst) {
                    jump_targets.push(target as u64);
                }
            }
        }
        fragments.push(HintFragment {
            offset: start as u64,
            len: (end - start) as u64,
            bytes: text_bytes[start..end].to_vec(),
            jump_targets,
        });
    }

    Ok(LocationHints {
        lowering: locations.lowering.clone(),
        claimed_fn_name: locations.fn_name.clone(),
        claimed_ssa_blake3,
        claimed_text_blake3,
        claimed_text_bytes: text_bytes.len() as u64,
        epilogue_offset: locations.epilogue_offset as u64,
        frame_bytes: locations.frame_bytes as u64,
        fragments,
    })
}

/// Opt-in untrusted proof-carrying `rewrite_opt` emission combining optimized x86-64 machine
/// bytes with a domain-separated BLAKE3 digest over the full replayable [`RewriteTraceLog`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProofCarryingRewriteOptEmission {
    pub schema: &'static str,
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub lowering: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub locations_blake3: String,
    pub original_text_blake3: String,
    pub optimized_text_blake3: String,
    pub rewrite_trace_blake3: String,
    pub original_bytes_len: usize,
    pub optimized_bytes_len: usize,
    pub byte_savings: usize,
    pub inst_count_before: usize,
    pub inst_count_after: usize,
    pub inst_savings: usize,
    pub rules_applied: usize,
    pub applied_lean_rule_ids: Vec<u16>,
    pub step_bound_non_increasing: bool,
    pub byte_len_non_increasing: bool,
    pub lap_roundtrip_verified: bool,
    pub ct_verified: Option<bool>,
    pub optimized_bytes: Vec<u8>,
}

/// Compute a deterministic domain-separated BLAKE3 digest over every field of a
/// [`RewriteTraceLog`] and every [`RewriteTraceEntry`] (zero `..` struct wildcards).
pub fn compute_rewrite_trace_blake3(trace: &RewriteTraceLog) -> String {
    let RewriteTraceLog {
        isa,
        entries,
        rounds_executed,
        step_budget,
        inst_count_before,
        inst_count_after,
        byte_len_before,
        byte_len_after,
        step_bound_non_increasing,
        byte_len_non_increasing,
        lap_roundtrip_verified,
        ct_verified,
    } = trace;

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-rewrite-trace-log/v1\0");
    hash_str(&mut hasher, isa.as_str());
    hasher.update(&(*rounds_executed as u64).to_le_bytes());
    hasher.update(&(*step_budget as u64).to_le_bytes());
    hasher.update(&(*inst_count_before as u64).to_le_bytes());
    hasher.update(&(*inst_count_after as u64).to_le_bytes());
    hasher.update(&(*byte_len_before as u64).to_le_bytes());
    hasher.update(&(*byte_len_after as u64).to_le_bytes());
    hasher.update(&[
        u8::from(*step_bound_non_increasing),
        u8::from(*byte_len_non_increasing),
        u8::from(*lap_roundtrip_verified),
        match ct_verified {
            None => 0,
            Some(false) => 1,
            Some(true) => 2,
        },
    ]);
    hasher.update(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        let RewriteTraceEntry {
            step_index,
            rule,
            lean_rule_id,
            site_inst_offset,
            pat_insts,
            rep_insts,
            bytes_before_window,
            bytes_after_window,
        } = entry;
        hasher.update(&(*step_index as u64).to_le_bytes());
        hash_str(&mut hasher, rule.as_str());
        hasher.update(&lean_rule_id.to_le_bytes());
        hasher.update(&(*site_inst_offset as u64).to_le_bytes());
        hasher.update(&(*pat_insts as u64).to_le_bytes());
        hasher.update(&(*rep_insts as u64).to_le_bytes());
        hasher.update(&(*bytes_before_window as u64).to_le_bytes());
        hasher.update(&(*bytes_after_window as u64).to_le_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Opt-in proof-carrying `rewrite_opt` emission helper: LAP-decodes `text_bytes`, runs
/// `optimize_x86_stream`, enforces monotonicity + LAP round-trip invariants, and returns the
/// optimized x86-64 machine bytes bound to the full [`RewriteTraceLog`] BLAKE3 digest.
///
/// Strictly opt-in and untrusted (`execution_admitted: false`); never alters default lowering.
pub fn emit_proof_carrying_rewrite_opt_bytes(
    locations: &LocationReport,
    text_bytes: &[u8],
    secret_regs_for_ct: Option<&[Gpr]>,
) -> Result<ProofCarryingRewriteOptEmission, String> {
    let reg_insts = decode_stream_regalloc(text_bytes)
        .map_err(|e| format!("E_REWRITE_OPT_DECODE: LAP decode failed: {e}"))?;
    let opt = optimize_x86_stream(&reg_insts, DEFAULT_REWRITE_STEP_BUDGET, secret_regs_for_ct)
        .map_err(|e| format!("E_REWRITE_OPT_FAILED: {e}"))?;
    if !opt.trace.lap_roundtrip_verified {
        return Err("E_REWRITE_OPT_LAP_ROUNDTRIP: optimized stream failed LAP roundtrip".to_string());
    }
    if !opt.trace.step_bound_non_increasing || !opt.trace.byte_len_non_increasing {
        return Err(
            "E_REWRITE_OPT_MONOTONICITY: optimized stream violated monotonic shrinkage".to_string(),
        );
    }
    let original_text_blake3 = blake3::hash(text_bytes).to_hex().to_string();
    let optimized_text_blake3 = blake3::hash(&opt.bytes).to_hex().to_string();
    let rewrite_trace_blake3 = compute_rewrite_trace_blake3(&opt.trace);
    let locations_blake3 = compute_locations_v2_blake3(locations);
    let applied_lean_rule_ids: Vec<u16> = opt.trace.entries.iter().map(|e| e.lean_rule_id).collect();

    Ok(ProofCarryingRewriteOptEmission {
        schema: REWRITE_OPT_EMISSION_SCHEMA,
        compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
        execution_admitted: false,
        lowering: locations.lowering.clone(),
        fn_name: locations.fn_name.clone(),
        ssa_blake3: locations.ssa_blake3.clone(),
        locations_blake3,
        original_text_blake3,
        optimized_text_blake3,
        rewrite_trace_blake3,
        original_bytes_len: text_bytes.len(),
        optimized_bytes_len: opt.bytes.len(),
        byte_savings: opt.trace.bytes_saved(),
        inst_count_before: opt.trace.inst_count_before,
        inst_count_after: opt.trace.inst_count_after,
        inst_savings: opt.trace.insts_saved(),
        rules_applied: opt.trace.entries.len(),
        applied_lean_rule_ids,
        step_bound_non_increasing: opt.trace.step_bound_non_increasing,
        byte_len_non_increasing: opt.trace.byte_len_non_increasing,
        lap_roundtrip_verified: opt.trace.lap_roundtrip_verified,
        ct_verified: opt.trace.ct_verified,
        optimized_bytes: opt.bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store_world_regalloc::compile_store_world_ssa_regalloc;
    use noble_verify_core::pilot_binding::ValidatedImageBinding;

    const SIMPLE_ADD_KERNEL: &str = r#"
fn add_two(%a: i64, %b: i64) -> i64 {
  %c = i64.add %a, %b
  ret %c
}
"#;

    #[test]
    fn bridge_report_passes_and_validates_image_binding_for_leaf_kernel() {
        let art = compile_store_world_ssa_regalloc(SIMPLE_ADD_KERNEL, None)
            .unwrap_or_else(|e| panic!("compile failed: {}", e.message));
        let report = analyze_locations_v2_for_native_refine_ext(&art.locations, &art.text_bytes);
        assert_eq!(report.schema, NATIVE_REFINE_BRIDGE_SCHEMA);
        assert_eq!(report.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
        assert!(!report.execution_admitted);
        assert!(report.lap_decode_ok);
        assert!(report.lap_roundtrip_ok);
        assert!(
            report.locations_v2_check.all_passed,
            "locations/v2 issues: {:?}",
            report.locations_v2_check.issues
        );
        assert!(report.blocking_ops.is_empty());
        assert!(report.ext_eligible);

        let hints = build_untrusted_location_hints(&art.locations, &art.text_bytes)
            .expect("build LocationHints");
        ValidatedImageBinding::check(
            &art.text_bytes,
            hints.claimed_text_bytes,
            &hints.fragments,
            hints.epilogue_offset,
        )
        .expect("consumer ValidatedImageBinding::check must accept bridge LocationHints");
    }

    #[test]
    fn bridge_detects_tampered_locations_hash_and_ext_vs_blocking_ops() {
        let art = compile_store_world_ssa_regalloc(SIMPLE_ADD_KERNEL, None)
            .unwrap_or_else(|e| panic!("compile failed: {}", e.message));
        let mut tampered_loc = art.locations.clone();
        tampered_loc.raw_text_blake3 = "00".repeat(32);
        let tampered_rep =
            analyze_locations_v2_for_native_refine_ext(&tampered_loc, &art.text_bytes);
        assert!(!tampered_rep.locations_v2_check.text_hash_ok);
        assert!(!tampered_rep.ext_eligible);
        assert!(!tampered_rep.execution_admitted);

        assert_eq!(
            classify_regalloc_inst_ext(&RegAllocInst::Bswap16Reg(Gpr::Rax)),
            ExtOpcodeClass::ExtOp("bswap16")
        );
        assert_eq!(
            classify_regalloc_inst_ext(&RegAllocInst::Bswap64Reg(Gpr::Rax)),
            ExtOpcodeClass::ExtOp("bswap64")
        );
        assert_eq!(
            classify_regalloc_inst_ext(&RegAllocInst::CallRel32 { rel32: 0 }),
            ExtOpcodeClass::ExtOp("call_sw")
        );
        assert_eq!(
            classify_regalloc_inst_ext(&RegAllocInst::Int3),
            ExtOpcodeClass::Blocking("int3_trap_pad")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Rol64One(Gpr::R8)),
            ExtOpcodeClass::ExtOp("rol64_one")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Rol64Cl(Gpr::R8)),
            ExtOpcodeClass::ExtOp("rol64_cl")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Imul32RRI32 {
                dst: Gpr::Rcx,
                src: Gpr::Rax,
                imm32: 0x0100_0193,
            }),
            ExtOpcodeClass::ExtOp("imul32_imm32")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Vzeroupper),
            ExtOpcodeClass::ExtOp("vzeroupper")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::VmovdquLoad {
                dst: noble_isa_lap::x86_typed::Ymm::Ymm0,
                base: Gpr::Rdi,
                disp: noble_isa_lap::x86_typed::DispKind::Zero,
            }),
            ExtOpcodeClass::ExtOp("vmovdqu_load")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::VmovdquStore {
                base: Gpr::Rdx,
                disp: noble_isa_lap::x86_typed::DispKind::Disp8(32),
                src: noble_isa_lap::x86_typed::Ymm::Ymm8,
            }),
            ExtOpcodeClass::ExtOp("vmovdqu_store")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Vpaddd {
                dst: noble_isa_lap::x86_typed::Ymm::Ymm8,
                src1: noble_isa_lap::x86_typed::Ymm::Ymm8,
                src2: noble_isa_lap::x86_typed::Ymm::Ymm9,
            }),
            ExtOpcodeClass::ExtOp("vpaddd")
        );
        assert_eq!(
            classify_superopt_inst_ext(&SuperoptTypedInst::Neg64(Gpr::Rax)),
            ExtOpcodeClass::Blocking("neg64")
        );

        let emitted = emit_proof_carrying_rewrite_opt_bytes(&art.locations, &art.text_bytes, None)
            .expect("opt-in rewrite_opt emission must succeed");
        assert_eq!(emitted.schema, REWRITE_OPT_EMISSION_SCHEMA);
        assert_eq!(emitted.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
        assert!(!emitted.execution_admitted);
        assert!(emitted.lap_roundtrip_verified);
        assert!(emitted.byte_len_non_increasing);
        assert!(emitted.step_bound_non_increasing);
        assert_eq!(emitted.rewrite_trace_blake3.len(), 64);
    }
}
