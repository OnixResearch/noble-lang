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

use crate::shared_ra::mir::{MirBinOp, MirFunc, MirInst, MirTerminator, VReg};
use crate::store_world_locations::{
    LocationReport, LoopHeadReport, SlotLocation, SlotLocationEntry, LOCATIONS_SCHEMA,
};

/// Schema identifier for untrusted data-only CFG + RegAlloc witness bundles
/// consumed by `NobleCfgRegAllocValid.validateCfgRegAlloc` (`Leap #1 / D2`).
pub const CFG_REGALLOC_WITNESS_SCHEMA: &str = "noble-cfg-regalloc-witness/v1";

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

// ============================================================================
// Untrusted Data-Only CFG & RegAlloc Witness Emitter (`Leap #1 / D2`)
//
// Strictly outside the TCB (`compiler_trust_role: "untrusted"`,
// `execution_admitted: false`). Emits ONLY pure data structures matching
// `NobleCfgRegAllocValid.lean` (`Origin::From`/`Inserted` + per-block entry
// equations + concrete `peak_stack_bytes`). NEVER emits Lean proof tactics,
// Lean theorem statements, or verification claims (Inv #1, #15, #16, #17).
// ============================================================================

/// Allocatable System V AMD64 GPR matching `NobleCfgRegAllocValid.CfgPhysReg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CfgWitnessPhysReg {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

impl CfgWitnessPhysReg {
    pub const ALL_CALLEE_SAVED: [Self; 5] =
        [Self::Rbx, Self::R12, Self::R13, Self::R14, Self::R15];

    pub const ABI_ARG_REGS: [Self; 6] = [
        Self::Rdi,
        Self::Rsi,
        Self::Rdx,
        Self::Rcx,
        Self::R8,
        Self::R9,
    ];

    pub const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }

    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Rax => 0,
            Self::Rcx => 1,
            Self::Rdx => 2,
            Self::Rbx => 3,
            Self::Rsi => 4,
            Self::Rdi => 5,
            Self::R8 => 6,
            Self::R9 => 7,
            Self::R10 => 8,
            Self::R11 => 9,
            Self::R12 => 10,
            Self::R13 => 11,
            Self::R14 => 12,
            Self::R15 => 13,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Rax => "rax",
            Self::Rcx => "rcx",
            Self::Rdx => "rdx",
            Self::Rbx => "rbx",
            Self::Rsi => "rsi",
            Self::Rdi => "rdi",
            Self::R8 => "r8",
            Self::R9 => "r9",
            Self::R10 => "r10",
            Self::R11 => "r11",
            Self::R12 => "r12",
            Self::R13 => "r13",
            Self::R14 => "r14",
            Self::R15 => "r15",
        }
    }
}

/// Target storage location matching `NobleCfgRegAllocValid.CfgLoc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CfgWitnessLoc {
    Reg { reg: CfgWitnessPhysReg },
    Slot { idx: u32 },
}

/// Pure 64-bit ALU op matching `NobleCfgRegAllocValid.CfgBinOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CfgWitnessBinOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

impl CfgWitnessBinOp {
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Add => 0,
            Self::Sub => 1,
            Self::Mul => 2,
            Self::BitAnd => 3,
            Self::BitOr => 4,
            Self::BitXor => 5,
            Self::Shl => 6,
            Self::Shr => 7,
        }
    }
}

/// Pure 64-bit branch comparison matching `NobleCfgRegAllocValid.CfgCmpOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CfgWitnessCmpOp {
    Eq,
    Ne,
    Ult,
    Ule,
}

impl CfgWitnessCmpOp {
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Eq => 0,
            Self::Ne => 1,
            Self::Ult => 2,
            Self::Ule => 3,
        }
    }
}

/// Source CFG op matching `NobleCfgRegAllocValid.CfgSrcOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum CfgWitnessSrcOp {
    Const {
        dst: u32,
        imm: u64,
    },
    Copy {
        dst: u32,
        src: u32,
    },
    BinOp {
        bin_op: CfgWitnessBinOp,
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
}

/// Source CFG terminator matching `NobleCfgRegAllocValid.CfgSrcTerm`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "term", rename_all = "snake_case")]
pub enum CfgWitnessSrcTerm {
    Jmp {
        target: u32,
    },
    Branch {
        cmp: CfgWitnessCmpOp,
        lhs: u32,
        rhs: u32,
        then_blk: u32,
        else_blk: u32,
    },
    Ret {
        val: u32,
    },
}

/// Source CFG basic block matching `NobleCfgRegAllocValid.CfgSrcBlock`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgWitnessSrcBlock {
    pub ops: Vec<CfgWitnessSrcOp>,
    pub term: CfgWitnessSrcTerm,
}

/// Source CFG matching `NobleCfgRegAllocValid.SourceCfg`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgWitnessSourceCfg {
    pub arity: u32,
    pub entry: u32,
    pub blocks: Vec<CfgWitnessSrcBlock>,
}

/// Target CFG op matching `NobleCfgRegAllocValid.CfgTgtOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum CfgWitnessTgtOp {
    MovReg {
        dst: CfgWitnessPhysReg,
        src: CfgWitnessPhysReg,
    },
    MovImm {
        dst: CfgWitnessPhysReg,
        imm: u64,
    },
    Spill {
        slot: u32,
        src: CfgWitnessPhysReg,
    },
    Reload {
        dst: CfgWitnessPhysReg,
        slot: u32,
    },
    BinOp {
        bin_op: CfgWitnessBinOp,
        dst: CfgWitnessPhysReg,
        lhs: CfgWitnessPhysReg,
        rhs: CfgWitnessPhysReg,
    },
}

/// Target CFG terminator matching `NobleCfgRegAllocValid.CfgTgtTerm`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "term", rename_all = "snake_case")]
pub enum CfgWitnessTgtTerm {
    Jmp {
        target: u32,
    },
    Branch {
        cmp: CfgWitnessCmpOp,
        lhs: CfgWitnessPhysReg,
        rhs: CfgWitnessPhysReg,
        then_blk: u32,
        else_blk: u32,
    },
    Ret,
}

/// Target CFG basic block matching `NobleCfgRegAllocValid.CfgTgtBlock`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgWitnessTgtBlock {
    pub ops: Vec<CfgWitnessTgtOp>,
    pub term: CfgWitnessTgtTerm,
}

/// Target CFG matching `NobleCfgRegAllocValid.TargetCfg`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgWitnessTargetCfg {
    pub entry: u32,
    pub blocks: Vec<CfgWitnessTgtBlock>,
}

/// Rattle-inspired block origin matching `NobleCfgRegAllocValid.CfgOrigin`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CfgBlockOrigin {
    From { src_block: u32 },
    Inserted { src_anchor: u32, rank: u32 },
}

/// Symbolic value tracked in entry equations matching `NobleCfgRegAllocValid.CfgValRef`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CfgWitnessValRef {
    SrcVar { var: u32 },
    SavedCs { reg: CfgWitnessPhysReg },
    ConstVal { imm: u64 },
}

/// Single location-to-value equivalence equation matching `NobleCfgRegAllocValid.CfgLocEq`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct CfgWitnessLocEq {
    pub loc: CfgWitnessLoc,
    pub val: CfgWitnessValRef,
}

/// Per-target-block entry equations paired with its CFG origin.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgBlockEntryEquations {
    pub target_block: u32,
    pub origin: CfgBlockOrigin,
    pub entries: Vec<CfgWitnessLocEq>,
}

/// Untrusted, strictly data-only CFG reshaping + equation-based register-allocation witness
/// (`Serialize` only — ZERO `Deserialize`, ZERO Lean tactics, ZERO Lean statements, Inv #1/#16).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgRegAllocWitnessData {
    pub schema: &'static str,
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub source_cfg: CfgWitnessSourceCfg,
    pub target_cfg: CfgWitnessTargetCfg,
    pub origins: Vec<CfgBlockOrigin>,
    pub block_entries: Vec<CfgBlockEntryEquations>,
    pub peak_stack_bytes: u32,
    pub witness_blake3: String,
}

/// Compute a deterministic domain-separated BLAKE3 digest over every field of a
/// [`CfgRegAllocWitnessData`] payload (zero `..` struct wildcards, Inv #16).
pub fn compute_cfg_regalloc_witness_blake3(
    fn_name: &str,
    ssa_blake3: &str,
    source_cfg: &CfgWitnessSourceCfg,
    target_cfg: &CfgWitnessTargetCfg,
    origins: &[CfgBlockOrigin],
    block_entries: &[CfgBlockEntryEquations],
    peak_stack_bytes: u32,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-cfg-regalloc-witness/v1\0");
    hash_str(&mut hasher, fn_name);
    hash_str(&mut hasher, ssa_blake3);
    hasher.update(&peak_stack_bytes.to_le_bytes());

    let CfgWitnessSourceCfg {
        arity,
        entry: src_entry,
        blocks: src_blocks,
    } = source_cfg;
    hasher.update(&arity.to_le_bytes());
    hasher.update(&src_entry.to_le_bytes());
    hasher.update(&(src_blocks.len() as u64).to_le_bytes());
    for blk in src_blocks {
        let CfgWitnessSrcBlock { ops, term } = blk;
        hasher.update(&(ops.len() as u64).to_le_bytes());
        for op in ops {
            match op {
                CfgWitnessSrcOp::Const { dst, imm } => {
                    hasher.update(&[1]);
                    hasher.update(&dst.to_le_bytes());
                    hasher.update(&imm.to_le_bytes());
                }
                CfgWitnessSrcOp::Copy { dst, src } => {
                    hasher.update(&[2]);
                    hasher.update(&dst.to_le_bytes());
                    hasher.update(&src.to_le_bytes());
                }
                CfgWitnessSrcOp::BinOp {
                    bin_op,
                    dst,
                    lhs,
                    rhs,
                } => {
                    hasher.update(&[3, bin_op.tag_u8()]);
                    hasher.update(&dst.to_le_bytes());
                    hasher.update(&lhs.to_le_bytes());
                    hasher.update(&rhs.to_le_bytes());
                }
            }
        }
        match term {
            CfgWitnessSrcTerm::Jmp { target } => {
                hasher.update(&[10]);
                hasher.update(&target.to_le_bytes());
            }
            CfgWitnessSrcTerm::Branch {
                cmp,
                lhs,
                rhs,
                then_blk,
                else_blk,
            } => {
                hasher.update(&[11, cmp.tag_u8()]);
                hasher.update(&lhs.to_le_bytes());
                hasher.update(&rhs.to_le_bytes());
                hasher.update(&then_blk.to_le_bytes());
                hasher.update(&else_blk.to_le_bytes());
            }
            CfgWitnessSrcTerm::Ret { val } => {
                hasher.update(&[12]);
                hasher.update(&val.to_le_bytes());
            }
        }
    }

    let CfgWitnessTargetCfg {
        entry: tgt_entry,
        blocks: tgt_blocks,
    } = target_cfg;
    hasher.update(&tgt_entry.to_le_bytes());
    hasher.update(&(tgt_blocks.len() as u64).to_le_bytes());
    for blk in tgt_blocks {
        let CfgWitnessTgtBlock { ops, term } = blk;
        hasher.update(&(ops.len() as u64).to_le_bytes());
        for op in ops {
            match op {
                CfgWitnessTgtOp::MovReg { dst, src } => {
                    hasher.update(&[20, dst.tag_u8(), src.tag_u8()]);
                }
                CfgWitnessTgtOp::MovImm { dst, imm } => {
                    hasher.update(&[21, dst.tag_u8()]);
                    hasher.update(&imm.to_le_bytes());
                }
                CfgWitnessTgtOp::Spill { slot, src } => {
                    hasher.update(&[22, src.tag_u8()]);
                    hasher.update(&slot.to_le_bytes());
                }
                CfgWitnessTgtOp::Reload { dst, slot } => {
                    hasher.update(&[23, dst.tag_u8()]);
                    hasher.update(&slot.to_le_bytes());
                }
                CfgWitnessTgtOp::BinOp {
                    bin_op,
                    dst,
                    lhs,
                    rhs,
                } => {
                    hasher.update(&[24, bin_op.tag_u8(), dst.tag_u8(), lhs.tag_u8(), rhs.tag_u8()]);
                }
            }
        }
        match term {
            CfgWitnessTgtTerm::Jmp { target } => {
                hasher.update(&[30]);
                hasher.update(&target.to_le_bytes());
            }
            CfgWitnessTgtTerm::Branch {
                cmp,
                lhs,
                rhs,
                then_blk,
                else_blk,
            } => {
                hasher.update(&[31, cmp.tag_u8(), lhs.tag_u8(), rhs.tag_u8()]);
                hasher.update(&then_blk.to_le_bytes());
                hasher.update(&else_blk.to_le_bytes());
            }
            CfgWitnessTgtTerm::Ret => {
                hasher.update(&[32]);
            }
        }
    }

    hasher.update(&(origins.len() as u64).to_le_bytes());
    for origin in origins {
        match origin {
            CfgBlockOrigin::From { src_block } => {
                hasher.update(&[40]);
                hasher.update(&src_block.to_le_bytes());
            }
            CfgBlockOrigin::Inserted { src_anchor, rank } => {
                hasher.update(&[41]);
                hasher.update(&src_anchor.to_le_bytes());
                hasher.update(&rank.to_le_bytes());
            }
        }
    }

    hasher.update(&(block_entries.len() as u64).to_le_bytes());
    for be in block_entries {
        let CfgBlockEntryEquations {
            target_block,
            origin,
            entries,
        } = be;
        hasher.update(&target_block.to_le_bytes());
        match origin {
            CfgBlockOrigin::From { src_block } => {
                hasher.update(&[50]);
                hasher.update(&src_block.to_le_bytes());
            }
            CfgBlockOrigin::Inserted { src_anchor, rank } => {
                hasher.update(&[51]);
                hasher.update(&src_anchor.to_le_bytes());
                hasher.update(&rank.to_le_bytes());
            }
        }
        hasher.update(&(entries.len() as u64).to_le_bytes());
        for eq in entries {
            let CfgWitnessLocEq { loc, val } = eq;
            match loc {
                CfgWitnessLoc::Reg { reg } => {
                    hasher.update(&[60, reg.tag_u8()]);
                }
                CfgWitnessLoc::Slot { idx } => {
                    hasher.update(&[61]);
                    hasher.update(&idx.to_le_bytes());
                }
            }
            match val {
                CfgWitnessValRef::SrcVar { var } => {
                    hasher.update(&[70]);
                    hasher.update(&var.to_le_bytes());
                }
                CfgWitnessValRef::SavedCs { reg } => {
                    hasher.update(&[71, reg.tag_u8()]);
                }
                CfgWitnessValRef::ConstVal { imm } => {
                    hasher.update(&[72]);
                    hasher.update(&imm.to_le_bytes());
                }
            }
        }
    }

    hasher.finalize().to_hex().to_string()
}

fn map_mir_bin_op(op: MirBinOp) -> Option<CfgWitnessBinOp> {
    match op {
        MirBinOp::Add => Some(CfgWitnessBinOp::Add),
        MirBinOp::Sub => Some(CfgWitnessBinOp::Sub),
        MirBinOp::Mul => Some(CfgWitnessBinOp::Mul),
        MirBinOp::Band => Some(CfgWitnessBinOp::BitAnd),
        MirBinOp::Bor => Some(CfgWitnessBinOp::BitOr),
        MirBinOp::Bxor => Some(CfgWitnessBinOp::BitXor),
        MirBinOp::Shl => Some(CfgWitnessBinOp::Shl),
        MirBinOp::Shr => Some(CfgWitnessBinOp::Shr),
        MirBinOp::Udiv
        | MirBinOp::Urem
        | MirBinOp::Rol
        | MirBinOp::Eq
        | MirBinOp::Ne
        | MirBinOp::Ult
        | MirBinOp::Ule
        | MirBinOp::Slt
        | MirBinOp::Sle => None,
    }
}

fn map_mir_cmp_op(op: MirBinOp) -> Option<CfgWitnessCmpOp> {
    match op {
        MirBinOp::Eq => Some(CfgWitnessCmpOp::Eq),
        MirBinOp::Ne => Some(CfgWitnessCmpOp::Ne),
        MirBinOp::Ult => Some(CfgWitnessCmpOp::Ult),
        MirBinOp::Ule => Some(CfgWitnessCmpOp::Ule),
        MirBinOp::Add
        | MirBinOp::Sub
        | MirBinOp::Mul
        | MirBinOp::Udiv
        | MirBinOp::Urem
        | MirBinOp::Band
        | MirBinOp::Bor
        | MirBinOp::Bxor
        | MirBinOp::Shl
        | MirBinOp::Shr
        | MirBinOp::Rol
        | MirBinOp::Slt
        | MirBinOp::Sle => None,
    }
}

fn extract_source_cfg_from_mir(mir: &MirFunc) -> Result<CfgWitnessSourceCfg, String> {
    mir.validate()
        .map_err(|e| format!("E_CFG_WITNESS_INVALID_MIR: {e}"))?;
    if mir.arity > 6 {
        return Err(format!(
            "E_CFG_WITNESS_ARITY: arity {} exceeds SysV ABI 6-register limit",
            mir.arity
        ));
    }
    for (idx, vreg) in mir.entry_vregs.iter().enumerate() {
        if vreg.0 as usize != idx {
            return Err(format!(
                "E_CFG_WITNESS_ENTRY_VREG: entry_vregs[{idx}] is v{}, expected v{idx}",
                vreg.0
            ));
        }
    }

    let mut blocks = Vec::with_capacity(mir.blocks.len());
    for blk in &mir.blocks {
        if !blk.params.is_empty() {
            return Err(format!(
                "E_CFG_WITNESS_BLOCK_PARAMS: bb{} has {} block params (unsupported in scalar witness subset)",
                blk.id.0,
                blk.params.len()
            ));
        }
        let non_nop: Vec<&MirInst> = blk
            .insts
            .iter()
            .filter(|inst| !matches!(inst, MirInst::Nop))
            .collect();

        let (fuse_last, term) = match &blk.terminator {
            MirTerminator::Jump(edge) => {
                if !edge.args.is_empty() {
                    return Err(format!(
                        "E_CFG_WITNESS_EDGE_ARGS: jump edge in bb{} carries block args",
                        blk.id.0
                    ));
                }
                (false, CfgWitnessSrcTerm::Jmp { target: edge.target.0 })
            }
            MirTerminator::Return { value } => (false, CfgWitnessSrcTerm::Ret { val: value.0 }),
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                if !then_edge.args.is_empty() || !else_edge.args.is_empty() {
                    return Err(format!(
                        "E_CFG_WITNESS_EDGE_ARGS: cond branch in bb{} carries block args",
                        blk.id.0
                    ));
                }
                let Some(MirInst::BinOp {
                    op,
                    dst,
                    lhs,
                    rhs,
                }) = non_nop.last().copied()
                else {
                    return Err(format!(
                        "E_CFG_WITNESS_UNFUSED_BRANCH: bb{} CondBranch must follow a scalar comparison BinOp",
                        blk.id.0
                    ));
                };
                if dst != cond {
                    return Err(format!(
                        "E_CFG_WITNESS_UNFUSED_BRANCH: bb{} CondBranch cond v{} != trailing cmp dst v{}",
                        blk.id.0, cond.0, dst.0
                    ));
                }
                let Some(cmp) = map_mir_cmp_op(*op) else {
                    return Err(format!(
                        "E_CFG_WITNESS_UNSUPPORTED_CMP: bb{} uses unsupported branch comparison {op:?}",
                        blk.id.0
                    ));
                };
                (
                    true,
                    CfgWitnessSrcTerm::Branch {
                        cmp,
                        lhs: lhs.0,
                        rhs: rhs.0,
                        then_blk: then_edge.target.0,
                        else_blk: else_edge.target.0,
                    },
                )
            }
            MirTerminator::Trap { code } => {
                return Err(format!(
                    "E_CFG_WITNESS_TRAP: bb{} terminates with Trap({code})",
                    blk.id.0
                ));
            }
        };

        let body_slice = if fuse_last {
            &non_nop[..non_nop.len().saturating_sub(1)]
        } else {
            &non_nop[..]
        };

        let mut ops = Vec::with_capacity(body_slice.len());
        for inst in body_slice {
            match inst {
                MirInst::Nop => {}
                MirInst::Const { dst, imm } => {
                    ops.push(CfgWitnessSrcOp::Const {
                        dst: dst.0,
                        imm: *imm,
                    });
                }
                MirInst::Copy { dst, src } => {
                    ops.push(CfgWitnessSrcOp::Copy {
                        dst: dst.0,
                        src: src.0,
                    });
                }
                MirInst::BinOp {
                    op,
                    dst,
                    lhs,
                    rhs,
                } => {
                    let Some(bin_op) = map_mir_bin_op(*op) else {
                        return Err(format!(
                            "E_CFG_WITNESS_UNSUPPORTED_OP: bb{} uses unsupported BinOp {op:?}",
                            blk.id.0
                        ));
                    };
                    ops.push(CfgWitnessSrcOp::BinOp {
                        bin_op,
                        dst: dst.0,
                        lhs: lhs.0,
                        rhs: rhs.0,
                    });
                }
                other => {
                    return Err(format!(
                        "E_CFG_WITNESS_UNSUPPORTED_OP: bb{} contains unsupported MIR op {other:?}",
                        blk.id.0
                    ));
                }
            }
        }
        blocks.push(CfgWitnessSrcBlock { ops, term });
    }

    Ok(CfgWitnessSourceCfg {
        arity: mir.arity as u32,
        entry: 0,
        blocks,
    })
}

fn collect_src_cfg_vregs(src: &CfgWitnessSourceCfg) -> BTreeSet<u32> {
    let mut vars = BTreeSet::new();
    for a in 0..src.arity {
        vars.insert(a);
    }
    for blk in &src.blocks {
        for op in &blk.ops {
            match op {
                CfgWitnessSrcOp::Const { dst, imm: _ } => {
                    vars.insert(*dst);
                }
                CfgWitnessSrcOp::Copy { dst, src } => {
                    vars.insert(*dst);
                    vars.insert(*src);
                }
                CfgWitnessSrcOp::BinOp {
                    bin_op: _,
                    dst,
                    lhs,
                    rhs,
                } => {
                    vars.insert(*dst);
                    vars.insert(*lhs);
                    vars.insert(*rhs);
                }
            }
        }
        match &blk.term {
            CfgWitnessSrcTerm::Jmp { target: _ } => {}
            CfgWitnessSrcTerm::Branch {
                cmp: _,
                lhs,
                rhs,
                then_blk: _,
                else_blk: _,
            } => {
                vars.insert(*lhs);
                vars.insert(*rhs);
            }
            CfgWitnessSrcTerm::Ret { val } => {
                vars.insert(*val);
            }
        }
    }
    vars
}

fn step_abs_env_inserted(
    env: &BTreeMap<CfgWitnessLoc, CfgWitnessValRef>,
    ops: &[CfgWitnessTgtOp],
    peak_stack_bytes: u32,
) -> Result<BTreeMap<CfgWitnessLoc, CfgWitnessValRef>, String> {
    let mut cur = env.clone();
    for op in ops {
        match op {
            CfgWitnessTgtOp::MovReg { dst, src } => {
                let sv = cur
                    .get(&CfgWitnessLoc::Reg { reg: *src })
                    .copied()
                    .ok_or_else(|| {
                        format!(
                            "E_CFG_WITNESS_UNDEF_READ: inserted MovReg reads undefined {}",
                            src.name()
                        )
                    })?;
                cur.insert(CfgWitnessLoc::Reg { reg: *dst }, sv);
            }
            CfgWitnessTgtOp::MovImm { dst, imm } => {
                cur.insert(
                    CfgWitnessLoc::Reg { reg: *dst },
                    CfgWitnessValRef::ConstVal { imm: *imm },
                );
            }
            CfgWitnessTgtOp::Spill { slot, src } => {
                let end_bytes = slot
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(8))
                    .ok_or_else(|| "E_CFG_WITNESS_STACK_OVERFLOW".to_string())?;
                if end_bytes > peak_stack_bytes {
                    return Err(format!(
                        "E_CFG_WITNESS_STACK_BOUND: spill slot {slot} ({end_bytes}B) > peak {peak_stack_bytes}B"
                    ));
                }
                let sv = cur
                    .get(&CfgWitnessLoc::Reg { reg: *src })
                    .copied()
                    .ok_or_else(|| {
                        format!(
                            "E_CFG_WITNESS_UNDEF_READ: inserted Spill reads undefined {}",
                            src.name()
                        )
                    })?;
                cur.insert(CfgWitnessLoc::Slot { idx: *slot }, sv);
            }
            CfgWitnessTgtOp::Reload { dst, slot } => {
                let end_bytes = slot
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(8))
                    .ok_or_else(|| "E_CFG_WITNESS_STACK_OVERFLOW".to_string())?;
                if end_bytes > peak_stack_bytes {
                    return Err(format!(
                        "E_CFG_WITNESS_STACK_BOUND: reload slot {slot} ({end_bytes}B) > peak {peak_stack_bytes}B"
                    ));
                }
                let sv = cur
                    .get(&CfgWitnessLoc::Slot { idx: *slot })
                    .copied()
                    .ok_or_else(|| {
                        format!("E_CFG_WITNESS_UNINIT_SLOT: inserted Reload reads uninitialized slot {slot}")
                    })?;
                cur.insert(CfgWitnessLoc::Reg { reg: *dst }, sv);
            }
            CfgWitnessTgtOp::BinOp { .. } => {
                return Err(
                    "E_CFG_WITNESS_INSERTED_BINOP: BinOp forbidden inside Origin::Inserted block"
                        .to_string(),
                );
            }
        }
    }
    Ok(cur)
}

fn step_abs_env_from_src(
    env: &BTreeMap<CfgWitnessLoc, CfgWitnessValRef>,
    src_ops: &[CfgWitnessSrcOp],
    tgt_ops: &[CfgWitnessTgtOp],
    peak_stack_bytes: u32,
) -> Result<BTreeMap<CfgWitnessLoc, CfgWitnessValRef>, String> {
    let mut cur = env.clone();
    let mut s_idx = 0usize;
    for top in tgt_ops {
        match top {
            CfgWitnessTgtOp::Spill { slot, src } => {
                let end_bytes = slot
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(8))
                    .ok_or_else(|| "E_CFG_WITNESS_STACK_OVERFLOW".to_string())?;
                if end_bytes > peak_stack_bytes {
                    return Err(format!(
                        "E_CFG_WITNESS_STACK_BOUND: spill slot {slot} ({end_bytes}B) > peak {peak_stack_bytes}B"
                    ));
                }
                let sv = cur
                    .get(&CfgWitnessLoc::Reg { reg: *src })
                    .copied()
                    .ok_or_else(|| {
                        format!("E_CFG_WITNESS_UNDEF_READ: spill reads undefined {}", src.name())
                    })?;
                cur.insert(CfgWitnessLoc::Slot { idx: *slot }, sv);
            }
            CfgWitnessTgtOp::Reload { dst, slot } => {
                let end_bytes = slot
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(8))
                    .ok_or_else(|| "E_CFG_WITNESS_STACK_OVERFLOW".to_string())?;
                if end_bytes > peak_stack_bytes {
                    return Err(format!(
                        "E_CFG_WITNESS_STACK_BOUND: reload slot {slot} ({end_bytes}B) > peak {peak_stack_bytes}B"
                    ));
                }
                let sv = cur
                    .get(&CfgWitnessLoc::Slot { idx: *slot })
                    .copied()
                    .ok_or_else(|| {
                        format!("E_CFG_WITNESS_UNINIT_SLOT: reload reads uninitialized slot {slot}")
                    })?;
                cur.insert(CfgWitnessLoc::Reg { reg: *dst }, sv);
            }
            CfgWitnessTgtOp::BinOp {
                bin_op,
                dst,
                lhs,
                rhs,
            } => {
                let Some(CfgWitnessSrcOp::BinOp {
                    bin_op: s_op,
                    dst: s_dst,
                    lhs: s_lhs,
                    rhs: s_rhs,
                }) = src_ops.get(s_idx)
                else {
                    return Err("E_CFG_WITNESS_SRC_OP_MISMATCH: unexpected target BinOp".to_string());
                };
                if bin_op != s_op
                    || cur.get(&CfgWitnessLoc::Reg { reg: *lhs })
                        != Some(&CfgWitnessValRef::SrcVar { var: *s_lhs })
                    || cur.get(&CfgWitnessLoc::Reg { reg: *rhs })
                        != Some(&CfgWitnessValRef::SrcVar { var: *s_rhs })
                {
                    return Err("E_CFG_WITNESS_BINOP_OPERAND_MISMATCH".to_string());
                }
                cur.retain(|_, v| *v != CfgWitnessValRef::SrcVar { var: *s_dst });
                cur.insert(
                    CfgWitnessLoc::Reg { reg: *dst },
                    CfgWitnessValRef::SrcVar { var: *s_dst },
                );
                s_idx += 1;
            }
            CfgWitnessTgtOp::MovImm { dst, imm } => {
                if let Some(CfgWitnessSrcOp::Const {
                    dst: s_dst,
                    imm: s_imm,
                }) = src_ops.get(s_idx)
                {
                    if imm == s_imm {
                        cur.retain(|_, v| *v != CfgWitnessValRef::SrcVar { var: *s_dst });
                        cur.insert(
                            CfgWitnessLoc::Reg { reg: *dst },
                            CfgWitnessValRef::SrcVar { var: *s_dst },
                        );
                        s_idx += 1;
                        continue;
                    }
                }
                cur.insert(
                    CfgWitnessLoc::Reg { reg: *dst },
                    CfgWitnessValRef::ConstVal { imm: *imm },
                );
            }
            CfgWitnessTgtOp::MovReg { dst, src } => {
                if let Some(CfgWitnessSrcOp::Copy {
                    dst: s_dst,
                    src: s_src,
                }) = src_ops.get(s_idx)
                {
                    if cur.get(&CfgWitnessLoc::Reg { reg: *src })
                        == Some(&CfgWitnessValRef::SrcVar { var: *s_src })
                    {
                        cur.retain(|_, v| *v != CfgWitnessValRef::SrcVar { var: *s_dst });
                        cur.insert(
                            CfgWitnessLoc::Reg { reg: *dst },
                            CfgWitnessValRef::SrcVar { var: *s_dst },
                        );
                        s_idx += 1;
                        continue;
                    }
                }
                let sv = cur
                    .get(&CfgWitnessLoc::Reg { reg: *src })
                    .copied()
                    .ok_or_else(|| {
                        format!(
                            "E_CFG_WITNESS_UNDEF_READ: MovReg reads undefined {}",
                            src.name()
                        )
                    })?;
                cur.insert(CfgWitnessLoc::Reg { reg: *dst }, sv);
            }
        }
    }
    if s_idx != src_ops.len() {
        return Err(format!(
            "E_CFG_WITNESS_SRC_OPS_UNCONSUMED: consumed {s_idx}/{} source ops",
            src_ops.len()
        ));
    }
    Ok(cur)
}

/// Emit a strictly **untrusted, data-only** [`CfgRegAllocWitnessData`] bundle from a validated
/// [`MirFunc`] with optional hoisted-spill / split-edge loop reshaping.
///
/// - Reshapes the CFG with an `Origin::Inserted` prologue (saving used callee-saved registers
///   into concrete stack slots) and, when `hoisted_spill_vreg` is provided for a loop-invariant
///   virtual register, inserts an `Origin::Inserted` hoisted-spill preheader and an
///   `Origin::Inserted` split-edge reload block.
/// - Computes exact per-block entry equations via bounded fixed-point intersection starting from
///   an empty stack (`stackMem0` completely arbitrary, Inv #17).
/// - Emits ZERO Lean proof tactics, ZERO Lean theorem statements, and `execution_admitted: false`.
pub fn emit_cfg_regalloc_witness_from_mir(
    mir: &MirFunc,
    hoisted_spill_vreg: Option<VReg>,
) -> Result<CfgRegAllocWitnessData, String> {
    let source_cfg = extract_source_cfg_from_mir(mir)?;
    let used_vregs = collect_src_cfg_vregs(&source_cfg);

    // Reserve Rax (return value) and R8 (split-edge reload scratch).
    // Allocate callee-saved registers first so prologue/epilogue save-restore is exercised.
    const ALLOC_POOL: [CfgWitnessPhysReg; 12] = [
        CfgWitnessPhysReg::Rbx,
        CfgWitnessPhysReg::R12,
        CfgWitnessPhysReg::R13,
        CfgWitnessPhysReg::R14,
        CfgWitnessPhysReg::R15,
        CfgWitnessPhysReg::R10,
        CfgWitnessPhysReg::R11,
        CfgWitnessPhysReg::R9,
        CfgWitnessPhysReg::Rdx,
        CfgWitnessPhysReg::Rcx,
        CfgWitnessPhysReg::Rsi,
        CfgWitnessPhysReg::Rdi,
    ];
    if used_vregs.len() > ALLOC_POOL.len() {
        return Err(format!(
            "E_CFG_WITNESS_REG_PRESSURE: {} virtual regs exceed {} pool regs in bridge emitter",
            used_vregs.len(),
            ALLOC_POOL.len()
        ));
    }

    let mut vreg_to_reg: BTreeMap<u32, CfgWitnessPhysReg> = BTreeMap::new();
    for (idx, &v) in used_vregs.iter().enumerate() {
        vreg_to_reg.insert(v, ALLOC_POOL[idx]);
    }

    // Track callee-saved registers actually clobbered by our allocation.
    let mut saved_cs_slots: Vec<(CfgWitnessPhysReg, u32)> = Vec::new();
    for &cs in &CfgWitnessPhysReg::ALL_CALLEE_SAVED {
        if vreg_to_reg.values().any(|&r| r == cs) {
            let slot_idx = saved_cs_slots.len() as u32;
            saved_cs_slots.push((cs, slot_idx));
        }
    }

    // Optional hoisted-spill / split-edge reshape on loop 0.
    let mut hoisted_plan: Option<(u32, u32, u32, u32, BTreeSet<u32>)> = None;
    let mut num_slots = saved_cs_slots.len() as u32;
    if let (Some(hv), Some(lp)) = (hoisted_spill_vreg, mir.loops.first()) {
        if !vreg_to_reg.contains_key(&hv.0) {
            return Err(format!(
                "E_CFG_WITNESS_HOIST_VREG: hoisted vreg v{} not present in source CFG",
                hv.0
            ));
        }
        let body_set: BTreeSet<u32> = lp.body_blocks.iter().map(|b| b.0).collect();
        // Verify hoisted vreg is loop-invariant (never written inside body_blocks or header).
        let mut loop_all = body_set.clone();
        loop_all.insert(lp.header_block.0);
        for &sb_id in &loop_all {
            if let Some(sb) = source_cfg.blocks.get(sb_id as usize) {
                for op in &sb.ops {
                    let dst = match op {
                        CfgWitnessSrcOp::Const { dst, imm: _ }
                        | CfgWitnessSrcOp::Copy { dst, src: _ }
                        | CfgWitnessSrcOp::BinOp {
                            bin_op: _,
                            dst,
                            lhs: _,
                            rhs: _,
                        } => *dst,
                    };
                    if dst == hv.0 {
                        return Err(format!(
                            "E_CFG_WITNESS_HOIST_MUTATED: v{} is written inside loop block bb{sb_id}",
                            hv.0
                        ));
                    }
                }
            }
        }
        let hoist_slot = num_slots;
        num_slots += 1;
        hoisted_plan = Some((
            hv.0,
            hoist_slot,
            lp.header_block.0,
            lp.body_entry_block.0,
            body_set,
        ));
    }

    let peak_stack_bytes = num_slots
        .checked_mul(8)
        .ok_or_else(|| "E_CFG_WITNESS_STACK_OVERFLOW".to_string())?;

    // Target block layout:
    //   0: Inserted prologue (src_anchor = 0, rank = 1)
    //   1..=N: From(s) for each source block s in 0..N
    //   Optional N+1: Inserted hoisted-spill preheader (src_anchor = header, rank = 0)
    //   Optional N+2: Inserted split-edge reload block (src_anchor = body_entry, rank = 0)
    let src_count = source_cfg.blocks.len() as u32;
    let from_tgt_id = |s: u32| -> u32 { s + 1 };
    let preheader_tgt_id = hoisted_plan.as_ref().map(|_| src_count + 1);
    let split_reload_tgt_id = hoisted_plan.as_ref().map(|_| src_count + 2);

    let mut tgt_blocks: Vec<CfgWitnessTgtBlock> = Vec::new();
    let mut origins: Vec<CfgBlockOrigin> = Vec::new();

    // tBlk 0: Prologue (Origin::Inserted { src_anchor: 0, rank: 1 }).
    let mut prologue_ops = Vec::new();
    for &(cs_reg, slot_idx) in &saved_cs_slots {
        prologue_ops.push(CfgWitnessTgtOp::Spill {
            slot: slot_idx,
            src: cs_reg,
        });
    }
    for arg_idx in 0..source_cfg.arity {
        let src_abi = CfgWitnessPhysReg::ABI_ARG_REGS[arg_idx as usize];
        let dst_reg = vreg_to_reg[&arg_idx];
        if dst_reg != src_abi {
            prologue_ops.push(CfgWitnessTgtOp::MovReg {
                dst: dst_reg,
                src: src_abi,
            });
        }
    }
    tgt_blocks.push(CfgWitnessTgtBlock {
        ops: prologue_ops,
        term: CfgWitnessTgtTerm::Jmp {
            target: from_tgt_id(0),
        },
    });
    origins.push(CfgBlockOrigin::Inserted {
        src_anchor: 0,
        rank: 1,
    });

    // tBlk 1..=N: From(s) blocks.
    for (s_idx_usize, s_blk) in source_cfg.blocks.iter().enumerate() {
        let s_idx = s_idx_usize as u32;
        let in_hoisted_body = hoisted_plan
            .as_ref()
            .is_some_and(|(_, _, _, _, body_set)| body_set.contains(&s_idx));
        let reg_for_read = |v: u32| -> CfgWitnessPhysReg {
            if let Some((hv, _, _, _, _)) = hoisted_plan.as_ref() {
                if in_hoisted_body && v == *hv {
                    return CfgWitnessPhysReg::R8;
                }
            }
            vreg_to_reg[&v]
        };
        let mut ops = Vec::with_capacity(s_blk.ops.len());
        for sop in &s_blk.ops {
            match sop {
                CfgWitnessSrcOp::Const { dst, imm } => {
                    ops.push(CfgWitnessTgtOp::MovImm {
                        dst: vreg_to_reg[dst],
                        imm: *imm,
                    });
                }
                CfgWitnessSrcOp::Copy { dst, src } => {
                    ops.push(CfgWitnessTgtOp::MovReg {
                        dst: vreg_to_reg[dst],
                        src: reg_for_read(*src),
                    });
                }
                CfgWitnessSrcOp::BinOp {
                    bin_op,
                    dst,
                    lhs,
                    rhs,
                } => {
                    ops.push(CfgWitnessTgtOp::BinOp {
                        bin_op: *bin_op,
                        dst: vreg_to_reg[dst],
                        lhs: reg_for_read(*lhs),
                        rhs: reg_for_read(*rhs),
                    });
                }
            }
        }

        let map_edge_target = |dst_src: u32| -> u32 {
            if let Some((_, _, header, body_entry, body_set)) = hoisted_plan.as_ref() {
                if dst_src == *header && !body_set.contains(&s_idx) && s_idx != *header {
                    if let Some(pre_id) = preheader_tgt_id {
                        return pre_id;
                    }
                }
                if s_idx == *header && dst_src == *body_entry {
                    if let Some(split_id) = split_reload_tgt_id {
                        return split_id;
                    }
                }
            }
            from_tgt_id(dst_src)
        };

        let term = match &s_blk.term {
            CfgWitnessSrcTerm::Jmp { target } => CfgWitnessTgtTerm::Jmp {
                target: map_edge_target(*target),
            },
            CfgWitnessSrcTerm::Branch {
                cmp,
                lhs,
                rhs,
                then_blk,
                else_blk,
            } => CfgWitnessTgtTerm::Branch {
                cmp: *cmp,
                lhs: reg_for_read(*lhs),
                rhs: reg_for_read(*rhs),
                then_blk: map_edge_target(*then_blk),
                else_blk: map_edge_target(*else_blk),
            },
            CfgWitnessSrcTerm::Ret { val } => {
                let val_reg = reg_for_read(*val);
                if val_reg != CfgWitnessPhysReg::Rax {
                    ops.push(CfgWitnessTgtOp::MovReg {
                        dst: CfgWitnessPhysReg::Rax,
                        src: val_reg,
                    });
                }
                for &(cs_reg, slot_idx) in &saved_cs_slots {
                    ops.push(CfgWitnessTgtOp::Reload {
                        dst: cs_reg,
                        slot: slot_idx,
                    });
                }
                CfgWitnessTgtTerm::Ret
            }
        };

        tgt_blocks.push(CfgWitnessTgtBlock { ops, term });
        origins.push(CfgBlockOrigin::From { src_block: s_idx });
    }

    // Optional hoisted-spill preheader + split-edge reload inserted blocks.
    if let Some((hv, hoist_slot, header, body_entry, _)) = hoisted_plan {
        tgt_blocks.push(CfgWitnessTgtBlock {
            ops: vec![CfgWitnessTgtOp::Spill {
                slot: hoist_slot,
                src: vreg_to_reg[&hv],
            }],
            term: CfgWitnessTgtTerm::Jmp {
                target: from_tgt_id(header),
            },
        });
        origins.push(CfgBlockOrigin::Inserted {
            src_anchor: header,
            rank: 0,
        });

        tgt_blocks.push(CfgWitnessTgtBlock {
            ops: vec![CfgWitnessTgtOp::Reload {
                dst: CfgWitnessPhysReg::R8,
                slot: hoist_slot,
            }],
            term: CfgWitnessTgtTerm::Jmp {
                target: from_tgt_id(body_entry),
            },
        });
        origins.push(CfgBlockOrigin::Inserted {
            src_anchor: body_entry,
            rank: 0,
        });
    }

    let target_cfg = CfgWitnessTargetCfg {
        entry: 0,
        blocks: tgt_blocks,
    };

    // Bounded fixed-point dataflow intersection to derive exact per-block entry equations.
    let mut init_env: BTreeMap<CfgWitnessLoc, CfgWitnessValRef> = BTreeMap::new();
    for arg_idx in 0..source_cfg.arity {
        init_env.insert(
            CfgWitnessLoc::Reg {
                reg: CfgWitnessPhysReg::ABI_ARG_REGS[arg_idx as usize],
            },
            CfgWitnessValRef::SrcVar { var: arg_idx },
        );
    }
    for &cs in &CfgWitnessPhysReg::ALL_CALLEE_SAVED {
        init_env.insert(
            CfgWitnessLoc::Reg { reg: cs },
            CfgWitnessValRef::SavedCs { reg: cs },
        );
    }

    let n_tgt = target_cfg.blocks.len();
    let mut entry_envs: Vec<Option<BTreeMap<CfgWitnessLoc, CfgWitnessValRef>>> = vec![None; n_tgt];
    entry_envs[0] = Some(init_env);

    const MAX_FIXPOINT_ROUNDS: usize = 64;
    let mut converged = false;
    for _round in 0..MAX_FIXPOINT_ROUNDS {
        let mut changed = false;
        for t_idx in 0..n_tgt {
            let Some(ref cur_entry) = entry_envs[t_idx] else {
                continue;
            };
            let exit_env = match origins[t_idx] {
                CfgBlockOrigin::Inserted {
                    src_anchor: _,
                    rank: _,
                } => step_abs_env_inserted(cur_entry, &target_cfg.blocks[t_idx].ops, peak_stack_bytes)?,
                CfgBlockOrigin::From { src_block } => step_abs_env_from_src(
                    cur_entry,
                    &source_cfg.blocks[src_block as usize].ops,
                    &target_cfg.blocks[t_idx].ops,
                    peak_stack_bytes,
                )?,
            };
            let succs: Vec<usize> = match target_cfg.blocks[t_idx].term {
                CfgWitnessTgtTerm::Jmp { target } => vec![target as usize],
                CfgWitnessTgtTerm::Branch {
                    cmp: _,
                    lhs: _,
                    rhs: _,
                    then_blk,
                    else_blk,
                } => vec![then_blk as usize, else_blk as usize],
                CfgWitnessTgtTerm::Ret => Vec::new(),
            };
            for succ in succs {
                match &mut entry_envs[succ] {
                    None => {
                        entry_envs[succ] = Some(exit_env.clone());
                        changed = true;
                    }
                    Some(existing) => {
                        let before_len = existing.len();
                        existing.retain(|loc, val| exit_env.get(loc) == Some(val));
                        if existing.len() != before_len {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return Err("E_CFG_WITNESS_FIXPOINT: equation inference did not converge within 64 rounds".to_string());
    }

    let mut block_entries = Vec::with_capacity(n_tgt);
    for t_idx in 0..n_tgt {
        let env = entry_envs[t_idx].as_ref().ok_or_else(|| {
            format!("E_CFG_WITNESS_UNREACHABLE_BLOCK: target block tBlk {t_idx} unreachable from entry")
        })?;
        let entries: Vec<CfgWitnessLocEq> = env
            .iter()
            .map(|(&loc, &val)| CfgWitnessLocEq { loc, val })
            .collect();
        block_entries.push(CfgBlockEntryEquations {
            target_block: t_idx as u32,
            origin: origins[t_idx],
            entries,
        });
    }

    let witness_blake3 = compute_cfg_regalloc_witness_blake3(
        &mir.name,
        &mir.ssa_blake3,
        &source_cfg,
        &target_cfg,
        &origins,
        &block_entries,
        peak_stack_bytes,
    );

    Ok(CfgRegAllocWitnessData {
        schema: CFG_REGALLOC_WITNESS_SCHEMA,
        compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
        execution_admitted: false,
        fn_name: mir.name.clone(),
        ssa_blake3: mir.ssa_blake3.clone(),
        source_cfg,
        target_cfg,
        origins,
        block_entries,
        peak_stack_bytes,
        witness_blake3,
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

    const SPLIT_LOOP_MIR_KERNEL: &str = r#"
fn split_loop_mix(%n: i64, %seed: i64) -> i64 {
  let mut %acc = 0
  for %i in 0..%n {
    %acc = i64.add %acc, %seed
    %acc = i64.xor %acc, %i
  }
  ret %acc
}
"#;

    fn render_lean_phys_reg(r: CfgWitnessPhysReg) -> &'static str {
        match r {
            CfgWitnessPhysReg::Rax => ".rax",
            CfgWitnessPhysReg::Rcx => ".rcx",
            CfgWitnessPhysReg::Rdx => ".rdx",
            CfgWitnessPhysReg::Rbx => ".rbx",
            CfgWitnessPhysReg::Rsi => ".rsi",
            CfgWitnessPhysReg::Rdi => ".rdi",
            CfgWitnessPhysReg::R8 => ".r8",
            CfgWitnessPhysReg::R9 => ".r9",
            CfgWitnessPhysReg::R10 => ".r10",
            CfgWitnessPhysReg::R11 => ".r11",
            CfgWitnessPhysReg::R12 => ".r12",
            CfgWitnessPhysReg::R13 => ".r13",
            CfgWitnessPhysReg::R14 => ".r14",
            CfgWitnessPhysReg::R15 => ".r15",
        }
    }

    fn render_lean_bin_op(op: CfgWitnessBinOp) -> &'static str {
        match op {
            CfgWitnessBinOp::Add => ".add",
            CfgWitnessBinOp::Sub => ".sub",
            CfgWitnessBinOp::Mul => ".mul",
            CfgWitnessBinOp::BitAnd => ".bitAnd",
            CfgWitnessBinOp::BitOr => ".bitOr",
            CfgWitnessBinOp::BitXor => ".bitXor",
            CfgWitnessBinOp::Shl => ".shl",
            CfgWitnessBinOp::Shr => ".shr",
        }
    }

    fn render_lean_cmp_op(op: CfgWitnessCmpOp) -> &'static str {
        match op {
            CfgWitnessCmpOp::Eq => ".eq",
            CfgWitnessCmpOp::Ne => ".ne",
            CfgWitnessCmpOp::Ult => ".ult",
            CfgWitnessCmpOp::Ule => ".ule",
        }
    }

    fn render_lean_loc(loc: CfgWitnessLoc) -> String {
        match loc {
            CfgWitnessLoc::Reg { reg } => format!(".reg {}", render_lean_phys_reg(reg)),
            CfgWitnessLoc::Slot { idx } => format!(".slot {idx}"),
        }
    }

    fn render_lean_val_ref(val: CfgWitnessValRef) -> String {
        match val {
            CfgWitnessValRef::SrcVar { var } => format!(".srcVar {var}"),
            CfgWitnessValRef::SavedCs { reg } => format!(".savedCs {}", render_lean_phys_reg(reg)),
            CfgWitnessValRef::ConstVal { imm } => format!(".constVal {imm}"),
        }
    }

    fn render_lean_source_cfg(src: &CfgWitnessSourceCfg) -> String {
        let mut blks = Vec::with_capacity(src.blocks.len());
        for b in &src.blocks {
            let ops: Vec<String> = b
                .ops
                .iter()
                .map(|op| match op {
                    CfgWitnessSrcOp::Const { dst, imm } => format!(".const {dst} {imm}"),
                    CfgWitnessSrcOp::Copy { dst, src } => format!(".copy {dst} {src}"),
                    CfgWitnessSrcOp::BinOp {
                        bin_op,
                        dst,
                        lhs,
                        rhs,
                    } => format!(
                        ".binOp {} {dst} {lhs} {rhs}",
                        render_lean_bin_op(*bin_op)
                    ),
                })
                .collect();
            let term = match b.term {
                CfgWitnessSrcTerm::Jmp { target } => format!(".jmp {target}"),
                CfgWitnessSrcTerm::Branch {
                    cmp,
                    lhs,
                    rhs,
                    then_blk,
                    else_blk,
                } => format!(
                    ".branch {} {lhs} {rhs} {then_blk} {else_blk}",
                    render_lean_cmp_op(cmp)
                ),
                CfgWitnessSrcTerm::Ret { val } => format!(".ret {val}"),
            };
            blks.push(format!("{{ ops := [{}], term := {term} }}", ops.join(", ")));
        }
        format!(
            "{{ arity := {}, entry := {}, blocks := [{}] }}",
            src.arity,
            src.entry,
            blks.join(", ")
        )
    }

    fn render_lean_target_cfg(tgt: &CfgWitnessTargetCfg) -> String {
        let mut blks = Vec::with_capacity(tgt.blocks.len());
        for b in &tgt.blocks {
            let ops: Vec<String> = b
                .ops
                .iter()
                .map(|op| match op {
                    CfgWitnessTgtOp::MovReg { dst, src } => format!(
                        ".movReg {} {}",
                        render_lean_phys_reg(*dst),
                        render_lean_phys_reg(*src)
                    ),
                    CfgWitnessTgtOp::MovImm { dst, imm } => {
                        format!(".movImm {} {imm}", render_lean_phys_reg(*dst))
                    }
                    CfgWitnessTgtOp::Spill { slot, src } => {
                        format!(".spill {slot} {}", render_lean_phys_reg(*src))
                    }
                    CfgWitnessTgtOp::Reload { dst, slot } => {
                        format!(".reload {} {slot}", render_lean_phys_reg(*dst))
                    }
                    CfgWitnessTgtOp::BinOp {
                        bin_op,
                        dst,
                        lhs,
                        rhs,
                    } => format!(
                        ".binOp {} {} {} {}",
                        render_lean_bin_op(*bin_op),
                        render_lean_phys_reg(*dst),
                        render_lean_phys_reg(*lhs),
                        render_lean_phys_reg(*rhs)
                    ),
                })
                .collect();
            let term = match b.term {
                CfgWitnessTgtTerm::Jmp { target } => format!(".jmp {target}"),
                CfgWitnessTgtTerm::Branch {
                    cmp,
                    lhs,
                    rhs,
                    then_blk,
                    else_blk,
                } => format!(
                    ".branch {} {} {} {then_blk} {else_blk}",
                    render_lean_cmp_op(cmp),
                    render_lean_phys_reg(lhs),
                    render_lean_phys_reg(rhs)
                ),
                CfgWitnessTgtTerm::Ret => ".ret".to_string(),
            };
            blks.push(format!("{{ ops := [{}], term := {term} }}", ops.join(", ")));
        }
        format!("{{ entry := {}, blocks := [{}] }}", tgt.entry, blks.join(", "))
    }

    fn render_lean_reshape_witness(origins: &[CfgBlockOrigin]) -> String {
        let items: Vec<String> = origins
            .iter()
            .map(|o| match o {
                CfgBlockOrigin::From { src_block } => format!(".fromSrc {src_block}"),
                CfgBlockOrigin::Inserted { src_anchor, rank } => {
                    format!(".inserted {src_anchor} {rank}")
                }
            })
            .collect();
        format!("{{ origins := [{}] }}", items.join(", "))
    }

    fn render_lean_regalloc_witness(
        entries: &[CfgBlockEntryEquations],
        peak_stack_bytes: u32,
    ) -> String {
        let blks: Vec<String> = entries
            .iter()
            .map(|be| {
                let eqs: Vec<String> = be
                    .entries
                    .iter()
                    .map(|eq| {
                        format!(
                            "{{ loc := {}, val := {} }}",
                            render_lean_loc(eq.loc),
                            render_lean_val_ref(eq.val)
                        )
                    })
                    .collect();
                format!("[{}]", eqs.join(", "))
            })
            .collect();
        format!(
            "{{ peakStackBytes := {peak_stack_bytes}, blockEntries := [{}] }}",
            blks.join(", ")
        )
    }

    fn resolve_pinned_lean_bin_for_test(repo_root: &std::path::Path) -> std::path::PathBuf {
        if let Ok(env_bin) = std::env::var("NOBLE_LEAN") {
            let p = std::path::PathBuf::from(env_bin);
            if p.is_file() {
                return p;
            }
        }
        let pins_path = repo_root.join("pins/verifier-toolchain.json");
        let pins_raw = std::fs::read_to_string(&pins_path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", pins_path.display()));
        let pins_json: serde_json::Value = serde_json::from_str(&pins_raw)
            .unwrap_or_else(|e| panic!("invalid JSON in {}: {e}", pins_path.display()));
        let bin_str = pins_json
            .get("default_lean_bin")
            .and_then(|v| v.as_str())
            .expect("pins/verifier-toolchain.json missing default_lean_bin");
        std::path::PathBuf::from(bin_str)
    }

    #[test]
    fn cfg_regalloc_witness_data_only_emission_from_split_loop_mir() {
        let empty_callees = noble_ssa::nssa_call_ir::CalleeRegistry::with_builtin_proved_kernels();
        let prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(
            SPLIT_LOOP_MIR_KERNEL,
            &empty_callees,
        )
            .unwrap_or_else(|e| panic!("parse failed: {}", e.message));
        let mir = MirFunc::from_store_world_program(&prog).expect("MIR lowering must succeed");
        let seed_vreg = VReg(1);
        let witness = emit_cfg_regalloc_witness_from_mir(&mir, Some(seed_vreg))
            .expect("data-only CFG+RegAlloc witness emission must succeed");

        assert_eq!(witness.schema, CFG_REGALLOC_WITNESS_SCHEMA);
        assert_eq!(witness.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
        assert!(!witness.execution_admitted);
        assert_eq!(witness.fn_name, "split_loop_mix");
        assert_eq!(witness.witness_blake3.len(), 64);
        assert_eq!(witness.origins.len(), witness.target_cfg.blocks.len());
        assert_eq!(witness.block_entries.len(), witness.target_cfg.blocks.len());

        let inserted_count = witness
            .origins
            .iter()
            .filter(|o| matches!(o, CfgBlockOrigin::Inserted { .. }))
            .count();
        let from_count = witness
            .origins
            .iter()
            .filter(|o| matches!(o, CfgBlockOrigin::From { .. }))
            .count();
        assert_eq!(
            inserted_count, 3,
            "expected 3 Inserted blocks (prologue + hoisted-spill preheader + split-edge reload)"
        );
        assert_eq!(from_count, witness.source_cfg.blocks.len());
        assert!(
            witness.peak_stack_bytes >= 16 && witness.peak_stack_bytes % 8 == 0,
            "peak_stack_bytes must cover callee-saved slots + hoisted spill slot"
        );

        // Determinism check: identical emission produces byte-identical BLAKE3 digest.
        let witness2 = emit_cfg_regalloc_witness_from_mir(&mir, Some(seed_vreg))
            .expect("second emission must succeed");
        assert_eq!(witness, witness2);

        // Data-only check: serialized JSON contains zero Lean proof syntax/tactics.
        let rendered_json = serde_json::to_string(&witness).expect("JSON serialize");
        for forbidden in ["theorem ", "by decide", "sorry", "Lean.", "validate_cfg_regalloc_sound"] {
            assert!(
                !rendered_json.contains(forbidden),
                "data-only witness JSON must not contain `{forbidden}`"
            );
        }

        // Fail-closed negative check: hoisting a loop-mutated vreg (`%acc` = `mir.ret_vreg`) MUST fail.
        let mutated_err = emit_cfg_regalloc_witness_from_mir(&mir, Some(mir.ret_vreg))
            .expect_err("hoisting mutated loop variable must fail closed");
        assert!(
            mutated_err.contains("E_CFG_WITNESS_HOIST_MUTATED"),
            "unexpected error: {mutated_err}"
        );
    }

    #[test]
    fn cfg_regalloc_witness_live_lean_435_positive_and_tamper_fail_closed() {
        let empty_callees = noble_ssa::nssa_call_ir::CalleeRegistry::with_builtin_proved_kernels();
        let prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(
            SPLIT_LOOP_MIR_KERNEL,
            &empty_callees,
        )
            .unwrap_or_else(|e| panic!("parse failed: {}", e.message));
        let mir = MirFunc::from_store_world_program(&prog).expect("MIR lowering must succeed");
        let witness = emit_cfg_regalloc_witness_from_mir(&mir, Some(VReg(1)))
            .expect("split-loop witness emission must succeed");

        let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let repo_root = manifest_dir
            .parent()
            .and_then(|p| p.parent())
            .expect("repo root from CARGO_MANIFEST_DIR");
        let lean_bin = resolve_pinned_lean_bin_for_test(repo_root);
        assert!(
            lean_bin.is_file(),
            "pinned Lean 4.35 binary missing at {}",
            lean_bin.display()
        );

        let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
        let validator_lean = proofs_dir.join("NobleCfgRegAllocValid.lean");
        assert!(
            validator_lean.is_file(),
            "validator Lean module missing at {}",
            validator_lean.display()
        );

        let unique_tag = format!(
            "noble-cfg-ra-live-lean-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        );
        let tmp_dir = std::env::temp_dir().join(unique_tag);
        std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

        let test_result = (|| -> Result<(), String> {
            // 1. Compile NobleCfgRegAllocValid.lean into tmp_dir (NEVER inside proofs_dir!).
            let olean_out = tmp_dir.join("NobleCfgRegAllocValid.olean");
            let compile_out = std::process::Command::new(&lean_bin)
                .arg("-o")
                .arg(&olean_out)
                .arg("-R")
                .arg(&proofs_dir)
                .arg(&validator_lean)
                .env("LEAN_PATH", &tmp_dir)
                .output()
                .map_err(|e| format!("failed spawning lean compile: {e}"))?;
            if !compile_out.status.success() {
                return Err(format!(
                    "Lean compile of NobleCfgRegAllocValid failed:\n{}{}",
                    String::from_utf8_lossy(&compile_out.stdout),
                    String::from_utf8_lossy(&compile_out.stderr)
                ));
            }

            // Locate the preheader (spill), split-edge (reload), and exit (ret) blocks.
            let preheader_idx = witness
                .target_cfg
                .blocks
                .iter()
                .enumerate()
                .find(|(idx, b)| {
                    *idx > 0
                        && matches!(witness.origins[*idx], CfgBlockOrigin::Inserted { .. })
                        && b.ops
                            .iter()
                            .any(|op| matches!(op, CfgWitnessTgtOp::Spill { .. }))
                })
                .map(|(i, _)| i)
                .ok_or_else(|| "missing hoisted-spill preheader block".to_string())?;
            let split_reload_idx = witness
                .target_cfg
                .blocks
                .iter()
                .enumerate()
                .find(|(idx, b)| {
                    *idx > 0
                        && matches!(witness.origins[*idx], CfgBlockOrigin::Inserted { .. })
                        && b.ops
                            .iter()
                            .any(|op| matches!(op, CfgWitnessTgtOp::Reload { .. }))
                })
                .map(|(i, _)| i)
                .ok_or_else(|| "missing split-edge reload block".to_string())?;
            let ret_idx = witness
                .target_cfg
                .blocks
                .iter()
                .enumerate()
                .find(|(_, b)| matches!(b.term, CfgWitnessTgtTerm::Ret))
                .map(|(i, _)| i)
                .ok_or_else(|| "missing returning target block".to_string())?;

            // Build 5 tampered witnesses from the real emitted witness.
            // Tamper 1: forged entry equation at block 0 (`rax = srcVar 0`).
            let mut forged_entries = witness.block_entries.clone();
            forged_entries[0].entries.push(CfgWitnessLocEq {
                loc: CfgWitnessLoc::Reg {
                    reg: CfgWitnessPhysReg::Rax,
                },
                val: CfgWitnessValRef::SrcVar { var: 0 },
            });

            // Tamper 2: clobber live loop register (`rbx`) across the split-edge block.
            let mut clobbered_split_tgt = witness.target_cfg.clone();
            clobbered_split_tgt.blocks[split_reload_idx]
                .ops
                .push(CfgWitnessTgtOp::MovImm {
                    dst: CfgWitnessPhysReg::Rbx,
                    imm: 0xdead_beef,
                });

            // Tamper 3: remove hoisted spill in preheader -> uninitialized stack reload from arbitrary stackMem0.
            let mut uninit_spill_tgt = witness.target_cfg.clone();
            uninit_spill_tgt.blocks[preheader_idx].ops.clear();

            // Tamper 4: shrink peak_stack_bytes by 8 so the highest spill slot exceeds peak_stack_bytes.
            let shrunk_peak = witness.peak_stack_bytes.saturating_sub(8);

            // Tamper 5: drop callee-saved reloads in the returning block.
            let mut clobbered_cs_tgt = witness.target_cfg.clone();
            clobbered_cs_tgt.blocks[ret_idx]
                .ops
                .retain(|op| !matches!(op, CfgWitnessTgtOp::Reload { .. }));

            let harness_src = format!(
                r#"import NobleCfgRegAllocValid
open NobleCfgRegAllocValid

def emittedSrc : SourceCfg := {src_cfg}
def emittedTgt : TargetCfg := {tgt_cfg}
def emittedCfgW : CfgReshapeWitness := {cfg_w}
def emittedRaW : RegAllocEntriesWitness := {ra_w}

theorem live_emitted_split_loop_valid :
    validateCfgRegAlloc emittedSrc emittedTgt emittedCfgW emittedRaW = true := by
  decide

theorem live_emitted_split_loop_sound
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch emittedSrc.arity args initRegs)
    (srcFuel : Nat) (retVal : UInt64)
    (hSrc : execSourceCfg emittedSrc args srcFuel = some retVal) :
    ∃ tgtFuel res,
      execTargetCfg emittedTgt initRegs stackMem0 tgtFuel = some res ∧
      res.retVal = retVal ∧
      calleeSavedPreserved initRegs res.finalRegs ∧
      res.maxStackBytes ≤ {peak_stack} :=
  validate_cfg_regalloc_sound emittedSrc emittedTgt emittedCfgW emittedRaW
    live_emitted_split_loop_valid args initRegs stackMem0 hArgs srcFuel retVal hSrc

def tamperedForgedRaW : RegAllocEntriesWitness := {forged_ra_w}
theorem live_tamper1_forged_entry_rejected :
    validateCfgRegAlloc emittedSrc emittedTgt emittedCfgW tamperedForgedRaW = false := by
  decide

def tamperedClobberSplitTgt : TargetCfg := {clobber_split_tgt}
theorem live_tamper2_clobber_split_rejected :
    validateCfgRegAlloc emittedSrc tamperedClobberSplitTgt emittedCfgW emittedRaW = false := by
  decide

def tamperedUninitSpillTgt : TargetCfg := {uninit_spill_tgt}
theorem live_tamper3_uninit_stack_reload_rejected :
    validateCfgRegAlloc emittedSrc tamperedUninitSpillTgt emittedCfgW emittedRaW = false := by
  decide

def tamperedShrunkPeakRaW : RegAllocEntriesWitness := {shrunk_ra_w}
theorem live_tamper4_exceeded_peak_stack_rejected :
    validateCfgRegAlloc emittedSrc emittedTgt emittedCfgW tamperedShrunkPeakRaW = false := by
  decide

def tamperedClobberCsTgt : TargetCfg := {clobber_cs_tgt}
theorem live_tamper5_callee_saved_clobber_rejected :
    validateCfgRegAlloc emittedSrc tamperedClobberCsTgt emittedCfgW emittedRaW = false := by
  decide
"#,
                src_cfg = render_lean_source_cfg(&witness.source_cfg),
                tgt_cfg = render_lean_target_cfg(&witness.target_cfg),
                cfg_w = render_lean_reshape_witness(&witness.origins),
                ra_w = render_lean_regalloc_witness(
                    &witness.block_entries,
                    witness.peak_stack_bytes
                ),
                peak_stack = witness.peak_stack_bytes,
                forged_ra_w = render_lean_regalloc_witness(
                    &forged_entries,
                    witness.peak_stack_bytes
                ),
                clobber_split_tgt = render_lean_target_cfg(&clobbered_split_tgt),
                uninit_spill_tgt = render_lean_target_cfg(&uninit_spill_tgt),
                shrunk_ra_w = render_lean_regalloc_witness(&witness.block_entries, shrunk_peak),
                clobber_cs_tgt = render_lean_target_cfg(&clobbered_cs_tgt),
            );

            let harness_path = tmp_dir.join("CheckEmittedSplitLoop.lean");
            std::fs::write(&harness_path, harness_src)
                .map_err(|e| format!("failed writing harness: {e}"))?;

            let check_out = std::process::Command::new(&lean_bin)
                .arg(&harness_path)
                .env("LEAN_PATH", &tmp_dir)
                .output()
                .map_err(|e| format!("failed spawning lean check: {e}"))?;
            if !check_out.status.success() {
                return Err(format!(
                    "Live Lean 4.35 check of emitted split-loop witness failed:\n{}{}",
                    String::from_utf8_lossy(&check_out.stdout),
                    String::from_utf8_lossy(&check_out.stderr)
                ));
            }
            Ok(())
        })();

        let _ = std::fs::remove_dir_all(&tmp_dir);
        test_result.expect("live Lean 4.35 split-loop witness integration test must pass");
    }
}
