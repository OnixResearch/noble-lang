#![forbid(unsafe_code)]
//! Trusted consumer-owned Register-Allocated `StoreWorld` PCC verifier & Lean renderer.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, BuiltinCalleeKind, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, resolve_and_validate_builtin_callee, StoreWidth,
    StoreWorldCalleeOrigin, StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldSsaProgram,
    StoreWorldStmt, UnifiedStoreWorldCallee,
};
use noble_ssa::os_roles::{
    OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitProductionSpec,
    PortableSwContract, SwImportId,
};
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_store_world::{
    emit_builtin_linked_callee_entry, emit_lean_list_mem_proof, emit_sw_child_prog_pre_bytes,
    emit_sw_child_res_and_binding, emit_sw_pre_map_sound_body, fmt_lean_sw_entry_pre,
    fmt_lean_sw_stmt, format_lean_byte_chunks, resolve_sw_grandchild, validate_callee_store_pin,
    AdmittedStoreWorldCalleeOlean, AuthenticatedSwCalleeBinding, CanonicalStoreWorldCalleeIds,
};

pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";
pub const REGALLOC_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-map/v1";
pub const PCC_REGALLOC_STMT_DOMAIN: &str = "noble-pcc-regalloc-stmt/v1";
pub const PCC_REGALLOC_LINKED_STMT_DOMAIN: &str = "noble-pcc-regalloc-linked-stmt/v1";
pub const PINNED_REGALLOC_SEMANTICS_BLAKE3: &str =
    "50e00d5978c9dcb1f43b568d1b9ecb51e7ba4b577eab14aeccdb3d457f2b1712";
pub const PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3: &str =
    "8c34e3abfaea0ec0c8ee1d94073fc42e9e2832d3b9b2093d02909136e5b86234";
pub const REGALLOC_LEAN_CHUNK_BYTES: usize = 32;
pub const DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 300_000;
pub const ALLOCATABLE_REG_NAMES: &[&str] =
    &["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"];
const CALLEE_SAVED_ALLOC_REGS: &[&str] = &["rbx", "r12", "r13", "r14", "r15"];
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";

fn ra_err(code: &'static str, msg: impl Into<String>) -> PccElfError { PccElfError::new(code, msg) }
fn invalid_alloc(msg: impl Into<String>) -> PccElfError { ra_err("E_PCC_REGALLOC_ALLOC_MAP_INVALID", msg) }

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RegallocAllocSlotLoc {
    Reg { reg: String },
    Spill { disp8: u32, fits_disp8: bool },
    Const { value: u64 },
    FusedCond,
    Dead,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocAllocSlotEntry {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocAllocSlotLoc,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocAllocMapInput {
    pub schema: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub slot_locations: Vec<RegallocAllocSlotEntry>,
    pub callee_saved_pushed: Vec<String>,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub reg_pool: Vec<String>,
    pub regs_allocated: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub dead_slots: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeSelectorKindInput { SwImportId, RawTextBlake3 }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LeanGpr { R8, R9, R10, R11, Rbx, R12, R13, R14, R15 }

impl LeanGpr {
    pub fn parse_allocatable(name: &str) -> Option<Self> {
        match name {
            "r8" => Some(Self::R8), "r9" => Some(Self::R9), "r10" => Some(Self::R10),
            "r11" => Some(Self::R11), "rbx" => Some(Self::Rbx), "r12" => Some(Self::R12),
            "r13" => Some(Self::R13), "r14" => Some(Self::R14), "r15" => Some(Self::R15),
            _ => None,
        }
    }
    pub const fn lean_ident(self) -> &'static str {
        match self {
            Self::R8 => ".r8", Self::R9 => ".r9", Self::R10 => ".r10", Self::R11 => ".r11",
            Self::Rbx => ".rbx", Self::R12 => ".r12", Self::R13 => ".r13",
            Self::R14 => ".r14", Self::R15 => ".r15",
        }
    }
    pub const fn is_callee_saved(self) -> bool {
        matches!(self, Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15)
    }
    pub const fn is_ext(self) -> bool { !matches!(self, Self::Rbx) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanSlotLoc { Reg(LeanGpr), Spill(u32) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanLinkedSlotLoc { Reg(LeanGpr), Spill(u32), Const(u64) }

/// Private-constructor proof witness for a single-read authenticated `StoreWorldCalleeStore`.
#[derive(Clone, Debug)]
pub struct CheckedCalleeStoreSnapshot {
    store: StoreWorldCalleeStore,
    store_blake3: String,
    pinned: bool,
}

impl CheckedCalleeStoreSnapshot {
    pub fn store(&self) -> &StoreWorldCalleeStore { &self.store }
    pub fn blake3(&self) -> &str { &self.store_blake3 }
    pub fn is_pinned(&self) -> bool { self.pinned }
}

/// Load ONE single-read authenticated `StoreWorldCalleeStore` snapshot BEFORE `.nssa` parsing.
pub fn load_and_authenticate_callee_store_snapshot(
    callee_store_path: Option<&Path>,
    expected_callee_store_blake3: Option<&str>,
    require_pinned_store: bool,
    is_release_custody: bool,
) -> Result<Option<CheckedCalleeStoreSnapshot>, PccElfError> {
    let loaded = match callee_store_path {
        Some(path) => {
            let (store, b3) = StoreWorldCalleeStore::load_from_path_with_blake3(path)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            Some((store, b3))
        }
        None => None,
    };
    validate_callee_store_pin(
        loaded.as_ref().map(|(_, b3)| b3.as_str()),
        expected_callee_store_blake3,
        require_pinned_store || is_release_custody,
        false,
    )?;
    Ok(loaded.map(|(store, store_blake3)| CheckedCalleeStoreSnapshot {
        store,
        store_blake3,
        pinned: expected_callee_store_blake3.is_some(),
    }))
}

#[derive(Clone, Debug)]
pub enum VerifiedLinkedCalleeKind {
    BuiltinFnv1a { raw_text_blake3: String },
    StackStoreWorld {
        binding: Box<AuthenticatedSwCalleeBinding>,
        selector_kind: RegallocCalleeSelectorKindInput,
        call_site_hash: String,
    },
}

#[derive(Clone, Debug)]
pub struct VerifiedLinkedRegallocCallee {
    pub callee_idx: usize,
    pub target_offset: usize,
    pub static_stack_bytes: usize,
    pub kind: VerifiedLinkedCalleeKind,
}

#[derive(Clone, Debug)]
pub struct ValidatedLinkedRegallocPlan {
    arg_count: usize,
    num_slots: usize,
    slot_locs: Vec<LeanLinkedSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
    static_stack_bound_bytes: usize,
    caller_text_len: usize,
    whole_linked_text_len: usize,
    callees: Vec<VerifiedLinkedRegallocCallee>,
    admitted_sw_oleans: Vec<AdmittedStoreWorldCalleeOlean>,
}

impl ValidatedLinkedRegallocPlan {
    #[doc(hidden)]
    pub fn from_validated_parts(
        arg_count: usize, num_slots: usize, slot_locs: Vec<LeanLinkedSlotLoc>,
        saved_callee_regs: Vec<LeanGpr>, frame_bytes: usize, static_stack_bound_bytes: usize,
        caller_text_len: usize, whole_linked_text_len: usize,
        callees: Vec<VerifiedLinkedRegallocCallee>,
        admitted_sw_oleans: Vec<AdmittedStoreWorldCalleeOlean>,
    ) -> Self {
        Self {
            arg_count, num_slots, slot_locs, saved_callee_regs, frame_bytes,
            static_stack_bound_bytes, caller_text_len, whole_linked_text_len,
            callees, admitted_sw_oleans,
        }
    }
    pub fn frame_bytes(&self) -> usize { self.frame_bytes }
    pub fn static_stack_bound_bytes(&self) -> usize { self.static_stack_bound_bytes }
    pub fn caller_text_len(&self) -> usize { self.caller_text_len }
    pub fn whole_linked_text_len(&self) -> usize { self.whole_linked_text_len }
    pub fn callees(&self) -> &[VerifiedLinkedRegallocCallee] { &self.callees }
    pub fn admitted_sw_oleans(&self) -> &[AdmittedStoreWorldCalleeOlean] { &self.admitted_sw_oleans }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenderedTransitiveChildMeta {
    StoreWorld { lean_callee_fn: String, target_offset: usize },
    BuiltinFnv1a { target_offset: usize, raw_text_blake3: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenderedDirectCalleeMeta {
    StackStoreWorld { lean_callee_fn: String, target_offset: usize, retag_hash: Option<String> },
    BuiltinFnv1a { target_offset: usize, raw_text_blake3: String },
}

#[derive(Clone, Debug)]
pub struct RenderedChildBindingMeta {
    pub(crate) tag: String,
    pub(crate) binding_theorem: String,
    pub(crate) lean_callee_fn: String,
    pub target_offset: usize,
    pub(crate) raw_text_blake3: String,
    pub(crate) arity: usize,
    pub(crate) text_bytes: Vec<u8>,
    pub(crate) transitive_children: Vec<RenderedTransitiveChildMeta>,
}

#[derive(Clone, Debug)]
pub struct RenderedRegallocLinkedModule {
    pub mod_name: String,
    pub lean_source: String,
    pub stmt_blake3: String,
    pub child_bindings: Vec<RenderedChildBindingMeta>,
    pub direct_callees: Vec<RenderedDirectCalleeMeta>,
    pub print_axioms_targets: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerRegAllocPlan {
    slot_locs: Vec<LeanSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
}

impl ConsumerRegAllocPlan {
    pub fn frame_bytes(&self) -> usize { self.frame_bytes }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LeanRegAllocStmt {
    Nop,
    SetConst { dst: usize, imm: u64 },
    Copy { dst: usize, src: usize },
    BinOp { op: ScalarBinOp, dst: usize, lhs: usize, rhs: usize },
    BinOpImm { op: ScalarBinOp, dst: usize, lhs: usize, imm: u64 },
    Load64 { dst: usize, base: usize, idx: usize },
    Store64 { base: usize, idx: usize, val: usize },
    IfNz { cond: usize, then_body: Box<LeanRegAllocStmt>, else_body: Box<LeanRegAllocStmt> },
    ForLoop { count_slot: usize, iter_slot: usize, body: Box<LeanRegAllocStmt> },
    Seq(Box<LeanRegAllocStmt>, Box<LeanRegAllocStmt>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerRegAllocProg {
    num_slots: usize,
    body: LeanRegAllocStmt,
    ret_slot: usize,
}

impl ConsumerRegAllocProg {
    pub fn num_slots(&self) -> usize { self.num_slots }
    pub fn ret_slot(&self) -> usize { self.ret_slot }
}

pub struct SlotAccessAudit {
    reads: Vec<usize>,
    writes: Vec<usize>,
    written_in_cf: Vec<bool>,
    top_level_const: Vec<Option<u64>>,
    read_before_const_def: Vec<bool>,
}

impl SlotAccessAudit {
    pub fn audit(prog: &StoreWorldSsaProgram) -> Self {
        let n = prog.num_slots();
        let mut s = Self {
            reads: vec![0; n], writes: vec![0; n], written_in_cf: vec![false; n],
            top_level_const: vec![None; n], read_before_const_def: vec![false; n],
        };
        for slot in 0..4.min(n) { s.writes[slot] = 1; }
        s.walk(prog.body(), false);
        if prog.ret_slot() < n { s.reads[prog.ret_slot()] += 1; }
        s
    }

    fn note_read(&mut self, slot: usize) {
        if slot < self.reads.len() {
            if self.top_level_const[slot].is_none() { self.read_before_const_def[slot] = true; }
            self.reads[slot] += 1;
        }
    }

    fn note_write(&mut self, slot: usize, in_cf: bool) {
        if slot < self.writes.len() {
            self.writes[slot] += 1;
            if in_cf { self.written_in_cf[slot] = true; }
        }
    }

    fn walk(&mut self, stmt: &StoreWorldStmt, in_cf: bool) {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => {
                self.note_write(*dst, in_cf);
                if !in_cf && *dst < self.top_level_const.len() && self.writes[*dst] == 1 {
                    self.top_level_const[*dst] = Some(*imm);
                }
            }
            StoreWorldStmt::Copy { dst, src } => { self.note_read(*src); self.note_write(*dst, in_cf); }
            StoreWorldStmt::BinOp { op: _, dst, lhs, rhs } => {
                self.note_read(*lhs); self.note_read(*rhs); self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::Load { rc: _, width: _, dst, base, idx }
            | StoreWorldStmt::LoadBE { rc: _, width: _, dst, base, idx } => {
                self.note_read(*base); self.note_read(*idx); self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::Store { rc: _, width: _, base, idx, val }
            | StoreWorldStmt::StoreBE { rc: _, width: _, base, idx, val } => {
                self.note_read(*base); self.note_read(*idx); self.note_read(*val);
            }
            StoreWorldStmt::Call { callee_idx: _, callee_hash: _, dst, args }
            | StoreWorldStmt::CallSW { callee_idx: _, callee_hash: _, dst, args } => {
                for &a in args { self.note_read(a); }
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::IfNz { cond, then_body, else_body } => {
                self.note_read(*cond); self.walk(then_body, true); self.walk(else_body, true);
            }
            StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
                self.note_read(*count_slot); self.note_read(*iter_slot);
                self.note_write(*iter_slot, true); self.walk(body, true);
            }
            StoreWorldStmt::Pair(a, b) => { self.walk(a, in_cf); self.walk(b, in_cf); }
        }
    }
}

enum SlotResolution { Materialized(usize), Const(u64), Dead }

fn is_commutative_alu(op: ScalarBinOp) -> bool {
    matches!(op, ScalarBinOp::Add | ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor)
}

fn simplify_seq(a: LeanRegAllocStmt, b: LeanRegAllocStmt) -> LeanRegAllocStmt {
    match (a, b) {
        (LeanRegAllocStmt::Nop, x) | (x, LeanRegAllocStmt::Nop) => x,
        (x, y) => LeanRegAllocStmt::Seq(Box::new(x), Box::new(y)),
    }
}

fn lower_stmt_for_validator(
    stmt: &StoreWorldStmt,
    resolutions: &[SlotResolution],
) -> Result<LeanRegAllocStmt, PccElfError> {
    let get_res = |slot: usize| {
        resolutions.get(slot).ok_or_else(|| invalid_alloc(format!("slot {slot} out of bounds for alloc-map")))
    };
    let require_mat = |slot: usize, role: &str| match get_res(slot)? {
        SlotResolution::Materialized(idx) => Ok(*idx),
        SlotResolution::Const(_) => Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_OP",
            format!("{role} slot {slot} is const-folded in a position requiring a materialized slot"))),
        SlotResolution::Dead => Err(invalid_alloc(format!("{role} slot {slot} is marked Dead but referenced in `.nssa`"))),
    };

    match stmt {
        StoreWorldStmt::Nop => Ok(LeanRegAllocStmt::Nop),
        StoreWorldStmt::SetConst { dst, imm } => match get_res(*dst)? {
            SlotResolution::Const(c) if *c == *imm => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(c) => Err(invalid_alloc(
                format!("alloc-map claims const slot {dst} = {c}, but `.nssa` sets it to {imm}"))),
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Materialized(dst) => Ok(LeanRegAllocStmt::SetConst { dst: *dst, imm: *imm }),
        },
        StoreWorldStmt::Copy { dst, src } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(invalid_alloc(format!("copy destination slot {dst} cannot be const-folded"))),
            SlotResolution::Materialized(dst) => match get_res(*src)? {
                SlotResolution::Materialized(src) => Ok(LeanRegAllocStmt::Copy { dst: *dst, src: *src }),
                SlotResolution::Const(imm) => Ok(LeanRegAllocStmt::SetConst { dst: *dst, imm: *imm }),
                SlotResolution::Dead => Err(invalid_alloc(format!("copy source slot {src} is marked Dead"))),
            },
        },
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(invalid_alloc(format!("binop destination slot {dst} cannot be const-folded"))),
            SlotResolution::Materialized(dst) => match (get_res(*lhs)?, get_res(*rhs)?) {
                (SlotResolution::Materialized(l), SlotResolution::Materialized(r)) =>
                    Ok(LeanRegAllocStmt::BinOp { op: *op, dst: *dst, lhs: *l, rhs: *r }),
                (SlotResolution::Materialized(l), SlotResolution::Const(imm)) =>
                    Ok(LeanRegAllocStmt::BinOpImm { op: *op, dst: *dst, lhs: *l, imm: *imm }),
                (SlotResolution::Const(imm), SlotResolution::Materialized(r)) if is_commutative_alu(*op) =>
                    Ok(LeanRegAllocStmt::BinOpImm { op: *op, dst: *dst, lhs: *r, imm: *imm }),
                _ => Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!("binop {op:?} on slots ({lhs}, {rhs}) has unsupported const/dead operand combination"))),
            },
        },
        StoreWorldStmt::Load { rc: _, width, dst, base, idx } => {
            if *width != LoadWidth::U64 {
                return Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!("X86_64RegAllocSem supports 64-bit loads only (found {width:?})")));
            }
            Ok(LeanRegAllocStmt::Load64 {
                dst: require_mat(*dst, "load dst")?,
                base: require_mat(*base, "load base")?,
                idx: require_mat(*idx, "load idx")?,
            })
        }
        StoreWorldStmt::Store { rc: _, width, base, idx, val } => {
            if *width != StoreWidth::U64 {
                return Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!("X86_64RegAllocSem supports 64-bit stores only (found {width:?})")));
            }
            Ok(LeanRegAllocStmt::Store64 {
                base: require_mat(*base, "store base")?,
                idx: require_mat(*idx, "store idx")?,
                val: require_mat(*val, "store val")?,
            })
        }
        StoreWorldStmt::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::StoreBE { rc: _, width: _, base: _, idx: _, val: _ } => Err(ra_err(
            "E_PCC_REGALLOC_UNSUPPORTED_OP",
            "X86_64RegAllocSem does not yet model big-endian byte-swapped loads/stores",
        )),
        StoreWorldStmt::Call { callee_idx: _, callee_hash: _, dst: _, args: _ }
        | StoreWorldStmt::CallSW { callee_idx: _, callee_hash: _, dst: _, args: _ } => Err(ra_err(
            "E_PCC_REGALLOC_NON_LEAF",
            "leaf X86_64RegAllocSem lowering does not accept call/call_sw (linked callers must use X86_64RegAllocLinkedSem)",
        )),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => Ok(LeanRegAllocStmt::IfNz {
            cond: require_mat(*cond, "ifNz cond")?,
            then_body: Box::new(lower_stmt_for_validator(then_body, resolutions)?),
            else_body: Box::new(lower_stmt_for_validator(else_body, resolutions)?),
        }),
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => Ok(LeanRegAllocStmt::ForLoop {
            count_slot: require_mat(*count_slot, "forLoop count")?,
            iter_slot: require_mat(*iter_slot, "forLoop iter")?,
            body: Box::new(lower_stmt_for_validator(body, resolutions)?),
        }),
        StoreWorldStmt::Pair(a, b) => Ok(simplify_seq(
            lower_stmt_for_validator(a, resolutions)?,
            lower_stmt_for_validator(b, resolutions)?,
        )),
    }
}

pub fn validate_callee_saved_pushed(
    callee_saved_pushed: &[String],
) -> Result<(Vec<LeanGpr>, BTreeSet<LeanGpr>), PccElfError> {
    let mut saved = Vec::with_capacity(callee_saved_pushed.len());
    let mut set = BTreeSet::new();
    for reg_name in callee_saved_pushed {
        if !CALLEE_SAVED_ALLOC_REGS.contains(&reg_name.as_str()) {
            return Err(invalid_alloc(format!("invalid register `{reg_name}` in callee_saved_pushed")));
        }
        let gpr = LeanGpr::parse_allocatable(reg_name)
            .ok_or_else(|| invalid_alloc(format!("unknown register `{reg_name}` in callee_saved_pushed")))?;
        if !set.insert(gpr) {
            return Err(invalid_alloc(format!("duplicate register `{reg_name}` in callee_saved_pushed")));
        }
        saved.push(gpr);
    }
    Ok((saved, set))
}

pub fn validate_const_folded_slot(
    idx: usize, arg_count: usize, value: u64, audit: &SlotAccessAudit, map_label: &str,
) -> Result<(), PccElfError> {
    if idx < arg_count {
        return Err(invalid_alloc(format!("entry argument slot {idx} cannot be const-folded")));
    }
    if audit.writes[idx] != 1 || audit.written_in_cf[idx]
        || audit.read_before_const_def[idx] || audit.top_level_const[idx] != Some(value)
    {
        return Err(invalid_alloc(format!(
            "{map_label} claims slot {idx} is Const({value}), contradicting `.nssa` source audit"
        )));
    }
    Ok(())
}

pub fn validate_alloc_slot_gpr(
    idx: usize, reg: &str, saved_set: &BTreeSet<LeanGpr>,
) -> Result<LeanGpr, PccElfError> {
    let gpr = LeanGpr::parse_allocatable(reg)
        .ok_or_else(|| invalid_alloc(format!("slot {idx} assigned non-allocatable register `{reg}`")))?;
    if gpr.is_callee_saved() && !saved_set.contains(&gpr) {
        return Err(invalid_alloc(format!(
            "slot {idx} uses callee-saved register `{reg}` missing from callee_saved_pushed"
        )));
    }
    Ok(gpr)
}

pub fn validate_and_build_consumer_plan_and_prog(
    prog: &StoreWorldSsaProgram,
    alloc_map: &RegallocAllocMapInput,
) -> Result<(ConsumerRegAllocPlan, ConsumerRegAllocProg), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let RegallocAllocMapInput {
        ref schema, ref fn_name, ref ssa_blake3, num_slots, ret_slot,
        ref slot_locations, ref callee_saved_pushed, frame_bytes, static_stack_bound_bytes,
        ref reg_pool, regs_allocated, spilled_slots, spill_frame_slots,
        const_folded_slots, fused_cond_slots, dead_slots,
    } = *alloc_map;

    if schema != REGALLOC_ALLOC_MAP_SCHEMA {
        return Err(invalid_alloc(format!("alloc-map schema `{schema}` disagrees with expected `{REGALLOC_ALLOC_MAP_SCHEMA}`")));
    }
    if fn_name != prog.fn_name() {
        return Err(invalid_alloc(format!("alloc-map fn_name `{fn_name}` disagrees with `.nssa` fn_name `{}`", prog.fn_name())));
    }
    if ssa_blake3 != prog.ssa_blake3() {
        return Err(invalid_alloc(format!("alloc-map ssa_blake3 `{ssa_blake3}` disagrees with `.nssa` ssa_blake3 `{}`", prog.ssa_blake3())));
    }
    if num_slots != prog.num_slots() || num_slots < 4 {
        return Err(invalid_alloc(format!("alloc-map num_slots ({num_slots}) disagrees with `.nssa` ({}) or < 4", prog.num_slots())));
    }
    if ret_slot != prog.ret_slot() || ret_slot >= num_slots {
        return Err(invalid_alloc(format!("alloc-map ret_slot ({ret_slot}) disagrees with `.nssa` ({})", prog.ret_slot())));
    }
    if slot_locations.len() != num_slots {
        return Err(invalid_alloc(format!("alloc-map slot_locations.len() ({}) != num_slots ({num_slots})", slot_locations.len())));
    }
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect();
    if reg_pool != &expected_pool {
        return Err(invalid_alloc(format!("alloc-map reg_pool {reg_pool:?} disagrees with expected {expected_pool:?}")));
    }
    if frame_bytes > 120 || frame_bytes % 8 != 0 {
        return Err(invalid_alloc(format!("alloc-map frame_bytes ({frame_bytes}) must be a multiple of 8 and <= 120")));
    }

    let (saved_callee_regs, saved_set) = validate_callee_saved_pushed(callee_saved_pushed)?;
    let frame_stack_bytes = if frame_bytes > 0 { frame_bytes.saturating_add(8) } else { 0 };
    let expected_stack_bound = callee_saved_pushed.len().saturating_mul(8).saturating_add(frame_stack_bytes);
    if static_stack_bound_bytes != expected_stack_bound {
        return Err(invalid_alloc(format!("alloc-map static_stack_bound_bytes ({static_stack_bound_bytes}) != expected ({expected_stack_bound})")));
    }

    let audit = SlotAccessAudit::audit(prog);
    let (mut count_reg, mut count_spill, mut count_const, mut count_dead) = (0usize, 0usize, 0usize, 0usize);
    let mut compact_slot_locs = Vec::new();
    let mut seen_locs = BTreeSet::new();
    let mut resolutions = Vec::with_capacity(num_slots);

    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocAllocSlotEntry { slot, ref location } = *entry;
        if slot != idx {
            return Err(invalid_alloc(format!("slot_locations[{idx}] has mismatched slot index {slot}")));
        }
        match location {
            RegallocAllocSlotLoc::Reg { reg } => {
                let loc = LeanSlotLoc::Reg(validate_alloc_slot_gpr(idx, reg, &saved_set)?);
                if !seen_locs.insert(loc) {
                    return Err(invalid_alloc(format!("register-color collision: register `{reg}` assigned to multiple slots (slot {idx})")));
                }
                resolutions.push(SlotResolution::Materialized(compact_slot_locs.len()));
                compact_slot_locs.push(loc);
                count_reg += 1;
            }
            RegallocAllocSlotLoc::Spill { disp8, fits_disp8 } => {
                if !*fits_disp8 || *disp8 < 8 || (*disp8 as usize) > frame_bytes || *disp8 % 8 != 0 {
                    return Err(invalid_alloc(format!("slot {idx} has invalid spill disp8={disp8} (fits_disp8={fits_disp8}, frame_bytes={frame_bytes})")));
                }
                let loc = LeanSlotLoc::Spill(*disp8);
                if !seen_locs.insert(loc) {
                    return Err(invalid_alloc(format!("spill slot collision at disp8={disp8} (slot {idx})")));
                }
                resolutions.push(SlotResolution::Materialized(compact_slot_locs.len()));
                compact_slot_locs.push(loc);
                count_spill += 1;
            }
            RegallocAllocSlotLoc::Const { value } => {
                validate_const_folded_slot(idx, 4, *value, &audit, "alloc-map")?;
                resolutions.push(SlotResolution::Const(*value));
                count_const += 1;
            }
            RegallocAllocSlotLoc::FusedCond => {
                return Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!("slot {idx} uses FusedCond, which is outside the current X86_64RegAllocSem validator subset")));
            }
            RegallocAllocSlotLoc::Dead => {
                if idx < 4 {
                    return Err(invalid_alloc(format!(
                        "entry argument slot {idx} is marked Dead (X86_64RegAllocSem requires all 4 ABI args materialized)"
                    )));
                }
                if audit.reads[idx] > 0 || idx == ret_slot {
                    return Err(invalid_alloc(format!("slot {idx} is marked Dead in alloc-map but read/returned in `.nssa`")));
                }
                resolutions.push(SlotResolution::Dead);
                count_dead += 1;
            }
        }
    }

    if count_reg != regs_allocated || count_spill != spilled_slots || count_const != const_folded_slots
        || fused_cond_slots != 0 || count_dead != dead_slots
        || (count_spill == 0 && spill_frame_slots != 0)
        || (count_spill > 0 && spill_frame_slots == 0)
    {
        return Err(invalid_alloc("alloc-map summary counts disagree with slot_locations entries"));
    }
    for arg in 0..4 {
        if !matches!(resolutions.get(arg), Some(SlotResolution::Materialized(c)) if *c == arg) {
            return Err(invalid_alloc(format!("entry argument slot {arg} must map to compact index {arg}")));
        }
    }
    let compact_ret_slot = match resolutions.get(ret_slot) {
        Some(SlotResolution::Materialized(idx)) => *idx,
        _ => return Err(invalid_alloc(format!("ret_slot ({ret_slot}) must be a materialized register/spill slot"))),
    };

    let body = lower_stmt_for_validator(prog.body(), &resolutions)?;
    let compact_num_slots = compact_slot_locs.len();
    Ok((
        ConsumerRegAllocPlan { slot_locs: compact_slot_locs, saved_callee_regs, frame_bytes },
        ConsumerRegAllocProg { num_slots: compact_num_slots, body, ret_slot: compact_ret_slot },
    ))
}

fn render_lean_binop(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => ".add", ScalarBinOp::Sub => ".sub", ScalarBinOp::Mul => ".mul",
        ScalarBinOp::Band => ".band", ScalarBinOp::Bor => ".bor", ScalarBinOp::Bxor => ".bxor",
        ScalarBinOp::Shl => ".shl", ScalarBinOp::Shr => ".shr", ScalarBinOp::Eq => ".eq",
        ScalarBinOp::Ne => ".ne", ScalarBinOp::Ult => ".ult", ScalarBinOp::Ule => ".ule",
        ScalarBinOp::Slt => ".slt", ScalarBinOp::Sle => ".sle",
    }
}

fn render_lean_stmt(stmt: &LeanRegAllocStmt, indent: usize) -> String {
    let pad = " ".repeat(indent);
    match stmt {
        LeanRegAllocStmt::Nop => format!("{pad}.nop"),
        LeanRegAllocStmt::SetConst { dst, imm } => format!("{pad}.setConst {dst} (0x{imm:x}#64)"),
        LeanRegAllocStmt::Copy { dst, src } => format!("{pad}.copy {dst} {src}"),
        LeanRegAllocStmt::BinOp { op, dst, lhs, rhs } => format!("{pad}.binOp {} {dst} {lhs} {rhs}", render_lean_binop(*op)),
        LeanRegAllocStmt::BinOpImm { op, dst, lhs, imm } =>
            format!("{pad}.binOpImm {} {dst} {lhs} (0x{imm:x}#64)", render_lean_binop(*op)),
        LeanRegAllocStmt::Load64 { dst, base, idx } => format!("{pad}.load64 {dst} {base} {idx}"),
        LeanRegAllocStmt::Store64 { base, idx, val } => format!("{pad}.store64 {base} {idx} {val}"),
        LeanRegAllocStmt::IfNz { cond, then_body, else_body } => format!(
            "{pad}.ifNz {cond}\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
            render_lean_stmt(then_body, indent + 4), render_lean_stmt(else_body, indent + 4)
        ),
        LeanRegAllocStmt::ForLoop { count_slot, iter_slot, body } => format!(
            "{pad}.forLoop {count_slot} {iter_slot}\n{pad}  (\n{}\n{pad}  )",
            render_lean_stmt(body, indent + 4)
        ),
        LeanRegAllocStmt::Seq(a, b) => format!(
            "{pad}.seq\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
            render_lean_stmt(a, indent + 4), render_lean_stmt(b, indent + 4)
        ),
    }
}

fn render_lean_chunked_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() { return "[]".to_string(); }
    let lines: Vec<String> = bytes.chunks(REGALLOC_LEAN_CHUNK_BYTES)
        .map(|c| format!("    [{}]", c.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ")))
        .collect();
    format!("List.flatten [\n{}\n  ]", lines.join(",\n"))
}

pub fn render_regalloc_pcc_lean_module(
    mod_name: &str, fn_name: &str, plan: &ConsumerRegAllocPlan, prog: &ConsumerRegAllocProg,
    elf_text_bytes: &[u8],
) -> String {
    let slot_locs = plan.slot_locs.iter().map(|loc| match loc {
        LeanSlotLoc::Reg(r) => format!(".reg {}", r.lean_ident()),
        LeanSlotLoc::Spill(d) => format!(".spill {d}"),
    }).collect::<Vec<_>>().join(", ");
    let saved_regs = plan.saved_callee_regs.iter().map(|r| r.lean_ident()).collect::<Vec<_>>().join(", ");
    let body_str = render_lean_stmt(&prog.body, 4);
    let bytes_str = render_lean_chunked_bytes(elf_text_bytes);

    format!(
        r#"import X86_64RegAllocSem

/-!
Consumer-Owned Register-Allocated StoreWorld PCC Verification Module (`{mod_name}`)
Function: `{fn_name}`
Extracted ELF64 `.text` length: {byte_len} bytes
-/

namespace {mod_name}

open X86_64RegAllocSem

def regallocElfBytes : List UInt8 :=
  {bytes_str}

def regallocPlan : RegAllocPlan :=
  {{ slotLocs := [{slot_locs}]
    savedCalleeRegs := [{saved_regs}]
    frameBytes := {frame_bytes} }}

def regallocProg : RegAllocProg :=
  {{ numSlots := {num_slots}
    body :=
{body_str}
    retSlot := {ret_slot} }}

set_option maxRecDepth 4096 in
theorem regalloc_elf_validates :
    validateRegAllocProg regallocPlan regallocProg regallocElfBytes = true := rfl

theorem regalloc_elf_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem)
    (hdisj : stmtHeapDisjoint (initRegs .rsp) (planTotalStack regallocPlan)
      regallocProg.body (initSlotEnv a0 a1 a2 a3) mem0) :
    ∃ fuel stFinal,
      execX86 regallocElfBytes fuel (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = (evalRegAllocSource regallocProg a0 a1 a2 a3 mem0).1 ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) (planTotalStack regallocPlan) a →
        stFinal.mem a = (evalRegAllocSource regallocProg a0 a1 a2 a3 mem0).2 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) :=
  validateRegAllocProg_sound regallocPlan regallocProg regallocElfBytes
    regalloc_elf_validates initRegs initFlags a0 a1 a2 a3 mem0 hdisj

end {mod_name}

#print axioms {mod_name}.regalloc_elf_validates
#print axioms {mod_name}.regalloc_elf_sound
"#,
        byte_len = elf_text_bytes.len(), frame_bytes = plan.frame_bytes,
        num_slots = prog.num_slots, ret_slot = prog.ret_slot,
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwImportRoleBinding {
    pub spec_id_override: Option<Blake3Hex>,
    pub contract_name: Option<String>,
    pub param_kinds_override: Option<Vec<ParamContractKind>>,
    pub produces_permit: PermitProductionSpec,
    pub consumes_permit: Option<PermitConsumptionSpec>,
    pub owned_effects: OwnedEffectSet,
}

impl Default for SwImportRoleBinding {
    fn default() -> Self {
        Self {
            spec_id_override: None, contract_name: None, param_kinds_override: None,
            produces_permit: PermitProductionSpec::None, consumes_permit: None,
            owned_effects: OwnedEffectSet::default(),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwImportRolePolicy {
    bindings_by_portable_prog: BTreeMap<[u8; 32], SwImportRoleBinding>,
    require_explicit_binding_for_all: bool,
}

impl SwImportRolePolicy {
    pub fn new() -> Self { Self::default() }
    pub fn strict() -> Self { Self { bindings_by_portable_prog: BTreeMap::new(), require_explicit_binding_for_all: true } }

    pub fn bind_program(&mut self, prog: &StoreWorldSsaProgram, binding: SwImportRoleBinding) -> Result<SwImportId, PccElfError> {
        let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
            ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()))
        })?;
        let (import_id, _, _) = derive_sw_import_id_with_role_binding(prog, &binding)?;
        self.bind_portable_prog_blake3(portable_prog_b3, binding)?;
        Ok(import_id)
    }

    pub fn bind_portable_prog_blake3(&mut self, portable_prog_blake3: [u8; 32], binding: SwImportRoleBinding) -> Result<(), PccElfError> {
        if let Some(existing) = self.bindings_by_portable_prog.get(&portable_prog_blake3) {
            return if existing == &binding { Ok(()) } else {
                Err(ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    "conflicting SwImportRoleBinding registered for identical portable_prog_blake3"))
            };
        }
        self.bindings_by_portable_prog.insert(portable_prog_blake3, binding);
        Ok(())
    }

    pub fn binding_for_portable_prog(&self, portable_prog_blake3: &[u8; 32]) -> Option<&SwImportRoleBinding> {
        self.bindings_by_portable_prog.get(portable_prog_blake3)
    }
    pub fn is_strict(&self) -> bool { self.require_explicit_binding_for_all }
    pub fn len(&self) -> usize { self.bindings_by_portable_prog.len() }
    pub fn is_empty(&self) -> bool { self.bindings_by_portable_prog.is_empty() }
}

pub fn derive_sw_import_id_with_role_binding(
    prog: &StoreWorldSsaProgram,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let SwImportRoleBinding {
        ref spec_id_override, ref contract_name, ref param_kinds_override,
        ref produces_permit, ref consumes_permit, ref owned_effects,
    } = *binding;

    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()))
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
            .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?,
    };
    let entry_pre = prog.entry_pre();
    let param_kinds = match param_kinds_override {
        Some(explicit) => explicit.clone(),
        None => (0..prog.arity()).map(|arg_idx| {
            let max_in = |xs: &[(usize, u64)]| xs.iter()
                .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n)).max();
            if let Some(byte_len) = max_in(&entry_pre.writable_const) {
                ParamContractKind::WritableBuffer { byte_len }
            } else if let Some(byte_len) = max_in(&entry_pre.readable_const) {
                ParamContractKind::ReadableBuffer { byte_len }
            } else {
                ParamContractKind::Scalar
            }
        }).collect(),
    };
    let contract = PortableSwContract {
        spec_id,
        contract_name: contract_name.clone().unwrap_or_else(|| PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string()),
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: produces_permit.clone(),
        consumes_permit: consumes_permit.clone(),
    };
    let owned_effects_cloned = owned_effects.clone();
    let import_id = SwImportId::derive(prog, &contract, &owned_effects_cloned).map_err(|e| {
        ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()))
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}

pub fn derive_canonical_sw_import_id_for_program(
    prog: &StoreWorldSsaProgram,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_with_role_binding(prog, &SwImportRoleBinding::default())
}

const CONSUMER_RUN_SW_LINKED_DET_FUEL_DET_LEAN: &str = r#"private theorem consumer_runSWLinkedDet_fuel_det
    {linkedImage : List UInt8} {callees : List LinkedCallee}
    {hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract}
    {havoc : Nat → CallerSavedHavoc} :
    ∀ (f1 : Nat), ∀ (f2 : Nat) (st p1 p2 : CallLinkState),
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →
      p1 = p2 := by
  have hstrong : ∀ (bound f1 : Nat), f1 ≤ bound → ∀ (f2 : Nat) (st p1 p2 : CallLinkState),
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →
      p1 = p2 := by
    intro bound
    induction bound with
    | zero =>
      intro f1 hle f2 st p1 p2 h1 h2
      have hf1 : f1 = 0 := by omega
      subst hf1
      rw [runSWLinkedConcreteDetInclusiveState] at h1
      rw [runSWLinkedConcreteDetInclusiveState] at h2
      cases hh : st.halted with
      | true =>
        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.symm.trans h2
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1
        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
        | none => rw [hstep] at h1; cases h1
        | some cs =>
          rcases cs with ⟨cost, st'⟩
          rw [hstep] at h1; dsimp only at h1
          split at h1
          · rename_i hc1; omega
          · cases h1
    | succ bound ih =>
      intro f1 hle f2 st p1 p2 h1 h2
      rw [runSWLinkedConcreteDetInclusiveState] at h1
      rw [runSWLinkedConcreteDetInclusiveState] at h2
      cases hh : st.halted with
      | true =>
        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.symm.trans h2
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 h2
        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
        | none => rw [hstep] at h1; cases h1
        | some cs =>
          rcases cs with ⟨cost, st'⟩
          rw [hstep] at h1 h2; dsimp only at h1 h2
          split at h1
          · rename_i hc1
            split at h2
            · exact ih (f1 - cost) (by omega) (f2 - cost) st' p1 p2 h1 h2
            · cases h2
          · cases h1
  intro f1; exact hstrong f1 f1 (Nat.le_refl f1)

"#;

struct EmitRaSwChildBindingInput<'a> {
    mod_name: &'a str,
    tag: &'a str,
    target_offset: usize,
    canon_ids: &'a CanonicalStoreWorldCalleeIds,
    rec: &'a StoreWorldCalleeRecord,
    sw_store: Option<&'a StoreWorldCalleeStore>,
}

fn emit_ra_sw_child_binding(
    input: EmitRaSwChildBindingInput<'_>,
    out: &mut String,
    imported_sw_mods: &mut BTreeSet<String>,
    child_bindings: &mut Vec<RenderedChildBindingMeta>,
) -> Result<(), PccElfError> {
    let EmitRaSwChildBindingInput { mod_name, tag, target_offset, canon_ids, rec, sw_store } = input;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _, lean_module: _, lean_callee_fn: _, lean_contract_theorem: _,
        lean_frame_theorem: _, lean_resource_theorem: _, olean_dir: _, olean_blake3: _,
        callee_target_offsets, parsed_prog,
    } = &rec.origin else {
        return Err(ra_err("E_SW_STORE_BUILTIN_FORBIDDEN",
            format!("cannot bind non-CertifiedStoreWorld callee `{}`", rec.canonical_name)));
    };

    imported_sw_mods.insert(canon_ids.lean_module().to_string());
    let unified = parsed_prog.unified_link_callees();
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();

    let mut child_sw_entries: BTreeMap<usize, (String, usize, String, String, String)> = BTreeMap::new();
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let (gc_rec, gc_target_off, gc_ids) = resolve_sw_grandchild(rec, gc, &offset_map, sw_store)?;
            let gc_tag = format!("{tag}_{}", gc.callee_idx);
            emit_ra_sw_child_binding(
                EmitRaSwChildBindingInput {
                    mod_name, tag: &gc_tag, target_offset: gc_target_off,
                    canon_ids: &gc_ids, rec: gc_rec, sw_store,
                },
                out, imported_sw_mods, child_bindings,
            )?;
            child_sw_entries.insert(gc.callee_idx, (
                gc_ids.lean_callee_fn().to_string(), gc_target_off,
                gc_ids.lean_resource_theorem().to_string(), gc_ids.lean_frame_theorem().to_string(), gc_tag,
            ));
        }
    }

    emit_sw_child_prog_pre_bytes(
        out, &format!("-- Consumer-owned child binding & CalleeInterfaceHolds lift for `{}`\n", canon_ids.lean_module()),
        "ra", tag, parsed_prog, &rec.text_bytes, !child_sw_entries.is_empty(),
    )?;
    let (mut child_res_proofs, mut child_loc_frame_proofs, mut transitive_children) = (
        Vec::with_capacity(unified.len()), Vec::with_capacity(unified.len()), Vec::with_capacity(unified.len()),
    );
    for (i, u) in unified.iter().enumerate() {
        let comma = if i + 1 < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm, frm_thm, gc_tag) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!("  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
                child_loc_frame_proofs.push(format!("⟨raChild_local_{gc_tag} ymmInit zmmHiInit kInit, {frm_thm} {off} ymmInit zmmHiInit kInit⟩"));
                transitive_children.push(RenderedTransitiveChildMeta::StoreWorld { lean_callee_fn: fn_ident.clone(), target_offset: *off });
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| ra_err(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!("StoreWorld callee `{}` missing callee_target_offsets for builtin `{}`", rec.canonical_name, b.canonical_name),
                ))?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                if kind != BuiltinCalleeKind::Fnv1aHashU8 {
                    return Err(ra_err("E_PCC_REGALLOC_UNSUPPORTED_CALLEE",
                        format!("unsupported transitive builtin callee `{kind:?}` inside `{}`", rec.canonical_name)));
                }
                let (_, res_prf) = emit_builtin_linked_callee_entry(out, kind, off, &raw_hex, comma, "")?;
                child_res_proofs.push(res_prf);
                child_loc_frame_proofs.push(format!(
                    "⟨(builtinCallee_fnv1a_satisfies_interface {off} \"{raw_hex}\").2.2, fnv1a_frame_preserving \"{raw_hex}\"⟩"
                ));
                transitive_children.push(RenderedTransitiveChildMeta::BuiltinFnv1a {
                    target_offset: off, raw_text_blake3: raw_hex.as_str().to_string(),
                });
            }
        }
    }
    out.push_str("]\n\n");

    let binding_short = format!("sw_ra_callee_binding_{tag}");
    emit_sw_child_res_and_binding(out, ("ra", &binding_short, tag), target_offset, canon_ids, rec, &child_res_proofs);

    let (cfn, cmod) = (canon_ids.lean_callee_fn(), canon_ids.lean_module());
    out.push_str(&format!(
        "private theorem raChild_local_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20CalleeMemLocal ({cfn} {target_offset} ymmInit zmmHiInit kInit).linked.contract := by\n\
         \x20\x20intro a0 a1 a2 a3 m1 m2 readable writable hag hpre\n\
         \x20\x20have hb := {binding_short} ymmInit zmmHiInit kInit\n\
         \x20\x20dsimp only at hb\n\
         \x20\x20rw [hb.2.2.2.1] at hpre ⊢\n\
         \x20\x20let initTmp : MemAbiInitState :=\n\
         \x20\x20\x20\x20{{ rdi := a0, rsi := a1, rdx := a2, rcx := a3,\n\
         \x20\x20\x20\x20\x20\x20rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,\n\
         \x20\x20\x20\x20\x20\x20rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,\n\
         \x20\x20\x20\x20\x20\x20rsp0 := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none,\n\
         \x20\x20\x20\x20\x20\x20mem0 := m1, readable := readable, retAddr := 0#64 }}\n\
         \x20\x20have hsafeStmt := checkStoreWorldSafeWithCallees_sound\n\
         \x20\x20\x20\x20raChildProg_{tag}\n\
         \x20\x20\x20\x20((raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20raChildEntryPre_{tag}\n\
         \x20\x20\x20\x20{cmod}.swPreMap\n\
         \x20\x20\x20\x20({cmod}.sw_check_safe ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20({cmod}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20initTmp writable hpre\n\
         \x20\x20have hlocs : ∀ e ∈ (raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry,\n\
         \x20\x20\x20\x20CalleeMemLocal e.contract ∧ CalleeFramePreserving e.contract := by\n"
    ));
    emit_lean_list_mem_proof(
        out, "e", "he", &format!("raChildLinkedCallees_{tag}, List.map_cons, List.map_nil"),
        &child_loc_frame_proofs, "    ", false,
    );
    let fuel_det_case = |vars: &str, proj: &str, fn_name: &str| format!(
        "  · intro init writable f1 f2 {vars} h1 h2\n\
         \x20\x20\x20\x20rw [{proj}] at h1 h2\n\
         \x20\x20\x20\x20simp only [{fn_name}] at h1 h2\n\
         \x20\x20\x20\x20cases hr1 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with\n\
         \x20\x20\x20\x20| none => rw [hr1] at h1; cases h1\n\
         \x20\x20\x20\x20| some s1 =>\n\
         \x20\x20\x20\x20\x20\x20rw [hr1] at h1; injection h1 with hp1; subst hp1\n\
         \x20\x20\x20\x20\x20\x20cases hr2 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with\n\
         \x20\x20\x20\x20\x20\x20| none => rw [hr2] at h2; cases h2\n\
         \x20\x20\x20\x20\x20\x20| some s2 =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [hr2] at h2; injection h2 with hp2; subst hp2\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [consumer_runSWLinkedDet_fuel_det f1 f2 _ s1 s2 hr1 hr2]\n"
    );
    out.push_str(&format!(
        "  obtain ⟨_, henvEq, hmemEq⟩ := evalStoreWorldStmt_local_rw\n\
         \x20\x20\x20\x20((raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20readable writable hlocs raChildProg_{tag}.body (initSlotEnv a0 a1 a2 a3) m1 m2 hag hsafeStmt.2\n\
         \x20\x20refine ⟨hpre, ?_, ?_⟩\n\
         \x20\x20· simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20rw [henvEq]\n\
         \x20\x20· intro a ⟨r, hr, hin⟩\n\
         \x20\x20\x20\x20simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20exact hmemEq a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩\n\n\
         private theorem raChild_satisfies_interface_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20CalleeInterfaceHolds (RALinkedCallee.ofLinkedCallee ({cfn} {target_offset} ymmInit zmmHiInit kInit).linked) := by\n\
         \x20\x20have hb := {binding_short} ymmInit zmmHiInit kInit\n\
         \x20\x20dsimp only at hb\n\
         \x20\x20apply storeWorldCallee_satisfies_interface ({cfn} {target_offset} ymmInit zmmHiInit kInit)\n\
         {}{}\
         \x20\x20· exact raChild_local_{tag} ymmInit zmmHiInit kInit\n\n",
        fuel_det_case("p1 p2", "hb.2.2.2.2.1", "execSWLinkedCalleeInclusiveFn"),
        fuel_det_case("pk1 pk2", "hb.2.2.2.2.2", "peakStackSWLinkedCalleeInclusiveFn"),
    ));

    child_bindings.push(RenderedChildBindingMeta {
        tag: tag.to_string(), binding_theorem: format!("{mod_name}.{binding_short}"),
        lean_callee_fn: cfn.to_string(), target_offset, raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
        arity: rec.arity, text_bytes: rec.text_bytes.clone(), transitive_children,
    });
    Ok(())
}

const RA_VALIDATE_CONGR_AND_CHECK_SAFE_LEAN: &str = "\
private theorem ra_link_table_eq\n\
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
  (raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry =\n\
  raCalleesClosed.map RALinkedCallee.toLinkEntry := rfl\n\n\
private theorem ra_placed_callees_eq\n\
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
  (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
  validatePlacedCallees (raCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
  validatePlacedCallees raCalleesClosed cur rest pc := rfl\n\n\
theorem ra_linked_validates_closed :\n\
  validateRALinked raProg raPlan raCalleesClosed raImageChunks = true := rfl\n\n\
private theorem ra_validate_congr\n\
  (prog : StoreWorldProg) (plan : RALinkedPlan)\n\
  (c1 c2 : List RALinkedCallee) (imageChunks : List (List UInt8))\n\
  (hmap : c1.map RALinkedCallee.toLinkEntry = c2.map RALinkedCallee.toLinkEntry)\n\
  (hplaced : ∀ cur rest pc, validatePlacedCallees c1 cur rest pc = validatePlacedCallees c2 cur rest pc) :\n\
  validateRALinked prog plan c1 imageChunks = validateRALinked prog plan c2 imageChunks := by\n\
  unfold validateRALinked\n\
  dsimp only\n\
  rw [hmap]\n\
  cases wfRALinkedPlan plan prog && linkTableWellFormed (c2.map RALinkedCallee.toLinkEntry) with\n\
  | false => rfl\n\
  | true =>\n\
    simp only [↓reduceIte]\n\
    cases consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with\n\
    | err => rfl\n\
    | ok c1' r1' pc1' =>\n\
      dsimp only\n\
      cases validatePrologueArgs plan 0 raArgGprs c1' r1' pc1' [] with\n\
      | err => rfl\n\
      | ok c2' r2' pc2' v0 =>\n\
        dsimp only\n\
        cases validateRALinkedStmt plan (c2.map RALinkedCallee.toLinkEntry) prog.body c2' r2' pc2' v0 with\n\
        | err => rfl\n\
        | ok c3' r3' pc3' vEnd =>\n\
          dsimp only\n\
          cases vEnd.contains prog.retSlot with\n\
          | false => rfl\n\
          | true =>\n\
            simp only [↓reduceIte]\n\
            cases plan.loc? prog.retSlot with\n\
            | none => rfl\n\
            | some retLoc =>\n\
              dsimp only\n\
              cases consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3' r3' pc3' with\n\
              | err => rfl\n\
              | ok c4' r4' pc4' => exact hplaced c4' r4' pc4'\n\n\
private theorem ra_linked_validates\n\
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
  validateRALinked raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks = true :=\n\
  (ra_validate_congr raProg raPlan (raCallees ymmInit zmmHiInit kInit) raCalleesClosed raImageChunks\n\
    (ra_link_table_eq ymmInit zmmHiInit kInit) (ra_placed_callees_eq ymmInit zmmHiInit kInit)).trans ra_linked_validates_closed\n\n\
theorem ra_check_safe_closed :\n\
  checkStoreWorldSafeWithCallees raProg (raCalleesClosed.map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := rfl\n\n\
private theorem ra_check_safe\n\
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
  checkStoreWorldSafeWithCallees raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := by\n\
  rw [ra_link_table_eq ymmInit zmmHiInit kInit]\n\
  exact ra_check_safe_closed\n\n";

const RA_CONSUMER_SOUND_LEAN: &str = "\
theorem consumer_ra_linked_pcc_sound\n\
  (ymmInit : YmmReg → Ymm)\n\
  (zmmHiInit : YmmReg → BitVec 256)\n\
  (kInit : KReg → BitVec 64)\n\
  (init : MemAbiInitState)\n\
  (writable : List MemRange)\n\
  (stackLimit : Nat)\n\
  (stackMem0 : Mem)\n\
  (havoc : RAHavoc)\n\
  (halign : init.rsp0.toNat % 16 = 8)\n\
  (hstack : raStaticStackBound raPlan raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) ≤ stackLimit)\n\
  (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
  (hpre : SWEntryPreSat raEntryPre init writable) :\n\
  ∃ (steps : Nat) (post : RALinkedState),\n\
    ExecRALinked raImageChunks.flatten (raCallees ymmInit zmmHiInit kInit)\n\
      init.readable writable havoc steps\n\
      (mkInitialRAState init stackLimit stackMem0) post ∧\n\
    steps ≤ raCallerStepBound raProg raPlan\n\
      ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n\
      init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
    LinkedPost raProg raPlan (raCallees ymmInit zmmHiInit kInit)\n\
      init writable stackLimit post := by\n\
  have hsafe := checkStoreWorldSafeWithCallees_sound\n\
    raProg\n\
    ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n\
    raEntryPre\n\
    raSWPreMap\n\
    (ra_check_safe ymmInit zmmHiInit kInit)\n\
    (ra_sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
    init writable hpre\n\
  exact validateRALinked_sound\n\
    raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks\n\
    (ra_linked_validates ymmInit zmmHiInit kInit)\n\
    init writable stackLimit stackMem0 havoc\n\
    ⟨halign, hstack, hdisj, hsafe.2, ra_callees_interface_holds ymmInit zmmHiInit kInit⟩\n\n";

pub fn render_regalloc_linked_pcc_lean_module(
    parsed: &StoreWorldSsaProgram,
    plan: &ValidatedLinkedRegallocPlan,
    alloc_map_blake3: &str,
    elf_text_bytes: &[u8],
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<RenderedRegallocLinkedModule, PccElfError> {
    let raw_text_blake3 = blake3::hash(elf_text_bytes).to_hex().to_string();
    let mod_id_hash = blake3_domain(
        "noble-pcc-regalloc-linked-mod/v1",
        format!("{}:{}:{raw_text_blake3}:{alloc_map_blake3}", parsed.fn_name(), parsed.ssa_blake3()).as_bytes(),
    );
    let mod_name = format!("NoblePccRegAllocLinked_{}", &mod_id_hash[..16]);

    let (mut imported_sw_mods, mut child_bindings_src, mut child_bindings) =
        (BTreeSet::new(), String::new(), Vec::new());
    let (mut has_stack_sw_child, mut has_retagged_sw_child) = (false, false);
    for c in &plan.callees {
        if let VerifiedLinkedCalleeKind::StackStoreWorld { ref binding, selector_kind, call_site_hash: _ } = c.kind {
            has_stack_sw_child = true;
            if selector_kind == RegallocCalleeSelectorKindInput::SwImportId { has_retagged_sw_child = true; }
            emit_ra_sw_child_binding(
                EmitRaSwChildBindingInput {
                    mod_name: &mod_name, tag: &c.callee_idx.to_string(),
                    target_offset: c.target_offset, canon_ids: &binding.canon_ids,
                    rec: &binding.record, sw_store,
                },
                &mut child_bindings_src, &mut imported_sw_mods, &mut child_bindings,
            )?;
        }
    }

    let mut out = String::with_capacity(elf_text_bytes.len() * 6 + child_bindings_src.len() + 8192);
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-regalloc-pcc` linked). -/\nimport X86_64RegAllocLinkedSem\n");
    for child_mod in &imported_sw_mods { out.push_str(&format!("import {child_mod}\n")); }
    out.push_str(
        "\nopen NobleMemSem\nopen X86_64MemSem\nopen X86_64Avx2Sem\nopen X86_64CallLinkSem\n\
         open X86_64StoreWorldSem\nopen X86_64RegAllocLinkedSem\nopen X86_64RegAllocSem (Gpr)\n\n\
         set_option maxRecDepth 65536\nset_option maxHeartbeats 16000000\n\
         set_option linter.unusedVariables false\n\n"
    );
    out.push_str(&format!("namespace {mod_name}\n\n"));
    if has_stack_sw_child { out.push_str(CONSUMER_RUN_SW_LINKED_DET_FUEL_DET_LEAN); }
    if has_retagged_sw_child {
        out.push_str(
            "def retagRACalleeHash (lc : RALinkedCallee) (newHash : String) : RALinkedCallee :=\n\
             \x20\x20{ lc with contract := { lc.contract with fnHash := newHash } }\n\n\
             private theorem retagRACalleeHash_interface (lc : RALinkedCallee) (newHash : String)\n\
             \x20\x20\x20\x20(h : CalleeInterfaceHolds lc) :\n\
             \x20\x20\x20\x20CalleeInterfaceHolds (retagRACalleeHash lc newHash) := h\n\n",
        );
    }
    out.push_str(&child_bindings_src);

    out.push_str(&format!(
        "def raProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed.num_slots(), parsed.frame_bytes(), parsed.ret_slot()
    ));
    fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
    out.push_str("\n\ndef raEntryPre : StoreWorldEntryPre where\n");
    fmt_lean_sw_entry_pre(parsed.entry_pre(), &mut out)?;
    out.push('\n');

    let slot_locs_lean = plan.slot_locs.iter().map(|loc| match *loc {
        LeanLinkedSlotLoc::Reg(g) => format!("RALinkedSlotLoc.reg {}", g.lean_ident()),
        LeanLinkedSlotLoc::Spill(d) => format!("RALinkedSlotLoc.spill {d}"),
        LeanLinkedSlotLoc::Const(v) => format!("RALinkedSlotLoc.const (0x{v:016x}#64)"),
    }).collect::<Vec<_>>().join(", ");
    let saved_regs_lean = plan.saved_callee_regs.iter().map(|g| g.lean_ident()).collect::<Vec<_>>().join(", ");
    out.push_str(&format!(
        "def raPlan : RALinkedPlan where\n  numSlots := {}\n  argCount := {}\n  slotLocs := [{slot_locs_lean}]\n  savedRegs := [{saved_regs_lean}]\n  frameBytes := {}\n\n\
         def raImageChunks : List (List UInt8) :=\n{}\n\n",
        plan.num_slots, plan.arg_count, plan.frame_bytes, format_lean_byte_chunks(elf_text_bytes)
    ));

    let nc = if has_stack_sw_child { "noncomputable " } else { "" };
    out.push_str(&format!(
        "{nc}def raCallees\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  List RALinkedCallee := [\n"
    ));
    let (mut iface_proofs, mut pre_map_entries, mut pre_sound_proofs, mut direct_callees) = (
        Vec::with_capacity(plan.callees.len()), Vec::new(), Vec::new(), Vec::with_capacity(plan.callees.len()),
    );
    for (i, c) in plan.callees.iter().enumerate() {
        let comma = if i + 1 < plan.callees.len() { "," } else { "" };
        match &c.kind {
            VerifiedLinkedCalleeKind::StackStoreWorld { binding, selector_kind, call_site_hash } => {
                let cfn = binding.canon_ids.lean_callee_fn();
                let swc_expr = format!("({cfn} {} ymmInit zmmHiInit kInit)", c.target_offset);
                let base_ra_expr = format!("RALinkedCallee.ofLinkedCallee {swc_expr}.linked");
                let (entry, prf, retag_hash) = match selector_kind {
                    RegallocCalleeSelectorKindInput::RawTextBlake3 => (
                        base_ra_expr,
                        format!("raChild_satisfies_interface_{} ymmInit zmmHiInit kInit", c.callee_idx),
                        None,
                    ),
                    RegallocCalleeSelectorKindInput::SwImportId => (
                        format!("retagRACalleeHash ({base_ra_expr}) \"{call_site_hash}\""),
                        format!("retagRACalleeHash_interface ({base_ra_expr}) \"{call_site_hash}\" (raChild_satisfies_interface_{} ymmInit zmmHiInit kInit)", c.callee_idx),
                        Some(call_site_hash.clone()),
                    ),
                };
                out.push_str(&format!("  {entry}{comma}\n"));
                iface_proofs.push(prf);
                direct_callees.push(RenderedDirectCalleeMeta::StackStoreWorld {
                    lean_callee_fn: cfn.to_string(), target_offset: c.target_offset, retag_hash,
                });
                pre_map_entries.push((c.callee_idx, format!("raChildEntryPre_{}", c.callee_idx)));
                pre_sound_proofs.push((c.callee_idx, format!("{swc_expr}.pre_sound")));
            }
            VerifiedLinkedCalleeKind::BuiltinFnv1a { raw_text_blake3 } => {
                out.push_str(&format!("  fnv1aRACallee {} \"{raw_text_blake3}\"{comma}\n", c.target_offset));
                iface_proofs.push(format!("builtinCallee_fnv1a_satisfies_interface {} \"{raw_text_blake3}\"", c.target_offset));
                direct_callees.push(RenderedDirectCalleeMeta::BuiltinFnv1a {
                    target_offset: c.target_offset, raw_text_blake3: raw_text_blake3.clone(),
                });
            }
        }
    }
    out.push_str(&format!(
        "]\n\n{nc}def raCalleesClosed : List RALinkedCallee :=\n  raCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)\n\n\
         def raSWPreMap : List (Nat × StoreWorldEntryPre) := [\n"
    ));
    for (i, (cidx, pre_ident)) in pre_map_entries.iter().enumerate() {
        let comma = if i + 1 < pre_map_entries.len() { "," } else { "" };
        out.push_str(&format!("  ({cidx}, {pre_ident}){comma}\n"));
    }
    out.push_str("]\n\n");
    out.push_str(RA_VALIDATE_CONGR_AND_CHECK_SAFE_LEAN);

    let static_stack = plan.static_stack_bound_bytes;
    out.push_str(&format!(
        "theorem ra_static_stack_bound_closed :\n\
         \x20\x20raStaticStackBound raPlan raProg (raCalleesClosed.map RALinkedCallee.toLinkEntry) = {static_stack} := rfl\n\n\
         theorem ra_sw_pre_map_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20SWPreMapSound ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) raSWPreMap := by\n"
    ));
    emit_sw_pre_map_sound_body(&mut out, "raSWPreMap", &pre_sound_proofs);

    out.push_str(
        "theorem ra_callees_interface_holds\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ raCallees ymmInit zmmHiInit kInit, CalleeInterfaceHolds lc := by\n",
    );
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "raCallees", &iface_proofs, "  ", true);
    out.push_str(&format!(
        "theorem ra_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat raEntryPre init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full raEntryPre {static_stack} (by decide) rfl\n\n"
    ));
    out.push_str(RA_CONSUMER_SOUND_LEAN);
    out.push_str(&format!("end {mod_name}\n\n"));

    let mut print_axioms_targets = Vec::new();
    for cb in &child_bindings {
        out.push_str(&format!("#print axioms {}\n", cb.binding_theorem));
        print_axioms_targets.push(cb.binding_theorem.clone());
    }
    for short in [
        "ra_linked_validates_closed", "ra_check_safe_closed", "ra_static_stack_bound_closed",
        "ra_sw_pre_map_sound", "ra_callees_interface_holds", "ra_entry_pre_nonvacuous",
        "consumer_ra_linked_pcc_sound",
    ] {
        let full = format!("{mod_name}.{short}");
        out.push_str(&format!("#print axioms {full}\n"));
        print_axioms_targets.push(full);
    }

    let stmt_blake3 = blake3_domain(PCC_REGALLOC_LINKED_STMT_DOMAIN, out.as_bytes());
    Ok(RenderedRegallocLinkedModule { mod_name, lean_source: out, stmt_blake3, child_bindings, direct_callees, print_axioms_targets })
}
