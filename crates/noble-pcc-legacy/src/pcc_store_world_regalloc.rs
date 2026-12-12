#![forbid(unsafe_code)]
//! Trusted consumer-owned Register-Allocated `StoreWorld` PCC verifier & Lean renderer.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, BuiltinCalleeKind, CalleeRegistry, LoadWidth, ResolvedCallee, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, resolve_and_validate_builtin_callee, MemRegionClass,
    ResolvedStoreWorldCallee, ResolvedSwImport, StoreWidth, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt,
    UnifiedStoreWorldCallee,
};
use noble_ssa::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
    PermitProductionSpec, PortableSwContract, SwImportId,
};
use noble_ssa::pcc_ssa::PccElfError;

use noble_pcc::pcc_elf::LeanTrustOptions;
use crate::pcc_store_world::{
    emit_builtin_linked_callee_entry, emit_lean_list_mem_proof, emit_sw_child_prog_pre_bytes,
    emit_sw_child_res_and_binding, emit_sw_pre_map_sound_body, fmt_lean_sw_entry_pre,
    fmt_lean_sw_stmt, format_lean_byte_chunks, resolve_sw_grandchild, validate_callee_store_pin,
    verify_and_read_sw_callee_olean_binding_with_trust, AdmittedStoreWorldCalleeOlean,
    AuthenticatedSwCalleeBinding, CanonicalStoreWorldCalleeIds,
};

pub use noble_pcc::pcc_store_world_regalloc::{
    PCC_REGALLOC_RECEIPT_SCHEMA, PCC_SW_STORE_CANONICAL_CONTRACT_NAME,
    PCC_SW_STORE_PORTABLE_SPEC_DOMAIN,
};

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
            spec_id_override: None,
            contract_name: None,
            param_kinds_override: None,
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: Vec::new(),
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: Vec::new(),
                required_authorities: Vec::new(),
            },
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwImportRolePolicy {
    bindings_by_portable_prog: BTreeMap<[u8; 32], SwImportRoleBinding>,
    require_explicit_binding_for_all: bool,
}

impl SwImportRolePolicy {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn strict() -> Self {
        Self {
            bindings_by_portable_prog: BTreeMap::new(),
            require_explicit_binding_for_all: true,
        }
    }

    pub fn bind_program(
        &mut self,
        prog: &StoreWorldSsaProgram,
        binding: SwImportRoleBinding,
    ) -> Result<SwImportId, PccElfError> {
        let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
            ra_err(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
            )
        })?;
        let (import_id, _, _) = derive_sw_import_id_with_role_binding(prog, &binding)?;
        self.bind_portable_prog_blake3(portable_prog_b3, binding)?;
        Ok(import_id)
    }

    pub fn bind_portable_prog_blake3(
        &mut self,
        portable_prog_blake3: [u8; 32],
        binding: SwImportRoleBinding,
    ) -> Result<(), PccElfError> {
        if let Some(existing) = self.bindings_by_portable_prog.get(&portable_prog_blake3) {
            return if existing == &binding {
                Ok(())
            } else {
                Err(ra_err(
                    "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    "conflicting SwImportRoleBinding registered for identical portable_prog_blake3",
                ))
            };
        }
        self.bindings_by_portable_prog.insert(portable_prog_blake3, binding);
        Ok(())
    }

    pub fn binding_for_portable_prog(
        &self,
        portable_prog_blake3: &[u8; 32],
    ) -> Option<&SwImportRoleBinding> {
        self.bindings_by_portable_prog.get(portable_prog_blake3)
    }

    pub fn is_strict(&self) -> bool {
        self.require_explicit_binding_for_all
    }

    pub fn len(&self) -> usize {
        self.bindings_by_portable_prog.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings_by_portable_prog.is_empty()
    }
}

pub fn derive_sw_import_id_with_role_binding(
    prog: &StoreWorldSsaProgram,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    let SwImportRoleBinding {
        ref spec_id_override,
        ref contract_name,
        ref param_kinds_override,
        ref produces_permit,
        ref consumes_permit,
        ref owned_effects,
    } = *binding;

    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
            .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?,
    };
    let entry_pre = prog.entry_pre();
    let param_kinds = match param_kinds_override {
        Some(explicit) => explicit.clone(),
        None => (0..prog.arity())
            .map(|arg_idx| {
                let max_in = |xs: &[(usize, u64)]| {
                    xs.iter()
                        .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n))
                        .max()
                };
                if let Some(byte_len) = max_in(&entry_pre.writable_const) {
                    ParamContractKind::WritableBuffer { byte_len }
                } else if let Some(byte_len) = max_in(&entry_pre.readable_const) {
                    ParamContractKind::ReadableBuffer { byte_len }
                } else {
                    ParamContractKind::Scalar
                }
            })
            .collect(),
    };
    let contract = PortableSwContract {
        spec_id,
        contract_name: contract_name
            .clone()
            .unwrap_or_else(|| PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string()),
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: produces_permit.clone(),
        consumes_permit: consumes_permit.clone(),
    };
    let owned_effects_cloned = owned_effects.clone();
    let import_id = SwImportId::derive(prog, &contract, &owned_effects_cloned).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()),
        )
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}

pub fn derive_canonical_sw_import_id_for_program(
    prog: &StoreWorldSsaProgram,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_with_role_binding(prog, &SwImportRoleBinding::default())
}
pub const REGALLOC_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-map/v1";
pub const REGALLOC_LINKED_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-linked-map/v1";
pub const MAX_CANONICAL_LINKED_FRAME_BYTES: usize = 32_768;
pub const PCC_REGALLOC_STMT_DOMAIN: &str = "noble-pcc-regalloc-stmt/v1";
pub const PCC_REGALLOC_LINKED_STMT_DOMAIN: &str = "noble-pcc-regalloc-linked-stmt/v1";
pub const PINNED_REGALLOC_SEMANTICS_BLAKE3: &str =
    "50e00d5978c9dcb1f43b568d1b9ecb51e7ba4b577eab14aeccdb3d457f2b1712";
pub const PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3: &str =
    "218d4f48bd7c9ccb0bf69356905e6060bedc8c0f2a1a4eeed2976ac9a6f47014";
pub const REGALLOC_LEAN_CHUNK_BYTES: usize = 32;
pub const DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 300_000;
/// Exact diagnostic for a leaf (`X86_64RegAllocSem`) program that accesses a memory region class
/// the leaf semantics does not model. Only `Ram` is modelled; MMIO volatile accesses require a
/// volatile-aware machine model and are refused at the leaf boundary.
pub const E_PCC_REGALLOC_VOLATILE_UNSUPPORTED: &str = "E_PCC_REGALLOC_VOLATILE_UNSUPPORTED";
/// Exact diagnostic for a release request on the leaf register-allocation route.
///
/// `X86_64RegAllocSem.regalloc_elf_sound` executes the exact ELF bytes and compares the final
/// machine state with `evalRegAllocSource` of the *lowered* `RegAllocProg`. That proves
/// byte-level translation validation of the lowered program under heap/stack disjointness, but it
/// does NOT prove source equivalence to the consumer-parsed `.nssa` `StoreWorldProg`
/// (`evalStoreWorldProg`), access safety (`checkStoreWorldSafe[WithCallees]`), or that the entry
/// precondition is inhabited (`checkSWEntryPreSat`). A leaf release receipt would therefore
/// credit those stronger claims without proof, so release custody refuses it until the leaf path
/// carries those obligations. The source-refining `X86_64RegAllocLinkedSem` route proves all three
/// and remains the release-capable route.
pub const E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED: &str = "E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED";
/// Exact diagnostic for an entry precondition that is not constructively inhabited.
pub const E_PCC_REGALLOC_ENTRY_PRE_UNINHABITED: &str = "E_PCC_REGALLOC_ENTRY_PRE_UNINHABITED";
pub const ALLOCATABLE_REG_NAMES: &[&str] =
    &["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"];
const CALLEE_SAVED_ALLOC_REGS: &[&str] = &["rbx", "r12", "r13", "r14", "r15"];

fn ra_err(code: &'static str, msg: impl Into<String>) -> PccElfError { PccElfError::new(code, msg) }
fn invalid_alloc(msg: impl Into<String>) -> PccElfError { ra_err("E_PCC_REGALLOC_ALLOC_MAP_INVALID", msg) }
macro_rules! bail_ra { ($code:expr, $($arg:tt)+) => { return Err(ra_err($code, format!($($arg)+))) }; }
macro_rules! ensure_ra { ($cond:expr, $code:expr, $($arg:tt)+) => { if !($cond) { bail_ra!($code, $($arg)+); } }; }

/// Refuse a memory access whose `MemRegionClass` the leaf `X86_64RegAllocSem` machine does not
/// model. The leaf evaluator treats every load/store as an ordinary `Ram` access; accepting an
/// `MmioVolatile` operation there would silently erase its volatile semantics.
pub fn ensure_leaf_ram_region(rc: MemRegionClass) -> Result<(), PccElfError> {
    match rc {
        MemRegionClass::Ram => Ok(()),
        MemRegionClass::MmioVolatile => Err(ra_err(
            E_PCC_REGALLOC_VOLATILE_UNSUPPORTED,
            "leaf `X86_64RegAllocSem` models only `MemRegionClass::Ram` loads/stores; volatile MMIO operations have no leaf model and are refused until one is proved",
        )),
    }
}

/// Message for [`E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED`].
pub fn leaf_release_unsupported_message() -> &'static str {
    "leaf `X86_64RegAllocSem` proves only byte-level translation validation of the LOWERED program (`regalloc_elf_validates` plus `regalloc_elf_sound` comparing against `evalRegAllocSource regallocProg` under heap/stack disjointness). It does not prove (1) source equivalence to the consumer-parsed `.nssa` `StoreWorldProg` (`evalStoreWorldProg`), (2) access safety (`checkStoreWorldSafe`/`checkStoreWorldSafeWithCallees`), or (3) that the entry precondition is inhabited (`checkSWEntryPreSat`). Release receipts are therefore refused on the leaf route; use the source-refining `X86_64RegAllocLinkedSem` route, which proves all three, or rerun without release custody for a translation-validation diagnostic."
}

/// Whether a leaf run requests exactly the release-custody shape whose receipt the leaf theorems
/// cannot support. Diagnostics (single-kernel, unpinned semantics, or dev custody) remain allowed.
pub fn leaf_release_is_refused(
    pinned_release_custody: bool,
    independent_kernel: bool,
    semantics_pinned: bool,
) -> bool {
    pinned_release_custody && independent_kernel && semantics_pinned
}

/// Consumer-side constructive non-vacuity check mirroring Lean's `checkSWEntryPreSat`.
///
/// Returns `true` only when every `readableConst`/`writableConst`/`readableSlices`/
/// `writableTables`/`argBounds` clause is mutually consistent and realizable without 64-bit
/// wraparound, so a source-refinement theorem with `SWEntryPreSat pre init writable` is not
/// vacuous. This is a necessary Rust-side precheck; the release-capable linked route additionally
/// compiles the Lean `checkSWEntryPreSat_sound_full` witness (`ra_entry_pre_nonvacuous`).
pub fn check_store_world_entry_pre_sat(pre: &StoreWorldEntryPre) -> bool {
    let two_pow_62: u64 = 1u64 << 62;
    let ptr_hi: u64 = two_pow_62.saturating_sub(1);
    let is_ptr_arg = |i: usize| {
        pre.readable_const.iter().any(|&(a, _)| a == i)
            || pre.writable_const.iter().any(|&(a, _)| a == i)
            || pre.readable_slices.iter().any(|&(p, _, _)| p == i)
            || pre.writable_tables.iter().any(|t| t.ptr_arg == i)
    };
    let arg_lo = |i: usize| {
        pre.arg_bounds
            .iter()
            .filter(|&&(a, _, _)| a == i)
            .map(|&(_, lo, _)| lo)
            .max()
            .unwrap_or(0)
    };
    let arg_hi = |i: usize| {
        let mut hi = if is_ptr_arg(i) { ptr_hi } else { u64::MAX };
        for &(a, _, h) in &pre.arg_bounds {
            if a == i {
                hi = hi.min(h);
            }
        }
        for &(_, len_arg, max_len) in &pre.readable_slices {
            if len_arg == i {
                hi = hi.min(max_len);
            }
        }
        for t in &pre.writable_tables {
            if t.cap_arg == i {
                hi = hi.min(t.max_cap);
            }
        }
        hi
    };
    pre.readable_const.iter().all(|&(_, n)| n < two_pow_62)
        && pre.writable_const.iter().all(|&(_, n)| n < two_pow_62)
        && pre.readable_slices.iter().all(|&(_, _, max_len)| max_len < two_pow_62)
        && pre.writable_tables.iter().all(|t| {
            t.elem_stride.is_power_of_two()
                && t.elem_stride.trailing_zeros() < 30
                && (u128::from(t.max_cap) + 1) * u128::from(t.elem_stride) < (1u128 << 62)
        })
        && pre
            .arg_bounds
            .iter()
            .all(|&(a, lo, hi)| lo <= hi && (a < 4 || lo == 0))
        && (0..4).all(|i| arg_lo(i) <= arg_hi(i))
}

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
    pub fn frame_bytes(&self) -> usize { self.frame_bytes }
    pub fn static_stack_bound_bytes(&self) -> usize { self.static_stack_bound_bytes }
    pub fn caller_text_len(&self) -> usize { self.caller_text_len }
    pub fn whole_linked_text_len(&self) -> usize { self.whole_linked_text_len }
    pub fn callees(&self) -> &[VerifiedLinkedRegallocCallee] { &self.callees }
    pub fn admitted_sw_oleans(&self) -> &[AdmittedStoreWorldCalleeOlean] { &self.admitted_sw_oleans }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocEmitModeInput { OptimizedLeaf, CanonicalLinkedPcc }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeAbiKindInput { StackStoreWorld, RegallocStoreWorld, BuiltinLeaf }

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RegallocLinkedSlotLocInput {
    Reg { reg: String },
    Spill { disp: u32, fits_disp8: bool },
    Const { value: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedSlotEntryInput {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocLinkedSlotLocInput,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocLinkedCalleePlacementInput {
    pub callee_idx: usize, pub name: String, pub selector_kind: RegallocCalleeSelectorKindInput,
    pub callee_hash: String, pub abi_kind: RegallocCalleeAbiKindInput, pub target_offset: usize,
    pub byte_len: usize, pub arity: usize, pub static_stack_bytes: usize, pub raw_text_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocLinkedAllocMapInput {
    pub schema: String, pub emit_mode: RegallocEmitModeInput, pub fn_name: String, pub ssa_blake3: String,
    pub arg_count: usize, pub num_slots: usize, pub ret_slot: usize,
    pub slot_locations: Vec<RegallocLinkedSlotEntryInput>, pub callee_saved_pushed: Vec<String>,
    pub frame_bytes: usize, pub max_spill_off: u32, pub wide_spills_triggered: bool,
    pub caller_stack_bytes: usize, pub max_child_call_stack_bytes: usize, pub static_stack_bound_bytes: usize,
    pub pre_call_rsp_16_aligned: bool, pub reg_pool: Vec<String>, pub regs_allocated: usize,
    pub spilled_slots: usize, pub spill_frame_slots: usize, pub const_folded_slots: usize,
    pub callee_placements: Vec<RegallocLinkedCalleePlacementInput>,
}

#[derive(Clone, Debug)]
pub struct DerivedSwImportCatalog<'a> {
    catalog: ExactImportCatalog,
    pub by_import_id: BTreeMap<String, Vec<&'a StoreWorldCalleeRecord>>,
    bindings_by_import_id: BTreeMap<SwImportId, SwImportRoleBinding>,
}

impl<'a> DerivedSwImportCatalog<'a> {
    pub fn catalog(&self) -> &ExactImportCatalog { &self.catalog }
    pub fn records_for_import_id(&self, import_id: &SwImportId) -> Option<&[&'a StoreWorldCalleeRecord]> {
        self.by_import_id.get(&import_id.to_hex()).map(Vec::as_slice)
    }
    pub fn role_binding_for_import_id(&self, import_id: &SwImportId) -> Option<&SwImportRoleBinding> {
        self.bindings_by_import_id.get(import_id)
    }
}

fn check_linked_ram_only_effects(stmt: &StoreWorldStmt) -> Result<(), PccElfError> {
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::SetConst { dst: _, imm: _ } | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp { op: _, dst: _, lhs: _, rhs: _ }
        | StoreWorldStmt::Call { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | StoreWorldStmt::CallSW { dst: _, callee_idx: _, callee_hash: _, args: _ } => Ok(()),
        StoreWorldStmt::Load { rc, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::LoadBE { rc, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::Store { rc, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::StoreBE { rc, width: _, base: _, idx: _, val: _ } => {
            ensure_ra!(*rc == MemRegionClass::Ram, "E_PCC_REGALLOC_UNSUPPORTED_OP", "X86_64RegAllocLinkedSem refuses non-Ram memory region class `{rc:?}`");
            Ok(())
        }
        StoreWorldStmt::IfNz { cond: _, then_body, else_body } => { check_linked_ram_only_effects(then_body)?; check_linked_ram_only_effects(else_body) }
        StoreWorldStmt::ForLoop { count_slot: _, iter_slot: _, body } => check_linked_ram_only_effects(body),
        StoreWorldStmt::BreakIf { cond_slot } => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "legacy X86_64RegAllocLinkedSem does not support break_if (cond_slot={cond_slot}); use NobleBoundedBreakSem"),
        StoreWorldStmt::Pair(a, b) => { check_linked_ram_only_effects(a)?; check_linked_ram_only_effects(b) }
    }
}

fn ra_spill_inst_len(disp: u32) -> usize { if disp <= 128 { 4 } else { 7 } }
fn ra_mov_imm_len(dst_is_ext: bool, imm: u64) -> usize {
    if imm == 0 { if dst_is_ext { 3 } else { 2 } }
    else if imm < (1u64 << 31) { if dst_is_ext { 6 } else { 5 } } else { 10 }
}
fn ra_load_loc_to_reg_len(dst_reg: Option<LeanGpr>, loc: LeanLinkedSlotLoc) -> usize {
    match loc {
        LeanLinkedSlotLoc::Reg(r) => if dst_reg == Some(r) { 0 } else { 3 },
        LeanLinkedSlotLoc::Spill(d) => ra_spill_inst_len(d),
        LeanLinkedSlotLoc::Const(imm) => ra_mov_imm_len(dst_reg.is_some_and(LeanGpr::is_ext), imm),
    }
}
fn ra_store_non_alloc_reg_to_loc_len(loc: LeanLinkedSlotLoc) -> Result<usize, PccElfError> {
    match loc {
        LeanLinkedSlotLoc::Reg(_) => Ok(3),
        LeanLinkedSlotLoc::Spill(d) => Ok(ra_spill_inst_len(d)),
        LeanLinkedSlotLoc::Const(_) => Err(invalid_alloc("cannot store runtime value into const-folded slot")),
    }
}
fn ra_binop_core_len(op: ScalarBinOp) -> usize {
    match op {
        ScalarBinOp::Add | ScalarBinOp::Sub | ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor | ScalarBinOp::Shl | ScalarBinOp::Shr => 3,
        ScalarBinOp::Mul => 4,
        ScalarBinOp::Eq | ScalarBinOp::Ne | ScalarBinOp::Ult | ScalarBinOp::Ule | ScalarBinOp::Slt | ScalarBinOp::Sle => 9,
    }
}
fn ra_load_mem_core_len(w: LoadWidth) -> usize { match w { LoadWidth::U8 | LoadWidth::U16 => 5, LoadWidth::U32 | LoadWidth::U64 => 4 } }
fn ra_bswap_load_len(w: LoadWidth) -> usize { match w { LoadWidth::U8 => 0, LoadWidth::U16 => 4, LoadWidth::U32 => 2, LoadWidth::U64 => 3 } }
fn ra_store_mem_core_len(w: StoreWidth) -> usize { match w { StoreWidth::U8 | StoreWidth::U32 | StoreWidth::U64 => 4, StoreWidth::U16 => 5 } }
fn ra_bswap_store_len(w: StoreWidth) -> usize { match w { StoreWidth::U8 => 0, StoreWidth::U16 => 4, StoreWidth::U32 => 2, StoreWidth::U64 => 3 } }

fn compute_ra_stmt_len(stmt: &StoreWorldStmt, slot_locs: &[LeanLinkedSlotLoc]) -> Result<usize, PccElfError> {
    let get = |s: usize| slot_locs.get(s).copied().ok_or_else(|| invalid_alloc(format!("slot {s} out of bounds for linked alloc-map")));
    let ld = |s: usize| Ok::<_, PccElfError>(ra_load_loc_to_reg_len(None, get(s)?));
    match stmt {
        StoreWorldStmt::Nop => Ok(0),
        StoreWorldStmt::SetConst { dst, imm } => Ok(match get(*dst)? {
            LeanLinkedSlotLoc::Const(_) => 0,
            LeanLinkedSlotLoc::Reg(r) => ra_mov_imm_len(r.is_ext(), *imm),
            LeanLinkedSlotLoc::Spill(d) => (ra_mov_imm_len(false, *imm)).saturating_add(ra_spill_inst_len(d)),
        }),
        StoreWorldStmt::Copy { dst, src } => {
            let loc_src = get(*src)?;
            match get(*dst)? {
                LeanLinkedSlotLoc::Reg(r) => Ok(ra_load_loc_to_reg_len(Some(r), loc_src)),
                LeanLinkedSlotLoc::Spill(d) => Ok((ra_load_loc_to_reg_len(None, loc_src)).saturating_add(ra_spill_inst_len(d))),
                LeanLinkedSlotLoc::Const(_) => Err(invalid_alloc(format!("copy destination slot {dst} cannot be const-folded"))),
            }
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => Ok((((ld(*lhs)?).saturating_add(ld(*rhs)?)).saturating_add(ra_binop_core_len(*op))).saturating_add(ra_store_non_alloc_reg_to_loc_len(get(*dst)?)?)),
        StoreWorldStmt::Load { rc: _, width, dst, base, idx } => Ok((((ld(*base)?).saturating_add(ld(*idx)?)).saturating_add(ra_load_mem_core_len(*width))).saturating_add(ra_store_non_alloc_reg_to_loc_len(get(*dst)?)?)),
        StoreWorldStmt::LoadBE { rc: _, width, dst, base, idx } => Ok(((((ld(*base)?).saturating_add(ld(*idx)?)).saturating_add(ra_load_mem_core_len(*width))).saturating_add(ra_bswap_load_len(*width))).saturating_add(ra_store_non_alloc_reg_to_loc_len(get(*dst)?)?)),
        StoreWorldStmt::Store { rc: _, width, base, idx, val } => Ok((((ld(*base)?).saturating_add(ld(*idx)?)).saturating_add(ld(*val)?)).saturating_add(ra_store_mem_core_len(*width))),
        StoreWorldStmt::StoreBE { rc: _, width, base, idx, val } => Ok(((((ld(*base)?).saturating_add(ld(*idx)?)).saturating_add(ld(*val)?)).saturating_add(ra_bswap_store_len(*width))).saturating_add(ra_store_mem_core_len(*width))),
        StoreWorldStmt::Call { dst, callee_idx: _, callee_hash: _, args } | StoreWorldStmt::CallSW { dst, callee_idx: _, callee_hash: _, args } => {
            let mut arg_len = 0usize;
            for &a in args { arg_len = arg_len.saturating_add(ld(a)?); }
            Ok((arg_len.saturating_add(5)).saturating_add(ra_store_non_alloc_reg_to_loc_len(get(*dst)?)?))
        }
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            let test_len = match get(*cond)? { LeanLinkedSlotLoc::Reg(_) => 3, other => (ra_load_loc_to_reg_len(None, other)).saturating_add(3) };
            Ok((((test_len.saturating_add(6)).saturating_add(compute_ra_stmt_len(then_body, slot_locs)?)).saturating_add(5)).saturating_add(compute_ra_stmt_len(else_body, slot_locs)?))
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            let (loc_cnt, loc_iter) = (get(*count_slot)?, get(*iter_slot)?);
            let (init_len, inc_len) = match loc_iter {
                LeanLinkedSlotLoc::Reg(r) => (if r.is_ext() { 3 } else { 2 }, 3),
                LeanLinkedSlotLoc::Spill(d) => { let s = ra_spill_inst_len(d); (usize::saturating_add(2, s), (s.saturating_add(3)).saturating_add(s)) }
                LeanLinkedSlotLoc::Const(_) => return Err(invalid_alloc(format!("forLoop iter_slot {iter_slot} cannot be const-folded"))),
            };
            Ok(((((((init_len.saturating_add(ra_load_loc_to_reg_len(None, loc_iter))).saturating_add(ra_load_loc_to_reg_len(None, loc_cnt))).saturating_add(3)).saturating_add(6)).saturating_add(compute_ra_stmt_len(body, slot_locs)?)).saturating_add(inc_len)).saturating_add(5))
        }
        StoreWorldStmt::BreakIf { cond_slot } => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "legacy X86_64RegAllocLinkedSem does not support break_if (cond_slot={cond_slot})"),
        StoreWorldStmt::Pair(a, b) => Ok((compute_ra_stmt_len(a, slot_locs)?).saturating_add(compute_ra_stmt_len(b, slot_locs)?)),
    }
}

fn compute_ra_caller_len(prog: &StoreWorldSsaProgram, arg_count: usize, slot_locs: &[LeanLinkedSlotLoc], saved_callee_regs: &[LeanGpr], frame_bytes: usize) -> Result<usize, PccElfError> {
    let saved_len: usize = saved_callee_regs.iter().map(|r| if r.is_ext() { 2 } else { 1 }).sum();
    let rsp_adj = if frame_bytes <= 127 { 4 } else { 7 };
    let pro_save = saved_len.saturating_add(if frame_bytes > 0 { usize::saturating_add(4, rsp_adj) } else { 0 });
    let mut pro_arg = 0usize;
    for idx in 0..arg_count {
        let loc = slot_locs.get(idx).copied().ok_or_else(|| invalid_alloc(format!("entry argument slot {idx} out of bounds")))?;
        pro_arg = pro_arg.saturating_add(ra_store_non_alloc_reg_to_loc_len(loc)?);
    }
    let body_len = compute_ra_stmt_len(prog.body(), slot_locs)?;
    let ret_loc = slot_locs.get(prog.ret_slot()).copied().ok_or_else(|| invalid_alloc(format!("ret_slot {} out of bounds", prog.ret_slot())))?;
    let epi = (((ra_load_loc_to_reg_len(None, ret_loc)).saturating_add(if frame_bytes > 0 { rsp_adj.saturating_add(1) } else { 0 })).saturating_add(saved_len)).saturating_add(1);
    Ok(((pro_save.saturating_add(pro_arg)).saturating_add(body_len)).saturating_add(epi))
}

fn compute_max_child_call_stack(stmt: &StoreWorldStmt, callees: &[VerifiedLinkedRegallocCallee]) -> usize {
    match stmt {
        StoreWorldStmt::Call { callee_idx, dst: _, callee_hash: _, args: _ } | StoreWorldStmt::CallSW { callee_idx, dst: _, callee_hash: _, args: _ } => {
            callees.get(*callee_idx).map_or(0, |c| 8usize.saturating_add(c.static_stack_bytes))
        }
        StoreWorldStmt::IfNz { cond: _, then_body, else_body } => compute_max_child_call_stack(then_body, callees).max(compute_max_child_call_stack(else_body, callees)),
        StoreWorldStmt::ForLoop { count_slot: _, iter_slot: _, body } => compute_max_child_call_stack(body, callees),
        StoreWorldStmt::Pair(a, b) => compute_max_child_call_stack(a, callees).max(compute_max_child_call_stack(b, callees)),
        StoreWorldStmt::Nop | StoreWorldStmt::SetConst { dst: _, imm: _ } | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp { op: _, dst: _, lhs: _, rhs: _ } | StoreWorldStmt::Load { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ } | StoreWorldStmt::Store { rc: _, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => 0,
    }
}

fn certified_parsed_prog<'a>(rec: &'a StoreWorldCalleeRecord, ctx: &str) -> Result<(&'a StoreWorldSsaProgram, &'a [(usize, usize)]), PccElfError> {
    match &rec.origin {
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: _, lean_module: _, lean_callee_fn: _, lean_contract_theorem: _, lean_frame_theorem: _,
            lean_resource_theorem: _, olean_dir: _, olean_blake3: _, callee_target_offsets, parsed_prog,
        } => Ok((parsed_prog, callee_target_offsets.as_slice())),
        StoreWorldCalleeOrigin::Builtin { name } => bail_ra!("E_SW_STORE_BUILTIN_FORBIDDEN", "{ctx} `{name}`"),
    }
}

fn authenticate_sw_callee_and_transitive_oleans(
    rec: &StoreWorldCalleeRecord, sw_store: &StoreWorldCalleeStore, sw_semantics_blake3: &str,
    trust: &LeanTrustOptions, seen_mods: &mut BTreeSet<String>, admitted_out: &mut Vec<AdmittedStoreWorldCalleeOlean>,
) -> Result<CanonicalStoreWorldCalleeIds, PccElfError> {
    let admitted = verify_and_read_sw_callee_olean_binding_with_trust(rec, sw_semantics_blake3, trust)?;
    let canon_ids = admitted.canon_ids().clone();
    if seen_mods.insert(canon_ids.lean_module().to_string()) { admitted_out.push(admitted); }
    let (parsed_prog, callee_target_offsets) = certified_parsed_prog(rec, "StoreWorld callee has forbidden non-CertifiedStoreWorld origin")?;
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();
    for u in parsed_prog.unified_link_callees() {
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                ensure_ra!(offset_map.contains_key(&gc.callee_idx), "E_PCC_SW_CALLEE_BINDING_MISMATCH", "StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}", rec.canonical_name, gc.callee_idx);
                let gc_rec = sw_store.find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
                    .ok_or_else(|| ra_err("E_PCC_SW_CALLEE_BINDING_MISMATCH", format!("transitive StoreWorld callee `{}` missing from authenticated --callee-store", gc.canonical_name)))?;
                authenticate_sw_callee_and_transitive_oleans(gc_rec, sw_store, sw_semantics_blake3, trust, seen_mods, admitted_out)?;
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                ensure_ra!(offset_map.contains_key(&b.callee_idx), "E_PCC_SW_CALLEE_BINDING_MISMATCH", "StoreWorld callee `{}` missing callee_target_offsets for builtin `{}`", rec.canonical_name, b.canonical_name);
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b).map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                CalleeRegistry::verify_record_integrity(&canon_rec).map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                ensure_ra!(kind == BuiltinCalleeKind::Fnv1aHashU8, "E_PCC_REGALLOC_UNSUPPORTED_CALLEE", "transitive builtin callee kind `{kind:?}` inside `{}` is not yet supported by X86_64RegAllocLinkedSem", rec.canonical_name);
            }
        }
    }
    Ok(canon_ids)
}

pub fn derive_sw_import_id_for_record_with_role_binding(rec: &StoreWorldCalleeRecord, binding: &SwImportRoleBinding) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    let (parsed_prog, _) = certified_parsed_prog(rec, "cannot derive SwImportId for forbidden Builtin store record")?;
    derive_sw_import_id_with_role_binding(parsed_prog, binding)
}

pub fn derive_canonical_sw_import_id_for_record(rec: &StoreWorldCalleeRecord) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_for_record_with_role_binding(rec, &SwImportRoleBinding::default())
}

pub fn derive_sw_import_id_for_record_with_policy(rec: &StoreWorldCalleeRecord, role_policy: &SwImportRolePolicy) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet, SwImportRoleBinding), PccElfError> {
    let (parsed_prog, _) = certified_parsed_prog(rec, "cannot derive SwImportId for forbidden Builtin store record")?;
    let portable_prog_b3 = compute_portable_store_world_prog_blake3(parsed_prog)
        .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("failed hashing portable StoreWorld program `{}`: {e}", rec.canonical_name)))?;
    let binding = match role_policy.binding_for_portable_prog(&portable_prog_b3) {
        Some(b) => b.clone(),
        None if role_policy.is_strict() => bail_ra!("E_PCC_REGALLOC_SELECTOR_MISMATCH", "strict SwImportRolePolicy missing explicit role binding for store callee `{}`", rec.canonical_name),
        None => SwImportRoleBinding::default(),
    };
    let (import_id, contract, owned_effects) = derive_sw_import_id_with_role_binding(parsed_prog, &binding)?;
    Ok((import_id, contract, owned_effects, binding))
}

pub fn build_derived_sw_import_catalog<'a>(store: &'a StoreWorldCalleeStore, role_policy: &SwImportRolePolicy) -> Result<DerivedSwImportCatalog<'a>, PccElfError> {
    let (mut catalog, mut by_import_id, mut bindings_by_import_id) = (ExactImportCatalog::new(), BTreeMap::<String, Vec<&'a StoreWorldCalleeRecord>>::new(), BTreeMap::new());
    for rec in store.all() {
        let (parsed_prog, _) = certified_parsed_prog(rec, "forbidden Builtin record in authenticated callee store")?;
        let (import_id, contract, owned_effects, binding) = derive_sw_import_id_for_record_with_policy(rec, role_policy)?;
        let import_hex = import_id.to_hex();
        ensure_ra!(import_hex != rec.raw_text_blake3.as_str() && import_hex != rec.text_blake3.as_str() && import_hex != rec.ssa_blake3.as_str(), "E_PCC_REGALLOC_SELECTOR_MISMATCH", "derived SwImportId `{import_hex}` collided with legacy hash domain for `{}`", rec.canonical_name);
        let registered = catalog.register(&rec.canonical_name, parsed_prog, contract, owned_effects)
            .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("failed registering `{}` in derived ExactImportCatalog: {e}", rec.canonical_name)))?;
        ensure_ra!(registered == import_id, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "catalog registration SwImportId `{registered}` disagreed with derived `{import_id}`");
        catalog.record_legacy_wrong_domain_hash(rec.raw_text_blake3.clone(), "raw_text_blake3");
        catalog.record_legacy_wrong_domain_hash(rec.text_blake3.clone(), "text_blake3");
        by_import_id.entry(import_hex).or_default().push(rec);
        bindings_by_import_id.insert(import_id, binding);
    }
    Ok(DerivedSwImportCatalog { catalog, by_import_id, bindings_by_import_id })
}

enum ExpectedLinkedCallee<'a> { Builtin(&'a ResolvedCallee), StoreWorldV1(&'a ResolvedStoreWorldCallee), SwImportV2(&'a ResolvedSwImport) }
impl<'a> ExpectedLinkedCallee<'a> {
    fn callee_idx(&self) -> usize { match self { Self::Builtin(c) => c.callee_idx, Self::StoreWorldV1(c) => c.callee_idx, Self::SwImportV2(c) => c.callee_idx } }
}

fn sw_stmt_has_call(stmt: &StoreWorldStmt) -> bool {
    match stmt {
        StoreWorldStmt::Call { callee_idx: _, dst: _, callee_hash: _, args: _ }
        | StoreWorldStmt::CallSW { callee_idx: _, dst: _, callee_hash: _, args: _ } => true,
        StoreWorldStmt::IfNz { cond: _, then_body, else_body } => {
            sw_stmt_has_call(then_body) || sw_stmt_has_call(else_body)
        }
        StoreWorldStmt::ForLoop { count_slot: _, iter_slot: _, body } => sw_stmt_has_call(body),
        StoreWorldStmt::Pair(a, b) => sw_stmt_has_call(a) || sw_stmt_has_call(b),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp { op: _, dst: _, lhs: _, rhs: _ }
        | StoreWorldStmt::Load { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
        | StoreWorldStmt::Store { rc: _, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => false,
    }
}

pub fn validate_and_build_linked_regalloc_plan(
    prog: &StoreWorldSsaProgram, alloc_map: &RegallocLinkedAllocMapInput, elf_text_bytes: &[u8],
    store_snapshot: Option<&CheckedCalleeStoreSnapshot>, sw_semantics_blake3: &str,
    trust: &LeanTrustOptions, role_policy: &SwImportRolePolicy,
) -> Result<ValidatedLinkedRegallocPlan, PccElfError> {
    let RegallocLinkedAllocMapInput {
        ref schema, emit_mode, ref fn_name, ref ssa_blake3, arg_count, num_slots, ret_slot,
        ref slot_locations, ref callee_saved_pushed, frame_bytes, max_spill_off, wide_spills_triggered,
        caller_stack_bytes, max_child_call_stack_bytes, static_stack_bound_bytes, pre_call_rsp_16_aligned,
        ref reg_pool, regs_allocated, spilled_slots, spill_frame_slots, const_folded_slots, ref callee_placements,
    } = *alloc_map;
    ensure_ra!(schema == REGALLOC_LINKED_ALLOC_MAP_SCHEMA, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map schema `{schema}` != `{REGALLOC_LINKED_ALLOC_MAP_SCHEMA}`");
    ensure_ra!(emit_mode == RegallocEmitModeInput::CanonicalLinkedPcc, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map emit_mode `{emit_mode:?}` must be `canonical_linked_pcc`");
    ensure_ra!(fn_name == prog.fn_name() && ssa_blake3 == prog.ssa_blake3(), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map fn_name/ssa_blake3 disagrees with `.nssa`");
    ensure_ra!(arg_count == prog.arity() && arg_count <= 4 && arg_count <= num_slots && num_slots == prog.num_slots() && num_slots > 0 && ret_slot == prog.ret_slot() && ret_slot < num_slots && slot_locations.len() == num_slots, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map arity/slot counts disagree with `.nssa`");
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect();
    ensure_ra!(reg_pool == &expected_pool, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map reg_pool disagrees with expected");
    ensure_ra!(frame_bytes <= MAX_CANONICAL_LINKED_FRAME_BYTES && frame_bytes % 8 == 0, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map frame_bytes ({frame_bytes}) invalid");
    check_linked_ram_only_effects(prog.body())?;
    ensure_ra!(
        check_store_world_entry_pre_sat(prog.entry_pre()),
        E_PCC_REGALLOC_ENTRY_PRE_UNINHABITED,
        "linked `.nssa` entry precondition is not constructively inhabited (`checkSWEntryPreSat` = false); `ra_entry_pre_nonvacuous` cannot be discharged"
    );
    let (saved_callee_regs, saved_set) = validate_callee_saved_pushed(callee_saved_pushed)?;
    let expected_caller_stack_bytes = saved_callee_regs.len().saturating_mul(8).saturating_add(if frame_bytes > 0 { frame_bytes.saturating_add(8) } else { 0 });
    let has_call_site = sw_stmt_has_call(prog.body());
    let stack_align_ok = !has_call_site || expected_caller_stack_bytes % 16 == 8;
    ensure_ra!(pre_call_rsp_16_aligned && stack_align_ok && caller_stack_bytes == expected_caller_stack_bytes, "E_PCC_REGALLOC_STACK_ALIGNMENT", "linked regalloc caller stack alignment/size mismatch ({caller_stack_bytes} vs {expected_caller_stack_bytes}, has_call_site={has_call_site})");

    let audit = SlotAccessAudit::audit(prog);
    let (mut slot_locs, mut count_reg, mut count_spill, mut count_const, mut distinct_spill_offs) = (Vec::with_capacity(num_slots), 0usize, 0usize, 0usize, BTreeSet::new());
    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocLinkedSlotEntryInput { slot, ref location } = *entry;
        ensure_ra!(slot == idx, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot_locations[{idx}] has mismatched slot index {slot}");
        match location {
            RegallocLinkedSlotLocInput::Reg { reg } => { slot_locs.push(LeanLinkedSlotLoc::Reg(validate_alloc_slot_gpr(idx, reg, &saved_set)?)); count_reg = count_reg.saturating_add(1); }
            RegallocLinkedSlotLocInput::Spill { disp, fits_disp8 } => {
                ensure_ra!(*disp >= 8 && (*disp as usize) <= frame_bytes && (*disp as usize) <= MAX_CANONICAL_LINKED_FRAME_BYTES && *disp % 8 == 0 && *fits_disp8 == (*disp <= 128), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot {idx} has invalid linked spill disp={disp}");
                distinct_spill_offs.insert(*disp); slot_locs.push(LeanLinkedSlotLoc::Spill(*disp)); count_spill = count_spill.saturating_add(1);
            }
            RegallocLinkedSlotLocInput::Const { value } => { validate_const_folded_slot(idx, arg_count, *value, &audit, "linked alloc-map")?; slot_locs.push(LeanLinkedSlotLoc::Const(*value)); count_const = count_const.saturating_add(1); }
        }
    }
    let derived_max_spill_off = distinct_spill_offs.iter().copied().max().unwrap_or(0);
    ensure_ra!(count_reg == regs_allocated && count_spill == spilled_slots && count_const == const_folded_slots && spill_frame_slots == distinct_spill_offs.len() && spill_frame_slots.saturating_mul(8) <= frame_bytes && max_spill_off == derived_max_spill_off && wide_spills_triggered == (derived_max_spill_off > 128), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "linked alloc-map summary disagrees with slot_locations");
    let caller_text_len = compute_ra_caller_len(prog, arg_count, &slot_locs, &saved_callee_regs, frame_bytes)?;
    ensure_ra!(caller_text_len <= elf_text_bytes.len(), "E_PCC_REGALLOC_BYTES_MISMATCH", "derived caller_text_len ({caller_text_len}) exceeds ELF `.text` length ({})", elf_text_bytes.len());
    ensure_ra!(prog.sw_callees().is_empty() || prog.sw_imports().is_empty(), "E_PCC_REGALLOC_SELECTOR_MISMATCH", "program cannot mix v1 sw_callees with v2 sw_imports");
    let mut expected_callees: Vec<ExpectedLinkedCallee<'_>> = prog.callees().iter().map(ExpectedLinkedCallee::Builtin)
        .chain(prog.sw_callees().iter().map(ExpectedLinkedCallee::StoreWorldV1))
        .chain(prog.sw_imports().iter().map(ExpectedLinkedCallee::SwImportV2)).collect();
    expected_callees.sort_by_key(ExpectedLinkedCallee::callee_idx);
    ensure_ra!(callee_placements.len() == expected_callees.len(), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "callee_placements.len() ({}) != parsed callees ({})", callee_placements.len(), expected_callees.len());

    let derived_sw_import_index = if !prog.sw_imports().is_empty() {
        let snapshot = store_snapshot.ok_or_else(|| ra_err("E_PCC_CALLEE_STORE_PIN_REQUIRED", "v2 SwImportId callees require authenticated --callee-store"))?;
        Some(build_derived_sw_import_catalog(snapshot.store(), role_policy)?)
    } else { None };
    let (mut verified_callees, mut seen_mods, mut admitted_sw_oleans, mut prev_end) = (Vec::with_capacity(expected_callees.len()), BTreeSet::new(), Vec::new(), caller_text_len);
    for (idx, (expected_callee, placement)) in expected_callees.iter().zip(callee_placements.iter()).enumerate() {
        let RegallocLinkedCalleePlacementInput { callee_idx, ref name, selector_kind, ref callee_hash, abi_kind, target_offset, byte_len, arity, static_stack_bytes, ref raw_text_blake3 } = *placement;
        ensure_ra!(callee_idx == idx && expected_callee.callee_idx() == idx, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "callee_placements[{idx}].callee_idx ({callee_idx}) != {idx}");
        let (rec_arity, rec_stack, rec_bytes, verified_kind) = match expected_callee {
            ExpectedLinkedCallee::Builtin(c) => {
                ensure_ra!(name == &c.canonical_name, "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "builtin name `{name}` != `{}`", c.canonical_name);
                ensure_ra!(selector_kind == RegallocCalleeSelectorKindInput::RawTextBlake3 && callee_hash == &c.raw_text_blake3 && raw_text_blake3 == &c.raw_text_blake3, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "builtin `{name}` selector/hash mismatch");
                ensure_ra!(abi_kind == RegallocCalleeAbiKindInput::BuiltinLeaf, "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH", "builtin `{name}` abi_kind `{abi_kind:?}` != builtin_leaf");
                let (kind, rec) = resolve_and_validate_builtin_callee(c).map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                CalleeRegistry::verify_record_integrity(&rec).map_err(|e| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                ensure_ra!(kind == BuiltinCalleeKind::Fnv1aHashU8, "E_PCC_REGALLOC_UNSUPPORTED_CALLEE", "builtin `{name}` ({kind:?}) unsupported");
                ensure_ra!(rec.raw_text_blake3 == *raw_text_blake3, "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "builtin `{name}` raw_text_blake3 mismatch");
                (rec.arity, rec.static_stack_bytes, rec.text_bytes, VerifiedLinkedCalleeKind::BuiltinFnv1a { raw_text_blake3: rec.raw_text_blake3 })
            }
            ExpectedLinkedCallee::StoreWorldV1(sw) => {
                ensure_ra!(name == &sw.canonical_name, "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "StoreWorld callee name `{name}` != `{}`", sw.canonical_name);
                ensure_ra!(selector_kind == RegallocCalleeSelectorKindInput::RawTextBlake3 && callee_hash == sw.raw_text_blake3.as_str() && raw_text_blake3 == sw.raw_text_blake3.as_str(), "E_PCC_REGALLOC_SELECTOR_MISMATCH", "StoreWorld `{name}` selector/hash mismatch");
                ensure_ra!(abi_kind == RegallocCalleeAbiKindInput::StackStoreWorld, "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH", "StoreWorld `{name}` abi_kind `{abi_kind:?}` != stack_store_world");
                let snapshot = store_snapshot.ok_or_else(|| ra_err("E_PCC_CALLEE_STORE_PIN_REQUIRED", format!("StoreWorld callee `{name}` requires authenticated --callee-store")))?;
                let rec = snapshot.store().find_by_ssa_and_raw_hash(sw.ssa_blake3.as_str(), sw.raw_text_blake3.as_str()).ok_or_else(|| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", format!("StoreWorld callee `{name}` missing from store")))?;
                let canon_ids = authenticate_sw_callee_and_transitive_oleans(rec, snapshot.store(), sw_semantics_blake3, trust, &mut seen_mods, &mut admitted_sw_oleans)?;
                (rec.arity, rec.static_stack_bytes, rec.text_bytes.clone(), VerifiedLinkedCalleeKind::StackStoreWorld { binding: Box::new(AuthenticatedSwCalleeBinding { canon_ids, record: rec.clone() }), selector_kind: RegallocCalleeSelectorKindInput::RawTextBlake3, call_site_hash: sw.raw_text_blake3.as_str().to_string() })
            }
            ExpectedLinkedCallee::SwImportV2(imp) => {
                ensure_ra!(selector_kind == RegallocCalleeSelectorKindInput::SwImportId && callee_hash == imp.import_id_hex.as_str() && callee_hash != raw_text_blake3, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "SwImportId `{name}` selector/hash mismatch");
                ensure_ra!(abi_kind == RegallocCalleeAbiKindInput::StackStoreWorld, "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH", "SwImportId `{name}` abi_kind `{abi_kind:?}` != stack_store_world");
                let snapshot = store_snapshot.ok_or_else(|| ra_err("E_PCC_CALLEE_STORE_PIN_REQUIRED", format!("SwImportId callee `{name}` requires authenticated --callee-store")))?;
                let import_index = derived_sw_import_index.as_ref().ok_or_else(|| ra_err("E_PCC_CALLEE_STORE_PIN_REQUIRED", "missing derived SwImportId index"))?;
                let candidates = import_index.by_import_id.get(imp.import_id_hex.as_str()).ok_or_else(|| ra_err("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", format!("SwImportId `{}` (`{name}`) missing from store", imp.import_id_hex)))?;
                let matched: Vec<&StoreWorldCalleeRecord> = candidates.iter().copied().filter(|c| c.raw_text_blake3.as_str() == raw_text_blake3.as_str()).collect();
                ensure_ra!(matched.len() == 1, "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "SwImportId `{}` (`{name}`) expected unique raw_text_blake3 match, found {}", imp.import_id_hex, matched.len());
                let rec = matched[0];
                let (re_derived_id, _, _, _) = derive_sw_import_id_for_record_with_policy(rec, role_policy)?;
                ensure_ra!(re_derived_id.to_hex() == imp.import_id_hex.as_str(), "E_PCC_REGALLOC_SELECTOR_MISMATCH", "re-derived SwImportId `{re_derived_id}` != `{}`", imp.import_id_hex);
                ensure_ra!(name == &rec.canonical_name && rec.arity == imp.arity && rec.entry_pre == imp.entry_pre && rec.static_stack_bytes == imp.static_stack_bytes && rec.depth == imp.depth, "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "authenticated SwImportId record `{}` disagrees with parsed ResolvedSwImport", rec.canonical_name);
                let canon_ids = authenticate_sw_callee_and_transitive_oleans(rec, snapshot.store(), sw_semantics_blake3, trust, &mut seen_mods, &mut admitted_sw_oleans)?;
                (rec.arity, rec.static_stack_bytes, rec.text_bytes.clone(), VerifiedLinkedCalleeKind::StackStoreWorld { binding: Box::new(AuthenticatedSwCalleeBinding { canon_ids, record: rec.clone() }), selector_kind: RegallocCalleeSelectorKindInput::SwImportId, call_site_hash: imp.import_id_hex.as_str().to_string() })
            }
        };
        ensure_ra!(arity == rec_arity && byte_len == rec_bytes.len(), "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", "callee `{name}` arity/byte_len ({arity}/{byte_len}) != store ({rec_arity}/{})", rec_bytes.len());
        ensure_ra!(static_stack_bytes == rec_stack, "E_PCC_REGALLOC_STACK_BOUND_MISMATCH", "callee `{name}` static_stack_bytes ({static_stack_bytes}) != store ({rec_stack})");
        let end_off = target_offset.checked_add(byte_len).ok_or_else(|| ra_err("E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH", format!("callee `{name}` offset overflow")))?;
        ensure_ra!(target_offset >= prev_end && end_off <= elf_text_bytes.len(), "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH", "callee `{name}` extent [{target_offset}..{end_off}) invalid");
        for (pad_idx, &b) in elf_text_bytes[prev_end..target_offset].iter().enumerate() {
            ensure_ra!(b == 0xCC || b == 0x90, "E_PCC_REGALLOC_BYTES_MISMATCH", "non-padding byte 0x{b:02x} at offset {}", prev_end.saturating_add(pad_idx));
        }
        ensure_ra!(&elf_text_bytes[target_offset..end_off] == rec_bytes.as_slice(), "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH", "placed bytes for callee `{name}` disagree with authenticated store");
        prev_end = end_off;
        verified_callees.push(VerifiedLinkedRegallocCallee { callee_idx: idx, target_offset, static_stack_bytes: rec_stack, kind: verified_kind });
    }
    ensure_ra!(prev_end == elf_text_bytes.len(), "E_PCC_REGALLOC_TRAILING_BYTES", "ELF `.text` ({} B) has trailing unchecked bytes past {prev_end} B", elf_text_bytes.len());
    let derived_max_child_stack = compute_max_child_call_stack(prog.body(), &verified_callees);
    let derived_static_stack = expected_caller_stack_bytes.saturating_add(derived_max_child_stack);
    ensure_ra!(max_child_call_stack_bytes == derived_max_child_stack && static_stack_bound_bytes == derived_static_stack, "E_PCC_REGALLOC_STACK_BOUND_MISMATCH", "linked alloc-map stack bounds disagree with derived ({derived_max_child_stack}/{derived_static_stack})");
    Ok(ValidatedLinkedRegallocPlan {
        arg_count, num_slots, slot_locs, saved_callee_regs, frame_bytes,
        static_stack_bound_bytes: derived_static_stack, caller_text_len,
        whole_linked_text_len: elf_text_bytes.len(), callees: verified_callees, admitted_sw_oleans,
    })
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
    pub(crate) tag: String, pub(crate) binding_theorem: String, pub(crate) lean_callee_fn: String,
    pub target_offset: usize, pub(crate) raw_text_blake3: String, pub(crate) arity: usize,
    pub(crate) text_bytes: Vec<u8>, pub(crate) transitive_children: Vec<RenderedTransitiveChildMeta>,
}

#[derive(Clone, Debug)]
pub struct RenderedRegallocLinkedModule {
    pub mod_name: String, pub lean_source: String, pub stmt_blake3: String,
    pub child_bindings: Vec<RenderedChildBindingMeta>, pub direct_callees: Vec<RenderedDirectCalleeMeta>,
    pub print_axioms_targets: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerRegAllocPlan { slot_locs: Vec<LeanSlotLoc>, saved_callee_regs: Vec<LeanGpr>, frame_bytes: usize }
impl ConsumerRegAllocPlan { pub fn frame_bytes(&self) -> usize { self.frame_bytes } }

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
pub struct ConsumerRegAllocProg { num_slots: usize, body: LeanRegAllocStmt, ret_slot: usize }
impl ConsumerRegAllocProg {
    pub fn num_slots(&self) -> usize { self.num_slots }
    pub fn ret_slot(&self) -> usize { self.ret_slot }
}

pub struct SlotAccessAudit {
    reads: Vec<usize>, writes: Vec<usize>, written_in_cf: Vec<bool>,
    top_level_const: Vec<Option<u64>>, read_before_const_def: Vec<bool>,
}

impl SlotAccessAudit {
    pub fn audit(prog: &StoreWorldSsaProgram) -> Self {
        let n = prog.num_slots();
        let mut s = Self { reads: vec![0; n], writes: vec![0; n], written_in_cf: vec![false; n], top_level_const: vec![None; n], read_before_const_def: vec![false; n] };
        for slot in 0..4.min(n) { s.writes[slot] = 1; }
        s.walk(prog.body(), false);
        if prog.ret_slot() < n { s.reads[prog.ret_slot()] = s.reads[prog.ret_slot()].saturating_add(1); }
        s
    }
    fn note_read(&mut self, slot: usize) {
        if slot < self.reads.len() {
            if self.top_level_const[slot].is_none() { self.read_before_const_def[slot] = true; }
            self.reads[slot] = self.reads[slot].saturating_add(1);
        }
    }
    fn note_write(&mut self, slot: usize, in_cf: bool) {
        if slot < self.writes.len() { self.writes[slot] = self.writes[slot].saturating_add(1); if in_cf { self.written_in_cf[slot] = true; } }
    }
    fn walk(&mut self, stmt: &StoreWorldStmt, in_cf: bool) {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => {
                self.note_write(*dst, in_cf);
                if !in_cf && *dst < self.top_level_const.len() && self.writes[*dst] == 1 { self.top_level_const[*dst] = Some(*imm); }
            }
            StoreWorldStmt::Copy { dst, src } => { self.note_read(*src); self.note_write(*dst, in_cf); }
            StoreWorldStmt::BinOp { op: _, dst, lhs, rhs } => { self.note_read(*lhs); self.note_read(*rhs); self.note_write(*dst, in_cf); }
            StoreWorldStmt::Load { rc: _, width: _, dst, base, idx } | StoreWorldStmt::LoadBE { rc: _, width: _, dst, base, idx } => { self.note_read(*base); self.note_read(*idx); self.note_write(*dst, in_cf); }
            StoreWorldStmt::Store { rc: _, width: _, base, idx, val } | StoreWorldStmt::StoreBE { rc: _, width: _, base, idx, val } => { self.note_read(*base); self.note_read(*idx); self.note_read(*val); }
            StoreWorldStmt::Call { callee_idx: _, callee_hash: _, dst, args } | StoreWorldStmt::CallSW { callee_idx: _, callee_hash: _, dst, args } => { for &a in args { self.note_read(a); } self.note_write(*dst, in_cf); }
            StoreWorldStmt::IfNz { cond, then_body, else_body } => { self.note_read(*cond); self.walk(then_body, true); self.walk(else_body, true); }
            StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => { self.note_read(*count_slot); self.note_read(*iter_slot); self.note_write(*iter_slot, true); self.walk(body, true); }
            StoreWorldStmt::BreakIf { cond_slot } => { self.note_read(*cond_slot); }
            StoreWorldStmt::Pair(a, b) => { self.walk(a, in_cf); self.walk(b, in_cf); }
        }
    }
}

#[derive(Clone, Copy)]
enum SlotResolution { Materialized(usize), Const(u64), Dead }
fn is_commutative_alu(op: ScalarBinOp) -> bool { matches!(op, ScalarBinOp::Add | ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor) }
fn simplify_seq(a: LeanRegAllocStmt, b: LeanRegAllocStmt) -> LeanRegAllocStmt {
    match (a, b) { (LeanRegAllocStmt::Nop, x) | (x, LeanRegAllocStmt::Nop) => x, (x, y) => LeanRegAllocStmt::Seq(Box::new(x), Box::new(y)) }
}

fn lower_stmt_for_validator(stmt: &StoreWorldStmt, resolutions: &[SlotResolution]) -> Result<LeanRegAllocStmt, PccElfError> {
    let get_res = |slot: usize| resolutions.get(slot).ok_or_else(|| invalid_alloc(format!("slot {slot} out of bounds for alloc-map")));
    let require_mat = |slot: usize, role: &str| match get_res(slot)? {
        SlotResolution::Materialized(idx) => Ok(*idx),
        SlotResolution::Const(_) => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "{role} slot {slot} is const-folded in a position requiring a materialized slot"),
        SlotResolution::Dead => Err(invalid_alloc(format!("{role} slot {slot} is marked Dead but referenced in `.nssa`"))),
    };
    match stmt {
        StoreWorldStmt::Nop => Ok(LeanRegAllocStmt::Nop),
        StoreWorldStmt::SetConst { dst, imm } => match get_res(*dst)? {
            SlotResolution::Const(c) if *c == *imm => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(c) => Err(invalid_alloc(format!("alloc-map claims const slot {dst} = {c}, but `.nssa` sets it to {imm}"))),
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
                (SlotResolution::Materialized(l), SlotResolution::Materialized(r)) => Ok(LeanRegAllocStmt::BinOp { op: *op, dst: *dst, lhs: *l, rhs: *r }),
                (SlotResolution::Materialized(l), SlotResolution::Const(imm)) => Ok(LeanRegAllocStmt::BinOpImm { op: *op, dst: *dst, lhs: *l, imm: *imm }),
                (SlotResolution::Const(imm), SlotResolution::Materialized(r)) if is_commutative_alu(*op) => Ok(LeanRegAllocStmt::BinOpImm { op: *op, dst: *dst, lhs: *r, imm: *imm }),
                _ => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "binop {op:?} on slots ({lhs}, {rhs}) has unsupported const/dead operand combination"),
            },
        },
        StoreWorldStmt::Load { rc, width, dst, base, idx } => {
            ensure_leaf_ram_region(*rc)?;
            ensure_ra!(*width == LoadWidth::U64, "E_PCC_REGALLOC_UNSUPPORTED_OP", "X86_64RegAllocSem supports 64-bit loads only (found {width:?})");
            Ok(LeanRegAllocStmt::Load64 { dst: require_mat(*dst, "load dst")?, base: require_mat(*base, "load base")?, idx: require_mat(*idx, "load idx")? })
        }
        StoreWorldStmt::Store { rc, width, base, idx, val } => {
            ensure_leaf_ram_region(*rc)?;
            ensure_ra!(*width == StoreWidth::U64, "E_PCC_REGALLOC_UNSUPPORTED_OP", "X86_64RegAllocSem supports 64-bit stores only (found {width:?})");
            Ok(LeanRegAllocStmt::Store64 { base: require_mat(*base, "store base")?, idx: require_mat(*idx, "store idx")?, val: require_mat(*val, "store val")? })
        }
        StoreWorldStmt::LoadBE { rc, width: _, dst: _, base: _, idx: _ } | StoreWorldStmt::StoreBE { rc, width: _, base: _, idx: _, val: _ } => {
            ensure_leaf_ram_region(*rc)?;
            bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "X86_64RegAllocSem does not yet model big-endian byte-swapped loads/stores")
        }
        StoreWorldStmt::Call { callee_idx: _, callee_hash: _, dst: _, args: _ } | StoreWorldStmt::CallSW { callee_idx: _, callee_hash: _, dst: _, args: _ } => bail_ra!("E_PCC_REGALLOC_NON_LEAF", "leaf X86_64RegAllocSem lowering does not accept call/call_sw (linked callers must use X86_64RegAllocLinkedSem)"),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => Ok(LeanRegAllocStmt::IfNz { cond: require_mat(*cond, "ifNz cond")?, then_body: Box::new(lower_stmt_for_validator(then_body, resolutions)?), else_body: Box::new(lower_stmt_for_validator(else_body, resolutions)?) }),
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => Ok(LeanRegAllocStmt::ForLoop { count_slot: require_mat(*count_slot, "forLoop count")?, iter_slot: require_mat(*iter_slot, "forLoop iter")?, body: Box::new(lower_stmt_for_validator(body, resolutions)?) }),
        StoreWorldStmt::BreakIf { cond_slot } => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "leaf X86_64RegAllocSem lowering does not accept break_if (cond_slot={cond_slot})"),
        StoreWorldStmt::Pair(a, b) => Ok(simplify_seq(lower_stmt_for_validator(a, resolutions)?, lower_stmt_for_validator(b, resolutions)?)),
    }
}

pub fn validate_callee_saved_pushed(callee_saved_pushed: &[String]) -> Result<(Vec<LeanGpr>, BTreeSet<LeanGpr>), PccElfError> {
    let (mut saved, mut set) = (Vec::with_capacity(callee_saved_pushed.len()), BTreeSet::new());
    for reg_name in callee_saved_pushed {
        ensure_ra!(CALLEE_SAVED_ALLOC_REGS.contains(&reg_name.as_str()), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "invalid register `{reg_name}` in callee_saved_pushed");
        let gpr = LeanGpr::parse_allocatable(reg_name).ok_or_else(|| invalid_alloc(format!("unknown register `{reg_name}` in callee_saved_pushed")))?;
        ensure_ra!(set.insert(gpr), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "duplicate register `{reg_name}` in callee_saved_pushed");
        saved.push(gpr);
    }
    Ok((saved, set))
}

pub fn validate_const_folded_slot(idx: usize, arg_count: usize, value: u64, audit: &SlotAccessAudit, map_label: &str) -> Result<(), PccElfError> {
    ensure_ra!(idx >= arg_count, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "entry argument slot {idx} cannot be const-folded");
    ensure_ra!(audit.writes[idx] == 1 && !audit.written_in_cf[idx] && !audit.read_before_const_def[idx] && audit.top_level_const[idx] == Some(value), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "{map_label} claims slot {idx} is Const({value}), contradicting `.nssa` source audit");
    Ok(())
}

pub fn validate_alloc_slot_gpr(idx: usize, reg: &str, saved_set: &BTreeSet<LeanGpr>) -> Result<LeanGpr, PccElfError> {
    let gpr = LeanGpr::parse_allocatable(reg).ok_or_else(|| invalid_alloc(format!("slot {idx} assigned non-allocatable register `{reg}`")))?;
    ensure_ra!(!gpr.is_callee_saved() || saved_set.contains(&gpr), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot {idx} uses callee-saved register `{reg}` missing from callee_saved_pushed");
    Ok(gpr)
}

pub fn validate_and_build_consumer_plan_and_prog(prog: &StoreWorldSsaProgram, alloc_map: &RegallocAllocMapInput) -> Result<(ConsumerRegAllocPlan, ConsumerRegAllocProg), PccElfError> {
    let RegallocAllocMapInput {
        ref schema, ref fn_name, ref ssa_blake3, num_slots, ret_slot,
        ref slot_locations, ref callee_saved_pushed, frame_bytes, static_stack_bound_bytes,
        ref reg_pool, regs_allocated, spilled_slots, spill_frame_slots,
        const_folded_slots, fused_cond_slots, dead_slots,
    } = *alloc_map;
    ensure_ra!(schema == REGALLOC_ALLOC_MAP_SCHEMA, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map schema `{schema}` disagrees with expected `{REGALLOC_ALLOC_MAP_SCHEMA}`");
    ensure_ra!(fn_name == prog.fn_name() && ssa_blake3 == prog.ssa_blake3(), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map fn_name/ssa_blake3 disagrees with `.nssa`");
    ensure_ra!(num_slots == prog.num_slots() && num_slots >= 4 && ret_slot == prog.ret_slot() && ret_slot < num_slots && slot_locations.len() == num_slots, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map slot counts disagree with `.nssa`");
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect();
    ensure_ra!(reg_pool == &expected_pool, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map reg_pool disagrees with expected");
    ensure_ra!(frame_bytes <= 120 && frame_bytes % 8 == 0, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map frame_bytes ({frame_bytes}) must be a multiple of 8 and <= 120");
    ensure_ra!(
        check_store_world_entry_pre_sat(prog.entry_pre()),
        E_PCC_REGALLOC_ENTRY_PRE_UNINHABITED,
        "leaf `.nssa` entry precondition is not constructively inhabited (`checkSWEntryPreSat` = false): contradictory bounds/extents would make any entry hypothesis vacuous"
    );

    let (saved_callee_regs, saved_set) = validate_callee_saved_pushed(callee_saved_pushed)?;
    let expected_stack_bound = callee_saved_pushed.len().saturating_mul(8).saturating_add(if frame_bytes > 0 { frame_bytes.saturating_add(8) } else { 0 });
    ensure_ra!(static_stack_bound_bytes == expected_stack_bound, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map static_stack_bound_bytes ({static_stack_bound_bytes}) != expected ({expected_stack_bound})");

    let audit = SlotAccessAudit::audit(prog);
    let (mut count_reg, mut count_spill, mut count_const, mut count_dead) = (0usize, 0usize, 0usize, 0usize);
    let (mut compact_slot_locs, mut seen_locs, mut resolutions) = (Vec::new(), BTreeSet::new(), Vec::with_capacity(num_slots));
    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocAllocSlotEntry { slot, ref location } = *entry;
        ensure_ra!(slot == idx, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot_locations[{idx}] has mismatched slot index {slot}");
        match location {
            RegallocAllocSlotLoc::Reg { reg } => {
                let loc = LeanSlotLoc::Reg(validate_alloc_slot_gpr(idx, reg, &saved_set)?);
                ensure_ra!(seen_locs.insert(loc), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "register-color collision: `{reg}` assigned to multiple slots (slot {idx})");
                resolutions.push(SlotResolution::Materialized(compact_slot_locs.len()));
                compact_slot_locs.push(loc); count_reg = count_reg.saturating_add(1);
            }
            RegallocAllocSlotLoc::Spill { disp8, fits_disp8 } => {
                ensure_ra!(*fits_disp8 && *disp8 >= 8 && (*disp8 as usize) <= frame_bytes && *disp8 % 8 == 0, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot {idx} has invalid spill disp8={disp8}");
                let loc = LeanSlotLoc::Spill(*disp8);
                ensure_ra!(seen_locs.insert(loc), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "spill slot collision at disp8={disp8} (slot {idx})");
                resolutions.push(SlotResolution::Materialized(compact_slot_locs.len()));
                compact_slot_locs.push(loc); count_spill = count_spill.saturating_add(1);
            }
            RegallocAllocSlotLoc::Const { value } => { validate_const_folded_slot(idx, 4, *value, &audit, "alloc-map")?; resolutions.push(SlotResolution::Const(*value)); count_const = count_const.saturating_add(1); }
            RegallocAllocSlotLoc::FusedCond => bail_ra!("E_PCC_REGALLOC_UNSUPPORTED_OP", "slot {idx} uses FusedCond outside X86_64RegAllocSem validator subset"),
            RegallocAllocSlotLoc::Dead => {
                ensure_ra!(idx >= 4 && audit.reads[idx] == 0 && idx != ret_slot, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "slot {idx} is marked Dead but is an ABI arg, read, or returned");
                resolutions.push(SlotResolution::Dead); count_dead = count_dead.saturating_add(1);
            }
        }
    }
    ensure_ra!(count_reg == regs_allocated && count_spill == spilled_slots && count_const == const_folded_slots && fused_cond_slots == 0 && count_dead == dead_slots && (count_spill == 0) == (spill_frame_slots == 0), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map summary counts disagree with slot_locations entries");
    for arg in 0..4 {
        ensure_ra!(matches!(resolutions.get(arg), Some(SlotResolution::Materialized(c)) if *c == arg), "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "entry argument slot {arg} must map to compact index {arg}");
    }
    let Some(SlotResolution::Materialized(compact_ret_slot)) = resolutions.get(ret_slot).copied() else {
        bail_ra!("E_PCC_REGALLOC_ALLOC_MAP_INVALID", "ret_slot ({ret_slot}) must be a materialized register/spill slot");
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
            render_lean_stmt(then_body, indent.saturating_add(4)), render_lean_stmt(else_body, indent.saturating_add(4))
        ),
        LeanRegAllocStmt::ForLoop { count_slot, iter_slot, body } => format!(
            "{pad}.forLoop {count_slot} {iter_slot}\n{pad}  (\n{}\n{pad}  )",
            render_lean_stmt(body, indent.saturating_add(4))
        ),
        LeanRegAllocStmt::Seq(a, b) => format!(
            "{pad}.seq\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
            render_lean_stmt(a, indent.saturating_add(4)), render_lean_stmt(b, indent.saturating_add(4))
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

const CONSUMER_RUN_SW_LINKED_DET_FUEL_DET_LEAN: &str = concat!(
    "private theorem consumer_runSWLinkedDet_fuel_det\n    {linkedImage : List UInt8} {callees : List LinkedCallee}\n",
    "    {hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract}\n    {havoc : Nat → CallerSavedHavoc} :\n",
    "    ∀ (f1 : Nat), ∀ (f2 : Nat) (st p1 p2 : CallLinkState),\n      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →\n",
    "      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →\n      p1 = p2 := by\n",
    "  have hstrong : ∀ (bound f1 : Nat), f1 ≤ bound → ∀ (f2 : Nat) (st p1 p2 : CallLinkState),\n      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →\n",
    "      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →\n      p1 = p2 := by\n",
    "    intro bound\n    induction bound with\n    | zero =>\n      intro f1 hle f2 st p1 p2 h1 h2\n      have hf1 : f1 = 0 := by omega\n      subst hf1\n",
    "      rw [runSWLinkedConcreteDetInclusiveState] at h1\n      rw [runSWLinkedConcreteDetInclusiveState] at h2\n      cases hh : st.halted with\n",
    "      | true =>\n        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2\n        exact h1.symm.trans h2\n",
    "      | false =>\n        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1\n        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with\n",
    "        | none => rw [hstep] at h1; cases h1\n        | some cs =>\n          rcases cs with ⟨cost, st'⟩\n          rw [hstep] at h1; dsimp only at h1\n          split at h1\n          · rename_i hc1; omega\n          · cases h1\n",
    "    | succ bound ih =>\n      intro f1 hle f2 st p1 p2 h1 h2\n      rw [runSWLinkedConcreteDetInclusiveState] at h1\n      rw [runSWLinkedConcreteDetInclusiveState] at h2\n",
    "      cases hh : st.halted with\n      | true =>\n        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2\n        exact h1.symm.trans h2\n",
    "      | false =>\n        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 h2\n        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with\n",
    "        | none => rw [hstep] at h1; cases h1\n        | some cs =>\n          rcases cs with ⟨cost, st'⟩\n          rw [hstep] at h1 h2; dsimp only at h1 h2\n",
    "          split at h1\n          · rename_i hc1\n            split at h2\n            · exact ih (f1 - cost) (by omega) (f2 - cost) st' p1 p2 h1 h2\n            · cases h2\n          · cases h1\n",
    "  intro f1; exact hstrong f1 f1 (Nat.le_refl f1)\n\n",
);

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

    let mut child_sw_vec = Vec::with_capacity(unified.len());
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
            child_sw_vec.push((gc.callee_idx, (
                gc_ids.lean_callee_fn().to_string(), gc_target_off,
                gc_ids.lean_resource_theorem().to_string(), gc_ids.lean_frame_theorem().to_string(), gc_tag,
            )));
        }
    }
    let child_sw_entries: BTreeMap<usize, (String, usize, String, String, String)> = child_sw_vec.into_iter().collect();

    emit_sw_child_prog_pre_bytes(
        out, &format!("-- Consumer-owned child binding & CalleeInterfaceHolds lift for `{}`\n", canon_ids.lean_module()),
        "ra", tag, parsed_prog, &rec.text_bytes, !child_sw_entries.is_empty(),
    )?;
    let (mut child_res_proofs, mut child_loc_frame_proofs, mut transitive_children) = (
        Vec::with_capacity(unified.len()), Vec::with_capacity(unified.len()), Vec::with_capacity(unified.len()),
    );
    for (i, u) in unified.iter().enumerate() {
        let comma = if i.saturating_add(1) < unified.len() { "," } else { "" };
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

const RA_VALIDATE_CONGR_AND_CHECK_SAFE_LEAN: &str = concat!(
    "private theorem ra_link_table_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n",
    "  (raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry =\n  raCalleesClosed.map RALinkedCallee.toLinkEntry := rfl\n\n",
    "private theorem ra_placed_callees_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n",
    "  (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n",
    "  validatePlacedCallees (raCallees ymmInit zmmHiInit kInit) cur rest pc =\n  validatePlacedCallees raCalleesClosed cur rest pc := rfl\n\n",
    "theorem ra_linked_validates_closed :\n  validateRALinked raProg raPlan raCalleesClosed raImageChunks = true := rfl\n\n",
    "private theorem ra_validate_congr\n  (prog : StoreWorldProg) (plan : RALinkedPlan)\n",
    "  (c1 c2 : List RALinkedCallee) (imageChunks : List (List UInt8))\n",
    "  (hmap : c1.map RALinkedCallee.toLinkEntry = c2.map RALinkedCallee.toLinkEntry)\n",
    "  (hplaced : ∀ cur rest pc, validatePlacedCallees c1 cur rest pc = validatePlacedCallees c2 cur rest pc) :\n",
    "  validateRALinked prog plan c1 imageChunks = validateRALinked prog plan c2 imageChunks := by\n",
    "  unfold validateRALinked\n  dsimp only\n  rw [hmap]\n  cases wfRALinkedPlan plan prog && linkTableWellFormed (c2.map RALinkedCallee.toLinkEntry) with\n",
    "  | false => rfl\n  | true =>\n    simp only [↓reduceIte]\n    cases consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with\n",
    "    | err => rfl\n    | ok c1' r1' pc1' =>\n      dsimp only\n      cases validatePrologueArgs plan 0 raArgGprs c1' r1' pc1' [] with\n",
    "      | err => rfl\n      | ok c2' r2' pc2' v0 =>\n        dsimp only\n        cases validateRALinkedStmt plan (c2.map RALinkedCallee.toLinkEntry) prog.body c2' r2' pc2' v0 with\n",
    "        | err => rfl\n        | ok c3' r3' pc3' vEnd =>\n          dsimp only\n          cases vEnd.contains prog.retSlot with\n",
    "          | false => rfl\n          | true =>\n            simp only [↓reduceIte]\n            cases plan.loc? prog.retSlot with\n",
    "            | none => rfl\n            | some retLoc =>\n              dsimp only\n              cases consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3' r3' pc3' with\n",
    "              | err => rfl\n              | ok c4' r4' pc4' => exact hplaced c4' r4' pc4'\n\n",
    "private theorem ra_linked_validates\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n",
    "  validateRALinked raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks = true :=\n",
    "  (ra_validate_congr raProg raPlan (raCallees ymmInit zmmHiInit kInit) raCalleesClosed raImageChunks\n",
    "    (ra_link_table_eq ymmInit zmmHiInit kInit) (ra_placed_callees_eq ymmInit zmmHiInit kInit)).trans ra_linked_validates_closed\n\n",
    "theorem ra_check_safe_closed :\n  checkStoreWorldSafeWithCallees raProg (raCalleesClosed.map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := rfl\n\n",
    "private theorem ra_check_safe\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n",
    "  checkStoreWorldSafeWithCallees raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := by\n",
    "  rw [ra_link_table_eq ymmInit zmmHiInit kInit]\n  exact ra_check_safe_closed\n\n",
);

const RA_CONSUMER_SOUND_LEAN: &str = concat!(
    "theorem consumer_ra_linked_pcc_sound\n  (ymmInit : YmmReg → Ymm)\n  (zmmHiInit : YmmReg → BitVec 256)\n  (kInit : KReg → BitVec 64)\n",
    "  (init : MemAbiInitState)\n  (writable : List MemRange)\n  (stackLimit : Nat)\n  (stackMem0 : Mem)\n  (havoc : RAHavoc)\n",
    "  (halign : init.rsp0.toNat % 16 = 8)\n  (hstack : raStaticStackBound raPlan raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) ≤ stackLimit)\n",
    "  (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n  (hpre : SWEntryPreSat raEntryPre init writable) :\n",
    "  ∃ (steps : Nat) (post : RALinkedState),\n    ExecRALinked raImageChunks.flatten (raCallees ymmInit zmmHiInit kInit)\n",
    "      init.readable writable havoc steps\n      (mkInitialRAState init stackLimit stackMem0) post ∧\n",
    "    steps ≤ raCallerStepBound raProg raPlan\n      ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n      init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n",
    "    LinkedPost raProg raPlan (raCallees ymmInit zmmHiInit kInit)\n      init writable stackLimit post := by\n",
    "  have hsafe := checkStoreWorldSafeWithCallees_sound\n    raProg\n    ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n",
    "    raEntryPre\n    raSWPreMap\n    (ra_check_safe ymmInit zmmHiInit kInit)\n    (ra_sw_pre_map_sound ymmInit zmmHiInit kInit)\n    init writable hpre\n",
    "  exact validateRALinked_sound\n    raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks\n",
    "    (ra_linked_validates ymmInit zmmHiInit kInit)\n    init writable stackLimit stackMem0 havoc\n    ⟨halign, hstack, hdisj, hsafe.2, ra_callees_interface_holds ymmInit zmmHiInit kInit⟩\n\n",
);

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

    let mut out = String::with_capacity((((elf_text_bytes.len()).saturating_mul(6)).saturating_add(child_bindings_src.len())).saturating_add(8192));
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
        let comma = if i.saturating_add(1) < plan.callees.len() { "," } else { "" };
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
        let comma = if i.saturating_add(1) < pre_map_entries.len() { "," } else { "" };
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

    let mut print_axioms_targets = Vec::with_capacity(child_bindings.len().saturating_add(7));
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

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::IsaRequirement;
    use noble_ssa::nssa_store_world_ir::{
        parse_store_world_ssa_with_sw_store, StoreWorldEntryPre,
    };

    #[test]
    fn audit_w11_p1_1_sealed_newtypes_have_zero_public_unchecked_constructors() {
        let linked_src = include_str!("pcc_linked_core.rs");
        assert!(
            linked_src.contains("pub(crate) fn from_authenticated_bytes"),
            "VerifiedOleanBytes::from_authenticated_bytes must stay pub(crate)"
        );
        assert!(
            !linked_src.contains("pub fn from_authenticated_bytes"),
            "VerifiedOleanBytes::from_authenticated_bytes must NEVER be pub"
        );

        let sw_src = include_str!("pcc_store_world.rs");
        assert!(
            sw_src.contains("pub(crate) fn from_verified"),
            "AdmittedStoreWorldCalleeOlean::from_verified must stay pub(crate)"
        );
        assert!(
            !sw_src.contains("pub fn from_verified"),
            "AdmittedStoreWorldCalleeOlean::from_verified must NEVER be pub"
        );

        let ra_prod = include_str!("pcc_store_world_regalloc.rs")
            .split("#[cfg(test)]")
            .next()
            .expect("prod section");
        assert!(
            !ra_prod.contains("from_validated_parts"),
            "ValidatedLinkedRegallocPlan unchecked constructor must not exist"
        );
    }

    #[test]
    fn audit_w11_p1_1_in_crate_authenticators_fail_closed() {
        // 1. Builtin StoreWorld record is rejected fail-closed by in-crate authenticator.
        let zero_hex = Blake3Hex::parse(&"0".repeat(64)).expect("hex");
        let builtin_rec = StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::Builtin { name: "forged_builtin".to_string() },
            program: "ssa:forged_builtin".to_string(),
            canonical_name: "forged_builtin".to_string(),
            depth: 0,
            arity: 4,
            frame_bytes: 0,
            static_stack_bytes: 8,
            isa_required: IsaRequirement::BaselineX86_64,
            ssa_blake3: zero_hex.clone(),
            stmt_blake3: zero_hex.to_string(),
            raw_text_blake3: zero_hex.clone(),
            text_blake3: zero_hex,
            text_bytes: vec![0xC3],
            text_hex: "c3".to_string(),
            body_subranges: Vec::new(),
            entry_pre: StoreWorldEntryPre::default(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+con-ron+leanchecker-paranoid".to_string(),
            export_blake3: None,
            semantics_closure_blake3: crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            dependency_sw_hashes: Vec::new(),
        };
        let err = verify_and_read_sw_callee_olean_binding_with_trust(
            &builtin_rec,
            crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &LeanTrustOptions::default(),
        )
        .expect_err("Builtin record must fail closed");
        assert_eq!(err.code, "E_SW_STORE_BUILTIN_FORBIDDEN");

        // 2. Forged linked alloc-map fails closed inside validate_and_build_linked_regalloc_plan.
        let src = "fn id4(%a0: i64, %a1: i64, %a2: i64, %a3: i64) -> i64 {\n  ret %a0\n}\n";
        let prog = parse_store_world_ssa_with_sw_store(src, &CalleeRegistry::with_builtin_proved_kernels(), None)
            .expect("parse id4");
        let bad_map = RegallocLinkedAllocMapInput {
            schema: "forged-schema/v0".to_string(),
            emit_mode: RegallocEmitModeInput::CanonicalLinkedPcc,
            fn_name: prog.fn_name().to_string(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            arg_count: 4,
            num_slots: prog.num_slots(),
            ret_slot: prog.ret_slot(),
            slot_locations: Vec::new(),
            callee_saved_pushed: Vec::new(),
            frame_bytes: 0,
            max_spill_off: 0,
            wide_spills_triggered: false,
            caller_stack_bytes: 0,
            max_child_call_stack_bytes: 0,
            static_stack_bound_bytes: 0,
            pre_call_rsp_16_aligned: false,
            reg_pool: Vec::new(),
            regs_allocated: 0,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            callee_placements: Vec::new(),
        };
        let err = validate_and_build_linked_regalloc_plan(
            &prog,
            &bad_map,
            &[],
            None,
            crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &LeanTrustOptions::default(),
            &SwImportRolePolicy::new(),
        )
        .expect_err("forged linked alloc-map must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn linked_regalloc_stack_alignment_mod16_eq_8_required_only_when_program_has_call_site() {
        // 1. Leaf program (0 calls) with expected_caller_stack_bytes == 0 (0 % 16 == 0, NOT 8!)
        //    matches `X86_64RegAllocLinkedSem.wfRALinkedPlan`: no call site => mod 16 == 8 not required.
        let leaf_src = "fn leaf_id4(%a0: i64, %a1: i64, %a2: i64, %a3: i64) -> i64 {\n  ret %a0\n}\n";
        let leaf_prog = parse_store_world_ssa_with_sw_store(
            leaf_src,
            &CalleeRegistry::with_builtin_proved_kernels(),
            None,
        )
        .expect("parse leaf_id4");
        assert!(!sw_stmt_has_call(leaf_prog.body()));
        let slot_locs: Vec<RegallocLinkedSlotEntryInput> = [
            (0, "r8"), (1, "r9"), (2, "r10"), (3, "r11"),
        ]
        .into_iter()
        .map(|(slot, reg)| RegallocLinkedSlotEntryInput {
            slot,
            location: RegallocLinkedSlotLocInput::Reg { reg: reg.to_string() },
        })
        .collect();
        let leaf_alloc_map = RegallocLinkedAllocMapInput {
            schema: REGALLOC_LINKED_ALLOC_MAP_SCHEMA.to_string(),
            emit_mode: RegallocEmitModeInput::CanonicalLinkedPcc,
            fn_name: leaf_prog.fn_name().to_string(),
            ssa_blake3: leaf_prog.ssa_blake3().to_string(),
            arg_count: 4,
            num_slots: leaf_prog.num_slots(),
            ret_slot: leaf_prog.ret_slot(),
            slot_locations: slot_locs,
            callee_saved_pushed: Vec::new(),
            frame_bytes: 0,
            max_spill_off: 0,
            wide_spills_triggered: false,
            caller_stack_bytes: 0,
            max_child_call_stack_bytes: 0,
            static_stack_bound_bytes: 0,
            pre_call_rsp_16_aligned: true,
            reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
            regs_allocated: 4,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            callee_placements: Vec::new(),
        };
        // Exact caller_text_len for leaf_id4 with 4 reg args and 0 saved regs / 0 frame:
        let expected_len = compute_ra_caller_len(
            &leaf_prog,
            4,
            &[
                LeanLinkedSlotLoc::Reg(LeanGpr::R8),
                LeanLinkedSlotLoc::Reg(LeanGpr::R9),
                LeanLinkedSlotLoc::Reg(LeanGpr::R10),
                LeanLinkedSlotLoc::Reg(LeanGpr::R11),
            ],
            &[],
            0,
        )
        .expect("compute caller len");
        let dummy_text = vec![0x90u8; expected_len];
        let plan = validate_and_build_linked_regalloc_plan(
            &leaf_prog,
            &leaf_alloc_map,
            &dummy_text,
            None,
            crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &LeanTrustOptions::default(),
            &SwImportRolePolicy::new(),
        )
        .expect("leaf regalloc-linked plan with 0 caller_stack_bytes must succeed");
        assert_eq!(plan.static_stack_bound_bytes, 0);

        // 2. Caller program WITH a call site MUST still enforce `expected_caller_stack_bytes % 16 == 8`!
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = reg
            .find_by_name("fnv1a_hash_u8")
            .expect("builtin fnv1a_hash_u8")
            .raw_text_blake3
            .clone();
        let caller_src = format!(
            "fn call_fnv(%buf: i64, %len: i64) -> i64 {{\n\
               %h = call @fnv1a_hash_u8#{fnv_hash}(%buf, %len)\n\
               ret %h\n\
             }}\n"
        );
        let caller_prog = parse_store_world_ssa_with_sw_store(&caller_src, &reg, None)
            .expect("parse call_fnv");
        assert!(sw_stmt_has_call(caller_prog.body()));
        let caller_slots: Vec<RegallocLinkedSlotEntryInput> = (0..caller_prog.num_slots())
            .map(|slot| RegallocLinkedSlotEntryInput {
                slot,
                location: RegallocLinkedSlotLocInput::Reg {
                    reg: ALLOCATABLE_REG_NAMES[slot].to_string(),
                },
            })
            .collect();
        let misaligned_caller_map = RegallocLinkedAllocMapInput {
            schema: REGALLOC_LINKED_ALLOC_MAP_SCHEMA.to_string(),
            emit_mode: RegallocEmitModeInput::CanonicalLinkedPcc,
            fn_name: caller_prog.fn_name().to_string(),
            ssa_blake3: caller_prog.ssa_blake3().to_string(),
            arg_count: caller_prog.arity(),
            num_slots: caller_prog.num_slots(),
            ret_slot: caller_prog.ret_slot(),
            slot_locations: caller_slots,
            callee_saved_pushed: Vec::new(),
            frame_bytes: 0,
            max_spill_off: 0,
            wide_spills_triggered: false,
            caller_stack_bytes: 0, // 0 % 16 != 8 with a call site!
            max_child_call_stack_bytes: 0,
            static_stack_bound_bytes: 0,
            pre_call_rsp_16_aligned: true,
            reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
            regs_allocated: caller_prog.num_slots(),
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            callee_placements: Vec::new(),
        };
        let err = validate_and_build_linked_regalloc_plan(
            &caller_prog,
            &misaligned_caller_map,
            &[],
            None,
            crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &LeanTrustOptions::default(),
            &SwImportRolePolicy::new(),
        )
        .expect_err("caller with call site and caller_stack_bytes % 16 != 8 MUST fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_STACK_ALIGNMENT");
    }

    fn leaf_mem_probe_alloc_map(prog: &StoreWorldSsaProgram) -> RegallocAllocMapInput {
        let slots = [
            RegallocAllocSlotLoc::Reg { reg: "r8".to_string() },
            RegallocAllocSlotLoc::Reg { reg: "r9".to_string() },
            RegallocAllocSlotLoc::Reg { reg: "r10".to_string() },
            RegallocAllocSlotLoc::Reg { reg: "r11".to_string() },
            RegallocAllocSlotLoc::Reg { reg: "rbx".to_string() },
            RegallocAllocSlotLoc::Reg { reg: "r12".to_string() },
        ];
        assert_eq!(prog.num_slots(), slots.len(), "probe slot layout drift");
        RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: prog.fn_name().to_string(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            num_slots: prog.num_slots(),
            ret_slot: prog.ret_slot(),
            slot_locations: slots
                .into_iter()
                .enumerate()
                .map(|(slot, location)| RegallocAllocSlotEntry { slot, location })
                .collect(),
            callee_saved_pushed: vec!["rbx".to_string(), "r12".to_string()],
            frame_bytes: 0,
            static_stack_bound_bytes: 16,
            reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
            regs_allocated: 6,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            fused_cond_slots: 0,
            dead_slots: 0,
        }
    }

    #[test]
    fn leaf_accepts_ram_memory_and_refuses_volatile_with_exact_diagnostic() {
        let ram_src = "@pre writable_const 0 8\n\
            fn leaf_mem_probe(%buf: i64, %i: i64, %v: i64, %x: i64) -> i64 {\n\
              let mut %a = buf.load.u64 %buf, %i\n\
              buf.store.u64 %buf, %i, %v\n\
              %r = i64.add %a, %v\n\
              ret %r\n\
            }\n";
        let volatile_src = ram_src
            .replace("buf.load.u64", "buf.load.volatile.u64")
            .replace("buf.store.u64", "buf.store.volatile.u64");
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        let ram_prog = parse_store_world_ssa_with_sw_store(ram_src, &reg, None)
            .expect("parse RAM leaf probe");
        let (ram_plan, _) =
            validate_and_build_consumer_plan_and_prog(&ram_prog, &leaf_mem_probe_alloc_map(&ram_prog))
                .expect("RAM leaf route must remain supported as translation validation");
        assert_eq!(ram_plan.frame_bytes(), 0);

        let volatile_prog = parse_store_world_ssa_with_sw_store(&volatile_src, &reg, None)
            .expect("parse volatile leaf probe");
        let err = validate_and_build_consumer_plan_and_prog(
            &volatile_prog,
            &leaf_mem_probe_alloc_map(&volatile_prog),
        )
        .expect_err("volatile leaf memory must be refused, not silently lowered as RAM");
        assert_eq!(err.code, E_PCC_REGALLOC_VOLATILE_UNSUPPORTED);
        assert!(err.message.contains("volatile"), "unexpected diagnostic: {err}");

        assert!(ensure_leaf_ram_region(MemRegionClass::Ram).is_ok());
        assert_eq!(
            ensure_leaf_ram_region(MemRegionClass::MmioVolatile)
                .expect_err("volatile region class has no leaf model")
                .code,
            E_PCC_REGALLOC_VOLATILE_UNSUPPORTED
        );
    }

    #[test]
    fn entry_pre_inhabitation_check_matches_lean_constructive_rules() {
        let default_pre = StoreWorldEntryPre::default();
        assert!(check_store_world_entry_pre_sat(&default_pre));

        let contradictory_bounds = StoreWorldEntryPre {
            arg_bounds: vec![(0, 10, 20), (0, 0, 5)],
            ..default_pre.clone()
        };
        assert!(
            !check_store_world_entry_pre_sat(&contradictory_bounds),
            "overlapping arg_bounds that admit no value must fail non-vacuity"
        );

        let contradictory_slice_bound = StoreWorldEntryPre {
            readable_slices: vec![(0, 1, 16)],
            arg_bounds: vec![(1, 32, 40)],
            ..default_pre.clone()
        };
        assert!(
            !check_store_world_entry_pre_sat(&contradictory_slice_bound),
            "len_arg bound above the slice maximum must fail non-vacuity"
        );

        let oversize_table = StoreWorldEntryPre {
            writable_tables: vec![noble_ssa::nssa_store_world_ir::WritableTableExtent {
                ptr_arg: 0,
                cap_arg: 1,
                elem_stride: 1 << 30,
                max_cap: 0,
            }],
            ..default_pre
        };
        assert!(
            !check_store_world_entry_pre_sat(&oversize_table),
            "strideShift >= 30 must fail non-vacuity"
        );
    }

    #[test]
    fn leaf_validation_refuses_uninhabited_entry_precondition() {
        let src = "@pre arg_bounds 0 10 20\n\
            @pre arg_bounds 0 0 5\n\
            fn leaf_nonvacuous_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n\
              ret %a\n\
            }\n";
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa_with_sw_store(src, &reg, None)
            .expect("parser accepts contradictory top-level bounds; validation must refuse");
        let map = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: prog.fn_name().to_string(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            num_slots: prog.num_slots(),
            ret_slot: prog.ret_slot(),
            slot_locations: (0..prog.num_slots())
                .map(|slot| RegallocAllocSlotEntry {
                    slot,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: ALLOCATABLE_REG_NAMES[slot].to_string(),
                    },
                })
                .collect(),
            callee_saved_pushed: Vec::new(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
            regs_allocated: prog.num_slots(),
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let err = validate_and_build_consumer_plan_and_prog(&prog, &map)
            .expect_err("uninhabited entry precondition must refuse the leaf route");
        assert_eq!(err.code, E_PCC_REGALLOC_ENTRY_PRE_UNINHABITED);
    }

    #[test]
    fn leaf_release_diagnostic_names_the_unproved_obligations() {
        assert_eq!(E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED, "E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED");
        let msg = leaf_release_unsupported_message();
        for needle in [
            "evalRegAllocSource",
            "evalStoreWorldProg",
            "source equivalence",
            "access safety",
            "inhabited",
            "X86_64RegAllocLinkedSem",
        ] {
            assert!(msg.contains(needle), "leaf release diagnostic must name `{needle}`: {msg}");
        }
    }

    #[test]
    fn leaf_release_refusal_policy_only_targets_pinned_release_custody() {
        assert!(leaf_release_is_refused(true, true, true));
        assert!(
            !leaf_release_is_refused(false, true, true),
            "dev/unpinned custody must remain a diagnostic, not a hard refusal"
        );
        assert!(
            !leaf_release_is_refused(true, false, true),
            "a single-kernel run is a diagnostic, not a release request"
        );
        assert!(
            !leaf_release_is_refused(true, true, false),
            "unpinned semantics can never be release custody"
        );
    }
}
