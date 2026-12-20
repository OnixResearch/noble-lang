#![forbid(unsafe_code)]
//! Canonical `StoreWorld` Noble SSA IR, Parser, Alpha-Normalized BLAKE3 Identity,
//! Entry Extent Preconditions (`StoreWorldEntryPre`), and Exact Reference Evaluator.
//!
//! **TCB Note (`AGENTS.md §3`):** `noble-pcc` imports this module to independently parse
//! consumer-requested `.nssa` source and bind consumer-owned Lean `StoreWorldProg` theorem
//! statements. Accordingly, this module contains **ZERO** x86_64 codegen, **ZERO** ELF
//! emission, **ZERO** subprocesses, and **ZERO** Lean proof/tactic emission.
//!
//! 100% aligned with `X86_64StoreWorldSem.lean` (`StoreWidth`, `MemRegionClass`,
//! `StoreWorldStmt`, `StoreWorldProg`, `StoreWorldEntryPre`, `evalStoreWorldProg`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
pub use crate::nssa_call_ir::Blake3Hex;
use crate::nssa_call_ir::{
    canonical_store_lock_path, parse_strict_json_object, validate_strict_json_object_rows,
    BuiltinCalleeKind, CallError, CalleeOrigin, CalleeRecord, CalleeRegistry, IsaRequirement,
    LoadWidth, ResolvedCallee, ScalarBinOp, StrictJsonError,
};
use crate::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};
#[cfg(feature = "experimental-vcgen-annotations")]
pub use noble_ssa_ast::{
    compute_spec_annotations_blake3, parse_spec_pred, LoopInvariant, PostAnnotation, SpecArithOp,
    SpecCmpOp, SpecExpr, SpecMemSnapshot, SpecPred, SpecScopeMode, MAX_SPEC_ANNOTATIONS,
    MAX_SPEC_DEPTH, SPEC_ANNOTATIONS_DOMAIN,
};

static SW_STORE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Canonical domain tag for alpha-normalized `StoreWorld` SSA BLAKE3 identity.
pub const STORE_WORLD_SSA_DOMAIN: &str = "noble-pcc-store-world-ssa/v1";

/// Canonical versioned domain tag for target-byte-independent portable `StoreWorld` program
/// identity (`noble-sw-portable-prog/v2`), excluding alpha-renamable names and raw machine bytes.
pub const SW_PORTABLE_PROG_DOMAIN: &str = "noble-sw-portable-prog/v2";

/// Schema tag for persisted certified `StoreWorld` callee stores (`NSSA-2C`).
pub const STORE_WORLD_CALLEE_STORE_SCHEMA: &str = "noble-store-world-callee-store/v1";

/// Default JSON filename inside a `--callee-store <dir>` / `--register-store <dir>` directory.
pub const STORE_WORLD_CALLEE_STORE_FILENAME: &str = "store-world-callees.json";

/// Maximum permitted `StoreWorld` `.nssa` source size (1 MiB).
pub const MAX_STORE_WORLD_SSA_BYTES: usize = 1024 * 1024;

/// Maximum permitted recursive `if`/`for` control-flow nesting depth (`E_SW_NESTING_TOO_DEEP`).
pub const MAX_SW_NESTING_DEPTH: usize = 64;

/// Maximum permitted recursive `call_sw` evaluation depth in the pure Rust reference evaluator.
const MAX_SW_EVAL_CALL_DEPTH: usize = 32;

/// Maximum permitted `StoreWorld` slot count (explicit representational bound: fits in `u32` and
/// `MAX_SW_SLOTS * 8` never overflows).
pub const MAX_SW_SLOTS: usize = 16_384;

/// Maximum permitted `StoreWorld` stack frame size in bytes (1 MiB, strictly `< 2^20`).
pub const MAX_SW_FRAME_BYTES: usize = 1024 * 1024;

/// Maximum permitted `StoreWorld` static stack bound in bytes (`< 2^20`, matching Lean `hstackBound`).
pub const MAX_SW_STATIC_STACK_BYTES: usize = (1 << 20) - 1;

/// Maximum permitted `StoreWorld` compositional call depth.
pub const MAX_SW_CALL_DEPTH: usize = 64;

/// Maximum loop iterations permitted in the pure Rust reference evaluator `eval_store_world_ssa`
/// (prevents runaway test evaluation on adversarial 64-bit counts).
const MAX_EVAL_FOR_ITERS: u64 = 1 << 20;

/// Width selector for mutable little-endian and packed big-endian stores (`X86_64StoreWorldSem.StoreWidth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StoreWidth {
    U8,
    U16,
    U32,
    U64,
}

impl StoreWidth {
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::U8 => ".u8",
            Self::U16 => ".u16",
            Self::U32 => ".u32",
            Self::U64 => ".u64",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
        }
    }

    pub const fn byte_len(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// Memory region class tag on every load/store (`X86_64StoreWorldSem.MemRegionClass`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemRegionClass {
    Ram,
    MmioVolatile,
}

impl MemRegionClass {
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Ram => ".ram",
            Self::MmioVolatile => ".mmioVolatile",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Ram => 1,
            Self::MmioVolatile => 2,
        }
    }
}

/// Canonical stateful statement AST mirroring `X86_64StoreWorldSem.StoreWorldStmt` (all 12 constructors).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoreWorldStmt {
    Nop,
    SetConst {
        dst: usize,
        imm: u64,
    },
    Copy {
        dst: usize,
        src: usize,
    },
    BinOp {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    Load {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    LoadBE {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    Store {
        rc: MemRegionClass,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
    },
    StoreBE {
        rc: MemRegionClass,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
    },
    Call {
        dst: usize,
        callee_idx: usize,
        callee_hash: Blake3Hex,
        args: Vec<usize>,
    },
    /// Compositional call to a certified mutable `StoreWorld` callee (`NSSA-2C`, `.callSW`).
    CallSW {
        dst: usize,
        callee_idx: usize,
        callee_hash: Blake3Hex,
        args: Vec<usize>,
    },
    IfNz {
        cond: usize,
        then_body: Box<StoreWorldStmt>,
        else_body: Box<StoreWorldStmt>,
    },
    ForLoop {
        count_slot: usize,
        iter_slot: usize,
        body: Box<StoreWorldStmt>,
    },
    /// Bounded early exit from the innermost enclosing `ForLoop` when `cond_slot != 0`.
    BreakIf {
        cond_slot: usize,
    },
    Pair(Box<StoreWorldStmt>, Box<StoreWorldStmt>),
}

impl StoreWorldStmt {
    /// `true` when this statement (including nested loops and branches) writes `slot`.
    ///
    /// A nested loop writes its own iterator. Used to reject `for` bodies that write the
    /// enclosing loop's count or iterator, which every backend refuses (audit N5).
    pub fn writes_slot(&self, slot: usize) -> bool {
        match self {
            Self::Nop
            | Self::Store {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | Self::StoreBE {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | Self::BreakIf { cond_slot: _ } => false,
            Self::SetConst { dst, imm: _ }
            | Self::Copy { dst, src: _ }
            | Self::BinOp {
                op: _,
                dst,
                lhs: _,
                rhs: _,
            }
            | Self::Load {
                rc: _,
                width: _,
                dst,
                base: _,
                idx: _,
            }
            | Self::LoadBE {
                rc: _,
                width: _,
                dst,
                base: _,
                idx: _,
            }
            | Self::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | Self::CallSW {
                dst,
                callee_idx: _,
                callee_hash: _,
                args: _,
            } => *dst == slot,
            Self::IfNz {
                cond: _,
                then_body,
                else_body,
            } => then_body.writes_slot(slot) || else_body.writes_slot(slot),
            Self::ForLoop {
                count_slot: _,
                iter_slot,
                body,
            } => *iter_slot == slot || body.writes_slot(slot),
            Self::Pair(a, b) => a.writes_slot(slot) || b.writes_slot(slot),
        }
    }

    /// Count executable leaf/control statements in this tree (for diagnostics).
    pub fn stmt_count(&self) -> usize {
        match self {
            Self::Nop => 0,
            Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::LoadBE { .. }
            | Self::Store { .. }
            | Self::StoreBE { .. }
            | Self::Call { .. }
            | Self::CallSW { .. }
            | Self::BreakIf { cond_slot: _ } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => (usize::saturating_add(1, then_body.stmt_count())).saturating_add(else_body.stmt_count()),
            Self::ForLoop { body, .. } => usize::saturating_add(1, body.stmt_count()),
            Self::Pair(a, b) => (a.stmt_count()).saturating_add(b.stmt_count()),
        }
    }

    /// Count `Call` and `CallSW` sites in this statement tree.
    pub fn call_count(&self) -> usize {
        match self {
            Self::Call { .. } | Self::CallSW { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => (then_body.call_count()).saturating_add(else_body.call_count()),
            Self::ForLoop { body, .. } => body.call_count(),
            Self::Pair(a, b) => (a.call_count()).saturating_add(b.call_count()),
            Self::Nop
            | Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::LoadBE { .. }
            | Self::Store { .. }
            | Self::StoreBE { .. }
            | Self::BreakIf { cond_slot: _ } => 0,
        }
    }

    /// Compute `swMaxCalleeCallStack` matching `X86_64StoreWorldSem.swMaxCalleeCallStack`
    /// across built-in callees, legacy v1 `StoreWorld` callees, and v2 portable `SwImportId` callees.
    pub fn max_callee_call_stack_with_imports(
        &self,
        callees: &[ResolvedCallee],
        sw_callees: &[ResolvedStoreWorldCallee],
        sw_imports: &[ResolvedSwImport],
    ) -> usize {
        match self {
            Self::Nop
            | Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::LoadBE { .. }
            | Self::Store { .. }
            | Self::StoreBE { .. }
            | Self::BreakIf { cond_slot: _ } => 0,
            Self::Call { callee_idx, .. } => callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| c.effective_stack_bytes().saturating_add(8))
                .unwrap_or(0),
            Self::CallSW { callee_idx, .. } => sw_callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| c.static_stack_bytes.saturating_add(8))
                .or_else(|| {
                    sw_imports
                        .iter()
                        .find(|c| c.callee_idx == *callee_idx)
                        .map(|c| c.static_stack_bytes.saturating_add(8))
                })
                .unwrap_or(0),
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => then_body
                .max_callee_call_stack_with_imports(callees, sw_callees, sw_imports)
                .max(else_body.max_callee_call_stack_with_imports(callees, sw_callees, sw_imports)),
            Self::ForLoop { body, .. } => {
                body.max_callee_call_stack_with_imports(callees, sw_callees, sw_imports)
            }
            Self::Pair(a, b) => a
                .max_callee_call_stack_with_imports(callees, sw_callees, sw_imports)
                .max(b.max_callee_call_stack_with_imports(callees, sw_callees, sw_imports)),
        }
    }

    /// Compute `swMaxCalleeCallStack` matching `X86_64StoreWorldSem.swMaxCalleeCallStack`
    /// across both built-in callees and certified mutable `StoreWorld` callees.
    pub fn max_callee_call_stack_with_sw(
        &self,
        callees: &[ResolvedCallee],
        sw_callees: &[ResolvedStoreWorldCallee],
    ) -> usize {
        self.max_callee_call_stack_with_imports(callees, sw_callees, &[])
    }

    /// Compute `swMaxCalleeCallStack` for built-in callees only (backwards-compatible helper).
    pub fn max_callee_call_stack(&self, callees: &[ResolvedCallee]) -> usize {
        self.max_callee_call_stack_with_sw(callees, &[])
    }
}

/// Build a balanced binary `Pair` tree (`O(log N)` AST depth for strict 8 MiB `nanoda_bin` stack!).
fn seq_sw_stmts_fuel(fuel: usize, stmts: &[StoreWorldStmt]) -> StoreWorldStmt {
    match stmts {
        [] => StoreWorldStmt::Nop,
        [single] => single.clone(),
        _ if fuel == 0 => {
            let mut acc = stmts[0].clone();
            for s in &stmts[1..] {
                acc = StoreWorldStmt::Pair(Box::new(acc), Box::new(s.clone()));
            }
            acc
        }
        _ => {
            let mid = stmts.len() / 2;
            let left = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[..mid]);
            let right = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[mid..]);
            StoreWorldStmt::Pair(Box::new(left), Box::new(right))
        }
    }
}

/// Build a balanced binary `Pair` tree from a slice/vec of `StoreWorldStmt` (`O(log N)` depth).
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt {
    seq_sw_stmts_fuel(16, &stmts)
}

/// Writable fixed-capacity power-of-two-stride table extent (`@pre writable_table`).
///
/// Maps directly to `X86_64CallLinkSem.TableExtentSpec` inside `StoreWorldEntryPre.writableTables`:
/// - `baseArgIdx := ptr_arg`
/// - `maskArgIdx := cap_arg` (bitmask argument `0..=max_cap`, covering `(mask + 1) * elem_stride` bytes)
/// - `strideShift := elem_stride.trailing_zeros()` (requiring power-of-two `elem_stride` with shift `< 30`)
/// - `maxMask := max_cap` (requiring `(max_cap + 1) * elem_stride < 2^62`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WritableTableExtent {
    pub ptr_arg: usize,
    pub cap_arg: usize,
    pub elem_stride: u64,
    pub max_cap: u64,
}

impl WritableTableExtent {
    /// Validate power-of-two stride and non-overflowing capacity bound, returning `strideShift`.
    pub fn stride_shift(&self) -> Result<usize, CallError> {
        if self.ptr_arg >= 4 || self.cap_arg >= 4 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!(
                    "writable_table arg indices ({}, {}) out of System V range (0..4)",
                    self.ptr_arg, self.cap_arg
                ),
            ));
        }
        if !self.elem_stride.is_power_of_two() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!(
                    "writable_table elem_stride {} must be a power of two",
                    self.elem_stride
                ),
            ));
        }
        let shift = self.elem_stride.trailing_zeros() as usize;
        if shift >= 30 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("writable_table strideShift {shift} must be < 30"),
            ));
        }
        let total_bytes = (self.max_cap as u128)
            .checked_add(1)
            .and_then(|slots| slots.checked_mul(self.elem_stride as u128));
        match total_bytes {
            Some(total) if total < (1u128 << 62) => Ok(shift),
            Some(_) | None => Err(CallError::new(
                "E_SW_PARSE",
                format!(
                    "writable_table (max_cap + 1) * elem_stride = ({} + 1) * {} must be < 2^62",
                    self.max_cap, self.elem_stride
                ),
            )),
        }
    }
}

const fn default_has_world_token() -> bool {
    true
}

/// Entry extent preconditions mirroring `X86_64StoreWorldSem.StoreWorldEntryPre`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldEntryPre {
    #[serde(default = "crate::serde_default_vec")]
    pub readable_const: Vec<(usize, u64)>,
    #[serde(default = "crate::serde_default_vec")]
    pub writable_const: Vec<(usize, u64)>,
    #[serde(default = "crate::serde_default_vec")]
    pub readable_slices: Vec<(usize, usize, u64)>,
    #[serde(default = "crate::serde_default_vec")]
    pub writable_tables: Vec<WritableTableExtent>,
    #[serde(default = "crate::serde_default_vec")]
    pub arg_bounds: Vec<(usize, u64, u64)>,
    #[serde(default = "default_has_world_token")]
    pub has_world_token: bool,
}

impl Default for StoreWorldEntryPre {
    fn default() -> Self {
        Self {
            readable_const: Vec::new(),
            writable_const: Vec::new(),
            readable_slices: Vec::new(),
            writable_tables: Vec::new(),
            arg_bounds: Vec::new(),
            has_world_token: true,
        }
    }
}

const fn default_sw_arity() -> usize {
    4
}

/// Resolved certified mutable `StoreWorld` callee edge bound at a specific index in the unified
/// `swLinkedCallees` link table (`NSSA-2C`).
///
/// **Single-Graph Invariant (R8 P1 #1):** Carries ONLY canonical edge identity and contract
/// metadata — NEVER an embedded executable `parsed_prog` copy! Both `eval_store_world_ssa_with_store`
/// and `noble-pcc` resolve child ASTs strictly from ONE immutable admitted `StoreWorldCalleeStore`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedStoreWorldCallee {
    pub callee_idx: usize,
    pub canonical_name: String,
    pub depth: usize,
    pub arity: usize,
    pub frame_bytes: usize,
    pub static_stack_bytes: usize,
    #[serde(default = "crate::serde_default_isa")]
    pub isa_required: IsaRequirement,
    pub ssa_blake3: Blake3Hex,
    pub raw_text_blake3: Blake3Hex,
    pub text_blake3: Blake3Hex,
    pub text_bytes: Vec<u8>,
    pub entry_pre: StoreWorldEntryPre,
    pub lean_module: String,
    pub lean_callee_fn: String,
    pub lean_contract_theorem: String,
    pub lean_frame_theorem: String,
    pub lean_resource_theorem: String,
}

/// Versioned portable `SwImportId`-bound callee edge (`noble-sw-import/v2`).
///
/// Carries ONLY portable source/contract metadata (ZERO target machine bytes, ZERO raw text
/// digests, ZERO Lean module/theorem names, and ZERO `verified` flags).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResolvedSwImport {
    pub callee_idx: usize,
    pub diagnostic_label: String,
    pub import_id_hex: Blake3Hex,
    pub depth: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    #[serde(default = "crate::serde_default_isa")]
    pub isa_required: IsaRequirement,
    pub entry_pre: StoreWorldEntryPre,
}

/// Untrusted link-only callee DTO (`SwLinkCalleeInput`) for `noble-lower`.
///
/// Explicitly separates untrusted linker inputs (machine code bytes, stack bound, ABI offsets,
/// subranges, and entry preconditions) from certified PCC proof records (`StoreWorldCalleeRecord`):
/// - Carries **ZERO** `independent_kernel_verified` flags,
/// - Carries **ZERO** `stmt_blake3`, `export_blake3`, `semantics_closure_blake3`, or `trust_model`,
/// - Carries **ZERO** Lean module/theorem identifiers or `.olean` bindings,
/// - Has NO conversion into `StoreWorldCalleeRecord` (one-way projection from certified records
///   ONLY), so an untrusted emitter can NEVER fabricate proof authority in order to link!
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SwLinkCalleeInput {
    pub canonical_name: String,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub import_id_hex: Option<Blake3Hex>,
    pub depth: usize,
    pub arity: usize,
    pub frame_bytes: usize,
    pub static_stack_bytes: usize,
    #[serde(default = "crate::serde_default_isa")]
    pub isa_required: IsaRequirement,
    pub ssa_blake3: Blake3Hex,
    pub raw_text_blake3: Blake3Hex,
    pub text_blake3: Blake3Hex,
    pub text_bytes: Vec<u8>,
    pub body_subranges: Vec<CodeBodySubrange>,
    #[serde(default = "crate::serde_default_vec")]
    pub callee_target_offsets: Vec<(usize, usize)>,
    pub entry_pre: StoreWorldEntryPre,
    #[serde(default = "crate::serde_default_vec")]
    pub dependency_sw_hashes: Vec<Blake3Hex>,
}

/// Builder inputs for constructing an untrusted [`SwLinkCalleeInput`] from freshly lowered bytes.
pub struct UntrustedSwLinkSpec<'a> {
    pub parsed_prog: &'a StoreWorldSsaProgram,
    pub text_bytes: Vec<u8>,
    pub body_subranges: Vec<CodeBodySubrange>,
    pub callee_target_offsets: Vec<(usize, usize)>,
    pub import_id_hex: Option<Blake3Hex>,
}

impl SwLinkCalleeInput {
    /// Construct an untrusted link-only callee input directly from a parsed `StoreWorldSsaProgram`
    /// and lowered machine code bytes — WITHOUT fabricating any verification flags or proof digests.
    pub fn from_untrusted_compiled(spec: UntrustedSwLinkSpec<'_>) -> Result<Self, CallError> {
        let UntrustedSwLinkSpec {
            parsed_prog,
            text_bytes,
            body_subranges,
            callee_target_offsets,
            import_id_hex,
        } = spec;
        if text_bytes.is_empty() {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!(
                    "untrusted link input `{}` has empty text_bytes",
                    parsed_prog.fn_name()
                ),
            ));
        }
        let raw_text_blake3 = Blake3Hex::parse(&blake3::hash(&text_bytes).to_hex())?;
        let text_blake3 = Blake3Hex::parse(&hash_pcc_text_bytes(&text_bytes))?;
        let ssa_blake3 = Blake3Hex::parse(parsed_prog.ssa_blake3())?;
        let dependency_sw_hashes: Vec<Blake3Hex> = if !parsed_prog.sw_imports().is_empty() {
            parsed_prog
                .sw_imports()
                .iter()
                .map(|imp| imp.import_id_hex.clone())
                .collect()
        } else {
            parsed_prog
                .sw_callees()
                .iter()
                .map(|c| c.raw_text_blake3.clone())
                .collect()
        };
        let input = Self {
            canonical_name: parsed_prog.fn_name().to_string(),
            import_id_hex,
            depth: parsed_prog.depth(),
            arity: parsed_prog.arity(),
            frame_bytes: parsed_prog.frame_bytes(),
            static_stack_bytes: parsed_prog.static_stack_bound_bytes(),
            isa_required: parsed_prog.derived_isa_required(),
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            body_subranges,
            callee_target_offsets,
            entry_pre: parsed_prog.entry_pre().clone(),
            dependency_sw_hashes,
        };
        input.verify_link_integrity()?;
        Ok(input)
    }

    /// One-way projection erasing proof fields from a certified [`StoreWorldCalleeRecord`] into
    /// untrusted linker material. No reverse conversion exists.
    pub fn from_certified_record(
        rec: &StoreWorldCalleeRecord,
        import_id_hex: Option<Blake3Hex>,
    ) -> Result<Self, CallError> {
        StoreWorldCalleeStore::verify_record_integrity(rec)?;
        let StoreWorldCalleeRecord {
            origin,
            program: _,
            canonical_name,
            depth,
            arity,
            frame_bytes,
            static_stack_bytes,
            isa_required,
            ssa_blake3,
            stmt_blake3: _,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            text_hex: _,
            body_subranges,
            entry_pre,
            independent_kernel_verified: _,
            trust_model: _,
            export_blake3: _,
            semantics_closure_blake3: _,
            dependency_sw_hashes,
        } = rec;
        let callee_target_offsets = match origin {
            StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: _,
                lean_module: _,
                lean_callee_fn: _,
                lean_contract_theorem: _,
                lean_frame_theorem: _,
                lean_resource_theorem: _,
                olean_dir: _,
                olean_blake3: _,
                callee_target_offsets,
                parsed_prog: _,
            } => callee_target_offsets.clone(),
            StoreWorldCalleeOrigin::Builtin { name } => {
                return Err(CallError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!("cannot project Builtin record `{name}` into SwLinkCalleeInput"),
                ));
            }
        };
        let mut deps = Vec::with_capacity(dependency_sw_hashes.len());
        for d in dependency_sw_hashes {
            deps.push(Blake3Hex::parse(d)?);
        }
        let input = Self {
            canonical_name: canonical_name.clone(),
            import_id_hex,
            depth: *depth,
            arity: *arity,
            frame_bytes: *frame_bytes,
            static_stack_bytes: *static_stack_bytes,
            isa_required: *isa_required,
            ssa_blake3: ssa_blake3.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            text_blake3: text_blake3.clone(),
            text_bytes: text_bytes.clone(),
            body_subranges: body_subranges.clone(),
            callee_target_offsets,
            entry_pre: entry_pre.clone(),
            dependency_sw_hashes: deps,
        };
        input.verify_link_integrity()?;
        Ok(input)
    }

    /// Exhaustively validate structural and cryptographic link-input invariants (ZERO `..` wildcards).
    pub fn verify_link_integrity(&self) -> Result<(), CallError> {
        let Self {
            canonical_name,
            import_id_hex,
            depth,
            arity,
            frame_bytes,
            static_stack_bytes,
            isa_required: _,
            ssa_blake3: _,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            body_subranges,
            callee_target_offsets,
            entry_pre,
            dependency_sw_hashes: _,
        } = self;
        if canonical_name.trim().is_empty() {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                "SwLinkCalleeInput has empty canonical_name",
            ));
        }
        if *depth == 0 || *depth > MAX_SW_CALL_DEPTH {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!(
                    "SwLinkCalleeInput `{canonical_name}` depth {depth} outside 1..={MAX_SW_CALL_DEPTH}"
                ),
            ));
        }
        if *arity == 0 || *arity > 4 {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!("SwLinkCalleeInput `{canonical_name}` arity {arity} outside 1..=4"),
            ));
        }
        if !frame_bytes.is_multiple_of(16) || *frame_bytes < 32 || *frame_bytes > MAX_SW_FRAME_BYTES
        {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!("SwLinkCalleeInput `{canonical_name}` has invalid frame_bytes {frame_bytes}"),
            ));
        }
        let min_static_stack = frame_bytes.checked_add(8).ok_or_else(|| {
            CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!("SwLinkCalleeInput `{canonical_name}` frame_bytes overflow"),
            )
        })?;
        if *static_stack_bytes < min_static_stack
            || *static_stack_bytes > MAX_SW_STATIC_STACK_BYTES
        {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!(
                    "SwLinkCalleeInput `{canonical_name}` static_stack_bytes ({static_stack_bytes}) outside [{min_static_stack}, {MAX_SW_STATIC_STACK_BYTES}]"
                ),
            ));
        }
        if text_bytes.is_empty() {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_INVALID",
                format!("SwLinkCalleeInput `{canonical_name}` has empty text_bytes"),
            ));
        }
        let actual_raw = blake3::hash(text_bytes).to_hex().to_string();
        if raw_text_blake3.as_str() != actual_raw {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_HASH_MISMATCH",
                format!(
                    "SwLinkCalleeInput `{canonical_name}` raw_text_blake3 mismatch (recorded={raw_text_blake3}, actual={actual_raw})"
                ),
            ));
        }
        let actual_text = hash_pcc_text_bytes(text_bytes);
        if text_blake3.as_str() != actual_text {
            return Err(CallError::new(
                "E_SW_LINK_INPUT_HASH_MISMATCH",
                format!(
                    "SwLinkCalleeInput `{canonical_name}` text_blake3 mismatch (recorded={text_blake3}, actual={actual_text})"
                ),
            ));
        }
        validate_code_body_subranges(
            body_subranges,
            text_bytes.len() as u64,
            &format!("SwLinkCalleeInput `{canonical_name}`"),
        )?;
        for &(cidx, off) in callee_target_offsets {
            if off >= text_bytes.len() {
                return Err(CallError::new(
                    "E_SW_LINK_INPUT_INVALID",
                    format!(
                        "SwLinkCalleeInput `{canonical_name}` callee_target_offset ({cidx}, {off}) exceeds text_bytes len {}",
                        text_bytes.len()
                    ),
                ));
            }
        }
        for t in &entry_pre.writable_tables {
            let _ = t.stride_shift()?;
        }
        if let Some(imp) = import_id_hex {
            if imp == raw_text_blake3 || imp == text_blake3 {
                return Err(CallError::new(
                    "E_SW_LINK_INPUT_INVALID",
                    format!(
                        "SwLinkCalleeInput `{canonical_name}` import_id_hex collides with machine-code hash"
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Untrusted link-only callee table (`SwLinkInputTable`) for `noble-lower`.
///
/// Holds ONLY untrusted [`SwLinkCalleeInput`] link material (ZERO proof authority, ZERO prefix
/// matching, ZERO cross-domain fallback) while preserving recursive dependency closure validation.
#[derive(Clone, Debug, Default)]
pub struct SwLinkInputTable {
    inputs: Vec<SwLinkCalleeInput>,
    by_import_id: BTreeMap<String, usize>,
    by_ssa_and_raw: BTreeMap<(String, String), usize>,
}

impl SwLinkInputTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn all(&self) -> &[SwLinkCalleeInput] {
        &self.inputs
    }

    /// Register an untrusted [`SwLinkCalleeInput`], rejecting integrity errors and conflicting
    /// duplicate definitions fail-closed.
    pub fn register(&mut self, input: SwLinkCalleeInput) -> Result<(), CallError> {
        input.verify_link_integrity()?;
        let ssa_raw_key = (
            input.ssa_blake3.as_str().to_string(),
            input.raw_text_blake3.as_str().to_string(),
        );
        if let Some(&existing_idx) = self.by_ssa_and_raw.get(&ssa_raw_key) {
            if self.inputs[existing_idx] == input {
                return Ok(());
            }
            return Err(CallError::new(
                "E_SW_LINK_INPUT_CONFLICT",
                format!(
                    "conflicting SwLinkCalleeInput for (ssa={}, raw={})",
                    input.ssa_blake3, input.raw_text_blake3
                ),
            ));
        }
        if let Some(ref imp) = input.import_id_hex {
            if let Some(&existing_idx) = self.by_import_id.get(imp.as_str()) {
                if self.inputs[existing_idx] == input {
                    return Ok(());
                }
                return Err(CallError::new(
                    "E_SW_LINK_INPUT_CONFLICT",
                    format!("conflicting SwLinkCalleeInput for SwImportId `{imp}`"),
                ));
            }
        }
        let idx = self.inputs.len();
        self.by_ssa_and_raw.insert(ssa_raw_key, idx);
        if let Some(ref imp) = input.import_id_hex {
            self.by_import_id.insert(imp.as_str().to_string(), idx);
        }
        self.inputs.push(input);
        Ok(())
    }

    /// One-way downgrade of a certified [`StoreWorldCalleeStore`] into untrusted link material.
    pub fn from_certified_store(store: &StoreWorldCalleeStore) -> Result<Self, CallError> {
        store.verify_recursive_dependencies()?;
        let mut table = Self::new();
        for rec in store.all() {
            table.register(SwLinkCalleeInput::from_certified_record(rec, None)?)?;
        }
        table.verify_recursive_dependencies()?;
        Ok(table)
    }

    /// Verify recursively that every `dependency_sw_hashes` entry referenced by every registered
    /// link input is present in this table (matching by exact `import_id_hex` or exact
    /// `raw_text_blake3`).
    pub fn verify_recursive_dependencies(&self) -> Result<(), CallError> {
        for inp in &self.inputs {
            for dep in &inp.dependency_sw_hashes {
                let present = self.by_import_id.contains_key(dep.as_str())
                    || self.inputs.iter().any(|cand| cand.raw_text_blake3 == *dep);
                if !present {
                    return Err(CallError::new(
                        "E_SW_LINK_MISSING_DEPENDENCY",
                        format!(
                            "SwLinkCalleeInput `{}` depends on `{dep}` which is missing from SwLinkInputTable",
                            inp.canonical_name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Exact 64-hex `SwImportId` lookup (ZERO prefix matching, ZERO cross-domain fallback).
    pub fn find_by_import_id(&self, import_id_hex: &str) -> Option<&SwLinkCalleeInput> {
        let exact = Blake3Hex::parse(import_id_hex).ok()?;
        let &idx = self.by_import_id.get(exact.as_str())?;
        self.inputs.get(idx)
    }

    /// Exact `(ssa_blake3, raw_text_blake3)` lookup.
    pub fn find_by_ssa_and_raw_hash(
        &self,
        ssa_blake3: &str,
        raw_text_blake3: &str,
    ) -> Option<&SwLinkCalleeInput> {
        let &idx = self
            .by_ssa_and_raw
            .get(&(ssa_blake3.to_string(), raw_text_blake3.to_string()))?;
        self.inputs.get(idx)
    }

    /// Strict exact 64-hex `SwImportId` resolution with arity check for v2 linking.
    pub fn resolve_exact_import_id(
        &self,
        import_id_hex: &str,
        arity: usize,
    ) -> Result<&SwLinkCalleeInput, CallError> {
        let exact = Blake3Hex::parse(import_id_hex).map_err(|_| {
            CallError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!("link table requires exact 64-hex SwImportId, got `{import_id_hex}`"),
            )
        })?;
        let Some(inp) = self.find_by_import_id(exact.as_str()) else {
            return Err(CallError::new(
                "E_SW_LINK_MISSING_DEPENDENCY",
                format!("no SwLinkCalleeInput registered for exact SwImportId `{exact}`"),
            ));
        };
        inp.verify_link_integrity()?;
        if inp.arity != arity {
            return Err(CallError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!(
                    "link input `{}` arity {} != expected {arity}",
                    inp.canonical_name, inp.arity
                ),
            ));
        }
        Ok(inp)
    }

    /// Strict exact 64-hex `raw_text_blake3` resolution with arity check (NO prefix matching!).
    pub fn resolve_exact_raw_hash(
        &self,
        raw_text_hex: &str,
        arity: usize,
    ) -> Result<&SwLinkCalleeInput, CallError> {
        let exact = Blake3Hex::parse(raw_text_hex).map_err(|_| {
            CallError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "SwLinkInputTable requires exact 64-hex raw_text_blake3, got `{raw_text_hex}`"
                ),
            )
        })?;
        let matches: Vec<&SwLinkCalleeInput> = self
            .inputs
            .iter()
            .filter(|inp| inp.raw_text_blake3 == exact)
            .collect();
        let inp = match matches.len() {
            0 => {
                return Err(CallError::new(
                    "E_SW_LINK_MISSING_DEPENDENCY",
                    format!("no SwLinkCalleeInput registered for raw_text_blake3 `{exact}`"),
                ));
            }
            1 => matches[0],
            n => {
                return Err(CallError::new(
                    "E_SW_CALLEE_AMBIGUOUS_HASH",
                    format!(
                        "multiple ({n}) SwLinkCalleeInputs share raw_text_blake3 `{exact}`; disambiguate via SwImportId"
                    ),
                ));
            }
        };
        inp.verify_link_integrity()?;
        if inp.arity != arity {
            return Err(CallError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!(
                    "link input `{}` arity {} != expected {arity}",
                    inp.canonical_name, inp.arity
                ),
            ));
        }
        Ok(inp)
    }

    /// Resolve every `StoreWorld` callee edge of `prog` (either v2 `sw_imports` or legacy v1
    /// `sw_callees`) into ordered untrusted [`SwLinkCalleeInput`] references.
    pub fn resolve_for_program(
        &self,
        prog: &StoreWorldSsaProgram,
    ) -> Result<Vec<(usize, &SwLinkCalleeInput)>, CallError> {
        let mut out = Vec::new();
        if !prog.sw_imports().is_empty() {
            for imp in prog.sw_imports() {
                let inp = self.resolve_exact_import_id(imp.import_id_hex.as_str(), imp.arity)?;
                out.push((imp.callee_idx, inp));
            }
        } else {
            for c in prog.sw_callees() {
                let inp = self
                    .find_by_ssa_and_raw_hash(c.ssa_blake3.as_str(), c.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        CallError::new(
                            "E_SW_LINK_MISSING_DEPENDENCY",
                            format!(
                                "link input for `{}` (ssa={}, raw={}) missing from SwLinkInputTable",
                                c.canonical_name, c.ssa_blake3, c.raw_text_blake3
                            ),
                        )
                    })?;
                inp.verify_link_integrity()?;
                if inp.arity != c.arity {
                    return Err(CallError::new(
                        "E_SW_CALLEE_ARITY_MISMATCH",
                        format!(
                            "link input `{}` arity {} != expected {}",
                            inp.canonical_name, inp.arity, c.arity
                        ),
                    ));
                }
                out.push((c.callee_idx, inp));
            }
        }
        out.sort_by_key(|&(idx, _)| idx);
        Ok(out)
    }
}

/// Unified link-table view over both built-in pure callees (`call`) and certified mutable
/// `StoreWorld` callees (`call_sw`), ordered strictly by `callee_idx` (`0..N`).
#[derive(Clone, Copy, Debug)]
pub enum UnifiedStoreWorldCallee<'a> {
    Builtin(&'a ResolvedCallee),
    StoreWorld(&'a ResolvedStoreWorldCallee),
}

impl<'a> UnifiedStoreWorldCallee<'a> {
    pub fn callee_idx(&self) -> usize {
        match self {
            Self::Builtin(c) => c.callee_idx,
            Self::StoreWorld(c) => c.callee_idx,
        }
    }

    pub fn canonical_name(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.canonical_name,
            Self::StoreWorld(c) => &c.canonical_name,
        }
    }

    pub fn ssa_blake3(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.ssa_blake3,
            Self::StoreWorld(c) => c.ssa_blake3.as_str(),
        }
    }

    pub fn raw_text_blake3(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.raw_text_blake3,
            Self::StoreWorld(c) => c.raw_text_blake3.as_str(),
        }
    }

    pub fn text_blake3(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.text_blake3,
            Self::StoreWorld(c) => c.text_blake3.as_str(),
        }
    }

    pub fn arity(&self) -> usize {
        match self {
            Self::Builtin(c) => c.arity,
            Self::StoreWorld(c) => c.arity,
        }
    }

    pub fn static_stack_bytes(&self) -> usize {
        match self {
            Self::Builtin(c) => c.effective_stack_bytes(),
            Self::StoreWorld(c) => c.static_stack_bytes,
        }
    }

    pub fn text_bytes(&self) -> &'a [u8] {
        match self {
            Self::Builtin(c) => &c.text_bytes,
            Self::StoreWorld(c) => &c.text_bytes,
        }
    }

    pub fn isa_required(&self) -> IsaRequirement {
        match self {
            Self::Builtin(c) => c.isa_required,
            Self::StoreWorld(c) => c.isa_required,
        }
    }
}

/// Origin of a persisted `StoreWorld` callee record (`NSSA-2C`).
///
/// `Builtin` is strictly forbidden when deserializing any external store file on disk
/// (`E_SW_STORE_BUILTIN_FORBIDDEN`) so disk JSON can NEVER smuggle unverified built-in entries.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "origin", rename_all = "snake_case")]
pub enum StoreWorldCalleeOrigin {
    Builtin {
        name: String,
    },
    CertifiedStoreWorld {
        depth: usize,
        lean_module: String,
        lean_callee_fn: String,
        lean_contract_theorem: String,
        lean_frame_theorem: String,
        lean_resource_theorem: String,
        #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
        olean_dir: Option<String>,
        #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
        olean_blake3: Option<String>,
        /// Target offsets (`(callee_idx, target_offset)`) for every callee invoked by this
        /// `StoreWorld` program, allowing parent consumers to reconstruct the child's exact
        /// `LinkedCallee` table when binding child `execFn`/`peakStackFn` in Lean (R8 P0).
        #[serde(default = "crate::serde_default_vec")]
        callee_target_offsets: Vec<(usize, usize)>,
        parsed_prog: Box<StoreWorldSsaProgram>,
    },
}

/// Half-open verified non-padding machine-code byte subrange `[start_offset, end_offset)`
/// relative to an artifact's base offset `0` (`R27 P1-B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CodeBodySubrange {
    pub start_offset: u64,
    pub end_offset: u64,
}

/// Validate that `subranges` is non-empty, with each entry strictly non-empty
/// (`start_offset < end_offset`), sorted, non-overlapping, and contained within `[0, total_len]`.
pub fn validate_code_body_subranges(
    subranges: &[CodeBodySubrange],
    total_len: u64,
    label: &str,
) -> Result<(), CallError> {
    if subranges.is_empty() {
        return Err(CallError::new(
            "E_SW_STORE_INVALID",
            format!("{label} body_subranges must be non-empty"),
        ));
    }
    let mut prev_end: Option<u64> = None;
    for (idx, sub) in subranges.iter().enumerate() {
        let CodeBodySubrange {
            start_offset,
            end_offset,
        } = *sub;
        if start_offset >= end_offset {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "{label} body_subranges[{idx}] has empty/inverted range [{start_offset}, {end_offset})"
                ),
            ));
        }
        if end_offset > total_len {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "{label} body_subranges[{idx}] [{start_offset}, {end_offset}) exceeds artifact length {total_len}"
                ),
            ));
        }
        if let Some(pe) = prev_end {
            if start_offset < pe {
                return Err(CallError::new(
                    "E_SW_STORE_INVALID",
                    format!(
                        "{label} body_subranges[{idx}] [{start_offset}, {end_offset}) is unsorted or overlaps previous end {pe}"
                    ),
                ));
            }
        }
        prev_end = Some(end_offset);
    }
    Ok(())
}

/// Canonical alpha-invariant program kind tag (`R32 P1-C`):
/// - `"ssa"` for any `"ssa:<fn_name>"` record (the suffix after `"ssa:"` is the alpha-renamable
///   display name while the exact SSA semantics is committed by `ssa_blake3` and `stmt_blake3`),
/// - the exact built-in program name (`"wire_echo_be"`, `"kv_wire_tx"`) otherwise.
pub fn canonical_sw_program_kind(program: &str) -> &str {
    if program.starts_with("ssa:") {
        "ssa"
    } else {
        program
    }
}

/// Content-addressed certified mutable `StoreWorld` callee record (`NSSA-2C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeRecord {
    pub origin: StoreWorldCalleeOrigin,
    /// Explicit verified program specification identity (`"ssa:<fn_name>"` ONLY; built-in
    /// `wire_echo_be`/`kv_wire_tx` are forbidden in `StoreWorldCalleeRecord` and live in
    /// `PinnedBuiltinStoreWorldManifest`, `R34 P1-A`). Required with NO `#[serde(default)]`.
    pub program: String,
    pub canonical_name: String,
    pub depth: usize,
    pub arity: usize,
    pub frame_bytes: usize,
    pub static_stack_bytes: usize,
    #[serde(default = "crate::serde_default_isa")]
    pub isa_required: IsaRequirement,
    pub ssa_blake3: Blake3Hex,
    /// 64-hex consumer-owned proved Lean statement digest (`PCC_STORE_WORLD_STMT_DOMAIN`; required
    /// with NO `#[serde(default)]`, `R32 P1-C`).
    pub stmt_blake3: String,
    pub raw_text_blake3: Blake3Hex,
    pub text_blake3: Blake3Hex,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    /// Exact non-padding verified machine-code byte subranges relative to this artifact's base `0`
    /// (`[0, caller_len)` plus each direct child's translated `body_subranges`, sorted and
    /// non-overlapping, excluding internal alignment padding gaps; `R27 P1-B`, `R28 P1-B`).
    pub body_subranges: Vec<CodeBodySubrange>,
    pub entry_pre: StoreWorldEntryPre,
    pub independent_kernel_verified: bool,
    pub trust_model: String,
    /// Explicit 64-hex `leanexport` BLAKE3 digest anchoring independent dual-kernel provenance
    /// (`R34 P1-B`). Enforces `independent_kernel_verified == export_blake3.is_some()` fail-closed
    /// and MUST be explicitly present in JSON (`"export_blake3": null` when false).
    pub export_blake3: Option<String>,
    pub semantics_closure_blake3: String,
    #[serde(default = "crate::serde_default_vec")]
    pub dependency_sw_hashes: Vec<String>,
}

/// On-disk JSON store file for certified mutable `StoreWorld` callees (`NSSA-2C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeStoreFile {
    pub schema: String,
    pub callees: Vec<StoreWorldCalleeRecord>,
}

/// Expected prior on-disk state for atomic CAS commits into a `StoreWorldCalleeStore` (R10 P2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreWorldPriorPin {
    /// Destination store index file MUST NOT exist yet.
    Absent,
    /// Destination store index file MUST exist and match this exact BLAKE3 hex digest.
    Exact(Blake3Hex),
}

/// Exclusive RAII lockfile guard serializing `StoreWorldCalleeStore` mutations (R9 P1 #3 + R10 P2 + R13 #1).
///
/// Acquired via exclusive `OpenOptions::create_new(true)` on `<dest_file_name>.noble-store.lock`
/// inside the canonical store directory (shared with `CalleeStoreLock`) and released
/// unconditionally on `Drop`.
#[derive(Debug)]
pub struct StoreWorldStoreLock {
    canon_store_json: PathBuf,
    lock_path: PathBuf,
}

impl StoreWorldStoreLock {
    pub fn lock_path(&self) -> &Path {
        &self.lock_path
    }

    pub fn canon_store_json(&self) -> &Path {
        &self.canon_store_json
    }

    pub fn canon_store_dir(&self) -> &Path {
        self.canon_store_json
            .parent()
            .unwrap_or_else(|| Path::new("."))
    }

    pub fn acquire(
        store_path: &Path,
        max_attempts: usize,
        backoff: Duration,
    ) -> Result<Self, CallError> {
        let (store_json, _root_dir) = StoreWorldCalleeStore::resolve_store_paths(store_path);
        let (canon_store_json, lock_path) = canonical_store_lock_path(&store_json).map_err(|e| {
            let code = if e.code == "E_CALL_STORE_INVALID" {
                "E_SW_STORE_INVALID"
            } else {
                "E_SW_STORE_IO"
            };
            CallError::new(code, e.message)
        })?;
        let pid = std::process::id();
        let lock_seq = SW_STORE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        for attempt in 0..max_attempts {
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(mut f) => {
                    let _ = writeln!(f, "pid={pid} seq={lock_seq}").is_err();
                    let _ = f.sync_all().is_err();
                    return Ok(Self {
                        canon_store_json,
                        lock_path,
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if attempt.saturating_add(1) < max_attempts {
                        thread::sleep(backoff);
                    }
                }
                Err(e) => {
                    return Err(CallError::new(
                        "E_SW_STORE_IO",
                        format!(
                            "failed acquiring StoreWorld store lock {}: {e}",
                            lock_path.display()
                        ),
                    ));
                }
            }
        }
        Err(CallError::new(
            "E_SW_STORE_LOCK_BUSY",
            format!(
                "StoreWorld store lock {} remained busy after {max_attempts} attempts",
                lock_path.display()
            ),
        ))
    }
}

impl Drop for StoreWorldStoreLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.lock_path);
    }
}

/// Content-addressed BLAKE3 store of certified mutable `StoreWorld` callees (`NSSA-2C`).
///
/// Keyed by full `(ssa_blake3, raw_text_blake3, semantics_closure_blake3)` identity so multiple
/// distinct verified contracts for identical machine bytes coexist cleanly without collision.
#[derive(Clone, Debug, Default)]
pub struct StoreWorldCalleeStore {
    records: Vec<StoreWorldCalleeRecord>,
    by_identity: BTreeMap<String, usize>,
}

/// Domain tag for unique `(ssa_blake3, raw_text_blake3, semantics_closure_blake3)` store identity.
pub const STORE_WORLD_RECORD_IDENTITY_DOMAIN: &str = "noble-sw-record-id/v1";

impl StoreWorldCalleeStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Compute the immutable contract-and-implementation identity key for a `StoreWorldCalleeRecord`,
    /// binding `(arity, canonical_program_kind, ssa_blake3, raw_text_blake3, stmt_blake3,
    /// semantics_closure_blake3)` and excluding non-semantic alpha-renamable function names
    /// (`R8 P1 #2` + `R32 P1-C`).
    pub fn record_identity_key(rec: &StoreWorldCalleeRecord) -> String {
        let mut buf = Vec::with_capacity(384);
        buf.extend_from_slice(&(rec.arity as u64).to_le_bytes());
        buf.push(0);
        buf.extend_from_slice(canonical_sw_program_kind(&rec.program).as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.raw_text_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.stmt_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.semantics_closure_blake3.as_bytes());
        buf.push(0);
        blake3_domain(STORE_WORLD_RECORD_IDENTITY_DOMAIN, &buf)
    }

    /// Compare two `StoreWorldCalleeRecord`s for semantic equivalence (ignoring only non-semantic
    /// alpha-renamable `canonical_name` / `parsed_prog.fn_name`, while checking EVERY semantic,
    /// contract, machine-byte, and `.olean` binding field exhaustively with ZERO `..` wildcards!).
    pub fn records_semantically_equivalent(
        a: &StoreWorldCalleeRecord,
        b: &StoreWorldCalleeRecord,
    ) -> bool {
        let StoreWorldCalleeRecord {
            origin: a_origin,
            program: a_program,
            canonical_name: _,
            depth: a_depth,
            arity: a_arity,
            frame_bytes: a_frame_bytes,
            static_stack_bytes: a_static_stack_bytes,
            isa_required: a_isa_required,
            ssa_blake3: a_ssa_blake3,
            stmt_blake3: a_stmt_blake3,
            raw_text_blake3: a_raw_text_blake3,
            text_blake3: a_text_blake3,
            text_bytes: a_text_bytes,
            text_hex: a_text_hex,
            body_subranges: a_body_subranges,
            entry_pre: a_entry_pre,
            independent_kernel_verified: a_ind,
            trust_model: a_trust,
            export_blake3: a_export,
            semantics_closure_blake3: a_sem,
            dependency_sw_hashes: a_deps,
        } = a;
        let StoreWorldCalleeRecord {
            origin: b_origin,
            program: b_program,
            canonical_name: _,
            depth: b_depth,
            arity: b_arity,
            frame_bytes: b_frame_bytes,
            static_stack_bytes: b_static_stack_bytes,
            isa_required: b_isa_required,
            ssa_blake3: b_ssa_blake3,
            stmt_blake3: b_stmt_blake3,
            raw_text_blake3: b_raw_text_blake3,
            text_blake3: b_text_blake3,
            text_bytes: b_text_bytes,
            text_hex: b_text_hex,
            body_subranges: b_body_subranges,
            entry_pre: b_entry_pre,
            independent_kernel_verified: b_ind,
            trust_model: b_trust,
            export_blake3: b_export,
            semantics_closure_blake3: b_sem,
            dependency_sw_hashes: b_deps,
        } = b;
        if canonical_sw_program_kind(a_program) != canonical_sw_program_kind(b_program)
            || a_depth != b_depth
            || a_arity != b_arity
            || a_frame_bytes != b_frame_bytes
            || a_static_stack_bytes != b_static_stack_bytes
            || a_isa_required != b_isa_required
            || a_ssa_blake3 != b_ssa_blake3
            || a_stmt_blake3 != b_stmt_blake3
            || a_raw_text_blake3 != b_raw_text_blake3
            || a_text_blake3 != b_text_blake3
            || a_text_bytes != b_text_bytes
            || a_text_hex != b_text_hex
            || a_body_subranges != b_body_subranges
            || a_entry_pre != b_entry_pre
            || a_ind != b_ind
            || a_trust != b_trust
            || a_export != b_export
            || a_sem != b_sem
            || a_deps != b_deps
        {
            return false;
        }
        match (a_origin, b_origin) {
            (
                StoreWorldCalleeOrigin::CertifiedStoreWorld {
                    depth: ad,
                    lean_module: am,
                    lean_callee_fn: af,
                    lean_contract_theorem: ac,
                    lean_frame_theorem: afr,
                    lean_resource_theorem: ar,
                    olean_dir: aod,
                    olean_blake3: aob,
                    callee_target_offsets: aoff,
                    parsed_prog: ap,
                },
                StoreWorldCalleeOrigin::CertifiedStoreWorld {
                    depth: bd,
                    lean_module: bm,
                    lean_callee_fn: bf,
                    lean_contract_theorem: bc,
                    lean_frame_theorem: bfr,
                    lean_resource_theorem: br,
                    olean_dir: bod,
                    olean_blake3: bob,
                    callee_target_offsets: boff,
                    parsed_prog: bp,
                },
            ) => {
                ad == bd
                    && am == bm
                    && af == bf
                    && ac == bc
                    && afr == bfr
                    && ar == br
                    && aod == bod
                    && aob == bob
                    && aoff == boff
                    && ap.arity == bp.arity
                    && ap.num_slots == bp.num_slots
                    && ap.frame_bytes == bp.frame_bytes
                    && ap.body == bp.body
                    && ap.ret_slot == bp.ret_slot
                    && ap.entry_pre == bp.entry_pre
                    && ap.callees == bp.callees
                    && ap.sw_callees == bp.sw_callees
                    && ap.sw_imports == bp.sw_imports
                    && ap.ssa_blake3 == bp.ssa_blake3
            }
            _ => false,
        }
    }

    /// Resolve a `--callee-store` / `--register-store` CLI path (either a directory or a `.json`
    /// file path) into `(store_json_path, store_root_dir)`.
    pub fn resolve_store_paths(path: &Path) -> (PathBuf, PathBuf) {
        let is_json_file = path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("json"));
        if is_json_file {
            let root = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            (path.to_path_buf(), root)
        } else {
            (
                path.join(STORE_WORLD_CALLEE_STORE_FILENAME),
                path.to_path_buf(),
            )
        }
    }

    /// Verify every cryptographic and structural invariant of a `StoreWorldCalleeRecord`
    /// with exhaustive destructuring (ZERO `..` wildcards!).
    pub fn verify_record_integrity(rec: &StoreWorldCalleeRecord) -> Result<(), CallError> {
        let StoreWorldCalleeRecord {
            origin,
            program,
            canonical_name,
            depth,
            arity,
            frame_bytes,
            static_stack_bytes,
            isa_required,
            ssa_blake3,
            stmt_blake3,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            text_hex,
            body_subranges,
            entry_pre,
            independent_kernel_verified,
            trust_model,
            export_blake3,
            semantics_closure_blake3,
            dependency_sw_hashes,
        } = rec;

        if canonical_name.trim().is_empty() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                "StoreWorld callee record has empty canonical_name",
            ));
        }
        if program.trim().is_empty() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` has empty program"),
            ));
        }
        let Some(ssa_fn_name) = program.strip_prefix("ssa:") else {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` has forbidden non-SSA program `{program}` (StoreWorldCalleeRecord accepts ONLY genuine `ssa:<fn_name>` programs; built-in programs belong in PinnedBuiltinStoreWorldManifest)"
                ),
            ));
        };
        if ssa_fn_name != canonical_name {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` program `{program}` disagrees with canonical_name"
                ),
            ));
        }
        if trust_model.trim().is_empty() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` has empty trust_model"),
            ));
        }
        Blake3Hex::parse(semantics_closure_blake3).map_err(|_| {
            CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` has invalid semantics_closure_blake3 `{semantics_closure_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        if *independent_kernel_verified != export_blake3.is_some() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` violates provenance invariant: independent_kernel_verified ({independent_kernel_verified}) != export_blake3.is_some() ({})",
                    export_blake3.is_some()
                ),
            ));
        }
        if let Some(exp) = export_blake3 {
            Blake3Hex::parse(exp).map_err(|_| {
                CallError::new(
                    "E_SW_STORE_INVALID",
                    format!(
                        "StoreWorld callee `{canonical_name}` has invalid export_blake3 `{exp}` (expected 64-hex BLAKE3 digest)"
                    ),
                )
            })?;
        }
        Blake3Hex::parse(stmt_blake3).map_err(|_| {
            CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` has invalid stmt_blake3 `{stmt_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        if *arity == 0 || *arity > 4 {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` arity {arity} outside 1..=4"),
            ));
        }
        if !frame_bytes.is_multiple_of(16) || *frame_bytes < 32 || *frame_bytes > MAX_SW_FRAME_BYTES
        {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` has invalid frame_bytes {frame_bytes}"),
            ));
        }
        let min_static_stack = frame_bytes.checked_add(8).ok_or_else(|| {
            CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` frame_bytes overflow"),
            )
        })?;
        if *static_stack_bytes < min_static_stack
            || *static_stack_bytes > MAX_SW_STATIC_STACK_BYTES
        {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` static_stack_bytes ({static_stack_bytes}) outside [{min_static_stack}, {MAX_SW_STATIC_STACK_BYTES}]"
                ),
            ));
        }
        if text_bytes.is_empty() {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!("StoreWorld callee `{canonical_name}` has empty text_bytes"),
            ));
        }
        let actual_raw = blake3::hash(text_bytes).to_hex().to_string();
        if raw_text_blake3.as_str() != actual_raw {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!(
                    "StoreWorld callee `{canonical_name}` raw_text_blake3 mismatch (recorded={raw_text_blake3}, actual={actual_raw})"
                ),
            ));
        }
        let actual_text_b3 = hash_pcc_text_bytes(text_bytes);
        if text_blake3.as_str() != actual_text_b3 {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!(
                    "StoreWorld callee `{canonical_name}` text_blake3 mismatch (recorded={text_blake3}, actual={actual_text_b3})"
                ),
            ));
        }
        let actual_hex = bytes_to_hex(text_bytes);
        if actual_hex != *text_hex {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!("StoreWorld callee `{canonical_name}` text_hex disagrees with text_bytes"),
            ));
        }
        validate_code_body_subranges(
            body_subranges,
            text_bytes.len() as u64,
            &format!("StoreWorld callee `{canonical_name}`"),
        )?;
        for t in &entry_pre.writable_tables {
            let _ = t.stride_shift()?;
        }

        match origin {
            StoreWorldCalleeOrigin::Builtin { name } => {
                return Err(CallError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!(
                        "StoreWorld callee `{canonical_name}` (builtin `{name}`) has forbidden Builtin origin"
                    ),
                ));
            }
            StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: origin_depth,
                lean_module,
                lean_callee_fn,
                lean_contract_theorem,
                lean_frame_theorem,
                lean_resource_theorem,
                olean_dir,
                olean_blake3,
                callee_target_offsets,
                parsed_prog,
            } => {
                if *depth == 0 || *depth > MAX_SW_CALL_DEPTH || *origin_depth != *depth {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` depth mismatch or out of bounds (record={depth}, origin={origin_depth})"
                        ),
                    ));
                }
                if lean_module.is_empty()
                    || lean_callee_fn.is_empty()
                    || lean_contract_theorem.is_empty()
                    || lean_frame_theorem.is_empty()
                    || lean_resource_theorem.is_empty()
                {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` has empty Lean binding identifier"
                        ),
                    ));
                }
                let recomputed_ssa = try_compute_store_world_ssa_blake3_with_imports(
                    StoreWorldHashInputs {
                        arity: parsed_prog.arity(),
                        num_slots: parsed_prog.num_slots(),
                        frame_bytes: parsed_prog.frame_bytes(),
                        ret_slot: parsed_prog.ret_slot(),
                        body: parsed_prog.body(),
                        entry_pre: parsed_prog.entry_pre(),
                        callees: parsed_prog.callees(),
                        sw_callees: parsed_prog.sw_callees(),
                        sw_imports: parsed_prog.sw_imports(),
                    },
                )?;
                if parsed_prog.ssa_blake3() != ssa_blake3.as_str()
                    || recomputed_ssa != ssa_blake3.as_str()
                {
                    return Err(CallError::new(
                        "E_SW_STORE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{canonical_name}` ssa_blake3 mismatch (record={ssa_blake3}, parsed={}, recomputed={recomputed_ssa})",
                            parsed_prog.ssa_blake3()
                        ),
                    ));
                }
                if parsed_prog.arity() != *arity
                    || parsed_prog.frame_bytes() != *frame_bytes
                    || parsed_prog.static_stack_bound_bytes() != *static_stack_bytes
                    || parsed_prog.entry_pre() != entry_pre
                {
                    return Err(CallError::new(
                        "E_SW_STORE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{canonical_name}` metadata disagrees with parsed_prog"
                        ),
                    ));
                }
                let expected_depth = parsed_prog.depth();
                if *depth != expected_depth {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` depth ({depth}) != parsed_prog.depth() ({expected_depth})"
                        ),
                    ));
                }
                let expected_isa = parsed_prog.derived_isa_required();
                if *isa_required != expected_isa {
                    return Err(CallError::new(
                        "E_SW_STORE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{canonical_name}` isa_required (`{}`) disagrees with derived (`{}`)",
                            isa_required.as_str(),
                            expected_isa.as_str()
                        ),
                    ));
                }
                let expected_deps: Vec<String> = parsed_prog
                    .sw_callees()
                    .iter()
                    .map(|c| c.raw_text_blake3.as_str().to_string())
                    .collect();
                if *dependency_sw_hashes != expected_deps {
                    return Err(CallError::new(
                        "E_SW_STORE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{canonical_name}` dependency_sw_hashes disagrees with parsed_prog.sw_callees"
                        ),
                    ));
                }
                let total_callees = ((parsed_prog.callees().len()).saturating_add(parsed_prog.sw_callees().len())).saturating_add(parsed_prog.sw_imports().len());
                if parsed_prog.fn_name() != canonical_name
                    || *program != format!("ssa:{}", parsed_prog.fn_name())
                {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` program `{program}` disagrees with parsed_prog.fn_name() `{}`",
                            parsed_prog.fn_name()
                        ),
                    ));
                }
                if !callee_target_offsets.is_empty() && callee_target_offsets.len() != total_callees
                {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` callee_target_offsets len ({}) != total callees ({total_callees})",
                            callee_target_offsets.len()
                        ),
                    ));
                }
                let _ = (olean_dir, olean_blake3);
            }
        }
        Ok(())
    }

    pub fn register_record(&mut self, record: StoreWorldCalleeRecord) -> Result<(), CallError> {
        Self::verify_record_integrity(&record)?;
        let id_key = Self::record_identity_key(&record);
        if let Some(&idx) = self.by_identity.get(&id_key) {
            let existing = &self.records[idx];
            if Self::records_semantically_equivalent(existing, &record) {
                return Ok(());
            }
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!(
                    "conflicting StoreWorld callee record for identity `{id_key}` (canonical_name=`{}`)",
                    record.canonical_name
                ),
            ));
        }
        let idx = self.records.len();
        self.by_identity.insert(id_key, idx);
        self.records.push(record);
        Ok(())
    }

    /// Verify recursively that every child `StoreWorld` callee referenced by every record in this
    /// store is itself admitted in the store with matching `(ssa_blake3, raw_text_blake3, arity,
    /// entry_pre, frame_bytes, static_stack_bytes, depth, isa_required)` (single-graph invariant).
    pub fn verify_recursive_dependencies(&self) -> Result<(), CallError> {
        for rec in &self.records {
            let StoreWorldCalleeOrigin::CertifiedStoreWorld { parsed_prog, .. } = &rec.origin else {
                continue;
            };
            for child in parsed_prog.sw_callees() {
                let matched = self.records.iter().any(|cand| {
                    cand.ssa_blake3 == child.ssa_blake3
                        && cand.raw_text_blake3 == child.raw_text_blake3
                        && cand.arity == child.arity
                        && cand.entry_pre == child.entry_pre
                        && cand.frame_bytes == child.frame_bytes
                        && cand.static_stack_bytes == child.static_stack_bytes
                        && cand.depth == child.depth
                        && cand.isa_required == child.isa_required
                });
                if !matched {
                    return Err(CallError::new(
                        "E_SW_STORE_MISSING_DEPENDENCY",
                        format!(
                            "StoreWorld callee `{}` depends on child `{}` (ssa={}, raw={}) which is not admitted in this store",
                            rec.canonical_name,
                            child.canonical_name,
                            child.ssa_blake3,
                            child.raw_text_blake3
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Load a `StoreWorldCalleeStore` from disk and return BOTH the validated store and the exact
    /// canonical BLAKE3 digest of the raw on-disk index JSON bytes (zero TOCTOU for R8 P0
    /// `--expected-callee-store-blake3` pinning).
    pub fn load_from_path_with_blake3(path: &Path) -> Result<(Self, String), CallError> {
        let (store_json, _) = Self::resolve_store_paths(path);
        let meta = std::fs::symlink_metadata(&store_json).map_err(|e| {
            CallError::new(
                "E_SW_STORE_IO",
                format!("failed stat on StoreWorld callee store {}: {e}", store_json.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee store {} must be a regular non-symlink file",
                    store_json.display()
                ),
            ));
        }
        let raw = std::fs::read_to_string(&store_json).map_err(|e| {
            CallError::new(
                "E_SW_STORE_IO",
                format!("failed reading StoreWorld callee store {}: {e}", store_json.display()),
            )
        })?;
        let index_blake3 = blake3::hash(raw.as_bytes()).to_hex().to_string();
        let raw_val = parse_strict_json_object(&raw).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => CallError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "StoreWorld callee store {} contains duplicate JSON object key `{k}`",
                    store_json.display()
                ),
            ),
            other => CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "malformed StoreWorld callee store JSON {}: {other}",
                    store_json.display()
                ),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "callees",
            Some("export_blake3"),
            &format!("StoreWorld callee store {}", store_json.display()),
        )
        .map_err(|msg| CallError::new("E_SW_STORE_INVALID", msg))?;
        let file: StoreWorldCalleeStoreFile = serde_json::from_value(raw_val).map_err(|e| {
            CallError::new(
                "E_SW_STORE_INVALID",
                format!("malformed StoreWorld callee store JSON {}: {e}", store_json.display()),
            )
        })?;
        if file.schema != STORE_WORLD_CALLEE_STORE_SCHEMA {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "unsupported StoreWorld callee store schema `{}` (expected `{STORE_WORLD_CALLEE_STORE_SCHEMA}`)",
                    file.schema
                ),
            ));
        }
        let mut store = Self::new();
        for rec in file.callees {
            if matches!(rec.origin, StoreWorldCalleeOrigin::Builtin { .. }) {
                return Err(CallError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!(
                        "StoreWorld callee store `{}` contains forbidden StoreWorldCalleeOrigin::Builtin record `{}`",
                        store_json.display(),
                        rec.canonical_name
                    ),
                ));
            }
            store.register_record(rec)?;
        }
        store.verify_recursive_dependencies()?;
        Ok((store, index_blake3))
    }

    /// Load a `StoreWorldCalleeStore` from disk (`--callee-store <dir_or_json>`), rejecting
    /// symlinks, invalid schemas, disk-smuggled `Builtin` origins (`E_SW_STORE_BUILTIN_FORBIDDEN`),
    /// tampered hashes, unvalidated ASTs, and dangling child callee dependencies fail-closed.
    pub fn load_from_path(path: &Path) -> Result<Self, CallError> {
        Self::load_from_path_with_blake3(path).map(|(store, _)| store)
    }

    /// Load a `StoreWorldCalleeStore` if the store file exists on disk, or return an empty store.
    pub fn load_if_exists(path: &Path) -> Result<Self, CallError> {
        let (store_json, _) = Self::resolve_store_paths(path);
        if std::fs::symlink_metadata(&store_json).is_ok() {
            Self::load_from_path(path)
        } else {
            Ok(Self::new())
        }
    }

    /// Atomically persist all certified `StoreWorld` callee records to disk via exclusive lock +
    /// prior-index CAS check + exclusive temp file + `sync_all()` + no-replace `hard_link`
    /// (`Absent`) or atomic `rename` (`Exact`) (R10 P2 + R13 #1).
    ///
    /// No public library caller can overwrite a `StoreWorld` store index without holding
    /// `StoreWorldStoreLock` and matching `expected_prior`.
    pub fn commit_atomic_cas(
        &self,
        path: &Path,
        expected_prior: &StoreWorldPriorPin,
    ) -> Result<String, CallError> {
        let (store_json, _root_dir) = Self::resolve_store_paths(path);
        let lock = StoreWorldStoreLock::acquire(&store_json, 100, Duration::from_millis(20))?;
        self.commit_atomic_cas_with_lock(path, &lock, expected_prior)
    }

    /// Atomically persist all certified `StoreWorld` callee records under an already-held
    /// `StoreWorldStoreLock` for the same canonical destination index file, verifying `expected_prior`
    /// immediately before no-replace `hard_link` (`Absent`) or atomic `rename` (`Exact`)
    /// (R10 P2 + R13 #1).
    pub fn commit_atomic_cas_with_lock(
        &self,
        path: &Path,
        lock: &StoreWorldStoreLock,
        expected_prior: &StoreWorldPriorPin,
    ) -> Result<String, CallError> {
        let (store_json, _root_dir) = Self::resolve_store_paths(path);
        let (canon_store_json, _lock_path) = canonical_store_lock_path(&store_json).map_err(|e| {
            let code = if e.code == "E_CALL_STORE_INVALID" {
                "E_SW_STORE_INVALID"
            } else {
                "E_SW_STORE_IO"
            };
            CallError::new(code, e.message)
        })?;
        if canon_store_json != lock.canon_store_json {
            return Err(CallError::new(
                "E_SW_STORE_LOCK_MISMATCH",
                format!(
                    "StoreWorldStoreLock target ({}) does not match commit target ({})",
                    lock.canon_store_json.display(),
                    canon_store_json.display()
                ),
            ));
        }
        let current_blake3 = Self::read_index_blake3_if_exists(&canon_store_json)?;
        let no_replace = match expected_prior {
            StoreWorldPriorPin::Absent => {
                if let Some(actual) = current_blake3 {
                    return Err(CallError::new(
                        "E_SW_STORE_CONCURRENT_MODIFICATION",
                        format!(
                            "StoreWorld store index expected absent before commit, found BLAKE3 `{actual}`"
                        ),
                    ));
                }
                true
            }
            StoreWorldPriorPin::Exact(expected_hex) => {
                if current_blake3.as_deref() != Some(expected_hex.as_str()) {
                    return Err(CallError::new(
                        "E_SW_STORE_CONCURRENT_MODIFICATION",
                        format!(
                            "StoreWorld store index changed before commit (expected `{}`, current `{:?}`)",
                            expected_hex.as_str(),
                            current_blake3
                        ),
                    ));
                }
                false
            }
        };
        self.save_to_path_with_blake3(&canon_store_json, no_replace)
    }

    /// Read the current on-disk BLAKE3 digest of `store_json`, returning `Ok(None)` if absent.
    pub fn read_index_blake3_if_exists(store_json: &Path) -> Result<Option<String>, CallError> {
        match std::fs::symlink_metadata(store_json) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee store {} must be a regular non-symlink file",
                            store_json.display()
                        ),
                    ));
                }
                let raw = std::fs::read(store_json).map_err(|e| {
                    CallError::new(
                        "E_SW_STORE_IO",
                        format!(
                            "failed reading StoreWorld store {}: {e}",
                            store_json.display()
                        ),
                    )
                })?;
                Ok(Some(blake3::hash(&raw).to_hex().to_string()))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(CallError::new(
                "E_SW_STORE_IO",
                format!("failed stat on StoreWorld store {}: {e}", store_json.display()),
            )),
        }
    }

    /// Private unlocked writer; all public mutations MUST go through `commit_atomic_cas*`.
    fn save_to_path_with_blake3(&self, path: &Path, no_replace: bool) -> Result<String, CallError> {
        let (store_json, root_dir) = Self::resolve_store_paths(path);
        for rec in &self.records {
            Self::verify_record_integrity(rec)?;
        }
        self.verify_recursive_dependencies()?;
        if !root_dir.as_os_str().is_empty() {
            std::fs::create_dir_all(&root_dir).map_err(|e| {
                CallError::new(
                    "E_SW_STORE_IO",
                    format!("failed creating StoreWorld store dir {}: {e}", root_dir.display()),
                )
            })?;
        }
        let file = StoreWorldCalleeStoreFile {
            schema: STORE_WORLD_CALLEE_STORE_SCHEMA.to_string(),
            callees: self.records.clone(),
        };
        let json = serde_json::to_string_pretty(&file)
            .map_err(|e| CallError::new("E_SW_STORE_IO", e.to_string()))?;
        let payload = format!("{json}\n");
        let index_blake3 = blake3::hash(payload.as_bytes()).to_hex().to_string();
        let pid = std::process::id();
        let (tmp_path, mut tmp_file) = {
            let mut created = None;
            for attempt in 0..64u32 {
                let seq = SW_STORE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
                let cand = root_dir.join(format!(
                    ".{STORE_WORLD_CALLEE_STORE_FILENAME}.tmp.{pid}.{seq}.{attempt}"
                ));
                match OpenOptions::new().write(true).create_new(true).open(&cand) {
                    Ok(f) => {
                        created = Some((cand, f));
                        break;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(CallError::new(
                            "E_SW_STORE_IO",
                            format!("failed creating exclusive StoreWorld store tmp {}: {e}", cand.display()),
                        ));
                    }
                }
            }
            created.ok_or_else(|| {
                CallError::new(
                    "E_SW_STORE_IO",
                    "exhausted retries creating unique exclusive StoreWorld store tmp file",
                )
            })?
        };
        if let Err(e) = tmp_file.write_all(payload.as_bytes()).and_then(|()| tmp_file.sync_all()) {
            drop(tmp_file);
            let _ = std::fs::remove_file(&tmp_path).is_err();
            return Err(CallError::new(
                "E_SW_STORE_IO",
                format!("failed writing StoreWorld store tmp {}: {e}", tmp_path.display()),
            ));
        }
        drop(tmp_file);
        if no_replace {
            match std::fs::hard_link(&tmp_path, &store_json) {
                Ok(()) => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                    return Err(CallError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "no-replace Absent first publish refused to overwrite existing StoreWorld store {}",
                            store_json.display()
                        ),
                    ));
                }
                Err(e) => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                    return Err(CallError::new(
                        "E_SW_STORE_IO",
                        format!(
                            "failed no-replace hard-linking StoreWorld store {}: {e}",
                            store_json.display()
                        ),
                    ));
                }
            }
        } else {
            std::fs::rename(&tmp_path, &store_json).map_err(|e| {
                let _ = std::fs::remove_file(&tmp_path).is_err();
                CallError::new(
                    "E_SW_STORE_IO",
                    format!("failed publishing StoreWorld store {}: {e}", store_json.display()),
                )
            })?;
        }
        Ok(index_blake3)
    }

    pub fn all(&self) -> &[StoreWorldCalleeRecord] {
        &self.records
    }

    /// Exact lookup by `(ssa_blake3, raw_text_blake3)` so multiple contracts for identical bytes
    /// are always unambiguously distinguished.
    pub fn find_by_ssa_and_raw_hash(
        &self,
        ssa_blake3: &str,
        raw_text_blake3: &str,
    ) -> Option<&StoreWorldCalleeRecord> {
        self.records
            .iter()
            .find(|r| r.ssa_blake3 == ssa_blake3 && r.raw_text_blake3 == raw_text_blake3)
    }

    pub fn find_by_raw_hash(&self, raw_text_blake3: &str) -> Option<&StoreWorldCalleeRecord> {
        let mut iter = self
            .records
            .iter()
            .filter(|r| r.raw_text_blake3 == raw_text_blake3);
        let first = iter.next()?;
        if iter.next().is_some() {
            // Ambiguous: multiple contracts share raw_text_blake3; caller must use find_by_ssa_and_raw_hash.
            return None;
        }
        Some(first)
    }

    pub fn find_by_name(&self, canonical_name: &str) -> Option<&StoreWorldCalleeRecord> {
        self.records
            .iter()
            .find(|r| r.canonical_name == canonical_name)
    }

    /// Resolve a certified mutable `StoreWorld` callee strictly by BLAKE3 hash (8..=64 hex chars,
    /// matching `ssa_blake3`, `raw_text_blake3`, or `text_blake3`) and verify arity & integrity.
    pub fn resolve_by_hash(
        &self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<&StoreWorldCalleeRecord, CallError> {
        let q = hash_selector.trim().to_ascii_lowercase();
        if q.len() < 8 || q.len() > 64 || !q.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(CallError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "invalid StoreWorld callee BLAKE3 selector `{hash_selector}` (expected 8..=64 hex chars)"
                ),
            ));
        }
        let matches: Vec<&StoreWorldCalleeRecord> = self
            .records
            .iter()
            .filter(|rec| {
                rec.ssa_blake3.as_str().starts_with(&q)
                    || rec.raw_text_blake3.as_str().starts_with(&q)
                    || rec.text_blake3.as_str().starts_with(&q)
            })
            .collect();
        let rec = match matches.len() {
            0 => {
                return Err(CallError::new(
                    "E_SW_CALLEE_UNKNOWN_HASH",
                    format!("no certified StoreWorld callee in store matches BLAKE3 `{hash_selector}`"),
                ));
            }
            1 => matches[0],
            n => {
                return Err(CallError::new(
                    "E_SW_CALLEE_AMBIGUOUS_HASH",
                    format!(
                        "ambiguous StoreWorld callee BLAKE3 prefix `{hash_selector}` matched {n} records (disambiguate with ssa_blake3)"
                    ),
                ));
            }
        };
        Self::verify_record_integrity(rec)?;
        if rec.arity != arity {
            return Err(CallError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!(
                    "call_sw to `{}` passes {} args, certified StoreWorld contract expects {}",
                    rec.canonical_name, arity, rec.arity
                ),
            ));
        }
        Ok(rec)
    }
}

/// Zero-sized private proof witness that `StoreWorldSsaProgram` passed definite-assignment,
/// nesting-depth (`<= MAX_SW_NESTING_DEPTH`), slot-bounds, and canonical `ssa_blake3` checks.
///
/// Because every field on `StoreWorldSsaProgram` is private and `Deserialize` goes strictly
/// through `TryFrom<RawStoreWorldSsaProgram>`, NO external code or untrusted JSON can construct
/// or mutate an unchecked `StoreWorldSsaProgram`!
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct CheckedDefInit(());

/// Untrusted deserialization wire format for `StoreWorldSsaProgram`.
/// Converting to `StoreWorldSsaProgram` via `TryFrom` runs full definite-assignment, nesting-depth,
/// slot-bounds, builtin-registry canonicalization, call-site resolution, and canonical `ssa_blake3`
/// validation before minting `CheckedDefInit`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawStoreWorldSsaProgram {
    fn_name: String,
    #[serde(default = "default_sw_arity")]
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    body: StoreWorldStmt,
    ret_slot: usize,
    entry_pre: StoreWorldEntryPre,
    callees: Vec<ResolvedCallee>,
    #[serde(default = "crate::serde_default_vec")]
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    #[serde(default = "crate::serde_default_vec")]
    sw_imports: Vec<ResolvedSwImport>,
    ssa_blake3: Blake3Hex,
}

/// Resolve and authenticate a `ResolvedCallee` strictly by its `Blake3Hex` hash against the
/// compiled-in `CalleeRegistry::with_builtin_proved_kernels()` table (R9 P1 #1).
///
/// NEVER trusts deserialized `canonical_name`, `origin.kind`, `isa_required`, `arity`,
/// `static_stack_bytes`, `lean_contract_ident`, or `text_bytes`! Any mismatch fails closed with
/// `E_SW_BUILTIN_METADATA_MISMATCH`.
pub fn resolve_and_validate_builtin_callee(
    callee: &ResolvedCallee,
) -> Result<(BuiltinCalleeKind, CalleeRecord), CallError> {
    let raw_hex = Blake3Hex::parse(&callee.raw_text_blake3).map_err(|_| {
        CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "builtin callee `{}` has non-canonical raw_text_blake3 `{}`",
                callee.canonical_name, callee.raw_text_blake3
            ),
        )
    })?;
    let ssa_hex = Blake3Hex::parse(&callee.ssa_blake3).map_err(|_| {
        CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "builtin callee `{}` has non-canonical ssa_blake3 `{}`",
                callee.canonical_name, callee.ssa_blake3
            ),
        )
    })?;
    let text_hex = Blake3Hex::parse(&callee.text_blake3).map_err(|_| {
        CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "builtin callee `{}` has non-canonical text_blake3 `{}`",
                callee.canonical_name, callee.text_blake3
            ),
        )
    })?;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let Some(canon) = reg
        .all()
        .iter()
        .find(|r| r.raw_text_blake3 == raw_hex.as_str())
    else {
        return Err(CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "builtin callee `{}` (raw_text_blake3={}) is not a compiled-in proved builtin kernel",
                callee.canonical_name, raw_hex
            ),
        ));
    };
    let CalleeOrigin::Builtin { kind } = canon.origin else {
        return Err(CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "compiled-in registry entry `{}` is not a Builtin origin",
                canon.canonical_name
            ),
        ));
    };

    if callee.origin != canon.origin
        || callee.canonical_name != canon.canonical_name
        || callee.isa_required != canon.isa_required
        || callee.arity != canon.arity
        || callee.static_stack_bytes != canon.static_stack_bytes
        || callee.depth != canon.depth
        || callee.lean_contract_ident != canon.lean_contract_ident
        || callee.text_bytes != canon.text_bytes
        || ssa_hex.as_str() != canon.ssa_blake3
        || text_hex.as_str() != canon.text_blake3
        || callee.contract_blake3.is_some()
        || callee.contract_max_stack_bytes.is_some()
    {
        return Err(CallError::new(
            "E_SW_BUILTIN_METADATA_MISMATCH",
            format!(
                "deserialized builtin callee `{}` (raw={raw_hex}) disagrees with compiled-in canonical entry `{}` (kind={kind:?}, isa={})",
                callee.canonical_name,
                canon.canonical_name,
                canon.isa_required.as_str()
            ),
        ));
    }

    Ok((kind, canon.clone()))
}

struct SwDefInitCtx<'a> {
    num_slots: usize,
    callees: &'a [ResolvedCallee],
    sw_callees: &'a [ResolvedStoreWorldCallee],
    sw_imports: &'a [ResolvedSwImport],
}

fn validate_sw_stmt_def_init_and_depth(
    stmt: &StoreWorldStmt,
    ctx: &SwDefInitCtx<'_>,
    defined: &mut BTreeSet<usize>,
    nesting_depth: usize,
    loop_depth: usize,
) -> Result<(), CallError> {
    let SwDefInitCtx {
        num_slots,
        callees,
        sw_callees,
        sw_imports,
    } = *ctx;
    let check_read = |slot: usize, defined: &BTreeSet<usize>| -> Result<(), CallError> {
        if slot >= num_slots {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("slot {slot} out of bounds for num_slots={num_slots}"),
            ));
        }
        if !defined.contains(&slot) {
            return Err(CallError::new(
                "E_SW_UNINIT_VAR",
                format!("read of unassigned slot {slot} in StoreWorld AST"),
            ));
        }
        Ok(())
    };
    let check_write = |slot: usize, defined: &mut BTreeSet<usize>| -> Result<(), CallError> {
        if slot >= num_slots {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("dst slot {slot} out of bounds for num_slots={num_slots}"),
            ));
        }
        defined.insert(slot);
        Ok(())
    };
    match stmt {
        StoreWorldStmt::Nop => Ok(()),
        StoreWorldStmt::SetConst { dst, imm: _ } => check_write(*dst, defined),
        StoreWorldStmt::Copy { dst, src } => {
            check_read(*src, defined)?;
            check_write(*dst, defined)
        }
        StoreWorldStmt::BinOp { op: _, dst, lhs, rhs } => {
            check_read(*lhs, defined)?;
            check_read(*rhs, defined)?;
            check_write(*dst, defined)
        }
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst,
            base,
            idx,
        } => {
            check_read(*base, defined)?;
            check_read(*idx, defined)?;
            check_write(*dst, defined)
        }
        StoreWorldStmt::Store {
            rc: _,
            width: _,
            base,
            idx,
            val,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base,
            idx,
            val,
        } => {
            check_read(*base, defined)?;
            check_read(*idx, defined)?;
            check_read(*val, defined)
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let resolved = callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    CallError::new(
                        "E_SW_PARSE",
                        format!("Call callee_idx {callee_idx} does not match any resolved builtin callee"),
                    )
                })?;
            if args.len() != resolved.arity {
                return Err(CallError::new(
                    "E_SW_CALLEE_ARITY_MISMATCH",
                    format!(
                        "Call to `{}` passes {} args, expected {}",
                        resolved.canonical_name,
                        args.len(),
                        resolved.arity
                    ),
                ));
            }
            if callee_hash.as_str() != resolved.raw_text_blake3 {
                return Err(CallError::new(
                    "E_SW_CALLEE_HASH_MISMATCH",
                    format!(
                        "Call callee_hash `{callee_hash}` disagrees with resolved builtin `{}` raw_text_blake3 `{}`",
                        resolved.canonical_name, resolved.raw_text_blake3
                    ),
                ));
            }
            for &a in args {
                check_read(a, defined)?;
            }
            check_write(*dst, defined)
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            if let Some(resolved) = sw_callees.iter().find(|c| c.callee_idx == *callee_idx) {
                if args.len() != resolved.arity {
                    return Err(CallError::new(
                        "E_SW_CALLEE_ARITY_MISMATCH",
                        format!(
                            "CallSW to `{}` passes {} args, expected {}",
                            resolved.canonical_name,
                            args.len(),
                            resolved.arity
                        ),
                    ));
                }
                if callee_hash != &resolved.raw_text_blake3 {
                    return Err(CallError::new(
                        "E_SW_CALLEE_HASH_MISMATCH",
                        format!(
                            "CallSW callee_hash `{callee_hash}` disagrees with resolved StoreWorld callee `{}` raw_text_blake3 `{}`",
                            resolved.canonical_name, resolved.raw_text_blake3
                        ),
                    ));
                }
            } else if let Some(resolved) = sw_imports.iter().find(|c| c.callee_idx == *callee_idx) {
                if args.len() != resolved.arity {
                    return Err(CallError::new(
                        "E_SW_CALLEE_ARITY_MISMATCH",
                        format!(
                            "CallSW to `{}` passes {} args, expected {}",
                            resolved.diagnostic_label,
                            args.len(),
                            resolved.arity
                        ),
                    ));
                }
                if callee_hash != &resolved.import_id_hex {
                    return Err(CallError::new(
                        "E_OS_INVALID_IMPORT_SELECTOR",
                        format!(
                            "CallSW callee_hash `{callee_hash}` disagrees with resolved SwImportId `{}` for `{}`",
                            resolved.import_id_hex, resolved.diagnostic_label
                        ),
                    ));
                }
            } else {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!(
                        "CallSW callee_idx {callee_idx} does not match any resolved StoreWorld callee or SwImportId"
                    ),
                ));
            }
            for &a in args {
                check_read(a, defined)?;
            }
            check_write(*dst, defined)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if nesting_depth >= MAX_SW_NESTING_DEPTH {
                return Err(CallError::new(
                    "E_SW_NESTING_TOO_DEEP",
                    format!(
                        "control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                    ),
                ));
            }
            check_read(*cond, defined)?;
            let mut then_def = defined.clone();
            validate_sw_stmt_def_init_and_depth(
                then_body,
                ctx,
                &mut then_def,
                nesting_depth.saturating_add(1),
                loop_depth,
            )?;
            let mut else_def = defined.clone();
            validate_sw_stmt_def_init_and_depth(
                else_body,
                ctx,
                &mut else_def,
                nesting_depth.saturating_add(1),
                loop_depth,
            )?;
            *defined = then_def.intersection(&else_def).copied().collect();
            Ok(())
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if nesting_depth >= MAX_SW_NESTING_DEPTH {
                return Err(CallError::new(
                    "E_SW_NESTING_TOO_DEEP",
                    format!(
                        "control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                    ),
                ));
            }
            check_read(*count_slot, defined)?;
            if iter_slot == count_slot {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    "forLoop iter_slot must differ from count_slot",
                ));
            }
            let pre_def = defined.clone();
            let mut body_def = defined.clone();
            check_write(*iter_slot, &mut body_def)?;
            validate_sw_stmt_def_init_and_depth(
                body,
                ctx,
                &mut body_def,
                nesting_depth.saturating_add(1),
                loop_depth.saturating_add(1),
            )?;
            *defined = pre_def;
            Ok(())
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if loop_depth == 0 {
                return Err(CallError::new(
                    "E_SW_BREAK_OUTSIDE_LOOP",
                    "break_if is only permitted inside a `for` loop",
                ));
            }
            check_read(*cond_slot, defined)
        }
        StoreWorldStmt::Pair(a, b) => {
            validate_sw_stmt_def_init_and_depth(a, ctx, defined, nesting_depth, loop_depth)?;
            validate_sw_stmt_def_init_and_depth(b, ctx, defined, nesting_depth, loop_depth)
        }
    }
}

impl TryFrom<RawStoreWorldSsaProgram> for StoreWorldSsaProgram {
    type Error = CallError;

    fn try_from(raw: RawStoreWorldSsaProgram) -> Result<Self, Self::Error> {
        let RawStoreWorldSsaProgram {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre,
            callees: raw_callees,
            sw_callees,
            sw_imports,
            ssa_blake3,
        } = raw;
        if !sw_callees.is_empty() && !sw_imports.is_empty() {
            return Err(CallError::new(
                "E_SW_MIXED_IMPORT_VERSIONS",
                "StoreWorldSsaProgram cannot mix legacy v1 sw_callees and v2 sw_imports",
            ));
        }
        if arity == 0 || arity > 6 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("StoreWorldSsaProgram arity {arity} outside 1..=6"),
            ));
        }
        let min_slots = arity.max(4);
        if !(min_slots..=MAX_SW_SLOTS).contains(&num_slots) || ret_slot >= num_slots {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("invalid slot layout num_slots={num_slots}, ret_slot={ret_slot}"),
            ));
        }
        let min_frame_bytes = num_slots.checked_mul(8).ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("num_slots={num_slots} overflows byte frame calculation"),
            )
        })?;
        if !frame_bytes.is_multiple_of(16)
            || frame_bytes < min_frame_bytes
            || frame_bytes > MAX_SW_FRAME_BYTES
        {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("invalid frame_bytes={frame_bytes} for num_slots={num_slots}"),
            ));
        }
        for t in &entry_pre.writable_tables {
            let _ = t.stride_shift()?;
        }

        // R9 P1 #1: Never trust deserialized builtin metadata (`canonical_name`, `origin.kind`,
        // `isa_required`, etc.); authenticate every builtin strictly by BLAKE3 against the
        // compiled-in `CalleeRegistry::with_builtin_proved_kernels()` and reconstruct from it.
        let mut callees = Vec::with_capacity(raw_callees.len());
        let mut seen_indices: BTreeSet<usize> = BTreeSet::new();
        for c in &raw_callees {
            let (_kind, canon_rec) = resolve_and_validate_builtin_callee(c)?;
            if !seen_indices.insert(c.callee_idx) {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("duplicate callee_idx {} in StoreWorldSsaProgram", c.callee_idx),
                ));
            }
            callees.push(resolved_callee_from_record(c.callee_idx, &canon_rec));
        }

        for c in &sw_callees {
            if !seen_indices.insert(c.callee_idx) {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("duplicate callee_idx {} in StoreWorldSsaProgram", c.callee_idx),
                ));
            }
            if c.depth == 0 || c.depth >= MAX_SW_CALL_DEPTH {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("StoreWorld callee `{}` depth {} out of bounds", c.canonical_name, c.depth),
                ));
            }
            if c.static_stack_bytes > MAX_SW_STATIC_STACK_BYTES {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!(
                        "StoreWorld callee `{}` static_stack_bytes {} exceeds cap",
                        c.canonical_name, c.static_stack_bytes
                    ),
                ));
            }
        }
        for imp in &sw_imports {
            if !seen_indices.insert(imp.callee_idx) {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("duplicate callee_idx {} in StoreWorldSsaProgram", imp.callee_idx),
                ));
            }
            if imp.arity == 0 || imp.arity > 4 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!(
                        "StoreWorld import `{}` arity {} outside 1..=4",
                        imp.diagnostic_label, imp.arity
                    ),
                ));
            }
            if imp.depth == 0 || imp.depth >= MAX_SW_CALL_DEPTH {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!(
                        "StoreWorld import `{}` depth {} out of bounds",
                        imp.diagnostic_label, imp.depth
                    ),
                ));
            }
            if imp.static_stack_bytes > MAX_SW_STATIC_STACK_BYTES {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!(
                        "StoreWorld import `{}` static_stack_bytes {} exceeds cap",
                        imp.diagnostic_label, imp.static_stack_bytes
                    ),
                ));
            }
            for t in &imp.entry_pre.writable_tables {
                let _ = t.stride_shift()?;
            }
        }
        let total_callees = ((callees.len()).saturating_add(sw_callees.len())).saturating_add(sw_imports.len());
        if seen_indices.len() != total_callees
            || seen_indices.iter().enumerate().any(|(i, &idx)| i != idx)
        {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!(
                    "StoreWorldSsaProgram callee_idx values must be contiguous 0..{total_callees}"
                ),
            ));
        }

        let callee_call_stack =
            body.max_callee_call_stack_with_imports(&callees, &sw_callees, &sw_imports);
        let static_stack = frame_bytes
            .checked_add(8)
            .and_then(|v| v.checked_add(callee_call_stack))
            .ok_or_else(|| {
                CallError::new("E_SW_PARSE", "StoreWorld static_stack_bound_bytes overflow")
            })?;
        if static_stack > MAX_SW_STATIC_STACK_BYTES {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("StoreWorld static_stack_bound_bytes ({static_stack}) exceeds cap {MAX_SW_STATIC_STACK_BYTES}"),
            ));
        }
        let mut defined: BTreeSet<usize> = (0..arity).collect();
        validate_sw_stmt_def_init_and_depth(
            &body,
            &SwDefInitCtx {
                num_slots,
                callees: &callees,
                sw_callees: &sw_callees,
                sw_imports: &sw_imports,
            },
            &mut defined,
            0,
            0,
        )?;
        if !defined.contains(&ret_slot) {
            return Err(CallError::new(
                "E_SW_UNINIT_VAR",
                format!("return slot {ret_slot} is not definitely assigned"),
            ));
        }
        let recomputed = try_compute_store_world_ssa_blake3_with_imports(StoreWorldHashInputs {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &entry_pre,
            callees: &callees,
            sw_callees: &sw_callees,
            sw_imports: &sw_imports,
        })?;
        if recomputed != ssa_blake3.as_str() {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!(
                    "deserialized StoreWorldSsaProgram ssa_blake3 ({ssa_blake3}) != recomputed ({recomputed})"
                ),
            ));
        }
        Ok(Self {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre,
            #[cfg(feature = "experimental-vcgen-annotations")]
            postconditions: Vec::new(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            loop_invariants: Vec::new(),
            callees,
            sw_callees,
            sw_imports,
            ssa_blake3,
            def_init_checked: CheckedDefInit(()),
        })
    }
}

/// Complete, immutable, consumer-parsed & definite-assignment-checked `StoreWorld` SSA program.
///
/// All fields are private and exposed via read-only getters so external code can NEVER mutate
/// the AST, preconditions, or hash after `CheckedDefInit` is established.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "RawStoreWorldSsaProgram")]
pub struct StoreWorldSsaProgram {
    fn_name: String,
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    body: StoreWorldStmt,
    ret_slot: usize,
    entry_pre: StoreWorldEntryPre,
    #[cfg(feature = "experimental-vcgen-annotations")]
    #[serde(skip)]
    postconditions: Vec<PostAnnotation>,
    #[cfg(feature = "experimental-vcgen-annotations")]
    #[serde(skip)]
    loop_invariants: Vec<LoopInvariant>,
    callees: Vec<ResolvedCallee>,
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    sw_imports: Vec<ResolvedSwImport>,
    ssa_blake3: Blake3Hex,
    #[serde(skip)]
    def_init_checked: CheckedDefInit,
}

impl StoreWorldSsaProgram {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn arity(&self) -> usize {
        self.arity
    }

    pub fn num_slots(&self) -> usize {
        self.num_slots
    }

    pub fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }

    pub fn body(&self) -> &StoreWorldStmt {
        &self.body
    }

    pub fn ret_slot(&self) -> usize {
        self.ret_slot
    }

    pub fn entry_pre(&self) -> &StoreWorldEntryPre {
        &self.entry_pre
    }

    #[cfg(feature = "experimental-vcgen-annotations")]
    pub fn postconditions(&self) -> &[PostAnnotation] {
        &self.postconditions
    }

    #[cfg(feature = "experimental-vcgen-annotations")]
    pub fn loop_invariants(&self) -> &[LoopInvariant] {
        &self.loop_invariants
    }

    pub fn callees(&self) -> &[ResolvedCallee] {
        &self.callees
    }

    pub fn sw_callees(&self) -> &[ResolvedStoreWorldCallee] {
        &self.sw_callees
    }

    pub fn sw_imports(&self) -> &[ResolvedSwImport] {
        &self.sw_imports
    }

    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }

    /// Exact statically computed stack bound (bytes), mirroring `X86_64StoreWorldSem.swStaticStackBound`.
    pub fn static_stack_bound_bytes(&self) -> usize {
        self.frame_bytes
            .saturating_add(8)
            .saturating_add(self.body.max_callee_call_stack_with_imports(
                &self.callees,
                &self.sw_callees,
                &self.sw_imports,
            ))
    }

    /// Compositional depth (`1` for leaf StoreWorld calling only built-ins/none; `1 + max(callee.depth)`).
    pub fn depth(&self) -> usize {
        let v1_max = self.sw_callees.iter().map(|c| c.depth).max().unwrap_or(0);
        let v2_max = self.sw_imports.iter().map(|c| c.depth).max().unwrap_or(0);
        v1_max.max(v2_max).saturating_add(1)
    }

    /// Transitive hardware ISA requirement derived across all built-in and StoreWorld callees.
    pub fn derived_isa_required(&self) -> IsaRequirement {
        let builtin_max = self
            .callees
            .iter()
            .map(|c| c.isa_required)
            .max()
            .unwrap_or(IsaRequirement::BaselineX86_64);
        let sw_max = self
            .sw_callees
            .iter()
            .map(|c| c.isa_required)
            .max()
            .unwrap_or(IsaRequirement::BaselineX86_64);
        let imp_max = self
            .sw_imports
            .iter()
            .map(|c| c.isa_required)
            .max()
            .unwrap_or(IsaRequirement::BaselineX86_64);
        builtin_max.max(sw_max).max(imp_max)
    }

    /// Return all callees (both built-in and certified `StoreWorld`) ordered strictly by `callee_idx`.
    pub fn unified_link_callees(&self) -> Vec<UnifiedStoreWorldCallee<'_>> {
        let mut all = Vec::with_capacity((self.callees.len()).saturating_add(self.sw_callees.len()));
        for c in &self.callees {
            all.push(UnifiedStoreWorldCallee::Builtin(c));
        }
        for c in &self.sw_callees {
            all.push(UnifiedStoreWorldCallee::StoreWorld(c));
        }
        all.sort_by_key(UnifiedStoreWorldCallee::callee_idx);
        all
    }
}

// ============================================================================
// Alpha-Normalized BLAKE3 Identity (`noble-pcc-store-world-ssa/v1`)
// ============================================================================

fn push_checked_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), CallError> {
    let narrow = u32::try_from(val).map_err(|_| {
        CallError::new(
            "E_SW_PARSE",
            format!("StoreWorld canonical encoding {label}={val} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn encode_sw_stmt_canonical(stmt: &StoreWorldStmt, out: &mut Vec<u8>) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            push_checked_u32(*dst, "dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*src, "src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*lhs, "lhs", out)?;
            push_checked_u32(*rhs, "rhs", out)?;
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
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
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
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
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
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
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
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(8);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32(a, "arg", out)?;
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(12);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32(a, "arg", out)?;
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(9);
            push_checked_u32(*cond, "cond", out)?;
            encode_sw_stmt_canonical(then_body, out)?;
            encode_sw_stmt_canonical(else_body, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(10);
            push_checked_u32(*count_slot, "count_slot", out)?;
            push_checked_u32(*iter_slot, "iter_slot", out)?;
            encode_sw_stmt_canonical(body, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(13);
            push_checked_u32(*cond_slot, "cond_slot", out)?;
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_sw_stmt_canonical(a, out)?;
            encode_sw_stmt_canonical(b, out)?;
        }
    }
    Ok(())
}

pub struct StoreWorldHashInputs<'a> {
    pub arity: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub ret_slot: usize,
    pub body: &'a StoreWorldStmt,
    pub entry_pre: &'a StoreWorldEntryPre,
    pub callees: &'a [ResolvedCallee],
    pub sw_callees: &'a [ResolvedStoreWorldCallee],
    pub sw_imports: &'a [ResolvedSwImport],
}

fn encode_entry_pre_canonical(
    entry_pre: &StoreWorldEntryPre,
    buf: &mut Vec<u8>,
) -> Result<(), CallError> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = entry_pre;
    buf.push(u8::from(*has_world_token));
    push_checked_u32(readable_const.len(), "readable_const.len", buf)?;
    for &(a, n) in readable_const {
        push_checked_u32(a, "readable_const.arg", buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32(writable_const.len(), "writable_const.len", buf)?;
    for &(a, n) in writable_const {
        push_checked_u32(a, "writable_const.arg", buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32(readable_slices.len(), "readable_slices.len", buf)?;
    for &(p, l, m) in readable_slices {
        push_checked_u32(p, "readable_slices.ptr", buf)?;
        push_checked_u32(l, "readable_slices.len_arg", buf)?;
        buf.extend_from_slice(&m.to_le_bytes());
    }
    push_checked_u32(writable_tables.len(), "writable_tables.len", buf)?;
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        push_checked_u32(*ptr_arg, "writable_tables.ptr_arg", buf)?;
        push_checked_u32(*cap_arg, "writable_tables.cap_arg", buf)?;
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    push_checked_u32(arg_bounds.len(), "arg_bounds.len", buf)?;
    for &(a, lo, hi) in arg_bounds {
        push_checked_u32(a, "arg_bounds.arg", buf)?;
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
    Ok(())
}

fn try_compute_store_world_ssa_blake3_with_imports(
    inputs: StoreWorldHashInputs<'_>,
) -> Result<String, CallError> {
    let StoreWorldHashInputs {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
    } = inputs;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32(arity, "arity", &mut buf)?;
    push_checked_u32(num_slots, "num_slots", &mut buf)?;
    push_checked_u32(frame_bytes, "frame_bytes", &mut buf)?;
    push_checked_u32(ret_slot, "ret_slot", &mut buf)?;

    encode_entry_pre_canonical(entry_pre, &mut buf)?;

    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for c in callees {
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

    if !sw_callees.is_empty() {
        buf.push(0xFE);
        push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
        for c in sw_callees {
            push_checked_u32(c.callee_idx, "sw_callees.callee_idx", &mut buf)?;
            buf.extend_from_slice(c.ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(c.raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }

    if !sw_imports.is_empty() {
        buf.push(0xFD);
        push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
        for imp in sw_imports {
            push_checked_u32(imp.callee_idx, "sw_imports.callee_idx", &mut buf)?;
            push_checked_u32(imp.arity, "sw_imports.arity", &mut buf)?;
            buf.extend_from_slice(imp.import_id_hex.as_bytes());
            buf.push(0);
        }
    }

    encode_sw_stmt_canonical(body, &mut buf)?;
    Ok(blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}

fn encode_sw_stmt_portable(
    stmt: &StoreWorldStmt,
    callees: &[ResolvedCallee],
    sw_callees: &[ResolvedStoreWorldCallee],
    sw_imports: &[ResolvedSwImport],
    out: &mut Vec<u8>,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            push_checked_u32(*dst, "dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*src, "src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*lhs, "lhs", out)?;
            push_checked_u32(*rhs, "rhs", out)?;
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
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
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
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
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
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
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
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash: _,
            args,
        } => {
            let resolved = callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    CallError::new(
                        "E_SW_PARSE",
                        format!("portable encoding: unknown builtin callee_idx {callee_idx}"),
                    )
                })?;
            let builtin_kind_tag = match resolved.origin {
                CalleeOrigin::Builtin { kind } => kind.canonical_tag(),
                _ => {
                    return Err(CallError::new(
                        "E_SW_BUILTIN_METADATA_MISMATCH",
                        format!(
                            "portable encoding: non-builtin callee `{}`",
                            resolved.canonical_name
                        ),
                    ));
                }
            };
            out.push(8);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*callee_idx, "callee_idx", out)?;
            out.push(builtin_kind_tag);
            out.extend_from_slice(resolved.ssa_blake3.as_bytes());
            out.push(0);
            push_checked_u32(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32(a, "arg", out)?;
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash: _,
            args,
        } => {
            out.push(12);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*callee_idx, "callee_idx", out)?;
            if let Some(imp) = sw_imports.iter().find(|c| c.callee_idx == *callee_idx) {
                out.push(0x02);
                out.extend_from_slice(imp.import_id_hex.as_bytes());
                out.push(0);
            } else if let Some(c) = sw_callees.iter().find(|c| c.callee_idx == *callee_idx) {
                out.push(0x01);
                out.extend_from_slice(c.ssa_blake3.as_bytes());
                out.push(0);
            } else {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("portable encoding: unknown CallSW callee_idx {callee_idx}"),
                ));
            }
            push_checked_u32(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32(a, "arg", out)?;
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(9);
            push_checked_u32(*cond, "cond", out)?;
            encode_sw_stmt_portable(then_body, callees, sw_callees, sw_imports, out)?;
            encode_sw_stmt_portable(else_body, callees, sw_callees, sw_imports, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(10);
            push_checked_u32(*count_slot, "count_slot", out)?;
            push_checked_u32(*iter_slot, "iter_slot", out)?;
            encode_sw_stmt_portable(body, callees, sw_callees, sw_imports, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(13);
            push_checked_u32(*cond_slot, "cond_slot", out)?;
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_sw_stmt_portable(a, callees, sw_callees, sw_imports, out)?;
            encode_sw_stmt_portable(b, callees, sw_callees, sw_imports, out)?;
        }
    }
    Ok(())
}

/// Compute the target-byte-independent, alpha-normalized canonical BLAKE3 digest
/// (`noble-sw-portable-prog/v2`) of a parsed [`StoreWorldSsaProgram`].
///
/// Commits strictly to `(arity, num_slots, ret_slot, entry_pre, portable callees/imports, body)`
/// and excludes alpha-renamable names, target frame layout padding, and raw machine-code hashes.
pub fn compute_portable_store_world_prog_blake3(
    prog: &StoreWorldSsaProgram,
) -> Result<[u8; 32], CallError> {
    let StoreWorldSsaProgram {
        fn_name: _,
        arity,
        num_slots,
        frame_bytes: _,
        body,
        ret_slot,
        entry_pre,
        #[cfg(feature = "experimental-vcgen-annotations")]
        postconditions: _,
        #[cfg(feature = "experimental-vcgen-annotations")]
        loop_invariants: _,
        callees,
        sw_callees,
        sw_imports,
        ssa_blake3: _,
        def_init_checked: _,
    } = prog;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32(*arity, "arity", &mut buf)?;
    push_checked_u32(*num_slots, "num_slots", &mut buf)?;
    push_checked_u32(*ret_slot, "ret_slot", &mut buf)?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;

    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for c in callees {
        let builtin_kind_tag = match c.origin {
            CalleeOrigin::Builtin { kind } => kind.canonical_tag(),
            _ => {
                return Err(CallError::new(
                    "E_SW_BUILTIN_METADATA_MISMATCH",
                    format!("non-builtin callee `{}` in portable hash", c.canonical_name),
                ));
            }
        };
        push_checked_u32(c.callee_idx, "callees.callee_idx", &mut buf)?;
        buf.push(builtin_kind_tag);
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
    }

    push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
    for imp in sw_imports {
        let ResolvedSwImport {
            callee_idx,
            diagnostic_label: _,
            import_id_hex,
            depth,
            arity: imp_arity,
            static_stack_bytes: _,
            isa_required: _,
            entry_pre: imp_pre,
        } = imp;
        push_checked_u32(*callee_idx, "sw_imports.callee_idx", &mut buf)?;
        push_checked_u32(*depth, "sw_imports.depth", &mut buf)?;
        push_checked_u32(*imp_arity, "sw_imports.arity", &mut buf)?;
        buf.extend_from_slice(import_id_hex.as_bytes());
        buf.push(0);
        encode_entry_pre_canonical(imp_pre, &mut buf)?;
    }

    push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
    for c in sw_callees {
        push_checked_u32(c.callee_idx, "sw_callees.callee_idx", &mut buf)?;
        push_checked_u32(c.depth, "sw_callees.depth", &mut buf)?;
        push_checked_u32(c.arity, "sw_callees.arity", &mut buf)?;
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        encode_entry_pre_canonical(&c.entry_pre, &mut buf)?;
    }

    encode_sw_stmt_portable(body, callees, sw_callees, sw_imports, &mut buf)?;
    let mut h = blake3::Hasher::new();
    h.update(SW_PORTABLE_PROG_DOMAIN.as_bytes());
    h.update(b"\0");
    h.update(&buf);
    Ok(*h.finalize().as_bytes())
}

/// Checked canonical alpha-normalized BLAKE3 (`noble-pcc-store-world-ssa/v1`) over
/// `(arity, num_slots, frame_bytes, ret_slot, entry_pre, callees, sw_callees, body)`.
///
/// Includes `arity` (R8 P1 #2) and uses `u32::try_from` for every `usize` encoding (R8 P2) so
/// malformed JSON can NEVER truncate or panic! 100% invariant to var/fn renaming & comments.
pub fn try_compute_store_world_ssa_blake3(
    inputs: StoreWorldHashInputs<'_>,
) -> Result<String, CallError> {
    try_compute_store_world_ssa_blake3_with_imports(inputs)
}

/// Compute canonical alpha-normalized BLAKE3 (`noble-pcc-store-world-ssa/v1`) over slot-indexed
/// AST + `arity` + `entry_pre` + resolved built-in & StoreWorld callee hashes (100% invariant to
/// var/fn renaming & comments).
pub fn compute_store_world_ssa_blake3(
    inputs: StoreWorldHashInputs<'_>,
) -> Result<String, CallError> {
    try_compute_store_world_ssa_blake3(inputs)
}

// ============================================================================
// Deterministic `.nssa` Parser (`parse_store_world_ssa`)
// ============================================================================

fn strip_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn validate_ident(name: &str, line_no: usize) -> Result<String, CallError> {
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

fn validate_var_name(name: &str, line_no: usize) -> Result<String, CallError> {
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

fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, CallError> {
    let s = tok.trim().replace('_', "");
    if s.starts_with('+') {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: leading `+` not permitted in immediate `{tok}`"),
        ));
    }
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        if hex.starts_with('+') || hex.starts_with('-') {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid signed hex immediate `{tok}`"),
            ));
        }
        u64::from_str_radix(hex, 16).map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid hex immediate `{tok}`: {e}"),
            )
        })
    } else if let Some(neg) = s.strip_prefix('-') {
        if neg.starts_with('+') || neg.starts_with('-') {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid negative immediate `{tok}`"),
            ));
        }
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

fn resolved_callee_from_record(callee_idx: usize, rec: &CalleeRecord) -> ResolvedCallee {
    ResolvedCallee {
        callee_idx,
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
    }
}

fn resolved_sw_callee_from_record(
    callee_idx: usize,
    rec: &StoreWorldCalleeRecord,
) -> Result<ResolvedStoreWorldCallee, CallError> {
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth,
        lean_module,
        lean_callee_fn,
        lean_contract_theorem,
        lean_frame_theorem,
        lean_resource_theorem,
        olean_dir: _,
        olean_blake3: _,
        callee_target_offsets: _,
        parsed_prog: _,
    } = &rec.origin
    else {
        return Err(CallError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!(
                "cannot resolve non-CertifiedStoreWorld record `{}` as StoreWorld callee",
                rec.canonical_name
            ),
        ));
    };
    Ok(ResolvedStoreWorldCallee {
        callee_idx,
        canonical_name: rec.canonical_name.clone(),
        depth: *depth,
        arity: rec.arity,
        frame_bytes: rec.frame_bytes,
        static_stack_bytes: rec.static_stack_bytes,
        isa_required: rec.isa_required,
        ssa_blake3: rec.ssa_blake3.clone(),
        raw_text_blake3: rec.raw_text_blake3.clone(),
        text_blake3: rec.text_blake3.clone(),
        text_bytes: rec.text_bytes.clone(),
        entry_pre: rec.entry_pre.clone(),
        lean_module: lean_module.clone(),
        lean_callee_fn: lean_callee_fn.clone(),
        lean_contract_theorem: lean_contract_theorem.clone(),
        lean_frame_theorem: lean_frame_theorem.clone(),
        lean_resource_theorem: lean_resource_theorem.clone(),
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockMode {
    TopLevel,
    IfThen,
    ClosedOnly,
}

#[derive(Debug, PartialEq, Eq)]
enum BlockClose {
    Brace,
    ElseBrace,
    ElseIf { rest: String, line_no: usize },
}

struct SwParser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    sw_store: Option<&'a StoreWorldCalleeStore>,
    exact_imports: Option<&'a crate::os_roles::ExactImportCatalog>,
    entry_pre: StoreWorldEntryPre,
    #[cfg(feature = "experimental-vcgen-annotations")]
    postconditions: Vec<PostAnnotation>,
    #[cfg(feature = "experimental-vcgen-annotations")]
    loop_invariants: Vec<LoopInvariant>,
    #[cfg(feature = "experimental-vcgen-annotations")]
    next_loop_idx: usize,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    callees: Vec<ResolvedCallee>,
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    sw_imports: Vec<ResolvedSwImport>,
    callee_by_hash: BTreeMap<String, usize>,
    sw_callee_by_hash: BTreeMap<(String, String), usize>,
    sw_import_by_id: BTreeMap<[u8; 32], usize>,
}

impl<'a> SwParser<'a> {
    fn new(
        src: &str,
        registry: &'a CalleeRegistry,
        sw_store: Option<&'a StoreWorldCalleeStore>,
        exact_imports: Option<&'a crate::os_roles::ExactImportCatalog>,
    ) -> Self {
        let mut lines = Vec::with_capacity(src.len().saturating_div(16).max(16));
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_comment(raw).trim();
            if !clean.is_empty() {
                lines.push((idx.saturating_add(1), clean.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            sw_store,
            exact_imports,
            entry_pre: StoreWorldEntryPre::default(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            postconditions: Vec::new(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            loop_invariants: Vec::new(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            next_loop_idx: 0,
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4, // slots 0..3 reserved for System V args (rdi, rsi, rdx, rcx)
            callees: Vec::new(),
            sw_callees: Vec::new(),
            sw_imports: Vec::new(),
            callee_by_hash: BTreeMap::new(),
            sw_callee_by_hash: BTreeMap::new(),
            sw_import_by_id: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        ((self.callees.len()).saturating_add(self.sw_callees.len())).saturating_add(self.sw_imports.len())
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name, line_no)?;
        let slot = if let Some(&s) = self.slots.get(&key) {
            s
        } else {
            let s = self.next_slot;
            self.next_slot = self.next_slot.saturating_add(1);
            self.slots.insert(key.clone(), s);
            s
        };
        self.defined.insert(key);
        Ok(slot)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name, line_no)?;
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
            let imm = parse_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn resolve_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        let raw_hex = Blake3Hex::parse(&rec.raw_text_blake3)?;
        if let Some(&idx) = self.callee_by_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, raw_hex));
        }
        let idx = self.next_unified_callee_idx();
        self.callees.push(resolved_callee_from_record(idx, rec));
        self.callee_by_hash.insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, raw_hex))
    }

    fn resolve_sw_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
        line_no: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        if let Some(catalog) = self.exact_imports {
            let entry = catalog
                .resolve_selector(hash_selector)
                .map_err(|e| CallError::new(e.code(), format!("line {line_no}: {e}")))?;
            if entry.contract().arity != arity {
                return Err(CallError::new(
                    "E_SW_CALLEE_ARITY_MISMATCH",
                    format!(
                        "line {line_no}: `call_sw` to `{}` passes {arity} args, portable contract expects {}",
                        entry.diagnostic_label(),
                        entry.contract().arity
                    ),
                ));
            }
            let callee_writes = !entry.contract().entry_pre.writable_const.is_empty()
                || !entry.contract().entry_pre.writable_tables.is_empty();
            if callee_writes {
                let caller_has_writable = !self.entry_pre.writable_const.is_empty()
                    || !self.entry_pre.writable_tables.is_empty();
                if !self.entry_pre.has_world_token || !caller_has_writable {
                    return Err(CallError::new(
                        "E_SW_WRITABLE_EXTENT_ESCAPE",
                        format!(
                            "line {line_no}: `call_sw` to mutating import `{}` requires caller world token and writable extent/table",
                            entry.diagnostic_label()
                        ),
                    ));
                }
            }
            let import_bytes = *entry.import_id().as_bytes();
            let import_hex = entry.import_id().to_blake3_hex();
            if let Some(&idx) = self.sw_import_by_id.get(&import_bytes) {
                return Ok((idx, import_hex));
            }
            let idx = self.next_unified_callee_idx();
            self.sw_imports.push(ResolvedSwImport {
                callee_idx: idx,
                diagnostic_label: entry.diagnostic_label().to_string(),
                import_id_hex: import_hex.clone(),
                depth: entry.depth(),
                arity: entry.contract().arity,
                static_stack_bytes: entry.static_stack_bytes(),
                isa_required: entry.isa_required(),
                entry_pre: entry.contract().entry_pre.clone(),
            });
            self.sw_import_by_id.insert(import_bytes, idx);
            return Ok((idx, import_hex));
        }
        let Some(store) = self.sw_store else {
            return Err(CallError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "line {line_no}: `call_sw` target `#{hash_selector}` requires a certified StoreWorld callee store (--callee-store)"
                ),
            ));
        };
        let rec = store.resolve_by_hash(hash_selector, arity)?;
        // Early fail-closed writable-extent escape guard: if the callee writes memory, the
        // caller MUST hold a live World token and declare at least one writable extent/table.
        let callee_writes = !rec.entry_pre.writable_const.is_empty()
            || !rec.entry_pre.writable_tables.is_empty();
        if callee_writes {
            let caller_has_writable = !self.entry_pre.writable_const.is_empty()
                || !self.entry_pre.writable_tables.is_empty();
            if !self.entry_pre.has_world_token || !caller_has_writable {
                return Err(CallError::new(
                    "E_SW_WRITABLE_EXTENT_ESCAPE",
                    format!(
                        "line {line_no}: `call_sw` to mutating StoreWorld callee `{}` requires caller world token and writable extent/table",
                        rec.canonical_name
                    ),
                ));
            }
        }
        let key = (
            rec.ssa_blake3.as_str().to_string(),
            rec.raw_text_blake3.as_str().to_string(),
        );
        if let Some(&idx) = self.sw_callee_by_hash.get(&key) {
            return Ok((idx, rec.raw_text_blake3.clone()));
        }
        let idx = self.next_unified_callee_idx();
        let resolved = resolved_sw_callee_from_record(idx, rec)?;
        self.sw_callees.push(resolved);
        self.sw_callee_by_hash.insert(key, idx);
        Ok((idx, rec.raw_text_blake3.clone()))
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
            let s = tok.trim().replace('_', "");
            if s.starts_with('-') || s.starts_with('+') {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: @pre arg index `{tok}` must be non-negative"),
                ));
            }
            let raw = parse_u64_imm(&s, line_no)?;
            let v = usize::try_from(raw).map_err(|_| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: @pre arg index {raw} out of range (0..4)"),
                )
            })?;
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
                let n = parse_u64_imm(tokens[2], line_no)?;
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
                let n = parse_u64_imm(tokens[2], line_no)?;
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
                let m = parse_u64_imm(tokens[3], line_no)?;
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
                let elem_stride = parse_u64_imm(tokens[3], line_no)?;
                let max_cap = parse_u64_imm(tokens[4], line_no)?;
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
                let lo = parse_u64_imm(tokens[2], line_no)?;
                let hi = parse_u64_imm(tokens[3], line_no)?;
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
                        ))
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

    fn parse_program(&mut self) -> Result<StoreWorldSsaProgram, CallError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        #[cfg(feature = "experimental-vcgen-annotations")]
        let mut pending_posts: Vec<(usize, String)> = Vec::new();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos = self.pos.saturating_add(1);
                continue;
            } else if line == "@pre" {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: empty `@pre` directive"),
                ));
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            if let Some(rest) = line.strip_prefix("@post ") {
                if pending_posts.len() >= MAX_SPEC_ANNOTATIONS {
                    return Err(CallError::new(
                        "E_SW_SPEC_PARSE",
                        format!("line {line_no}: too many `@post` annotations (cap {MAX_SPEC_ANNOTATIONS})"),
                    ));
                }
                pending_posts.push((line_no, rest.trim().to_string()));
                self.pos = self.pos.saturating_add(1);
                continue;
            } else if line == "@post" {
                return Err(CallError::new(
                    "E_SW_SPEC_PARSE",
                    format!("line {line_no}: empty `@post` directive"),
                ));
            } else if line == "@inv" || line.starts_with("@inv ") {
                return Err(CallError::new(
                    "E_SW_ORPHAN_INV",
                    format!("line {line_no}: `@inv` is only permitted immediately before a `for` loop"),
                ));
            }
            break;
        }
        self.entry_pre = entry_pre.clone();

        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_SW_PARSE", "empty StoreWorld .nssa source"))?;
        self.pos = self.pos.saturating_add(1);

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
        let fn_name = validate_ident(&rest[..open_paren], line_no)?;
        let after_paren = rest[close_paren.saturating_add(1)..].trim();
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

        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        if params_str.is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: function must declare 1..6 parameters"),
            ));
        }
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 6 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: System V ABI supports at most 6 register parameters"),
                ));
            }
            arity = slot_idx.saturating_add(1);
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
            let vname = validate_var_name(name, line_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: duplicate parameter `{vname}`"),
                ));
            }
            self.defined.insert(vname);
        }
        // Preserve slot layout (`next_slot == 4`) for all 1..=4 arg StoreWorld functions while
        // reserving slots `0..arity` cleanly for 5..=6 register-argument scalar kernels.
        self.next_slot = self.next_slot.max(arity);

        #[cfg(feature = "experimental-vcgen-annotations")]
        for (post_line, raw_post) in pending_posts {
            let pred = parse_spec_pred(
                &raw_post,
                post_line,
                SpecScopeMode::Postcondition,
                &self.slots,
                &self.defined,
            )
            .map_err(|e| CallError::new(e.code, e.message))?;
            self.postconditions.push(PostAnnotation { pred });
        }

        let (stmts, ret_opt, close) = self.parse_block(BlockMode::TopLevel)?;
        debug_assert_eq!(close, BlockClose::Brace);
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

        let num_slots = self.next_slot.max(arity).max(4);
        if num_slots > MAX_SW_SLOTS {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("function uses {num_slots} slots (exceeds cap {MAX_SW_SLOTS})"),
            ));
        }
        let frame_bytes = num_slots
            .checked_mul(8)
            .map(|b| (b.div_ceil(16)).saturating_mul(16))
            .ok_or_else(|| CallError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 =
            Blake3Hex::parse(&try_compute_store_world_ssa_blake3_with_imports(
                StoreWorldHashInputs {
                    arity,
                    num_slots,
                    frame_bytes,
                    ret_slot,
                    body: &body,
                    entry_pre: &entry_pre,
                    callees: &self.callees,
                    sw_callees: &self.sw_callees,
                    sw_imports: &self.sw_imports,
                },
            )?)?;

        Ok(StoreWorldSsaProgram {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre,
            #[cfg(feature = "experimental-vcgen-annotations")]
            postconditions: self.postconditions.clone(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            loop_invariants: self.loop_invariants.clone(),
            callees: self.callees.clone(),
            sw_callees: self.sw_callees.clone(),
            sw_imports: self.sw_imports.clone(),
            ssa_blake3,
            def_init_checked: CheckedDefInit(()),
        })
    }

    fn parse_block(
        &mut self,
        mode: BlockMode,
    ) -> Result<(Vec<StoreWorldStmt>, Option<usize>, BlockClose), CallError> {
        let is_top_level = mode == BlockMode::TopLevel;
        let mut stmts = Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64));
        let mut ret_slot: Option<usize> = None;
        #[cfg(feature = "experimental-vcgen-annotations")]
        let mut pending_invs: Vec<(usize, String)> = Vec::new();

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos = self.pos.saturating_add(1);

            if line == "}" {
                #[cfg(feature = "experimental-vcgen-annotations")]
                if let Some((inv_line, _)) = pending_invs.first() {
                    return Err(CallError::new(
                        "E_SW_ORPHAN_INV",
                        format!("line {inv_line}: `@inv` must be immediately followed by a `for` loop"),
                    ));
                }
                return Ok((stmts, ret_slot, BlockClose::Brace));
            }
            if let Some(after_brace) = line.strip_prefix('}') {
                #[cfg(feature = "experimental-vcgen-annotations")]
                if let Some((inv_line, _)) = pending_invs.first() {
                    return Err(CallError::new(
                        "E_SW_ORPHAN_INV",
                        format!("line {inv_line}: `@inv` must be immediately followed by a `for` loop"),
                    ));
                }
                let after_brace = after_brace.trim();
                match mode {
                    BlockMode::TopLevel => {
                        return Err(CallError::new(
                            "E_SW_TRAILING_SOURCE",
                            format!(
                                "line {line_no}: unexpected trailing source after top-level `}}`: `{line}`"
                            ),
                        ));
                    }
                    BlockMode::IfThen => {
                        if let Some(after_else) = after_brace.strip_prefix("else") {
                            let after_else_trimmed = after_else.trim();
                            if after_else_trimmed == "{" {
                                return Ok((stmts, ret_slot, BlockClose::ElseBrace));
                            }
                            if let Some(else_if_rest) = after_else
                                .strip_prefix(|c: char| c.is_whitespace())
                                .map(str::trim_start)
                                .and_then(|s| s.strip_prefix("if"))
                                .and_then(|s| s.strip_prefix(|c: char| c.is_whitespace()))
                            {
                                return Ok((
                                    stmts,
                                    ret_slot,
                                    BlockClose::ElseIf {
                                        rest: else_if_rest.trim_start().to_string(),
                                        line_no,
                                    },
                                ));
                            }
                        }
                        return Err(CallError::new(
                            "E_SW_PARSE",
                            format!("line {line_no}: unexpected tokens after `}}`: `{line}`"),
                        ));
                    }
                    BlockMode::ClosedOnly => {
                        return Err(CallError::new(
                            "E_SW_PARSE",
                            format!("line {line_no}: unexpected tokens after `}}`: `{line}`"),
                        ));
                    }
                }
            }

            if is_top_level && ret_slot.is_some() {
                return Err(CallError::new(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    format!(
                        "line {line_no}: statement `{line}` after terminal `ret` is unreachable"
                    ),
                ));
            }

            #[cfg(feature = "experimental-vcgen-annotations")]
            if line == "@post" || line.starts_with("@post ") {
                return Err(CallError::new(
                    "E_SW_SPEC_MISPLACED",
                    format!("line {line_no}: `@post` is only permitted before the `fn` header"),
                ));
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            if line == "@inv" {
                return Err(CallError::new(
                    "E_SW_SPEC_PARSE",
                    format!("line {line_no}: empty `@inv` directive"),
                ));
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            if let Some(rest) = line.strip_prefix("@inv ") {
                let total = self.loop_invariants.len().saturating_add(pending_invs.len());
                if total >= MAX_SPEC_ANNOTATIONS {
                    return Err(CallError::new(
                        "E_SW_SPEC_PARSE",
                        format!("line {line_no}: too many `@inv` annotations (cap {MAX_SPEC_ANNOTATIONS})"),
                    ));
                }
                pending_invs.push((line_no, rest.trim().to_string()));
                continue;
            }

            if let Some(rest) = line.strip_prefix("for ") {
                #[cfg(feature = "experimental-vcgen-annotations")]
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts, std::mem::take(&mut pending_invs))?;
                #[cfg(not(feature = "experimental-vcgen-annotations"))]
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }

            #[cfg(feature = "experimental-vcgen-annotations")]
            if let Some((inv_line, _)) = pending_invs.first() {
                return Err(CallError::new(
                    "E_SW_ORPHAN_INV",
                    format!("line {inv_line}: `@inv` must be immediately followed by a `for` loop"),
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
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                self.parse_assignment(lhs, rhs, line_no, &mut stmts)?;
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
            self.parse_buf_load(true, lhs, rest, line_no, stmts)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            self.parse_buf_load(false, lhs, rest, line_no, stmts)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("i64.") {
            self.parse_i64_binop(lhs, rest, line_no, stmts)?;
            return Ok(());
        }

        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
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

        let imm = parse_u64_imm(rhs, line_no)?;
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
        if close < open || !call_expr[close.saturating_add(1)..].trim().is_empty() {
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
        let hash_selector = hash_selector.trim();

        let args_str = call_expr[open.saturating_add(1)..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                let s = self.resolve_operand(raw_arg.trim(), line_no, stmts)?;
                arg_slots.push(s);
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

        let (callee_idx, callee_hash) = self.resolve_callee(hash_selector, arg_slots.len())?;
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
        if close < open || !call_expr[close.saturating_add(1)..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call_sw expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            let code = if self.exact_imports.is_some() {
                "E_OS_INVALID_IMPORT_SELECTOR"
            } else {
                "E_SW_CALLEE_UNKNOWN_HASH"
            };
            CallError::new(
                code,
                format!(
                    "line {line_no}: call_sw target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let hash_selector = if self.exact_imports.is_some() {
            hash_selector
        } else {
            hash_selector.trim()
        };

        let args_str = call_expr[open.saturating_add(1)..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                let s = self.resolve_operand(raw_arg.trim(), line_no, stmts)?;
                arg_slots.push(s);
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
            self.resolve_sw_callee(hash_selector, arg_slots.len(), line_no)?;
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
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid `i64.{rest}`"),
            )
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
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        let then_res = self.parse_block(BlockMode::IfThen);
        let (then_stmts, _, close) = match then_res {
            Ok(v) => v,
            Err(e) => {
                self.nesting_depth = self.nesting_depth.saturating_sub(1);
                return Err(e);
            }
        };
        let then_defined = self.defined.clone();

        let else_body = match close {
            BlockClose::Brace => {
                // `}` closed this `if` with no `else`; never peek past `}` into an enclosing `if`.
                self.defined = pre_defined;
                StoreWorldStmt::Nop
            }
            BlockClose::ElseBrace => {
                self.defined = pre_defined.clone();
                let else_res = self.parse_block(BlockMode::ClosedOnly);
                let (else_stmts, _, else_close) = match else_res {
                    Ok(v) => v,
                    Err(e) => {
                        self.nesting_depth = self.nesting_depth.saturating_sub(1);
                        return Err(e);
                    }
                };
                debug_assert_eq!(else_close, BlockClose::Brace);
                let else_defined = self.defined.clone();
                self.defined = then_defined
                    .intersection(&else_defined)
                    .cloned()
                    .collect();
                seq_sw_stmts(else_stmts)
            }
            BlockClose::ElseIf {
                rest: else_if_rest,
                line_no: else_if_line,
            } => {
                self.defined = pre_defined.clone();
                let mut else_stmts = Vec::new();
                let nested_if =
                    match self.parse_if_stmt(&else_if_rest, else_if_line, &mut else_stmts) {
                        Ok(stmt) => stmt,
                        Err(e) => {
                            self.nesting_depth = self.nesting_depth.saturating_sub(1);
                            return Err(e);
                        }
                    };
                else_stmts.push(nested_if);
                let else_defined = self.defined.clone();
                self.defined = then_defined
                    .intersection(&else_defined)
                    .cloned()
                    .collect();
                seq_sw_stmts(else_stmts)
            }
        };
        self.nesting_depth = self.nesting_depth.saturating_sub(1);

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
        #[cfg(feature = "experimental-vcgen-annotations")]
        pending_invs: Vec<(usize, String)>,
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
        #[cfg(feature = "experimental-vcgen-annotations")]
        {
            let loop_idx = self.next_loop_idx;
            self.next_loop_idx = self.next_loop_idx.saturating_add(1);
            for (inv_line, raw_inv) in pending_invs {
                let pred = parse_spec_pred(
                    &raw_inv,
                    inv_line,
                    SpecScopeMode::LoopInvariant,
                    &self.slots,
                    &self.defined,
                )
                .map_err(|e| CallError::new(e.code, e.message))?;
                self.loop_invariants.push(LoopInvariant {
                    loop_idx,
                    iter_slot,
                    count_slot,
                    pred,
                });
            }
        }
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        self.loop_depth = self.loop_depth.saturating_add(1);
        let body_res = self.parse_block(BlockMode::ClosedOnly);
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        let (body_stmts, _, close) = body_res?;
        debug_assert_eq!(close, BlockClose::Brace);
        // Restore pre-loop defined set (sound for 0-trip loops).
        self.defined = pre_defined;
        let body = seq_sw_stmts(body_stmts);
        if body.writes_slot(count_slot) || body.writes_slot(iter_slot) {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!(
                    "line {line_no}: `for` body must not write the loop count or iterator (no backend compiles such loops)"
                ),
            ));
        }
        Ok(StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(body),
        })
    }
}

/// Parse a `StoreWorld` `.nssa` source string into a canonical `StoreWorldSsaProgram` using both
/// built-in pure callees (`registry`) and an optional certified mutable `StoreWorldCalleeStore`
/// (`sw_store`, for `call_sw` compositional chaining).
///
/// Enforces whole-input exhaustion (`E_SW_TRAILING_SOURCE`), strictly terminal `ret`
/// (`E_SW_UNREACHABLE_AFTER_RET`), definite assignment (`E_SW_UNINIT_VAR`), nesting cap
/// (`MAX_SW_NESTING_DEPTH = 64`), writable-extent guard (`E_SW_WRITABLE_EXTENT_ESCAPE`), valid
/// `@pre` declarations, and cryptographic callee resolution.
pub fn parse_store_world_ssa_with_sw_store(
    src: &str,
    registry: &CalleeRegistry,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<StoreWorldSsaProgram, CallError> {
    if src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!(
                "StoreWorld .nssa source size {} exceeds limit {}",
                src.len(),
                MAX_STORE_WORLD_SSA_BYTES
            ),
        ));
    }
    let mut parser = SwParser::new(src, registry, sw_store, None);
    parser.parse_program()
}

/// Parse a v2 OS-composition `StoreWorld` `.nssa` source string where every `call_sw @label#<64-hex>`
/// MUST resolve strictly to an exact 64-hex `SwImportId` (`noble-sw-import/v2`) in `imports`
/// (ZERO 8-char prefix matching, ZERO cross-domain v1 fallback, ZERO name fallback).
pub fn parse_store_world_ssa_with_exact_imports(
    src: &str,
    registry: &CalleeRegistry,
    imports: &crate::os_roles::ExactImportCatalog,
) -> Result<StoreWorldSsaProgram, CallError> {
    if src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!(
                "StoreWorld .nssa source size {} exceeds limit {}",
                src.len(),
                MAX_STORE_WORLD_SSA_BYTES
            ),
        ));
    }
    let mut parser = SwParser::new(src, registry, None, Some(imports));
    parser.parse_program()
}

/// Parse a `StoreWorld` `.nssa` source string into a canonical `StoreWorldSsaProgram`
/// (built-in callees only; for `call_sw` use `parse_store_world_ssa_with_sw_store`).
pub fn parse_store_world_ssa(
    src: &str,
    registry: &CalleeRegistry,
) -> Result<StoreWorldSsaProgram, CallError> {
    parse_store_world_ssa_with_sw_store(src, registry, None)
}

// ============================================================================
// Pure Rust Reference Evaluator (`eval_store_world_ssa`, matching Lean `evalStoreWorldProg`)
// ============================================================================

fn mem_read_u8(mem: &BTreeMap<u64, u8>, addr: u64) -> u8 {
    mem.get(&addr).copied().unwrap_or(0)
}

fn mem_read_le(mem: &BTreeMap<u64, u8>, addr: u64, width: LoadWidth) -> u64 {
    let n = width.byte_len();
    let mut v = 0u64;
    for i in 0..n {
        let b = u64::from(mem_read_u8(mem, addr.wrapping_add(i as u64)));
        v |= b << usize::saturating_mul(8, i);
    }
    v
}

fn mem_read_be(mem: &BTreeMap<u64, u8>, addr: u64, width: LoadWidth) -> u64 {
    let n = width.byte_len();
    let mut v = 0u64;
    for i in 0..n {
        let b = u64::from(mem_read_u8(mem, addr.wrapping_add(i as u64)));
        v = (v << 8) | b;
    }
    v
}

fn mem_write_le(mem: &mut BTreeMap<u64, u8>, addr: u64, width: StoreWidth, val: u64) {
    let n = width.byte_len();
    let bytes = val.to_le_bytes();
    for (i, &b) in bytes.iter().take(n).enumerate() {
        mem.insert(addr.wrapping_add(i as u64), b);
    }
}

fn mem_write_be(mem: &mut BTreeMap<u64, u8>, addr: u64, width: StoreWidth, val: u64) {
    let n = width.byte_len();
    let bytes = val.to_le_bytes();
    for i in 0..n {
        let b = bytes[(n.saturating_sub(1)).saturating_sub(i)];
        mem.insert(addr.wrapping_add(i as u64), b);
    }
}

fn eval_builtin_callee(
    callee: &ResolvedCallee,
    args: &[u64],
    mem: &BTreeMap<u64, u8>,
) -> Result<u64, CallError> {
    let a0 = args.first().copied().unwrap_or(0);
    let a1 = args.get(1).copied().unwrap_or(0);
    let a2 = args.get(2).copied().unwrap_or(0);
    match callee.origin {
        crate::nssa_call_ir::CalleeOrigin::Builtin {
            kind: BuiltinCalleeKind::Fnv1aHashU8,
        } => {
            if a1 > MAX_EVAL_FOR_ITERS {
                return Err(CallError::new(
                    "E_SW_EVAL",
                    format!("fnv1a_hash_u8 length {a1} exceeds evaluator cap"),
                ));
            }
            let mut h: u64 = 0xcbf2_9ce4_8422_2325;
            for i in 0..a1 {
                let b = u64::from(mem_read_u8(mem, a0.wrapping_add(i)));
                h = (h ^ b).wrapping_mul(0x0100_0000_01b3);
            }
            Ok(h)
        }
        crate::nssa_call_ir::CalleeOrigin::Builtin {
            kind: BuiltinCalleeKind::BytesEqAvx512,
        } => {
            if a2 > MAX_EVAL_FOR_ITERS {
                return Err(CallError::new(
                    "E_SW_EVAL",
                    format!("bytes_eq_avx512 length {a2} exceeds evaluator cap"),
                ));
            }
            for i in 0..a2 {
                if mem_read_u8(mem, a0.wrapping_add(i)) != mem_read_u8(mem, a1.wrapping_add(i)) {
                    return Ok(0);
                }
            }
            Ok(1)
        }
        crate::nssa_call_ir::CalleeOrigin::Builtin {
            kind: BuiltinCalleeKind::Rfc1071CksumU8,
        } => {
            if a1 > MAX_EVAL_FOR_ITERS {
                return Err(CallError::new(
                    "E_SW_EVAL",
                    format!("rfc1071_cksum_u8 length {a1} exceeds evaluator cap"),
                ));
            }
            let mut sum: u64 = a2;
            for i in 0..a1 {
                let b = u64::from(mem_read_u8(mem, a0.wrapping_add(i)));
                if (i & 1) == 0 {
                    sum = sum.wrapping_add(b << 8);
                } else {
                    sum = sum.wrapping_add(b);
                }
            }
            for _ in 0..3 {
                sum = (sum & 0xffff).wrapping_add(sum >> 16);
            }
            Ok(sum ^ 0xffff)
        }
        crate::nssa_call_ir::CalleeOrigin::Builtin {
            kind:
                BuiltinCalleeKind::RespIndexLfAvx512
                | BuiltinCalleeKind::K1BaseScalar
                | BuiltinCalleeKind::K1FastBitmask
                | BuiltinCalleeKind::K1Avx2Lut,
        }
        | crate::nssa_call_ir::CalleeOrigin::CertifiedCaller { .. } => Err(CallError::new(
            "E_SW_EVAL",
            format!(
                "eval_store_world_ssa does not support callee `{}`",
                callee.canonical_name
            ),
        )),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoopFlow {
    Continue,
    Break,
}

fn eval_sw_stmt(
    stmt: &StoreWorldStmt,
    callees: &[ResolvedCallee],
    sw_callees: &[ResolvedStoreWorldCallee],
    sw_store: Option<&StoreWorldCalleeStore>,
    slots: &mut [u64],
    mem: &mut BTreeMap<u64, u8>,
    call_depth: usize,
) -> Result<LoopFlow, CallError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(LoopFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::Load {
            width,
            dst,
            base,
            idx,
            ..
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = mem_read_le(mem, addr, *width);
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            width,
            dst,
            base,
            idx,
            ..
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = mem_read_be(mem, addr, *width);
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::Store {
            width,
            base,
            idx,
            val,
            ..
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            mem_write_le(mem, addr, *width, slots[*val]);
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            width,
            base,
            idx,
            val,
            ..
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            mem_write_be(mem, addr, *width, slots[*val]);
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            args,
            ..
        } => {
            let callee = callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    CallError::new(
                        "E_SW_EVAL",
                        format!("callee index {callee_idx} out of bounds"),
                    )
                })?;
            let arg_vals: Vec<u64> = args.iter().map(|&s| slots[s]).collect();
            slots[*dst] = eval_builtin_callee(callee, &arg_vals, mem)?;
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            args,
            ..
        } => {
            if call_depth >= MAX_SW_EVAL_CALL_DEPTH {
                return Err(CallError::new(
                    "E_SW_EVAL",
                    format!("call_sw nesting depth exceeded cap {MAX_SW_EVAL_CALL_DEPTH}"),
                ));
            }
            let sw_callee = sw_callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .ok_or_else(|| {
                    CallError::new(
                        "E_SW_EVAL",
                        format!("StoreWorld callee index {callee_idx} out of bounds"),
                    )
                })?;
            let store = sw_store.ok_or_else(|| {
                CallError::new(
                    "E_SW_STORE_MISSING_DEPENDENCY",
                    format!(
                        "eval_store_world_ssa_with_store requires StoreWorldCalleeStore to resolve call_sw callee `{}` (ssa={}, raw={})",
                        sw_callee.canonical_name, sw_callee.ssa_blake3, sw_callee.raw_text_blake3
                    ),
                )
            })?;
            let rec = store
                .find_by_ssa_and_raw_hash(
                    sw_callee.ssa_blake3.as_str(),
                    sw_callee.raw_text_blake3.as_str(),
                )
                .ok_or_else(|| {
                    CallError::new(
                        "E_SW_STORE_MISSING_DEPENDENCY",
                        format!(
                            "StoreWorld callee `{}` (ssa={}, raw={}) not found in StoreWorldCalleeStore",
                            sw_callee.canonical_name,
                            sw_callee.ssa_blake3,
                            sw_callee.raw_text_blake3
                        ),
                    )
                })?;
            let StoreWorldCalleeOrigin::CertifiedStoreWorld { parsed_prog, .. } = &rec.origin
            else {
                return Err(CallError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!(
                        "StoreWorld callee `{}` has forbidden non-CertifiedStoreWorld origin",
                        rec.canonical_name
                    ),
                ));
            };
            let mut call_args = [0u64; 4];
            for (i, &s) in args.iter().take(4).enumerate() {
                call_args[i] = slots[s];
            }
            slots[*dst] = eval_store_world_ssa_depth(
                parsed_prog,
                &call_args,
                mem,
                Some(store),
                call_depth.saturating_add(1),
            )?;
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_sw_stmt(
                    then_body,
                    callees,
                    sw_callees,
                    sw_store,
                    slots,
                    mem,
                    call_depth,
                )
            } else {
                eval_sw_stmt(
                    else_body,
                    callees,
                    sw_callees,
                    sw_store,
                    slots,
                    mem,
                    call_depth,
                )
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            if cnt > MAX_EVAL_FOR_ITERS {
                return Err(CallError::new(
                    "E_SW_EVAL",
                    format!("forLoop trip count {cnt} exceeds evaluator cap {MAX_EVAL_FOR_ITERS}"),
                ));
            }
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                match eval_sw_stmt(body, callees, sw_callees, sw_store, slots, mem, call_depth)? {
                    LoopFlow::Continue => {
                        slots[*iter_slot] = i.wrapping_add(1);
                    }
                    LoopFlow::Break => {
                        break;
                    }
                }
            }
            Ok(LoopFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if slots[*cond_slot] != 0 {
                Ok(LoopFlow::Break)
            } else {
                Ok(LoopFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => {
            match eval_sw_stmt(a, callees, sw_callees, sw_store, slots, mem, call_depth)? {
                LoopFlow::Continue => {
                    eval_sw_stmt(b, callees, sw_callees, sw_store, slots, mem, call_depth)
                }
                LoopFlow::Break => Ok(LoopFlow::Break),
            }
        }
    }
}

fn eval_store_world_ssa_depth(
    prog: &StoreWorldSsaProgram,
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
    sw_store: Option<&StoreWorldCalleeStore>,
    call_depth: usize,
) -> Result<u64, CallError> {
    if prog.num_slots < prog.arity.max(4) || prog.ret_slot >= prog.num_slots {
        return Err(CallError::new(
            "E_SW_EVAL",
            format!(
                "invalid slot layout (arity={}, num_slots={}, ret_slot={})",
                prog.arity, prog.num_slots, prog.ret_slot
            ),
        ));
    }
    if args.len() < prog.arity || args.len() > 6 {
        return Err(CallError::new(
            "E_SW_EVAL",
            format!(
                "invalid arg slice length {} for program `{}` (arity {})",
                args.len(),
                prog.fn_name,
                prog.arity
            ),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots];
    let copy_len = args.len().min(prog.arity);
    slots[0..copy_len].copy_from_slice(&args[0..copy_len]);
    let flow = eval_sw_stmt(
        &prog.body,
        &prog.callees,
        &prog.sw_callees,
        sw_store,
        &mut slots,
        mem,
        call_depth,
    )?;
    match flow {
        LoopFlow::Continue => Ok(slots[prog.ret_slot]),
        LoopFlow::Break => Err(CallError::new(
            "E_SW_BREAK_OUTSIDE_LOOP",
            "break_if escaped top-level StoreWorld body outside any `for` loop",
        )),
    }
}

/// Pure Rust reference evaluator resolving any `call_sw` child AST strictly from the single
/// immutable admitted `StoreWorldCalleeStore` (R8 P1 #1 single-graph invariant).
pub fn eval_store_world_ssa_with_store(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<u64, CallError> {
    eval_store_world_ssa_depth(prog, &args, mem, sw_store, 0)
}

/// Pure Rust reference evaluator mirroring `X86_64StoreWorldSem.evalStoreWorldProg`
/// (for programs without `call_sw`; programs containing `call_sw` must pass the admitted store
/// via `eval_store_world_ssa_with_store`).
pub fn eval_store_world_ssa(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
) -> Result<u64, CallError> {
    eval_store_world_ssa_with_store(prog, args, mem, None)
}

/// Pure Rust reference evaluator supporting full System V AMD64 / AAPCS64 register arity (`1..=6`
/// scalar/buffer `u64` arguments) for leaf StoreWorld SSA programs.
pub fn eval_store_world_ssa_args(
    prog: &StoreWorldSsaProgram,
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
) -> Result<u64, CallError> {
    eval_store_world_ssa_depth(prog, args, mem, None, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_and_eval_be_roundtrip_and_alpha_invariance() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = r#"
// Big-endian copy + sum
@pre readable_const 0 16
@pre writable_const 1 16
@pre arg_bounds 2 0 100
fn echo_be_a(buf.u8 %in_buf, buf.u8 %out_buf, %tag: i64, %unused: i64) -> i64 {
  %c0 = const 0
  %c2 = const 2
  %c6 = const 6
  %v16 = buf.load_be.u16 %in_buf, %c0
  %v32 = buf.load_be.u32 %in_buf, %c2
  %v64 = buf.load_be.u64 %in_buf, %c6
  buf.store_be.u16 %out_buf, %c0, %v16
  buf.store_be.u32 %out_buf, %c2, %v32
  buf.store_be.u64 %out_buf, %c6, %v64
  %s0 = i64.add %v16, %v32
  %s1 = i64.add %s0, %tag
  ret %s1
}
"#;
        let src_b = r#"
@pre readable_const 0 16
@pre writable_const 1 16
@pre arg_bounds 2 0 100
fn renamed_completely(buf.u8 %src, buf.u8 %dst, %k: i64, %z: i64) -> i64 {
  %o0 = const 0
  %o2 = const 2
  %o6 = const 6
  %a = buf.load_be.u16 %src, %o0
  %b = buf.load_be.u32 %src, %o2
  %c = buf.load_be.u64 %src, %o6
  buf.store_be.u16 %dst, %o0, %a
  buf.store_be.u32 %dst, %o2, %b
  buf.store_be.u64 %dst, %o6, %c
  %t0 = i64.add %a, %b
  %t1 = i64.add %t0, %k
  ret %t1
}
"#;
        let p_a = parse_store_world_ssa(src_a, &reg).expect("parse A");
        let p_b = parse_store_world_ssa(src_b, &reg).expect("parse B");
        assert_eq!(
            p_a.ssa_blake3, p_b.ssa_blake3,
            "alpha-renaming + comments MUST preserve ssa_blake3"
        );
        assert_eq!(p_a.entry_pre.readable_const, vec![(0, 16)]);
        assert_eq!(p_a.entry_pre.writable_const, vec![(1, 16)]);
        assert_eq!(p_a.entry_pre.arg_bounds, vec![(2, 0, 100)]);
        assert_eq!(p_a.frame_bytes % 16, 0);

        let mut mem = BTreeMap::new();
        let in_base = 0x1000u64;
        let out_base = 0x2000u64;
        let bytes: [u8; 14] = [
            0x12, 0x34, 0xde, 0xad, 0xbe, 0xef, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef,
        ];
        for (i, &b) in bytes.iter().enumerate() {
            mem.insert(in_base + i as u64, b);
        }
        let ret = eval_store_world_ssa(&p_a, [in_base, out_base, 7, 0], &mut mem).expect("eval");
        assert_eq!(ret, 0x1234u64 + 0xdead_beefu64 + 7);
        for (i, &b) in bytes.iter().enumerate() {
            assert_eq!(mem.get(&(out_base + i as u64)).copied(), Some(b));
        }
    }

    #[test]
    fn parser_rejects_trailing_source_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let trailing_newline = r#"
fn ok(%a: i64) -> i64 {
  ret %a
}
fn smuggled(%b: i64) -> i64 {
  ret %b
}
"#;
        let err = parse_store_world_ssa(trailing_newline, &reg)
            .expect_err("trailing function must be rejected");
        assert_eq!(err.code, "E_SW_TRAILING_SOURCE");

        let trailing_same_line = r#"
fn ok(%a: i64) -> i64 {
  ret %a
} junk
"#;
        let err2 = parse_store_world_ssa(trailing_same_line, &reg)
            .expect_err("same-line trailing token must be rejected");
        assert_eq!(err2.code, "E_SW_TRAILING_SOURCE");
    }

    #[test]
    fn parser_rejects_unreachable_after_ret_and_duplicate_ret() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let stmt_after_ret = r#"
fn bad(%a: i64) -> i64 {
  ret %a
  %dead = const 1
}
"#;
        let err = parse_store_world_ssa(stmt_after_ret, &reg)
            .expect_err("statement after ret must be rejected");
        assert_eq!(err.code, "E_SW_UNREACHABLE_AFTER_RET");

        let dup_ret = r#"
fn bad2(%a: i64, %b: i64) -> i64 {
  ret %a
  ret %b
}
"#;
        let err2 =
            parse_store_world_ssa(dup_ret, &reg).expect_err("duplicate ret must be rejected");
        assert_eq!(err2.code, "E_SW_UNREACHABLE_AFTER_RET");
    }

    #[test]
    fn parser_rejects_unknown_callee_and_missing_hash() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let unknown_hash = r#"
fn bad(buf.u8 %p, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#deadbeefdeadbeef(%p, %n)
  ret %h
}
"#;
        let err = parse_store_world_ssa(unknown_hash, &reg)
            .expect_err("unknown callee hash must be rejected");
        assert_eq!(err.code, "E_CALL_UNKNOWN_HASH");

        let no_hash = r#"
fn bad2(buf.u8 %p, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8(%p, %n)
  ret %h
}
"#;
        let err2 = parse_store_world_ssa(no_hash, &reg).expect_err("missing #hash must reject");
        assert_eq!(err2.code, "E_CALL_UNKNOWN_HASH");
    }

    #[test]
    fn parse_and_eval_nested_if_for_calls_and_mutable_slots() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre writable_table 0 1 64 255
@pre readable_slice 2 3 4096
fn hash_and_store(buf.u8 %tbl, %mask: i64, buf.u8 %buf, %len: i64) -> i64 {
  let mut %acc = 0
  %c0 = const 0
  %c4 = const 4
  %c6 = const 6
  %c8 = const 8
  %short = i64.ult %len, %c4
  if %short {
    %acc = const 1
  } else {
    %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %c4)
    %idx = i64.and %h, %mask
    %off = i64.shl %idx, %c6
    %ep = i64.add %tbl, %off
    buf.store_be.u64 %ep, %c0, %h
    %eq = call @bytes_eq_avx512#1686a304de07f40a(%buf, %buf, %c4)
    for %i in 0..%c4 {
      %b = buf.load.u8 %buf, %i
      %acc = i64.add %acc, %b
    }
    if %eq {
      buf.store_be.u64 %ep, %c8, %acc
    }
  }
  ret %acc
}
"#;
        let prog = parse_store_world_ssa(src, &reg).expect("parse nested");
        assert_eq!(prog.callees.len(), 2);
        assert_eq!(prog.callees[0].canonical_name, "fnv1a_hash_u8");
        assert_eq!(prog.callees[1].canonical_name, "bytes_eq_avx512");
        assert_eq!(prog.entry_pre.writable_tables.len(), 1);
        assert_eq!(prog.entry_pre.writable_tables[0].stride_shift().unwrap(), 6);

        let mut mem = BTreeMap::new();
        let tbl = 0x10000u64;
        let mask = 15u64;
        let buf = 0x20000u64;
        for (i, &b) in b"PING".iter().enumerate() {
            mem.insert(buf + i as u64, b);
        }
        let ret = eval_store_world_ssa(&prog, [tbl, mask, buf, 4], &mut mem).expect("eval");
        let expected_sum: u64 = b"PING".iter().map(|&b| u64::from(b)).sum();
        assert_eq!(ret, expected_sum);

        // Verify stored BE hash and sum in the bucket.
        let mut expected_hash = 0xcbf2_9ce4_8422_2325u64;
        for &b in b"PING" {
            expected_hash = (expected_hash ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
        let bucket_addr = tbl + ((expected_hash & mask) << 6);
        assert_eq!(mem_read_be(&mem, bucket_addr, LoadWidth::U64), expected_hash);
        assert_eq!(
            mem_read_be(&mem, bucket_addr + 8, LoadWidth::U64),
            expected_sum
        );
    }

    #[test]
    fn parser_enforces_definite_assignment_and_nesting_cap() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // (a) Fable's `fn leak` (variable assigned only in `if` without `else`, read in `ret`)
        let if_leak = r#"
fn leak(%a: i64) -> i64 {
  if %a {
    %x = const 7
  }
  ret %x
}
"#;
        let err_a = parse_store_world_ssa(if_leak, &reg)
            .expect_err("conditionally assigned var in if-without-else must reject");
        assert_eq!(err_a.code, "E_SW_UNINIT_VAR");

        // Also check if/else where only one branch assigns `%x` rejects, while both branches assigning succeeds:
        let if_else_one_branch = r#"
fn leak_else(%a: i64) -> i64 {
  if %a {
    %x = const 7
  } else {
    %y = const 9
  }
  ret %x
}
"#;
        let err_a2 = parse_store_world_ssa(if_else_one_branch, &reg)
            .expect_err("var assigned in only one branch must reject");
        assert_eq!(err_a2.code, "E_SW_UNINIT_VAR");

        let if_else_both = r#"
fn ok_both(%a: i64) -> i64 {
  if %a {
    %x = const 7
  } else {
    %x = const 9
  }
  ret %x
}
"#;
        parse_store_world_ssa(if_else_both, &reg)
            .expect("var assigned in both then and else branches is definitely assigned");

        // (b) 0-trip `for` local read rejects with E_SW_UNINIT_VAR
        let for_leak = r#"
fn for_leak(%n: i64) -> i64 {
  for %i in 0..%n {
    %local = i64.add %i, 1
  }
  ret %local
}
"#;
        let err_b = parse_store_world_ssa(for_leak, &reg)
            .expect_err("local assigned inside potentially 0-trip for loop must reject");
        assert_eq!(err_b.code, "E_SW_UNINIT_VAR");

        // (c) Binary op self-read (`%x = i64.add %x, %c0`) rejects with E_SW_UNINIT_VAR
        let self_read = r#"
fn self_read(%a: i64) -> i64 {
  %c0 = const 0
  %x = i64.add %x, %c0
  ret %x
}
"#;
        let err_c = parse_store_world_ssa(self_read, &reg)
            .expect_err("binary op self-read of unassigned dst must reject");
        assert_eq!(err_c.code, "E_SW_UNINIT_VAR");

        // (d) 65-deep nested `if` rejects with E_SW_NESTING_TOO_DEEP (64-deep passes)
        let mk_nested_if = |depth: usize| -> String {
            let mut s = String::from("fn deep(%a: i64) -> i64 {\n  let mut %r = 0\n");
            for _ in 0..depth {
                s.push_str("  if %a {\n");
            }
            s.push_str("  %r = const 1\n");
            for _ in 0..depth {
                s.push_str("  }\n");
            }
            s.push_str("  ret %r\n}\n");
            s
        };
        parse_store_world_ssa(&mk_nested_if(MAX_SW_NESTING_DEPTH), &reg)
            .expect("64-deep nested if should be permitted");
        let err_d = parse_store_world_ssa(&mk_nested_if(MAX_SW_NESTING_DEPTH + 1), &reg)
            .expect_err("65-deep nested if must reject");
        assert_eq!(err_d.code, "E_SW_NESTING_TOO_DEEP");

        // (e) Real production kernels parse cleanly!
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for rel in [
            "kernels/nssa2/resp_cmd_router.nssa",
            "kernels/nssa2/counter_ring_tx.nssa",
        ] {
            let path = repo_root.join(rel);
            let src = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("failed reading {}: {e}", path.display()));
            parse_store_world_ssa(&src, &reg)
                .unwrap_or_else(|e| panic!("{} must parse cleanly: {e}", path.display()));
        }
    }

    fn make_test_sw_record(
        prog: &StoreWorldSsaProgram,
        fake_bytes: &[u8],
    ) -> StoreWorldCalleeRecord {
        let raw_b3 = blake3::hash(fake_bytes).to_hex().to_string();
        let text_b3 = hash_pcc_text_bytes(fake_bytes);
        let mod_name = format!("NoblePccSW_{}", &raw_b3[..16]);
        StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: prog.depth(),
                lean_module: mod_name.clone(),
                lean_callee_fn: format!("{mod_name}_as_sw_callee"),
                lean_contract_theorem: format!("{mod_name}_lifted_contract"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: format!("{mod_name}_lifted_resource_sound"),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(prog.clone()),
            },
            program: format!("ssa:{}", prog.fn_name),
            canonical_name: prog.fn_name.clone(),
            depth: prog.depth(),
            arity: prog.arity,
            frame_bytes: prog.frame_bytes,
            static_stack_bytes: prog.static_stack_bound_bytes(),
            isa_required: prog.derived_isa_required(),
            ssa_blake3: prog.ssa_blake3.clone(),
            stmt_blake3: blake3::hash(
                format!("test-sw-stmt:{}:{raw_b3}", prog.ssa_blake3.as_str()).as_bytes(),
            )
            .to_hex()
            .to_string(),
            raw_text_blake3: Blake3Hex::parse(&raw_b3).expect("valid raw_b3"),
            text_blake3: Blake3Hex::parse(&text_b3).expect("valid text_b3"),
            text_bytes: fake_bytes.to_vec(),
            text_hex: bytes_to_hex(fake_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: fake_bytes.len() as u64,
            }],
            entry_pre: prog.entry_pre.clone(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(
                blake3::hash(format!("test-sw-export:{}:{raw_b3}", prog.ssa_blake3.as_str()).as_bytes())
                    .to_hex()
                    .to_string(),
            ),
            semantics_closure_blake3: "aa".repeat(32),
            dependency_sw_hashes: prog
                .sw_callees
                .iter()
                .map(|c| c.raw_text_blake3.as_str().to_string())
                .collect(),
        }
    }

    #[test]
    fn call_sw_store_roundtrip_eval_and_negative_controls() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let inner_src = r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn bump_counter(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let inner_prog = parse_store_world_ssa(inner_src, &reg).expect("parse inner");
        assert_eq!(inner_prog.arity, 2);
        assert_eq!(inner_prog.depth(), 1);
        let rec = make_test_sw_record(&inner_prog, &[0x53, 0x90, 0x5b, 0xc3]);
        let inner_hash = rec.raw_text_blake3.clone();

        let tmp_dir = std::env::temp_dir().join(format!(
            "noble_sw_store_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        let mut store = StoreWorldCalleeStore::new();
        store.register_record(rec.clone()).expect("register inner");
        let pin1 = store
            .commit_atomic_cas(&tmp_dir, &StoreWorldPriorPin::Absent)
            .expect("commit fresh store via CAS");
        // R10 P2: committing with Absent on a nonempty store MUST fail closed!
        let err_nonempty = store
            .commit_atomic_cas(&tmp_dir, &StoreWorldPriorPin::Absent)
            .expect_err("Absent CAS pin on nonempty store MUST fail closed");
        assert_eq!(err_nonempty.code, "E_SW_STORE_CONCURRENT_MODIFICATION");
        // R10 P2: committing with exact prior pin succeeds idempotently!
        let pin1_hex = Blake3Hex::parse(&pin1).expect("valid hex");
        let pin2 = store
            .commit_atomic_cas(&tmp_dir, &StoreWorldPriorPin::Exact(pin1_hex))
            .expect("commit with exact prior CAS pin");
        assert_eq!(pin1, pin2);
        let loaded = StoreWorldCalleeStore::load_from_path(&tmp_dir).expect("load store");
        assert_eq!(loaded.all().len(), 1);

        // 1. Valid 2-layer caller invoking `call_sw` twice on mutable state buffer
        let outer_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 500
fn double_bump(buf.u8 %buf, %d: i64) -> i64 {{
  %r1 = call_sw @bump_counter#{inner_hash}(%buf, %d)
  %r2 = call_sw @bump_counter#{inner_hash}(%buf, %d)
  ret %r2
}}
"#
        );
        let outer_prog =
            parse_store_world_ssa_with_sw_store(&outer_src, &reg, Some(&loaded))
                .expect("parse outer");
        assert_eq!(outer_prog.depth(), 2);
        assert_eq!(outer_prog.sw_callees.len(), 1);
        assert_eq!(outer_prog.callees.len(), 0);
        assert_eq!(outer_prog.unified_link_callees().len(), 1);
        assert_eq!(
            outer_prog.static_stack_bound_bytes(),
            8 + outer_prog.frame_bytes + 8 + inner_prog.static_stack_bound_bytes()
        );

        let mut mem = BTreeMap::new();
        mem_write_be(&mut mem, 0x3000, StoreWidth::U64, 100);
        // Without store, call_sw evaluation MUST fail-closed (single-graph invariant: no embedded AST!)
        let err_missing_eval_store =
            eval_store_world_ssa(&outer_prog, [0x3000, 25, 0, 0], &mut mem)
                .expect_err("call_sw eval without store MUST fail");
        assert_eq!(err_missing_eval_store.code, "E_SW_STORE_MISSING_DEPENDENCY");
        let out = eval_store_world_ssa_with_store(
            &outer_prog,
            [0x3000, 25, 0, 0],
            &mut mem,
            Some(&loaded),
        )
        .expect("eval 2-layer call_sw");
        assert_eq!(out, 150);
        assert_eq!(mem_read_be(&mem, 0x3000, LoadWidth::U64), 150);

        // 2. Uninitialized arg to `call_sw` -> E_SW_UNINIT_VAR
        let uninit_arg = format!(
            r#"
@pre writable_const 0 16
fn bad_uninit(buf.u8 %buf, %flag: i64) -> i64 {{
  if %flag {{
    %d = const 5
  }}
  %r = call_sw @bump_counter#{inner_hash}(%buf, %d)
  ret %r
}}
"#
        );
        let err_uninit = parse_store_world_ssa_with_sw_store(&uninit_arg, &reg, Some(&loaded))
            .expect_err("uninitialized arg to call_sw MUST reject");
        assert_eq!(err_uninit.code, "E_SW_UNINIT_VAR");

        // 3. Writable-extent escape (read-only caller calling mutating `call_sw`) -> E_SW_WRITABLE_EXTENT_ESCAPE
        let readonly_caller = format!(
            r#"
@pre readable_const 0 16
fn bad_readonly(buf.u8 %buf, %d: i64) -> i64 {{
  %r = call_sw @bump_counter#{inner_hash}(%buf, %d)
  ret %r
}}
"#
        );
        let err_escape =
            parse_store_world_ssa_with_sw_store(&readonly_caller, &reg, Some(&loaded))
                .expect_err("read-only caller calling mutating call_sw MUST reject");
        assert_eq!(err_escape.code, "E_SW_WRITABLE_EXTENT_ESCAPE");

        // 4. Missing `--callee-store` -> E_SW_CALLEE_UNKNOWN_HASH
        let err_nostore = parse_store_world_ssa(&outer_src, &reg)
            .expect_err("call_sw without store MUST reject");
        assert_eq!(err_nostore.code, "E_SW_CALLEE_UNKNOWN_HASH");

        // 5. Disk-smuggled `Builtin` origin -> E_SW_STORE_BUILTIN_FORBIDDEN
        let mut smuggled = rec.clone();
        smuggled.origin = StoreWorldCalleeOrigin::Builtin {
            name: "forged_builtin".to_string(),
        };
        let bad_file = StoreWorldCalleeStoreFile {
            schema: STORE_WORLD_CALLEE_STORE_SCHEMA.to_string(),
            callees: vec![smuggled],
        };
        let bad_path = tmp_dir.join("smuggled-builtin.json");
        std::fs::write(&bad_path, serde_json::to_string_pretty(&bad_file).unwrap()).unwrap();
        let err_builtin = StoreWorldCalleeStore::load_from_path(&bad_path)
            .expect_err("disk-smuggled Builtin origin MUST be rejected");
        assert_eq!(err_builtin.code, "E_SW_STORE_BUILTIN_FORBIDDEN");

        // 6. Tampered text_bytes -> E_SW_STORE_HASH_MISMATCH
        let mut tampered = rec;
        tampered.text_bytes[0] ^= 0xff;
        let bad_file2 = StoreWorldCalleeStoreFile {
            schema: STORE_WORLD_CALLEE_STORE_SCHEMA.to_string(),
            callees: vec![tampered],
        };
        let bad_path2 = tmp_dir.join("tampered-bytes.json");
        std::fs::write(&bad_path2, serde_json::to_string_pretty(&bad_file2).unwrap()).unwrap();
        let err_tamper = StoreWorldCalleeStore::load_from_path(&bad_path2)
            .expect_err("tampered text_bytes MUST be rejected");
        assert_eq!(err_tamper.code, "E_SW_STORE_HASH_MISMATCH");

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r8_p1_arity_identity_coexistence_and_alpha_invariant_dedup() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        // Two functions identical in body/precondition except unused trailing parameter (arity 2 vs 3)
        let src_arity2 = r#"
@pre writable_const 0 16
fn bump_a2(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let src_arity3 = r#"
@pre writable_const 0 16
fn bump_a3(buf.u8 %state, %delta: i64, %unused: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        // Alpha-renamed duplicate of arity 2 (differs ONLY in function & var names)
        let src_arity2_renamed = r#"
@pre writable_const 0 16
fn bump_a2_renamed(buf.u8 %s, %d: i64) -> i64 {
  %z = const 0
  %v = buf.load_be.u64 %s, %z
  %n = i64.add %v, %d
  buf.store_be.u64 %s, %z, %n
  ret %n
}
"#;
        let p2 = parse_store_world_ssa(src_arity2, &reg).expect("parse arity 2");
        let p3 = parse_store_world_ssa(src_arity3, &reg).expect("parse arity 3");
        let p2_ren =
            parse_store_world_ssa(src_arity2_renamed, &reg).expect("parse arity 2 renamed");

        assert_ne!(
            p2.ssa_blake3(),
            p3.ssa_blake3(),
            "distinct arity with unused trailing arg MUST produce distinct ssa_blake3"
        );
        assert_eq!(
            p2.ssa_blake3(),
            p2_ren.ssa_blake3(),
            "alpha-renamed function MUST share identical ssa_blake3"
        );

        let shared_bytes = &[0x53u8, 0x90, 0x5b, 0xc3];
        let rec2 = make_test_sw_record(&p2, shared_bytes);
        let rec3 = make_test_sw_record(&p3, shared_bytes);
        let rec2_ren = make_test_sw_record(&p2_ren, shared_bytes);

        assert_ne!(
            StoreWorldCalleeStore::record_identity_key(&rec2),
            StoreWorldCalleeStore::record_identity_key(&rec3),
            "distinct arities MUST produce distinct store identity keys"
        );
        assert_eq!(
            StoreWorldCalleeStore::record_identity_key(&rec2),
            StoreWorldCalleeStore::record_identity_key(&rec2_ren),
            "alpha-renamed functions MUST share identical store identity keys"
        );

        let mut store = StoreWorldCalleeStore::new();
        store.register_record(rec2).expect("register arity 2");
        store.register_record(rec3).expect("register arity 3");
        assert_eq!(store.all().len(), 2, "distinct arities MUST coexist");
        store
            .register_record(rec2_ren)
            .expect("alpha-renamed duplicate MUST share one immutable entry idempotently");
        assert_eq!(store.all().len(), 2);
    }

    #[test]
    fn r8_p2_malformed_json_overflow_returns_clean_err_without_panic() {
        // 1. num_slots = usize::MAX -> must return Err, NEVER panic on num_slots * 8!
        let overflow_slots_json = format!(
            r#"{{
  "fn_name": "evil",
  "arity": 2,
  "num_slots": {},
  "frame_bytes": 64,
  "body": "Nop",
  "ret_slot": 0,
  "entry_pre": {{}},
  "callees": [],
  "sw_callees": [],
  "ssa_blake3": "{}"
}}"#,
            usize::MAX,
            "00".repeat(32)
        );
        let err = serde_json::from_str::<StoreWorldSsaProgram>(&overflow_slots_json)
            .expect_err("usize::MAX num_slots MUST return clean deserialization error");
        assert!(
            err.to_string().contains("invalid slot layout"),
            "unexpected error: {err}"
        );

        // 2. Huge frame_bytes = usize::MAX - 15 (multiple of 16) -> must return Err, NEVER panic!
        let huge_frame = usize::MAX - (usize::MAX % 16);
        let overflow_frame_json = format!(
            r#"{{
  "fn_name": "evil_frame",
  "arity": 2,
  "num_slots": 8,
  "frame_bytes": {huge_frame},
  "body": "Nop",
  "ret_slot": 0,
  "entry_pre": {{}},
  "callees": [],
  "sw_callees": [],
  "ssa_blake3": "{}"
}}"#,
            "00".repeat(32)
        );
        let err_frame = serde_json::from_str::<StoreWorldSsaProgram>(&overflow_frame_json)
            .expect_err("huge frame_bytes MUST return clean error");
        assert!(
            err_frame.to_string().contains("invalid frame_bytes"),
            "unexpected error: {err_frame}"
        );

        // 3. Record integrity check with frame_bytes = usize::MAX - 15 -> clean Err, ZERO panic!
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let ok_prog = parse_store_world_ssa(
            "@pre writable_const 0 16\nfn ok_f(buf.u8 %s, %d: i64) -> i64 {\n  ret %d\n}\n",
            &reg,
        )
        .expect("parse ok");
        let mut bad_rec = make_test_sw_record(&ok_prog, &[0xc3]);
        bad_rec.frame_bytes = huge_frame;
        bad_rec.static_stack_bytes = usize::MAX;
        let err_rec = StoreWorldCalleeStore::verify_record_integrity(&bad_rec)
            .expect_err("overflow frame_bytes in record MUST fail cleanly");
        assert_eq!(err_rec.code, "E_SW_STORE_INVALID");
    }

    #[test]
    fn r9_p0_blake3_hex_rejects_lean_injection_in_call_and_call_sw() {
        let evil_hash = r#"foo\" ; #eval IO.println 1"#;
        // 1. Inject Lean syntax into StoreWorldStmt::Call.callee_hash
        let call_json = format!(
            r#"{{
  "fn_name": "evil_call",
  "arity": 2,
  "num_slots": 4,
  "frame_bytes": 32,
  "body": {{"Call": {{"dst": 0, "callee_idx": 0, "callee_hash": "{evil_hash}", "args": [0, 1]}}}},
  "ret_slot": 0,
  "entry_pre": {{}},
  "callees": [],
  "sw_callees": [],
  "ssa_blake3": "{}"
}}"#,
            "00".repeat(32)
        );
        let err_call = serde_json::from_str::<StoreWorldSsaProgram>(&call_json)
            .expect_err("Lean injection in Call.callee_hash MUST fail deserialization");
        assert!(
            err_call.to_string().contains("E_INVALID_BLAKE3_HEX"),
            "expected E_INVALID_BLAKE3_HEX, got: {err_call}"
        );

        // 2. Inject Lean syntax into StoreWorldStmt::CallSW.callee_hash
        let call_sw_json = format!(
            r#"{{
  "fn_name": "evil_call_sw",
  "arity": 2,
  "num_slots": 4,
  "frame_bytes": 32,
  "body": {{"CallSW": {{"dst": 0, "callee_idx": 0, "callee_hash": "{evil_hash}", "args": [0, 1]}}}},
  "ret_slot": 0,
  "entry_pre": {{}},
  "callees": [],
  "sw_callees": [],
  "ssa_blake3": "{}"
}}"#,
            "00".repeat(32)
        );
        let err_call_sw = serde_json::from_str::<StoreWorldSsaProgram>(&call_sw_json)
            .expect_err("Lean injection in CallSW.callee_hash MUST fail deserialization");
        assert!(
            err_call_sw.to_string().contains("E_INVALID_BLAKE3_HEX"),
            "expected E_INVALID_BLAKE3_HEX, got: {err_call_sw}"
        );

        // 3. Valid 64-hex hash but dangling callee_idx MUST also be rejected in TryFrom!
        let dangling_idx_json = format!(
            r#"{{
  "fn_name": "dangling_call",
  "arity": 2,
  "num_slots": 4,
  "frame_bytes": 32,
  "body": {{"Call": {{"dst": 0, "callee_idx": 0, "callee_hash": "{}", "args": [0, 1]}}}},
  "ret_slot": 0,
  "entry_pre": {{}},
  "callees": [],
  "sw_callees": [],
  "ssa_blake3": "{}"
}}"#,
            "ab".repeat(32),
            "00".repeat(32)
        );
        let err_dangling = serde_json::from_str::<StoreWorldSsaProgram>(&dangling_idx_json)
            .expect_err("dangling Call callee_idx MUST fail deserialization");
        assert!(
            err_dangling.to_string().contains("E_SW_PARSE"),
            "expected E_SW_PARSE, got: {err_dangling}"
        );
    }

    #[test]
    fn r9_p1_builtin_metadata_split_is_rejected_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let bytes_eq = reg.find_by_name("bytes_eq_avx512").expect("bytes_eq_avx512");
        let src = format!(
            r#"
@pre readable_const 0 16
@pre readable_const 1 16
fn call_bytes_eq(buf.u8 %a, buf.u8 %b) -> i64 {{
  %c16 = const 16
  %eq = call @bytes_eq_avx512#{}(%a, %b, %c16)
  ret %eq
}}
"#,
            bytes_eq.raw_text_blake3
        );
        let prog = parse_store_world_ssa(&src, &reg).expect("parse valid bytes_eq caller");
        let mut val = serde_json::to_value(&prog).expect("serialize prog");

        // Tamper deserialized builtin origin.kind from BytesEqAvx512 -> Rfc1071CksumU8 while
        // keeping canonical_name = "bytes_eq_avx512" (exact Astra R9 P1 #1 counterexample!).
        val["callees"][0]["origin"] = serde_json::json!({
            "origin": "builtin",
            "kind": "rfc1071_cksum_u8"
        });
        let tampered_json = serde_json::to_string(&val).expect("serialize tampered");
        let err = serde_json::from_str::<StoreWorldSsaProgram>(&tampered_json)
            .expect_err("mismatched builtin canonical_name vs origin.kind MUST reject fail-closed");
        assert!(
            err.to_string().contains("E_SW_BUILTIN_METADATA_MISMATCH"),
            "expected E_SW_BUILTIN_METADATA_MISMATCH, got: {err}"
        );

        // Also tamper isa_required from avx512bw_zmm_xcr0 -> baseline_x86_64!
        let mut val_isa = serde_json::to_value(&prog).expect("serialize prog");
        val_isa["callees"][0]["isa_required"] = serde_json::json!("baseline_x86_64");
        let tampered_isa_json = serde_json::to_string(&val_isa).expect("serialize tampered isa");
        let err_isa = serde_json::from_str::<StoreWorldSsaProgram>(&tampered_isa_json)
            .expect_err("tampered builtin isa_required MUST reject fail-closed");
        assert!(
            err_isa.to_string().contains("E_SW_BUILTIN_METADATA_MISMATCH"),
            "expected E_SW_BUILTIN_METADATA_MISMATCH, got: {err_isa}"
        );
    }

    #[test]
    fn r13_p1_unified_cross_publisher_lock_and_no_replace_absent() {
        use crate::nssa_call_ir::CalleeStoreLock;

        let dir = std::env::temp_dir().join(format!(
            "noble-r13-cross-lock-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let shared_json = dir.join("shared-index.json");

        // 1. CalleeStoreLock held on `shared-index.json` MUST block StoreWorldStoreLock on the
        //    EXACT same lockfile path (`<canon_dir>/shared-index.json.noble-store.lock`)!
        let scalar_lock = CalleeStoreLock::acquire(&shared_json, 1, Duration::from_millis(1))
            .expect("acquire scalar lock");
        let expected_lock = std::fs::canonicalize(&dir)
            .expect("canon dir")
            .join("shared-index.json.noble-store.lock");
        assert_eq!(scalar_lock.lock_path(), expected_lock.as_path());
        let err_sw = StoreWorldStoreLock::acquire(&shared_json, 2, Duration::from_millis(1))
            .expect_err("StoreWorldStoreLock MUST contend with held CalleeStoreLock");
        assert_eq!(err_sw.code, "E_SW_STORE_LOCK_BUSY");
        drop(scalar_lock);

        // 2. Conversely, StoreWorldStoreLock held on `shared-index.json` MUST block CalleeStoreLock
        //    on the exact same lockfile path!
        let sw_lock = StoreWorldStoreLock::acquire(&shared_json, 1, Duration::from_millis(1))
            .expect("acquire StoreWorld lock");
        assert_eq!(sw_lock.lock_path(), expected_lock.as_path());
        let err_scalar = CalleeStoreLock::acquire(&shared_json, 2, Duration::from_millis(1))
            .expect_err("CalleeStoreLock MUST contend with held StoreWorldStoreLock");
        assert_eq!(err_scalar.code, "E_CALL_STORE_LOCK_BUSY");
        drop(sw_lock);

        // 3. No-replace Absent publish in StoreWorld MUST refuse to overwrite an existing file!
        let store = StoreWorldCalleeStore::new();
        std::fs::write(&shared_json, b"{\"existing\":1}\n").expect("write sentinel");
        let err_nr = store
            .save_to_path_with_blake3(&shared_json, true)
            .expect_err("StoreWorld no-replace hard_link publish MUST fail when dest exists");
        assert_eq!(err_nr.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(
            std::fs::read(&shared_json).expect("read sentinel"),
            b"{\"existing\":1}\n",
            "existing file MUST remain untouched on StoreWorld no-replace refusal"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn r34_p1_a_p1_b_store_world_rejects_builtin_programs_and_enforces_export_provenance() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre writable_const 0 16
fn wire_echo_be(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let prog = parse_store_world_ssa(src, &reg).expect("parse ssa prog");
        let rec = make_test_sw_record(&prog, &[0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3]);

        // Genuine `ssa:wire_echo_be` succeeds.
        let mut store = StoreWorldCalleeStore::new();
        store
            .register_record(rec.clone())
            .expect("genuine ssa:wire_echo_be registers cleanly");

        // R34 P1-A: Attempting to insert built-in `"wire_echo_be"` or `"kv_wire_tx"` into
        // `StoreWorldCalleeRecord`/`StoreWorldCalleeStore` MUST fail closed (`E_SW_STORE_INVALID`).
        for forbidden_prog in ["wire_echo_be", "kv_wire_tx"] {
            let mut bad = rec.clone();
            bad.program = forbidden_prog.to_string();
            let err_v = StoreWorldCalleeStore::verify_record_integrity(&bad)
                .expect_err("built-in program MUST be forbidden in StoreWorldCalleeRecord");
            assert_eq!(err_v.code, "E_SW_STORE_INVALID");
            let mut s2 = StoreWorldCalleeStore::new();
            let err_r = s2
                .register_record(bad)
                .expect_err("built-in program MUST be rejected by StoreWorldCalleeStore");
            assert_eq!(err_r.code, "E_SW_STORE_INVALID");
        }

        // R34 P1-B: `independent_kernel_verified == export_blake3.is_some()` enforced fail-closed.
        let mut bad_ind_none = rec.clone();
        bad_ind_none.export_blake3 = None;
        assert_eq!(
            StoreWorldCalleeStore::verify_record_integrity(&bad_ind_none)
                .expect_err("ind=true with export=None must fail")
                .code,
            "E_SW_STORE_INVALID"
        );
        let mut bad_false_some = rec.clone();
        bad_false_some.independent_kernel_verified = false;
        assert_eq!(
            StoreWorldCalleeStore::verify_record_integrity(&bad_false_some)
                .expect_err("ind=false with export=Some must fail")
                .code,
            "E_SW_STORE_INVALID"
        );
        let mut ok_false_none = rec.clone();
        ok_false_none.independent_kernel_verified = false;
        ok_false_none.export_blake3 = None;
        StoreWorldCalleeStore::verify_record_integrity(&ok_false_none)
            .expect("ind=false with export=None passes");

        // R34 P2-1: Omitting `"export_blake3"` key in JSON store file MUST fail closed!
        let dir = std::env::temp_dir().join(format!(
            "noble-r34-sw-missing-export-key-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = StoreWorldCalleeStoreFile {
            schema: STORE_WORLD_CALLEE_STORE_SCHEMA.to_string(),
            callees: vec![ok_false_none],
        };
        let mut json_val = serde_json::to_value(&file).unwrap();
        json_val["callees"][0]
            .as_object_mut()
            .unwrap()
            .remove("export_blake3");
        let store_json = dir.join(STORE_WORLD_CALLEE_STORE_FILENAME);
        std::fs::write(&store_json, serde_json::to_string_pretty(&json_val).unwrap()).unwrap();
        let err_missing_key = StoreWorldCalleeStore::load_from_path(&store_json)
            .expect_err("omitting export_blake3 JSON key MUST fail closed");
        assert_eq!(err_missing_key.code, "E_SW_STORE_INVALID");

        // R35 P2-1: Positional array root, positional array row, and duplicate JSON keys MUST fail closed!
        std::fs::write(
            &store_json,
            format!(r#"["{STORE_WORLD_CALLEE_STORE_SCHEMA}", []]"#),
        )
        .unwrap();
        let err_pos_root = StoreWorldCalleeStore::load_from_path(&store_json)
            .expect_err("positional array root MUST fail closed");
        assert_eq!(err_pos_root.code, "E_SW_STORE_INVALID");

        std::fs::write(
            &store_json,
            format!(
                r#"{{"schema":"{STORE_WORLD_CALLEE_STORE_SCHEMA}","callees":[["positional_row"]]}}"#
            ),
        )
        .unwrap();
        let err_pos_row = StoreWorldCalleeStore::load_from_path(&store_json)
            .expect_err("positional array row MUST fail closed");
        assert_eq!(err_pos_row.code, "E_SW_STORE_INVALID");

        let exp = blake3::hash(b"sw-dup-exp").to_hex().to_string();
        std::fs::write(
            &store_json,
            format!(
                r#"{{"schema":"{STORE_WORLD_CALLEE_STORE_SCHEMA}","callees":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        )
        .unwrap();
        let err_dup = StoreWorldCalleeStore::load_from_path(&store_json)
            .expect_err("duplicate JSON key MUST fail closed");
        assert_eq!(err_dup.code, "E_PCC_DUPLICATE_JSON_KEY");
        let err_dup_dir = StoreWorldCalleeStore::load_from_path_with_blake3(&dir)
            .expect_err("duplicate JSON key via directory loader MUST preserve E_PCC_DUPLICATE_JSON_KEY");
        assert_eq!(err_dup_dir.code, "E_PCC_DUPLICATE_JSON_KEY");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_if_stmt_never_steals_outer_else_across_nested_if_else_if_and_loops() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. Single-branch inner `if` immediately preceding outer `} else {`:
        //    Previously, `parse_if_stmt` consumed inner `}` and then peeked at the outer `} else {`,
        //    greedily stealing the outer `else` branch!
        let nested_single_branch = r#"
fn nested_single(%outer: i64, %inner: i64) -> i64 {
  %res = const 0
  if %outer {
    %res = const 10
    if %inner {
      %res = const 20
    }
  } else {
    %res = const 30
  }
  ret %res
}
"#;
        let prog1 = parse_store_world_ssa(nested_single_branch, &reg)
            .expect("single-branch inner if before outer else MUST parse cleanly");
        let mut mem = BTreeMap::new();
        assert_eq!(eval_store_world_ssa(&prog1, [1, 0, 0, 0], &mut mem).unwrap(), 10);
        assert_eq!(eval_store_world_ssa(&prog1, [1, 1, 0, 0], &mut mem).unwrap(), 20);
        assert_eq!(eval_store_world_ssa(&prog1, [0, 0, 0, 0], &mut mem).unwrap(), 30);
        assert_eq!(eval_store_world_ssa(&prog1, [0, 1, 0, 0], &mut mem).unwrap(), 30);

        // Verify triple-nested single-branch `if` immediately preceding outer `} else {`:
        let triple_single_branch = r#"
fn triple_single(%a: i64, %b: i64, %c: i64) -> i64 {
  %res = const 1
  if %a {
    %res = const 2
    if %b {
      %res = const 3
      if %c {
        %res = const 4
      }
    }
  } else {
    %res = const 99
  }
  ret %res
}
"#;
        let prog_triple = parse_store_world_ssa(triple_single_branch, &reg)
            .expect("triple-nested single-branch if before outer else MUST parse cleanly");
        assert_eq!(eval_store_world_ssa(&prog_triple, [1, 0, 0, 0], &mut mem).unwrap(), 2);
        assert_eq!(eval_store_world_ssa(&prog_triple, [1, 1, 0, 0], &mut mem).unwrap(), 3);
        assert_eq!(eval_store_world_ssa(&prog_triple, [1, 1, 1, 0], &mut mem).unwrap(), 4);
        assert_eq!(eval_store_world_ssa(&prog_triple, [0, 1, 1, 0], &mut mem).unwrap(), 99);

        // 2. Two-branch inner `if ... else ...` nested inside outer `if { ... } else { ... }`:
        let nested_two_branch = r#"
fn nested_two(%outer: i64, %inner: i64) -> i64 {
  if %outer {
    if %inner {
      %res = const 11
    } else {
      %res = const 22
    }
  } else {
    %res = const 33
  }
  ret %res
}
"#;
        let prog2 = parse_store_world_ssa(nested_two_branch, &reg)
            .expect("two-branch inner if inside outer if/else MUST parse cleanly");
        assert_eq!(eval_store_world_ssa(&prog2, [1, 1, 0, 0], &mut mem).unwrap(), 11);
        assert_eq!(eval_store_world_ssa(&prog2, [1, 0, 0, 0], &mut mem).unwrap(), 22);
        assert_eq!(eval_store_world_ssa(&prog2, [0, 1, 0, 0], &mut mem).unwrap(), 33);
        assert_eq!(eval_store_world_ssa(&prog2, [0, 0, 0, 0], &mut mem).unwrap(), 33);

        // 3. `else if` chains (including single-branch inner `if` inside an `else if` branch
        //    and definite-assignment enforcement across the chain):
        let else_if_chain = r#"
fn classify(%a: i64, %b: i64, %c: i64) -> i64 {
  if %a {
    %res = const 100
    if %c {
      %res = const 101
    }
  } else if %b {
    %res = const 200
    if %c {
      %res = const 201
    }
  } else {
    %res = const 300
  }
  ret %res
}
"#;
        let prog3 = parse_store_world_ssa(else_if_chain, &reg)
            .expect("else-if chain with nested single-branch ifs MUST parse cleanly");
        assert_eq!(eval_store_world_ssa(&prog3, [1, 0, 0, 0], &mut mem).unwrap(), 100);
        assert_eq!(eval_store_world_ssa(&prog3, [1, 0, 1, 0], &mut mem).unwrap(), 101);
        assert_eq!(eval_store_world_ssa(&prog3, [0, 1, 0, 0], &mut mem).unwrap(), 200);
        assert_eq!(eval_store_world_ssa(&prog3, [0, 1, 1, 0], &mut mem).unwrap(), 201);
        assert_eq!(eval_store_world_ssa(&prog3, [0, 0, 1, 0], &mut mem).unwrap(), 300);

        // `else if` without terminal `else` must NOT treat branch-local `%res` as definitely assigned:
        let else_if_uninit = r#"
fn uninit_else_if(%a: i64, %b: i64) -> i64 {
  if %a {
    %res = const 1
  } else if %b {
    %res = const 2
  }
  ret %res
}
"#;
        let err_uninit = parse_store_world_ssa(else_if_uninit, &reg)
            .expect_err("else-if without final else must reject uninit var");
        assert_eq!(err_uninit.code, "E_SW_UNINIT_VAR");

        // `else if` condition must NOT see variables defined only inside the preceding `then` branch:
        let else_if_then_leak = r#"
fn leak_cond(%a: i64) -> i64 {
  %res = const 0
  if %a {
    %only_then = const 1
  } else if %only_then {
    %res = const 2
  }
  ret %res
}
"#;
        let err_leak = parse_store_world_ssa(else_if_then_leak, &reg)
            .expect_err("else-if condition must not see then-branch-only variable");
        assert_eq!(err_leak.code, "E_SW_UNINIT_VAR");

        // 4. Loop nesting: `for` + inner single-branch `if` inside outer `if { ... } else { ... }`:
        let loop_and_if_nested = r#"
fn loop_nested(%outer: i64, %n: i64, %flag: i64) -> i64 {
  %acc = const 0
  if %outer {
    for %i in 0..%n {
      %acc = i64.add %acc, 1
      if %flag {
        %acc = i64.add %acc, 10
      }
    }
  } else {
    %acc = const 777
  }
  ret %acc
}
"#;
        let prog4 = parse_store_world_ssa(loop_and_if_nested, &reg)
            .expect("loop containing single-branch if inside outer if/else MUST parse cleanly");
        assert_eq!(eval_store_world_ssa(&prog4, [1, 3, 0, 0], &mut mem).unwrap(), 3);
        assert_eq!(eval_store_world_ssa(&prog4, [1, 3, 1, 0], &mut mem).unwrap(), 33);
        assert_eq!(eval_store_world_ssa(&prog4, [0, 3, 1, 0], &mut mem).unwrap(), 777);

        // Negative controls: `else` attached directly to a `for` loop or repeated `else` MUST fail closed:
        let bad_for_else = r#"
fn bad_for(%n: i64) -> i64 {
  %acc = const 0
  for %i in 0..%n {
    %acc = i64.add %acc, 1
  } else {
    %acc = const 9
  }
  ret %acc
}
"#;
        let err_for_else = parse_store_world_ssa(bad_for_else, &reg)
            .expect_err("`for { ... } else { ... }` must be rejected fail-closed");
        assert_eq!(err_for_else.code, "E_SW_PARSE");

        let bad_double_else = r#"
fn bad_double(%a: i64) -> i64 {
  %acc = const 0
  if %a {
    %acc = const 1
  } else {
    %acc = const 2
  } else {
    %acc = const 3
  }
  ret %acc
}
"#;
        let err_double_else = parse_store_world_ssa(bad_double_else, &reg)
            .expect_err("duplicate `} else {` must be rejected fail-closed");
        assert_eq!(err_double_else.code, "E_SW_PARSE");
    }

    #[test]
    fn for_body_writing_loop_count_or_iterator_is_rejected_at_parse_time() {
        // Audit N5: every backend refuses such loops (E_REGALLOC_LOOP_ALIAS,
        // E_A64_LOWER_UNSUPPORTED_STMT), so the language rejects them too.
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let writes_count = r#"
fn writes_count(%n: i64) -> i64 {
  %acc = const 0
  for %i in 0..%n {
    %n = i64.add %n, 1
    %acc = i64.add %acc, 1
  }
  ret %acc
}
"#;
        assert_eq!(
            parse_store_world_ssa(writes_count, &reg)
                .expect_err("loop body writing the count MUST fail closed")
                .code,
            "E_SW_PARSE"
        );
        let writes_iter = r#"
fn writes_iter(%n: i64) -> i64 {
  %acc = const 0
  for %i in 0..%n {
    %i = const 0
    %acc = i64.add %acc, 1
  }
  ret %acc
}
"#;
        assert_eq!(
            parse_store_world_ssa(writes_iter, &reg)
                .expect_err("loop body writing the iterator MUST fail closed")
                .code,
            "E_SW_PARSE"
        );
        let nested_shadow = r#"
fn nested_shadow(%n: i64) -> i64 {
  %acc = const 0
  for %i in 0..%n {
    for %i in 0..%n {
      %acc = i64.add %acc, 1
    }
  }
  ret %acc
}
"#;
        assert_eq!(
            parse_store_world_ssa(nested_shadow, &reg)
                .expect_err("inner loop reusing the outer iterator writes it and MUST fail closed")
                .code,
            "E_SW_PARSE"
        );
        let reads_only = r#"
fn reads_only(%n: i64) -> i64 {
  %acc = const 0
  for %i in 0..%n {
    %acc = i64.add %acc, %i
  }
  ret %acc
}
"#;
        let prog = parse_store_world_ssa(reads_only, &reg).expect("reading count/iter is fine");
        let mut mem = BTreeMap::new();
        assert_eq!(eval_store_world_ssa(&prog, [4, 0, 0, 0], &mut mem).unwrap(), 6);
    }

    #[test]
    fn break_if_parsing_eval_nested_loops_and_fail_closed_controls() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut mem = BTreeMap::new();

        // 1. Early exit skips post-break tail and remaining iterations, preserving iter value:
        let src_a = r#"
fn find_first(%bound: i64, %target: i64) -> i64 {
  let mut %acc = const 0
  let mut %stopped_at = const 999
  for %i in 0..%bound {
    %hit = i64.eq %i, %target
    if %hit {
      %stopped_at = copy %i
      break_if %hit
    }
    %acc = i64.add %acc, 1
  }
  %res = i64.mul %stopped_at, 1000
  %out = i64.add %res, %acc
  ret %out
}
"#;
        let prog_a = parse_store_world_ssa(src_a, &reg).expect("parse break_if loop");
        // target=3 < bound=20 -> breaks at i=3 before incrementing %acc, so acc=3, stopped_at=3 -> 3003
        assert_eq!(eval_store_world_ssa(&prog_a, [20, 3, 0, 0], &mut mem).unwrap(), 3003);
        // target=0 < bound=20 -> breaks on first iteration, acc=0, stopped_at=0 -> 0
        assert_eq!(eval_store_world_ssa(&prog_a, [20, 0, 0, 0], &mut mem).unwrap(), 0);
        // target=50 >= bound=10 -> never breaks, acc=10, stopped_at=999 -> 999010
        assert_eq!(eval_store_world_ssa(&prog_a, [10, 50, 0, 0], &mut mem).unwrap(), 999_010);

        // 2. Alpha-invariance under fn/var renaming and comments:
        let src_b = r#"
// renamed copy
fn renamed_find(%n: i64, %k: i64) -> i64 {
  let mut %s = const 0
  let mut %at = const 999
  for %j in 0..%n {
    %eq = i64.eq %j, %k
    if %eq {
      %at = copy %j
      break_if %eq
    }
    %s = i64.add %s, 1
  }
  %hi = i64.mul %at, 1000
  %ans = i64.add %hi, %s
  ret %ans
}
"#;
        let prog_b = parse_store_world_ssa(src_b, &reg).expect("parse renamed break_if");
        assert_eq!(prog_a.ssa_blake3(), prog_b.ssa_blake3());
        assert_eq!(
            compute_portable_store_world_prog_blake3(&prog_a).unwrap(),
            compute_portable_store_world_prog_blake3(&prog_b).unwrap()
        );

        // 3. Nested loops: inner break_if exits ONLY the innermost loop!
        let nested_src = r#"
fn nested_break(%outer_n: i64, %inner_n: i64, %stop: i64) -> i64 {
  let mut %total = const 0
  for %o in 0..%outer_n {
    for %i in 0..%inner_n {
      %done = i64.eq %i, %stop
      break_if %done
      %total = i64.add %total, 1
    }
    %total = i64.add %total, 100
  }
  ret %total
}
"#;
        let nested_prog = parse_store_world_ssa(nested_src, &reg).expect("parse nested break_if");
        // outer=3, inner=10, stop=2 -> each outer iter runs inner twice (+2) then +100 => 3 * 102 = 306
        assert_eq!(eval_store_world_ssa(&nested_prog, [3, 10, 2, 0], &mut mem).unwrap(), 306);

        // 4. Fail-closed: break_if outside any `for` loop (top-level and inside top-level `if`)
        let outside_top = r#"
fn bad_top(%c: i64) -> i64 {
  break_if %c
  ret %c
}
"#;
        assert_eq!(
            parse_store_world_ssa(outside_top, &reg)
                .expect_err("top-level break_if MUST fail closed")
                .code,
            "E_SW_BREAK_OUTSIDE_LOOP"
        );
        let outside_if = r#"
fn bad_if(%c: i64) -> i64 {
  if %c {
    break_if %c
  }
  ret %c
}
"#;
        assert_eq!(
            parse_store_world_ssa(outside_if, &reg)
                .expect_err("break_if in top-level if MUST fail closed")
                .code,
            "E_SW_BREAK_OUTSIDE_LOOP"
        );

        // 5. Fail-closed deserialization (`TryFrom<RawStoreWorldSsaProgram>`): forged BreakIf outside loop!
        let forged_body = StoreWorldStmt::BreakIf { cond_slot: 0 };
        let forged_hash = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity: 1,
            num_slots: 4,
            frame_bytes: 32,
            ret_slot: 0,
            body: &forged_body,
            entry_pre: &StoreWorldEntryPre::default(),
            callees: &[],
            sw_callees: &[],
            sw_imports: &[],
        })
        .unwrap();
        let forged_json = serde_json::json!({
            "fn_name": "forged_break",
            "arity": 1,
            "num_slots": 4,
            "frame_bytes": 32,
            "body": forged_body,
            "ret_slot": 0,
            "entry_pre": StoreWorldEntryPre::default(),
            "callees": [],
            "sw_callees": [],
            "sw_imports": [],
            "ssa_blake3": forged_hash
        });
        let forged_err = serde_json::from_value::<StoreWorldSsaProgram>(forged_json)
            .expect_err("deserialized top-level BreakIf MUST fail closed");
        assert!(forged_err.to_string().contains("E_SW_BREAK_OUTSIDE_LOOP"));

        // 6. Definite assignment (`CheckedDefInit`):
        // (a) Uninitialized condition operand rejected:
        let uninit_cond = r#"
fn bad_cond(%n: i64) -> i64 {
  for %i in 0..%n {
    break_if %never_defined
  }
  ret %n
}
"#;
        assert_eq!(
            parse_store_world_ssa(uninit_cond, &reg)
                .expect_err("uninit break_if cond MUST fail closed")
                .code,
            "E_SW_UNINIT_VAR"
        );
        // (b) Post-break assignment inside `for` loop is NOT definite after loop:
        let post_loop_uninit = r#"
fn bad_post_loop(%n: i64, %c: i64) -> i64 {
  for %i in 0..%n {
    break_if %c
    %post = const 7
  }
  ret %post
}
"#;
        assert_eq!(
            parse_store_world_ssa(post_loop_uninit, &reg)
                .expect_err("post-break assignment inside loop MUST NOT be definite after loop")
                .code,
            "E_SW_UNINIT_VAR"
        );
        // (c) `break_if` in `then` branch does NOT make missing assignment definite at `if` join:
        let if_branch_uninit = r#"
fn bad_if_break(%n: i64, %flag: i64, %c: i64) -> i64 {
  let mut %out = const 0
  for %i in 0..%n {
    if %flag {
      break_if %c
    } else {
      %x = const 5
    }
    %out = copy %x
  }
  ret %out
}
"#;
        assert_eq!(
            parse_store_world_ssa(if_branch_uninit, &reg)
                .expect_err("break_if in then-branch MUST NOT make else-only var definite")
                .code,
            "E_SW_UNINIT_VAR"
        );
    }

    #[cfg(feature = "experimental-vcgen-annotations")]
    #[test]
    fn post_and_inv_annotations_parse_preserve_hash_and_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let plain = include_str!("../../../fixtures/pilot/mem_fill.nssa");
        let annotated = include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");

        let p_plain = parse_store_world_ssa(plain, &reg).expect("parse plain mem_fill.nssa");
        let p_ann = parse_store_world_ssa(annotated, &reg).expect("parse mem_fill_annotated.nssa");
        let ast_ann = noble_ssa_ast::parse_store_world_ssa(annotated).expect("parse via noble-ssa-ast");

        assert_eq!(p_plain.ssa_blake3(), p_ann.ssa_blake3());
        assert_eq!(p_ann.ssa_blake3(), ast_ann.ssa_blake3());
        assert_eq!(p_ann.postconditions(), ast_ann.postconditions());
        assert_eq!(p_ann.loop_invariants(), ast_ann.loop_invariants());
        assert_eq!(p_ann.postconditions().len(), 3);
        assert_eq!(p_ann.loop_invariants().len(), 3);

        // Fail-closed negative controls through noble_ssa parser:
        let bad_inv_ret = "fn f(%n: i64) -> i64 {\n  @inv ret == %n\n  for %i in 0..%n {\n  }\n  ret %n\n}\n";
        assert_eq!(
            parse_store_world_ssa(bad_inv_ret, &reg).expect_err("ret in @inv").code,
            "E_SW_SPEC_INVALID_RET"
        );
        let orphan_inv = "fn f(%n: i64) -> i64 {\n  @inv %n <= 10\n  ret %n\n}\n";
        assert_eq!(
            parse_store_world_ssa(orphan_inv, &reg).expect_err("orphan @inv").code,
            "E_SW_ORPHAN_INV"
        );
        let misplaced_post = "fn f(%n: i64) -> i64 {\n  @post ret == %n\n  ret %n\n}\n";
        assert_eq!(
            parse_store_world_ssa(misplaced_post, &reg).expect_err("misplaced @post").code,
            "E_SW_SPEC_MISPLACED"
        );
        let bad_var = "@post ret == %ghost\nfn f(%n: i64) -> i64 {\n  ret %n\n}\n";
        assert_eq!(
            parse_store_world_ssa(bad_var, &reg).expect_err("unknown var in @post").code,
            "E_SW_SPEC_UNKNOWN_VAR"
        );
    }

    #[test]
    fn sysv_six_arg_scalar_parse_eval_and_arity_bounds() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src6 = r#"
fn sum6(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64) -> i64 {
  %s01 = i64.add %a0, %a1
  %s23 = i64.add %a2, %a3
  %s45 = i64.add %a4, %a5
  %s03 = i64.add %s01, %s23
  %tot = i64.add %s03, %s45
  ret %tot
}
"#;
        let prog = parse_store_world_ssa(src6, &reg).expect("parse 6-arg scalar kernel");
        assert_eq!(prog.arity(), 6);
        assert!(prog.num_slots() >= 6);
        let mut mem = BTreeMap::new();
        let got = eval_store_world_ssa_args(&prog, &[1, 2, 4, 8, 16, 32], &mut mem)
            .expect("eval 6-arg kernel");
        assert_eq!(got, 63);

        // Passing fewer arguments than arity must fail closed.
        let err_short = eval_store_world_ssa_args(&prog, &[1, 2, 3, 4], &mut mem)
            .expect_err("4 args for 6-arg kernel must fail");
        assert_eq!(err_short.code, "E_SW_EVAL");

        // 7 parameters exceeds System V 6-register integer ABI and must fail closed.
        let src7 = "fn too_many(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64, %a6: i64) -> i64 {\n  ret %a0\n}\n";
        let err7 = parse_store_world_ssa(src7, &reg).expect_err("7 params must fail closed");
        assert_eq!(err7.code, "E_SW_PARSE");
    }

    #[test]
    fn eval_store_world_ssa_does_not_seed_slots_past_program_arity() {
        // Construct a 1-arg program whose body reads slot 2 (a non-argument slot).
        // Passing 4 values to `eval_store_world_ssa` must zero slots `arity..num_slots`
        // rather than leaking `args[2]` / `args[3]` into non-argument slots.
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src1 = r#"
fn one_arg(%a0: i64) -> i64 {
  let mut %x = 0
  %x = i64.add %a0, %x
  ret %x
}
"#;
        let mut prog = parse_store_world_ssa(src1, &reg).expect("parse 1-arg program");
        assert_eq!(prog.arity(), 1);
        assert!(prog.num_slots() >= 4);
        // Point ret_slot directly to slot 2 (an uninitialized non-arg slot, >= arity=1)
        // and replace body with Nop so we directly observe initial slot 2 value.
        prog.body = StoreWorldStmt::Nop;
        prog.ret_slot = 2;
        let mut mem = BTreeMap::new();
        let got = eval_store_world_ssa(&prog, [0x11, 0x22, 0xDEAD_BEEF, 0xCAFE_BABE], &mut mem)
            .expect("eval 1-arg program with 4-arg wrapper");
        assert_eq!(
            got, 0,
            "non-argument slot 2 must be zero-initialized even when extra args are passed"
        );
    }
}
