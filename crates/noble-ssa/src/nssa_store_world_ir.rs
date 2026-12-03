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
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
use crate::nssa_call_ir::{
    BuiltinCalleeKind, CallError, CalleeRecord, CalleeRegistry, IsaRequirement, LoadWidth,
    ResolvedCallee, ScalarBinOp,
};
use crate::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

/// Canonical domain tag for alpha-normalized `StoreWorld` SSA BLAKE3 identity.
pub const STORE_WORLD_SSA_DOMAIN: &str = "noble-pcc-store-world-ssa/v1";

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
        callee_hash: String,
        args: Vec<usize>,
    },
    /// Compositional call to a certified mutable `StoreWorld` callee (`NSSA-2C`, `.callSW`).
    CallSW {
        dst: usize,
        callee_idx: usize,
        callee_hash: String,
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
    Pair(Box<StoreWorldStmt>, Box<StoreWorldStmt>),
}

impl StoreWorldStmt {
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
            | Self::CallSW { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => 1 + then_body.stmt_count() + else_body.stmt_count(),
            Self::ForLoop { body, .. } => 1 + body.stmt_count(),
            Self::Pair(a, b) => a.stmt_count() + b.stmt_count(),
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
            } => then_body.call_count() + else_body.call_count(),
            Self::ForLoop { body, .. } => body.call_count(),
            Self::Pair(a, b) => a.call_count() + b.call_count(),
            _ => 0,
        }
    }

    /// Compute `swMaxCalleeCallStack` matching `X86_64StoreWorldSem.swMaxCalleeCallStack`
    /// across both built-in callees and certified mutable `StoreWorld` callees.
    pub fn max_callee_call_stack_with_sw(
        &self,
        callees: &[ResolvedCallee],
        sw_callees: &[ResolvedStoreWorldCallee],
    ) -> usize {
        match self {
            Self::Nop
            | Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::LoadBE { .. }
            | Self::Store { .. }
            | Self::StoreBE { .. } => 0,
            Self::Call { callee_idx, .. } => callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| 8 + c.effective_stack_bytes())
                .unwrap_or(0),
            Self::CallSW { callee_idx, .. } => sw_callees
                .iter()
                .find(|c| c.callee_idx == *callee_idx)
                .map(|c| 8 + c.static_stack_bytes)
                .unwrap_or(0),
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => then_body
                .max_callee_call_stack_with_sw(callees, sw_callees)
                .max(else_body.max_callee_call_stack_with_sw(callees, sw_callees)),
            Self::ForLoop { body, .. } => body.max_callee_call_stack_with_sw(callees, sw_callees),
            Self::Pair(a, b) => a
                .max_callee_call_stack_with_sw(callees, sw_callees)
                .max(b.max_callee_call_stack_with_sw(callees, sw_callees)),
        }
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
            let left = seq_sw_stmts_fuel(fuel - 1, &stmts[..mid]);
            let right = seq_sw_stmts_fuel(fuel - 1, &stmts[mid..]);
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
            _ => Err(CallError::new(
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
    #[serde(default)]
    pub readable_const: Vec<(usize, u64)>,
    #[serde(default)]
    pub writable_const: Vec<(usize, u64)>,
    #[serde(default)]
    pub readable_slices: Vec<(usize, usize, u64)>,
    #[serde(default)]
    pub writable_tables: Vec<WritableTableExtent>,
    #[serde(default)]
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

/// Resolved certified mutable `StoreWorld` callee bound at a specific index in the unified
/// `swLinkedCallees` link table (`NSSA-2C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedStoreWorldCallee {
    pub callee_idx: usize,
    pub canonical_name: String,
    pub depth: usize,
    pub arity: usize,
    pub frame_bytes: usize,
    pub static_stack_bytes: usize,
    #[serde(default)]
    pub isa_required: IsaRequirement,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub text_bytes: Vec<u8>,
    pub entry_pre: StoreWorldEntryPre,
    pub lean_module: String,
    pub lean_callee_fn: String,
    pub lean_contract_theorem: String,
    pub lean_frame_theorem: String,
    pub lean_resource_theorem: String,
    pub parsed_prog: Box<StoreWorldSsaProgram>,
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
            Self::StoreWorld(c) => &c.ssa_blake3,
        }
    }

    pub fn raw_text_blake3(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.raw_text_blake3,
            Self::StoreWorld(c) => &c.raw_text_blake3,
        }
    }

    pub fn text_blake3(&self) -> &'a str {
        match self {
            Self::Builtin(c) => &c.text_blake3,
            Self::StoreWorld(c) => &c.text_blake3,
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
        #[serde(default, skip_serializing_if = "Option::is_none")]
        olean_dir: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        olean_blake3: Option<String>,
        parsed_prog: Box<StoreWorldSsaProgram>,
    },
}

/// Content-addressed certified mutable `StoreWorld` callee record (`NSSA-2C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeRecord {
    pub origin: StoreWorldCalleeOrigin,
    pub canonical_name: String,
    pub depth: usize,
    pub arity: usize,
    pub frame_bytes: usize,
    pub static_stack_bytes: usize,
    #[serde(default)]
    pub isa_required: IsaRequirement,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub text_bytes: Vec<u8>,
    pub text_hex: String,
    pub entry_pre: StoreWorldEntryPre,
    pub independent_kernel_verified: bool,
    pub trust_model: String,
    pub semantics_closure_blake3: String,
    #[serde(default)]
    pub dependency_sw_hashes: Vec<String>,
}

/// On-disk JSON store file for certified mutable `StoreWorld` callees (`NSSA-2C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeStoreFile {
    pub schema: String,
    pub callees: Vec<StoreWorldCalleeRecord>,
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

    /// Compute the immutable contract-and-implementation identity key for a `StoreWorldCalleeRecord`.
    pub fn record_identity_key(rec: &StoreWorldCalleeRecord) -> String {
        let mut buf = Vec::with_capacity(256);
        buf.extend_from_slice(rec.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.raw_text_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(rec.semantics_closure_blake3.as_bytes());
        buf.push(0);
        blake3_domain(STORE_WORLD_RECORD_IDENTITY_DOMAIN, &buf)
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
            canonical_name,
            depth,
            arity,
            frame_bytes,
            static_stack_bytes,
            isa_required,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            text_hex,
            entry_pre,
            independent_kernel_verified,
            trust_model,
            semantics_closure_blake3,
            dependency_sw_hashes,
        } = rec;

        if canonical_name.trim().is_empty() {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                "StoreWorld callee record has empty canonical_name",
            ));
        }
        if *arity == 0 || *arity > 4 {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` arity {arity} outside 1..=4"),
            ));
        }
        if !frame_bytes.is_multiple_of(16) || *frame_bytes < 32 {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!("StoreWorld callee `{canonical_name}` has invalid frame_bytes {frame_bytes}"),
            ));
        }
        if *static_stack_bytes < 8 + *frame_bytes {
            return Err(CallError::new(
                "E_SW_STORE_INVALID",
                format!(
                    "StoreWorld callee `{canonical_name}` static_stack_bytes ({static_stack_bytes}) < 8 + frame_bytes ({})",
                    8 + *frame_bytes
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
        if actual_raw != *raw_text_blake3 {
            return Err(CallError::new(
                "E_SW_STORE_HASH_MISMATCH",
                format!(
                    "StoreWorld callee `{canonical_name}` raw_text_blake3 mismatch (recorded={raw_text_blake3}, actual={actual_raw})"
                ),
            ));
        }
        let actual_text_b3 = hash_pcc_text_bytes(text_bytes);
        if actual_text_b3 != *text_blake3 {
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
                parsed_prog,
            } => {
                if *depth == 0 || *origin_depth != *depth {
                    return Err(CallError::new(
                        "E_SW_STORE_INVALID",
                        format!(
                            "StoreWorld callee `{canonical_name}` depth mismatch (record={depth}, origin={origin_depth})"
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
                let recomputed_ssa = compute_store_world_ssa_blake3(
                    parsed_prog.num_slots(),
                    parsed_prog.frame_bytes(),
                    parsed_prog.ret_slot(),
                    parsed_prog.body(),
                    parsed_prog.entry_pre(),
                    parsed_prog.callees(),
                    parsed_prog.sw_callees(),
                );
                if parsed_prog.ssa_blake3() != *ssa_blake3 || recomputed_ssa != *ssa_blake3 {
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
                    .map(|c| c.raw_text_blake3.clone())
                    .collect();
                if *dependency_sw_hashes != expected_deps {
                    return Err(CallError::new(
                        "E_SW_STORE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{canonical_name}` dependency_sw_hashes disagrees with parsed_prog.sw_callees"
                        ),
                    ));
                }
                let _ = (
                    olean_dir,
                    olean_blake3,
                    independent_kernel_verified,
                    trust_model,
                    semantics_closure_blake3,
                );
            }
        }
        Ok(())
    }

    pub fn register_record(&mut self, record: StoreWorldCalleeRecord) -> Result<(), CallError> {
        Self::verify_record_integrity(&record)?;
        let id_key = Self::record_identity_key(&record);
        if let Some(&idx) = self.by_identity.get(&id_key) {
            let existing = &self.records[idx];
            if existing == &record {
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
    /// store is itself admitted in the store with matching `(ssa_blake3, raw_text_blake3, entry_pre)`.
    pub fn verify_recursive_dependencies(&self) -> Result<(), CallError> {
        for rec in &self.records {
            let StoreWorldCalleeOrigin::CertifiedStoreWorld { parsed_prog, .. } = &rec.origin else {
                continue;
            };
            for child in parsed_prog.sw_callees() {
                let matched = self.records.iter().any(|cand| {
                    cand.ssa_blake3 == child.ssa_blake3
                        && cand.raw_text_blake3 == child.raw_text_blake3
                        && cand.entry_pre == child.entry_pre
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

    /// Load a `StoreWorldCalleeStore` from disk (`--callee-store <dir_or_json>`), rejecting
    /// symlinks, invalid schemas, disk-smuggled `Builtin` origins (`E_SW_STORE_BUILTIN_FORBIDDEN`),
    /// tampered hashes, unvalidated ASTs, and dangling child callee dependencies fail-closed.
    pub fn load_from_path(path: &Path) -> Result<Self, CallError> {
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
        let file: StoreWorldCalleeStoreFile = serde_json::from_str(&raw).map_err(|e| {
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
        Ok(store)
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

    /// Atomically persist all certified `StoreWorld` callee records to disk via temp file + rename.
    pub fn save_to_path(&self, path: &Path) -> Result<(), CallError> {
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
        let tmp_path = root_dir.join(format!(
            ".{STORE_WORLD_CALLEE_STORE_FILENAME}.tmp.{}",
            std::process::id()
        ));
        std::fs::write(&tmp_path, format!("{json}\n")).map_err(|e| {
            let _ = std::fs::remove_file(&tmp_path);
            CallError::new(
                "E_SW_STORE_IO",
                format!("failed writing StoreWorld store tmp {}: {e}", tmp_path.display()),
            )
        })?;
        std::fs::rename(&tmp_path, &store_json).map_err(|e| {
            let _ = std::fs::remove_file(&tmp_path);
            CallError::new(
                "E_SW_STORE_IO",
                format!("failed publishing StoreWorld store {}: {e}", store_json.display()),
            )
        })?;
        Ok(())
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
                rec.ssa_blake3.starts_with(&q)
                    || rec.raw_text_blake3.starts_with(&q)
                    || rec.text_blake3.starts_with(&q)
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
/// slot-bounds, and canonical `ssa_blake3` validation before minting `CheckedDefInit`.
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
    #[serde(default)]
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    ssa_blake3: String,
}

fn validate_sw_stmt_def_init_and_depth(
    stmt: &StoreWorldStmt,
    num_slots: usize,
    defined: &mut BTreeSet<usize>,
    nesting_depth: usize,
) -> Result<(), CallError> {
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
            callee_idx: _,
            callee_hash: _,
            args,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args,
        } => {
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
                num_slots,
                &mut then_def,
                nesting_depth + 1,
            )?;
            let mut else_def = defined.clone();
            validate_sw_stmt_def_init_and_depth(
                else_body,
                num_slots,
                &mut else_def,
                nesting_depth + 1,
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
                num_slots,
                &mut body_def,
                nesting_depth + 1,
            )?;
            *defined = pre_def;
            Ok(())
        }
        StoreWorldStmt::Pair(a, b) => {
            validate_sw_stmt_def_init_and_depth(a, num_slots, defined, nesting_depth)?;
            validate_sw_stmt_def_init_and_depth(b, num_slots, defined, nesting_depth)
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
            callees,
            sw_callees,
            ssa_blake3,
        } = raw;
        if arity == 0 || arity > 4 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("StoreWorldSsaProgram arity {arity} outside 1..=4"),
            ));
        }
        if num_slots < 4 || ret_slot >= num_slots {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("invalid slot layout num_slots={num_slots}, ret_slot={ret_slot}"),
            ));
        }
        if !frame_bytes.is_multiple_of(16) || frame_bytes < num_slots * 8 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("invalid frame_bytes={frame_bytes} for num_slots={num_slots}"),
            ));
        }
        let mut defined: BTreeSet<usize> = (0..arity).collect();
        validate_sw_stmt_def_init_and_depth(&body, num_slots, &mut defined, 0)?;
        if !defined.contains(&ret_slot) {
            return Err(CallError::new(
                "E_SW_UNINIT_VAR",
                format!("return slot {ret_slot} is not definitely assigned"),
            ));
        }
        let recomputed = compute_store_world_ssa_blake3(
            num_slots,
            frame_bytes,
            ret_slot,
            &body,
            &entry_pre,
            &callees,
            &sw_callees,
        );
        if recomputed != ssa_blake3 {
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
            callees,
            sw_callees,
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
    callees: Vec<ResolvedCallee>,
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    ssa_blake3: String,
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

    pub fn callees(&self) -> &[ResolvedCallee] {
        &self.callees
    }

    pub fn sw_callees(&self) -> &[ResolvedStoreWorldCallee] {
        &self.sw_callees
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.ssa_blake3
    }

    /// Exact statically computed stack bound (bytes), mirroring `X86_64StoreWorldSem.swStaticStackBound`.
    pub fn static_stack_bound_bytes(&self) -> usize {
        8 + self.frame_bytes
            + self
                .body
                .max_callee_call_stack_with_sw(&self.callees, &self.sw_callees)
    }

    /// Compositional depth (`1` for leaf StoreWorld calling only built-ins/none; `1 + max(callee.depth)`).
    pub fn depth(&self) -> usize {
        1 + self.sw_callees.iter().map(|c| c.depth).max().unwrap_or(0)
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
        builtin_max.max(sw_max)
    }

    /// Return all callees (both built-in and certified `StoreWorld`) ordered strictly by `callee_idx`.
    pub fn unified_link_callees(&self) -> Vec<UnifiedStoreWorldCallee<'_>> {
        let mut all = Vec::with_capacity(self.callees.len() + self.sw_callees.len());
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

fn encode_sw_stmt_canonical(stmt: &StoreWorldStmt, out: &mut Vec<u8>) {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*src as u32).to_le_bytes());
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*lhs as u32).to_le_bytes());
            out.extend_from_slice(&(*rhs as u32).to_le_bytes());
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
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*base as u32).to_le_bytes());
            out.extend_from_slice(&(*idx as u32).to_le_bytes());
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
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*base as u32).to_le_bytes());
            out.extend_from_slice(&(*idx as u32).to_le_bytes());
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
            out.extend_from_slice(&(*base as u32).to_le_bytes());
            out.extend_from_slice(&(*idx as u32).to_le_bytes());
            out.extend_from_slice(&(*val as u32).to_le_bytes());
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
            out.extend_from_slice(&(*base as u32).to_le_bytes());
            out.extend_from_slice(&(*idx as u32).to_le_bytes());
            out.extend_from_slice(&(*val as u32).to_le_bytes());
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(8);
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*callee_idx as u32).to_le_bytes());
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            out.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for &a in args {
                out.extend_from_slice(&(a as u32).to_le_bytes());
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(12);
            out.extend_from_slice(&(*dst as u32).to_le_bytes());
            out.extend_from_slice(&(*callee_idx as u32).to_le_bytes());
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            out.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for &a in args {
                out.extend_from_slice(&(a as u32).to_le_bytes());
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(9);
            out.extend_from_slice(&(*cond as u32).to_le_bytes());
            encode_sw_stmt_canonical(then_body, out);
            encode_sw_stmt_canonical(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(10);
            out.extend_from_slice(&(*count_slot as u32).to_le_bytes());
            out.extend_from_slice(&(*iter_slot as u32).to_le_bytes());
            encode_sw_stmt_canonical(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_sw_stmt_canonical(a, out);
            encode_sw_stmt_canonical(b, out);
        }
    }
}

/// Compute canonical alpha-normalized BLAKE3 (`noble-pcc-store-world-ssa/v1`) over slot-indexed
/// AST + `entry_pre` + resolved built-in & StoreWorld callee hashes (100% invariant to var/fn
/// renaming & comments).
pub fn compute_store_world_ssa_blake3(
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: &StoreWorldStmt,
    entry_pre: &StoreWorldEntryPre,
    callees: &[ResolvedCallee],
    sw_callees: &[ResolvedStoreWorldCallee],
) -> String {
    let mut buf = Vec::with_capacity(512);
    buf.extend_from_slice(&(num_slots as u32).to_le_bytes());
    buf.extend_from_slice(&(frame_bytes as u32).to_le_bytes());
    buf.extend_from_slice(&(ret_slot as u32).to_le_bytes());

    buf.push(u8::from(entry_pre.has_world_token));
    buf.extend_from_slice(&(entry_pre.readable_const.len() as u32).to_le_bytes());
    for &(a, n) in &entry_pre.readable_const {
        buf.extend_from_slice(&(a as u32).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(entry_pre.writable_const.len() as u32).to_le_bytes());
    for &(a, n) in &entry_pre.writable_const {
        buf.extend_from_slice(&(a as u32).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(entry_pre.readable_slices.len() as u32).to_le_bytes());
    for &(p, l, m) in &entry_pre.readable_slices {
        buf.extend_from_slice(&(p as u32).to_le_bytes());
        buf.extend_from_slice(&(l as u32).to_le_bytes());
        buf.extend_from_slice(&m.to_le_bytes());
    }
    buf.extend_from_slice(&(entry_pre.writable_tables.len() as u32).to_le_bytes());
    for t in &entry_pre.writable_tables {
        buf.extend_from_slice(&(t.ptr_arg as u32).to_le_bytes());
        buf.extend_from_slice(&(t.cap_arg as u32).to_le_bytes());
        buf.extend_from_slice(&t.elem_stride.to_le_bytes());
        buf.extend_from_slice(&t.max_cap.to_le_bytes());
    }
    buf.extend_from_slice(&(entry_pre.arg_bounds.len() as u32).to_le_bytes());
    for &(a, lo, hi) in &entry_pre.arg_bounds {
        buf.extend_from_slice(&(a as u32).to_le_bytes());
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }

    buf.extend_from_slice(&(callees.len() as u32).to_le_bytes());
    for c in callees {
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }

    if !sw_callees.is_empty() {
        buf.push(0xFE);
        buf.extend_from_slice(&(sw_callees.len() as u32).to_le_bytes());
        for c in sw_callees {
            buf.extend_from_slice(&(c.callee_idx as u32).to_le_bytes());
            buf.extend_from_slice(c.ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(c.raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }

    encode_sw_stmt_canonical(body, &mut buf);
    blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf)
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
        parsed_prog,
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
        parsed_prog: parsed_prog.clone(),
    })
}

struct SwParser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    sw_store: Option<&'a StoreWorldCalleeStore>,
    entry_pre: StoreWorldEntryPre,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    nesting_depth: usize,
    next_slot: usize,
    callees: Vec<ResolvedCallee>,
    sw_callees: Vec<ResolvedStoreWorldCallee>,
    callee_by_hash: BTreeMap<String, usize>,
    sw_callee_by_hash: BTreeMap<(String, String), usize>,
}

impl<'a> SwParser<'a> {
    fn new(
        src: &str,
        registry: &'a CalleeRegistry,
        sw_store: Option<&'a StoreWorldCalleeStore>,
    ) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_comment(raw).trim();
            if !clean.is_empty() {
                lines.push((idx + 1, clean.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            sw_store,
            entry_pre: StoreWorldEntryPre::default(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            nesting_depth: 0,
            next_slot: 4, // slots 0..3 reserved for System V args (rdi, rsi, rdx, rcx)
            callees: Vec::new(),
            sw_callees: Vec::new(),
            callee_by_hash: BTreeMap::new(),
            sw_callee_by_hash: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        self.callees.len() + self.sw_callees.len()
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name, line_no)?;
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
    ) -> Result<(usize, String), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        if let Some(&idx) = self.callee_by_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, rec.raw_text_blake3.clone()));
        }
        let idx = self.next_unified_callee_idx();
        self.callees.push(resolved_callee_from_record(idx, rec));
        self.callee_by_hash.insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, rec.raw_text_blake3.clone()))
    }

    fn resolve_sw_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
        line_no: usize,
    ) -> Result<(usize, String), CallError> {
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
        let key = (rec.ssa_blake3.clone(), rec.raw_text_blake3.clone());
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
            let v = parse_u64_imm(tok, line_no)? as usize;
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
        let fn_name = validate_ident(&rest[..open_paren], line_no)?;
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
            let vname = validate_var_name(name, line_no)?;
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
        let frame_bytes = (num_slots * 8).div_ceil(16) * 16;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_store_world_ssa_blake3(
            num_slots,
            frame_bytes,
            ret_slot,
            &body,
            &entry_pre,
            &self.callees,
            &self.sw_callees,
        );

        Ok(StoreWorldSsaProgram {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre,
            callees: self.callees.clone(),
            sw_callees: self.sw_callees.clone(),
            ssa_blake3,
            def_init_checked: CheckedDefInit(()),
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
        let hash_selector = hash_selector.trim();

        let args_str = call_expr[open + 1..close].trim();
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
        if close < open || !call_expr[close + 1..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call_sw expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            CallError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call_sw target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let hash_selector = hash_selector.trim();

        let args_str = call_expr[open + 1..close].trim();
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
        self.nesting_depth += 1;
        let then_res = self.parse_block(false);
        let (then_stmts, _) = match then_res {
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
                let else_res = self.parse_block(false);
                let (else_stmts, _) = match else_res {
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
        let body_res = self.parse_block(false);
        self.nesting_depth -= 1;
        let (body_stmts, _) = body_res?;
        // Restore pre-loop defined set (sound for 0-trip loops).
        self.defined = pre_defined;
        Ok(StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(body_stmts)),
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
    let mut parser = SwParser::new(src, registry, sw_store);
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
        v |= b << (8 * i);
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
    for i in 0..n {
        let b = ((val >> (8 * i)) & 0xff) as u8;
        mem.insert(addr.wrapping_add(i as u64), b);
    }
}

fn mem_write_be(mem: &mut BTreeMap<u64, u8>, addr: u64, width: StoreWidth, val: u64) {
    let n = width.byte_len();
    for i in 0..n {
        let shift = 8 * (n - 1 - i);
        let b = ((val >> shift) & 0xff) as u8;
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
        _ => Err(CallError::new(
            "E_SW_EVAL",
            format!(
                "eval_store_world_ssa does not support callee `{}`",
                callee.canonical_name
            ),
        )),
    }
}

fn eval_sw_stmt(
    stmt: &StoreWorldStmt,
    callees: &[ResolvedCallee],
    sw_callees: &[ResolvedStoreWorldCallee],
    slots: &mut [u64],
    mem: &mut BTreeMap<u64, u8>,
    call_depth: usize,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(()),
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(())
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(())
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
            Ok(())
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
            Ok(())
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
            Ok(())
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
            Ok(())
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
            Ok(())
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
            Ok(())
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
            let mut call_args = [0u64; 4];
            for (i, &s) in args.iter().take(4).enumerate() {
                call_args[i] = slots[s];
            }
            slots[*dst] = eval_store_world_ssa_depth(
                &sw_callee.parsed_prog,
                call_args,
                mem,
                call_depth + 1,
            )?;
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_sw_stmt(then_body, callees, sw_callees, slots, mem, call_depth)
            } else {
                eval_sw_stmt(else_body, callees, sw_callees, slots, mem, call_depth)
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
                eval_sw_stmt(body, callees, sw_callees, slots, mem, call_depth)?;
                slots[*iter_slot] = i.wrapping_add(1);
            }
            Ok(())
        }
        StoreWorldStmt::Pair(a, b) => {
            eval_sw_stmt(a, callees, sw_callees, slots, mem, call_depth)?;
            eval_sw_stmt(b, callees, sw_callees, slots, mem, call_depth)
        }
    }
}

fn eval_store_world_ssa_depth(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
    call_depth: usize,
) -> Result<u64, CallError> {
    if prog.num_slots < 4 || prog.ret_slot >= prog.num_slots {
        return Err(CallError::new(
            "E_SW_EVAL",
            format!(
                "invalid slot layout (num_slots={}, ret_slot={})",
                prog.num_slots, prog.ret_slot
            ),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots];
    slots[0..4].copy_from_slice(&args);
    eval_sw_stmt(
        &prog.body,
        &prog.callees,
        &prog.sw_callees,
        &mut slots,
        mem,
        call_depth,
    )?;
    Ok(slots[prog.ret_slot])
}

/// Pure Rust reference evaluator mirroring `X86_64StoreWorldSem.evalStoreWorldProg`.
pub fn eval_store_world_ssa(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
) -> Result<u64, CallError> {
    eval_store_world_ssa_depth(prog, args, mem, 0)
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
                parsed_prog: Box::new(prog.clone()),
            },
            canonical_name: prog.fn_name.clone(),
            depth: prog.depth(),
            arity: prog.arity,
            frame_bytes: prog.frame_bytes,
            static_stack_bytes: prog.static_stack_bound_bytes(),
            isa_required: prog.derived_isa_required(),
            ssa_blake3: prog.ssa_blake3.clone(),
            raw_text_blake3: raw_b3,
            text_blake3: text_b3,
            text_bytes: fake_bytes.to_vec(),
            text_hex: bytes_to_hex(fake_bytes),
            entry_pre: prog.entry_pre.clone(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            semantics_closure_blake3: "aa".repeat(32),
            dependency_sw_hashes: prog
                .sw_callees
                .iter()
                .map(|c| c.raw_text_blake3.clone())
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
        store.save_to_path(&tmp_dir).expect("save store");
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
        let out = eval_store_world_ssa(&outer_prog, [0x3000, 25, 0, 0], &mut mem)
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
}
