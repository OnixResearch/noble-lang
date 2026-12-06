#![forbid(unsafe_code)]
//! Round 5 Track 1: TRUSTED Consumer-Owned Register-Allocated `StoreWorld` Proof-Carrying Code
//! Verifier (`noble-pcc verify-store-world-regalloc-pcc`).
//!
//! **Strict TCB Architecture (`AGENTS.md §3`):**
//! - `crates/noble-pcc` has **EXCLUSIVE** ownership of Lean theorem statement generation and
//!   ELF64 acceptance (`noble-lower` NEVER emits Lean source or proof tactics, and `noble-pcc`
//!   NEVER depends on or invokes `noble-lower`).
//! - Verification flow (`verify-store-world-regalloc-pcc`):
//!   1. Independently parses `--ssa <FILE.nssa>` via `noble-ssa` (`parse_store_world_ssa`),
//!      rejecting non-leaf programs (`E_PCC_REGALLOC_NON_LEAF`).
//!   2. Strictly parses `--alloc-map <FILE.json>` as data-only JSON (`parse_strict_json_object` +
//!      `#[serde(deny_unknown_fields)]`), exhaustively validating every field with ZERO `..`
//!      struct wildcards and independently verifying constant-folded/dead/materialized slot
//!      claims against the parsed `.nssa` AST (`E_PCC_REGALLOC_ALLOC_MAP_INVALID`).
//!   3. Independently extracts loader-view executable `PT_LOAD` (`PF_X`) symbol bytes from
//!      `--elf <FILE.elf>` via `extract_elf_dynamic_symbol_text_loader_view_only`.
//!   4. Emits a consumer-owned Lean 4.35 proof module importing `X86_64RegAllocSem`, proving
//!      `validateRegAllocProg regallocPlan regallocProg regallocElfBytes = true := rfl` and
//!      instantiating `X86_64RegAllocSem.validateRegAllocProg_sound` directly on the extracted
//!      ELF64 `.text` bytes (`<= 32 B` chunks for strict 8 MiB `nanoda_bin` stack).
//!   5. Compiles `X86_64RegAllocSem.olean` and the consumer module strictly inside a private
//!      temp/cache directory (NEVER writing `.olean` files into `verification/gpu-lower/proofs/`),
//!      auditing `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`.
//!   6. When `--independent-kernel` is passed, runs BOTH:
//!      - `leanexport` + `nanoda_bin` (strict `8_388_608` byte stack, `unpermitted_axiom_hard_error: true`), AND
//!      - `leanchecker-paranoid --fresh --verbose <Module>`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    parse_strict_json_object, CalleeRegistry, LoadWidth, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::{hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_dynamic_symbol_text_loader_view_only,
    resolve_and_verify_independent_kernel_tools, LeanTrustOptions, MAX_PCC_LINKED_TEXT_BYTES,
    PINNED_LEAN_435_BINARY_SHA256,
};
use crate::pcc_linked::validate_leanchecker_paranoid_output;
use crate::release::check::{BoundObligation, DevDiagnostic, ReleaseChecker};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
};
use crate::release::receipt::ReleaseReceipt;

/// Receipt schema tag for `verify-store-world-regalloc-pcc`.
pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";

/// Expected data-only allocation map schema emitted by `noble-lower compile-store-world-regalloc`.
pub const REGALLOC_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-map/v1";

/// Domain tag for hashing consumer-generated regalloc Lean proof statements (`stmt_blake3`).
pub const PCC_REGALLOC_STMT_DOMAIN: &str = "noble-pcc-regalloc-stmt/v1";

/// Domain tag for hashing `X86_64RegAllocSem.lean` (`semantics_blake3`).
pub const PCC_REGALLOC_SEMANTICS_DOMAIN: &str = "noble-pcc-regalloc-semantics/v1";

/// Compiled-in BLAKE3 pin of `verification/gpu-lower/proofs/X86_64RegAllocSem.lean`.
pub const PINNED_REGALLOC_SEMANTICS_BLAKE3: &str =
    "50e00d5978c9dcb1f43b568d1b9ecb51e7ba4b577eab14aeccdb3d457f2b1712";

/// Strict 8 MiB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const REGALLOC_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (bytes) for Lean `List (List UInt8)` byte literals (`O(N)` 8 MiB `nanoda_bin`).
pub const REGALLOC_LEAN_CHUNK_BYTES: usize = 32;

/// Default Lean 4.35 verification timeout (ms).
pub const DEFAULT_REGALLOC_LEAN_TIMEOUT_MS: u64 = 180_000;

/// Minimum timeout (ms) for independent dual-kernel replay (`leanchecker-paranoid --fresh`).
pub const DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 300_000;

/// Maximum buffered stdout/stderr bytes per diagnostic subprocess in `run_cmd_timeout` (16 MiB).
pub const MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

/// Maximum buffered stdout bytes for `leanexport` NDJSON proof closure (256 MiB).
pub const MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

/// Exact 9-register allocatable pool in `X86_64RegAllocSem.lean`.
const ALLOCATABLE_REG_NAMES: &[&str] = &[
    "r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15",
];

/// Callee-saved subset of `ALLOCATABLE_REG_NAMES`.
const CALLEE_SAVED_ALLOC_REGS: &[&str] = &["rbx", "r12", "r13", "r14", "r15"];

static REGALLOC_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

// ============================================================================
// Strictly Data-Only Allocation Map Input Types (ZERO `..` Wildcards!)
// ============================================================================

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

/// CLI / library arguments for `verify-store-world-regalloc-pcc`.
#[derive(Clone, Debug)]
pub struct VerifyStoreWorldRegallocPccArgs {
    pub ssa_path: PathBuf,
    pub elf_path: PathBuf,
    pub alloc_map_path: PathBuf,
    pub out_lean: Option<PathBuf>,
    pub elf_symbol: Option<String>,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Independent dual-kernel recheck report (`nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
}

/// Verification receipt returned by `verify-store-world-regalloc-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyStoreWorldRegallocPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub fn_name: String,
    pub elf_symbol: String,
    pub ssa_blake3: String,
    pub alloc_map_blake3: String,
    pub elf_text_len: usize,
    pub elf_text_blake3: String,
    pub raw_text_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub lean_module: String,
    pub compact_num_slots: usize,
    pub compact_ret_slot: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callee_saved_pushed: Vec<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub independent_kernel_recheck: Option<RegallocIndependentKernelReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
}

// ============================================================================
// Consumer-Owned RegAlloc IR (`X86_64RegAllocSem` Plan + Program)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanGpr {
    R8,
    R9,
    R10,
    R11,
    Rbx,
    R12,
    R13,
    R14,
    R15,
}

impl LeanGpr {
    fn parse_allocatable(name: &str) -> Option<Self> {
        match name {
            "r8" => Some(Self::R8),
            "r9" => Some(Self::R9),
            "r10" => Some(Self::R10),
            "r11" => Some(Self::R11),
            "rbx" => Some(Self::Rbx),
            "r12" => Some(Self::R12),
            "r13" => Some(Self::R13),
            "r14" => Some(Self::R14),
            "r15" => Some(Self::R15),
            _ => None,
        }
    }

    const fn lean_ident(self) -> &'static str {
        match self {
            Self::R8 => ".r8",
            Self::R9 => ".r9",
            Self::R10 => ".r10",
            Self::R11 => ".r11",
            Self::Rbx => ".rbx",
            Self::R12 => ".r12",
            Self::R13 => ".r13",
            Self::R14 => ".r14",
            Self::R15 => ".r15",
        }
    }

    const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanSlotLoc {
    Reg(LeanGpr),
    Spill(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConsumerRegAllocPlan {
    slot_locs: Vec<LeanSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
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
pub(crate) struct ConsumerRegAllocProg {
    num_slots: usize,
    body: LeanRegAllocStmt,
    ret_slot: usize,
}

// ============================================================================
// Independent Consumer-Owned Verification of `alloc_map` Against `.nssa`
// ============================================================================

/// Strictly parse `RegallocAllocMapInput` rejecting duplicate JSON keys or unknown fields.
pub fn parse_regalloc_alloc_map_data_only(
    raw_json: &str,
) -> Result<RegallocAllocMapInput, PccElfError> {
    let val = parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map JSON failed strict object/duplicate-key parsing: {e}"),
        )
    })?;
    serde_json::from_value::<RegallocAllocMapInput>(val).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map JSON failed strict schema decoding: {e}"),
        )
    })
}

struct SlotAccessAudit {
    reads: Vec<usize>,
    writes: Vec<usize>,
    written_in_cf: Vec<bool>,
    top_level_const: Vec<Option<u64>>,
    read_before_const_def: Vec<bool>,
}

impl SlotAccessAudit {
    fn audit(prog: &StoreWorldSsaProgram) -> Self {
        let n = prog.num_slots();
        let mut s = Self {
            reads: vec![0; n],
            writes: vec![0; n],
            written_in_cf: vec![false; n],
            top_level_const: vec![None; n],
            read_before_const_def: vec![false; n],
        };
        for slot in 0..4.min(n) {
            s.writes[slot] = 1;
        }
        s.walk(prog.body(), false);
        let ret = prog.ret_slot();
        if ret < n {
            s.reads[ret] += 1;
        }
        s
    }

    fn note_read(&mut self, slot: usize) {
        if slot < self.reads.len() {
            if self.top_level_const[slot].is_none() {
                self.read_before_const_def[slot] = true;
            }
            self.reads[slot] += 1;
        }
    }

    fn note_write(&mut self, slot: usize, in_cf: bool) {
        if slot < self.writes.len() {
            self.writes[slot] += 1;
            if in_cf {
                self.written_in_cf[slot] = true;
            }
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
            StoreWorldStmt::Copy { dst, src } => {
                self.note_read(*src);
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::BinOp {
                op: _,
                dst,
                lhs,
                rhs,
            } => {
                self.note_read(*lhs);
                self.note_read(*rhs);
                self.note_write(*dst, in_cf);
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
                self.note_read(*base);
                self.note_read(*idx);
                self.note_write(*dst, in_cf);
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
                self.note_read(*base);
                self.note_read(*idx);
                self.note_read(*val);
            }
            StoreWorldStmt::Call {
                callee_idx: _,
                callee_hash: _,
                dst,
                args,
            }
            | StoreWorldStmt::CallSW {
                callee_idx: _,
                callee_hash: _,
                dst,
                args,
            } => {
                for &a in args {
                    self.note_read(a);
                }
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                self.note_read(*cond);
                self.walk(then_body, true);
                self.walk(else_body, true);
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                self.note_read(*count_slot);
                self.note_read(*iter_slot);
                self.note_write(*iter_slot, true);
                self.walk(body, true);
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk(a, in_cf);
                self.walk(b, in_cf);
            }
        }
    }
}

enum SlotResolution {
    Materialized(usize),
    Const(u64),
    Dead,
}

fn is_commutative_alu(op: ScalarBinOp) -> bool {
    matches!(
        op,
        ScalarBinOp::Add | ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor
    )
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
    let get_res = |slot: usize| -> Result<&SlotResolution, PccElfError> {
        resolutions.get(slot).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot {slot} out of bounds for alloc-map"),
            )
        })
    };
    let require_mat = |slot: usize, role: &str| -> Result<usize, PccElfError> {
        match get_res(slot)? {
            SlotResolution::Materialized(idx) => Ok(*idx),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_UNSUPPORTED_OP",
                format!("{role} slot {slot} is const-folded in a position requiring a materialized slot"),
            )),
            SlotResolution::Dead => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("{role} slot {slot} is marked Dead but referenced in `.nssa`"),
            )),
        }
    };

    match stmt {
        StoreWorldStmt::Nop => Ok(LeanRegAllocStmt::Nop),
        StoreWorldStmt::SetConst { dst, imm } => match get_res(*dst)? {
            SlotResolution::Const(c) => {
                if *c != *imm {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "alloc-map claims const slot {dst} = {c}, but `.nssa` sets it to {imm}"
                        ),
                    ));
                }
                Ok(LeanRegAllocStmt::Nop)
            }
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Materialized(dst_idx) => Ok(LeanRegAllocStmt::SetConst {
                dst: *dst_idx,
                imm: *imm,
            }),
        },
        StoreWorldStmt::Copy { dst, src } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("copy destination slot {dst} cannot be const-folded"),
            )),
            SlotResolution::Materialized(dst_idx) => match get_res(*src)? {
                SlotResolution::Materialized(src_idx) => Ok(LeanRegAllocStmt::Copy {
                    dst: *dst_idx,
                    src: *src_idx,
                }),
                SlotResolution::Const(imm) => Ok(LeanRegAllocStmt::SetConst {
                    dst: *dst_idx,
                    imm: *imm,
                }),
                SlotResolution::Dead => Err(PccElfError::new(
                    "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                    format!("copy source slot {src} is marked Dead"),
                )),
            },
        },
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("binop destination slot {dst} cannot be const-folded"),
            )),
            SlotResolution::Materialized(dst_idx) => match (get_res(*lhs)?, get_res(*rhs)?) {
                (SlotResolution::Materialized(l), SlotResolution::Materialized(r)) => {
                    Ok(LeanRegAllocStmt::BinOp {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *l,
                        rhs: *r,
                    })
                }
                (SlotResolution::Materialized(l), SlotResolution::Const(imm)) => {
                    Ok(LeanRegAllocStmt::BinOpImm {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *l,
                        imm: *imm,
                    })
                }
                (SlotResolution::Const(imm), SlotResolution::Materialized(r))
                    if is_commutative_alu(*op) =>
                {
                    Ok(LeanRegAllocStmt::BinOpImm {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *r,
                        imm: *imm,
                    })
                }
                _ => Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "binop {:?} on slots ({lhs}, {rhs}) has unsupported const/dead operand combination",
                        op
                    ),
                )),
            },
        },
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            if *width != LoadWidth::U64 {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "X86_64RegAllocSem supports 64-bit loads only (found {:?})",
                        width
                    ),
                ));
            }
            let dst_idx = require_mat(*dst, "load dst")?;
            let base_idx = require_mat(*base, "load base")?;
            let idx_idx = require_mat(*idx, "load idx")?;
            Ok(LeanRegAllocStmt::Load64 {
                dst: dst_idx,
                base: base_idx,
                idx: idx_idx,
            })
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            if *width != StoreWidth::U64 {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "X86_64RegAllocSem supports 64-bit stores only (found {:?})",
                        width
                    ),
                ));
            }
            let base_idx = require_mat(*base, "store base")?;
            let idx_idx = require_mat(*idx, "store idx")?;
            let val_idx = require_mat(*val, "store val")?;
            Ok(LeanRegAllocStmt::Store64 {
                base: base_idx,
                idx: idx_idx,
                val: val_idx,
            })
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => Err(PccElfError::new(
            "E_PCC_REGALLOC_UNSUPPORTED_OP",
            "X86_64RegAllocSem does not yet model big-endian byte-swapped loads/stores",
        )),
        StoreWorldStmt::Call {
            callee_idx: _,
            callee_hash: _,
            dst: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            callee_idx: _,
            callee_hash: _,
            dst: _,
            args: _,
        } => Err(PccElfError::new(
            "E_PCC_REGALLOC_NON_LEAF",
            "verify-store-world-regalloc-pcc supports leaf StoreWorld programs only",
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let cond_idx = require_mat(*cond, "ifNz cond")?;
            let t = lower_stmt_for_validator(then_body, resolutions)?;
            let e = lower_stmt_for_validator(else_body, resolutions)?;
            Ok(LeanRegAllocStmt::IfNz {
                cond: cond_idx,
                then_body: Box::new(t),
                else_body: Box::new(e),
            })
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt_idx = require_mat(*count_slot, "forLoop count")?;
            let iter_idx = require_mat(*iter_slot, "forLoop iter")?;
            let b = lower_stmt_for_validator(body, resolutions)?;
            Ok(LeanRegAllocStmt::ForLoop {
                count_slot: cnt_idx,
                iter_slot: iter_idx,
                body: Box::new(b),
            })
        }
        StoreWorldStmt::Pair(a, b) => {
            let la = lower_stmt_for_validator(a, resolutions)?;
            let lb = lower_stmt_for_validator(b, resolutions)?;
            Ok(simplify_seq(la, lb))
        }
    }
}

pub(crate) fn validate_and_build_consumer_plan_and_prog(
    prog: &StoreWorldSsaProgram,
    alloc_map: &RegallocAllocMapInput,
) -> Result<(ConsumerRegAllocPlan, ConsumerRegAllocProg), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let RegallocAllocMapInput {
        ref schema,
        ref fn_name,
        ref ssa_blake3,
        num_slots,
        ret_slot,
        ref slot_locations,
        ref callee_saved_pushed,
        frame_bytes,
        static_stack_bound_bytes,
        ref reg_pool,
        regs_allocated,
        spilled_slots,
        spill_frame_slots,
        const_folded_slots,
        fused_cond_slots,
        dead_slots,
    } = *alloc_map;

    if schema != REGALLOC_ALLOC_MAP_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map schema `{schema}` disagrees with expected `{REGALLOC_ALLOC_MAP_SCHEMA}`"
            ),
        ));
    }
    if fn_name != prog.fn_name() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map fn_name `{fn_name}` disagrees with `.nssa` fn_name `{}`",
                prog.fn_name()
            ),
        ));
    }
    if ssa_blake3 != prog.ssa_blake3() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map ssa_blake3 `{ssa_blake3}` disagrees with `.nssa` ssa_blake3 `{}`",
                prog.ssa_blake3()
            ),
        ));
    }
    if num_slots != prog.num_slots() || num_slots < 4 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map num_slots ({num_slots}) disagrees with `.nssa` ({}) or < 4",
                prog.num_slots()
            ),
        ));
    }
    if ret_slot != prog.ret_slot() || ret_slot >= num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map ret_slot ({ret_slot}) disagrees with `.nssa` ({})",
                prog.ret_slot()
            ),
        ));
    }
    if slot_locations.len() != num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map slot_locations.len() ({}) != num_slots ({num_slots})",
                slot_locations.len()
            ),
        ));
    }
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    if reg_pool != &expected_pool {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map reg_pool {reg_pool:?} disagrees with expected {expected_pool:?}"),
        ));
    }
    if frame_bytes > 120 || frame_bytes % 8 != 0 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map frame_bytes ({frame_bytes}) must be a multiple of 8 and <= 120"),
        ));
    }

    // Validate `callee_saved_pushed` (all unique allocatable callee-saved registers).
    let mut saved_callee_regs = Vec::with_capacity(callee_saved_pushed.len());
    let mut saved_set = BTreeSet::new();
    for reg_name in callee_saved_pushed {
        if !CALLEE_SAVED_ALLOC_REGS.contains(&reg_name.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("invalid register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        let gpr = LeanGpr::parse_allocatable(reg_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("unknown register `{reg_name}` in callee_saved_pushed"),
            )
        })?;
        if !saved_set.insert(gpr) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("duplicate register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        saved_callee_regs.push(gpr);
    }

    let frame_stack_bytes = if frame_bytes > 0 {
        frame_bytes.saturating_add(8)
    } else {
        0
    };
    let expected_stack_bound = callee_saved_pushed
        .len()
        .saturating_mul(8)
        .saturating_add(frame_stack_bytes);
    if static_stack_bound_bytes != expected_stack_bound {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map static_stack_bound_bytes ({static_stack_bound_bytes}) != expected ({expected_stack_bound})"
            ),
        ));
    }

    let audit = SlotAccessAudit::audit(prog);

    let mut count_reg = 0usize;
    let mut count_spill = 0usize;
    let mut count_const = 0usize;
    let mut count_dead = 0usize;

    let mut compact_slot_locs: Vec<LeanSlotLoc> = Vec::new();
    let mut seen_locs: BTreeSet<LeanSlotLoc> = BTreeSet::new();
    let mut resolutions: Vec<SlotResolution> = Vec::with_capacity(num_slots);

    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocAllocSlotEntry { slot, ref location } = *entry;
        if slot != idx {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot_locations[{idx}] has mismatched slot index {slot}"),
            ));
        }
        match location {
            RegallocAllocSlotLoc::Reg { reg } => {
                let gpr = LeanGpr::parse_allocatable(reg).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} assigned non-allocatable register `{reg}`"),
                    )
                })?;
                if gpr.is_callee_saved() && !saved_set.contains(&gpr) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} uses callee-saved register `{reg}` missing from callee_saved_pushed"
                        ),
                    ));
                }
                let loc = LeanSlotLoc::Reg(gpr);
                if !seen_locs.insert(loc) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "register-color collision: register `{reg}` assigned to multiple slots (slot {idx})"
                        ),
                    ));
                }
                let compact_idx = compact_slot_locs.len();
                compact_slot_locs.push(loc);
                resolutions.push(SlotResolution::Materialized(compact_idx));
                count_reg += 1;
            }
            RegallocAllocSlotLoc::Spill { disp8, fits_disp8 } => {
                if !*fits_disp8 || *disp8 < 8 || (*disp8 as usize) > frame_bytes || *disp8 % 8 != 0
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} has invalid spill disp8={disp8} (fits_disp8={fits_disp8}, frame_bytes={frame_bytes})"
                        ),
                    ));
                }
                let loc = LeanSlotLoc::Spill(*disp8);
                if !seen_locs.insert(loc) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("spill slot collision at disp8={disp8} (slot {idx})"),
                    ));
                }
                let compact_idx = compact_slot_locs.len();
                compact_slot_locs.push(loc);
                resolutions.push(SlotResolution::Materialized(compact_idx));
                count_spill += 1;
            }
            RegallocAllocSlotLoc::Const { value } => {
                if idx < 4 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("entry argument slot {idx} cannot be const-folded"),
                    ));
                }
                if audit.writes[idx] != 1
                    || audit.written_in_cf[idx]
                    || audit.read_before_const_def[idx]
                    || audit.top_level_const[idx] != Some(*value)
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "alloc-map claims slot {idx} is Const({value}), contradicting `.nssa` source audit"
                        ),
                    ));
                }
                resolutions.push(SlotResolution::Const(*value));
                count_const += 1;
            }
            RegallocAllocSlotLoc::FusedCond => {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "slot {idx} uses FusedCond, which is outside the current X86_64RegAllocSem validator subset"
                    ),
                ));
            }
            RegallocAllocSlotLoc::Dead => {
                if idx < 4 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "entry argument slot {idx} is marked Dead (X86_64RegAllocSem requires all 4 ABI args materialized)"
                        ),
                    ));
                }
                if audit.reads[idx] > 0 || idx == ret_slot {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} is marked Dead in alloc-map but read/returned in `.nssa`"),
                    ));
                }
                resolutions.push(SlotResolution::Dead);
                count_dead += 1;
            }
        }
    }

    if count_reg != regs_allocated
        || count_spill != spilled_slots
        || count_const != const_folded_slots
        || fused_cond_slots != 0
        || count_dead != dead_slots
        || (count_spill == 0 && spill_frame_slots != 0)
        || (count_spill > 0 && spill_frame_slots == 0)
    {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            "alloc-map summary counts disagree with slot_locations entries",
        ));
    }

    // Entry args 0..3 must occupy compact indices 0..3.
    for arg in 0..4 {
        match resolutions.get(arg) {
            Some(SlotResolution::Materialized(c)) if *c == arg => {}
            _ => {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                    format!("entry argument slot {arg} must map to compact index {arg}"),
                ));
            }
        }
    }

    let compact_ret_slot = match resolutions.get(ret_slot) {
        Some(SlotResolution::Materialized(idx)) => *idx,
        _ => {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("ret_slot ({ret_slot}) must be a materialized register/spill slot"),
            ));
        }
    };

    let body = lower_stmt_for_validator(prog.body(), &resolutions)?;
    let compact_num_slots = compact_slot_locs.len();

    Ok((
        ConsumerRegAllocPlan {
            slot_locs: compact_slot_locs,
            saved_callee_regs,
            frame_bytes,
        },
        ConsumerRegAllocProg {
            num_slots: compact_num_slots,
            body,
            ret_slot: compact_ret_slot,
        },
    ))
}

// ============================================================================
// Consumer-Owned Lean 4.35 Proof Module Renderer (`import X86_64RegAllocSem`)
// ============================================================================

fn render_lean_binop(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => ".add",
        ScalarBinOp::Sub => ".sub",
        ScalarBinOp::Mul => ".mul",
        ScalarBinOp::Band => ".band",
        ScalarBinOp::Bor => ".bor",
        ScalarBinOp::Bxor => ".bxor",
        ScalarBinOp::Shl => ".shl",
        ScalarBinOp::Shr => ".shr",
        ScalarBinOp::Eq => ".eq",
        ScalarBinOp::Ne => ".ne",
        ScalarBinOp::Ult => ".ult",
        ScalarBinOp::Ule => ".ule",
        ScalarBinOp::Slt => ".slt",
        ScalarBinOp::Sle => ".sle",
    }
}

fn render_lean_bv64(v: u64) -> String {
    format!("0x{v:x}#64")
}

fn render_lean_stmt(stmt: &LeanRegAllocStmt, indent: usize) -> String {
    let pad = " ".repeat(indent);
    match stmt {
        LeanRegAllocStmt::Nop => format!("{pad}.nop"),
        LeanRegAllocStmt::SetConst { dst, imm } => {
            format!("{pad}.setConst {dst} ({})", render_lean_bv64(*imm))
        }
        LeanRegAllocStmt::Copy { dst, src } => format!("{pad}.copy {dst} {src}"),
        LeanRegAllocStmt::BinOp { op, dst, lhs, rhs } => {
            format!("{pad}.binOp {} {dst} {lhs} {rhs}", render_lean_binop(*op))
        }
        LeanRegAllocStmt::BinOpImm { op, dst, lhs, imm } => {
            format!(
                "{pad}.binOpImm {} {dst} {lhs} ({})",
                render_lean_binop(*op),
                render_lean_bv64(*imm)
            )
        }
        LeanRegAllocStmt::Load64 { dst, base, idx } => {
            format!("{pad}.load64 {dst} {base} {idx}")
        }
        LeanRegAllocStmt::Store64 { base, idx, val } => {
            format!("{pad}.store64 {base} {idx} {val}")
        }
        LeanRegAllocStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            format!(
                "{pad}.ifNz {cond}\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(then_body, indent + 4),
                render_lean_stmt(else_body, indent + 4)
            )
        }
        LeanRegAllocStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            format!(
                "{pad}.forLoop {count_slot} {iter_slot}\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(body, indent + 4)
            )
        }
        LeanRegAllocStmt::Seq(a, b) => {
            format!(
                "{pad}.seq\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(a, indent + 4),
                render_lean_stmt(b, indent + 4)
            )
        }
    }
}

fn render_lean_chunked_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let mut lines = Vec::new();
    for chunk in bytes.chunks(REGALLOC_LEAN_CHUNK_BYTES) {
        let items: Vec<String> = chunk.iter().map(|b| format!("0x{b:02x}")).collect();
        lines.push(format!("    [{}]", items.join(", ")));
    }
    format!("List.flatten [\n{}\n  ]", lines.join(",\n"))
}

pub(crate) fn render_regalloc_pcc_lean_module(
    mod_name: &str,
    fn_name: &str,
    plan: &ConsumerRegAllocPlan,
    prog: &ConsumerRegAllocProg,
    elf_text_bytes: &[u8],
) -> String {
    let slot_locs_str: Vec<String> = plan
        .slot_locs
        .iter()
        .map(|loc| match loc {
            LeanSlotLoc::Reg(r) => format!(".reg {}", r.lean_ident()),
            LeanSlotLoc::Spill(d) => format!(".spill {d}"),
        })
        .collect();
    let saved_regs_str: Vec<&'static str> = plan
        .saved_callee_regs
        .iter()
        .map(|r| r.lean_ident())
        .collect();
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
        mod_name = mod_name,
        fn_name = fn_name,
        byte_len = elf_text_bytes.len(),
        bytes_str = bytes_str,
        slot_locs = slot_locs_str.join(", "),
        saved_regs = saved_regs_str.join(", "),
        frame_bytes = plan.frame_bytes,
        num_slots = prog.num_slots,
        body_str = body_str,
        ret_slot = prog.ret_slot,
    )
}

// ============================================================================
// Semantics Pin, Private Sandbox, Lean 4.35 + `nanoda_bin` + `leanchecker-paranoid`
// ============================================================================

/// Read and hash `verification/gpu-lower/proofs/X86_64RegAllocSem.lean` atomically in memory.
pub fn read_and_hash_regalloc_semantics(proof_dir: &Path) -> Result<(String, Vec<u8>), PccElfError> {
    let path = proof_dir.join("X86_64RegAllocSem.lean");
    let bytes = fs::read(&path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", path.display()),
        )
    })?;
    let mut buf = Vec::with_capacity(bytes.len() + 32);
    buf.extend_from_slice(b"X86_64RegAllocSem");
    buf.push(0);
    buf.extend_from_slice(&bytes);
    buf.push(0);
    Ok((blake3_domain(PCC_REGALLOC_SEMANTICS_DOMAIN, &buf), bytes))
}

struct RegallocSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src_snapshot: PathBuf,
    staged_base: PathBuf,
    out_olean: PathBuf,
}

impl RegallocSandbox {
    fn create() -> Result<Self, PccElfError> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = REGALLOC_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "noble-pcc-regalloc-{}-{nanos}-{seq}",
            std::process::id()
        ));
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src_snapshot = root.join("src_snapshot");
        let staged_base = root.join("staged_base");
        let out_olean = root.join("out_olean");
        for dir in [
            &root,
            &cwd,
            &home,
            &tmp,
            &src_snapshot,
            &staged_base,
            &out_olean,
        ] {
            let mut b = fs::DirBuilder::new();
            b.recursive(true);
            #[cfg(unix)]
            b.mode(0o700);
            b.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating regalloc sandbox dir `{}`: {e}", dir.display()),
                )
            })?;
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src_snapshot,
            staged_base,
            out_olean,
        })
    }
}

impl Drop for RegallocSandbox {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(&self.src_snapshot, fs::Permissions::from_mode(0o700));
            let _ = fs::set_permissions(&self.staged_base, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Strictly order `LEAN_PATH = [out_olean, staged_base]`. Raw `--olean-dir` NEVER enters `LEAN_PATH`.
pub fn build_regalloc_lean_paths<'a>(out_olean: &'a Path, staged_base: &'a Path) -> [&'a Path; 2] {
    [out_olean, staged_base]
}

fn read_bounded_stream<R: std::io::Read>(reader: R, limit: usize) -> (String, bool) {
    let mut buf = Vec::new();
    let mut limited = reader.take((limit as u64).saturating_add(1));
    let _ = limited.read_to_end(&mut buf);
    let truncated = buf.len() > limit;
    if truncated {
        buf.truncate(limit);
    }
    (String::from_utf8_lossy(&buf).into_owned(), truncated)
}

struct CmdRunOutput {
    success: bool,
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

fn run_cmd_timeout(
    cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<CmdRunOutput, PccElfError> {
    run_cmd_timeout_capped(cmd, timeout_ms, label, MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES)
}

fn run_cmd_timeout_capped(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
    max_output_bytes: usize,
) -> Result<CmdRunOutput, PccElfError> {
    let t0 = Instant::now();
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_SUBPROCESS_SPAWN",
            format!("failed spawning {label}: {e}"),
        )
    })?;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let stdout_thread = thread::spawn(move || {
        stdout_pipe
            .map(|p| read_bounded_stream(p, max_output_bytes))
            .unwrap_or_else(|| (String::new(), false))
    });
    let stderr_thread = thread::spawn(move || {
        stderr_pipe
            .map(|p| read_bounded_stream(p, MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES))
            .unwrap_or_else(|| (String::new(), false))
    });

    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if t0.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = stdout_thread.join();
                    let _ = stderr_thread.join();
                    return Err(PccElfError::new(
                        "E_PCC_TIMEOUT",
                        format!("{label} exceeded timeout ({timeout_ms} ms)"),
                    ));
                }
                thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_thread.join();
                let _ = stderr_thread.join();
                return Err(PccElfError::new(
                    "E_PCC_SUBPROCESS_WAIT",
                    format!("failed waiting on {label}: {e}"),
                ));
            }
        }
    };
    let (stdout, stdout_trunc) = stdout_thread.join().unwrap_or_else(|_| (String::new(), false));
    let (stderr, stderr_trunc) = stderr_thread.join().unwrap_or_else(|_| (String::new(), false));
    if stdout_trunc || stderr_trunc {
        return Err(PccElfError::new(
            "E_PCC_SUBPROCESS_OUTPUT_OVERFLOW",
            format!(
                "{label} exceeded {MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES}-byte output cap"
            ),
        ));
    }
    Ok(CmdRunOutput {
        success: status.success(),
        exit_code: status.code(),
        stdout,
        stderr,
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}

fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

fn parse_and_audit_theorem_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let no_ax = format!("'{theorem_name}' does not depend on any axioms");
    let dep_prefix = format!("'{theorem_name}' depends on axioms: [");
    for line in stdout.lines() {
        let t = line.trim();
        if t == no_ax {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&dep_prefix) {
            let inner = rest.strip_suffix(']').unwrap_or(rest);
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let forbidden: Vec<String> = axioms
                .iter()
                .filter(|a| !is_pure_kernel_axiom(a))
                .cloned()
                .collect();
            if !forbidden.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!(
                        "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                        forbidden.join(", ")
                    ),
                ));
            }
            return Ok(axioms);
        }
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}

fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

fn inspect_regalloc_export_closure(
    export_path: &Path,
    required_theorems: &[&str],
) -> Result<(String, usize, String, Vec<String>), PccElfError> {
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output: {e}"),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    for (line_idx, line_res) in BufReader::new(raw_bytes.as_slice()).lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("NDJSON read error line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(ver) = item
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(|v| v.as_str())
        {
            format_version = Some(ver.to_string());
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                    if let Some(prefix) = names.get(&pre_id) {
                        if let Some(tail) = part
                            .get("str")
                            .and_then(|v| v.as_str())
                            .map(ToString::to_string)
                            .or_else(|| {
                                part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string())
                            })
                        {
                            let full = if prefix.is_empty() {
                                tail
                            } else {
                                format!("{prefix}.{tail}")
                            };
                            names.insert(index, full);
                        }
                    }
                }
            }
        }
        for kind in ["axiom", "thm"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|o| o.get("name"))
                .and_then(|v| v.as_u64())
            {
                if let Some(name) = names.get(&id) {
                    if kind == "axiom" {
                        axioms.insert(name.clone());
                    } else {
                        found_theorems.insert(name.clone());
                    }
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;
    for req in required_theorems {
        if !found_theorems.contains(*req) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{req}`"),
            ));
        }
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|a| !is_pure_kernel_axiom(a))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "export closure declares forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }
    let ordered: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    Ok((format_version, exported_bytes, export_blake3, ordered))
}

/// Diagnostic-only staging helper for non-release/single-kernel regalloc runs.
///
/// Release-eligible runs NEVER call this function — they execute exclusively through
/// `ReleaseChecker::certify(BoundObligation::for_store_world_regalloc(...))` with compiled-in
/// `ApprovedSourceClosure` and `ReleaseBasePin` / `AdmittedBaseClosure::compile_from_snapshot`.
///
/// Even on diagnostic runs, this helper:
/// - **NEVER** reuses an unauthenticated `.olean` on file-existence alone (`E_RELEASE_BASE_UNAUTHENTICATED`
///   / `E_RELEASE_BASE_TAMPERED`),
/// - **NEVER** puts caller-supplied raw `olean_dir` on `LEAN_PATH`.
fn prepare_staged_regalloc_base_olean(
    sem_bytes: &[u8],
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &RegallocSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let src_copy = sandbox.src_snapshot.join("X86_64RegAllocSem.lean");
    fs::write(&src_copy, sem_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing X86_64RegAllocSem.lean snapshot: {e}"),
        )
    })?;
    #[cfg(unix)]
    {
        fs::set_permissions(&src_copy, fs::Permissions::from_mode(0o400)).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed locking src snapshot file: {e}"))
        })?;
        fs::set_permissions(&sandbox.src_snapshot, fs::Permissions::from_mode(0o500)).map_err(
            |e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed locking src snapshot dir: {e}"),
                )
            },
        )?;
    }

    let stage_bytes = |bytes: &[u8]| -> Result<(), PccElfError> {
        let staged_dst = sandbox.staged_base.join("X86_64RegAllocSem.olean");
        fs::write(&staged_dst, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging X86_64RegAllocSem.olean: {e}"),
            )
        })?;
        #[cfg(unix)]
        {
            fs::set_permissions(&staged_dst, fs::Permissions::from_mode(0o400)).map_err(|e| {
                PccElfError::new("E_PCC_TEMP_IO", format!("failed locking staged olean: {e}"))
            })?;
            fs::set_permissions(&sandbox.staged_base, fs::Permissions::from_mode(0o500)).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged_base dir: {e}"),
                    )
                },
            )?;
        }
        Ok(())
    };

    if let Some(dir) = olean_dir {
        let candidate = dir.join("X86_64RegAllocSem.olean");
        if candidate.exists() {
            let expected_pin = trust
                .expected_olean_blake3
                .get("X86_64RegAllocSem")
                .or_else(|| trust.expected_olean_blake3.get("X86_64RegAllocSem.olean"))
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        "refusing unauthenticated cached `X86_64RegAllocSem.olean` without an explicit BLAKE3 pin",
                    )
                })?;
            let cached_bytes = fs::read(&candidate).map_err(|e| {
                PccElfError::new(
                    "E_RELEASE_BASE_UNAUTHENTICATED",
                    format!("failed reading cached `{}`: {e}", candidate.display()),
                )
            })?;
            let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
            if !actual_hex.eq_ignore_ascii_case(expected_pin.trim()) {
                return Err(PccElfError::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cached `X86_64RegAllocSem.olean` BLAKE3 `{actual_hex}` disagrees with expected pin `{}`",
                        expected_pin.trim()
                    ),
                ));
            }
            return stage_bytes(&cached_bytes);
        }
    }

    let tmp_olean = sandbox.root.join("X86_64RegAllocSem.olean.tmp");
    let mut cmd = Command::new(lean_bin);
    cmd.arg("-R")
        .arg(&sandbox.src_snapshot)
        .arg("-o")
        .arg(&tmp_olean)
        .arg(&src_copy);
    // Strict isolation: EMPTY `LEAN_PATH` during cold base compilation (never raw `--olean-dir`!).
    apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let out = run_cmd_timeout(cmd, timeout_ms.max(180_000), "lean (X86_64RegAllocSem)")?;
    if !out.success || out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_BASE_BUILD_FAILED",
            format!(
                "failed building X86_64RegAllocSem.olean (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(
            out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", out.stdout, out.stderr)),
        ));
    }
    let built_bytes = fs::read(&tmp_olean).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed reading freshly built X86_64RegAllocSem.olean: {e}"),
        )
    })?;
    if let Some(expected_hex) = trust
        .expected_olean_blake3
        .get("X86_64RegAllocSem")
        .or_else(|| trust.expected_olean_blake3.get("X86_64RegAllocSem.olean"))
    {
        let actual_hex = blake3::hash(&built_bytes).to_hex().to_string();
        if !actual_hex.eq_ignore_ascii_case(expected_hex.trim()) {
            return Err(PccElfError::new(
                "E_RELEASE_BASE_TAMPERED",
                format!(
                    "cold-compiled X86_64RegAllocSem.olean BLAKE3 ({actual_hex}) disagrees with explicit pin ({})",
                    expected_hex.trim()
                ),
            ));
        }
    }
    stage_bytes(&built_bytes)
}

fn run_regalloc_independent_kernel(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &RegallocSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<RegallocIndependentKernelReport, PccElfError> {
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    // 1. `leanexport`
    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for req in required_theorems {
        exp_cmd.arg(req);
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let exp_out = run_cmd_timeout_capped(
        exp_cmd,
        timeout_ms,
        "leanexport",
        MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES,
    )?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("leanexport failed (exit {:?})", exp_out.exit_code),
        )
        .with_lean_details(
            exp_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", exp_out.stdout, exp_out.stderr)),
        ));
    }
    fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
        PccElfError::new("E_PCC_TEMP_IO", format!("failed writing export file: {e}"))
    })?;

    let (format_version, exported_bytes, export_blake3, axioms) =
        inspect_regalloc_export_closure(&export_path, required_theorems)?;

    // 2. `nanoda_bin` (strict 8 MiB stack)
    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": REGALLOC_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg).unwrap_or_default(),
    )
    .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", format!("failed writing nanoda cfg: {e}")))?;

    let mut nan_cmd = Command::new(&ind_tools.nanoda_bin);
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let nan_out = run_cmd_timeout(nan_cmd, timeout_ms, "nanoda_bin (8 MiB stack)")?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "nanoda_bin (8 MiB stack) rejected export (exit {:?})",
                nan_out.exit_code
            ),
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    }
    let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "nanoda_bin exited 0 without `Checked N declarations with no errors` sentinel",
        ));
    };

    // 3. `leanchecker-paranoid --fresh --verbose <mod_name>`
    let paranoid_timeout_ms = timeout_ms.max(DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let mut lc_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
    lc_cmd.args(["--fresh", "--verbose", mod_name]);
    apply_scrubbed_lean_env_with_paths(
        &mut lc_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let lc_out = run_cmd_timeout(lc_cmd, paranoid_timeout_ms, "leanchecker-paranoid --fresh")?;
    if !lc_out.success || lc_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?})",
                lc_out.exit_code
            ),
        )
        .with_lean_details(
            lc_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
        ));
    }
    if let Err(reason) =
        validate_leanchecker_paranoid_output(mod_name, &lc_out.stdout, &lc_out.stderr)
    {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh sentinel check failed for `{mod_name}`: {reason}"
            ),
        )
        .with_lean_details(
            lc_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
        ));
    }

    Ok(RegallocIndependentKernelReport {
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: REGALLOC_NANODA_STACK_BYTES,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: lc_out.elapsed_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
    })
}

/// Compute honest `trust_model` label: ANY explicit tool/shared-library hash override or
/// unpinned opt-in downgrades to `"unpinned-dev"`.
pub fn compute_regalloc_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    // Exhaustive destructuring of `LeanTrustOptions`: ZERO `..` wildcards!
    let LeanTrustOptions {
        ref expected_lean_sha256,
        ref expected_libleanshared_sha256,
        allow_unpinned_lean,
        allow_unpinned_semantics,
        expected_source_closure: _,
        expected_olean_blake3: _,
        require_pinned_oleans: _,
        allow_unpinned_base_cache,
    } = *trust;

    let is_pinned_release = !allow_unpinned_lean
        && !allow_unpinned_semantics
        && !allow_unpinned_base_cache
        && expected_lean_sha256.is_none()
        && expected_libleanshared_sha256.is_none()
        && semantics_pinned
        && lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256;
    if !is_pinned_release {
        "unpinned-dev".to_string()
    } else if independent_kernel {
        "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
    } else {
        "lean4.35-only".to_string()
    }
}

/// Public entry point for `noble-pcc verify-store-world-regalloc-pcc`.
pub fn run_verify_store_world_regalloc_pcc(
    args: &VerifyStoreWorldRegallocPccArgs,
) -> Result<VerifyStoreWorldRegallocPccReceipt, PccElfError> {
    let VerifyStoreWorldRegallocPccArgs {
        ref ssa_path,
        ref elf_path,
        ref alloc_map_path,
        ref out_lean,
        ref elf_symbol,
        ref proof_dir,
        ref lean_bin,
        ref olean_dir,
        independent_kernel,
        timeout_ms,
        ref trust,
    } = *args;

    // 1. Independently read & parse `.nssa` source.
    let ssa_src = fs::read_to_string(ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_IO",
            format!("failed reading `--ssa` `{}`: {e}", ssa_path.display()),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("failed parsing `.nssa` `{}`: {e}", ssa_path.display()),
        )
    })?;
    if parsed.body().call_count() > 0 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_NON_LEAF",
            format!(
                "function `{}` has {} call sites; verify-store-world-regalloc-pcc supports leaf programs only",
                parsed.fn_name(),
                parsed.body().call_count()
            ),
        ));
    }

    // 2. Strictly read & validate data-only `--alloc-map` JSON against parsed `.nssa`.
    let alloc_map_raw = fs::read_to_string(alloc_map_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "failed reading `--alloc-map` `{}`: {e}",
                alloc_map_path.display()
            ),
        )
    })?;
    let alloc_map_blake3 = blake3::hash(alloc_map_raw.as_bytes()).to_hex().to_string();
    let alloc_map = parse_regalloc_alloc_map_data_only(&alloc_map_raw)?;
    let (plan, prog) = validate_and_build_consumer_plan_and_prog(&parsed, &alloc_map)?;

    // 3. Independently extract loader-view ELF64 `.text` bytes.
    let elf_bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading `--elf` `{}`: {e}", elf_path.display()),
        )
    })?;
    let sym_name = elf_symbol
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| parsed.fn_name())
        .to_string();
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        &elf_bytes,
        &sym_name,
        MAX_PCC_LINKED_TEXT_BYTES,
    )?;
    let elf_text_bytes = extracted.bytes;
    let elf_text_blake3 = hash_pcc_text_bytes(&elf_text_bytes);
    let raw_text_blake3 = blake3::hash(&elf_text_bytes).to_hex().to_string();

    // 4. Canonicalize `proof_dir` BEFORE entering any sandbox, verify `X86_64RegAllocSem.lean`
    //    semantics pin, and classify toolchain via release custody.
    let canonical_proof_dir = fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed canonicalizing proof_dir `{}`: {e}", proof_dir.display()),
        )
    })?;
    let (semantics_blake3, sem_bytes) = read_and_hash_regalloc_semantics(&canonical_proof_dir)?;
    let semantics_pinned = semantics_blake3 == PINNED_REGALLOC_SEMANTICS_BLAKE3;
    if !semantics_pinned && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "X86_64RegAllocSem.lean semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_REGALLOC_SEMANTICS_BLAKE3 ({PINNED_REGALLOC_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }
    let custody_mode = PinnedToolchain::classify(lean_bin, trust)?;

    // Helper: write optional `--out-lean` ONLY AFTER verification succeeds (zero failed-check artifacts!).
    let write_out_lean_if_requested = |lean_text: &str| -> Result<(), PccElfError> {
        if let Some(out_path) = out_lean {
            if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
                fs::create_dir_all(parent).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!(
                            "failed creating parent dir for `--out-lean` `{}`: {e}",
                            out_path.display()
                        ),
                    )
                })?;
            }
            fs::write(out_path, lean_text.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing `--out-lean` `{}`: {e}", out_path.display()),
                )
            })?;
        }
        Ok(())
    };

    // 5A. RELEASE-ELIGIBLE PATH: single-input `ReleaseChecker::certify(BoundObligation)`!
    //     Warm cache admission uses ONLY compiled-in `ReleaseBasePin` (NEVER caller CLI pins!).
    if let CustodyMode::PinnedRelease(pinned_tc) = &custody_mode {
        if independent_kernel && semantics_pinned {
            // If caller also passed CLI `--expected-olean-blake3`, reject any pin that disagrees
            // with or extends beyond the compiled-in `ReleaseBasePin`.
            if !trust.expected_olean_blake3.is_empty() {
                let compiled_pin = ReleaseBasePin::for_approved_closure(
                    ApprovedSourceClosure::StoreWorldRegalloc,
                )
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        "missing compiled-in ReleaseBasePin for StoreWorldRegalloc",
                    )
                })?;
                compiled_pin.reject_conflicting_cli_pins(&trust.expected_olean_blake3)?;
            }

            let obligation = BoundObligation::for_store_world_regalloc(
                &parsed,
                &alloc_map,
                alloc_map_raw.as_bytes(),
                &elf_text_bytes,
                &canonical_proof_dir,
            )?;
            let rendered_lean = obligation.lean_source().to_string();
            let checker =
                ReleaseChecker::new(pinned_tc.clone(), timeout_ms, olean_dir.clone());
            let evidence = checker.certify(obligation)?;
            let release_receipt = ReleaseReceipt::from_evidence(&evidence);

            // Side effect (`--out-lean`) happens STRICTLY AFTER `ReleaseChecker::certify` succeeds!
            write_out_lean_if_requested(&rendered_lean)?;

            let ind_report = RegallocIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: evidence.nanoda_ms(),
                nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
                nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
                leanexport_ms: evidence.leanexport_ms(),
                exported_bytes: evidence.exported_bytes(),
                export_blake3: evidence.export_blake3_hex(),
                export_format_version: evidence.export_format_version().to_string(),
                axioms: evidence.axioms().to_vec(),
                leanexport_sha256: evidence.leanexport_sha256().to_string(),
                nanoda_sha256: evidence.nanoda_sha256().to_string(),
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
                leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
            };

            return Ok(VerifyStoreWorldRegallocPccReceipt {
                schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: release_receipt.trust_model().to_string(),
                fn_name: parsed.fn_name().to_string(),
                elf_symbol: sym_name,
                ssa_blake3: parsed.ssa_blake3().to_string(),
                alloc_map_blake3,
                elf_text_len: elf_text_bytes.len(),
                elf_text_blake3,
                raw_text_blake3,
                stmt_blake3: evidence.stmt_blake3().to_string(),
                semantics_blake3,
                lean_module: evidence.lean_module().to_string(),
                compact_num_slots: prog.num_slots,
                compact_ret_slot: prog.ret_slot,
                frame_bytes: plan.frame_bytes,
                static_stack_bound_bytes: alloc_map.static_stack_bound_bytes,
                callee_saved_pushed: alloc_map.callee_saved_pushed,
                lean_binary_sha256: evidence.lean_binary_sha256().to_string(),
                lean_ms: evidence.lean_ms(),
                axioms: evidence.axioms().to_vec(),
                independent_kernel_recheck: Some(ind_report),
                release_receipt_blake3: Some(release_receipt.receipt_blake3().to_string()),
            });
        }
    }

    // 5B. NON-RELEASE / DIAGNOSTIC PATH (`lean4.35-only` or `unpinned-dev`):
    //     Produces `DevDiagnostic` ONLY — NEVER `ReleaseEvidence` or `RELEASE_TRUST_MODEL`.
    let (resolved_lean_bin, lean_binary_sha256) = match &custody_mode {
        CustodyMode::PinnedRelease(tc) => (
            tc.lean_bin().to_path_buf(),
            tc.lean_binary_sha256().to_string(),
        ),
        CustodyMode::DevUnpinned {
            reason: _,
            lean_bin: dev_bin,
            lean_binary_sha256: dev_sha,
        } => (dev_bin.clone(), dev_sha.clone()),
    };

    let mod_id_hash = blake3_domain(
        "noble-pcc-regalloc-mod/v1",
        format!(
            "{}:{}:{}:{}",
            parsed.fn_name(),
            parsed.ssa_blake3(),
            raw_text_blake3,
            alloc_map_blake3
        )
        .as_bytes(),
    );
    let mod_name = format!("NoblePccRegAlloc_{}", &mod_id_hash[..16]);
    let lean_src =
        render_regalloc_pcc_lean_module(&mod_name, parsed.fn_name(), &plan, &prog, &elf_text_bytes);
    let stmt_blake3 = blake3_domain(PCC_REGALLOC_STMT_DOMAIN, lean_src.as_bytes());

    let sandbox = RegallocSandbox::create()?;
    prepare_staged_regalloc_base_olean(
        &sem_bytes,
        &resolved_lean_bin,
        olean_dir.as_deref(),
        &sandbox,
        timeout_ms,
        trust,
    )?;

    let mod_lean_path = sandbox.cwd.join(format!("{mod_name}.lean"));
    let mod_olean_path = sandbox.out_olean.join(format!("{mod_name}.olean"));
    fs::write(&mod_lean_path, lean_src.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed staging consumer Lean module: {e}"),
        )
    })?;

    let olean_paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
    let mut lean_cmd = Command::new(&resolved_lean_bin);
    lean_cmd.arg("-o").arg(&mod_olean_path).arg(&mod_lean_path);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        &resolved_lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &olean_paths,
    );
    let lean_out = run_cmd_timeout(lean_cmd, timeout_ms, "lean (regalloc PCC)")?;
    if !lean_out.success || lean_out.exit_code != Some(0) {
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
        let code = if combined.contains("regalloc_elf_validates")
            || combined.contains("Type mismatch")
            || combined.contains("is definitionally equal to")
        {
            "E_PCC_REGALLOC_BYTES_MISMATCH"
        } else {
            "E_PCC_REGALLOC_LEAN_FAILED"
        };
        return Err(PccElfError::new(
            code,
            format!(
                "Lean 4.35 rejected register-allocated ELF `.text` for `{}` (exit {:?})",
                parsed.fn_name(),
                lean_out.exit_code
            ),
        )
        .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
    }

    let thm_val = format!("{mod_name}.regalloc_elf_validates");
    let thm_snd = format!("{mod_name}.regalloc_elf_sound");
    let ax_val = parse_and_audit_theorem_axioms(&lean_out.stdout, &thm_val)?;
    let ax_snd = parse_and_audit_theorem_axioms(&lean_out.stdout, &thm_snd)?;
    let mut ax_set: BTreeSet<String> = BTreeSet::new();
    for a in ax_val.into_iter().chain(ax_snd) {
        ax_set.insert(a);
    }
    let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| ax_set.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    let independent_kernel_recheck = if independent_kernel {
        Some(run_regalloc_independent_kernel(
            &resolved_lean_bin,
            &olean_paths,
            &mod_name,
            &[thm_val.as_str(), thm_snd.as_str()],
            &sandbox,
            timeout_ms,
            trust,
        )?)
    } else {
        None
    };

    let raw_diag_trust = compute_regalloc_trust_model(
        independent_kernel_recheck.is_some(),
        semantics_pinned,
        trust,
        &lean_binary_sha256,
    );
    let diag_trust = if raw_diag_trust == crate::release::custody::RELEASE_TRUST_MODEL {
        "unpinned-dev".to_string()
    } else {
        raw_diag_trust
    };
    let diag = DevDiagnostic::new(
        diag_trust,
        "non-release custody or single-kernel run",
        "store_world_regalloc",
        lean_binary_sha256.clone(),
    );

    write_out_lean_if_requested(&lean_src)?;

    Ok(VerifyStoreWorldRegallocPccReceipt {
        schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        trust_model: diag.trust_model,
        fn_name: parsed.fn_name().to_string(),
        elf_symbol: sym_name,
        ssa_blake3: parsed.ssa_blake3().to_string(),
        alloc_map_blake3,
        elf_text_len: elf_text_bytes.len(),
        elf_text_blake3,
        raw_text_blake3,
        stmt_blake3,
        semantics_blake3,
        lean_module: mod_name,
        compact_num_slots: prog.num_slots,
        compact_ret_slot: prog.ret_slot,
        frame_bytes: plan.frame_bytes,
        static_stack_bound_bytes: alloc_map.static_stack_bound_bytes,
        callee_saved_pushed: alloc_map.callee_saved_pushed,
        lean_binary_sha256,
        lean_ms: lean_out.elapsed_ms,
        axioms,
        independent_kernel_recheck,
        release_receipt_blake3: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regalloc_semantics_blake3_matches_compiled_pin() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (actual, _) =
            read_and_hash_regalloc_semantics(&proof_dir).expect("read X86_64RegAllocSem.lean");
        assert_eq!(
            actual, PINNED_REGALLOC_SEMANTICS_BLAKE3,
            "update PINNED_REGALLOC_SEMANTICS_BLAKE3 to `{actual}`"
        );
    }

    #[test]
    fn regalloc_alloc_map_rejects_unknown_fields_and_duplicate_keys() {
        let bad_unknown = r#"{
            "schema": "noble-regalloc-map/v1",
            "fn_name": "f",
            "ssa_blake3": "0000000000000000000000000000000000000000000000000000000000000000",
            "num_slots": 4,
            "ret_slot": 0,
            "slot_locations": [],
            "callee_saved_pushed": [],
            "frame_bytes": 0,
            "static_stack_bound_bytes": 0,
            "reg_pool": [],
            "regs_allocated": 0,
            "spilled_slots": 0,
            "spill_frame_slots": 0,
            "const_folded_slots": 0,
            "fused_cond_slots": 0,
            "dead_slots": 0,
            "tactic": "by sorry"
        }"#;
        let err = parse_regalloc_alloc_map_data_only(bad_unknown)
            .expect_err("unknown field / tactic smuggling must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        let bad_dup = r#"{
            "schema": "noble-regalloc-map/v1",
            "schema": "noble-regalloc-map/v1"
        }"#;
        let err_dup = parse_regalloc_alloc_map_data_only(bad_dup)
            .expect_err("duplicate JSON keys must fail closed");
        assert_eq!(err_dup.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_alloc_map_rejects_color_collision_and_missing_callee_save() {
        let ssa_src = r#"
fn cap_attenuate_test(%rights: i64, %mask: i64, %a2: i64, %a3: i64) -> i64 {
  %c1f = const 31
  %m = i64.and %mask, %c1f
  %r = i64.and %rights, %m
  %mix = i64.xor %a2, %a3
  %c0 = const 0
  %z = i64.and %mix, %c0
  %out = i64.or %r, %z
  ret %out
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(ssa_src, &reg).expect("parse ssa");
        let n = parsed.num_slots();

        // Missing callee-saved `rbx` from `callee_saved_pushed`
        let mut slots = Vec::new();
        let regs = ["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"];
        let mut r_idx = 0usize;
        let mut reg_cnt = 0usize;
        let mut const_cnt = 0usize;
        for s in 0..n {
            if s == 4 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 31 },
                });
                const_cnt += 1;
            } else if s == 8 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 0 },
                });
                const_cnt += 1;
            } else {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: regs[r_idx].to_string(),
                    },
                });
                r_idx += 1;
                reg_cnt += 1;
            }
        }
        let bad_missing_cs = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: parsed.ssa_blake3().to_string(),
            num_slots: n,
            ret_slot: parsed.ret_slot(),
            slot_locations: slots.clone(),
            callee_saved_pushed: vec![], // missing rbx, r12, ...
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            reg_pool: ALLOCATABLE_REG_NAMES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            regs_allocated: reg_cnt,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: const_cnt,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let err = validate_and_build_consumer_plan_and_prog(&parsed, &bad_missing_cs)
            .expect_err("missing callee-saved register must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        // Color collision: slot 1 also assigned `r8`
        let mut collided = bad_missing_cs;
        collided.callee_saved_pushed = vec![
            "rbx".to_string(),
            "r12".to_string(),
            "r13".to_string(),
            "r14".to_string(),
            "r15".to_string(),
        ];
        collided.static_stack_bound_bytes = 40;
        collided.slot_locations[1].location = RegallocAllocSlotLoc::Reg {
            reg: "r8".to_string(),
        };
        let err_col = validate_and_build_consumer_plan_and_prog(&parsed, &collided)
            .expect_err("register-color collision must fail closed");
        assert_eq!(err_col.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_rogue_olean_in_olean_dir_fails_closed_and_never_enters_lean_path() {
        let sandbox = RegallocSandbox::create().expect("create sandbox");
        let caller_olean_dir = sandbox.root.join("caller_untrusted_oleans");
        fs::create_dir_all(&caller_olean_dir).expect("mkdir caller_olean_dir");
        fs::write(
            caller_olean_dir.join("X86_64RegAllocSem.olean"),
            b"ROGUE_STALE_OLEAN_PAYLOAD",
        )
        .expect("write rogue olean");
        fs::write(
            caller_olean_dir.join("RogueShadow.olean"),
            b"ROGUE_SHADOW_PAYLOAD",
        )
        .expect("write rogue shadow");

        // (a) Unauthenticated cached `.olean` without pin MUST fail closed!
        let err_unpinned = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox,
            10_000,
            &LeanTrustOptions::default(),
        )
        .expect_err("unauthenticated X86_64RegAllocSem.olean must fail closed");
        assert_eq!(err_unpinned.code, "E_RELEASE_BASE_UNAUTHENTICATED");

        // (b) Wrong pin MUST fail closed (using a fresh sandbox so staging dir is empty)!
        let sandbox_b = RegallocSandbox::create().expect("sandbox_b");
        let mut wrong_pin_trust = LeanTrustOptions::default();
        wrong_pin_trust
            .expected_olean_blake3
            .insert("X86_64RegAllocSem".to_string(), "0".repeat(64));
        let err_wrong_pin = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox_b,
            10_000,
            &wrong_pin_trust,
        )
        .expect_err("mismatched X86_64RegAllocSem.olean pin must fail closed");
        assert_eq!(err_wrong_pin.code, "E_RELEASE_BASE_TAMPERED");

        // (c) `LEAN_PATH` strictly contains `[out_olean, staged_base]` and NEVER raw `caller_olean_dir`.
        let paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_ne!(paths[0], caller_olean_dir.as_path());
        assert_ne!(paths[1], caller_olean_dir.as_path());
        assert!(!sandbox.staged_base.join("RogueShadow.olean").exists());
    }

    #[test]
    fn regalloc_trust_model_downgrades_on_any_override_or_unpinned_flag() {
        let pinned_sha = PINNED_LEAN_435_BINARY_SHA256;
        assert_eq!(
            compute_regalloc_trust_model(true, true, &LeanTrustOptions::default(), pinned_sha),
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
        );
        let with_lean_override = LeanTrustOptions {
            expected_lean_sha256: Some(pinned_sha.to_string()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lean_override, pinned_sha),
            "unpinned-dev"
        );
        let with_lib_override = LeanTrustOptions {
            expected_libleanshared_sha256: Some("0".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lib_override, pinned_sha),
            "unpinned-dev"
        );
    }
}
