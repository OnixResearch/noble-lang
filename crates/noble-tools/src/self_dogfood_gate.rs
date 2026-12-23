#![forbid(unsafe_code)]
//! RSI Loop #5: Self-Hosted `.nssa` Dogfood Gate & Mandatory Spec-Breaker Anti-Goodharting Gate.
//!
//! Executes Noble's own self-hosted pure `.nssa` kernels directly on real repository inputs and
//! fail-closed adversarial negative controls:
//! 1. `kernels/dogfood/noble_hygiene_scan.nssa`: single-pass TCB hygiene scanner catching
//!    `unsafe`, `#[allow(`, `/nix/store/`, `sorry`, `native_decide`, and `bv_decide`.
//! 2. `kernels/dogfood/noble_alpha_hash_prep.nssa`: deterministic `.nssa` source normalizer
//!    cross-checked byte-for-byte (100% parity + idempotence) against a Rust reference
//!    implementation and paired with alpha-normalized `ssa_blake3` canonical hashing.
//! 3. `kernels/gatekeeper/agent_eval_admit.nssa`: constant-time BLAKE3 digest, capability
//!    attenuation, resource ceiling, ISA subset, and monotonic anti-replay nonce gatekeeper
//!    for RSI candidate evaluation requests.
//! 4. Mandatory Spec-Breaker Anti-Goodharting Gate (`run_spec_breaker_preflight`): verifies
//!    Dual-Spec Dossiers via `noble-spec-dossier`, enforcing frozen status, canonical BLAKE3
//!    integrity, **100% mutation kill rate** (`E_SPEC_MUTANT_SURVIVED` fails closed), zero
//!    blocking Spec-Breaker loophole findings, and 6-class adversarial red-team telemetry.
//!
//! Strict TCB invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `.unwrap()`/`.expect()` outside tests,
//!   ZERO `..` struct wildcards in validation/digest/binding functions.
//! - Honest trust role: `self_dogfood_preflight_gate` / `spec_breaker_anti_goodhart_preflight`
//!   with `execution_admitted: false` (never fabricates Option B Lean kernel admission).

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_spec_dossier::dossier::{verify_dossier_str, VerifyDossierOptions};
use noble_spec_dossier::spec_breaker::{
    audit_dossier_object, list_committed_dossiers, red_team_dossier_object,
    run_spec_breaker_self_test, RiskGrade, E_SPEC_REDTEAM_EXPLOIT_FOUND,
};
use noble_ssa_ast::{
    parse_store_world_ssa, LoadWidth, ScalarBinOp, StoreWidth, StoreWorldSsaProgram,
    StoreWorldStmt,
};
use noble_verify_core::pqc_lms::encode_hex;
use serde::Serialize;
use serde_json::Value;

/// Canonical JSON schema for `noble dogfood-gate --json`.
pub const DOGFOOD_GATE_SCHEMA_V1: &str = "noble.dogfood-gate.v1";
/// Canonical JSON schema for `noble spec-breaker-gate --json`.
pub const SPEC_BREAKER_GATE_SCHEMA_V1: &str = "noble.spec-breaker-gate.v1";

/// Honest trust-role tag for self-dogfood preflight reports (never admits execution).
pub const DOGFOOD_TRUST_ROLE: &str = "self_dogfood_preflight_gate";
/// Honest trust-role tag for Spec-Breaker preflight reports (never admits execution).
pub const SPEC_BREAKER_PREFLIGHT_TRUST_ROLE: &str = "spec_breaker_anti_goodhart_preflight";

/// Canonical error code surfaced when any mutant survives (< 100% mutation kill rate).
pub const E_SPEC_MUTANT_SURVIVED: &str = "E_SPEC_MUTANT_SURVIVED";

/// Maximum source buffer length accepted by `noble_hygiene_scan.nssa` and `noble_alpha_hash_prep.nssa`.
pub const MAX_DOGFOOD_BUFFER_BYTES: usize = 65_536;
/// Maximum file size read for a Dual-Spec Dossier JSON (4 MiB).
pub const MAX_DOSSIER_FILE_BYTES: u64 = 4 * 1024 * 1024;
/// Maximum `for` loop trip count permitted in the bounded `.nssa` AST evaluator.
pub const MAX_EVAL_FOR_ITERS: u64 = 1_000_000;

/// Bit 0 of `noble_hygiene_scan.nssa` violation mask: `unsafe`.
pub const HYGIENE_BIT_UNSAFE: u64 = 1;
/// Bit 1 of `noble_hygiene_scan.nssa` violation mask: `#[allow(`.
pub const HYGIENE_BIT_ALLOW_ATTR: u64 = 2;
/// Bit 2 of `noble_hygiene_scan.nssa` violation mask: `/nix/store/`.
pub const HYGIENE_BIT_NIX_STORE: u64 = 4;
/// Bit 3 of `noble_hygiene_scan.nssa` violation mask: `sorry` / `native_decide` / `bv_decide`.
pub const HYGIENE_BIT_LEAN_BYPASS: u64 = 8;

/// Relative path to self-hosted `noble_hygiene_scan.nssa`.
pub const HYGIENE_SCAN_KERNEL_REL: &str = "kernels/dogfood/noble_hygiene_scan.nssa";
/// Relative path to self-hosted `noble_alpha_hash_prep.nssa`.
pub const ALPHA_HASH_PREP_KERNEL_REL: &str = "kernels/dogfood/noble_alpha_hash_prep.nssa";
/// Relative path to self-hosted `agent_eval_admit.nssa`.
pub const AGENT_EVAL_ADMIT_KERNEL_REL: &str = "kernels/gatekeeper/agent_eval_admit.nssa";

/// Wire magic `"NOBLEADM"` LE required by `agent_eval_admit.nssa`.
pub const AGENT_EVAL_MAGIC: u64 = 0x4D44_4145_4C42_4F4E;
/// Wire format version `1` required by `agent_eval_admit.nssa`.
pub const AGENT_EVAL_VERSION: u32 = 1;
/// Fixed header byte size (`128`) required by `agent_eval_admit.nssa`.
pub const AGENT_EVAL_HEADER_BYTES: usize = 128;
/// Fixed policy + audit buffer size (`128`) required by `agent_eval_admit.nssa`.
pub const AGENT_EVAL_POLICY_BYTES: usize = 128;
/// Maximum wire manifest length (`4096`) accepted by `agent_eval_admit.nssa`.
pub const AGENT_EVAL_MAX_MANIFEST_BYTES: usize = 4096;

/// `DRY_RUN` flag bit (`1`) for `agent_eval_admit.nssa` (does not advance `last_seen_nonce`).
pub const AGENT_EVAL_FLAG_DRY_RUN: u64 = 1;

const REGION_SRC_BASE: u64 = 0x0010_0000;
const REGION_DST_BASE: u64 = 0x0020_0000;

/// TCB crate source directories scanned dynamically by `noble_hygiene_scan.nssa` (mode 1)
/// in addition to [`DOGFOOD_HYGIENE_SCAN_TARGETS`].
const DOGFOOD_HYGIENE_SCAN_DIRS: &[&str] = &[
    "crates/noble-pcc/src",
    "crates/noble-pcc-core/src",
    "crates/noble-pcc-elf-core/src",
    "crates/noble-ssa-ast/src",
    "crates/noble-verified-cores/src",
    "crates/noble-verify-core/src",
    "crates/noble-witness-check/src",
];

/// Kernel directories whose `.nssa` files (`<= 65,536 B`) are normalized live by
/// `noble_alpha_hash_prep.nssa` for 100% byte-for-byte parity & idempotence.
const DOGFOOD_ALPHA_HASH_DIRS: &[&str] = &[
    "kernels/dogfood",
    "kernels/gatekeeper",
    "kernels/fleet",
    "kernels/verify",
];

fn collect_sorted_files_with_ext(repo_root: &Path, dir_rel: &str, ext: &str) -> Vec<String> {
    let dir_path = repo_root.join(dir_rel);
    let mut stack = vec![dir_path];
    let mut out = Vec::new();
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(meta) = fs::symlink_metadata(&path) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_file()
                && path.extension().and_then(|e| e.to_str()) == Some(ext)
            {
                if let Ok(rel) = path.strip_prefix(repo_root) {
                    out.push(rel.to_string_lossy().replace('\\', "/"));
                }
            }
        }
    }
    out.sort();
    out
}

/// Representative clean repo Rust/Lean sources scanned live by `noble_hygiene_scan.nssa`
/// during `noble dogfood-gate` / `cargo xtask dev-check` Stage 4.
const DOGFOOD_HYGIENE_SCAN_TARGETS: &[&str] = &[
    "crates/noble-pcc-core/src/dossier_gate_core.rs",
    "crates/noble-ssa-ast/src/lib.rs",
    "crates/noble-ssa-ast/src/ast.rs",
    "crates/noble-tools/src/lib.rs",
    "crates/noble-tools/src/self_dogfood_gate.rs",
    "verification/gpu-lower/proofs/NobleBaseDefs.lean",
    "verification/gpu-lower/proofs/NobleOptionBTactics.lean",
];

/// Representative `.nssa` kernels normalized live by `noble_alpha_hash_prep.nssa`
/// with 100% byte-for-byte parity vs Rust reference and idempotence verification.
const DOGFOOD_ALPHA_HASH_TARGETS: &[&str] = &[
    "fixtures/pilot/mem_fill.nssa",
    HYGIENE_SCAN_KERNEL_REL,
    ALPHA_HASH_PREP_KERNEL_REL,
    AGENT_EVAL_ADMIT_KERNEL_REL,
];

/// Structured fail-closed error returned by `self_dogfood_gate` operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DogfoodGateError {
    pub code: &'static str,
    pub message: String,
}

impl DogfoodGateError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for DogfoodGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for DogfoodGateError {}

// ---------------------------------------------------------------------------
// Bounded Safe Flat-Region Evaluator for Leaf `StoreWorldSsaProgram`
// ---------------------------------------------------------------------------

/// A single bounded memory region mapped into the leaf `.nssa` AST evaluator.
#[derive(Clone, Debug)]
pub struct EvalMemRegion {
    pub base: u64,
    pub writable: bool,
    pub bytes: Vec<u8>,
}

impl EvalMemRegion {
    pub fn read_only(base: u64, bytes: Vec<u8>) -> Self {
        Self {
            base,
            writable: false,
            bytes,
        }
    }

    pub fn writable(base: u64, bytes: Vec<u8>) -> Self {
        Self {
            base,
            writable: true,
            bytes,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalLoopFlow {
    Continue,
    Break,
}

fn eval_scalar_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Shr => a.wrapping_shr(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn region_read_bytes(
    regions: &[EvalMemRegion],
    addr: u64,
    len: usize,
) -> Result<[u8; 8], DogfoodGateError> {
    let len_u64 = u64::try_from(len).map_err(|_| {
        DogfoodGateError::new("E_NSSA_EVAL_OOB", "load width exceeds u64 address space")
    })?;
    let end_addr = addr.checked_add(len_u64).ok_or_else(|| {
        DogfoodGateError::new(
            "E_NSSA_EVAL_OOB",
            format!("load at 0x{addr:x}+{len} overflows u64 address space"),
        )
    })?;
    for region in regions {
        let reg_len_u64 = u64::try_from(region.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = region.base.checked_add(reg_len_u64) {
            if addr >= region.base && end_addr <= reg_end {
                let off = usize::try_from(addr - region.base).map_err(|_| {
                    DogfoodGateError::new("E_NSSA_EVAL_OOB", "offset exceeds usize")
                })?;
                let slice = region.bytes.get(off..off + len).ok_or_else(|| {
                    DogfoodGateError::new("E_NSSA_EVAL_OOB", "region read slice out of bounds")
                })?;
                let mut buf = [0u8; 8];
                buf[..len].copy_from_slice(slice);
                return Ok(buf);
            }
        }
    }
    Err(DogfoodGateError::new(
        "E_NSSA_EVAL_OOB",
        format!("out-of-bounds {len}-byte load at 0x{addr:x}"),
    ))
}

fn region_write_bytes(
    regions: &mut [EvalMemRegion],
    addr: u64,
    data: &[u8],
) -> Result<(), DogfoodGateError> {
    let len = data.len();
    let len_u64 = u64::try_from(len).map_err(|_| {
        DogfoodGateError::new("E_NSSA_EVAL_OOB", "store width exceeds u64 address space")
    })?;
    let end_addr = addr.checked_add(len_u64).ok_or_else(|| {
        DogfoodGateError::new(
            "E_NSSA_EVAL_OOB",
            format!("store at 0x{addr:x}+{len} overflows u64 address space"),
        )
    })?;
    for region in regions {
        let reg_len_u64 = u64::try_from(region.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = region.base.checked_add(reg_len_u64) {
            if addr >= region.base && end_addr <= reg_end {
                if !region.writable {
                    return Err(DogfoodGateError::new(
                        "E_NSSA_EVAL_RO_WRITE",
                        format!("forbidden store to read-only region at 0x{addr:x}"),
                    ));
                }
                let off = usize::try_from(addr - region.base).map_err(|_| {
                    DogfoodGateError::new("E_NSSA_EVAL_OOB", "offset exceeds usize")
                })?;
                let dst = region.bytes.get_mut(off..off + len).ok_or_else(|| {
                    DogfoodGateError::new("E_NSSA_EVAL_OOB", "region write slice out of bounds")
                })?;
                dst.copy_from_slice(data);
                return Ok(());
            }
        }
    }
    Err(DogfoodGateError::new(
        "E_NSSA_EVAL_OOB",
        format!("out-of-bounds {len}-byte store at 0x{addr:x}"),
    ))
}

fn eval_load_le(
    regions: &[EvalMemRegion],
    addr: u64,
    width: LoadWidth,
) -> Result<u64, DogfoodGateError> {
    let n = width.byte_len();
    let raw = region_read_bytes(regions, addr, n)?;
    Ok(u64::from_le_bytes(raw))
}

fn eval_load_be(
    regions: &[EvalMemRegion],
    addr: u64,
    width: LoadWidth,
) -> Result<u64, DogfoodGateError> {
    let n = width.byte_len();
    let raw = region_read_bytes(regions, addr, n)?;
    let mut acc = 0u64;
    for &b in &raw[..n] {
        acc = (acc << 8) | u64::from(b);
    }
    Ok(acc)
}

fn eval_store_le(
    regions: &mut [EvalMemRegion],
    addr: u64,
    width: StoreWidth,
    val: u64,
) -> Result<(), DogfoodGateError> {
    let n = width.byte_len();
    let le = val.to_le_bytes();
    region_write_bytes(regions, addr, &le[..n])
}

fn eval_store_be(
    regions: &mut [EvalMemRegion],
    addr: u64,
    width: StoreWidth,
    val: u64,
) -> Result<(), DogfoodGateError> {
    let n = width.byte_len();
    let be = val.to_be_bytes();
    region_write_bytes(regions, addr, &be[8 - n..8])
}

fn get_slot(slots: &[u64], idx: usize) -> Result<u64, DogfoodGateError> {
    slots.get(idx).copied().ok_or_else(|| {
        DogfoodGateError::new(
            "E_NSSA_EVAL_SLOT",
            format!("SSA slot index {idx} out of bounds (len={})", slots.len()),
        )
    })
}

fn set_slot(slots: &mut [u64], idx: usize, val: u64) -> Result<(), DogfoodGateError> {
    let slots_len = slots.len();
    let cell = slots.get_mut(idx).ok_or_else(|| {
        DogfoodGateError::new(
            "E_NSSA_EVAL_SLOT",
            format!("SSA slot index {idx} out of bounds (len={slots_len})"),
        )
    })?;
    *cell = val;
    Ok(())
}

fn eval_sw_stmt_regions(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [EvalMemRegion],
) -> Result<EvalLoopFlow, DogfoodGateError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(EvalLoopFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            set_slot(slots, *dst, *imm)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            let v = get_slot(slots, *src)?;
            set_slot(slots, *dst, v)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let lv = get_slot(slots, *lhs)?;
            let rv = get_slot(slots, *rhs)?;
            set_slot(slots, *dst, eval_scalar_binop(*op, lv, rv))?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let v = eval_load_le(regions, addr, *width)?;
            set_slot(slots, *dst, v)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let v = eval_load_be(regions, addr, *width)?;
            set_slot(slots, *dst, v)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let v = get_slot(slots, *val)?;
            eval_store_le(regions, addr, *width, v)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let addr = get_slot(slots, *base)?.wrapping_add(get_slot(slots, *idx)?);
            let v = get_slot(slots, *val)?;
            eval_store_be(regions, addr, *width, v)?;
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(DogfoodGateError::new(
            "E_NSSA_EVAL_UNSUPPORTED_CALL",
            format!("leaf evaluator does not support built-in call `#{callee_hash}`"),
        )),
        StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(DogfoodGateError::new(
            "E_NSSA_EVAL_UNSUPPORTED_CALL",
            format!("leaf evaluator does not support call_sw `#{callee_hash}`"),
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if get_slot(slots, *cond)? != 0 {
                eval_sw_stmt_regions(then_body, slots, regions)
            } else {
                eval_sw_stmt_regions(else_body, slots, regions)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = get_slot(slots, *count_slot)?;
            if cnt > MAX_EVAL_FOR_ITERS {
                return Err(DogfoodGateError::new(
                    "E_NSSA_EVAL_LOOP_CAP",
                    format!("for loop trip count {cnt} exceeds cap {MAX_EVAL_FOR_ITERS}"),
                ));
            }
            set_slot(slots, *iter_slot, 0)?;
            for i in 0..cnt {
                match eval_sw_stmt_regions(body, slots, regions)? {
                    EvalLoopFlow::Continue => {
                        set_slot(slots, *iter_slot, i.wrapping_add(1))?;
                    }
                    EvalLoopFlow::Break => break,
                }
            }
            Ok(EvalLoopFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if get_slot(slots, *cond_slot)? != 0 {
                Ok(EvalLoopFlow::Break)
            } else {
                Ok(EvalLoopFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => match eval_sw_stmt_regions(a, slots, regions)? {
            EvalLoopFlow::Continue => eval_sw_stmt_regions(b, slots, regions),
            EvalLoopFlow::Break => Ok(EvalLoopFlow::Break),
        },
    }
}

/// Evaluate a parsed leaf [`StoreWorldSsaProgram`] over explicitly bounded memory regions.
///
/// Mirrors `noble_ssa::nssa_store_world_ir::eval_store_world_ssa` semantics bit-for-bit while
/// enforcing strict region bounds and read-only protection.
pub fn eval_store_world_ast_in_regions(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    regions: &mut [EvalMemRegion],
) -> Result<u64, DogfoodGateError> {
    if prog.num_slots() < prog.arity().max(4) || prog.ret_slot() >= prog.num_slots() {
        return Err(DogfoodGateError::new(
            "E_NSSA_EVAL_LAYOUT",
            format!(
                "invalid slot layout for `{}` (arity={}, num_slots={}, ret_slot={})",
                prog.fn_name(),
                prog.arity(),
                prog.num_slots(),
                prog.ret_slot()
            ),
        ));
    }
    if prog.arity() > 4 {
        return Err(DogfoodGateError::new(
            "E_NSSA_EVAL_ARITY",
            format!(
                "4-arg evaluator cannot invoke `{}` with arity {}",
                prog.fn_name(),
                prog.arity()
            ),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    let copy_len = prog.arity().min(4);
    slots[..copy_len].copy_from_slice(&args[..copy_len]);
    match eval_sw_stmt_regions(prog.body(), &mut slots, regions)? {
        EvalLoopFlow::Continue => get_slot(&slots, prog.ret_slot()),
        EvalLoopFlow::Break => Err(DogfoodGateError::new(
            "E_SW_BREAK_OUTSIDE_LOOP",
            "break_if escaped top-level StoreWorld body outside any `for` loop",
        )),
    }
}

fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, DogfoodGateError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_IO",
            format!("failed reading metadata for {label} `{}`: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_SYMLINK_FORBIDDEN",
            format!("symlink rejected for {label} `{}`", path.display()),
        ));
    }
    if !meta.is_file() {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_NOT_FILE",
            format!("{label} `{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_FILE_TOO_LARGE",
            format!(
                "{label} `{}` size {} exceeds cap {max_bytes}",
                path.display(),
                meta.len()
            ),
        ));
    }
    let file = fs::File::open(path).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_IO",
            format!("failed opening {label} `{}`: {e}", path.display()),
        )
    })?;
    let mut out = Vec::new();
    let limit = max_bytes.saturating_add(1);
    file.take(limit).read_to_end(&mut out).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_IO",
            format!("failed reading {label} `{}`: {e}", path.display()),
        )
    })?;
    if u64::try_from(out.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_FILE_TOO_LARGE",
            format!("{label} `{}` grew past cap {max_bytes} during read", path.display()),
        ));
    }
    Ok(out)
}

fn load_and_parse_nssa_kernel(
    repo_root: &Path,
    rel_path: &str,
) -> Result<(String, StoreWorldSsaProgram), DogfoodGateError> {
    let full = repo_root.join(rel_path);
    let raw_bytes = read_regular_file_bounded(&full, 1024 * 1024, rel_path)?;
    let source = String::from_utf8(raw_bytes).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_UTF8",
            format!("kernel `{rel_path}` is not valid UTF-8: {e}"),
        )
    })?;
    let prog = parse_store_world_ssa(&source).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_KERNEL_PARSE",
            format!("failed parsing `{rel_path}` ({}): {}", e.code, e.message),
        )
    })?;
    Ok((source, prog))
}

fn verify_kernel_regalloc_text_bytes(source: &str, rel_path: &str) -> Result<(usize, String), DogfoodGateError> {
    let art = compile_store_world_ssa_regalloc(source, None).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_LOWER_FAIL",
            format!("regalloc compilation failed for `{rel_path}` ({}): {}", e.code, e.message),
        )
    })?;
    Ok((art.text_bytes.len(), art.text_blake3))
}

// ---------------------------------------------------------------------------
// Kernel #1: `noble_hygiene_scan.nssa`
// ---------------------------------------------------------------------------

/// Decoded 32-byte scan report produced by `kernels/dogfood/noble_hygiene_scan.nssa`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HygieneScanOutcome {
    pub return_code: i64,
    pub violation_mask: u64,
    pub violation_count: u64,
    pub first_violation_offset: Option<u64>,
    pub scanned_bytes: u64,
    pub clean: bool,
}

fn read_u64_le_at(buf: &[u8], off: usize) -> Result<u64, DogfoodGateError> {
    let slice = buf.get(off..off + 8).ok_or_else(|| {
        DogfoodGateError::new("E_DOGFOOD_REPORT_SHORT", "kernel output buffer truncated")
    })?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

/// Execute `noble_hygiene_scan.nssa` over `src` with the given `len_override` (if testing OOB
/// rejection) and `mode` (`0` = raw strict scan, `1` = source-aware code-only TCB audit).
pub fn eval_hygiene_scan_kernel(
    prog: &StoreWorldSsaProgram,
    src: &[u8],
    len_arg: u64,
    mode: u64,
) -> Result<HygieneScanOutcome, DogfoodGateError> {
    let mut regions = [
        EvalMemRegion::read_only(REGION_SRC_BASE, src.to_vec()),
        EvalMemRegion::writable(REGION_DST_BASE, vec![0u8; 32]),
    ];
    let raw_rc = eval_store_world_ast_in_regions(
        prog,
        [REGION_SRC_BASE, REGION_DST_BASE, len_arg, mode],
        &mut regions,
    )?;
    let rc = raw_rc as i64;
    let out = &regions[1].bytes;
    let first_raw = read_u64_le_at(out, 0)?;
    let count = read_u64_le_at(out, 8)?;
    let mask = read_u64_le_at(out, 16)?;
    let scanned = read_u64_le_at(out, 24)?;
    let first_violation_offset = if rc < 0 || first_raw == u64::MAX {
        None
    } else {
        Some(first_raw)
    };
    Ok(HygieneScanOutcome {
        return_code: rc,
        violation_mask: mask,
        violation_count: count,
        first_violation_offset,
        scanned_bytes: scanned,
        clean: rc == 0 && mask == 0 && count == 0,
    })
}

/// Convenience wrapper scanning a byte buffer with `len = src.len()`.
pub fn run_nssa_hygiene_scan(
    prog: &StoreWorldSsaProgram,
    src: &[u8],
    mode: u64,
) -> Result<HygieneScanOutcome, DogfoodGateError> {
    let len_u64 = u64::try_from(src.len()).unwrap_or(u64::MAX);
    eval_hygiene_scan_kernel(prog, src, len_u64, mode)
}

/// Scan an arbitrarily large UTF-8/byte source file by splitting on newline boundaries into
/// chunks `<= MAX_DOGFOOD_BUFFER_BYTES` (65,536 B) and executing `noble_hygiene_scan.nssa`
/// over every chunk.
pub fn run_nssa_hygiene_scan_chunked(
    prog: &StoreWorldSsaProgram,
    src: &[u8],
    mode: u64,
) -> Result<HygieneScanOutcome, DogfoodGateError> {
    if src.len() <= MAX_DOGFOOD_BUFFER_BYTES {
        return run_nssa_hygiene_scan(prog, src, mode);
    }

    let mut offset = 0usize;
    let mut agg_mask = 0u64;
    let mut agg_count = 0u64;
    let mut first_off: Option<u64> = None;
    let mut agg_scanned = 0u64;

    while offset < src.len() {
        let max_end = offset
            .saturating_add(MAX_DOGFOOD_BUFFER_BYTES)
            .min(src.len());
        let chunk_end = if max_end < src.len() {
            match src[offset..max_end].iter().rposition(|&b| b == b'\n') {
                Some(nl) if nl > 0 => offset.saturating_add(nl).saturating_add(1),
                _ => max_end,
            }
        } else {
            max_end
        };
        let chunk = &src[offset..chunk_end];
        let res = run_nssa_hygiene_scan(prog, chunk, mode)?;
        if res.return_code < 0 {
            return Ok(res);
        }
        agg_mask |= res.violation_mask;
        agg_count = agg_count.saturating_add(res.violation_count);
        agg_scanned = agg_scanned.saturating_add(res.scanned_bytes);
        if first_off.is_none() {
            if let Some(rel_off) = res.first_violation_offset {
                let base_u64 = u64::try_from(offset).unwrap_or(u64::MAX);
                first_off = Some(base_u64.saturating_add(rel_off));
            }
        }
        offset = chunk_end;
    }

    Ok(HygieneScanOutcome {
        return_code: agg_mask as i64,
        violation_mask: agg_mask,
        violation_count: agg_count,
        first_violation_offset: first_off,
        scanned_bytes: agg_scanned,
        clean: agg_mask == 0 && agg_count == 0,
    })
}

/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments (preserving
/// newlines so line numbers remain exact) while keeping string literals intact.
#[must_use]
pub fn strip_lean_comments(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_str = false;
    let mut esc = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
                out.push(b'\n');
            }
            i = i.saturating_add(1);
            continue;
        }
        if block_depth > 0 {
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
                block_depth = block_depth.saturating_add(1);
                i = i.saturating_add(2);
            } else if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                block_depth = block_depth.saturating_sub(1);
                i = i.saturating_add(2);
            } else {
                if b == b'\n' {
                    out.push(b'\n');
                }
                i = i.saturating_add(1);
            }
            continue;
        }
        if in_str {
            out.push(b);
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            i = i.saturating_add(1);
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            block_depth = 1;
            out.push(b' ');
            i = i.saturating_add(2);
            continue;
        }
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            in_line_comment = true;
            out.push(b' ');
            i = i.saturating_add(2);
            continue;
        }
        if b == b'"' {
            in_str = true;
        }
        out.push(b);
        i = i.saturating_add(1);
    }

    String::from_utf8(out).unwrap_or_default()
}

/// Check whether a Lean source buffer contains a standalone non-comment `admit` keyword
/// (supplementing `noble_hygiene_scan.nssa`'s `sorry`/`native_decide`/`bv_decide` bits).
#[must_use]
pub fn detect_lean_admit_keyword(source: &str) -> Option<usize> {
    let stripped = strip_lean_comments(source);
    for (idx, raw) in stripped.lines().enumerate() {
        let bytes = raw.as_bytes();
        let needle = b"admit";
        if bytes.len() < needle.len() {
            continue;
        }
        let mut pos = 0usize;
        while pos + needle.len() <= bytes.len() {
            if &bytes[pos..pos + needle.len()] == needle {
                let prev_is_id = pos > 0
                    && (bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_');
                let next_is_id = pos + needle.len() < bytes.len()
                    && (bytes[pos + needle.len()].is_ascii_alphanumeric()
                        || bytes[pos + needle.len()] == b'_');
                if !prev_is_id && !next_is_id {
                    return Some(idx.saturating_add(1));
                }
            }
            pos = pos.saturating_add(1);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Kernel #2: `noble_alpha_hash_prep.nssa`
// ---------------------------------------------------------------------------

/// Result of executing `kernels/dogfood/noble_alpha_hash_prep.nssa` + Rust reference parity check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AlphaHashPrepOutcome {
    pub return_code: i64,
    pub normalized_bytes: Vec<u8>,
    pub normalized_blake3: Option<String>,
    pub parity_verified: bool,
    pub idempotent: bool,
}

/// Exact Rust reference implementation of `noble_alpha_hash_prep.nssa` for 100% parity checking.
pub fn reference_alpha_hash_prep(src: &[u8], len_arg: u64, flags: u64) -> Result<Vec<u8>, i64> {
    if len_arg > MAX_DOGFOOD_BUFFER_BYTES as u64 {
        return Err(-1);
    }
    if flags > 1 {
        return Err(-2);
    }
    let len = usize::try_from(len_arg).map_err(|_| -1)?;
    let slice = src.get(..len).ok_or(-1)?;
    let strip_comments = flags == 0;

    let mut out = Vec::with_capacity(len);
    let mut in_comment = false;
    let mut pending_space = false;
    let mut skip_next = false;

    for i in 0..len {
        let b = slice[i];
        if skip_next {
            skip_next = false;
            continue;
        }
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
            continue;
        }
        if strip_comments && b == b'/' && i + 1 < len && slice[i + 1] == b'/' {
            in_comment = true;
            skip_next = true;
            if !out.is_empty() {
                pending_space = true;
            }
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            if !out.is_empty() {
                pending_space = true;
            }
        } else {
            if pending_space {
                out.push(b' ');
                pending_space = false;
            }
            out.push(b);
        }
    }
    Ok(out)
}

/// Execute `noble_alpha_hash_prep.nssa` and cross-check 100% byte-for-byte parity against
/// [`reference_alpha_hash_prep`] plus unconditional idempotence for `flags == 0`.
pub fn eval_alpha_hash_prep_kernel(
    prog: &StoreWorldSsaProgram,
    src: &[u8],
    len_arg: u64,
    flags: u64,
) -> Result<AlphaHashPrepOutcome, DogfoodGateError> {
    let dst_cap = src.len().min(MAX_DOGFOOD_BUFFER_BYTES);
    let mut regions = [
        EvalMemRegion::read_only(REGION_SRC_BASE, src.to_vec()),
        EvalMemRegion::writable(REGION_DST_BASE, vec![0u8; dst_cap]),
    ];
    let raw_rc = eval_store_world_ast_in_regions(
        prog,
        [REGION_SRC_BASE, REGION_DST_BASE, len_arg, flags],
        &mut regions,
    )?;
    let rc = raw_rc as i64;
    let ref_res = reference_alpha_hash_prep(src, len_arg, flags);

    if rc < 0 {
        let parity_verified = ref_res == Err(rc);
        return Ok(AlphaHashPrepOutcome {
            return_code: rc,
            normalized_bytes: Vec::new(),
            normalized_blake3: None,
            parity_verified,
            idempotent: false,
        });
    }

    let out_len = usize::try_from(rc).map_err(|_| {
        DogfoodGateError::new("E_DOGFOOD_ALPHA_LEN", "negative or overflowing out_len")
    })?;
    let normalized_bytes = regions[1]
        .bytes
        .get(..out_len)
        .ok_or_else(|| {
            DogfoodGateError::new(
                "E_DOGFOOD_ALPHA_LEN",
                format!("kernel returned out_len={out_len} exceeding dst capacity {dst_cap}"),
            )
        })?
        .to_vec();
    let parity_verified = match ref_res {
        Ok(ref expected) => expected == &normalized_bytes,
        Err(_) => false,
    };

    let idempotent = if flags == 0 {
        let len2 = u64::try_from(normalized_bytes.len()).unwrap_or(u64::MAX);
        let mut regions2 = [
            EvalMemRegion::read_only(REGION_SRC_BASE, normalized_bytes.clone()),
            EvalMemRegion::writable(REGION_DST_BASE, vec![0u8; normalized_bytes.len()]),
        ];
        let rc2 = eval_store_world_ast_in_regions(
            prog,
            [REGION_SRC_BASE, REGION_DST_BASE, len2, 0],
            &mut regions2,
        )? as i64;
        if let Ok(len2_usize) = usize::try_from(rc2) {
            regions2[1]
                .bytes
                .get(..len2_usize)
                .is_some_and(|b2| b2 == normalized_bytes.as_slice())
        } else {
            false
        }
    } else {
        true
    };

    let normalized_blake3 = Some(encode_hex(blake3::hash(&normalized_bytes).as_bytes()));
    Ok(AlphaHashPrepOutcome {
        return_code: rc,
        normalized_bytes,
        normalized_blake3,
        parity_verified,
        idempotent,
    })
}

/// Convenience wrapper normalizing `src` with `len = src.len()` and `flags = 0`.
pub fn run_nssa_alpha_hash_prep(
    prog: &StoreWorldSsaProgram,
    src: &[u8],
    flags: u64,
) -> Result<AlphaHashPrepOutcome, DogfoodGateError> {
    let len_u64 = u64::try_from(src.len()).unwrap_or(u64::MAX);
    eval_alpha_hash_prep_kernel(prog, src, len_u64, flags)
}

/// Canonical alpha-normalized hash summary combining `noble_alpha_hash_prep.nssa` pre-normalization
/// and `noble_ssa_ast::parse_store_world_ssa` alpha-normalized `ssa_blake3`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CanonicalNssaAlphaHash {
    pub fn_name: String,
    pub prep_normalized_blake3: String,
    pub canonical_ssa_blake3: String,
    pub prep_parity_verified: bool,
    pub prep_idempotent: bool,
}

/// Pre-normalize `.nssa` source via `noble_alpha_hash_prep.nssa` (asserting 100% parity +
/// idempotence) and compute the alpha-normalized canonical `ssa_blake3`.
pub fn canonical_nssa_alpha_hash(
    prep_prog: &StoreWorldSsaProgram,
    nssa_source: &str,
) -> Result<CanonicalNssaAlphaHash, DogfoodGateError> {
    let prep = run_nssa_alpha_hash_prep(prep_prog, nssa_source.as_bytes(), 0)?;
    if prep.return_code < 0 || !prep.parity_verified || !prep.idempotent {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_ALPHA_PARITY",
            format!(
                "noble_alpha_hash_prep failed (rc={}, parity={}, idempotent={})",
                prep.return_code, prep.parity_verified, prep.idempotent
            ),
        ));
    }
    let parsed = parse_store_world_ssa(nssa_source).map_err(|e| {
        DogfoodGateError::new(
            "E_DOGFOOD_ALPHA_PARSE",
            format!("failed parsing .nssa source ({}): {}", e.code, e.message),
        )
    })?;
    let prep_normalized_blake3 = prep.normalized_blake3.ok_or_else(|| {
        DogfoodGateError::new("E_DOGFOOD_ALPHA_HASH", "missing normalized_blake3")
    })?;
    Ok(CanonicalNssaAlphaHash {
        fn_name: parsed.fn_name().to_string(),
        prep_normalized_blake3,
        canonical_ssa_blake3: parsed.ssa_blake3().to_string(),
        prep_parity_verified: prep.parity_verified,
        prep_idempotent: prep.idempotent,
    })
}

// ---------------------------------------------------------------------------
// Kernel #3: `agent_eval_admit.nssa`
// ---------------------------------------------------------------------------

/// Wire manifest input for `kernels/gatekeeper/agent_eval_admit.nssa`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentEvalManifest {
    pub magic: u64,
    pub version: u32,
    pub header_bytes: u32,
    pub declared_total_len: u64,
    pub reserved_zero_0: u64,
    pub artifact_blake3: [u8; 32],
    pub req_rights: u64,
    pub req_stack_bytes: u64,
    pub req_mem_bytes: u64,
    pub req_fuel: u64,
    pub required_isa: u64,
    pub nonce: u64,
    pub trailer_len: u64,
    pub reserved_zero_1: u64,
    pub trailer: Vec<u8>,
}

impl AgentEvalManifest {
    /// Construct a well-formed 128-byte header (+ optional trailer) manifest.
    #[must_use]
    pub fn valid(
        artifact_blake3: [u8; 32],
        req_rights: u64,
        req_stack_bytes: u64,
        req_mem_bytes: u64,
        req_fuel: u64,
        required_isa: u64,
        nonce: u64,
        trailer: Vec<u8>,
    ) -> Self {
        let trailer_len = u64::try_from(trailer.len()).unwrap_or(u64::MAX);
        let declared_total_len = (AGENT_EVAL_HEADER_BYTES as u64).saturating_add(trailer_len);
        Self {
            magic: AGENT_EVAL_MAGIC,
            version: AGENT_EVAL_VERSION,
            header_bytes: AGENT_EVAL_HEADER_BYTES as u32,
            declared_total_len,
            reserved_zero_0: 0,
            artifact_blake3,
            req_rights,
            req_stack_bytes,
            req_mem_bytes,
            req_fuel,
            required_isa,
            nonce,
            trailer_len,
            reserved_zero_1: 0,
            trailer,
        }
    }

    /// Encode into exact little-endian wire bytes matching `agent_eval_admit.nssa`.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let Self {
            magic,
            version,
            header_bytes,
            declared_total_len,
            reserved_zero_0,
            artifact_blake3,
            req_rights,
            req_stack_bytes,
            req_mem_bytes,
            req_fuel,
            required_isa,
            nonce,
            trailer_len,
            reserved_zero_1,
            trailer,
        } = self;

        let mut out = vec![0u8; AGENT_EVAL_HEADER_BYTES.saturating_add(trailer.len())];
        out[0..8].copy_from_slice(&magic.to_le_bytes());
        out[8..12].copy_from_slice(&version.to_le_bytes());
        out[12..16].copy_from_slice(&header_bytes.to_le_bytes());
        out[16..24].copy_from_slice(&declared_total_len.to_le_bytes());
        out[24..32].copy_from_slice(&reserved_zero_0.to_le_bytes());
        out[32..64].copy_from_slice(artifact_blake3);
        out[64..72].copy_from_slice(&req_rights.to_le_bytes());
        out[72..80].copy_from_slice(&req_stack_bytes.to_le_bytes());
        out[80..88].copy_from_slice(&req_mem_bytes.to_le_bytes());
        out[88..96].copy_from_slice(&req_fuel.to_le_bytes());
        out[96..104].copy_from_slice(&required_isa.to_le_bytes());
        out[104..112].copy_from_slice(&nonce.to_le_bytes());
        out[112..120].copy_from_slice(&trailer_len.to_le_bytes());
        out[120..128].copy_from_slice(&reserved_zero_1.to_le_bytes());
        out[128..].copy_from_slice(trailer);
        out
    }
}

/// 128-byte policy & anti-replay state buffer for `kernels/gatekeeper/agent_eval_admit.nssa`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentEvalPolicy {
    pub expected_blake3: [u8; 32],
    pub grant_rights: u64,
    pub max_stack_bytes: u64,
    pub max_mem_bytes: u64,
    pub max_fuel: u64,
    pub host_isa_mask: u64,
    pub policy_max_manifest_bytes: u64,
    pub reserved_policy_flags: u64,
    pub last_seen_nonce: u64,
}

impl AgentEvalPolicy {
    /// Encode into the 128-byte policy+audit wire buffer (`[96..128)` zeroed pre-call).
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let Self {
            expected_blake3,
            grant_rights,
            max_stack_bytes,
            max_mem_bytes,
            max_fuel,
            host_isa_mask,
            policy_max_manifest_bytes,
            reserved_policy_flags,
            last_seen_nonce,
        } = self;

        let mut out = vec![0u8; AGENT_EVAL_POLICY_BYTES];
        out[0..32].copy_from_slice(expected_blake3);
        out[32..40].copy_from_slice(&grant_rights.to_le_bytes());
        out[40..48].copy_from_slice(&max_stack_bytes.to_le_bytes());
        out[48..56].copy_from_slice(&max_mem_bytes.to_le_bytes());
        out[56..64].copy_from_slice(&max_fuel.to_le_bytes());
        out[64..72].copy_from_slice(&host_isa_mask.to_le_bytes());
        out[72..80].copy_from_slice(&policy_max_manifest_bytes.to_le_bytes());
        out[80..88].copy_from_slice(&reserved_policy_flags.to_le_bytes());
        out[88..96].copy_from_slice(&last_seen_nonce.to_le_bytes());
        out
    }
}

/// Decoded decision and audit trail written by `kernels/gatekeeper/agent_eval_admit.nssa`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AgentEvalAuditDecision {
    pub decision: i64,
    pub code: &'static str,
    pub allowed: bool,
    pub failed_check_mask: u64,
    pub effective_rights: u64,
    pub accepted_nonce: u64,
    pub updated_last_seen_nonce: u64,
}

/// Map `agent_eval_admit.nssa` integer return code to its canonical symbolic constant.
#[must_use]
pub const fn agent_eval_decision_code(rc: i64) -> &'static str {
    match rc {
        0 => "ADMIT_ALLOW",
        -1 => "E_ADMIT_TRUNCATED",
        -2 => "E_ADMIT_OVERSIZED",
        -3 => "E_ADMIT_BAD_MAGIC",
        -4 => "E_ADMIT_BAD_VERSION",
        -5 => "E_ADMIT_BAD_FRAMING",
        -6 => "E_ADMIT_DIGEST_MISMATCH",
        -7 => "E_ADMIT_CAP_ESCALATION",
        -8 => "E_ADMIT_STACK_EXCEEDED",
        -9 => "E_ADMIT_MEM_EXCEEDED",
        -10 => "E_ADMIT_FUEL_EXCEEDED",
        -11 => "E_ADMIT_ISA_MISMATCH",
        -12 => "E_ADMIT_REPLAY_NONCE",
        -13 => "E_ADMIT_BAD_POLICY",
        _ => "E_ADMIT_UNKNOWN",
    }
}

/// Execute `kernels/gatekeeper/agent_eval_admit.nssa` over raw manifest bytes and policy state.
pub fn eval_agent_eval_admit_raw(
    prog: &StoreWorldSsaProgram,
    manifest_bytes: &[u8],
    manifest_len_arg: u64,
    policy: &mut AgentEvalPolicy,
    flags: u64,
) -> Result<AgentEvalAuditDecision, DogfoodGateError> {
    let mut regions = [
        EvalMemRegion::read_only(REGION_SRC_BASE, manifest_bytes.to_vec()),
        EvalMemRegion::writable(REGION_DST_BASE, policy.encode()),
    ];
    let raw_rc = eval_store_world_ast_in_regions(
        prog,
        [REGION_SRC_BASE, REGION_DST_BASE, manifest_len_arg, flags],
        &mut regions,
    )?;
    let rc = raw_rc as i64;
    let pol_out = &regions[1].bytes;
    let updated_last_seen_nonce = read_u64_le_at(pol_out, 88)?;
    let audit_decision = read_u64_le_at(pol_out, 96)? as i64;
    let failed_check_mask = read_u64_le_at(pol_out, 104)?;
    let effective_rights = read_u64_le_at(pol_out, 112)?;
    let accepted_nonce = read_u64_le_at(pol_out, 120)?;

    if audit_decision != rc {
        return Err(DogfoodGateError::new(
            "E_DOGFOOD_ADMIT_AUDIT_MISMATCH",
            format!("agent_eval_admit audit.decision ({audit_decision}) != ret ({rc})"),
        ));
    }
    policy.last_seen_nonce = updated_last_seen_nonce;

    Ok(AgentEvalAuditDecision {
        decision: rc,
        code: agent_eval_decision_code(rc),
        allowed: rc == 0 && failed_check_mask == 0,
        failed_check_mask,
        effective_rights,
        accepted_nonce,
        updated_last_seen_nonce,
    })
}

/// Execute `agent_eval_admit.nssa` for a typed [`AgentEvalManifest`] and mutable [`AgentEvalPolicy`].
pub fn run_nssa_agent_eval_admit(
    prog: &StoreWorldSsaProgram,
    manifest: &AgentEvalManifest,
    policy: &mut AgentEvalPolicy,
    flags: u64,
) -> Result<AgentEvalAuditDecision, DogfoodGateError> {
    let wire = manifest.encode();
    let len_u64 = u64::try_from(wire.len()).unwrap_or(u64::MAX);
    eval_agent_eval_admit_raw(prog, &wire, len_u64, policy, flags)
}

// ---------------------------------------------------------------------------
// Mandatory Spec-Breaker Anti-Goodharting Gate (`run_spec_breaker_preflight`)
// ---------------------------------------------------------------------------

/// Policy governing [`run_spec_breaker_preflight`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecBreakerPreflightPolicy {
    pub allow_legacy_v1: bool,
    pub require_zero_blocking_findings: bool,
    pub require_zero_redteam_exploits: bool,
    pub max_vulnerability_score: Option<u32>,
}

impl SpecBreakerPreflightPolicy {
    /// Strict RSI pre-campaign policy: frozen, 100% mutation kill rate (`E_SPEC_MUTANT_SURVIVED`),
    /// integrity verified, and zero blocking critical Spec-Breaker findings.
    pub const fn rsi_default() -> Self {
        Self {
            allow_legacy_v1: true,
            require_zero_blocking_findings: true,
            require_zero_redteam_exploits: false,
            max_vulnerability_score: None,
        }
    }
}

/// Structured fail-closed report emitted by [`run_spec_breaker_preflight`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SpecBreakerPreflightReport {
    pub schema: String,
    pub ok: bool,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub dossier_path: String,
    pub error_code: Option<String>,
    pub error_message: Option<String>,
    pub spec_id: Option<String>,
    pub contract_id: Option<String>,
    pub abi_id: Option<String>,
    pub dossier_blake3: Option<String>,
    pub frozen: bool,
    pub integrity_verified: bool,
    pub mutation_kill_rate_100: bool,
    pub vulnerability_score: Option<u32>,
    pub risk_grade: Option<String>,
    pub blocking_findings_count: usize,
    pub blocking_finding_ids: Vec<String>,
    pub redteam_attack_classes_tested: usize,
    pub redteam_attack_classes_refuted: usize,
    pub redteam_surviving_exploits_count: usize,
    pub elapsed_ms: f64,
}

const fn risk_grade_str(grade: RiskGrade) -> &'static str {
    match grade {
        RiskGrade::FBrokenSpec => "F_BROKEN_SPEC",
        RiskGrade::DVulnerable => "D_VULNERABLE",
        RiskGrade::CRewardHackRisk => "C_REWARD_HACK_RISK",
        RiskGrade::BMinorGaps => "B_MINOR_GAPS",
        RiskGrade::AHardened => "A_HARDENED",
    }
}

fn failed_spec_breaker_report(
    dossier_label: String,
    error_code: impl Into<String>,
    error_message: impl Into<String>,
    started: Instant,
) -> SpecBreakerPreflightReport {
    SpecBreakerPreflightReport {
        schema: SPEC_BREAKER_GATE_SCHEMA_V1.to_string(),
        ok: false,
        trust_role: SPEC_BREAKER_PREFLIGHT_TRUST_ROLE.to_string(),
        execution_admitted: false,
        dossier_path: dossier_label,
        error_code: Some(error_code.into()),
        error_message: Some(error_message.into()),
        spec_id: None,
        contract_id: None,
        abi_id: None,
        dossier_blake3: None,
        frozen: false,
        integrity_verified: false,
        mutation_kill_rate_100: false,
        vulnerability_score: None,
        risk_grade: None,
        blocking_findings_count: 0,
        blocking_finding_ids: Vec::new(),
        redteam_attack_classes_tested: 0,
        redteam_attack_classes_refuted: 0,
        redteam_surviving_exploits_count: 0,
        elapsed_ms: (started.elapsed().as_micros() as f64) / 1000.0,
    }
}

/// Mandatory Spec-Breaker Anti-Goodharting pre-flight gate for an RSI target dossier.
///
/// Enforces fail-closed:
/// 1. Bounded regular-file read (rejects symlinks and oversized files).
/// 2. Full `noble-spec-dossier` canonical JSON + BLAKE3 identity + frozen + **100% mutation
///    kill rate** verification (surfaces `E_SPEC_MUTANT_SURVIVED` if any mutant survives).
/// 3. Adversarial `spec_breaker::audit_dossier_object` loophole check (`frozen`,
///    `integrity_verified`, and `blocking_findings_count == 0` when required).
/// 4. 6-class deterministic red-team simulation (`red_team_dossier_object`).
#[must_use]
pub fn run_spec_breaker_preflight(
    dossier_path: &Path,
    repo_root: &Path,
    policy: SpecBreakerPreflightPolicy,
) -> SpecBreakerPreflightReport {
    let started = Instant::now();
    let label = dossier_path.display().to_string();

    let raw_bytes = match read_regular_file_bounded(dossier_path, MAX_DOSSIER_FILE_BYTES, "dossier")
    {
        Ok(b) => b,
        Err(e) => return failed_spec_breaker_report(label, e.code, e.message, started),
    };
    let raw_str = match String::from_utf8(raw_bytes) {
        Ok(s) => s,
        Err(e) => {
            return failed_spec_breaker_report(
                label,
                "E_SPEC_DOSSIER_UTF8",
                format!("dossier is not valid UTF-8: {e}"),
                started,
            );
        }
    };

    let SpecBreakerPreflightPolicy {
        allow_legacy_v1,
        require_zero_blocking_findings,
        require_zero_redteam_exploits,
        max_vulnerability_score,
    } = policy;

    let verify_opts = VerifyDossierOptions {
        repo_root,
        allow_legacy_v1,
        approval_record: None,
    };

    let verified = match verify_dossier_str(&raw_str, &verify_opts) {
        Ok(v) => v,
        Err(fail) => {
            return failed_spec_breaker_report(
                label,
                fail.code,
                fail.diagnostic.message,
                started,
            );
        }
    };

    if !verified.corpus_mutation_kill_rate_100() {
        return failed_spec_breaker_report(
            label,
            E_SPEC_MUTANT_SURVIVED,
            "dossier does not achieve 100% mutation kill rate",
            started,
        );
    }

    let parsed_val: Value = match serde_json::from_str(&raw_str) {
        Ok(v) => v,
        Err(e) => {
            return failed_spec_breaker_report(
                label,
                "E_SPEC_DOSSIER_JSON",
                format!("failed parsing dossier JSON: {e}"),
                started,
            );
        }
    };

    let audit = match audit_dossier_object(&parsed_val, &label) {
        Ok(a) => a,
        Err(msg) => {
            return failed_spec_breaker_report(label, "E_SPEC_BREAKER_AUDIT", msg, started);
        }
    };

    let redteam = match red_team_dossier_object(&parsed_val, &label) {
        Ok(r) => r,
        Err(msg) => {
            return failed_spec_breaker_report(label, "E_SPEC_BREAKER_REDTEAM", msg, started);
        }
    };

    let blocking_finding_ids: Vec<String> = audit
        .findings
        .iter()
        .filter(|f| matches!(f.severity, noble_spec_dossier::spec_breaker::Severity::Critical))
        .map(|f| f.id.clone())
        .collect();

    let (ok, error_code, error_message) = if !audit.frozen {
        (
            false,
            Some("E_SPEC_UNFROZEN".to_string()),
            Some("dossier is not frozen (`frozen != true`); RSI campaigns require frozen specs".to_string()),
        )
    } else if !audit.integrity_verified {
        (
            false,
            Some("E_SPEC_INTEGRITY_FAILED".to_string()),
            Some("dossier integrity verification failed under spec-breaker audit".to_string()),
        )
    } else if require_zero_blocking_findings && audit.blocking_findings_count > 0 {
        (
            false,
            Some("E_SPEC_BREAKER_BLOCKING_FINDING".to_string()),
            Some(format!(
                "dossier has {} blocking critical Spec-Breaker finding(s): {}",
                audit.blocking_findings_count,
                blocking_finding_ids.join(", ")
            )),
        )
    } else if let Some(max_score) = max_vulnerability_score {
        if audit.vulnerability_score > max_score {
            (
                false,
                Some("E_SPEC_BREAKER_SCORE_EXCEEDED".to_string()),
                Some(format!(
                    "dossier vulnerability_score {} exceeds ceiling {max_score}",
                    audit.vulnerability_score
                )),
            )
        } else if require_zero_redteam_exploits && redteam.surviving_exploits_count > 0 {
            (
                false,
                Some(E_SPEC_REDTEAM_EXPLOIT_FOUND.to_string()),
                Some(format!(
                    "dossier has {} surviving red-team exploit(s)",
                    redteam.surviving_exploits_count
                )),
            )
        } else {
            (true, None, None)
        }
    } else if require_zero_redteam_exploits && redteam.surviving_exploits_count > 0 {
        (
            false,
            Some(E_SPEC_REDTEAM_EXPLOIT_FOUND.to_string()),
            Some(format!(
                "dossier has {} surviving red-team exploit(s)",
                redteam.surviving_exploits_count
            )),
        )
    } else {
        (true, None, None)
    };

    SpecBreakerPreflightReport {
        schema: SPEC_BREAKER_GATE_SCHEMA_V1.to_string(),
        ok,
        trust_role: SPEC_BREAKER_PREFLIGHT_TRUST_ROLE.to_string(),
        execution_admitted: false,
        dossier_path: label,
        error_code,
        error_message,
        spec_id: Some(verified.spec_id().as_str().to_string()),
        contract_id: Some(verified.contract_id().as_str().to_string()),
        abi_id: verified.abi_id().map(|h| h.as_str().to_string()),
        dossier_blake3: Some(verified.dossier_blake3().as_str().to_string()),
        frozen: audit.frozen,
        integrity_verified: audit.integrity_verified,
        mutation_kill_rate_100: verified.corpus_mutation_kill_rate_100(),
        vulnerability_score: Some(audit.vulnerability_score),
        risk_grade: Some(risk_grade_str(audit.risk_grade).to_string()),
        blocking_findings_count: audit.blocking_findings_count,
        blocking_finding_ids,
        redteam_attack_classes_tested: redteam.attack_classes_tested,
        redteam_attack_classes_refuted: redteam.attack_classes_refuted,
        redteam_surviving_exploits_count: redteam.surviving_exploits_count,
        elapsed_ms: (started.elapsed().as_micros() as f64) / 1000.0,
    }
}

// ---------------------------------------------------------------------------
// Unified Self-Dogfood Gate Orchestrator (`noble dogfood-gate`)
// ---------------------------------------------------------------------------

/// Summary of the self-hosted `noble_hygiene_scan.nssa` stage.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct HygieneStageSummary {
    pub ok: bool,
    pub kernel_path: String,
    pub canonical_ssa_blake3: String,
    pub regalloc_text_bytes: usize,
    pub regalloc_text_blake3: String,
    pub scanned_files: usize,
    pub total_bytes_scanned: usize,
    pub negative_controls_passed: usize,
    pub failures: Vec<String>,
    pub elapsed_ms: f64,
}

/// Summary of the self-hosted `noble_alpha_hash_prep.nssa` stage.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AlphaHashStageSummary {
    pub ok: bool,
    pub kernel_path: String,
    pub canonical_ssa_blake3: String,
    pub regalloc_text_bytes: usize,
    pub regalloc_text_blake3: String,
    pub kernels_checked: usize,
    pub parity_100_percent: bool,
    pub idempotence_verified: bool,
    pub alpha_equivalence_verified: bool,
    pub negative_controls_passed: usize,
    pub failures: Vec<String>,
    pub elapsed_ms: f64,
}

/// Summary of the self-hosted `agent_eval_admit.nssa` stage.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct GatekeeperStageSummary {
    pub ok: bool,
    pub kernel_path: String,
    pub canonical_ssa_blake3: String,
    pub regalloc_text_bytes: usize,
    pub regalloc_text_blake3: String,
    pub positive_controls_passed: usize,
    pub adversarial_denials_passed: usize,
    pub failures: Vec<String>,
    pub elapsed_ms: f64,
}

use crate::two_level_guard::{run_two_level_spec_guard, TwoLevelGuardReport};

/// Summary of the committed Spec-Breaker anti-Goodharting dossier preflight stage.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SpecBreakerStageSummary {
    pub ok: bool,
    pub committed_dossiers_verified: usize,
    pub hardened_v2_dossiers_passed: usize,
    pub adversarial_selftest_cases_passed: usize,
    pub all_mutation_kill_rate_100: bool,
    pub failures: Vec<String>,
    pub elapsed_ms: f64,
}

/// Summary of the Two-Level Equality Discipline guard stage (`Level-1` spec purity vs.
/// `Level-0` strict machine/ABI binding & cross-route separation).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct TwoLevelStageSummary {
    pub ok: bool,
    pub dossiers_audited: usize,
    pub level1_leaks_found: usize,
    pub abi_bindings_verified: usize,
    pub cross_route_separation_verified: bool,
    pub kernels_separated: usize,
    pub adversarial_controls_rejected: usize,
    pub report_blake3: String,
    pub failures: Vec<String>,
    pub elapsed_ms: f64,
}

/// Full structured report emitted by [`run_self_dogfood_gate`] (`noble.dogfood-gate.v1`).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SelfDogfoodGateReport {
    pub schema: String,
    pub ok: bool,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub hygiene_scan: HygieneStageSummary,
    pub alpha_hash_prep: AlphaHashStageSummary,
    pub agent_eval_admit: GatekeeperStageSummary,
    pub spec_breaker_dossiers: SpecBreakerStageSummary,
    pub two_level: TwoLevelStageSummary,
    pub total_elapsed_ms: f64,
}

fn run_hygiene_stage(repo_root: &Path) -> HygieneStageSummary {
    let t0 = Instant::now();
    let mut failures = Vec::new();
    let mut scanned_files = 0usize;
    let mut total_bytes_scanned = 0usize;
    let mut negative_controls_passed = 0usize;

    let (source, prog) = match load_and_parse_nssa_kernel(repo_root, HYGIENE_SCAN_KERNEL_REL) {
        Ok(pair) => pair,
        Err(e) => {
            return HygieneStageSummary {
                ok: false,
                kernel_path: HYGIENE_SCAN_KERNEL_REL.to_string(),
                canonical_ssa_blake3: String::new(),
                regalloc_text_bytes: 0,
                regalloc_text_blake3: String::new(),
                scanned_files: 0,
                total_bytes_scanned: 0,
                negative_controls_passed: 0,
                failures: vec![e.to_string()],
                elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
            };
        }
    };

    let (regalloc_text_bytes, regalloc_text_blake3) =
        match verify_kernel_regalloc_text_bytes(&source, HYGIENE_SCAN_KERNEL_REL) {
            Ok(v) => v,
            Err(e) => {
                failures.push(e.to_string());
                (0, String::new())
            }
        };

    // Scan ALL workspace TCB Rust sources + canonical Lean foundations live using
    // `noble_hygiene_scan.nssa` (mode 1, chunked at <= 65,536 B on newline boundaries).
    let mut hygiene_targets: BTreeSet<String> = DOGFOOD_HYGIENE_SCAN_TARGETS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for dir_rel in DOGFOOD_HYGIENE_SCAN_DIRS {
        for rel in collect_sorted_files_with_ext(repo_root, dir_rel, "rs") {
            hygiene_targets.insert(rel);
        }
    }
    let max_repo_file_bytes: u64 = 512 * 1024;
    for rel in &hygiene_targets {
        let full = repo_root.join(rel);
        if !full.is_file() {
            failures.push(format!("missing target source file `{rel}`"));
            continue;
        }
        match read_regular_file_bounded(&full, max_repo_file_bytes, rel) {
            Ok(bytes) => {
                total_bytes_scanned = total_bytes_scanned.saturating_add(bytes.len());
                let lean_stripped_owned = if rel.ends_with(".lean") {
                    std::str::from_utf8(&bytes).ok().map(strip_lean_comments)
                } else {
                    None
                };
                let scan_slice: &[u8] = match &lean_stripped_owned {
                    Some(s) => s.as_bytes(),
                    None => bytes.as_slice(),
                };
                match run_nssa_hygiene_scan_chunked(&prog, scan_slice, 1) {
                    Ok(res) => {
                        scanned_files = scanned_files.saturating_add(1);
                        let relevant_mask = if rel.ends_with(".rs") {
                            res.violation_mask
                                & (HYGIENE_BIT_UNSAFE
                                    | HYGIENE_BIT_ALLOW_ATTR
                                    | HYGIENE_BIT_NIX_STORE)
                        } else {
                            res.violation_mask
                        };
                        if res.return_code < 0 || relevant_mask != 0 {
                            failures.push(format!(
                                "`{rel}` failed noble_hygiene_scan.nssa: relevant_mask={relevant_mask} raw_mask={} count={} first_off={:?}",
                                res.violation_mask, res.violation_count, res.first_violation_offset
                            ));
                        }
                    }
                    Err(e) => failures.push(format!("`{rel}` eval error: {e}")),
                }
                if rel.ends_with(".lean") {
                    if let Ok(text) = std::str::from_utf8(&bytes) {
                        if let Some(line_no) = detect_lean_admit_keyword(text) {
                            failures.push(format!(
                                "`{rel}` contains forbidden Lean `admit` at line {line_no}"
                            ));
                        }
                    }
                }
            }
            Err(e) => failures.push(format!("`{rel}` read error: {e}")),
        }
    }

    // Live positive & fail-closed negative controls executed directly in `noble_hygiene_scan.nssa`.
    let clean_buf = b"#![forbid(unsafe_code)]\npub fn add_one(x: u64) -> u64 { x.wrapping_add(1) }\n";
    match run_nssa_hygiene_scan(&prog, clean_buf, 1) {
        Ok(res) if res.clean => negative_controls_passed = negative_controls_passed.saturating_add(1),
        Ok(res) => failures.push(format!("clean control unexpectedly flagged: {res:?}")),
        Err(e) => failures.push(format!("clean control error: {e}")),
    }

    let tok_unsafe = format!("fn f() {{ {} {{ }} }}", "unsafe");
    let tok_allow = format!("#[{}(dead_code)]\nfn f() {{}}", "allow");
    let tok_nix = format!("const P: &str = \"/{}/{}/deadbeef-pkg\";", "nix", "store");
    let tok_sorry = format!("theorem t : True := by {}", "sorry");
    let tok_bv = format!("theorem t : True := by {}", "bv_decide");
    let tok_nat = format!("theorem t : True := by {}", "native_decide");

    let neg_cases: &[(&str, &[u8], u64, u64)] = &[
        ("inject_unsafe", tok_unsafe.as_bytes(), 1, HYGIENE_BIT_UNSAFE),
        ("inject_allow_attr", tok_allow.as_bytes(), 1, HYGIENE_BIT_ALLOW_ATTR),
        ("inject_nix_store", tok_nix.as_bytes(), 0, HYGIENE_BIT_NIX_STORE),
        ("inject_sorry", tok_sorry.as_bytes(), 1, HYGIENE_BIT_LEAN_BYPASS),
        ("inject_bv_decide", tok_bv.as_bytes(), 1, HYGIENE_BIT_LEAN_BYPASS),
        ("inject_native_decide", tok_nat.as_bytes(), 1, HYGIENE_BIT_LEAN_BYPASS),
    ];

    for &(label, bytes, mode, expected_bit) in neg_cases {
        match run_nssa_hygiene_scan(&prog, bytes, mode) {
            Ok(res) if (res.violation_mask & expected_bit) != 0 && !res.clean => {
                negative_controls_passed = negative_controls_passed.saturating_add(1);
            }
            Ok(res) => failures.push(format!(
                "negative control `{label}` missed expected bit {expected_bit}: {res:?}"
            )),
            Err(e) => failures.push(format!("negative control `{label}` error: {e}")),
        }
    }

    match eval_hygiene_scan_kernel(&prog, clean_buf, (MAX_DOGFOOD_BUFFER_BYTES as u64) + 1, 1) {
        Ok(res) if res.return_code == -1 => {
            negative_controls_passed = negative_controls_passed.saturating_add(1);
        }
        Ok(res) => failures.push(format!("oversized len control expected -1, got {res:?}")),
        Err(e) => failures.push(format!("oversized len control error: {e}")),
    }

    match eval_hygiene_scan_kernel(&prog, clean_buf, clean_buf.len() as u64, 2) {
        Ok(res) if res.return_code == -2 => {
            negative_controls_passed = negative_controls_passed.saturating_add(1);
        }
        Ok(res) => failures.push(format!("invalid mode control expected -2, got {res:?}")),
        Err(e) => failures.push(format!("invalid mode control error: {e}")),
    }

    HygieneStageSummary {
        ok: failures.is_empty(),
        kernel_path: HYGIENE_SCAN_KERNEL_REL.to_string(),
        canonical_ssa_blake3: prog.ssa_blake3().to_string(),
        regalloc_text_bytes,
        regalloc_text_blake3,
        scanned_files,
        total_bytes_scanned,
        negative_controls_passed,
        failures,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
    }
}

fn run_alpha_hash_stage(repo_root: &Path) -> AlphaHashStageSummary {
    let t0 = Instant::now();
    let mut failures = Vec::new();
    let mut kernels_checked = 0usize;
    let mut parity_100 = true;
    let mut idempotence_ok = true;
    let mut alpha_equiv_ok = false;
    let mut negative_controls_passed = 0usize;

    let (source, prog) = match load_and_parse_nssa_kernel(repo_root, ALPHA_HASH_PREP_KERNEL_REL) {
        Ok(pair) => pair,
        Err(e) => {
            return AlphaHashStageSummary {
                ok: false,
                kernel_path: ALPHA_HASH_PREP_KERNEL_REL.to_string(),
                canonical_ssa_blake3: String::new(),
                regalloc_text_bytes: 0,
                regalloc_text_blake3: String::new(),
                kernels_checked: 0,
                parity_100_percent: false,
                idempotence_verified: false,
                alpha_equivalence_verified: false,
                negative_controls_passed: 0,
                failures: vec![e.to_string()],
                elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
            };
        }
    };

    let (regalloc_text_bytes, regalloc_text_blake3) =
        match verify_kernel_regalloc_text_bytes(&source, ALPHA_HASH_PREP_KERNEL_REL) {
            Ok(v) => v,
            Err(e) => {
                failures.push(e.to_string());
                (0, String::new())
            }
        };

    let mut alpha_targets: BTreeSet<String> = DOGFOOD_ALPHA_HASH_TARGETS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for dir_rel in DOGFOOD_ALPHA_HASH_DIRS {
        for rel in collect_sorted_files_with_ext(repo_root, dir_rel, "nssa") {
            let full = repo_root.join(&rel);
            if let Ok(meta) = fs::symlink_metadata(&full) {
                if meta.len() <= MAX_DOGFOOD_BUFFER_BYTES as u64 {
                    alpha_targets.insert(rel);
                }
            }
        }
    }
    for rel in &alpha_targets {
        let full = repo_root.join(rel);
        match read_regular_file_bounded(&full, MAX_DOGFOOD_BUFFER_BYTES as u64, rel) {
            Ok(bytes) => {
                for flags in [0u64, 1u64] {
                    match run_nssa_alpha_hash_prep(&prog, &bytes, flags) {
                        Ok(res) => {
                            if res.return_code < 0 {
                                failures.push(format!(
                                    "`{rel}` (flags={flags}) returned negative rc {}",
                                    res.return_code
                                ));
                            }
                            if !res.parity_verified {
                                parity_100 = false;
                                failures.push(format!(
                                    "`{rel}` (flags={flags}) diverged from Rust reference normalizer"
                                ));
                            }
                            if flags == 0 && !res.idempotent {
                                idempotence_ok = false;
                                failures.push(format!("`{rel}` failed idempotence check"));
                            }
                        }
                        Err(e) => failures.push(format!("`{rel}` eval error: {e}")),
                    }
                }
                kernels_checked = kernels_checked.saturating_add(1);
            }
            Err(e) => failures.push(format!("`{rel}` read error: {e}")),
        }
    }

    // Verify comment/whitespace-invariant prep digest AND alpha-equivalent canonical ssa_blake3.
    let variant_a = "\
// first comment
fn alpha_a(%x: i64, %y: i64) -> i64 {
  %s = i64.add %x, %y
  ret %s
}
";
    let variant_a_reformatted = "\
  // totally different comment
  fn   alpha_a(%x: i64, %y: i64)   ->   i64 { // inline note
      %s = i64.add %x, %y
      ret %s
  }
";
    let variant_b_renamed = "\
// renamed function and variables
fn alpha_b(%p: i64, %q: i64) -> i64 {
  %sum = i64.add %p, %q
  ret %sum
}
";
    match (
        canonical_nssa_alpha_hash(&prog, variant_a),
        canonical_nssa_alpha_hash(&prog, variant_a_reformatted),
        canonical_nssa_alpha_hash(&prog, variant_b_renamed),
    ) {
        (Ok(ha), Ok(ha2), Ok(hb)) => {
            if ha.prep_normalized_blake3 == ha2.prep_normalized_blake3
                && ha.canonical_ssa_blake3 == ha2.canonical_ssa_blake3
                && ha.canonical_ssa_blake3 == hb.canonical_ssa_blake3
            {
                alpha_equiv_ok = true;
            } else {
                failures.push("alpha-equivalence canonical hash mismatch across variants".to_string());
            }
        }
        (Err(e), _, _) | (_, Err(e), _) | (_, _, Err(e)) => {
            failures.push(format!("alpha-equivalence check failed: {e}"));
        }
    }

    // Fail-closed negative controls: len > 65536 (-1), flags > 1 (-2).
    let sample = b"fn f(%a: i64) -> i64 { ret %a }";
    match eval_alpha_hash_prep_kernel(&prog, sample, (MAX_DOGFOOD_BUFFER_BYTES as u64) + 1, 0) {
        Ok(res) if res.return_code == -1 && res.parity_verified => {
            negative_controls_passed = negative_controls_passed.saturating_add(1);
        }
        Ok(res) => failures.push(format!("alpha oversized control expected -1, got {res:?}")),
        Err(e) => failures.push(format!("alpha oversized control error: {e}")),
    }
    match eval_alpha_hash_prep_kernel(&prog, sample, sample.len() as u64, 2) {
        Ok(res) if res.return_code == -2 && res.parity_verified => {
            negative_controls_passed = negative_controls_passed.saturating_add(1);
        }
        Ok(res) => failures.push(format!("alpha bad-flags control expected -2, got {res:?}")),
        Err(e) => failures.push(format!("alpha bad-flags control error: {e}")),
    }

    AlphaHashStageSummary {
        ok: failures.is_empty() && parity_100 && idempotence_ok && alpha_equiv_ok,
        kernel_path: ALPHA_HASH_PREP_KERNEL_REL.to_string(),
        canonical_ssa_blake3: prog.ssa_blake3().to_string(),
        regalloc_text_bytes,
        regalloc_text_blake3,
        kernels_checked,
        parity_100_percent: parity_100,
        idempotence_verified: idempotence_ok,
        alpha_equivalence_verified: alpha_equiv_ok,
        negative_controls_passed,
        failures,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
    }
}

fn run_gatekeeper_stage(repo_root: &Path) -> GatekeeperStageSummary {
    let t0 = Instant::now();
    let mut failures = Vec::new();
    let mut positive_controls_passed = 0usize;
    let mut adversarial_denials_passed = 0usize;

    let (source, prog) = match load_and_parse_nssa_kernel(repo_root, AGENT_EVAL_ADMIT_KERNEL_REL) {
        Ok(pair) => pair,
        Err(e) => {
            return GatekeeperStageSummary {
                ok: false,
                kernel_path: AGENT_EVAL_ADMIT_KERNEL_REL.to_string(),
                canonical_ssa_blake3: String::new(),
                regalloc_text_bytes: 0,
                regalloc_text_blake3: String::new(),
                positive_controls_passed: 0,
                adversarial_denials_passed: 0,
                failures: vec![e.to_string()],
                elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
            };
        }
    };

    let (regalloc_text_bytes, regalloc_text_blake3) =
        match verify_kernel_regalloc_text_bytes(&source, AGENT_EVAL_ADMIT_KERNEL_REL) {
            Ok(v) => v,
            Err(e) => {
                failures.push(e.to_string());
                (0, String::new())
            }
        };

    let expected_hash = *blake3::hash(b"noble-rsi-candidate-artifact-v1").as_bytes();
    let base_policy = AgentEvalPolicy {
        expected_blake3: expected_hash,
        grant_rights: 0b0011_1111,
        max_stack_bytes: 16_384,
        max_mem_bytes: 1_048_576,
        max_fuel: 500_000,
        host_isa_mask: 0b0001_1111,
        policy_max_manifest_bytes: 1024,
        reserved_policy_flags: 0,
        last_seen_nonce: 10,
    };
    let valid_manifest = AgentEvalManifest::valid(
        expected_hash,
        0b0000_0101,
        4096,
        65_536,
        100_000,
        0b0000_0011,
        11,
        b"rsi-cand".to_vec(),
    );

    // Positive control 1: DRY_RUN allows without advancing watermark.
    let mut pol_dry = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &valid_manifest, &mut pol_dry, AGENT_EVAL_FLAG_DRY_RUN) {
        Ok(dec)
            if dec.allowed
                && dec.effective_rights == 0b0000_0101
                && dec.accepted_nonce == 11
                && dec.updated_last_seen_nonce == 10 =>
        {
            positive_controls_passed = positive_controls_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("dry-run allow control failed: {dec:?}")),
        Err(e) => failures.push(format!("dry-run allow control error: {e}")),
    }

    // Positive control 2: Live ADMIT_ALLOW advances nonce watermark to 11.
    let mut pol_live = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &valid_manifest, &mut pol_live, 0) {
        Ok(dec)
            if dec.allowed
                && dec.effective_rights == 0b0000_0101
                && dec.updated_last_seen_nonce == 11 =>
        {
            positive_controls_passed = positive_controls_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("live allow control failed: {dec:?}")),
        Err(e) => failures.push(format!("live allow control error: {e}")),
    }

    // Negative control 1: Replay of exact same manifest (nonce 11 <= last_seen 11) -> -12.
    match run_nssa_agent_eval_admit(&prog, &valid_manifest, &mut pol_live, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -12 && dec.updated_last_seen_nonce == 11 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("replay nonce control expected -12, got {dec:?}")),
        Err(e) => failures.push(format!("replay nonce control error: {e}")),
    }

    // Negative control 2: Digest mismatch -> -6.
    let mut bad_digest = valid_manifest.clone();
    bad_digest.artifact_blake3[0] ^= 0x01;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_digest, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -6 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("digest mismatch control expected -6, got {dec:?}")),
        Err(e) => failures.push(format!("digest mismatch control error: {e}")),
    }

    // Negative control 3: Capability escalation -> -7.
    let mut bad_cap = valid_manifest.clone();
    bad_cap.req_rights = 0b1000_0001;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_cap, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -7 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("cap escalation control expected -7, got {dec:?}")),
        Err(e) => failures.push(format!("cap escalation control error: {e}")),
    }

    // Negative control 4: Stack budget exceeded -> -8.
    let mut bad_stack = valid_manifest.clone();
    bad_stack.req_stack_bytes = base_policy.max_stack_bytes + 1;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_stack, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -8 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("stack exceeded control expected -8, got {dec:?}")),
        Err(e) => failures.push(format!("stack exceeded control error: {e}")),
    }

    // Negative control 5: Memory budget exceeded -> -9.
    let mut bad_mem = valid_manifest.clone();
    bad_mem.req_mem_bytes = base_policy.max_mem_bytes + 1;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_mem, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -9 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("mem exceeded control expected -9, got {dec:?}")),
        Err(e) => failures.push(format!("mem exceeded control error: {e}")),
    }

    // Negative control 6: Fuel budget exceeded -> -10.
    let mut bad_fuel = valid_manifest.clone();
    bad_fuel.req_fuel = base_policy.max_fuel + 1;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_fuel, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -10 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("fuel exceeded control expected -10, got {dec:?}")),
        Err(e) => failures.push(format!("fuel exceeded control error: {e}")),
    }

    // Negative control 7: ISA feature-mask mismatch -> -11.
    let mut bad_isa = valid_manifest.clone();
    bad_isa.required_isa = 0b1000_0000;
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &bad_isa, &mut pol, 0) {
        Ok(dec) if !dec.allowed && dec.decision == -11 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("isa mismatch control expected -11, got {dec:?}")),
        Err(e) => failures.push(format!("isa mismatch control error: {e}")),
    }

    // Negative control 8: Reserved caller flags non-zero -> -13.
    let mut pol = base_policy.clone();
    match run_nssa_agent_eval_admit(&prog, &valid_manifest, &mut pol, 2) {
        Ok(dec) if !dec.allowed && dec.decision == -13 => {
            adversarial_denials_passed = adversarial_denials_passed.saturating_add(1);
        }
        Ok(dec) => failures.push(format!("bad policy flags control expected -13, got {dec:?}")),
        Err(e) => failures.push(format!("bad policy flags control error: {e}")),
    }

    GatekeeperStageSummary {
        ok: failures.is_empty(),
        kernel_path: AGENT_EVAL_ADMIT_KERNEL_REL.to_string(),
        canonical_ssa_blake3: prog.ssa_blake3().to_string(),
        regalloc_text_bytes,
        regalloc_text_blake3,
        positive_controls_passed,
        adversarial_denials_passed,
        failures,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
    }
}

fn run_committed_spec_breaker_stage(repo_root: &Path) -> SpecBreakerStageSummary {
    let t0 = Instant::now();
    let mut failures = Vec::new();
    let mut committed_dossiers_verified = 0usize;
    let mut hardened_v2_dossiers_passed = 0usize;
    let mut adversarial_selftest_cases_passed = 0usize;
    let mut all_mutation_kill_rate_100 = true;

    let dossiers_dir = repo_root.join("tools/noble-spec-dossier/dossiers");
    let paths: Vec<PathBuf> = match list_committed_dossiers(&dossiers_dir) {
        Ok(p) => p,
        Err(msg) => {
            return SpecBreakerStageSummary {
                ok: false,
                committed_dossiers_verified: 0,
                hardened_v2_dossiers_passed: 0,
                adversarial_selftest_cases_passed: 0,
                all_mutation_kill_rate_100: false,
                failures: vec![msg],
                elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
            };
        }
    };

    if paths.is_empty() {
        failures.push(format!(
            "no committed dossiers discovered in `{}`",
            dossiers_dir.display()
        ));
    }

    let strict_v2_targets: BTreeSet<&str> = BTreeSet::from(["r5-composed-auth-nvme.v1.json"]);

    for path in &paths {
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("<unknown>");
        let require_zero_blocking = name.ends_with(".v2.json") || strict_v2_targets.contains(name);
        let policy = SpecBreakerPreflightPolicy {
            allow_legacy_v1: true,
            require_zero_blocking_findings: require_zero_blocking,
            require_zero_redteam_exploits: false,
            max_vulnerability_score: None,
        };
        let rep = run_spec_breaker_preflight(path, repo_root, policy);
        if !rep.mutation_kill_rate_100 {
            all_mutation_kill_rate_100 = false;
        }
        if rep.ok {
            committed_dossiers_verified = committed_dossiers_verified.saturating_add(1);
            if require_zero_blocking {
                hardened_v2_dossiers_passed = hardened_v2_dossiers_passed.saturating_add(1);
            }
        } else {
            failures.push(format!(
                "dossier `{name}` failed spec-breaker preflight [{}]: {}",
                rep.error_code.as_deref().unwrap_or("E_SPEC_BREAKER"),
                rep.error_message
                    .as_deref()
                    .unwrap_or("spec-breaker preflight failed")
            ));
        }
    }

    // Run all 9 adversarial Spec-Breaker self-test controls (trapdoors, surviving mutants, tamper).
    match run_spec_breaker_self_test(&dossiers_dir, false) {
        Ok(self_test) => {
            if self_test.passed {
                adversarial_selftest_cases_passed = self_test.adversarial_cases_passed;
            } else {
                failures.push(format!(
                    "spec-breaker self-test failed ({} adversarial cases passed)",
                    self_test.adversarial_cases_passed
                ));
            }
            if !self_test
                .committed_dossier_summary
                .iter()
                .all(|s| s.integrity_verified)
            {
                failures.push(
                    "spec-breaker committed dossier integrity check reported mismatch".to_string(),
                );
            }
        }
        Err(msg) => failures.push(format!("spec-breaker self-test error: {msg}")),
    }

    SpecBreakerStageSummary {
        ok: failures.is_empty() && all_mutation_kill_rate_100,
        committed_dossiers_verified,
        hardened_v2_dossiers_passed,
        adversarial_selftest_cases_passed,
        all_mutation_kill_rate_100,
        failures,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
    }
}

fn run_two_level_stage(repo_root: &Path) -> TwoLevelStageSummary {
    let TwoLevelGuardReport {
        schema: _,
        ok,
        trust_role: _,
        execution_admitted: _,
        dossiers_audited,
        level1_leaks_found,
        abi_bindings_verified,
        cross_route_separation_verified,
        kernels_separated,
        adversarial_controls_rejected,
        elapsed_ms,
        report_blake3,
        dossier_audits: _,
        kernel_separations: _,
        adversarial_controls: _,
        failures,
    } = run_two_level_spec_guard(repo_root);
    TwoLevelStageSummary {
        ok,
        dossiers_audited,
        level1_leaks_found,
        abi_bindings_verified,
        cross_route_separation_verified,
        kernels_separated,
        adversarial_controls_rejected,
        report_blake3,
        failures,
        elapsed_ms,
    }
}

/// Execute the full RSI Loop #5 Self-Dogfood Gate (`noble dogfood-gate` / `xtask dev-check` Stage 4).
#[must_use]
pub fn run_self_dogfood_gate(repo_root: &Path) -> SelfDogfoodGateReport {
    let total_t0 = Instant::now();
    let hygiene_scan = run_hygiene_stage(repo_root);
    let alpha_hash_prep = run_alpha_hash_stage(repo_root);
    let agent_eval_admit = run_gatekeeper_stage(repo_root);
    let spec_breaker_dossiers = run_committed_spec_breaker_stage(repo_root);
    let two_level = run_two_level_stage(repo_root);
    let ok = noble_verified_cores::workflow_xtask_core::check_tools_linkset_and_dogfood_gate(
        hygiene_scan.ok && alpha_hash_prep.ok,
        two_level.ok,
        agent_eval_admit.ok,
        spec_breaker_dossiers.ok,
    )
    .is_ok();

    SelfDogfoodGateReport {
        schema: DOGFOOD_GATE_SCHEMA_V1.to_string(),
        ok,
        trust_role: DOGFOOD_TRUST_ROLE.to_string(),
        execution_admitted: false,
        hygiene_scan,
        alpha_hash_prep,
        agent_eval_admit,
        spec_breaker_dossiers,
        two_level,
        total_elapsed_ms: (total_t0.elapsed().as_micros() as f64) / 1000.0,
    }
}

