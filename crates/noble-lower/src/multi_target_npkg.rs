#![forbid(unsafe_code)]
//! Unified Native Rust Multi-Target `.npkg v3` Slice Emission (`multi_target_npkg.rs`).
//!
//! Takes ONE canonical StoreWorld program — either parsed from `.nssa` source text
//! ([`lower_nssa_to_multi_target_npkg_v3`]) or decoded fail-closed from a store-native `NFD1`
//! flat binary SSA DAG ([`lower_nfd1_to_multi_target_npkg_v3`],
//! [`lower_nfd1_to_multi_target_npkg_v3_with_export`]) with ZERO `.nssa` text re-parsing —
//! bound to one target-agnostic Layer-1 `spec_id` =
//! `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` (computed directly from the
//! parsed/lifted [`StoreWorldSsaProgram`] AST, never from raw `.nssa` text) and lowers/assembles
//! a deterministic 5-target bundle directly in safe Rust — replacing fragmented `.mjs` scripts:
//! 1. `x86_64` (`T1_NATIVE_BYTES`, System V AMD64 via `compile_store_world_regalloc`)
//! 2. `aarch64` (`T1_NATIVE_BYTES`, AAPCS64 via `lower_nssa_to_aarch64`)
//! 3. `riscv64` (`T1_NATIVE_BYTES`, LP64 via `compile_store_world_to_riscv64`)
//! 4. `wasm32` (`T2_PORTABLE_BYTECODE`, MVP WASM via `lower_store_world_to_wasm`, honest
//!    residual assumption `HostWasmJitOutsideLeanTcb`)
//! 5. `rtl` (`T1_RTL_HARDWARE`, clocked IEEE 1364-2005 Verilog synthesis + structured
//!    `RtlVerilogMetadata`, failing closed on unsupported ops such as external calls or MMIO)
//!
//! ## Trust Role (Honest Untrusted Compiler Boundary — Invariant #1 & #15)
//! `noble-lower` is strictly **outside the TCB**: every emitted bundle stamps
//! `compiler_trust_role = "untrusted_lowerer"`, `independent_kernel_verified = false`,
//! and `execution_admitted = false`. Only `noble-pcc` / `noble-verify-core` may certify or admit
//! executable code.

use std::fmt::{self, Write as _};

use serde::Serialize;

use noble_ssa::identity::{canonical_blake3_domain, VerificationTier, DOMAIN_SPEC};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, MemRegionClass, StoreWorldSsaProgram, StoreWorldStmt,
};

use crate::aarch64_lower::lower_nssa_to_aarch64;
use crate::flat_dag_bridge::{decode_and_lift_nfd1_program, DEFAULT_NFD1_EXPORT_NAME};
use crate::shared_ra::kits::riscv64::compile_store_world_to_riscv64;
use crate::shared_ra::regalloc::RegAllocPolicy;
use crate::store_world_regalloc::compile_store_world_regalloc;
use crate::wasm_emit::{lower_store_world_to_wasm, WasmEmitOptions};

pub const MULTI_TARGET_NPKG_SCHEMA: &str = "noble-npkg-v3-multi-target/v1";
pub const MULTI_TARGET_SPEC_SEM_ID: &str = "noble.store_world.v2";
pub const MULTI_TARGET_SLICE_DOMAIN: &str = "noble-npkg-v3-slice/v1";
pub const MULTI_TARGET_PAYLOAD_DOMAIN: &str = "noble-npkg-v3-payload/v1";
pub const MULTI_TARGET_BUNDLE_DOMAIN: &str = "noble-npkg-v3-multi-target-bundle/v1";
pub const MULTI_TARGET_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";
pub const MULTI_TARGET_NFAT_MAGIC: &[u8; 4] = b"NFAT";
pub const MULTI_TARGET_NFAT_VERSION: u16 = 3;

const WASM_MAGIC_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
const MAX_RTL_STMT_NODES: usize = 4_096;

/// Error returned by multi-target `.npkg v3` lowering or fail-closed bundle verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MultiTargetNpkgError {
    pub code: &'static str,
    pub message: String,
}

impl MultiTargetNpkgError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for MultiTargetNpkgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for MultiTargetNpkgError {}

/// Exhaustive 5-target set emitted in a unified `.npkg v3` multi-target bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MultiTargetSliceKind {
    X86_64,
    Aarch64,
    Riscv64,
    Wasm32,
    RtlVerilog,
}

impl MultiTargetSliceKind {
    pub const ALL: [Self; 5] = [
        Self::X86_64,
        Self::Aarch64,
        Self::Riscv64,
        Self::Wasm32,
        Self::RtlVerilog,
    ];

    pub const fn canonical_tag(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
            Self::RtlVerilog => "rtl",
        }
    }

    pub const fn nfat_arch_id(self) -> u16 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
            Self::Riscv64 => 3,
            Self::Wasm32 => 4,
            Self::RtlVerilog => 5,
        }
    }

    pub const fn expected_verification_tier(self) -> VerificationTier {
        match self {
            Self::X86_64 | Self::Aarch64 | Self::Riscv64 => VerificationTier::T1NativeBytes,
            Self::Wasm32 => VerificationTier::T2PortableBytecode,
            Self::RtlVerilog => VerificationTier::T1RtlHardware,
        }
    }

    pub const fn required_alignment_bytes(self) -> usize {
        match self {
            Self::X86_64 | Self::Wasm32 | Self::RtlVerilog => 1,
            Self::Aarch64 | Self::Riscv64 => 4,
        }
    }

    pub const fn required_residual_assumption(self) -> &'static str {
        match self {
            Self::X86_64 | Self::Aarch64 | Self::Riscv64 => "OoOStepBoundOnly_NoCycleWcet",
            Self::Wasm32 => "HostWasmJitOutsideLeanTcb",
            Self::RtlVerilog => "PostSynthesisGateTimingOutsideLeanTcb",
        }
    }
}

/// Structured hardware synthesis metadata for the clocked IEEE 1364-2005 Verilog RTL slice.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlVerilogMetadata {
    pub module_name: String,
    pub clock_port: String,
    pub reset_n_port: String,
    pub valid_in_port: String,
    pub valid_out_port: String,
    pub ret_port: String,
    pub input_ports: Vec<String>,
    pub arg_count: usize,
    pub local_slot_count: usize,
    pub comb_op_count: usize,
    pub branch_count: usize,
    pub bounded_loop_depth: usize,
    pub memory_op_count: usize,
    pub estimated_latency_cycles: usize,
}

/// Per-target slice metadata bound to the shared canonical `spec_id`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MultiTargetSlice {
    pub target: MultiTargetSliceKind,
    pub target_tag: String,
    pub abi_name: String,
    pub spec_id: String,
    pub fn_name: String,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<String>,
    pub payload_bytes: Vec<u8>,
    pub payload_len: usize,
    pub payload_blake3: String,
    pub slice_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub instruction_or_op_count: usize,
    pub lap_roundtrip_verified: bool,
    pub rtl_metadata: Option<RtlVerilogMetadata>,
}

/// Unified 5-target `.npkg v3` slice bundle lowered from a single canonical `.nssa` program.
///
/// Intentionally does NOT implement `Deserialize`: proof/bundle descriptors from untrusted
/// `noble-lower` must never be deserialized as trusted verification witnesses.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MultiTargetNpkgBundle {
    pub schema: String,
    pub compiler_trust_role: String,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub fn_name: String,
    pub arity: usize,
    pub spec_id: String,
    pub spec_sem_id: String,
    pub nssa_source_blake3: String,
    pub slices: Vec<MultiTargetSlice>,
    pub bundle_blake3: String,
}

#[derive(Serialize)]
struct CanonicalSliceDigestInput<'a> {
    spec_id: &'a str,
    target_tag: &'a str,
    abi_name: &'a str,
    fn_name: &'a str,
    verification_tier: VerificationTier,
    residual_assumptions: &'a [String],
    payload_len: usize,
    payload_blake3: &'a str,
    static_stack_bound_bytes: usize,
    instruction_or_op_count: usize,
    lap_roundtrip_verified: bool,
    rtl_metadata: Option<&'a RtlVerilogMetadata>,
}

#[derive(Serialize)]
struct CanonicalBundleDigestInput<'a> {
    schema: &'a str,
    fn_name: &'a str,
    arity: usize,
    spec_id: &'a str,
    spec_sem_id: &'a str,
    nssa_source_blake3: &'a str,
    slice_digests: Vec<(&'a str, &'a str)>,
}

enum SpecJsonFrame<'a> {
    Stmt(&'a StoreWorldStmt),
    Raw(&'static str),
    ForLoopTail { count_slot: usize, iter_slot: usize },
}

fn map_call_err(code: &'static str, context: &str, err: CallError) -> MultiTargetNpkgError {
    MultiTargetNpkgError::new(code, format!("{context}: {}: {}", err.code, err.message))
}

fn compute_canonical_domain_digest<T: Serialize>(
    domain: &str,
    input: &T,
    context: &str,
) -> Result<String, MultiTargetNpkgError> {
    canonical_blake3_domain(domain, input).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DIGEST_FAILED",
            format!("{context}: {}: {}", e.code, e.message),
        )
    })
}

fn json_leaf<T: Serialize>(val: &T, ctx: &str) -> Result<String, MultiTargetNpkgError> {
    serde_json::to_string(val).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_SPEC_ID_FAILED",
            format!("failed serializing canonical spec_id {ctx}: {e}"),
        )
    })
}

fn hash_call_stmt_canonical_json(
    variant: &str,
    dst: usize,
    callee_idx: usize,
    callee_hash: &impl Serialize,
    args: &[usize],
    hasher: &mut blake3::Hasher,
) -> Result<(), MultiTargetNpkgError> {
    let hash_json = json_leaf(callee_hash, "callee_hash")?;
    hasher.update(format!("{{\"{variant}\":{{\"args\":[").as_bytes());
    for (idx, arg) in args.iter().enumerate() {
        if idx > 0 {
            hasher.update(b",");
        }
        hasher.update(arg.to_string().as_bytes());
    }
    hasher.update(
        format!("],\"callee_hash\":{hash_json},\"callee_idx\":{callee_idx},\"dst\":{dst}}}}}")
            .as_bytes(),
    );
    Ok(())
}

/// Iteratively streams sorted-key canonical JSON of `StoreWorldStmt` into `hasher`, producing
/// 100% bit-identical bytes to `canonical_json_bytes` with O(1) call-stack depth.
fn hash_store_world_stmt_canonical_json(
    root: &StoreWorldStmt,
    hasher: &mut blake3::Hasher,
) -> Result<(), MultiTargetNpkgError> {
    let mut stack = vec![SpecJsonFrame::Stmt(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            SpecJsonFrame::Raw(raw) => {
                hasher.update(raw.as_bytes());
            }
            SpecJsonFrame::ForLoopTail {
                count_slot,
                iter_slot,
            } => {
                hasher.update(
                    format!(",\"count_slot\":{count_slot},\"iter_slot\":{iter_slot}}}}}")
                        .as_bytes(),
                );
            }
            SpecJsonFrame::Stmt(stmt) => match stmt {
                StoreWorldStmt::Nop => {
                    hasher.update(b"\"Nop\"");
                }
                StoreWorldStmt::SetConst { dst, imm } => {
                    hasher.update(
                        format!("{{\"SetConst\":{{\"dst\":{dst},\"imm\":{imm}}}}}").as_bytes(),
                    );
                }
                StoreWorldStmt::Copy { dst, src } => {
                    hasher
                        .update(format!("{{\"Copy\":{{\"dst\":{dst},\"src\":{src}}}}}").as_bytes());
                }
                StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                    let op_json = json_leaf(op, "BinOp.op")?;
                    hasher.update(
                        format!(
                            "{{\"BinOp\":{{\"dst\":{dst},\"lhs\":{lhs},\"op\":{op_json},\"rhs\":{rhs}}}}}"
                        )
                        .as_bytes(),
                    );
                }
                StoreWorldStmt::Load {
                    rc,
                    width,
                    dst,
                    base,
                    idx,
                } => {
                    let rc_json = json_leaf(rc, "Load.rc")?;
                    let width_json = json_leaf(width, "Load.width")?;
                    hasher.update(
                        format!(
                            "{{\"Load\":{{\"base\":{base},\"dst\":{dst},\"idx\":{idx},\"rc\":{rc_json},\"width\":{width_json}}}}}"
                        )
                        .as_bytes(),
                    );
                }
                StoreWorldStmt::LoadBE {
                    rc,
                    width,
                    dst,
                    base,
                    idx,
                } => {
                    let rc_json = json_leaf(rc, "LoadBE.rc")?;
                    let width_json = json_leaf(width, "LoadBE.width")?;
                    hasher.update(
                        format!(
                            "{{\"LoadBE\":{{\"base\":{base},\"dst\":{dst},\"idx\":{idx},\"rc\":{rc_json},\"width\":{width_json}}}}}"
                        )
                        .as_bytes(),
                    );
                }
                StoreWorldStmt::Store {
                    rc,
                    width,
                    base,
                    idx,
                    val,
                } => {
                    let rc_json = json_leaf(rc, "Store.rc")?;
                    let width_json = json_leaf(width, "Store.width")?;
                    hasher.update(
                        format!(
                            "{{\"Store\":{{\"base\":{base},\"idx\":{idx},\"rc\":{rc_json},\"val\":{val},\"width\":{width_json}}}}}"
                        )
                        .as_bytes(),
                    );
                }
                StoreWorldStmt::StoreBE {
                    rc,
                    width,
                    base,
                    idx,
                    val,
                } => {
                    let rc_json = json_leaf(rc, "StoreBE.rc")?;
                    let width_json = json_leaf(width, "StoreBE.width")?;
                    hasher.update(
                        format!(
                            "{{\"StoreBE\":{{\"base\":{base},\"idx\":{idx},\"rc\":{rc_json},\"val\":{val},\"width\":{width_json}}}}}"
                        )
                        .as_bytes(),
                    );
                }
                StoreWorldStmt::Call {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                } => {
                    hash_call_stmt_canonical_json(
                        "Call",
                        *dst,
                        *callee_idx,
                        callee_hash,
                        args,
                        hasher,
                    )?;
                }
                StoreWorldStmt::CallSW {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                } => {
                    hash_call_stmt_canonical_json(
                        "CallSW",
                        *dst,
                        *callee_idx,
                        callee_hash,
                        args,
                        hasher,
                    )?;
                }
                StoreWorldStmt::IfNz {
                    cond,
                    then_body,
                    else_body,
                } => {
                    hasher
                        .update(format!("{{\"IfNz\":{{\"cond\":{cond},\"else_body\":").as_bytes());
                    stack.push(SpecJsonFrame::Raw("}}"));
                    stack.push(SpecJsonFrame::Stmt(then_body));
                    stack.push(SpecJsonFrame::Raw(",\"then_body\":"));
                    stack.push(SpecJsonFrame::Stmt(else_body));
                }
                StoreWorldStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    body,
                } => {
                    hasher.update(b"{\"ForLoop\":{\"body\":");
                    stack.push(SpecJsonFrame::ForLoopTail {
                        count_slot: *count_slot,
                        iter_slot: *iter_slot,
                    });
                    stack.push(SpecJsonFrame::Stmt(body));
                }
                StoreWorldStmt::BreakIf { cond_slot } => {
                    hasher.update(
                        format!("{{\"BreakIf\":{{\"cond_slot\":{cond_slot}}}}}").as_bytes(),
                    );
                }
                StoreWorldStmt::Pair(a, b) => {
                    hasher.update(b"{\"Pair\":[");
                    stack.push(SpecJsonFrame::Raw("]}"));
                    stack.push(SpecJsonFrame::Stmt(b));
                    stack.push(SpecJsonFrame::Raw(","));
                    stack.push(SpecJsonFrame::Stmt(a));
                }
            },
        }
    }
    Ok(())
}

/// Computes the canonical target-agnostic Layer-1 `spec_id` =
/// `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` directly from the parsed AST
/// via an iterative sorted-key JSON stream (O(1) call-stack depth on arbitrarily deep DAGs).
pub fn compute_store_world_spec_id(
    prog: &StoreWorldSsaProgram,
) -> Result<String, MultiTargetNpkgError> {
    let fn_name_json = json_leaf(&prog.fn_name(), "fn_name")?;
    let spec_sem_id_json = json_leaf(&MULTI_TARGET_SPEC_SEM_ID, "spec_sem_id")?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_SPEC.as_bytes());
    hasher.update(b"\0");
    hasher.update(
        format!(
            "{{\"arity\":{},\"fn_name\":{fn_name_json},\"num_slots\":{},\"pure_spec_ast\":",
            prog.arity(),
            prog.num_slots()
        )
        .as_bytes(),
    );
    hash_store_world_stmt_canonical_json(prog.body(), &mut hasher)?;
    hasher.update(
        format!(
            ",\"ret_slot\":{},\"spec_sem_id\":{spec_sem_id_json}}}",
            prog.ret_slot()
        )
        .as_bytes(),
    );
    Ok(hasher.finalize().to_hex().to_string())
}

fn compute_slice_blake3(slice: &MultiTargetSlice) -> Result<String, MultiTargetNpkgError> {
    let MultiTargetSlice {
        target: _,
        target_tag,
        abi_name,
        spec_id,
        fn_name,
        verification_tier,
        residual_assumptions,
        payload_bytes: _,
        payload_len,
        payload_blake3,
        slice_blake3: _,
        static_stack_bound_bytes,
        instruction_or_op_count,
        lap_roundtrip_verified,
        rtl_metadata,
    } = slice;
    let input = CanonicalSliceDigestInput {
        spec_id,
        target_tag,
        abi_name,
        fn_name,
        verification_tier: *verification_tier,
        residual_assumptions,
        payload_len: *payload_len,
        payload_blake3,
        static_stack_bound_bytes: *static_stack_bound_bytes,
        instruction_or_op_count: *instruction_or_op_count,
        lap_roundtrip_verified: *lap_roundtrip_verified,
        rtl_metadata: rtl_metadata.as_ref(),
    };
    compute_canonical_domain_digest(
        MULTI_TARGET_SLICE_DOMAIN,
        &input,
        "failed computing slice digest",
    )
}

fn compute_bundle_blake3(
    schema: &str,
    fn_name: &str,
    arity: usize,
    spec_id: &str,
    spec_sem_id: &str,
    nssa_source_blake3: &str,
    slices: &[MultiTargetSlice],
) -> Result<String, MultiTargetNpkgError> {
    let mut pairs: Vec<(&str, &str)> = slices
        .iter()
        .map(|s| (s.target_tag.as_str(), s.slice_blake3.as_str()))
        .collect();
    pairs.sort_by_key(|&(tag, _)| tag);
    let input = CanonicalBundleDigestInput {
        schema,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slice_digests: pairs,
    };
    compute_canonical_domain_digest(
        MULTI_TARGET_BUNDLE_DOMAIN,
        &input,
        "failed computing bundle digest",
    )
}

fn make_slice(
    target: MultiTargetSliceKind,
    abi_name: &str,
    spec_id: &str,
    fn_name: &str,
    residual_assumptions: Vec<String>,
    payload_bytes: Vec<u8>,
    static_stack_bound_bytes: usize,
    instruction_or_op_count: usize,
    lap_roundtrip_verified: bool,
    rtl_metadata: Option<RtlVerilogMetadata>,
) -> Result<MultiTargetSlice, MultiTargetNpkgError> {
    if payload_bytes.is_empty() {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_EMPTY_SLICE",
            format!(
                "target `{}` produced empty payload bytes",
                target.canonical_tag()
            ),
        ));
    }
    let payload_len = payload_bytes.len();
    let payload_blake3 = blake3_domain(MULTI_TARGET_PAYLOAD_DOMAIN, &payload_bytes);
    let mut slice = MultiTargetSlice {
        target,
        target_tag: target.canonical_tag().to_string(),
        abi_name: abi_name.to_string(),
        spec_id: spec_id.to_string(),
        fn_name: fn_name.to_string(),
        verification_tier: target.expected_verification_tier(),
        residual_assumptions,
        payload_bytes,
        payload_len,
        payload_blake3,
        slice_blake3: String::new(),
        static_stack_bound_bytes,
        instruction_or_op_count,
        lap_roundtrip_verified,
        rtl_metadata,
    };
    slice.slice_blake3 = compute_slice_blake3(&slice)?;
    Ok(slice)
}

struct RtlWalkStats {
    nodes: usize,
    comb_ops: usize,
    branches: usize,
    max_loop_depth: usize,
    mem_ops: usize,
}

fn verilog_binop_expr(op: ScalarBinOp, lhs: usize, rhs: usize) -> String {
    match op {
        ScalarBinOp::Add => format!("slot[{lhs}] + slot[{rhs}]"),
        ScalarBinOp::Sub => format!("slot[{lhs}] - slot[{rhs}]"),
        ScalarBinOp::Mul => format!("slot[{lhs}] * slot[{rhs}]"),
        ScalarBinOp::Band => format!("slot[{lhs}] & slot[{rhs}]"),
        ScalarBinOp::Bor => format!("slot[{lhs}] | slot[{rhs}]"),
        ScalarBinOp::Bxor => format!("slot[{lhs}] ^ slot[{rhs}]"),
        ScalarBinOp::Shl => format!("slot[{lhs}] << (slot[{rhs}] & 64'd63)"),
        ScalarBinOp::Shr => format!("slot[{lhs}] >> (slot[{rhs}] & 64'd63)"),
        ScalarBinOp::Eq => format!("(slot[{lhs}] == slot[{rhs}]) ? 64'd1 : 64'd0"),
        ScalarBinOp::Ne => format!("(slot[{lhs}] != slot[{rhs}]) ? 64'd1 : 64'd0"),
        ScalarBinOp::Ult => format!("(slot[{lhs}] < slot[{rhs}]) ? 64'd1 : 64'd0"),
        ScalarBinOp::Ule => format!("(slot[{lhs}] <= slot[{rhs}]) ? 64'd1 : 64'd0"),
        ScalarBinOp::Slt => {
            format!("($signed(slot[{lhs}]) < $signed(slot[{rhs}])) ? 64'd1 : 64'd0")
        }
        ScalarBinOp::Sle => {
            format!("($signed(slot[{lhs}]) <= $signed(slot[{rhs}])) ? 64'd1 : 64'd0")
        }
    }
}

enum RtlEmitFrame<'a> {
    Stmt {
        stmt: &'a StoreWorldStmt,
        indent: usize,
        loop_depth: usize,
    },
    ElseSeparator {
        indent: usize,
    },
    EndBlock {
        indent: usize,
    },
}

fn emit_rtl_stmt(
    root: &StoreWorldStmt,
    indent: usize,
    loop_depth: usize,
    stats: &mut RtlWalkStats,
    out: &mut String,
) -> Result<(), MultiTargetNpkgError> {
    let mut stack = vec![RtlEmitFrame::Stmt {
        stmt: root,
        indent,
        loop_depth,
    }];
    while let Some(frame) = stack.pop() {
        match frame {
            RtlEmitFrame::ElseSeparator { indent } => {
                let pad = " ".repeat(indent);
                let _ = writeln!(out, "{pad}end else begin");
            }
            RtlEmitFrame::EndBlock { indent } => {
                let pad = " ".repeat(indent);
                let _ = writeln!(out, "{pad}end");
            }
            RtlEmitFrame::Stmt {
                stmt,
                indent,
                loop_depth,
            } => {
                stats.nodes = stats.nodes.saturating_add(1);
                if stats.nodes > MAX_RTL_STMT_NODES {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_UNSUPPORTED_OP",
                        format!("RTL synthesis node budget ({MAX_RTL_STMT_NODES}) exceeded"),
                    ));
                }
                let pad = " ".repeat(indent);
                match stmt {
                    StoreWorldStmt::Nop => {}
                    StoreWorldStmt::SetConst { dst, imm } => {
                        stats.comb_ops = stats.comb_ops.saturating_add(1);
                        let _ = writeln!(out, "{pad}slot[{dst}] = 64'h{imm:016x};");
                    }
                    StoreWorldStmt::Copy { dst, src } => {
                        stats.comb_ops = stats.comb_ops.saturating_add(1);
                        let _ = writeln!(out, "{pad}slot[{dst}] = slot[{src}];");
                    }
                    StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                        stats.comb_ops = stats.comb_ops.saturating_add(1);
                        let expr = verilog_binop_expr(*op, *lhs, *rhs);
                        let _ = writeln!(out, "{pad}slot[{dst}] = {expr};");
                    }
                    StoreWorldStmt::Load {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    }
                    | StoreWorldStmt::LoadBE {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    } => {
                        if matches!(rc, MemRegionClass::MmioVolatile) {
                            return Err(MultiTargetNpkgError::new(
                                "E_MULTI_TARGET_UNSUPPORTED_OP",
                                "clocked RTL synthesis rejects volatile MMIO loads (host-bus side effect)",
                            ));
                        }
                        stats.mem_ops = stats.mem_ops.saturating_add(1);
                        let _ = writeln!(
                            out,
                            "{pad}/* ram_load({width:?}) */ slot[{dst}] = ram_mem[(slot[{base}] + slot[{idx}]) & 12'hfff];"
                        );
                    }
                    StoreWorldStmt::Store {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    }
                    | StoreWorldStmt::StoreBE {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    } => {
                        if matches!(rc, MemRegionClass::MmioVolatile) {
                            return Err(MultiTargetNpkgError::new(
                                "E_MULTI_TARGET_UNSUPPORTED_OP",
                                "clocked RTL synthesis rejects volatile MMIO stores (host-bus side effect)",
                            ));
                        }
                        stats.mem_ops = stats.mem_ops.saturating_add(1);
                        let _ = writeln!(
                            out,
                            "{pad}/* ram_store({width:?}) */ ram_mem[(slot[{base}] + slot[{idx}]) & 12'hfff] = slot[{val}];"
                        );
                    }
                    StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => {
                        return Err(MultiTargetNpkgError::new(
                            "E_MULTI_TARGET_UNSUPPORTED_OP",
                            "clocked RTL synthesis requires leaf .nssa kernels (external Call/CallSW unsupported)",
                        ));
                    }
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        stats.branches = stats.branches.saturating_add(1);
                        let _ = writeln!(out, "{pad}if (slot[{cond}] != 64'd0) begin");
                        let child_indent = indent.saturating_add(2);
                        stack.push(RtlEmitFrame::EndBlock { indent });
                        stack.push(RtlEmitFrame::Stmt {
                            stmt: else_body,
                            indent: child_indent,
                            loop_depth,
                        });
                        stack.push(RtlEmitFrame::ElseSeparator { indent });
                        stack.push(RtlEmitFrame::Stmt {
                            stmt: then_body,
                            indent: child_indent,
                            loop_depth,
                        });
                    }
                    StoreWorldStmt::ForLoop {
                        count_slot,
                        iter_slot,
                        body,
                    } => {
                        let next_depth = loop_depth.saturating_add(1);
                        if next_depth > stats.max_loop_depth {
                            stats.max_loop_depth = next_depth;
                        }
                        let _ = writeln!(
                            out,
                            "{pad}for (slot[{iter_slot}] = 64'd0; slot[{iter_slot}] < slot[{count_slot}]; slot[{iter_slot}] = slot[{iter_slot}] + 64'd1) begin"
                        );
                        stack.push(RtlEmitFrame::EndBlock { indent });
                        stack.push(RtlEmitFrame::Stmt {
                            stmt: body,
                            indent: indent.saturating_add(2),
                            loop_depth: next_depth,
                        });
                    }
                    StoreWorldStmt::BreakIf { cond_slot } => {
                        if loop_depth == 0 {
                            return Err(MultiTargetNpkgError::new(
                                "E_MULTI_TARGET_UNSUPPORTED_OP",
                                "break_if outside bounded ForLoop cannot be lowered to clocked RTL",
                            ));
                        }
                        stats.branches = stats.branches.saturating_add(1);
                        let _ = writeln!(
                            out,
                            "{pad}if (slot[{cond_slot}] != 64'd0) disable noble_loop_d{loop_depth};"
                        );
                    }
                    StoreWorldStmt::Pair(a, b) => {
                        stack.push(RtlEmitFrame::Stmt {
                            stmt: b,
                            indent,
                            loop_depth,
                        });
                        stack.push(RtlEmitFrame::Stmt {
                            stmt: a,
                            indent,
                            loop_depth,
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

fn sanitize_verilog_ident(name: &str) -> Result<String, MultiTargetNpkgError> {
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_INVALID_IDENT",
            format!("kernel function name `{name}` is not a valid ASCII Verilog identifier"),
        ));
    }
    Ok(format!("noble_rtl_{name}"))
}

fn lower_store_world_to_clocked_rtl(
    prog: &StoreWorldSsaProgram,
    spec_id: &str,
) -> Result<(Vec<u8>, RtlVerilogMetadata), MultiTargetNpkgError> {
    let module_name = sanitize_verilog_ident(prog.fn_name())?;
    let arity = prog.arity();
    let num_slots = prog.num_slots();
    let ret_slot = prog.ret_slot();

    let mut stats = RtlWalkStats {
        nodes: 0,
        comb_ops: 0,
        branches: 0,
        max_loop_depth: 0,
        mem_ops: 0,
    };
    let mut body_verilog = String::new();
    emit_rtl_stmt(prog.body(), 8, 0, &mut stats, &mut body_verilog)?;

    let input_ports: Vec<String> = (0..arity).map(|i| format!("arg{i}")).collect();
    let mut src = String::new();
    let _ = writeln!(
        src,
        "// Noble Clocked IEEE 1364-2005 RTL Slice (untrusted noble-lower; spec_id={spec_id})"
    );
    let _ = writeln!(src, "`timescale 1ns/1ps");
    let _ = writeln!(src, "module {module_name} (");
    let _ = writeln!(src, "  input  wire        clk,");
    let _ = writeln!(src, "  input  wire        rst_n,");
    let _ = writeln!(src, "  input  wire        valid_in,");
    for port in &input_ports {
        let _ = writeln!(src, "  input  wire [63:0] {port},");
    }
    let _ = writeln!(src, "  output reg         valid_out,");
    let _ = writeln!(src, "  output reg  [63:0] ret_val");
    let _ = writeln!(src, ");");
    let _ = writeln!(
        src,
        "  reg [63:0] slot [0:{}];",
        num_slots.saturating_sub(1)
    );
    if stats.mem_ops > 0 {
        let _ = writeln!(src, "  reg [63:0] ram_mem [0:4095];");
    }
    let _ = writeln!(src, "  integer k;");
    let _ = writeln!(src, "  always @(posedge clk or negedge rst_n) begin");
    let _ = writeln!(src, "    if (!rst_n) begin");
    let _ = writeln!(src, "      valid_out <= 1'b0;");
    let _ = writeln!(src, "      ret_val   <= 64'd0;");
    let _ = writeln!(
        src,
        "      for (k = 0; k < {num_slots}; k = k + 1) slot[k] <= 64'd0;"
    );
    let _ = writeln!(src, "    end else begin");
    let _ = writeln!(src, "      valid_out <= valid_in;");
    let _ = writeln!(src, "      if (valid_in) begin");
    for (idx, port) in input_ports.iter().enumerate() {
        let _ = writeln!(src, "        slot[{idx}] = {port};");
    }
    src.push_str(&body_verilog);
    let _ = writeln!(src, "        ret_val <= slot[{ret_slot}];");
    let _ = writeln!(src, "      end");
    let _ = writeln!(src, "    end");
    let _ = writeln!(src, "  end");
    let _ = writeln!(src, "endmodule");

    let latency = 1usize
        .saturating_add(stats.max_loop_depth)
        .saturating_add(usize::from(stats.mem_ops > 0));
    let meta = RtlVerilogMetadata {
        module_name,
        clock_port: "clk".to_string(),
        reset_n_port: "rst_n".to_string(),
        valid_in_port: "valid_in".to_string(),
        valid_out_port: "valid_out".to_string(),
        ret_port: "ret_val".to_string(),
        input_ports,
        arg_count: arity,
        local_slot_count: num_slots,
        comb_op_count: stats.comb_ops,
        branch_count: stats.branches,
        bounded_loop_depth: stats.max_loop_depth,
        memory_op_count: stats.mem_ops,
        estimated_latency_cycles: latency,
    };
    Ok((src.into_bytes(), meta))
}

/// Shared 5-target lowering core over a validated [`StoreWorldSsaProgram`].
///
/// Both [`lower_nssa_to_multi_target_npkg_v3`] and [`lower_nfd1_to_multi_target_npkg_v3`]
/// delegate 100% of target lowering, Layer-1 `spec_id` derivation, slice digest binding,
/// and fail-closed bundle verification here with zero duplicated logic.
///
/// Note on identity derivation:
/// - `spec_id` is derived strictly from the canonical `StoreWorldSsaProgram` AST
///   (`fn_name`, `arity`, `num_slots`, `ret_slot`, `body`, `spec_sem_id`) via
///   [`compute_store_world_spec_id`] — never from raw `.nssa` text.
/// - `nssa_source_blake3` carries `blake3_domain(MULTI_TARGET_SSA_DOMAIN, nssa_src)` for
///   text inputs (preserving exact `.nssa` bundle digests) and the alpha-canonical
///   `decoded.canonical_ssa_blake3` (`prog.ssa_blake3()`) for store-native `NFD1` inputs.
fn lower_store_world_program_to_multi_target_npkg_v3(
    prog: &StoreWorldSsaProgram,
    nssa_source_blake3: String,
) -> Result<MultiTargetNpkgBundle, MultiTargetNpkgError> {
    if !prog.callees().is_empty()
        || !prog.sw_callees().is_empty()
        || !prog.sw_imports().is_empty()
        || prog.body().call_count() > 0
    {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_UNSUPPORTED_OP",
            format!(
                "kernel `{}` contains external Call/CallSW ops unsupported by unified 5-target leaf lowering",
                prog.fn_name()
            ),
        ));
    }

    let spec_id = compute_store_world_spec_id(prog)?;
    let fn_name = prog.fn_name().to_string();
    let arity = prog.arity();

    // 5. clocked RTL Verilog (`T1_RTL_HARDWARE`, IEEE 1364-2005 synchronous module)
    // Lower iteratively first so over-budget deep AST spines (> MAX_RTL_STMT_NODES) fail closed
    // before invoking native ISA backends; slices remain ordered canonically below.
    let (rtl_bytes, rtl_meta) = lower_store_world_to_clocked_rtl(prog, &spec_id)?;
    let rtl_ops = rtl_meta
        .comb_op_count
        .saturating_add(rtl_meta.branch_count)
        .saturating_add(rtl_meta.memory_op_count);
    let rtl_slice = make_slice(
        MultiTargetSliceKind::RtlVerilog,
        "ieee1364_2005_clocked_valid_ready",
        &spec_id,
        &fn_name,
        vec![MultiTargetSliceKind::RtlVerilog
            .required_residual_assumption()
            .to_string()],
        rtl_bytes,
        0,
        rtl_ops,
        false,
        Some(rtl_meta),
    )?;

    // 1. x86_64 (`T1_NATIVE_BYTES`, System V AMD64)
    let x86 = compile_store_world_regalloc(prog).map_err(|e| {
        map_call_err(
            "E_MULTI_TARGET_X86_LOWER_FAILED",
            "x86_64 lowering failed",
            e,
        )
    })?;
    let x86_slice = make_slice(
        MultiTargetSliceKind::X86_64,
        "sysv_amd64",
        &spec_id,
        &fn_name,
        vec![MultiTargetSliceKind::X86_64
            .required_residual_assumption()
            .to_string()],
        x86.text_bytes,
        x86.static_stack_bound_bytes,
        x86.text_len,
        false,
        None,
    )?;

    // 2. aarch64 (`T1_NATIVE_BYTES`, AAPCS64)
    let a64 = lower_nssa_to_aarch64(prog).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_AARCH64_LOWER_FAILED",
            format!("aarch64 lowering failed: {e}"),
        )
    })?;
    let a64_inst_count = a64.words.len();
    let a64_stack_bytes = usize::try_from(a64.static_stack_bound_bytes).map_err(|_| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_AARCH64_LOWER_FAILED",
            "aarch64 static_stack_bound_bytes overflows usize",
        )
    })?;
    let a64_slice = make_slice(
        MultiTargetSliceKind::Aarch64,
        "aapcs64",
        &spec_id,
        &fn_name,
        vec![MultiTargetSliceKind::Aarch64
            .required_residual_assumption()
            .to_string()],
        a64.bytes,
        a64_stack_bytes,
        a64_inst_count,
        a64.lap_roundtrip_verified,
        None,
    )?;

    // 3. riscv64 (`T1_NATIVE_BYTES`, RV64GC LP64)
    let rv64 =
        compile_store_world_to_riscv64(prog, RegAllocPolicy::CanonicalLinkedPcc).map_err(|e| {
            MultiTargetNpkgError::new(
                "E_MULTI_TARGET_RISCV64_LOWER_FAILED",
                format!("riscv64 lowering failed: {e}"),
            )
        })?;
    let rv64_slice = make_slice(
        MultiTargetSliceKind::Riscv64,
        rv64.lowered.abi_name,
        &spec_id,
        &fn_name,
        vec![MultiTargetSliceKind::Riscv64
            .required_residual_assumption()
            .to_string()],
        rv64.lowered.text_bytes,
        rv64.lowered.peak_stack_bytes,
        rv64.lowered.inst_count,
        rv64.lowered.lap_roundtrip_verified,
        None,
    )?;

    // 4. wasm32 (`T2_PORTABLE_BYTECODE`, MVP WASM — host/browser JIT honestly outside Lean TCB)
    let wasm_opts = WasmEmitOptions::defined_memory(1, Some(16)).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_WASM32_LOWER_FAILED",
            format!("wasm32 options invalid: {e}"),
        )
    })?;
    let wasm = lower_store_world_to_wasm(prog, &wasm_opts).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_WASM32_LOWER_FAILED",
            format!("wasm32 lowering failed: {e}"),
        )
    })?;
    let wasm_len = wasm.wasm_bytes.len();
    let wasm_slice = make_slice(
        MultiTargetSliceKind::Wasm32,
        "wasm32_mvp_linear_mem",
        &spec_id,
        &fn_name,
        vec![MultiTargetSliceKind::Wasm32
            .required_residual_assumption()
            .to_string()],
        wasm.wasm_bytes,
        0,
        wasm_len,
        false,
        None,
    )?;

    let slices = vec![x86_slice, a64_slice, rv64_slice, wasm_slice, rtl_slice];
    let bundle_blake3 = compute_bundle_blake3(
        MULTI_TARGET_NPKG_SCHEMA,
        &fn_name,
        arity,
        &spec_id,
        MULTI_TARGET_SPEC_SEM_ID,
        &nssa_source_blake3,
        &slices,
    )?;

    let bundle = MultiTargetNpkgBundle {
        schema: MULTI_TARGET_NPKG_SCHEMA.to_string(),
        compiler_trust_role: "untrusted_lowerer".to_string(),
        independent_kernel_verified: false,
        execution_admitted: false,
        fn_name,
        arity,
        spec_id,
        spec_sem_id: MULTI_TARGET_SPEC_SEM_ID.to_string(),
        nssa_source_blake3,
        slices,
        bundle_blake3,
    };
    verify_multi_target_bundle(&bundle)?;
    Ok(bundle)
}

/// Lowers one canonical `.nssa` source directly in Rust across all 5 targets
/// (`x86_64`, `aarch64`, `riscv64`, `wasm32`, clocked `rtl` Verilog) bound to one shared
/// Layer-1 `spec_id`.
pub fn lower_nssa_to_multi_target_npkg_v3(
    nssa_src: &str,
) -> Result<MultiTargetNpkgBundle, MultiTargetNpkgError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(nssa_src, &reg).map_err(|e| {
        map_call_err(
            "E_MULTI_TARGET_PARSE_FAILED",
            "failed parsing .nssa source",
            e,
        )
    })?;
    let nssa_source_blake3 = blake3_domain(MULTI_TARGET_SSA_DOMAIN, nssa_src.as_bytes());
    lower_store_world_program_to_multi_target_npkg_v3(&prog, nssa_source_blake3)
}

/// Decodes a store-native `NFD1` flat binary SSA DAG fail-closed via
/// [`decode_and_lift_nfd1_program`] (`FlatDagArena::decode_nfd1`), lifts directly into a
/// validated [`StoreWorldSsaProgram`] without emitting or re-parsing `.nssa` text, and lowers
/// all 5 targets (`x86_64`, `aarch64`, `riscv64`, `wasm32`, clocked `rtl` Verilog) under the
/// specified export symbol name.
///
/// When `export_name` matches a `.nssa` function's name, `spec_id`, all 5 target slice
/// payloads, all `slice_blake3` digests, and the assembled `NFAT` v3 bytes are 100%
/// bit-identical to [`lower_nssa_to_multi_target_npkg_v3`].
pub fn lower_nfd1_to_multi_target_npkg_v3_with_export(
    nfd1_bytes: &[u8],
    export_name: &str,
) -> Result<MultiTargetNpkgBundle, MultiTargetNpkgError> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, export_name).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_NFD1_DECODE_FAILED",
            format!("failed decoding NFD1 flat SSA DAG: {e}"),
        )
    })?;
    lower_store_world_program_to_multi_target_npkg_v3(
        &decoded.program,
        decoded.canonical_ssa_blake3,
    )
}

/// Decodes a store-native `NFD1` flat binary SSA DAG fail-closed and lowers all 5 targets
/// (`x86_64`, `aarch64`, `riscv64`, `wasm32`, clocked `rtl` Verilog) directly without `.nssa`
/// text re-parsing, using the canonical alpha-erased export name [`DEFAULT_NFD1_EXPORT_NAME`].
pub fn lower_nfd1_to_multi_target_npkg_v3(
    nfd1_bytes: &[u8],
) -> Result<MultiTargetNpkgBundle, MultiTargetNpkgError> {
    lower_nfd1_to_multi_target_npkg_v3_with_export(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)
}

/// Fail-closed structural, digest, cross-target `spec_id`, and tier-honesty verifier for a
/// [`MultiTargetNpkgBundle`].
///
/// Exhaustively destructures every field (ZERO `..` wildcards) so adding a field without auditing
/// it is an immediate compile error.
pub fn verify_multi_target_bundle(
    bundle: &MultiTargetNpkgBundle,
) -> Result<(), MultiTargetNpkgError> {
    let MultiTargetNpkgBundle {
        schema,
        compiler_trust_role,
        independent_kernel_verified,
        execution_admitted,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slices,
        bundle_blake3,
    } = bundle;

    if schema != MULTI_TARGET_NPKG_SCHEMA {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_SCHEMA_MISMATCH",
            format!("unexpected schema `{schema}`, expected `{MULTI_TARGET_NPKG_SCHEMA}`"),
        ));
    }
    if compiler_trust_role != "untrusted_lowerer"
        || *independent_kernel_verified
        || *execution_admitted
    {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DISHONEST_TRUST_ROLE",
            "noble-lower multi-target bundles MUST remain untrusted_lowerer (not independently verified or execution-admitted)",
        ));
    }
    if spec_sem_id != MULTI_TARGET_SPEC_SEM_ID {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_SPEC_SEM_MISMATCH",
            format!("unexpected spec_sem_id `{spec_sem_id}`"),
        ));
    }
    if spec_id.len() != 64 || !spec_id.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_SPEC_ID_MISMATCH",
            format!("malformed spec_id `{spec_id}`"),
        ));
    }
    if nssa_source_blake3.len() != 64 || !nssa_source_blake3.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_BUNDLE_DIGEST_MISMATCH",
            format!("malformed nssa_source_blake3 `{nssa_source_blake3}`"),
        ));
    }
    if slices.len() != MultiTargetSliceKind::ALL.len() {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_INCOMPLETE_SLICES",
            format!(
                "expected {} slices, found {}",
                MultiTargetSliceKind::ALL.len(),
                slices.len()
            ),
        ));
    }

    let mut seen = [false; 5];
    for slice in slices {
        let MultiTargetSlice {
            target,
            target_tag,
            abi_name,
            spec_id: slice_spec_id,
            fn_name: slice_fn_name,
            verification_tier,
            residual_assumptions,
            payload_bytes,
            payload_len,
            payload_blake3,
            slice_blake3,
            static_stack_bound_bytes: _,
            instruction_or_op_count: _,
            lap_roundtrip_verified: _,
            rtl_metadata,
        } = slice;

        let slot_idx = match target {
            MultiTargetSliceKind::X86_64 => 0,
            MultiTargetSliceKind::Aarch64 => 1,
            MultiTargetSliceKind::Riscv64 => 2,
            MultiTargetSliceKind::Wasm32 => 3,
            MultiTargetSliceKind::RtlVerilog => 4,
        };
        if seen[slot_idx] {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_DUPLICATE_SLICE",
                format!("duplicate target slice `{}`", target.canonical_tag()),
            ));
        }
        seen[slot_idx] = true;

        if target_tag != target.canonical_tag() {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_MALFORMED",
                format!(
                    "target_tag `{target_tag}` mismatches target kind `{}`",
                    target.canonical_tag()
                ),
            ));
        }
        if abi_name.is_empty() {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_MALFORMED",
                format!("target `{target_tag}` has empty abi_name"),
            ));
        }
        if slice_spec_id != spec_id {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SPEC_ID_MISMATCH",
                format!(
                    "target `{target_tag}` spec_id `{slice_spec_id}` != bundle spec_id `{spec_id}`"
                ),
            ));
        }
        if slice_fn_name != fn_name {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_FN_NAME_MISMATCH",
                format!(
                    "target `{target_tag}` fn_name `{slice_fn_name}` != bundle fn_name `{fn_name}`"
                ),
            ));
        }
        if *verification_tier != target.expected_verification_tier() {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_DISHONEST_TIER",
                format!(
                    "target `{target_tag}` declared `{}` instead of `{}`",
                    verification_tier.canonical_name(),
                    target.expected_verification_tier().canonical_name()
                ),
            ));
        }
        if residual_assumptions.is_empty()
            || residual_assumptions.iter().any(|r| r.trim().is_empty())
        {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_DISHONEST_TIER",
                format!("target `{target_tag}` must disclose non-empty residual_assumptions"),
            ));
        }
        let required_assumption = target.required_residual_assumption();
        if !residual_assumptions
            .iter()
            .any(|r| r == required_assumption)
        {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_DISHONEST_TIER",
                format!(
                    "target `{target_tag}` ({}) MUST disclose `{required_assumption}`",
                    verification_tier.canonical_name()
                ),
            ));
        }
        if payload_bytes.is_empty() || payload_bytes.len() != *payload_len {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_MALFORMED",
                format!(
                    "target `{target_tag}` payload_bytes.len()={} != payload_len={payload_len}",
                    payload_bytes.len()
                ),
            ));
        }
        let align = target.required_alignment_bytes();
        if payload_bytes.len() % align != 0 {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_MALFORMED",
                format!(
                    "target `{target_tag}` payload len {} is not {align}-byte aligned",
                    payload_bytes.len()
                ),
            ));
        }
        match target {
            MultiTargetSliceKind::Wasm32 => {
                if rtl_metadata.is_some() {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "wasm32 slice must not carry rtl_metadata",
                    ));
                }
                if payload_bytes.len() < WASM_MAGIC_HEADER.len()
                    || payload_bytes[..8] != WASM_MAGIC_HEADER
                {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "wasm32 slice missing canonical \\0asm\\x01\\0\\0\\0 header",
                    ));
                }
            }
            MultiTargetSliceKind::RtlVerilog => {
                let Some(meta) = rtl_metadata else {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "rtl slice missing required RtlVerilogMetadata",
                    ));
                };
                let verilog = std::str::from_utf8(payload_bytes).map_err(|_| {
                    MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "rtl slice payload is not valid UTF-8 Verilog",
                    )
                })?;
                if !verilog.contains(&format!("module {}", meta.module_name))
                    || !verilog.contains("always @(posedge clk or negedge rst_n)")
                    || !verilog.contains("endmodule")
                {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "rtl slice missing clocked module/always/endmodule structure",
                    ));
                }
            }
            MultiTargetSliceKind::X86_64
            | MultiTargetSliceKind::Aarch64
            | MultiTargetSliceKind::Riscv64 => {
                if rtl_metadata.is_some() {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        format!("native ISA slice `{target_tag}` must not carry rtl_metadata"),
                    ));
                }
            }
        }

        let recomputed_payload_b3 = blake3_domain(MULTI_TARGET_PAYLOAD_DOMAIN, payload_bytes);
        if &recomputed_payload_b3 != payload_blake3 {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_DIGEST_MISMATCH",
                format!(
                    "target `{target_tag}` payload_blake3 mismatch: actual `{recomputed_payload_b3}` != declared `{payload_blake3}`"
                ),
            ));
        }
        let recomputed_slice_b3 = compute_slice_blake3(slice)?;
        if &recomputed_slice_b3 != slice_blake3 {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_SLICE_DIGEST_MISMATCH",
                format!(
                    "target `{target_tag}` slice_blake3 mismatch: actual `{recomputed_slice_b3}` != declared `{slice_blake3}`"
                ),
            ));
        }
    }

    if !seen.into_iter().all(|v| v) {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_INCOMPLETE_SLICES",
            "multi-target bundle missing one or more required target slices",
        ));
    }

    let recomputed_bundle_b3 = compute_bundle_blake3(
        schema,
        fn_name,
        *arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slices,
    )?;
    if &recomputed_bundle_b3 != bundle_blake3 {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_BUNDLE_DIGEST_MISMATCH",
            format!(
                "bundle_blake3 mismatch: actual `{recomputed_bundle_b3}` != declared `{bundle_blake3}`"
            ),
        ));
    }
    Ok(())
}

/// Assembles a deterministic `NFAT` v3 binary multi-target slice table from a verified
/// [`MultiTargetNpkgBundle`]:
/// `[NFAT(4) | version=3(u16 LE) | slice_count(u16 LE) | spec_id_b3(32) | entries(N * 42) | payloads]`.
pub fn assemble_nfat_v3_slices(
    bundle: &MultiTargetNpkgBundle,
) -> Result<Vec<u8>, MultiTargetNpkgError> {
    verify_multi_target_bundle(bundle)?;
    let slice_count = u16::try_from(bundle.slices.len()).map_err(|_| {
        MultiTargetNpkgError::new("E_MULTI_TARGET_NFAT_OVERFLOW", "slice count exceeds u16")
    })?;
    let spec_id_raw = decode_hex32(&bundle.spec_id)?;

    let header_bytes = 4usize + 2 + 2 + 32;
    let entry_bytes = 2usize + 4 + 4 + 32;
    let table_end = header_bytes
        .checked_add(bundle.slices.len().saturating_mul(entry_bytes))
        .ok_or_else(|| {
            MultiTargetNpkgError::new("E_MULTI_TARGET_NFAT_OVERFLOW", "NFAT table size overflow")
        })?;

    let mut out = Vec::with_capacity(table_end);
    out.extend_from_slice(MULTI_TARGET_NFAT_MAGIC);
    out.extend_from_slice(&MULTI_TARGET_NFAT_VERSION.to_le_bytes());
    out.extend_from_slice(&slice_count.to_le_bytes());
    out.extend_from_slice(&spec_id_raw);

    let mut cur_offset = u32::try_from(table_end).map_err(|_| {
        MultiTargetNpkgError::new("E_MULTI_TARGET_NFAT_OVERFLOW", "NFAT offset exceeds u32")
    })?;
    for slice in &bundle.slices {
        let len_u32 = u32::try_from(slice.payload_bytes.len()).map_err(|_| {
            MultiTargetNpkgError::new("E_MULTI_TARGET_NFAT_OVERFLOW", "slice len exceeds u32")
        })?;
        let slice_b3_raw = decode_hex32(&slice.slice_blake3)?;
        out.extend_from_slice(&slice.target.nfat_arch_id().to_le_bytes());
        out.extend_from_slice(&cur_offset.to_le_bytes());
        out.extend_from_slice(&len_u32.to_le_bytes());
        out.extend_from_slice(&slice_b3_raw);
        cur_offset = cur_offset.checked_add(len_u32).ok_or_else(|| {
            MultiTargetNpkgError::new(
                "E_MULTI_TARGET_NFAT_OVERFLOW",
                "NFAT payload offset overflow",
            )
        })?;
    }
    for slice in &bundle.slices {
        out.extend_from_slice(&slice.payload_bytes);
    }
    Ok(out)
}

fn decode_hex32(hex: &str) -> Result<[u8; 32], MultiTargetNpkgError> {
    if hex.len() != 64 {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DIGEST_FAILED",
            format!("expected 64 hex chars, got {}", hex.len()),
        ));
    }
    let mut out = [0u8; 32];
    let bytes = hex.as_bytes();
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, MultiTargetNpkgError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DIGEST_FAILED",
            format!("invalid hex byte 0x{b:02x}"),
        )),
    }
}
