#![forbid(unsafe_code)]
//! Unified Native Rust Multi-Target `.npkg v3` Slice Emission (`multi_target_npkg.rs`).
//!
//! Takes ONE canonical `.nssa` StoreWorld program (one target-agnostic 4-layer `spec_id` =
//! `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})`) and lowers/assembles a
//! deterministic 5-target bundle directly in safe Rust — replacing fragmented `.mjs` scripts:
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
use noble_ssa::nssa_call_ir::{CalleeRegistry, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, MemRegionClass, StoreWorldSsaProgram, StoreWorldStmt,
};

use crate::aarch64_lower::lower_nssa_to_aarch64;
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
struct CanonicalSpecPayload<'a> {
    fn_name: &'a str,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    pure_spec_ast: &'a StoreWorldStmt,
    spec_sem_id: &'a str,
}

#[derive(Serialize)]
struct CanonicalSliceDigestInput<'a> {
    spec_id: &'a str,
    target_tag: &'a str,
    abi_name: &'a str,
    fn_name: &'a str,
    verification_tier: VerificationTier,
    payload_len: usize,
    payload_blake3: &'a str,
    static_stack_bound_bytes: usize,
    instruction_or_op_count: usize,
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

/// Computes the canonical target-agnostic Layer-1 `spec_id` =
/// `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` directly from the parsed AST.
pub fn compute_store_world_spec_id(
    prog: &StoreWorldSsaProgram,
) -> Result<String, MultiTargetNpkgError> {
    let payload = CanonicalSpecPayload {
        fn_name: prog.fn_name(),
        arity: prog.arity(),
        num_slots: prog.num_slots(),
        ret_slot: prog.ret_slot(),
        pure_spec_ast: prog.body(),
        spec_sem_id: MULTI_TARGET_SPEC_SEM_ID,
    };
    canonical_blake3_domain(DOMAIN_SPEC, &payload).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_SPEC_ID_FAILED",
            format!("failed computing canonical spec_id: {}: {}", e.code, e.message),
        )
    })
}

fn compute_slice_blake3(slice: &MultiTargetSlice) -> Result<String, MultiTargetNpkgError> {
    let MultiTargetSlice {
        target: _,
        target_tag,
        abi_name,
        spec_id,
        fn_name,
        verification_tier,
        residual_assumptions: _,
        payload_bytes: _,
        payload_len,
        payload_blake3,
        slice_blake3: _,
        static_stack_bound_bytes,
        instruction_or_op_count,
        lap_roundtrip_verified: _,
        rtl_metadata,
    } = slice;
    let input = CanonicalSliceDigestInput {
        spec_id,
        target_tag,
        abi_name,
        fn_name,
        verification_tier: *verification_tier,
        payload_len: *payload_len,
        payload_blake3,
        static_stack_bound_bytes: *static_stack_bound_bytes,
        instruction_or_op_count: *instruction_or_op_count,
        rtl_metadata: rtl_metadata.as_ref(),
    };
    canonical_blake3_domain(MULTI_TARGET_SLICE_DOMAIN, &input).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DIGEST_FAILED",
            format!("failed computing slice digest: {}: {}", e.code, e.message),
        )
    })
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
    canonical_blake3_domain(MULTI_TARGET_BUNDLE_DOMAIN, &input).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_DIGEST_FAILED",
            format!("failed computing bundle digest: {}: {}", e.code, e.message),
        )
    })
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
            format!("target `{}` produced empty payload bytes", target.canonical_tag()),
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

fn emit_rtl_stmt(
    stmt: &StoreWorldStmt,
    indent: usize,
    loop_depth: usize,
    stats: &mut RtlWalkStats,
    out: &mut String,
) -> Result<(), MultiTargetNpkgError> {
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
            emit_rtl_stmt(then_body, indent + 2, loop_depth, stats, out)?;
            let _ = writeln!(out, "{pad}end else begin");
            emit_rtl_stmt(else_body, indent + 2, loop_depth, stats, out)?;
            let _ = writeln!(out, "{pad}end");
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
            emit_rtl_stmt(body, indent + 2, next_depth, stats, out)?;
            let _ = writeln!(out, "{pad}end");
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
            emit_rtl_stmt(a, indent, loop_depth, stats, out)?;
            emit_rtl_stmt(b, indent, loop_depth, stats, out)?;
        }
    }
    Ok(())
}

fn sanitize_verilog_ident(name: &str) -> Result<String, MultiTargetNpkgError> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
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
    let _ = writeln!(src, "  reg [63:0] slot [0:{}];", num_slots.saturating_sub(1));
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

/// Lowers one canonical `.nssa` source directly in Rust across all 5 targets
/// (`x86_64`, `aarch64`, `riscv64`, `wasm32`, clocked `rtl` Verilog) bound to one shared
/// Layer-1 `spec_id`.
pub fn lower_nssa_to_multi_target_npkg_v3(
    nssa_src: &str,
) -> Result<MultiTargetNpkgBundle, MultiTargetNpkgError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(nssa_src, &reg).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_PARSE_FAILED",
            format!("failed parsing .nssa source: {}: {}", e.code, e.message),
        )
    })?;
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() || prog.body().call_count() > 0 {
        return Err(MultiTargetNpkgError::new(
            "E_MULTI_TARGET_UNSUPPORTED_OP",
            format!(
                "kernel `{}` contains external Call/CallSW ops unsupported by unified 5-target leaf lowering",
                prog.fn_name()
            ),
        ));
    }

    let spec_id = compute_store_world_spec_id(&prog)?;
    let nssa_source_blake3 = blake3_domain(MULTI_TARGET_SSA_DOMAIN, nssa_src.as_bytes());
    let fn_name = prog.fn_name().to_string();
    let arity = prog.arity();

    // 1. x86_64 (`T1_NATIVE_BYTES`, System V AMD64)
    let x86 = compile_store_world_regalloc(&prog).map_err(|e| {
        MultiTargetNpkgError::new(
            "E_MULTI_TARGET_X86_LOWER_FAILED",
            format!("x86_64 lowering failed: {}: {}", e.code, e.message),
        )
    })?;
    let x86_slice = make_slice(
        MultiTargetSliceKind::X86_64,
        "sysv_amd64",
        &spec_id,
        &fn_name,
        vec!["OoOStepBoundOnly_NoCycleWcet".to_string()],
        x86.text_bytes,
        x86.static_stack_bound_bytes,
        x86.text_len,
        false,
        None,
    )?;

    // 2. aarch64 (`T1_NATIVE_BYTES`, AAPCS64)
    let a64 = lower_nssa_to_aarch64(&prog).map_err(|e| {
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
        vec!["OoOStepBoundOnly_NoCycleWcet".to_string()],
        a64.bytes,
        a64_stack_bytes,
        a64_inst_count,
        a64.lap_roundtrip_verified,
        None,
    )?;

    // 3. riscv64 (`T1_NATIVE_BYTES`, RV64GC LP64)
    let rv64 = compile_store_world_to_riscv64(&prog, RegAllocPolicy::CanonicalLinkedPcc).map_err(
        |e| {
            MultiTargetNpkgError::new(
                "E_MULTI_TARGET_RISCV64_LOWER_FAILED",
                format!("riscv64 lowering failed: {e}"),
            )
        },
    )?;
    let rv64_slice = make_slice(
        MultiTargetSliceKind::Riscv64,
        rv64.lowered.abi_name,
        &spec_id,
        &fn_name,
        vec!["OoOStepBoundOnly_NoCycleWcet".to_string()],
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
    let wasm = lower_store_world_to_wasm(&prog, &wasm_opts).map_err(|e| {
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
        vec!["HostWasmJitOutsideLeanTcb".to_string()],
        wasm.wasm_bytes,
        0,
        wasm_len,
        false,
        None,
    )?;

    // 5. clocked RTL Verilog (`T1_RTL_HARDWARE`, IEEE 1364-2005 synchronous module)
    let (rtl_bytes, rtl_meta) = lower_store_world_to_clocked_rtl(&prog, &spec_id)?;
    let rtl_ops = rtl_meta
        .comb_op_count
        .saturating_add(rtl_meta.branch_count)
        .saturating_add(rtl_meta.memory_op_count);
    let rtl_slice = make_slice(
        MultiTargetSliceKind::RtlVerilog,
        "ieee1364_2005_clocked_valid_ready",
        &spec_id,
        &fn_name,
        vec!["PostSynthesisGateTimingOutsideLeanTcb".to_string()],
        rtl_bytes,
        0,
        rtl_ops,
        false,
        Some(rtl_meta),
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
        if residual_assumptions.is_empty() {
            return Err(MultiTargetNpkgError::new(
                "E_MULTI_TARGET_DISHONEST_TIER",
                format!("target `{target_tag}` must disclose non-empty residual_assumptions"),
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
                if payload_bytes.len() < WASM_MAGIC_HEADER.len()
                    || payload_bytes[..8] != WASM_MAGIC_HEADER
                {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_SLICE_MALFORMED",
                        "wasm32 slice missing canonical \\0asm\\x01\\0\\0\\0 header",
                    ));
                }
                if !residual_assumptions
                    .iter()
                    .any(|r| r == "HostWasmJitOutsideLeanTcb")
                {
                    return Err(MultiTargetNpkgError::new(
                        "E_MULTI_TARGET_DISHONEST_TIER",
                        "wasm32 T2_PORTABLE_BYTECODE slice MUST disclose HostWasmJitOutsideLeanTcb",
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
            MultiTargetNpkgError::new("E_MULTI_TARGET_NFAT_OVERFLOW", "NFAT payload offset overflow")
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

#[cfg(test)]
mod tests {
    use super::*;

    const RISING_TIDE_GATE_NSSA: &str =
        include_str!("../../../kernels/fleet/rising_tide_promotion_gate.nssa");

    const RFC8439_CT_VERIFY_NSSA: &str =
        include_str!("../../../kernels/crypto/rfc8439_ct_verify.nssa");

    #[test]
    fn multi_target_npkg_lowers_all_5_targets_deterministically_under_shared_spec_id() {
        let b1 = lower_nssa_to_multi_target_npkg_v3(RISING_TIDE_GATE_NSSA)
            .expect("lower rising_tide_promotion_gate across all 5 targets");
        let b2 = lower_nssa_to_multi_target_npkg_v3(RISING_TIDE_GATE_NSSA)
            .expect("second lowering must be bit-for-bit deterministic");
        assert_eq!(b1, b2, "multi-target lowering MUST be deterministic");

        assert_eq!(b1.schema, MULTI_TARGET_NPKG_SCHEMA);
        assert_eq!(b1.compiler_trust_role, "untrusted_lowerer");
        assert!(!b1.independent_kernel_verified);
        assert!(!b1.execution_admitted);
        assert_eq!(b1.fn_name, "rising_tide_promotion_gate");
        assert_eq!(b1.arity, 6);
        assert_eq!(b1.slices.len(), 5);

        // Every slice MUST share the exact canonical Layer-1 `spec_id`.
        for slice in &b1.slices {
            assert_eq!(slice.spec_id, b1.spec_id);
            assert_eq!(slice.fn_name, b1.fn_name);
            assert!(!slice.payload_bytes.is_empty());
        }

        // Verify per-target tiers, alignment, WASM magic, and clocked RTL metadata.
        let x86 = &b1.slices[0];
        let a64 = &b1.slices[1];
        let rv64 = &b1.slices[2];
        let wasm = &b1.slices[3];
        let rtl = &b1.slices[4];

        assert_eq!(x86.target, MultiTargetSliceKind::X86_64);
        assert_eq!(x86.verification_tier, VerificationTier::T1NativeBytes);

        assert_eq!(a64.target, MultiTargetSliceKind::Aarch64);
        assert_eq!(a64.verification_tier, VerificationTier::T1NativeBytes);
        assert_eq!(a64.payload_bytes.len() % 4, 0);
        assert!(a64.lap_roundtrip_verified);

        assert_eq!(rv64.target, MultiTargetSliceKind::Riscv64);
        assert_eq!(rv64.verification_tier, VerificationTier::T1NativeBytes);
        assert_eq!(rv64.payload_bytes.len() % 4, 0);
        assert!(rv64.lap_roundtrip_verified);

        assert_eq!(wasm.target, MultiTargetSliceKind::Wasm32);
        assert_eq!(wasm.verification_tier, VerificationTier::T2PortableBytecode);
        assert_eq!(&wasm.payload_bytes[..8], &WASM_MAGIC_HEADER);

        assert_eq!(rtl.target, MultiTargetSliceKind::RtlVerilog);
        assert_eq!(rtl.verification_tier, VerificationTier::T1RtlHardware);
        let meta = rtl.rtl_metadata.as_ref().expect("rtl metadata present");
        assert_eq!(meta.module_name, "noble_rtl_rising_tide_promotion_gate");
        assert_eq!(meta.arg_count, 6);
        assert!(meta.branch_count >= 7);
        assert_eq!(meta.memory_op_count, 0);

        // NFAT v3 binary assembly succeeds and starts with magic `NFAT` + version 3 + count 5.
        let nfat = assemble_nfat_v3_slices(&b1).expect("assemble NFAT v3");
        assert_eq!(&nfat[0..4], MULTI_TARGET_NFAT_MAGIC);
        assert_eq!(u16::from_le_bytes([nfat[4], nfat[5]]), 3);
        assert_eq!(u16::from_le_bytes([nfat[6], nfat[7]]), 5);
    }

    #[test]
    fn multi_target_npkg_handles_memory_buffer_crypto_kernel_across_all_5_targets() {
        let bundle = lower_nssa_to_multi_target_npkg_v3(RFC8439_CT_VERIFY_NSSA)
            .expect("lower rfc8439_ct_verify.nssa across all 5 targets");
        assert_eq!(bundle.fn_name, "rfc8439_ct_verify_exec");
        assert_eq!(bundle.slices.len(), 5);
        let rtl_meta = bundle.slices[4]
            .rtl_metadata
            .as_ref()
            .expect("rtl metadata");
        assert!(rtl_meta.memory_op_count >= 6);
        verify_multi_target_bundle(&bundle).expect("valid crypto multi-target bundle");
    }

    #[test]
    fn multi_target_npkg_rejects_tampered_slices_spec_id_and_dishonest_tiers_fail_closed() {
        let base = lower_nssa_to_multi_target_npkg_v3(RISING_TIDE_GATE_NSSA)
            .expect("lower baseline bundle");

        // 1. 1-bit tamper on every target slice MUST fail closed with digest mismatch.
        for idx in 0..base.slices.len() {
            let mut tampered = base.clone();
            tampered.slices[idx].payload_bytes[0] ^= 0x01;
            let err = verify_multi_target_bundle(&tampered)
                .expect_err("1-bit payload tamper MUST fail closed");
            assert!(
                err.code == "E_MULTI_TARGET_SLICE_DIGEST_MISMATCH"
                    || err.code == "E_MULTI_TARGET_SLICE_MALFORMED",
                "unexpected error code for slice {idx}: {err}"
            );
        }

        // 2. Cross-target spec_id mismatch MUST fail closed.
        let mut bad_spec = base.clone();
        bad_spec.slices[1].spec_id = "00".repeat(32);
        let err = verify_multi_target_bundle(&bad_spec)
            .expect_err("cross-target spec_id mismatch MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_SPEC_ID_MISMATCH");

        // 3. Tampered bundle_blake3 MUST fail closed.
        let mut bad_bundle_b3 = base.clone();
        bad_bundle_b3.bundle_blake3 = "ff".repeat(32);
        let err = verify_multi_target_bundle(&bad_bundle_b3)
            .expect_err("tampered bundle_blake3 MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_BUNDLE_DIGEST_MISMATCH");

        // 4. Dishonest verification tier (wasm32 claiming T1NativeBytes) MUST fail closed.
        let mut bad_tier = base.clone();
        bad_tier.slices[3].verification_tier = VerificationTier::T1NativeBytes;
        let err = verify_multi_target_bundle(&bad_tier)
            .expect_err("dishonest wasm32 tier MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_DISHONEST_TIER");

        // 5. Dishonest trust role (untrusted noble-lower claiming elevated trust) MUST fail closed.
        let mut bad_trust = base.clone();
        bad_trust.compiler_trust_role = "verified_kernel".to_string();
        let err = verify_multi_target_bundle(&bad_trust)
            .expect_err("dishonest compiler_trust_role MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_DISHONEST_TRUST_ROLE");
        let mut bad_exec = base.clone();
        bad_exec.execution_admitted = true;
        let err = verify_multi_target_bundle(&bad_exec)
            .expect_err("dishonest execution_admitted MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_DISHONEST_TRUST_ROLE");

        // 6. Misaligned AArch64 slice MUST fail closed.
        let mut bad_align = base;
        bad_align.slices[1].payload_bytes.push(0x00);
        bad_align.slices[1].payload_len = bad_align.slices[1].payload_bytes.len();
        let err = verify_multi_target_bundle(&bad_align)
            .expect_err("misaligned AArch64 slice MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_SLICE_MALFORMED");
    }

    #[test]
    fn multi_target_npkg_rejects_unsupported_ops_and_malformed_nssa_fail_closed() {
        // 1. Malformed syntax fails closed.
        let err = lower_nssa_to_multi_target_npkg_v3("not valid nssa {{{")
            .expect_err("malformed .nssa MUST fail closed");
        assert_eq!(err.code, "E_MULTI_TARGET_PARSE_FAILED");

        // 2. Volatile MMIO op is rejected fail-closed by RTL synthesis (and/or leaf backends).
        let mmio_nssa = r#"
@pre writable_const 0 64
fn mmio_probe(mmio.u8 %regs, %off: i64) -> i64 {
  %v = load.mmio.u64 %regs, %off
  ret %v
}
"#;
        let err = lower_nssa_to_multi_target_npkg_v3(mmio_nssa)
            .expect_err("MMIO volatile op MUST fail closed");
        assert!(
            err.code == "E_MULTI_TARGET_UNSUPPORTED_OP"
                || err.code == "E_MULTI_TARGET_PARSE_FAILED"
                || err.code == "E_MULTI_TARGET_WASM32_LOWER_FAILED"
                || err.code == "E_MULTI_TARGET_AARCH64_LOWER_FAILED"
                || err.code == "E_MULTI_TARGET_RISCV64_LOWER_FAILED",
            "expected fail-closed error for MMIO op, got {err}"
        );
    }
}
