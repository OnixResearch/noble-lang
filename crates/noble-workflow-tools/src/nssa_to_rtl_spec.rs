#![forbid(unsafe_code)]
//! Direct `.nssa -> Combinational Golden Verilog` Bridge & Live Yosys `equiv_induct` Verifier.
//!
//! Parses canonical Noble SSA (`.nssa`) arithmetic/ARX/butterfly specifications via
//! `noble_ssa::parse_pcc_mem_ssa_function`, records canonical `ssa_blake3` via
//! `noble_ssa::hash_pcc_ssa_source`, deterministically compiles the parsed `.nssa` AST
//! into combinational golden IEEE 1364-2005 Verilog (plus an `L`-cycle delay wrapper),
//! and verifies bit-exact sequential equivalence against pipelined hardware RTL via
//! live Yosys `equiv_induct` (`0` unproven cells).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero hardcoded store paths.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use noble_ssa::{
    hash_pcc_ssa_source, parse_pcc_mem_ssa_function, PccMemBinOp, PccMemFunction, PccMemOperand,
    PccMemParamKind, PccMemStmt,
};
use serde::Serialize;

use crate::rtl_lap::{rtl_domain_blake3, run_yosys_equiv_pair, YosysEquivReceipt};

/// Canonical `.nssa` specification of RFC 8439 §2.1 ChaCha20 Quarter-Round.
/// Uses the canonical 4-arg `NobleMemSem` subset (`buf %in` slots 0..3 -> `buf %out` slots 0..3).
pub const CHACHA20_QR_NSSA_SPEC: &str = r#"
fn chacha20_qr_step(buf %in, buf %out) -> i64 {
  %raw_a = buf.load %in, 0
  %raw_b = buf.load %in, 1
  %raw_c = buf.load %in, 2
  %raw_d = buf.load %in, 3
  %a0 = i64.and %raw_a, 4294967295
  %b0 = i64.and %raw_b, 4294967295
  %c0 = i64.and %raw_c, 4294967295
  %d0 = i64.and %raw_d, 4294967295

  // Stage 1: a += b; d ^= a; d <<<= 16
  %a1_raw = i64.add %a0, %b0
  %a1 = i64.and %a1_raw, 4294967295
  %d1x = i64.xor %d0, %a1
  %d1_l = i64.shl %d1x, 16
  %d1_r = i64.shr %d1x, 16
  %d1_or = i64.or %d1_l, %d1_r
  %d1 = i64.and %d1_or, 4294967295

  // Stage 2: c += d; b ^= c; b <<<= 12
  %c1_raw = i64.add %c0, %d1
  %c1 = i64.and %c1_raw, 4294967295
  %b1x = i64.xor %b0, %c1
  %b1_l = i64.shl %b1x, 12
  %b1_r = i64.shr %b1x, 20
  %b1_or = i64.or %b1_l, %b1_r
  %b1 = i64.and %b1_or, 4294967295

  // Stage 3: a += b; d ^= a; d <<<= 8
  %a2_raw = i64.add %a1, %b1
  %a2 = i64.and %a2_raw, 4294967295
  %d2x = i64.xor %d1, %a2
  %d2_l = i64.shl %d2x, 8
  %d2_r = i64.shr %d2x, 24
  %d2_or = i64.or %d2_l, %d2_r
  %d2 = i64.and %d2_or, 4294967295

  // Stage 4: c += d; b ^= c; b <<<= 7
  %c2_raw = i64.add %c1, %d2
  %c2 = i64.and %c2_raw, 4294967295
  %b2x = i64.xor %b1, %c2
  %b2_l = i64.shl %b2x, 7
  %b2_r = i64.shr %b2x, 25
  %b2_or = i64.or %b2_l, %b2_r
  %b2 = i64.and %b2_or, 4294967295

  buf.store %out, 0, %a2
  buf.store %out, 1, %b2
  buf.store %out, 2, %c2
  buf.store %out, 3, %d2
  ret %a2
}
"#;

/// Canonical `.nssa` specification of NIST FIPS 203 ML-KEM-1024 Montgomery NTT Butterfly (q = 3329).
pub const MLKEM_NTT_BF_NSSA_SPEC: &str = r#"
fn mlkem_ntt_bf_step(buf %out, %in_u: i64, %in_v: i64, %in_zeta: i64) -> i64 {
  %u = i64.and %in_u, 4095
  %v = i64.and %in_v, 4095
  %z = i64.and %in_zeta, 4095

  // Montgomery reduction (q = 3329, R = 2^16, q_inv_neg = 3327)
  %prod = i64.mul %v, %z
  %p_lo = i64.and %prod, 65535
  %m_raw = i64.mul %p_lo, 3327
  %m = i64.and %m_raw, 65535
  %mq = i64.mul %m, 3329
  %sum = i64.add %prod, %mq
  %traw_raw = i64.shr %sum, 16
  %traw = i64.and %traw_raw, 8191

  %t_ge = i64.ge %traw, 3329
  %t = if %t_ge {
    %t_sub = i64.sub %traw, 3329
    %t_m = i64.and %t_sub, 4095
    yield %t_m
  } else {
    %t_k = i64.and %traw, 4095
    yield %t_k
  }

  // Cooley-Tukey butterfly add/sub mod 3329
  %add_raw = i64.add %u, %t
  %add_ge = i64.ge %add_raw, 3329
  %out_u = if %add_ge {
    %add_sub = i64.sub %add_raw, 3329
    %add_m = i64.and %add_sub, 4095
    yield %add_m
  } else {
    %add_k = i64.and %add_raw, 4095
    yield %add_k
  }

  %sub_ge = i64.ge %u, %t
  %out_v = if %sub_ge {
    %sub_d = i64.sub %u, %t
    %sub_m = i64.and %sub_d, 4095
    yield %sub_m
  } else {
    %u_pq = i64.add %u, 3329
    %sub_w = i64.sub %u_pq, %t
    %sub_wm = i64.and %sub_w, 4095
    yield %sub_wm
  }

  buf.store %out, 0, %out_u
  buf.store %out, 1, %out_v
  ret %out_u
}
"#;

/// Canonical `.nssa` specification of BLAKE3 §2.2 G-Function (naive 3-input add vs CSA RTL).
/// Uses the canonical 4-arg `NobleMemSem` subset (`buf %in` slots 0..5 -> `buf %out` slots 0..3).
pub const BLAKE3_G_NSSA_SPEC: &str = r#"
fn blake3_g_step(buf %in, buf %out) -> i64 {
  %raw_a = buf.load %in, 0
  %raw_b = buf.load %in, 1
  %raw_c = buf.load %in, 2
  %raw_d = buf.load %in, 3
  %raw_mx = buf.load %in, 4
  %raw_my = buf.load %in, 5
  %a0 = i64.and %raw_a, 4294967295
  %b0 = i64.and %raw_b, 4294967295
  %c0 = i64.and %raw_c, 4294967295
  %d0 = i64.and %raw_d, 4294967295
  %mx = i64.and %raw_mx, 4294967295
  %my = i64.and %raw_my, 4294967295

  // Stage 1: a = a + b + mx; d = rotr32(d ^ a, 16)
  %a1_p = i64.add %a0, %b0
  %a1_raw = i64.add %a1_p, %mx
  %a1 = i64.and %a1_raw, 4294967295
  %d1x = i64.xor %d0, %a1
  %d1_r = i64.shr %d1x, 16
  %d1_l = i64.shl %d1x, 16
  %d1_or = i64.or %d1_r, %d1_l
  %d1 = i64.and %d1_or, 4294967295

  // Stage 2: c = c + d; b = rotr32(b ^ c, 12)
  %c1_raw = i64.add %c0, %d1
  %c1 = i64.and %c1_raw, 4294967295
  %b1x = i64.xor %b0, %c1
  %b1_r = i64.shr %b1x, 12
  %b1_l = i64.shl %b1x, 20
  %b1_or = i64.or %b1_r, %b1_l
  %b1 = i64.and %b1_or, 4294967295

  // Stage 3: a = a + b + my; d = rotr32(d ^ a, 8)
  %a2_p = i64.add %a1, %b1
  %a2_raw = i64.add %a2_p, %my
  %a2 = i64.and %a2_raw, 4294967295
  %d2x = i64.xor %d1, %a2
  %d2_r = i64.shr %d2x, 8
  %d2_l = i64.shl %d2x, 24
  %d2_or = i64.or %d2_r, %d2_l
  %d2 = i64.and %d2_or, 4294967295

  // Stage 4: c = c + d; b = rotr32(b ^ c, 7)
  %c2_raw = i64.add %c1, %d2
  %c2 = i64.and %c2_raw, 4294967295
  %b2x = i64.xor %b1, %c2
  %b2_r = i64.shr %b2x, 7
  %b2_l = i64.shl %b2x, 25
  %b2_or = i64.or %b2_r, %b2_l
  %b2 = i64.and %b2_or, 4294967295

  buf.store %out, 0, %a2
  buf.store %out, 1, %b2
  buf.store %out, 2, %c2
  buf.store %out, 3, %d2
  ret %a2
}
"#;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NssaPortSpec {
    pub name: String,
    pub width: u16,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NssaRtlBinding {
    pub kernel: String,
    pub fn_name: String,
    pub comb_gold_module: String,
    pub seq_gold_module: String,
    pub target_rtl_module: String,
    pub pipeline_latency: u32,
    /// Optional registered multiplier pipeline latency (0 for pure ARX; 2 for ECP5 2-cycle registered DSPs).
    pub mul_stage_latency: u32,
    pub input_ports: Vec<NssaPortSpec>,
    pub output_ports: Vec<NssaPortSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompiledNssaGoldenRtl {
    pub kernel: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub comb_gold_module: String,
    pub seq_gold_module: String,
    pub comb_verilog_blake3: String,
    pub seq_verilog_blake3: String,
    pub ssa_stmt_count: usize,
    pub comb_verilog: String,
    pub seq_verilog: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct NssaToRtlEquivEntry {
    pub kernel: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub comb_gold_module: String,
    pub seq_gold_module: String,
    pub target_rtl_module: String,
    pub pipeline_latency: u32,
    pub ssa_stmt_count: usize,
    pub equiv_receipt: YosysEquivReceipt,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct NssaFaultInjectionControl {
    pub kernel: String,
    pub mutated_rtl_module: String,
    pub expected_error_code: String,
    pub observed_failed_closed: bool,
    pub observed_error_prefix: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct NssaToRtlEquivSuiteReceipt {
    pub schema: String,
    pub status: String,
    pub all_equiv_verified: bool,
    pub fault_injection_failed_closed: bool,
    pub total_proven_equiv_cells: u64,
    pub total_unproven_equiv_cells: u64,
    pub entries: Vec<NssaToRtlEquivEntry>,
    pub fault_injection_control: NssaFaultInjectionControl,
}

pub fn default_v3_bindings() -> Vec<(NssaRtlBinding, &'static str)> {
    vec![
        (
            NssaRtlBinding {
                kernel: "chacha20_qr_nssa_to_rtl".to_string(),
                fn_name: "chacha20_qr_step".to_string(),
                comb_gold_module: "nssa_gold_chacha20_qr_comb".to_string(),
                seq_gold_module: "nssa_gold_chacha20_qr_seq".to_string(),
                target_rtl_module: "noble_chacha20_qr_lane".to_string(),
                pipeline_latency: 4,
                mul_stage_latency: 0,
                input_ports: vec![
                    NssaPortSpec { name: "in_a".to_string(), width: 32 },
                    NssaPortSpec { name: "in_b".to_string(), width: 32 },
                    NssaPortSpec { name: "in_c".to_string(), width: 32 },
                    NssaPortSpec { name: "in_d".to_string(), width: 32 },
                ],
                output_ports: vec![
                    NssaPortSpec { name: "out_a".to_string(), width: 32 },
                    NssaPortSpec { name: "out_b".to_string(), width: 32 },
                    NssaPortSpec { name: "out_c".to_string(), width: 32 },
                    NssaPortSpec { name: "out_d".to_string(), width: 32 },
                ],
            },
            CHACHA20_QR_NSSA_SPEC,
        ),
        (
            NssaRtlBinding {
                kernel: "mlkem_ntt_bf_v3_nssa_to_rtl".to_string(),
                fn_name: "mlkem_ntt_bf_step".to_string(),
                comb_gold_module: "nssa_gold_mlkem_ntt_bf_comb".to_string(),
                seq_gold_module: "nssa_gold_mlkem_ntt_bf_seq".to_string(),
                target_rtl_module: "noble_mlkem_ntt_bf_dsp_v3".to_string(),
                pipeline_latency: 9,
                mul_stage_latency: 2,
                input_ports: vec![
                    NssaPortSpec { name: "in_u".to_string(), width: 12 },
                    NssaPortSpec { name: "in_v".to_string(), width: 12 },
                    NssaPortSpec { name: "in_zeta".to_string(), width: 12 },
                ],
                output_ports: vec![
                    NssaPortSpec { name: "out_u".to_string(), width: 12 },
                    NssaPortSpec { name: "out_v".to_string(), width: 12 },
                ],
            },
            MLKEM_NTT_BF_NSSA_SPEC,
        ),
        (
            NssaRtlBinding {
                kernel: "blake3_g_nssa_to_rtl".to_string(),
                fn_name: "blake3_g_step".to_string(),
                comb_gold_module: "nssa_gold_blake3_g_comb".to_string(),
                seq_gold_module: "nssa_gold_blake3_g_seq".to_string(),
                target_rtl_module: "noble_blake3_g_lane".to_string(),
                pipeline_latency: 4,
                mul_stage_latency: 0,
                input_ports: vec![
                    NssaPortSpec { name: "in_a".to_string(), width: 32 },
                    NssaPortSpec { name: "in_b".to_string(), width: 32 },
                    NssaPortSpec { name: "in_c".to_string(), width: 32 },
                    NssaPortSpec { name: "in_d".to_string(), width: 32 },
                    NssaPortSpec { name: "in_mx".to_string(), width: 32 },
                    NssaPortSpec { name: "in_my".to_string(), width: 32 },
                ],
                output_ports: vec![
                    NssaPortSpec { name: "out_a".to_string(), width: 32 },
                    NssaPortSpec { name: "out_b".to_string(), width: 32 },
                    NssaPortSpec { name: "out_c".to_string(), width: 32 },
                    NssaPortSpec { name: "out_d".to_string(), width: 32 },
                ],
            },
            BLAKE3_G_NSSA_SPEC,
        ),
    ]
}

fn validate_port_ident(name: &str) -> Result<(), String> {
    let b = name.as_bytes();
    if b.is_empty() || !(b[0].is_ascii_alphabetic() || b[0] == b'_') {
        return Err(format!("E_NSSA_RTL_IDENT: invalid identifier '{name}'"));
    }
    if !b.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_') {
        return Err(format!("E_NSSA_RTL_IDENT: invalid characters in '{name}'"));
    }
    Ok(())
}

fn format_operand(op: &PccMemOperand, var_wires: &BTreeMap<usize, String>) -> Result<String, String> {
    match op {
        PccMemOperand::Var(id) => var_wires.get(id).cloned().ok_or_else(|| {
            format!("E_NSSA_RTL_UNDEF_VAR: SSA var id {id} referenced before definition")
        }),
        PccMemOperand::Imm(v) => Ok(format!("64'h{:016x}", *v as u64)),
    }
}

fn emit_bin_expr(op: PccMemBinOp, lhs: &str, rhs: &str) -> String {
    match op {
        PccMemBinOp::Add => format!("({lhs} + {rhs})"),
        PccMemBinOp::Sub => format!("({lhs} - {rhs})"),
        PccMemBinOp::Mul => format!("({lhs} * {rhs})"),
        PccMemBinOp::Xor => format!("({lhs} ^ {rhs})"),
        PccMemBinOp::And => format!("({lhs} & {rhs})"),
        PccMemBinOp::Or => format!("({lhs} | {rhs})"),
        PccMemBinOp::Shl => format!("({lhs} << ({rhs} & 64'h000000000000003f))"),
        PccMemBinOp::Shr => format!("({lhs} >> ({rhs} & 64'h000000000000003f))"),
        PccMemBinOp::Lt => format!("(({lhs} < {rhs}) ? 64'd1 : 64'd0)"),
        PccMemBinOp::Eq => format!("(({lhs} == {rhs}) ? 64'd1 : 64'd0)"),
        PccMemBinOp::Ne => format!("(({lhs} != {rhs}) ? 64'd1 : 64'd0)"),
        PccMemBinOp::Le => format!("(({lhs} <= {rhs}) ? 64'd1 : 64'd0)"),
        PccMemBinOp::Gt => format!("(({lhs} > {rhs}) ? 64'd1 : 64'd0)"),
        PccMemBinOp::Ge => format!("(({lhs} >= {rhs}) ? 64'd1 : 64'd0)"),
    }
}

fn emit_stmts_recursive(
    stmts: &[PccMemStmt],
    in_buf_id: Option<usize>,
    in_slot_wires: &BTreeMap<usize, String>,
    out_buf_id: Option<usize>,
    prefix: &str,
    var_wires: &mut BTreeMap<usize, String>,
    out_slots: &mut BTreeMap<usize, String>,
    lines: &mut Vec<String>,
    stmt_counter: &mut usize,
) -> Result<(), String> {
    for stmt in stmts {
        *stmt_counter += 1;
        match stmt {
            PccMemStmt::Bin { dst, op, lhs, rhs } => {
                let l = format_operand(lhs, var_wires)?;
                let r = format_operand(rhs, var_wires)?;
                let wire_name = format!("{prefix}v_{dst}");
                let expr = emit_bin_expr(*op, &l, &r);
                lines.push(format!("    wire [63:0] {wire_name} = {expr};"));
                var_wires.insert(*dst, wire_name);
            }
            PccMemStmt::Neg { dst, arg } => {
                let a = format_operand(arg, var_wires)?;
                let wire_name = format!("{prefix}v_{dst}");
                lines.push(format!("    wire [63:0] {wire_name} = (64'd0 - {a});"));
                var_wires.insert(*dst, wire_name);
            }
            PccMemStmt::BufLoad { dst, base, idx } => {
                let Some(expected_in_buf) = in_buf_id else {
                    return Err(
                        "E_NSSA_RTL_UNSUPPORTED: buf.load requires a read-only input buf parameter"
                            .to_string(),
                    );
                };
                match base {
                    PccMemOperand::Var(bid) if *bid == expected_in_buf => {}
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.load targets non-input buffer".to_string(),
                        );
                    }
                }
                let slot = match idx {
                    PccMemOperand::Imm(i) if *i >= 0 => *i as usize,
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.load index must be non-negative constant"
                                .to_string(),
                        );
                    }
                };
                let port_wire = in_slot_wires.get(&slot).ok_or_else(|| {
                    format!("E_NSSA_RTL_INPUT_SLOT: buf.load slot {slot} exceeds declared inputs")
                })?;
                var_wires.insert(*dst, port_wire.clone());
            }
            PccMemStmt::Ite {
                dst,
                cond,
                then_stmts,
                then_yield,
                else_stmts,
                else_yield,
            } => {
                let cond_s = format_operand(cond, var_wires)?;
                let mut then_vars = var_wires.clone();
                let mut then_slots = BTreeMap::new();
                emit_stmts_recursive(
                    then_stmts,
                    in_buf_id,
                    in_slot_wires,
                    None,
                    &format!("{prefix}ite{dst}_t_"),
                    &mut then_vars,
                    &mut then_slots,
                    lines,
                    stmt_counter,
                )?;
                let then_y = format_operand(then_yield, &then_vars)?;

                let mut else_vars = var_wires.clone();
                let mut else_slots = BTreeMap::new();
                emit_stmts_recursive(
                    else_stmts,
                    in_buf_id,
                    in_slot_wires,
                    None,
                    &format!("{prefix}ite{dst}_e_"),
                    &mut else_vars,
                    &mut else_slots,
                    lines,
                    stmt_counter,
                )?;
                let else_y = format_operand(else_yield, &else_vars)?;

                let wire_name = format!("{prefix}v_{dst}");
                lines.push(format!(
                    "    wire [63:0] {wire_name} = ({cond_s} != 64'd0) ? {then_y} : {else_y};"
                ));
                var_wires.insert(*dst, wire_name);
            }
            PccMemStmt::BufStore { base, idx, val } => {
                let Some(expected_buf_id) = out_buf_id else {
                    return Err(
                        "E_NSSA_RTL_UNSUPPORTED: buf.store inside conditional branch not allowed"
                            .to_string(),
                    );
                };
                match base {
                    PccMemOperand::Var(bid) if *bid == expected_buf_id => {}
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.store targets non-output buffer"
                                .to_string(),
                        );
                    }
                }
                let slot = match idx {
                    PccMemOperand::Imm(i) if *i >= 0 => *i as usize,
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.store index must be non-negative constant"
                                .to_string(),
                        );
                    }
                };
                if out_slots.contains_key(&slot) {
                    return Err(format!(
                        "E_NSSA_RTL_DUPLICATE_SLOT: duplicate buf.store to output slot {slot}"
                    ));
                }
                let val_s = format_operand(val, var_wires)?;
                out_slots.insert(slot, val_s);
            }
            PccMemStmt::ForLoop { .. }
            | PccMemStmt::BufLoadU8 { .. }
            | PccMemStmt::BufStoreU8 { .. }
            | PccMemStmt::SliceLoad { .. }
            | PccMemStmt::SliceStore { .. }
            | PccMemStmt::SliceLoadU8 { .. }
            | PccMemStmt::SliceStoreU8 { .. } => {
                return Err(format!(
                    "E_NSSA_RTL_UNSUPPORTED: unsupported non-combinational statement in pure RTL spec: {stmt:?}"
                ));
            }
        }
    }
    Ok(())
}

fn compile_parsed_nssa_to_comb_verilog(
    parsed: &PccMemFunction,
    binding: &NssaRtlBinding,
    ssa_blake3: &str,
) -> Result<(String, usize), String> {
    if parsed.has_loop {
        return Err(
            "E_NSSA_RTL_UNSUPPORTED: loops are forbidden in combinational golden RTL specs"
                .to_string(),
        );
    }
    validate_port_ident(&binding.comb_gold_module)?;
    validate_port_ident(&binding.seq_gold_module)?;

    let mut in_buf_id: Option<usize> = None;
    let mut out_buf_id: Option<usize> = None;
    let mut scalar_params = Vec::new();
    for p in &parsed.params {
        match p.kind {
            PccMemParamKind::BufWord64 => {
                if p.written && !p.read {
                    if out_buf_id.is_some() {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: at most one output buf parameter allowed"
                                .to_string(),
                        );
                    }
                    out_buf_id = Some(p.id);
                } else if p.read && !p.written {
                    if in_buf_id.is_some() {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: at most one input buf parameter allowed"
                                .to_string(),
                        );
                    }
                    in_buf_id = Some(p.id);
                } else {
                    return Err(
                        "E_NSSA_RTL_UNSUPPORTED: buffer parameter must be strictly read-only input or write-only output"
                            .to_string(),
                    );
                }
            }
            PccMemParamKind::I64 => {
                scalar_params.push(p);
            }
            PccMemParamKind::BufU8 => {
                return Err(
                    "E_NSSA_RTL_UNSUPPORTED: buf.u8 parameter unsupported in combinational RTL spec"
                        .to_string(),
                );
            }
        }
    }

    let mut var_wires: BTreeMap<usize, String> = BTreeMap::new();
    let mut in_slot_wires: BTreeMap<usize, String> = BTreeMap::new();
    let mut lines: Vec<String> = Vec::new();

    if in_buf_id.is_some() {
        if !scalar_params.is_empty() {
            return Err(
                "E_NSSA_RTL_ARITY: cannot mix buf input slots and scalar params in one spec"
                    .to_string(),
            );
        }
        for (slot_idx, port) in binding.input_ports.iter().enumerate() {
            validate_port_ident(&port.name)?;
            if port.width == 0 || port.width > 64 {
                return Err(format!(
                    "E_NSSA_RTL_WIDTH: port '{}' width {} must be in 1..=64",
                    port.name, port.width
                ));
            }
            let wire_name = format!("in_slot_{slot_idx}");
            if port.width == 64 {
                lines.push(format!("    wire [63:0] {wire_name} = {};", port.name));
            } else {
                let pad = 64 - port.width;
                lines.push(format!(
                    "    wire [63:0] {wire_name} = {{{pad}'d0, {}}};",
                    port.name
                ));
            }
            in_slot_wires.insert(slot_idx, wire_name);
        }
    } else {
        if scalar_params.len() != binding.input_ports.len() {
            return Err(format!(
                "E_NSSA_RTL_ARITY: .nssa has {} scalar params, binding expects {}",
                scalar_params.len(),
                binding.input_ports.len()
            ));
        }
        for (param, port) in scalar_params.iter().zip(binding.input_ports.iter()) {
            validate_port_ident(&port.name)?;
            if port.width == 0 || port.width > 64 {
                return Err(format!(
                    "E_NSSA_RTL_WIDTH: port '{}' width {} must be in 1..=64",
                    port.name, port.width
                ));
            }
            let wire_name = format!("p_{}", param.id);
            if port.width == 64 {
                lines.push(format!("    wire [63:0] {wire_name} = {};", port.name));
            } else {
                let pad = 64 - port.width;
                lines.push(format!(
                    "    wire [63:0] {wire_name} = {{{pad}'d0, {}}};",
                    port.name
                ));
            }
            var_wires.insert(param.id, wire_name);
        }
    }

    let mut out_slots: BTreeMap<usize, String> = BTreeMap::new();
    let mut stmt_count = 0usize;
    emit_stmts_recursive(
        &parsed.stmts,
        in_buf_id,
        &in_slot_wires,
        out_buf_id,
        "",
        &mut var_wires,
        &mut out_slots,
        &mut lines,
        &mut stmt_count,
    )?;

    if binding.output_ports.len() == 1 && out_buf_id.is_none() {
        let ret_s = format_operand(&parsed.ret, &var_wires)?;
        out_slots.insert(0, ret_s);
    }

    if out_slots.len() != binding.output_ports.len() {
        return Err(format!(
            "E_NSSA_RTL_OUTPUTS: .nssa wrote {} output slots, binding expects {}",
            out_slots.len(),
            binding.output_ports.len()
        ));
    }

    let mut port_decls = Vec::new();
    for p in &binding.input_ports {
        if p.width == 1 {
            port_decls.push(format!("    input  wire        {}", p.name));
        } else {
            port_decls.push(format!(
                "    input  wire [{}:0] {}",
                p.width - 1,
                p.name
            ));
        }
    }
    for p in &binding.output_ports {
        validate_port_ident(&p.name)?;
        if p.width == 0 || p.width > 64 {
            return Err(format!(
                "E_NSSA_RTL_WIDTH: output '{}' width {} out of range",
                p.name, p.width
            ));
        }
        if p.width == 1 {
            port_decls.push(format!("    output wire        {}", p.name));
        } else {
            port_decls.push(format!(
                "    output wire [{}:0] {}",
                p.width - 1,
                p.name
            ));
        }
    }

    let mut out = String::new();
    out.push_str(&format!(
        "// Auto-compiled directly from canonical Noble SSA (.nssa) AST\n\
         // fn_name: {}\n\
         // ssa_blake3: {}\n",
        parsed.name, ssa_blake3
    ));
    out.push_str(&format!("module {} (\n", binding.comb_gold_module));
    out.push_str(&port_decls.join(",\n"));
    out.push_str("\n);\n");
    for line in &lines {
        out.push_str(line);
        out.push('\n');
    }
    for (slot_idx, out_port) in binding.output_ports.iter().enumerate() {
        let src_expr = out_slots.get(&slot_idx).ok_or_else(|| {
            format!(
                "E_NSSA_RTL_OUTPUTS: missing buf.store for output slot {slot_idx} ('{}')",
                out_port.name
            )
        })?;
        if out_port.width == 64 {
            out.push_str(&format!("    assign {} = {src_expr};\n", out_port.name));
        } else {
            out.push_str(&format!(
                "    assign {} = {src_expr}[{}:0];\n",
                out_port.name,
                out_port.width - 1
            ));
        }
    }
    out.push_str("endmodule\n");
    Ok((out, stmt_count))
}

fn emit_seq_golden_wrapper(binding: &NssaRtlBinding, comb_verilog: &str) -> Result<String, String> {
    if binding.pipeline_latency == 0 {
        return Err("E_NSSA_RTL_LATENCY: pipeline_latency must be >= 1".to_string());
    }
    let l = binding.pipeline_latency;
    let mut out = String::new();
    out.push_str(comb_verilog);
    out.push('\n');
    out.push_str(&format!(
        "// Sequential L={l} reference wrapper around .nssa-compiled combinational spec\n"
    ));
    out.push_str(&format!("module {} (\n", binding.seq_gold_module));
    let mut ports = vec![
        "    input  wire        clk".to_string(),
        "    input  wire        rst_n".to_string(),
        "    input  wire        in_valid".to_string(),
        "    input  wire        in_last".to_string(),
    ];
    for p in &binding.input_ports {
        ports.push(format!(
            "    input  wire [{}:0] {}",
            p.width - 1,
            p.name
        ));
    }
    ports.push("    output reg         out_valid".to_string());
    ports.push("    output reg         out_last".to_string());
    for p in &binding.output_ports {
        ports.push(format!(
            "    output reg  [{}:0] {}",
            p.width - 1,
            p.name
        ));
    }
    out.push_str(&ports.join(",\n"));
    out.push_str("\n);\n");

    for p in &binding.output_ports {
        out.push_str(&format!("    wire [{}:0] comb_{};\n", p.width - 1, p.name));
    }
    out.push_str(&format!("    {} u_comb (\n", binding.comb_gold_module));
    let mut conns = Vec::new();
    for p in &binding.input_ports {
        conns.push(format!("        .{} ({})", p.name, p.name));
    }
    for p in &binding.output_ports {
        conns.push(format!("        .{} (comb_{})", p.name, p.name));
    }
    out.push_str(&conns.join(",\n"));
    out.push_str("\n    );\n\n");

    // Control delay shift register (matching RTL async active-low reset)
    for stage in 1..l {
        out.push_str(&format!("    reg v_s{stage}, l_s{stage};\n"));
    }
    out.push_str("    always @(posedge clk or negedge rst_n) begin\n");
    out.push_str("        if (!rst_n) begin\n");
    for stage in 1..l {
        out.push_str(&format!(
            "            v_s{stage} <= 1'b0; l_s{stage} <= 1'b0;\n"
        ));
    }
    out.push_str("            out_valid <= 1'b0; out_last <= 1'b0;\n");
    out.push_str("        end else begin\n");
    if l == 1 {
        out.push_str("            out_valid <= in_valid;\n");
        out.push_str("            out_last  <= in_valid && in_last;\n");
    } else {
        out.push_str("            v_s1 <= in_valid;\n");
        out.push_str("            l_s1 <= in_valid && in_last;\n");
        for stage in 2..l {
            let prev = stage - 1;
            out.push_str(&format!("            v_s{stage} <= v_s{prev};\n"));
            out.push_str(&format!(
                "            l_s{stage} <= v_s{prev} && l_s{prev};\n"
            ));
        }
        let last_s = l - 1;
        out.push_str(&format!("            out_valid <= v_s{last_s};\n"));
        out.push_str(&format!(
            "            out_last  <= v_s{last_s} && l_s{last_s};\n"
        ));
    }
    out.push_str("        end\n");
    out.push_str("    end\n\n");

    // Data delay shift register (unresetted, matching pipelined spatial RTL)
    for stage in 1..l {
        for p in &binding.output_ports {
            out.push_str(&format!(
                "    reg [{}:0] d_s{stage}_{};\n",
                p.width - 1,
                p.name
            ));
        }
    }
    out.push_str("    always @(posedge clk) begin\n");
    if l == 1 {
        for p in &binding.output_ports {
            out.push_str(&format!("        {} <= comb_{};\n", p.name, p.name));
        }
    } else {
        for p in &binding.output_ports {
            out.push_str(&format!("        d_s1_{} <= comb_{};\n", p.name, p.name));
        }
        for stage in 2..l {
            let prev = stage - 1;
            for p in &binding.output_ports {
                out.push_str(&format!(
                    "        d_s{stage}_{} <= d_s{prev}_{};\n",
                    p.name, p.name
                ));
            }
        }
        let last_s = l - 1;
        for p in &binding.output_ports {
            out.push_str(&format!(
                "        {} <= d_s{last_s}_{};\n",
                p.name, p.name
            ));
        }
    }
    out.push_str("    end\n");
    out.push_str("endmodule\n");
    Ok(out)
}

fn delay_expr_to_cycle(
    base_expr: &str,
    from_cyc: u32,
    to_cyc: u32,
    tag: &str,
    delay_cache: &mut BTreeMap<(String, u32), String>,
    reg_decls: &mut Vec<String>,
    reg_updates: &mut Vec<String>,
) -> Result<String, String> {
    if to_cyc < from_cyc {
        return Err(format!(
            "E_NSSA_RTL_SCHEDULE: cannot delay '{base_expr}' backwards from cycle {from_cyc} to {to_cyc}"
        ));
    }
    if to_cyc == from_cyc {
        return Ok(base_expr.to_string());
    }
    let mut cur = base_expr.to_string();
    for c in (from_cyc + 1)..=to_cyc {
        let key = (base_expr.to_string(), c);
        if let Some(existing) = delay_cache.get(&key) {
            cur = existing.clone();
        } else {
            let rname = format!("dly_{tag}_c{c}");
            reg_decls.push(format!("    reg [63:0] {rname};"));
            reg_updates.push(format!("        {rname} <= {cur};"));
            delay_cache.insert(key, rname.clone());
            cur = rname;
        }
    }
    Ok(cur)
}

struct SchedEmitCtx<'a> {
    in_buf_id: Option<usize>,
    in_slot_wires: &'a BTreeMap<usize, String>,
    mul_latency: u32,
    delay_cache: BTreeMap<(String, u32), String>,
    comb_lines: Vec<String>,
    reg_decls: Vec<String>,
    reg_updates: Vec<String>,
    uid: usize,
}

fn emit_scheduled_stmts_recursive(
    stmts: &[PccMemStmt],
    out_buf_id: Option<usize>,
    prefix: &str,
    var_info: &mut BTreeMap<usize, (String, u32)>,
    out_slots: &mut BTreeMap<usize, (String, u32)>,
    ctx: &mut SchedEmitCtx<'_>,
) -> Result<(), String> {
    let resolve_op = |op: &PccMemOperand,
                      vars: &BTreeMap<usize, (String, u32)>|
     -> Result<(String, u32, bool), String> {
        match op {
            PccMemOperand::Var(id) => {
                let (w, c) = vars.get(id).ok_or_else(|| {
                    format!("E_NSSA_RTL_UNDEF_VAR: SSA var id {id} referenced before definition")
                })?;
                Ok((w.clone(), *c, false))
            }
            PccMemOperand::Imm(v) => Ok((format!("64'h{:016x}", *v as u64), 0, true)),
        }
    };

    for stmt in stmts {
        ctx.uid += 1;
        let id = ctx.uid;
        match stmt {
            PccMemStmt::Bin { dst, op, lhs, rhs } => {
                let (lw, lc, l_imm) = resolve_op(lhs, var_info)?;
                let (rw, rc, r_imm) = resolve_op(rhs, var_info)?;
                let target_c = if l_imm && r_imm {
                    0
                } else if l_imm {
                    rc
                } else if r_imm {
                    lc
                } else {
                    lc.max(rc)
                };
                let l_al = if l_imm {
                    lw
                } else {
                    delay_expr_to_cycle(
                        &lw,
                        lc,
                        target_c,
                        &format!("{prefix}l{id}"),
                        &mut ctx.delay_cache,
                        &mut ctx.reg_decls,
                        &mut ctx.reg_updates,
                    )?
                };
                let r_al = if r_imm {
                    rw
                } else {
                    delay_expr_to_cycle(
                        &rw,
                        rc,
                        target_c,
                        &format!("{prefix}r{id}"),
                        &mut ctx.delay_cache,
                        &mut ctx.reg_decls,
                        &mut ctx.reg_updates,
                    )?
                };
                if *op == PccMemBinOp::Mul && ctx.mul_latency == 2 {
                    let ma = format!("{prefix}m{id}_a");
                    let mb = format!("{prefix}m{id}_b");
                    let mp = format!("{prefix}m{id}_p");
                    ctx.reg_decls.push(format!("    reg [63:0] {ma}, {mb}, {mp};"));
                    ctx.reg_updates.push(format!("        {ma} <= {l_al};"));
                    ctx.reg_updates.push(format!("        {mb} <= {r_al};"));
                    ctx.reg_updates.push(format!("        {mp} <= {ma} * {mb};"));
                    var_info.insert(*dst, (mp, target_c + 2));
                } else {
                    let wire_name = format!("{prefix}v_{dst}");
                    let expr = emit_bin_expr(*op, &l_al, &r_al);
                    ctx.comb_lines
                        .push(format!("    wire [63:0] {wire_name} = {expr};"));
                    var_info.insert(*dst, (wire_name, target_c));
                }
            }
            PccMemStmt::Neg { dst, arg } => {
                let (aw, ac, _) = resolve_op(arg, var_info)?;
                let wire_name = format!("{prefix}v_{dst}");
                ctx.comb_lines
                    .push(format!("    wire [63:0] {wire_name} = (64'd0 - {aw});"));
                var_info.insert(*dst, (wire_name, ac));
            }
            PccMemStmt::BufLoad { dst, base, idx } => {
                let Some(expected_in_buf) = ctx.in_buf_id else {
                    return Err(
                        "E_NSSA_RTL_UNSUPPORTED: buf.load requires read-only input buf".to_string(),
                    );
                };
                match base {
                    PccMemOperand::Var(bid) if *bid == expected_in_buf => {}
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.load targets non-input buffer".to_string(),
                        );
                    }
                }
                let slot = match idx {
                    PccMemOperand::Imm(i) if *i >= 0 => *i as usize,
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.load index must be non-negative constant"
                                .to_string(),
                        );
                    }
                };
                let port_wire = ctx.in_slot_wires.get(&slot).ok_or_else(|| {
                    format!("E_NSSA_RTL_INPUT_SLOT: buf.load slot {slot} exceeds declared inputs")
                })?;
                var_info.insert(*dst, (port_wire.clone(), 0));
            }
            PccMemStmt::Ite {
                dst,
                cond,
                then_stmts,
                then_yield,
                else_stmts,
                else_yield,
            } => {
                let (cw, cc, c_imm) = resolve_op(cond, var_info)?;
                let mut then_vars = var_info.clone();
                let mut then_slots = BTreeMap::new();
                emit_scheduled_stmts_recursive(
                    then_stmts,
                    None,
                    &format!("{prefix}ite{dst}_t_"),
                    &mut then_vars,
                    &mut then_slots,
                    ctx,
                )?;
                let (tw, tc, t_imm) = resolve_op(then_yield, &then_vars)?;

                let mut else_vars = var_info.clone();
                let mut else_slots = BTreeMap::new();
                emit_scheduled_stmts_recursive(
                    else_stmts,
                    None,
                    &format!("{prefix}ite{dst}_e_"),
                    &mut else_vars,
                    &mut else_slots,
                    ctx,
                )?;
                let (ew, ec, e_imm) = resolve_op(else_yield, &else_vars)?;

                let mut target_c = 0u32;
                if !c_imm {
                    target_c = target_c.max(cc);
                }
                if !t_imm {
                    target_c = target_c.max(tc);
                }
                if !e_imm {
                    target_c = target_c.max(ec);
                }
                let c_al = if c_imm {
                    cw
                } else {
                    delay_expr_to_cycle(
                        &cw,
                        cc,
                        target_c,
                        &format!("{prefix}ic{id}"),
                        &mut ctx.delay_cache,
                        &mut ctx.reg_decls,
                        &mut ctx.reg_updates,
                    )?
                };
                let t_al = if t_imm {
                    tw
                } else {
                    delay_expr_to_cycle(
                        &tw,
                        tc,
                        target_c,
                        &format!("{prefix}it{id}"),
                        &mut ctx.delay_cache,
                        &mut ctx.reg_decls,
                        &mut ctx.reg_updates,
                    )?
                };
                let e_al = if e_imm {
                    ew
                } else {
                    delay_expr_to_cycle(
                        &ew,
                        ec,
                        target_c,
                        &format!("{prefix}ie{id}"),
                        &mut ctx.delay_cache,
                        &mut ctx.reg_decls,
                        &mut ctx.reg_updates,
                    )?
                };
                let wire_name = format!("{prefix}v_{dst}");
                ctx.comb_lines.push(format!(
                    "    wire [63:0] {wire_name} = ({c_al} != 64'd0) ? {t_al} : {e_al};"
                ));
                var_info.insert(*dst, (wire_name, target_c));
            }
            PccMemStmt::BufStore { base, idx, val } => {
                let Some(expected_buf_id) = out_buf_id else {
                    return Err(
                        "E_NSSA_RTL_UNSUPPORTED: buf.store inside conditional branch not allowed"
                            .to_string(),
                    );
                };
                match base {
                    PccMemOperand::Var(bid) if *bid == expected_buf_id => {}
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.store targets non-output buffer"
                                .to_string(),
                        );
                    }
                }
                let slot = match idx {
                    PccMemOperand::Imm(i) if *i >= 0 => *i as usize,
                    _ => {
                        return Err(
                            "E_NSSA_RTL_UNSUPPORTED: buf.store index must be non-negative constant"
                                .to_string(),
                        );
                    }
                };
                let (vw, vc, _) = resolve_op(val, var_info)?;
                out_slots.insert(slot, (vw, vc));
            }
            PccMemStmt::ForLoop { .. }
            | PccMemStmt::BufLoadU8 { .. }
            | PccMemStmt::BufStoreU8 { .. }
            | PccMemStmt::SliceLoad { .. }
            | PccMemStmt::SliceStore { .. }
            | PccMemStmt::SliceLoadU8 { .. }
            | PccMemStmt::SliceStoreU8 { .. } => {
                return Err(format!(
                    "E_NSSA_RTL_UNSUPPORTED: unsupported statement in RTL spec: {stmt:?}"
                ));
            }
        }
    }
    Ok(())
}

fn emit_mul_scheduled_seq_from_nssa(
    parsed: &PccMemFunction,
    binding: &NssaRtlBinding,
    comb_verilog: &str,
) -> Result<String, String> {
    let l = binding.pipeline_latency;
    if l == 0 {
        return Err("E_NSSA_RTL_LATENCY: pipeline_latency must be >= 1".to_string());
    }
    let mut in_buf_id: Option<usize> = None;
    let mut out_buf_id: Option<usize> = None;
    let mut scalar_params = Vec::new();
    for p in &parsed.params {
        match p.kind {
            PccMemParamKind::BufWord64 => {
                if p.written && !p.read {
                    out_buf_id = Some(p.id);
                } else if p.read && !p.written {
                    in_buf_id = Some(p.id);
                }
            }
            PccMemParamKind::I64 => scalar_params.push(p),
            PccMemParamKind::BufU8 => {}
        }
    }

    let mut var_info: BTreeMap<usize, (String, u32)> = BTreeMap::new();
    let mut in_slot_wires: BTreeMap<usize, String> = BTreeMap::new();
    let mut initial_comb_lines = Vec::new();

    if in_buf_id.is_some() {
        for (slot_idx, port) in binding.input_ports.iter().enumerate() {
            let wname = format!("in_slot_{slot_idx}");
            let pad = 64 - port.width;
            if pad == 0 {
                initial_comb_lines.push(format!("    wire [63:0] {wname} = {};", port.name));
            } else {
                initial_comb_lines.push(format!(
                    "    wire [63:0] {wname} = {{{pad}'d0, {}}};",
                    port.name
                ));
            }
            in_slot_wires.insert(slot_idx, wname);
        }
    } else {
        for (param, port) in scalar_params.iter().zip(binding.input_ports.iter()) {
            let wname = format!("p_{}", param.id);
            let pad = 64 - port.width;
            if pad == 0 {
                initial_comb_lines.push(format!("    wire [63:0] {wname} = {};", port.name));
            } else {
                initial_comb_lines.push(format!(
                    "    wire [63:0] {wname} = {{{pad}'d0, {}}};",
                    port.name
                ));
            }
            var_info.insert(param.id, (wname, 0));
        }
    }

    let mut ctx = SchedEmitCtx {
        in_buf_id,
        in_slot_wires: &in_slot_wires,
        mul_latency: binding.mul_stage_latency,
        delay_cache: BTreeMap::new(),
        comb_lines: initial_comb_lines,
        reg_decls: Vec::new(),
        reg_updates: Vec::new(),
        uid: 0,
    };
    let mut out_slots: BTreeMap<usize, (String, u32)> = BTreeMap::new();
    emit_scheduled_stmts_recursive(
        &parsed.stmts,
        out_buf_id,
        "",
        &mut var_info,
        &mut out_slots,
        &mut ctx,
    )?;

    let mut final_out_assigns = Vec::new();
    for (slot_idx, out_port) in binding.output_ports.iter().enumerate() {
        let (src_w, src_c) = out_slots.get(&slot_idx).ok_or_else(|| {
            format!(
                "E_NSSA_RTL_OUTPUTS: missing scheduled output slot {slot_idx} ('{}')",
                out_port.name
            )
        })?;
        if *src_c >= l {
            return Err(format!(
                "E_NSSA_RTL_SCHEDULE: output '{}' reaches cycle {src_c} >= pipeline_latency {l}",
                out_port.name
            ));
        }
        let pre_out = delay_expr_to_cycle(
            src_w,
            *src_c,
            l - 1,
            &format!("out{slot_idx}"),
            &mut ctx.delay_cache,
            &mut ctx.reg_decls,
            &mut ctx.reg_updates,
        )?;
        if out_port.width == 64 {
            final_out_assigns.push(format!("        {} <= {pre_out};", out_port.name));
        } else {
            final_out_assigns.push(format!(
                "        {} <= {pre_out}[{}:0];",
                out_port.name,
                out_port.width - 1
            ));
        }
    }

    let mut out = String::new();
    out.push_str(comb_verilog);
    out.push('\n');
    out.push_str(&format!(
        "// Generic mul-scheduled L={l} (mul_stage_latency={}) reference directly from .nssa AST\n",
        binding.mul_stage_latency
    ));
    out.push_str(&format!("module {} (\n", binding.seq_gold_module));
    let mut ports = vec![
        "    input  wire        clk".to_string(),
        "    input  wire        rst_n".to_string(),
        "    input  wire        in_valid".to_string(),
        "    input  wire        in_last".to_string(),
    ];
    for p in &binding.input_ports {
        ports.push(format!("    input  wire [{}:0] {}", p.width - 1, p.name));
    }
    ports.push("    output reg         out_valid".to_string());
    ports.push("    output reg         out_last".to_string());
    for p in &binding.output_ports {
        ports.push(format!("    output reg  [{}:0] {}", p.width - 1, p.name));
    }
    out.push_str(&ports.join(",\n"));
    out.push_str("\n);\n");
    for d in &ctx.reg_decls {
        out.push_str(d);
        out.push('\n');
    }
    for c in &ctx.comb_lines {
        out.push_str(c);
        out.push('\n');
    }
    out.push_str("    always @(posedge clk) begin\n");
    for u in &ctx.reg_updates {
        out.push_str(u);
        out.push('\n');
    }
    for f in &final_out_assigns {
        out.push_str(f);
        out.push('\n');
    }
    out.push_str("    end\n\n");

    for stage in 1..l {
        out.push_str(&format!("    reg v_s{stage}, l_s{stage};\n"));
    }
    out.push_str("    always @(posedge clk or negedge rst_n) begin\n");
    out.push_str("        if (!rst_n) begin\n");
    for stage in 1..l {
        out.push_str(&format!("            v_s{stage} <= 1'b0; l_s{stage} <= 1'b0;\n"));
    }
    out.push_str("            out_valid <= 1'b0; out_last <= 1'b0;\n");
    out.push_str("        end else begin\n");
    out.push_str("            v_s1 <= in_valid;\n");
    out.push_str("            l_s1 <= in_valid && in_last;\n");
    for stage in 2..l {
        let prev = stage - 1;
        out.push_str(&format!("            v_s{stage} <= v_s{prev};\n"));
        out.push_str(&format!("            l_s{stage} <= v_s{prev} && l_s{prev};\n"));
    }
    let last_s = l - 1;
    out.push_str(&format!("            out_valid <= v_s{last_s};\n"));
    out.push_str(&format!("            out_last  <= v_s{last_s} && l_s{last_s};\n"));
    out.push_str("        end\n");
    out.push_str("    end\n");
    out.push_str("endmodule\n");
    Ok(out)
}

/// Parse a `.nssa` function via `noble-ssa`, record canonical `ssa_blake3`, and compile
/// deterministic combinational + sequential golden Verilog directly from the `.nssa` AST.
pub fn compile_nssa_to_golden_rtl(
    ssa_source: &str,
    binding: &NssaRtlBinding,
) -> Result<CompiledNssaGoldenRtl, String> {
    let parsed = parse_pcc_mem_ssa_function(ssa_source, &binding.fn_name)
        .map_err(|e| format!("E_NSSA_PARSE ({}): {}", e.code, e.message))?;
    let ssa_blake3 = hash_pcc_ssa_source(ssa_source);
    let (comb_verilog, ssa_stmt_count) =
        compile_parsed_nssa_to_comb_verilog(&parsed, binding, &ssa_blake3)?;
    let seq_verilog = if binding.mul_stage_latency > 0 {
        emit_mul_scheduled_seq_from_nssa(&parsed, binding, &comb_verilog)?
    } else {
        emit_seq_golden_wrapper(binding, &comb_verilog)?
    };

    Ok(CompiledNssaGoldenRtl {
        kernel: binding.kernel.clone(),
        fn_name: binding.fn_name.clone(),
        ssa_blake3,
        comb_gold_module: binding.comb_gold_module.clone(),
        seq_gold_module: binding.seq_gold_module.clone(),
        comb_verilog_blake3: rtl_domain_blake3(&comb_verilog),
        seq_verilog_blake3: rtl_domain_blake3(&seq_verilog),
        ssa_stmt_count,
        comb_verilog,
        seq_verilog,
    })
}

/// Inject a deterministic 1-bit fault into a synthesized RTL module to verify fail-closed
/// Yosys `equiv_induct` rejection (`E_RTL_EQUIV_FAILED`).
pub fn inject_1bit_rtl_fault(rtl_source: &str, needle: &str, replacement: &str) -> Result<String, String> {
    if !rtl_source.contains(needle) {
        return Err(format!(
            "E_FAULT_INJECT_TARGET_MISSING: could not locate '{needle}' in RTL source"
        ));
    }
    Ok(rtl_source.replacen(needle, replacement, 1))
}

/// Verify a single `.nssa`-compiled golden RTL spec against a pipelined Verilog RTL module
/// via live Yosys `equiv_induct`. Maps any equivalence failure to `E_RTL_EQUIV_FAILED`.
pub fn verify_nssa_against_rtl_equiv(
    yosys_bin: &str,
    work_dir: &Path,
    compiled: &CompiledNssaGoldenRtl,
    rtl_path: &Path,
    target_rtl_module: &str,
    pipeline_latency: u32,
) -> Result<YosysEquivReceipt, String> {
    fs::create_dir_all(work_dir).map_err(|e| format!("E_NSSA_RTL_MKDIR: {e}"))?;
    let gold_file = work_dir.join(format!("{}.v", compiled.seq_gold_module));
    fs::write(&gold_file, &compiled.seq_verilog)
        .map_err(|e| format!("E_NSSA_RTL_WRITE_GOLD: {e}"))?;

    let seq_depth = pipeline_latency + 2;
    let proof_mode = format!("nssa_ast_to_yosys_equiv_induct_seq{seq_depth}");
    run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        &compiled.kernel,
        &gold_file,
        &compiled.seq_gold_module,
        rtl_path,
        target_rtl_module,
        &proof_mode,
        Some(seq_depth),
    )
    .map_err(|e| format!("E_RTL_EQUIV_FAILED ({}): {e}", compiled.kernel))
}

/// Run the complete direct `.nssa -> Golden Verilog` Yosys `equiv_induct` suite across all 3
/// Wave 53 v3 spatial engines PLUS a mandatory 1-bit RTL fault-injection fail-closed control.
pub fn run_nssa_to_rtl_equiv_suite(
    yosys_bin: &str,
    spatial_v2_rtl_path: &Path,
    spatial_v3_rtl_path: &Path,
    work_dir: &Path,
) -> Result<NssaToRtlEquivSuiteReceipt, String> {
    fs::create_dir_all(work_dir).map_err(|e| format!("E_NSSA_RTL_MKDIR: {e}"))?;

    let bindings = default_v3_bindings();
    let mut entries = Vec::with_capacity(bindings.len());
    let mut chacha_compiled: Option<CompiledNssaGoldenRtl> = None;

    for (binding, ssa_src) in &bindings {
        let compiled = compile_nssa_to_golden_rtl(ssa_src, binding)?;
        let rtl_path = if binding.target_rtl_module == "noble_mlkem_ntt_bf_dsp_v3" {
            spatial_v3_rtl_path
        } else {
            spatial_v2_rtl_path
        };
        let receipt = verify_nssa_against_rtl_equiv(
            yosys_bin,
            work_dir,
            &compiled,
            rtl_path,
            &binding.target_rtl_module,
            binding.pipeline_latency,
        )?;
        if binding.target_rtl_module == "noble_chacha20_qr_lane" {
            chacha_compiled = Some(compiled.clone());
        }
        entries.push(NssaToRtlEquivEntry {
            kernel: binding.kernel.clone(),
            fn_name: binding.fn_name.clone(),
            ssa_blake3: compiled.ssa_blake3,
            comb_gold_module: binding.comb_gold_module.clone(),
            seq_gold_module: binding.seq_gold_module.clone(),
            target_rtl_module: binding.target_rtl_module.clone(),
            pipeline_latency: binding.pipeline_latency,
            ssa_stmt_count: compiled.ssa_stmt_count,
            equiv_receipt: receipt,
        });
    }

    // Mandatory 1-bit RTL fault-injection negative control (MUST fail closed with E_RTL_EQUIV_FAILED)
    let cc_compiled = chacha_compiled
        .ok_or_else(|| "E_NSSA_RTL_INTERNAL: missing ChaCha20 compiled spec".to_string())?;
    let v2_src = fs::read_to_string(spatial_v2_rtl_path)
        .map_err(|e| format!("E_NSSA_RTL_READ_V2: {e}"))?;
    let faulted_src = inject_1bit_rtl_fault(
        &v2_src,
        "wire [31:0] s4_bx_w = s3_b ^ s4_c_w;",
        "wire [31:0] s4_bx_w = (s3_b ^ s4_c_w) ^ 32'h0000_0001;",
    )?;
    let faulted_path = work_dir.join("faulted_1bit_chacha20_rtl.v");
    fs::write(&faulted_path, faulted_src)
        .map_err(|e| format!("E_NSSA_RTL_WRITE_FAULT: {e}"))?;

    let fault_res = verify_nssa_against_rtl_equiv(
        yosys_bin,
        work_dir,
        &cc_compiled,
        &faulted_path,
        "noble_chacha20_qr_lane",
        4,
    );
    let fault_err = match fault_res {
        Ok(r) => {
            return Err(format!(
                "E_FAULT_CONTROL_SOUNDNESS_BREACH: 1-bit faulted RTL falsely passed equiv_induct (proven={})",
                r.proven_cells
            ));
        }
        Err(e) => e,
    };
    if !fault_err.starts_with("E_RTL_EQUIV_FAILED") {
        return Err(format!(
            "E_FAULT_CONTROL_WRONG_ERROR: expected E_RTL_EQUIV_FAILED, got: {fault_err}"
        ));
    }

    let fault_control = NssaFaultInjectionControl {
        kernel: "chacha20_qr_1bit_fault_injection".to_string(),
        mutated_rtl_module: "noble_chacha20_qr_lane".to_string(),
        expected_error_code: "E_RTL_EQUIV_FAILED".to_string(),
        observed_failed_closed: true,
        observed_error_prefix: fault_err
            .lines()
            .next()
            .unwrap_or("E_RTL_EQUIV_FAILED")
            .chars()
            .take(160)
            .collect(),
    };

    let all_eq = entries
        .iter()
        .all(|e| e.equiv_receipt.equiv_verified && e.equiv_receipt.unproven_cells == 0);
    let total_proven = entries.iter().map(|e| e.equiv_receipt.proven_cells).sum();
    let total_unproven = entries.iter().map(|e| e.equiv_receipt.unproven_cells).sum();

    Ok(NssaToRtlEquivSuiteReceipt {
        schema: "noble-nssa-to-rtl-equiv-suite/v1".to_string(),
        status: if all_eq && fault_control.observed_failed_closed {
            "PASS".to_string()
        } else {
            "FAIL".to_string()
        },
        all_equiv_verified: all_eq,
        fault_injection_failed_closed: fault_control.observed_failed_closed,
        total_proven_equiv_cells: total_proven,
        total_unproven_equiv_cells: total_unproven,
        entries,
        fault_injection_control: fault_control,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::resolve_fpga_tool_opt;
    use std::path::PathBuf;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("workspace root")
            .to_path_buf()
    }

    #[test]
    fn nssa_to_rtl_compiles_all_three_v3_specs_deterministically() {
        for (binding, ssa_src) in default_v3_bindings() {
            let c1 = compile_nssa_to_golden_rtl(ssa_src, &binding)
                .expect("canonical .nssa must compile to golden Verilog");
            let c2 = compile_nssa_to_golden_rtl(ssa_src, &binding)
                .expect("compilation must be deterministic");
            assert_eq!(c1, c2);
            assert_eq!(c1.ssa_blake3.len(), 64);
            assert!(c1.ssa_stmt_count > 10);
            assert!(c1.comb_verilog.contains(&format!("module {}", binding.comb_gold_module)));
            assert!(c1.seq_verilog.contains(&format!("module {}", binding.seq_gold_module)));
            assert!(c1.comb_verilog.contains(&c1.ssa_blake3));
        }
    }

    #[test]
    fn nssa_to_rtl_rejects_loop_fail_closed() {
        let loop_ssa = r#"
fn bad_loop(%n: i64) -> i64 {
  %acc = iterate %n (%i, %s = 0) {
    %next = i64.add %s, %i
    yield %next
  }
  ret %acc
}
"#;
        let binding = NssaRtlBinding {
            kernel: "bad_loop".to_string(),
            fn_name: "bad_loop".to_string(),
            comb_gold_module: "gold_bad_loop".to_string(),
            seq_gold_module: "gold_bad_loop_seq".to_string(),
            target_rtl_module: "rtl_bad_loop".to_string(),
            pipeline_latency: 1,
            mul_stage_latency: 0,
            input_ports: vec![NssaPortSpec { name: "n".to_string(), width: 32 }],
            output_ports: vec![NssaPortSpec { name: "out".to_string(), width: 32 }],
        };
        let err = compile_nssa_to_golden_rtl(loop_ssa, &binding)
            .expect_err("loop must be rejected fail-closed");
        assert!(err.contains("E_NSSA_RTL_UNSUPPORTED"), "got: {err}");
    }

    #[test]
    fn nssa_to_rtl_live_yosys_equiv_induct_and_1bit_fault_injection() {
        let repo_root = workspace_root();
        let Some(yosys_path) = resolve_fpga_tool_opt("NOBLE_YOSYS_BIN", "yosys", "yosys", &repo_root)
        else {
            // Pure Nix Rust sandbox without yosys on PATH or store chroot: skip live EDA invocation cleanly.
            eprintln!("SKIP nssa_to_rtl_live_yosys_equiv_induct: yosys unavailable in pure sandbox");
            return;
        };
        let v2_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
        let v3_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_v3_rtl.v");
        let work_dir = std::env::temp_dir().join(format!(
            "noble_w53_nssa_rtl_equiv_{}",
            std::process::id()
        ));
        let suite = run_nssa_to_rtl_equiv_suite(
            &yosys_path.to_string_lossy(),
            &v2_rtl,
            &v3_rtl,
            &work_dir,
        )
        .expect("live .nssa -> RTL Yosys equiv_induct suite must pass");
        let _ = fs::remove_dir_all(&work_dir);

        assert_eq!(suite.status, "PASS");
        assert!(suite.all_equiv_verified);
        assert!(suite.fault_injection_failed_closed);
        assert_eq!(suite.total_unproven_equiv_cells, 0);
        assert!(suite.total_proven_equiv_cells > 0);
        assert_eq!(suite.entries.len(), 3);
        for entry in &suite.entries {
            assert_eq!(entry.equiv_receipt.unproven_cells, 0);
            assert!(entry.equiv_receipt.proven_cells > 0);
        }
    }
}
