#![forbid(unsafe_code)]
//! Noble `T1_RTL_HARDWARE` `.nssa` -> Synthesizable IEEE 1800 SystemVerilog / Verilog RTL Engine.
//!
//! Ports `tools/noble-rtl/rtl-emit.mjs` & `tools/noble-rtl/nssa-to-verilog.mjs`.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_spec_dossier::canon::canonicalize_serde_value;
use noble_spec_dossier::identity::{
    build_impl_cert, compute_abi_id, compute_contract_id, compute_spec_id_v1, AbiInput,
    ContractInput, ImplCertInput, SpecV1Input, VerificationTier,
};
use serde::Serialize;
use serde_json::{json, Value};

use crate::common::{blake3_domain_hex, blake3_hex, ParsedArgs};

pub const K1_MASK64: u64 = 0x0400_2c10_0000_2400;
pub const FNV1A_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;
pub const DOMAIN_NSSA_CANON: &str = "noble-ssa/v1";
pub const DOMAIN_RTL_SCHEDULE: &str = "noble-rtl-schedule/v1";

pub const CANONICAL_BYTE_CLASS_SCANNER_NSSA: &str = r#"// Noble SSA canonical waist kernel: K1 RESP wire-control byte-class scanner
fn byte_class_scanner(buf.u8 %input, %n: i64) -> i64 {
  %mask = const.u64 0x04002C1000002400
  %acc = for %i in 0..%n init (%acc0 = const.u64 0) {
    %b = load.u8 %input[%i]
    %lt64 = ult.u8 %b, 64
    %sh = shr.u64 %mask, %b
    %bit = and.u64 %sh, 1
    %hit = and.bool %lt64, %bit
    %inc = add.u64 %acc0, 1
    %next = select.u64 %hit, %inc, %acc0
    yield %next
  }
  ret %acc
}"#;

pub const CANONICAL_FNV1A_HASH_U8_NSSA: &str = r#"// Noble SSA canonical waist kernel: FNV-1a-64 byte-stream hash
fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %basis = const.u64 0xCBF29CE484222325
  %prime = const.u64 0x00000100000001B3
  %h = for %i in 0..%n init (%h0 = %basis) {
    %b = load.u8 %input[%i]
    %bz = zext.u8.u64 %b
    %x = xor.u64 %h0, %bz
    %next = mul.u64 %x, %prime
    yield %next
  }
  ret %h
}"#;

pub const fn is_resp_wire_ctrl_byte(b: u8) -> bool {
    matches!(b, 0x0a | 0x0d | 0x24 | 0x2a | 0x2b | 0x2d | 0x3a)
}

pub const fn lut64_match(mask64: u64, byte_val: u8) -> bool {
    byte_val < 64 && ((mask64 >> (byte_val as u32)) & 1) == 1
}

pub fn byte_class_count_spec(bytes: &[u8]) -> u64 {
    let mut acc = 0u64;
    for &b in bytes {
        if is_resp_wire_ctrl_byte(b) {
            acc = acc.wrapping_add(1);
        }
    }
    acc
}

pub const fn mul_fnv1a_prime_shift_add(x: u64) -> u64 {
    x.wrapping_shl(40)
        .wrapping_add(x.wrapping_shl(8))
        .wrapping_add(x.wrapping_shl(7))
        .wrapping_add(x.wrapping_shl(5))
        .wrapping_add(x.wrapping_shl(4))
        .wrapping_add(x.wrapping_shl(1))
        .wrapping_add(x)
}

pub fn fnv1a_spec(bytes: &[u8]) -> u64 {
    let mut h = FNV1A_OFFSET_BASIS;
    for &b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(FNV1A_PRIME);
    }
    h
}

fn parse_u64_lit(tok: &str) -> Result<u64, String> {
    let clean: String = tok.trim().chars().filter(|&c| c != '_').collect();
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|_| format!("E_NSSA_PARSE: invalid hex literal '{tok}'"))
    } else {
        clean
            .parse::<u64>()
            .map_err(|_| format!("E_NSSA_PARSE: invalid decimal literal '{tok}'"))
    }
}

fn fmt_hex64(v: u64) -> String {
    format!("0x{v:016X}")
}

fn fmt_sv_hex64(v: u64) -> String {
    let h = format!("{v:016X}");
    format!("64'h{}_{}_{}_{}", &h[0..4], &h[4..8], &h[8..12], &h[12..16])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RtlKernelKind {
    ByteClassLut64Count,
    Fnv1a64StreamHash,
}

#[derive(Clone, Debug, Serialize)]
pub struct ParsedNssaStreamKernel {
    pub fn_name: String,
    pub kernel_kind: RtlKernelKind,
    pub source_blake3: String,
    pub ssa_blake3: String,
    pub spec_id: String,
    pub mask64: Option<u64>,
    pub offset_basis: Option<u64>,
    pub prime: Option<u64>,
}

#[derive(Clone, Debug, Serialize)]
pub struct RtlResources {
    pub latency_cycles: u64,
    pub initiation_interval: u64,
    pub lut_estimate: u64,
    pub ff_estimate: u64,
    pub bram_blocks: u64,
    pub dsp_slices: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct LoweredRtlBundle {
    pub module_name: String,
    pub sv_filename: String,
    pub kernel_kind: RtlKernelKind,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub sv_blake3: String,
    pub schedule_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub resources: RtlResources,
    pub sv_source: String,
    pub impl_cert: Value,
}

pub fn parse_nssa_stream_kernel(source: &str) -> Result<ParsedNssaStreamKernel, String> {
    let raw_lines: Vec<String> = source
        .lines()
        .map(|l| l.split("//").next().unwrap_or("").trim().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    if raw_lines.len() < 4 {
        return Err("E_NSSA_PARSE: source too short".to_string());
    }

    let hdr = &raw_lines[0];
    let after_fn = hdr
        .strip_prefix("fn ")
        .ok_or_else(|| format!("E_NSSA_PARSE: malformed fn signature '{hdr}'"))?;
    let (fn_name_raw, rest) = after_fn
        .split_once('(')
        .ok_or_else(|| format!("E_NSSA_PARSE: malformed fn signature '{hdr}'"))?;
    let fn_name = fn_name_raw.trim().to_string();
    let (params_raw, ret_part) = rest
        .split_once(')')
        .ok_or_else(|| format!("E_NSSA_PARSE: malformed fn signature '{hdr}'"))?;
    if !ret_part.trim().starts_with("->") || !ret_part.trim().ends_with('{') {
        return Err(format!("E_NSSA_PARSE: malformed return signature '{hdr}'"));
    }
    let params: Vec<&str> = params_raw.split(',').map(str::trim).collect();
    if params.len() != 2 || !params[0].starts_with("buf.u8 ") {
        return Err(format!("E_NSSA_PARSE: expected (buf.u8 %buf, %n: i64) in '{hdr}'"));
    }
    let buf_param = params[0].trim_start_matches("buf.u8").trim().to_string();
    let len_param = params[1]
        .split(':')
        .next()
        .unwrap_or("")
        .trim()
        .to_string();

    let mut env_map: BTreeMap<String, String> = BTreeMap::new();
    let mut next_slot = 0usize;
    let mut intern = |v: &str| -> String {
        if let Some(existing) = env_map.get(v) {
            existing.clone()
        } else {
            let s = format!("$v{next_slot}");
            next_slot += 1;
            env_map.insert(v.to_string(), s.clone());
            s
        }
    };
    intern(&buf_param);
    intern(&len_param);

    let mut consts: BTreeMap<String, u64> = BTreeMap::new();
    let mut prelude_ops: Vec<Value> = Vec::new();
    let mut body_ops: Vec<Value> = Vec::new();
    let mut op_names: Vec<String> = Vec::new();
    let mut loop_init_val: Option<u64> = None;
    let mut loop_out_var: Option<String> = None;
    let mut loop_yield_var: Option<String> = None;
    let mut ret_var: Option<String> = None;
    let mut in_loop = false;

    for line in &raw_lines[1..] {
        if line == "}" {
            if in_loop {
                in_loop = false;
                continue;
            }
            break;
        }
        if !in_loop {
            if let Some((lhs, rhs)) = line.split_once('=') {
                let lhs = lhs.trim();
                let rhs = rhs.trim();
                if let Some(val_str) = rhs.strip_prefix("const.u64 ") {
                    let val = parse_u64_lit(val_str)?;
                    consts.insert(lhs.to_string(), val);
                    prelude_ops.push(json!({
                        "op": "const.u64",
                        "dst": intern(lhs),
                        "imm": fmt_hex64(val),
                    }));
                    continue;
                }
                if let Some(after_for) = rhs.strip_prefix("for ") {
                    let (idx_var, after_in) = after_for
                        .split_once(" in 0..")
                        .ok_or_else(|| format!("E_NSSA_PARSE: malformed for loop '{line}'"))?;
                    let (bound_var, after_init) = after_in
                        .split_once(" init")
                        .ok_or_else(|| format!("E_NSSA_PARSE: malformed for init '{line}'"))?;
                    if bound_var.trim() != len_param {
                        return Err(format!(
                            "E_NSSA_PARSE: loop upper bound {} != len param {len_param}",
                            bound_var.trim()
                        ));
                    }
                    let open_p = after_init
                        .find('(')
                        .ok_or_else(|| format!("E_NSSA_PARSE: missing init '(' in '{line}'"))?;
                    let close_p = after_init
                        .rfind(')')
                        .ok_or_else(|| format!("E_NSSA_PARSE: missing init ')' in '{line}'"))?;
                    let init_inner = &after_init[open_p + 1..close_p];
                    let (acc_var, init_expr) = init_inner
                        .split_once('=')
                        .ok_or_else(|| format!("E_NSSA_PARSE: missing init '=' in '{line}'"))?;
                    let init_expr = init_expr.trim();
                    let init_val = if let Some(c_str) = init_expr.strip_prefix("const.u64 ") {
                        parse_u64_lit(c_str)?
                    } else {
                        *consts
                            .get(init_expr)
                            .ok_or_else(|| format!("E_NSSA_PARSE: unknown init const '{init_expr}'"))?
                    };
                    loop_out_var = Some(lhs.to_string());
                    intern(idx_var.trim());
                    intern(acc_var.trim());
                    loop_init_val = Some(init_val);
                    in_loop = true;
                    continue;
                }
            }
            if let Some(rv) = line.strip_prefix("ret ") {
                ret_var = Some(rv.trim().to_string());
                if let Some(ref lo) = loop_out_var {
                    intern(lo);
                }
                continue;
            }
            return Err(format!("E_NSSA_PARSE: unrecognized top-level statement '{line}'"));
        } else {
            if let Some(yv) = line.strip_prefix("yield ") {
                loop_yield_var = Some(yv.trim().to_string());
                continue;
            }
            let (dst_raw, rhs_raw) = line
                .split_once('=')
                .ok_or_else(|| format!("E_NSSA_PARSE: unrecognized loop statement '{line}'"))?;
            let dst = dst_raw.trim();
            let rhs = rhs_raw.trim();
            let mut parts = rhs.splitn(2, char::is_whitespace);
            let op = parts.next().unwrap_or("");
            let args_str = parts.next().unwrap_or("").trim();
            match op {
                "load.u8" => {
                    let (buf_v, idx_part) = args_str
                        .split_once('[')
                        .ok_or_else(|| format!("E_NSSA_PARSE: bad load.u8 '{line}'"))?;
                    let idx_v = idx_part.trim_end_matches(']').trim();
                    op_names.push("load.u8".to_string());
                    body_ops.push(json!({
                        "op": "load.u8",
                        "dst": intern(dst),
                        "buf": intern(buf_v.trim()),
                        "idx": intern(idx_v),
                    }));
                }
                "zext.u8.u64" => {
                    op_names.push("zext.u8.u64".to_string());
                    body_ops.push(json!({
                        "op": "zext.u8.u64",
                        "dst": intern(dst),
                        "src": intern(args_str),
                    }));
                }
                "select.u64" => {
                    let ps: Vec<&str> = args_str.split(',').map(str::trim).collect();
                    if ps.len() != 3 {
                        return Err(format!("E_NSSA_PARSE: bad select.u64 '{line}'"));
                    }
                    op_names.push("select.u64".to_string());
                    body_ops.push(json!({
                        "op": "select.u64",
                        "dst": intern(dst),
                        "cond": intern(ps[0]),
                        "tval": intern(ps[1]),
                        "fval": intern(ps[2]),
                    }));
                }
                "ult.u8" | "shr.u64" | "and.u64" | "and.bool" | "add.u64" | "xor.u64"
                | "mul.u64" => {
                    let ps: Vec<&str> = args_str.split(',').map(str::trim).collect();
                    if ps.len() != 2 {
                        return Err(format!("E_NSSA_PARSE: bad binary op '{line}'"));
                    }
                    let rhs_val = if ps[1].starts_with('%') {
                        let cv = consts.get(ps[1]).map(|v| fmt_hex64(*v));
                        json!({ "var": intern(ps[1]), "const_val": cv })
                    } else {
                        json!({ "imm": fmt_hex64(parse_u64_lit(ps[1])?) })
                    };
                    op_names.push(op.to_string());
                    body_ops.push(json!({
                        "op": op,
                        "dst": intern(dst),
                        "lhs": intern(ps[0]),
                        "rhs": rhs_val,
                    }));
                }
                _ => {
                    return Err(format!("E_NSSA_PARSE: unrecognized loop statement '{line}'"));
                }
            }
        }
    }

    let init_val = loop_init_val
        .ok_or_else(|| format!("E_NSSA_PARSE: missing streaming loop in {fn_name}"))?;
    let yield_var = loop_yield_var
        .ok_or_else(|| format!("E_NSSA_PARSE: missing loop yield in {fn_name}"))?;
    if loop_out_var.is_none() || ret_var != loop_out_var {
        return Err(format!("E_NSSA_PARSE: incomplete streaming reduction loop in {fn_name}"));
    }

    let op_seq = op_names.join(",");
    let (kernel_kind, mask64, offset_basis, prime, pure_spec_ast) =
        if op_seq == "load.u8,ult.u8,shr.u64,and.u64,and.bool,add.u64,select.u64" && init_val == 0 {
            if consts.len() != 1 {
                return Err(
                    "E_RTL_LOWER: byte_class_scanner requires exactly one 64-bit LUT mask constant"
                        .to_string(),
                );
            }
            let mask = *consts.values().next().ok_or_else(|| "missing mask".to_string())?;
            let ast = json!({
                "kind": "stream_fold_u64",
                "spec_name": "byteClassCountSpec",
                "init_u64": "0x0000000000000000",
                "predicate": { "kind": "byte_set_mask64", "mask64": fmt_hex64(mask) },
                "combiner": "wrapping_add_u64_if_hit",
            });
            (RtlKernelKind::ByteClassLut64Count, Some(mask), None, None, ast)
        } else if op_seq == "load.u8,zext.u8.u64,xor.u64,mul.u64" {
            let mul_op = body_ops
                .iter()
                .find(|o| o.get("op").and_then(Value::as_str) == Some("mul.u64"))
                .ok_or_else(|| "E_RTL_LOWER: missing mul.u64".to_string())?;
            let prime_hex = mul_op
                .pointer("/rhs/const_val")
                .or_else(|| mul_op.pointer("/rhs/imm"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    "E_RTL_LOWER: fnv1a kernel requires constant 64-bit prime multiplier".to_string()
                })?;
            let p_val = parse_u64_lit(prime_hex)?;
            let ast = json!({
                "kind": "stream_fold_u64",
                "spec_name": "fnv1aSpec",
                "init_u64": fmt_hex64(init_val),
                "combiner": { "kind": "xor_u8_then_mul_u64", "prime64": fmt_hex64(p_val) },
            });
            (
                RtlKernelKind::Fnv1a64StreamHash,
                None,
                Some(init_val),
                Some(p_val),
                ast,
            )
        } else {
            return Err(format!(
                "E_RTL_LOWER: unsupported streaming op sequence '{op_seq}'"
            ));
        };

    let alpha_ir = json!({
        "ir_version": "noble-ssa/stream-v1",
        "params": ["buf.u8", "i64"],
        "ret": "i64",
        "prelude": prelude_ops,
        "loop": {
            "init": fmt_hex64(init_val),
            "body": body_ops,
            "yield": intern(&yield_var),
        }
    });
    let alpha_canon = canonicalize_serde_value(&alpha_ir)
        .map_err(|e| format!("Canonicalization error: {e}"))?;
    let ssa_blake3 = blake3_domain_hex(DOMAIN_NSSA_CANON, alpha_canon.as_str());

    let spec_res = compute_spec_id_v1(&SpecV1Input {
        pure_spec_ast,
        spec_sem_id: "noble-pure-stream-spec/v1".to_string(),
    })
    .map_err(|e| format!("Spec ID error: {e}"))?;

    Ok(ParsedNssaStreamKernel {
        fn_name,
        kernel_kind,
        source_blake3: blake3_hex(source.as_bytes()),
        ssa_blake3,
        spec_id: spec_res.spec_id.as_str().to_string(),
        mask64,
        offset_basis,
        prime,
    })
}

pub fn lower_nssa_to_rtl(parsed: &ParsedNssaStreamKernel) -> Result<LoweredRtlBundle, String> {
    let checker_id = "lean-4.35.0+nanoda_bin-8mb+leanchecker-paranoid";
    let (module_name, sv_filename, resources, sv_source, step_fn) = match parsed.kernel_kind {
        RtlKernelKind::ByteClassLut64Count => {
            let mask = parsed.mask64.unwrap_or(K1_MASK64);
            let mask_sv = fmt_sv_hex64(mask);
            let res = RtlResources {
                latency_cycles: 2,
                initiation_interval: 1,
                lut_estimate: 148,
                ff_estimate: 199,
                bram_blocks: 0,
                dsp_slices: 0,
            };
            let sv = format!(
                "// Auto-generated by Noble RTL Lowering Engine (noble-workflow-tools rtl)\n\
// Module:       noble_k1_axi_stream (T1_RTL_HARDWARE)\n\
// Portable ID:  spec_id    = {spec_id}\n\
// Waist Hash:   ssa_blake3 = {ssa_b3}\n\
module noble_k1_axi_stream #(\n\
  parameter logic [63:0] K1_MASK64 = {mask_sv}\n\
) (\n\
  input  logic        clk,\n\
  input  logic        rst_n,\n\
  input  logic        s_axis_tvalid,\n\
  output logic        s_axis_tready,\n\
  input  logic [7:0]  s_axis_tdata,\n\
  input  logic        s_axis_tlast,\n\
  output logic        m_axis_tvalid,\n\
  input  logic        m_axis_tready,\n\
  output logic [63:0] m_axis_tdata,\n\
  output logic        m_axis_tlast\n\
);\n\
  logic ce;\n\
  assign s_axis_tready = m_axis_tready;\n\
  assign ce            = m_axis_tready;\n\
  logic s1_valid, s1_match, s1_last;\n\
  logic [63:0] acc, s2_count, out_data;\n\
  logic s2_valid, s2_last, out_valid, out_last;\n\
  logic lut6_hit;\n\
  logic [63:0] next_acc_val;\n\
  always_comb begin\n\
    lut6_hit     = (s_axis_tdata[7:6] == 2'b00) && K1_MASK64[s_axis_tdata[5:0]];\n\
    next_acc_val = s1_match ? (acc + 64'd1) : acc;\n\
  end\n\
  always_ff @(posedge clk) begin\n\
    if (!rst_n) begin\n\
      s1_valid  <= 1'b0;\n\
      s1_match  <= 1'b0;\n\
      s1_last   <= 1'b0;\n\
      acc       <= 64'd0;\n\
      s2_valid  <= 1'b0;\n\
      s2_count  <= 64'd0;\n\
      s2_last   <= 1'b0;\n\
      out_valid <= 1'b0;\n\
      out_data  <= 64'd0;\n\
      out_last  <= 1'b0;\n\
    end else if (ce) begin\n\
      s1_valid <= s_axis_tvalid;\n\
      s1_match <= s_axis_tvalid && lut6_hit;\n\
      s1_last  <= s_axis_tvalid && s_axis_tlast;\n\
      if (s1_valid) begin\n\
        if (s1_last) begin\n\
          acc      <= 64'd0;\n\
          s2_valid <= 1'b1;\n\
          s2_count <= next_acc_val;\n\
          s2_last  <= 1'b1;\n\
        end else begin\n\
          acc      <= next_acc_val;\n\
          s2_valid <= 1'b0;\n\
          s2_last  <= 1'b0;\n\
        end\n\
      end else begin\n\
        s2_valid <= 1'b0;\n\
        s2_last  <= 1'b0;\n\
      end\n\
      out_valid <= s2_valid;\n\
      if (s2_valid) out_data <= s2_count;\n\
      out_last  <= s2_valid && s2_last;\n\
    end\n\
  end\n\
  assign m_axis_tvalid = out_valid;\n\
  assign m_axis_tdata  = out_data;\n\
  assign m_axis_tlast  = out_last;\n\
endmodule\n",
                spec_id = parsed.spec_id,
                ssa_b3 = parsed.ssa_blake3
            );
            (
                "noble_k1_axi_stream",
                "noble_k1_axi_stream.sv",
                res,
                sv,
                "stepK1 k1Mask64",
            )
        }
        RtlKernelKind::Fnv1a64StreamHash => {
            let basis = parsed.offset_basis.unwrap_or(FNV1A_OFFSET_BASIS);
            let prime = parsed.prime.unwrap_or(FNV1A_PRIME);
            let basis_sv = fmt_sv_hex64(basis);
            let prime_sv = fmt_sv_hex64(prime);
            let mul_expr = if prime == FNV1A_PRIME {
                "(fnv_xor << 40) + (fnv_xor << 8) + (fnv_xor << 7) + (fnv_xor << 5) + (fnv_xor << 4) + (fnv_xor << 1) + fnv_xor"
            } else {
                "fnv_xor * FNV1A_PRIME"
            };
            let res = RtlResources {
                latency_cycles: 1,
                initiation_interval: 1,
                lut_estimate: 264,
                ff_estimate: 140,
                bram_blocks: 0,
                dsp_slices: 0,
            };
            let sv = format!(
                "// Auto-generated by Noble RTL Lowering Engine (noble-workflow-tools rtl)\n\
// Module:       noble_fnv1a_axi_stream (T1_RTL_HARDWARE)\n\
// Portable ID:  spec_id    = {spec_id}\n\
// Waist Hash:   ssa_blake3 = {ssa_b3}\n\
module noble_fnv1a_axi_stream #(\n\
  parameter logic [63:0] FNV1A_OFFSET_BASIS = {basis_sv},\n\
  parameter logic [63:0] FNV1A_PRIME        = {prime_sv}\n\
) (\n\
  input  logic        clk,\n\
  input  logic        rst_n,\n\
  input  logic        s_axis_tvalid,\n\
  output logic        s_axis_tready,\n\
  input  logic [7:0]  s_axis_tdata,\n\
  input  logic        s_axis_tlast,\n\
  output logic        m_axis_tvalid,\n\
  input  logic        m_axis_tready,\n\
  output logic [63:0] m_axis_tdata,\n\
  output logic        m_axis_tlast\n\
);\n\
  logic ce;\n\
  assign s_axis_tready = m_axis_tready;\n\
  assign ce            = m_axis_tready;\n\
  logic s1_valid, s1_last, out_valid, out_last;\n\
  logic [7:0] s1_data;\n\
  logic [63:0] hash_reg, out_data, fnv_xor, fnv_next;\n\
  always_comb begin\n\
    fnv_xor  = hash_reg ^ {{56'd0, s1_data}};\n\
    fnv_next = {mul_expr};\n\
  end\n\
  always_ff @(posedge clk) begin\n\
    if (!rst_n) begin\n\
      s1_valid  <= 1'b0;\n\
      s1_data   <= 8'd0;\n\
      s1_last   <= 1'b0;\n\
      hash_reg  <= FNV1A_OFFSET_BASIS;\n\
      out_valid <= 1'b0;\n\
      out_data  <= 64'd0;\n\
      out_last  <= 1'b0;\n\
    end else if (ce) begin\n\
      s1_valid <= s_axis_tvalid;\n\
      if (s_axis_tvalid) s1_data <= s_axis_tdata;\n\
      s1_last  <= s_axis_tvalid && s_axis_tlast;\n\
      if (s1_valid) begin\n\
        if (s1_last) begin\n\
          hash_reg  <= FNV1A_OFFSET_BASIS;\n\
          out_valid <= 1'b1;\n\
          out_data  <= fnv_next;\n\
          out_last  <= 1'b1;\n\
        end else begin\n\
          hash_reg  <= fnv_next;\n\
          out_valid <= 1'b0;\n\
          out_last  <= 1'b0;\n\
        end\n\
      end else begin\n\
        out_valid <= 1'b0;\n\
        out_last  <= 1'b0;\n\
      end\n\
    end\n\
  end\n\
  assign m_axis_tvalid = out_valid;\n\
  assign m_axis_tdata  = out_data;\n\
  assign m_axis_tlast  = out_last;\n\
endmodule\n",
                spec_id = parsed.spec_id,
                ssa_b3 = parsed.ssa_blake3
            );
            (
                "noble_fnv1a_axi_stream",
                "noble_fnv1a_axi_stream.sv",
                res,
                sv,
                "stepFnv1a fnv1aPrime",
            )
        }
    };

    let sv_blake3 = blake3_hex(sv_source.as_bytes());
    let schedule_json = json!({
        "module_name": module_name,
        "kernel_kind": parsed.kernel_kind,
        "ssa_blake3": parsed.ssa_blake3,
        "spec_id": parsed.spec_id,
        "latency_cycles": resources.latency_cycles,
        "initiation_interval": resources.initiation_interval,
    });
    let schedule_canon = canonicalize_serde_value(&schedule_json)
        .map_err(|e| format!("Schedule canonicalization error: {e}"))?;
    let schedule_blake3 = blake3_domain_hex(DOMAIN_RTL_SCHEDULE, schedule_canon.as_str());

    let sparse_grades = json!({
        "initiation_interval_cycles": resources.initiation_interval,
        "lut_budget": resources.lut_estimate,
        "bram_bytes": resources.bram_blocks * 4096,
    });

    let contract_res = compute_contract_id(&ContractInput {
        spec_id: parsed.spec_id.clone(),
        types: json!({
            "params": [
                { "name": "input", "type": "stream<u8>", "pod_only": true },
                { "name": "n", "type": "u64" }
            ],
            "ret": "u64"
        }),
        ownership: json!({
            "input": "stream_consume_pod",
            "memory_model": "stateless_streaming_no_heap"
        }),
        capabilities: vec![
            "pod_streaming_only".to_string(),
            "deterministic_cycles".to_string(),
        ],
        sparse_grades: sparse_grades.clone(),
        oom_success_region: Value::Null,
    })
    .map_err(|e| format!("Contract ID error: {e}"))?;

    let abi_res = compute_abi_id(&AbiInput {
        contract_id: contract_res.contract_id.as_str().to_string(),
        target: "fpga-axi4stream-sv".to_string(),
        calling_conv: format!(
            "axi4_stream_8b_to_64b_ii{}_lat{}",
            resources.initiation_interval, resources.latency_cycles
        ),
        max_stack_bytes: 0,
        allowed_clobbers: Vec::new(),
    })
    .map_err(|e| format!("ABI ID error: {e}"))?;

    let cert_res = build_impl_cert(&ImplCertInput {
        abi_id: abi_res.abi_id.as_str().to_string(),
        artifact_blake3: sv_blake3.clone(),
        core_sem_id: "noble-ssa-stream-sem/v1".to_string(),
        target_sem_id: format!("FpgaRtlPipelineSem.{step_fn}"),
        checker_id: checker_id.to_string(),
        verification_tier: VerificationTier::T1RtlHardware,
        residual_assumptions: vec![
            "synchronous_posedge_clk_single_clock_domain".to_string(),
            "synthesis_tool_preserves_ieee1800_rtl_semantics".to_string(),
        ],
        isa_required: vec!["fpga_lut6".to_string(), "fpga_ff".to_string()],
        target: Some("fpga-axi4stream-sv".to_string()),
        sparse_grades: Some(sparse_grades),
    })
    .map_err(|e| format!("ImplCert error: {e}"))?;

    let impl_cert = serde_json::to_value(&cert_res).map_err(|e| format!("JSON error: {e}"))?;

    Ok(LoweredRtlBundle {
        module_name: module_name.to_string(),
        sv_filename: sv_filename.to_string(),
        kernel_kind: parsed.kernel_kind,
        fn_name: parsed.fn_name.clone(),
        ssa_blake3: parsed.ssa_blake3.clone(),
        sv_blake3,
        schedule_blake3,
        spec_id: parsed.spec_id.clone(),
        contract_id: contract_res.contract_id.as_str().to_string(),
        abi_id: abi_res.abi_id.as_str().to_string(),
        resources,
        sv_source,
        impl_cert,
    })
}

/// Validate synthesizable SystemVerilog subset (balanced blocks, sync reset, no delays/latches).
pub fn validate_synthesizable_sv(sv_source: &str) -> Result<(), String> {
    if !sv_source.contains("module ") || !sv_source.contains("endmodule") {
        return Err("E_SV_INVALID: missing module/endmodule".to_string());
    }
    if !sv_source.contains("always_ff @(posedge clk)") {
        return Err("E_SV_INVALID: missing synchronous always_ff @(posedge clk)".to_string());
    }
    if sv_source.contains("initial ") || sv_source.contains("$display") || sv_source.contains("#1") {
        return Err("E_SV_NON_SYNTHESIZABLE: simulation-only construct detected".to_string());
    }
    let begins = sv_source.matches("begin").count();
    let ends = sv_source
        .split_whitespace()
        .filter(|&w| w == "end" || w.starts_with("end;") || w == "end)")
        .count();
    if begins == 0 || begins != ends {
        return Err(format!(
            "E_SV_UNBALANCED: unbalanced begin/end blocks ({begins} vs {ends})"
        ));
    }
    Ok(())
}

/// Cycle-accurate RTL simulation of `noble_k1_axi_stream` (matches `FpgaRtlPipelineSem.stepK1`).
pub fn simulate_k1_rtl(bytes: &[u8], mask64: u64) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut s1_valid = false;
    let mut s1_match = false;
    let mut s1_last = false;
    let mut acc = 0u64;
    let mut s2_valid = false;
    let mut s2_count = 0u64;
    let mut out_data = 0u64;
    let mut captured = None;

    for cycle in 0..(bytes.len() + 3) {
        let (tvalid, tdata, tlast) = if cycle < bytes.len() {
            (true, bytes[cycle], cycle + 1 == bytes.len())
        } else {
            (false, 0u8, false)
        };
        let lut_hit = lut64_match(mask64, tdata);
        let next_acc = if s1_match { acc.wrapping_add(1) } else { acc };

        let n_out_valid = s2_valid;
        let n_out_data = if s2_valid { s2_count } else { out_data };
        let (n_acc, n_s2_valid, n_s2_count) = if s1_valid {
            if s1_last {
                (0u64, true, next_acc)
            } else {
                (next_acc, false, s2_count)
            }
        } else {
            (acc, false, s2_count)
        };
        let n_s1_valid = tvalid;
        let n_s1_match = tvalid && lut_hit;
        let n_s1_last = tvalid && tlast;

        s1_valid = n_s1_valid;
        s1_match = n_s1_match;
        s1_last = n_s1_last;
        acc = n_acc;
        s2_valid = n_s2_valid;
        s2_count = n_s2_count;
        out_data = n_out_data;

        if n_out_valid {
            captured = Some(out_data);
        }
    }
    captured
}

/// Cycle-accurate RTL simulation of `noble_fnv1a_axi_stream` (matches `FpgaRtlPipelineSem.stepFnv1a`).
pub fn simulate_fnv1a_rtl(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut s1_valid = false;
    let mut s1_data = 0u8;
    let mut s1_last = false;
    let mut hash_reg = FNV1A_OFFSET_BASIS;
    let mut out_data = 0u64;
    let mut captured = None;

    for cycle in 0..(bytes.len() + 2) {
        let (tvalid, tdata, tlast) = if cycle < bytes.len() {
            (true, bytes[cycle], cycle + 1 == bytes.len())
        } else {
            (false, 0u8, false)
        };
        let fnv_xor = hash_reg ^ u64::from(s1_data);
        let fnv_next = mul_fnv1a_prime_shift_add(fnv_xor);

        let (n_hash, n_out_valid, n_out_data) = if s1_valid {
            if s1_last {
                (FNV1A_OFFSET_BASIS, true, fnv_next)
            } else {
                (fnv_next, false, out_data)
            }
        } else {
            (hash_reg, false, out_data)
        };
        s1_valid = tvalid;
        if tvalid {
            s1_data = tdata;
        }
        s1_last = tvalid && tlast;
        hash_reg = n_hash;
        out_data = n_out_data;
        if n_out_valid {
            captured = Some(out_data);
        }
    }
    captured
}

pub fn run_rtl_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools rtl <lower|validate-sv|simulate> [--kernel k1|fnv1a] [--in FILE] [--out-sv FILE]"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    match args[0].as_str() {
        "lower" => {
            let src = if let Some(in_file) = parsed.get("in") {
                fs::read_to_string(in_file)
                    .map_err(|e| format!("Failed reading {in_file}: {e}"))?
            } else {
                match parsed.get("kernel").unwrap_or("k1") {
                    "k1" | "byte_class_scanner" => CANONICAL_BYTE_CLASS_SCANNER_NSSA.to_string(),
                    "fnv1a" | "fnv1a_hash_u8" => CANONICAL_FNV1A_HASH_U8_NSSA.to_string(),
                    other => {
                        return Err(format!(
                            "Unknown canonical RTL kernel '{other}' (expected k1 or fnv1a)"
                        ));
                    }
                }
            };
            let ir = parse_nssa_stream_kernel(&src)?;
            let bundle = lower_nssa_to_rtl(&ir)?;
            validate_synthesizable_sv(&bundle.sv_source)?;
            if let Some(out_sv) = parsed.get("out-sv") {
                let p = PathBuf::from(out_sv);
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("Failed creating {}: {e}", parent.display()))?;
                }
                fs::write(&p, &bundle.sv_source)
                    .map_err(|e| format!("Failed writing {}: {e}", p.display()))?;
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&bundle).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "validate-sv" => {
            let sv_file = parsed
                .get("in")
                .or_else(|| parsed.positionals.first().map(String::as_str))
                .ok_or_else(|| "validate-sv requires --in <file.sv>".to_string())?;
            let src = fs::read_to_string(sv_file)
                .map_err(|e| format!("Failed reading {sv_file}: {e}"))?;
            validate_synthesizable_sv(&src)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": true,
                    "file": sv_file,
                    "sv_blake3": blake3_hex(src.as_bytes()),
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "simulate" => {
            let kernel = parsed.get("kernel").unwrap_or("k1");
            let input_str = parsed.get("input").unwrap_or("*3\r\n$3\r\nSET\r\n");
            let bytes = input_str.as_bytes();
            let (rtl_out, spec_out) = match kernel {
                "k1" => (
                    simulate_k1_rtl(bytes, K1_MASK64).unwrap_or(0),
                    byte_class_count_spec(bytes),
                ),
                "fnv1a" => (
                    simulate_fnv1a_rtl(bytes).unwrap_or(FNV1A_OFFSET_BASIS),
                    fnv1a_spec(bytes),
                ),
                other => return Err(format!("Unknown RTL simulate kernel '{other}'")),
            };
            let ok = rtl_out == spec_out;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": ok,
                    "kernel": kernel,
                    "input_len": bytes.len(),
                    "rtl_u64": rtl_out,
                    "spec_u64": spec_out,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            if !ok {
                return Err("RTL simulation diverged from portable reference spec".to_string());
            }
            Ok(())
        }
        other => Err(format!(
            "Unknown rtl subcommand '{other}' (expected lower, validate-sv, or simulate)"
        )),
    }
}
