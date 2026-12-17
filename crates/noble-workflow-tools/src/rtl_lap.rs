#![forbid(unsafe_code)]
//! Bidirectional Typed RTL-LAP AST -> Synthesizable IEEE 1364-2005 Verilog Emitter,
//! Structural Signature Roundtripper, and Live Yosys Formal Equivalence Verifier.
//!
//! Strictly `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `Deserialize` on
//! verification receipts/witnesses, zero raw Verilog string injection in core datapath ASTs.

use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::common::{validate_yosys_ident, validate_yosys_path, PrivateYosysScript};
use serde::Serialize;

pub const DEFAULT_YOSYS_BIN: &str = "yosys";
pub const RTL_LAP_HASH_DOMAIN: &str = "noble-rtl-lap/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RtlDir {
    Input,
    Output,
}

impl RtlDir {
    pub const fn as_verilog(self) -> &'static str {
        match self {
            RtlDir::Input => "input",
            RtlDir::Output => "output",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlPort {
    pub name: String,
    pub dir: RtlDir,
    pub width: u16,
    pub is_reg: bool,
}

impl RtlPort {
    pub fn input_wire(name: &str, width: u16) -> Self {
        Self {
            name: name.to_string(),
            dir: RtlDir::Input,
            width,
            is_reg: false,
        }
    }

    pub fn output_wire(name: &str, width: u16) -> Self {
        Self {
            name: name.to_string(),
            dir: RtlDir::Output,
            width,
            is_reg: false,
        }
    }

    pub fn output_reg(name: &str, width: u16) -> Self {
        Self {
            name: name.to_string(),
            dir: RtlDir::Output,
            width,
            is_reg: true,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlWire {
    pub name: String,
    pub width: u16,
    pub use_dsp: bool,
}

impl RtlWire {
    pub fn new(name: &str, width: u16) -> Self {
        Self {
            name: name.to_string(),
            width,
            use_dsp: false,
        }
    }

    pub fn dsp(name: &str, width: u16) -> Self {
        Self {
            name: name.to_string(),
            width,
            use_dsp: true,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlReg {
    pub name: String,
    pub width: u16,
    pub reset_val: u64,
}

impl RtlReg {
    pub fn new(name: &str, width: u16, reset_val: u64) -> Self {
        Self {
            name: name.to_string(),
            width,
            reset_val,
        }
    }
}

/// Strictly typed RTL expression AST. Zero raw Verilog string injection allowed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtlExpr {
    Ident(String),
    Const {
        width: u16,
        value: u64,
    },
    Slice {
        expr: Box<RtlExpr>,
        msb: u16,
        lsb: u16,
    },
    Concat(Vec<RtlExpr>),
    Add(Box<RtlExpr>, Box<RtlExpr>),
    Sub(Box<RtlExpr>, Box<RtlExpr>),
    Mul(Box<RtlExpr>, Box<RtlExpr>),
    BitXor(Box<RtlExpr>, Box<RtlExpr>),
    BitAnd(Box<RtlExpr>, Box<RtlExpr>),
    BitOr(Box<RtlExpr>, Box<RtlExpr>),
    LogicalAnd(Box<RtlExpr>, Box<RtlExpr>),
    Ge(Box<RtlExpr>, Box<RtlExpr>),
    Ternary {
        cond: Box<RtlExpr>,
        then_expr: Box<RtlExpr>,
        else_expr: Box<RtlExpr>,
    },
    Rotl32 {
        expr: Box<RtlExpr>,
        amount: u8,
    },
    Rotr32 {
        expr: Box<RtlExpr>,
        amount: u8,
    },
    CsaAdd3Sum(Box<RtlExpr>, Box<RtlExpr>, Box<RtlExpr>),
    CsaAdd3Carry(Box<RtlExpr>, Box<RtlExpr>, Box<RtlExpr>),
}

impl RtlExpr {
    pub fn id(name: &str) -> Self {
        Self::Ident(name.to_string())
    }

    pub fn lit(width: u16, value: u64) -> Self {
        Self::Const { width, value }
    }

    pub fn slice(expr: RtlExpr, msb: u16, lsb: u16) -> Self {
        Self::Slice {
            expr: Box::new(expr),
            msb,
            lsb,
        }
    }

    pub fn concat(items: Vec<RtlExpr>) -> Self {
        Self::Concat(items)
    }

    pub fn add(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::Add(Box::new(lhs), Box::new(rhs))
    }

    pub fn sub(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::Sub(Box::new(lhs), Box::new(rhs))
    }

    pub fn mul(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::Mul(Box::new(lhs), Box::new(rhs))
    }

    pub fn bit_xor(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::BitXor(Box::new(lhs), Box::new(rhs))
    }

    pub fn bit_and(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::BitAnd(Box::new(lhs), Box::new(rhs))
    }

    pub fn bit_or(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::BitOr(Box::new(lhs), Box::new(rhs))
    }

    pub fn logical_and(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::LogicalAnd(Box::new(lhs), Box::new(rhs))
    }

    pub fn ge(lhs: RtlExpr, rhs: RtlExpr) -> Self {
        Self::Ge(Box::new(lhs), Box::new(rhs))
    }

    pub fn ternary(cond: RtlExpr, then_expr: RtlExpr, else_expr: RtlExpr) -> Self {
        Self::Ternary {
            cond: Box::new(cond),
            then_expr: Box::new(then_expr),
            else_expr: Box::new(else_expr),
        }
    }

    pub fn rotl32(expr: RtlExpr, amount: u8) -> Self {
        Self::Rotl32 {
            expr: Box::new(expr),
            amount,
        }
    }

    pub fn rotr32(expr: RtlExpr, amount: u8) -> Self {
        Self::Rotr32 {
            expr: Box::new(expr),
            amount,
        }
    }

    pub fn csa_sum(a: RtlExpr, b: RtlExpr, c: RtlExpr) -> Self {
        Self::CsaAdd3Sum(Box::new(a), Box::new(b), Box::new(c))
    }

    pub fn csa_carry(a: RtlExpr, b: RtlExpr, c: RtlExpr) -> Self {
        Self::CsaAdd3Carry(Box::new(a), Box::new(b), Box::new(c))
    }
}

/// Strictly typed RTL statement AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtlStmt {
    Assign { target: String, expr: RtlExpr },
    NonBlocking { target: String, expr: RtlExpr },
    IfValid { cond: RtlExpr, body: Vec<RtlStmt> },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlPipelineMetadata {
    pub kernel_tag: String,
    pub latency_cycles: u32,
    pub ii_cycles: u32,
    pub lanes: u32,
    pub uses_dsp: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtlModule {
    pub name: String,
    pub metadata: RtlPipelineMetadata,
    pub ports: Vec<RtlPort>,
    pub wires: Vec<RtlWire>,
    pub regs: Vec<RtlReg>,
    pub comb_assigns: Vec<RtlStmt>,
    pub seq_stmts: Vec<RtlStmt>,
    pub seq_data_stmts: Vec<RtlStmt>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RtlStructuralSignature {
    pub module_name: String,
    pub rtl_blake3: String,
    pub metadata: RtlPipelineMetadata,
    pub ports: Vec<RtlPort>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EmittedRtlModule {
    pub module_name: String,
    pub rtl_blake3: String,
    pub verilog: String,
    pub signature: RtlStructuralSignature,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RoundtripVerification {
    pub module_name: String,
    pub rtl_blake3: String,
    pub port_count: usize,
    pub latency_cycles: u32,
    pub ii_cycles: u32,
    pub lanes: u32,
    pub uses_dsp: bool,
    pub roundtrip_exact: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct YosysEquivReceipt {
    pub kernel: String,
    pub gold_module: String,
    pub gate_module: String,
    pub proof_mode: String,
    pub gold_blake3: String,
    pub gate_blake3: String,
    pub equiv_verified: bool,
    pub proven_cells: u64,
    pub unproven_cells: u64,
    pub elapsed_ms: f64,
}

fn validate_ident(name: &str) -> Result<(), String> {
    const FORBIDDEN_KEYWORDS: &[&str] = &[
        "module",
        "endmodule",
        "input",
        "output",
        "wire",
        "reg",
        "assign",
        "always",
        "begin",
        "end",
        "if",
        "else",
        "case",
        "endcase",
        "localparam",
        "parameter",
    ];
    let bytes = name.as_bytes();
    if bytes.is_empty() {
        return Err("E_RTL_IDENT: empty identifier".to_string());
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return Err(format!(
            "E_RTL_IDENT: invalid leading char in identifier '{name}'"
        ));
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(format!(
            "E_RTL_IDENT: invalid characters in identifier '{name}'"
        ));
    }
    if FORBIDDEN_KEYWORDS.contains(&name) {
        return Err(format!(
            "E_RTL_IDENT: Verilog reserved keyword '{name}' forbidden as identifier"
        ));
    }
    Ok(())
}

fn validate_width(width: u16, label: &str) -> Result<(), String> {
    if width == 0 || width > 4096 {
        return Err(format!(
            "E_RTL_WIDTH: width {width} out of valid range [1, 4096] for '{label}'"
        ));
    }
    Ok(())
}

fn fmt_width_prefix(width: u16) -> String {
    if width == 1 {
        String::new()
    } else {
        format!("[{}:0] ", width - 1)
    }
}

fn emit_expr(expr: &RtlExpr) -> Result<String, String> {
    match expr {
        RtlExpr::Ident(name) => {
            validate_ident(name)?;
            Ok(name.clone())
        }
        RtlExpr::Const { width, value } => {
            validate_width(*width, "const")?;
            Ok(format!("{width}'d{value}"))
        }
        RtlExpr::Slice { expr, msb, lsb } => {
            if msb < lsb {
                return Err(format!("E_RTL_SLICE: msb {msb} < lsb {lsb}"));
            }
            match expr.as_ref() {
                RtlExpr::Ident(name) => {
                    validate_ident(name)?;
                    if msb == lsb {
                        Ok(format!("{name}[{msb}]"))
                    } else {
                        Ok(format!("{name}[{msb}:{lsb}]"))
                    }
                }
                other => Err(format!(
                    "E_RTL_SLICE: Verilog-2005 slice target must be an identifier, got {other:?}"
                )),
            }
        }
        RtlExpr::Concat(items) => {
            if items.is_empty() {
                return Err("E_RTL_CONCAT: empty concatenation".to_string());
            }
            let mut rendered = Vec::with_capacity(items.len());
            for item in items {
                rendered.push(emit_expr(item)?);
            }
            Ok(format!("{{{}}}", rendered.join(", ")))
        }
        RtlExpr::Add(a, b) => Ok(format!("({} + {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::Sub(a, b) => Ok(format!("({} - {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::Mul(a, b) => Ok(format!("({} * {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::BitXor(a, b) => Ok(format!("({} ^ {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::BitAnd(a, b) => Ok(format!("({} & {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::BitOr(a, b) => Ok(format!("({} | {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::LogicalAnd(a, b) => Ok(format!("({} && {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::Ge(a, b) => Ok(format!("({} >= {})", emit_expr(a)?, emit_expr(b)?)),
        RtlExpr::Ternary {
            cond,
            then_expr,
            else_expr,
        } => Ok(format!(
            "({} ? {} : {})",
            emit_expr(cond)?,
            emit_expr(then_expr)?,
            emit_expr(else_expr)?
        )),
        RtlExpr::Rotl32 { expr, amount } => {
            if *amount == 0 || *amount >= 32 {
                return Err(format!("E_RTL_ROTL32: amount {amount} must be in 1..31"));
            }
            let name = match expr.as_ref() {
                RtlExpr::Ident(n) => {
                    validate_ident(n)?;
                    n
                }
                other => {
                    return Err(format!(
                        "E_RTL_ROTL32: rotate target must be named wire/reg, got {other:?}"
                    ))
                }
            };
            let split = 32u16 - u16::from(*amount);
            Ok(format!("{{{name}[{}:0], {name}[31:{split}]}}", split - 1))
        }
        RtlExpr::Rotr32 { expr, amount } => {
            if *amount == 0 || *amount >= 32 {
                return Err(format!("E_RTL_ROTR32: amount {amount} must be in 1..31"));
            }
            let name = match expr.as_ref() {
                RtlExpr::Ident(n) => {
                    validate_ident(n)?;
                    n
                }
                other => {
                    return Err(format!(
                        "E_RTL_ROTR32: rotate target must be named wire/reg, got {other:?}"
                    ))
                }
            };
            let amt = u16::from(*amount);
            Ok(format!("{{{name}[{}:0], {name}[31:{amt}]}}", amt - 1))
        }
        RtlExpr::CsaAdd3Sum(a, b, c) => Ok(format!(
            "(({} ^ {}) ^ {})",
            emit_expr(a)?,
            emit_expr(b)?,
            emit_expr(c)?
        )),
        RtlExpr::CsaAdd3Carry(a, b, c) => {
            let na = match a.as_ref() {
                RtlExpr::Ident(n) => {
                    validate_ident(n)?;
                    n
                }
                other => {
                    return Err(format!("E_RTL_CSA: operand a must be ident, got {other:?}"))
                }
            };
            let nb = match b.as_ref() {
                RtlExpr::Ident(n) => {
                    validate_ident(n)?;
                    n
                }
                other => {
                    return Err(format!("E_RTL_CSA: operand b must be ident, got {other:?}"))
                }
            };
            let nc = match c.as_ref() {
                RtlExpr::Ident(n) => {
                    validate_ident(n)?;
                    n
                }
                other => {
                    return Err(format!("E_RTL_CSA: operand c must be ident, got {other:?}"))
                }
            };
            Ok(format!(
                "{{(({na}[30:0] & {nb}[30:0]) | ({na}[30:0] & {nc}[30:0]) | ({nb}[30:0] & {nc}[30:0])), 1'b0}}"
            ))
        }
    }
}

fn emit_seq_stmts(stmts: &[RtlStmt], indent: &str, out: &mut String) -> Result<(), String> {
    for stmt in stmts {
        match stmt {
            RtlStmt::Assign { target, .. } => {
                return Err(format!(
                    "E_RTL_SEQ: continuous assign to '{target}' not allowed inside sequential block"
                ));
            }
            RtlStmt::NonBlocking { target, expr } => {
                validate_ident(target)?;
                let rhs = emit_expr(expr)?;
                out.push_str(&format!("{indent}{target} <= {rhs};\n"));
            }
            RtlStmt::IfValid { cond, body } => {
                let c = emit_expr(cond)?;
                out.push_str(&format!("{indent}if ({c}) begin\n"));
                let child_indent = format!("{indent}    ");
                emit_seq_stmts(body, &child_indent, out)?;
                out.push_str(&format!("{indent}end\n"));
            }
        }
    }
    Ok(())
}

pub fn rtl_domain_blake3(verilog: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(RTL_LAP_HASH_DOMAIN.as_bytes());
    hasher.update(b"\0");
    hasher.update(verilog.as_bytes());
    hasher.finalize().to_hex().to_string()
}

impl RtlModule {
    pub fn emit_verilog(&self) -> Result<EmittedRtlModule, String> {
        validate_ident(&self.name)?;
        validate_ident(&self.metadata.kernel_tag)?;
        if self.ports.is_empty() {
            return Err(format!("E_RTL_PORTS: module '{}' has no ports", self.name));
        }

        let mut out = String::new();
        out.push_str(&format!(
            "// @noble-rtl-lap kernel={} latency={} ii={} lanes={} uses_dsp={}\n",
            self.metadata.kernel_tag,
            self.metadata.latency_cycles,
            self.metadata.ii_cycles,
            self.metadata.lanes,
            if self.metadata.uses_dsp { "true" } else { "false" }
        ));
        out.push_str(&format!("module {} (\n", self.name));

        for (idx, p) in self.ports.iter().enumerate() {
            validate_ident(&p.name)?;
            validate_width(p.width, &p.name)?;
            let kind = if p.is_reg { "reg" } else { "wire" };
            let wp = fmt_width_prefix(p.width);
            let comma = if idx + 1 < self.ports.len() { "," } else { "" };
            out.push_str(&format!(
                "    {} {} {}{}{}\n",
                p.dir.as_verilog(),
                kind,
                wp,
                p.name,
                comma
            ));
        }
        out.push_str(");\n");

        for w in &self.wires {
            validate_ident(&w.name)?;
            validate_width(w.width, &w.name)?;
            if w.use_dsp {
                out.push_str("    (* use_dsp = \"yes\" *)\n");
            }
            out.push_str(&format!("    wire {}{};\n", fmt_width_prefix(w.width), w.name));
        }

        for r in &self.regs {
            validate_ident(&r.name)?;
            validate_width(r.width, &r.name)?;
            out.push_str(&format!("    reg {}{};\n", fmt_width_prefix(r.width), r.name));
        }

        for stmt in &self.comb_assigns {
            match stmt {
                RtlStmt::Assign { target, expr } => {
                    validate_ident(target)?;
                    let rhs = emit_expr(expr)?;
                    out.push_str(&format!("    assign {target} = {rhs};\n"));
                }
                other => {
                    return Err(format!(
                        "E_RTL_COMB: only Assign allowed in comb_assigns, got {other:?}"
                    ));
                }
            }
        }

        if !self.seq_stmts.is_empty() {
            let mut ctrl_targets = Vec::new();
            for stmt in &self.seq_stmts {
                if let RtlStmt::NonBlocking { target, .. } = stmt {
                    ctrl_targets.push(target.as_str());
                }
            }
            out.push_str("    always @(posedge clk or negedge rst_n) begin\n");
            out.push_str("        if (!rst_n) begin\n");
            for r in &self.regs {
                if self.seq_data_stmts.is_empty() || ctrl_targets.contains(&r.name.as_str()) {
                    out.push_str(&format!(
                        "            {} <= {}'d{};\n",
                        r.name, r.width, r.reset_val
                    ));
                }
            }
            for p in &self.ports {
                if p.dir == RtlDir::Output
                    && p.is_reg
                    && (self.seq_data_stmts.is_empty() || ctrl_targets.contains(&p.name.as_str()))
                {
                    out.push_str(&format!("            {} <= {}'d0;\n", p.name, p.width));
                }
            }
            out.push_str("        end else begin\n");
            emit_seq_stmts(&self.seq_stmts, "            ", &mut out)?;
            out.push_str("        end\n");
            out.push_str("    end\n");
        }

        if !self.seq_data_stmts.is_empty() {
            out.push_str("    always @(posedge clk) begin\n");
            emit_seq_stmts(&self.seq_data_stmts, "        ", &mut out)?;
            out.push_str("    end\n");
        }

        out.push_str("endmodule\n");

        let rtl_blake3 = rtl_domain_blake3(&out);
        let signature = RtlStructuralSignature {
            module_name: self.name.clone(),
            rtl_blake3: rtl_blake3.clone(),
            metadata: self.metadata.clone(),
            ports: self.ports.clone(),
        };
        Ok(EmittedRtlModule {
            module_name: self.name.clone(),
            rtl_blake3,
            verilog: out,
            signature,
        })
    }
}

/// Bidirectional structural parser: parses emitted RTL-LAP Verilog back into
/// its exact `RtlStructuralSignature` (module name, metadata, typed port list, BLAKE3).
pub fn parse_rtl_signature(verilog: &str) -> Result<RtlStructuralSignature, String> {
    let mut lines = verilog.lines().peekable();
    let header = lines
        .next()
        .ok_or_else(|| "E_RTL_PARSE: empty Verilog input".to_string())?
        .trim();
    let meta_body = header
        .strip_prefix("// @noble-rtl-lap ")
        .ok_or_else(|| format!("E_RTL_PARSE: missing @noble-rtl-lap header: '{header}'"))?;

    let mut kernel_tag: Option<String> = None;
    let mut latency_cycles: Option<u32> = None;
    let mut ii_cycles: Option<u32> = None;
    let mut lanes: Option<u32> = None;
    let mut uses_dsp: Option<bool> = None;

    for tok in meta_body.split_whitespace() {
        let (k, v) = tok
            .split_once('=')
            .ok_or_else(|| format!("E_RTL_PARSE: malformed metadata token '{tok}'"))?;
        match k {
            "kernel" => {
                validate_ident(v)?;
                kernel_tag = Some(v.to_string());
            }
            "latency" => {
                latency_cycles = Some(
                    v.parse::<u32>()
                        .map_err(|_| format!("E_RTL_PARSE: bad latency '{v}'"))?,
                );
            }
            "ii" => {
                ii_cycles = Some(
                    v.parse::<u32>()
                        .map_err(|_| format!("E_RTL_PARSE: bad ii '{v}'"))?,
                );
            }
            "lanes" => {
                lanes = Some(
                    v.parse::<u32>()
                        .map_err(|_| format!("E_RTL_PARSE: bad lanes '{v}'"))?,
                );
            }
            "uses_dsp" => match v {
                "true" => uses_dsp = Some(true),
                "false" => uses_dsp = Some(false),
                other => return Err(format!("E_RTL_PARSE: bad uses_dsp '{other}'")),
            },
            other => return Err(format!("E_RTL_PARSE: unknown metadata key '{other}'")),
        }
    }

    let metadata = RtlPipelineMetadata {
        kernel_tag: kernel_tag.ok_or_else(|| "E_RTL_PARSE: missing kernel".to_string())?,
        latency_cycles: latency_cycles.ok_or_else(|| "E_RTL_PARSE: missing latency".to_string())?,
        ii_cycles: ii_cycles.ok_or_else(|| "E_RTL_PARSE: missing ii".to_string())?,
        lanes: lanes.ok_or_else(|| "E_RTL_PARSE: missing lanes".to_string())?,
        uses_dsp: uses_dsp.ok_or_else(|| "E_RTL_PARSE: missing uses_dsp".to_string())?,
    };

    let mod_line = lines
        .next()
        .ok_or_else(|| "E_RTL_PARSE: missing module header".to_string())?
        .trim();
    let mod_rest = mod_line
        .strip_prefix("module ")
        .and_then(|s| s.strip_suffix(" ("))
        .ok_or_else(|| format!("E_RTL_PARSE: malformed module header '{mod_line}'"))?;
    validate_ident(mod_rest)?;
    let module_name = mod_rest.to_string();

    let mut ports = Vec::new();
    let mut closed_header = false;
    for line in &mut lines {
        let trimmed = line.trim();
        if trimmed == ");" {
            closed_header = true;
            break;
        }
        let clean = trimmed.strip_suffix(',').unwrap_or(trimmed);
        let parts: Vec<&str> = clean.split_whitespace().collect();
        if parts.len() != 3 && parts.len() != 4 {
            return Err(format!("E_RTL_PARSE: malformed port line '{trimmed}'"));
        }
        let dir = match parts[0] {
            "input" => RtlDir::Input,
            "output" => RtlDir::Output,
            other => return Err(format!("E_RTL_PARSE: invalid port dir '{other}'")),
        };
        let is_reg = match parts[1] {
            "wire" => false,
            "reg" => true,
            other => return Err(format!("E_RTL_PARSE: invalid port kind '{other}'")),
        };
        let (width, name) = if parts.len() == 3 {
            (1u16, parts[2])
        } else {
            let range = parts[2]
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(":0]"))
                .ok_or_else(|| format!("E_RTL_PARSE: invalid width slice '{}'", parts[2]))?;
            let msb = range
                .parse::<u16>()
                .map_err(|_| format!("E_RTL_PARSE: invalid msb '{range}'"))?;
            let w = msb
                .checked_add(1)
                .ok_or_else(|| "E_RTL_PARSE: width overflow".to_string())?;
            validate_width(w, parts[3])?;
            (w, parts[3])
        };
        validate_ident(name)?;
        ports.push(RtlPort {
            name: name.to_string(),
            dir,
            width,
            is_reg,
        });
    }

    if !closed_header {
        return Err("E_RTL_PARSE: unterminated module port list".to_string());
    }

    let mut saw_endmodule = false;
    for line in lines {
        if line.trim() == "endmodule" {
            saw_endmodule = true;
        }
    }
    if !saw_endmodule {
        return Err("E_RTL_PARSE: missing endmodule terminator".to_string());
    }

    Ok(RtlStructuralSignature {
        module_name,
        rtl_blake3: rtl_domain_blake3(verilog),
        metadata,
        ports,
    })
}

pub fn verify_roundtrip(module: &RtlModule) -> Result<(EmittedRtlModule, RoundtripVerification), String> {
    let emitted = module.emit_verilog()?;
    let parsed = parse_rtl_signature(&emitted.verilog)?;
    if parsed != emitted.signature {
        return Err(format!(
            "E_RTL_ROUNDTRIP_MISMATCH ({}): emitted signature != parsed signature",
            module.name
        ));
    }
    let receipt = RoundtripVerification {
        module_name: emitted.module_name.clone(),
        rtl_blake3: emitted.rtl_blake3.clone(),
        port_count: emitted.signature.ports.len(),
        latency_cycles: emitted.signature.metadata.latency_cycles,
        ii_cycles: emitted.signature.metadata.ii_cycles,
        lanes: emitted.signature.metadata.lanes,
        uses_dsp: emitted.signature.metadata.uses_dsp,
        roundtrip_exact: true,
    };
    Ok((emitted, receipt))
}

// ============================================================================
// Typed Core Datapath AST Constructors (Zero Raw Verilog Strings!)
// ============================================================================

/// Combinational RFC 8439 §2.1 ChaCha20 Quarter-Round built strictly from typed AST.
pub fn build_chacha20_qr_step_module() -> RtlModule {
    RtlModule {
        name: "noble_chacha20_qr_step_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "chacha20_qr_step".to_string(),
            latency_cycles: 0,
            ii_cycles: 1,
            lanes: 1,
            uses_dsp: false,
        },
        ports: vec![
            RtlPort::input_wire("in_a", 32),
            RtlPort::input_wire("in_b", 32),
            RtlPort::input_wire("in_c", 32),
            RtlPort::input_wire("in_d", 32),
            RtlPort::output_wire("out_a", 32),
            RtlPort::output_wire("out_b", 32),
            RtlPort::output_wire("out_c", 32),
            RtlPort::output_wire("out_d", 32),
        ],
        wires: vec![
            RtlWire::new("s1_a", 32),
            RtlWire::new("s1_dx", 32),
            RtlWire::new("s1_d", 32),
            RtlWire::new("s2_c", 32),
            RtlWire::new("s2_bx", 32),
            RtlWire::new("s2_b", 32),
            RtlWire::new("s3_a", 32),
            RtlWire::new("s3_dx", 32),
            RtlWire::new("s3_d", 32),
            RtlWire::new("s4_c", 32),
            RtlWire::new("s4_bx", 32),
            RtlWire::new("s4_b", 32),
        ],
        regs: Vec::new(),
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_a".to_string(),
                expr: RtlExpr::add(RtlExpr::id("in_a"), RtlExpr::id("in_b")),
            },
            RtlStmt::Assign {
                target: "s1_dx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_d"), RtlExpr::id("s1_a")),
            },
            RtlStmt::Assign {
                target: "s1_d".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s1_dx"), 16),
            },
            RtlStmt::Assign {
                target: "s2_c".to_string(),
                expr: RtlExpr::add(RtlExpr::id("in_c"), RtlExpr::id("s1_d")),
            },
            RtlStmt::Assign {
                target: "s2_bx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_b"), RtlExpr::id("s2_c")),
            },
            RtlStmt::Assign {
                target: "s2_b".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s2_bx"), 12),
            },
            RtlStmt::Assign {
                target: "s3_a".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s1_a"), RtlExpr::id("s2_b")),
            },
            RtlStmt::Assign {
                target: "s3_dx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s1_d"), RtlExpr::id("s3_a")),
            },
            RtlStmt::Assign {
                target: "s3_d".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s3_dx"), 8),
            },
            RtlStmt::Assign {
                target: "s4_c".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s2_c"), RtlExpr::id("s3_d")),
            },
            RtlStmt::Assign {
                target: "s4_bx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s2_b"), RtlExpr::id("s4_c")),
            },
            RtlStmt::Assign {
                target: "s4_b".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s4_bx"), 7),
            },
            RtlStmt::Assign {
                target: "out_a".to_string(),
                expr: RtlExpr::id("s3_a"),
            },
            RtlStmt::Assign {
                target: "out_b".to_string(),
                expr: RtlExpr::id("s4_b"),
            },
            RtlStmt::Assign {
                target: "out_c".to_string(),
                expr: RtlExpr::id("s4_c"),
            },
            RtlStmt::Assign {
                target: "out_d".to_string(),
                expr: RtlExpr::id("s3_d"),
            },
        ],
        seq_stmts: Vec::new(),
        seq_data_stmts: Vec::new(),
    }
}

/// Pipelined 4-stage `II = 1` RFC 8439 §2.1 ChaCha20 QR lane built strictly from typed AST.
pub fn build_chacha20_qr_lane_module() -> RtlModule {
    RtlModule {
        name: "noble_chacha20_qr_lane_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "chacha20_qr_lane".to_string(),
            latency_cycles: 4,
            ii_cycles: 1,
            lanes: 8,
            uses_dsp: false,
        },
        ports: vec![
            RtlPort::input_wire("clk", 1),
            RtlPort::input_wire("rst_n", 1),
            RtlPort::input_wire("in_valid", 1),
            RtlPort::input_wire("in_last", 1),
            RtlPort::input_wire("in_a", 32),
            RtlPort::input_wire("in_b", 32),
            RtlPort::input_wire("in_c", 32),
            RtlPort::input_wire("in_d", 32),
            RtlPort::output_reg("out_valid", 1),
            RtlPort::output_reg("out_last", 1),
            RtlPort::output_reg("out_a", 32),
            RtlPort::output_reg("out_b", 32),
            RtlPort::output_reg("out_c", 32),
            RtlPort::output_reg("out_d", 32),
        ],
        wires: vec![
            RtlWire::new("s1_a_w", 32),
            RtlWire::new("s1_dx_w", 32),
            RtlWire::new("s1_d_w", 32),
            RtlWire::new("s2_c_w", 32),
            RtlWire::new("s2_bx_w", 32),
            RtlWire::new("s2_b_w", 32),
            RtlWire::new("s3_a_w", 32),
            RtlWire::new("s3_dx_w", 32),
            RtlWire::new("s3_d_w", 32),
            RtlWire::new("s4_c_w", 32),
            RtlWire::new("s4_bx_w", 32),
            RtlWire::new("s4_b_w", 32),
        ],
        regs: vec![
            RtlReg::new("s1_valid", 1, 0),
            RtlReg::new("s1_last", 1, 0),
            RtlReg::new("s1_a", 32, 0),
            RtlReg::new("s1_b", 32, 0),
            RtlReg::new("s1_c", 32, 0),
            RtlReg::new("s1_d", 32, 0),
            RtlReg::new("s2_valid", 1, 0),
            RtlReg::new("s2_last", 1, 0),
            RtlReg::new("s2_a", 32, 0),
            RtlReg::new("s2_b", 32, 0),
            RtlReg::new("s2_c", 32, 0),
            RtlReg::new("s2_d", 32, 0),
            RtlReg::new("s3_valid", 1, 0),
            RtlReg::new("s3_last", 1, 0),
            RtlReg::new("s3_a", 32, 0),
            RtlReg::new("s3_b", 32, 0),
            RtlReg::new("s3_c", 32, 0),
            RtlReg::new("s3_d", 32, 0),
        ],
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_a_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("in_a"), RtlExpr::id("in_b")),
            },
            RtlStmt::Assign {
                target: "s1_dx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_d"), RtlExpr::id("s1_a_w")),
            },
            RtlStmt::Assign {
                target: "s1_d_w".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s1_dx_w"), 16),
            },
            RtlStmt::Assign {
                target: "s2_c_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s1_c"), RtlExpr::id("s1_d")),
            },
            RtlStmt::Assign {
                target: "s2_bx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s1_b"), RtlExpr::id("s2_c_w")),
            },
            RtlStmt::Assign {
                target: "s2_b_w".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s2_bx_w"), 12),
            },
            RtlStmt::Assign {
                target: "s3_a_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s2_a"), RtlExpr::id("s2_b")),
            },
            RtlStmt::Assign {
                target: "s3_dx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s2_d"), RtlExpr::id("s3_a_w")),
            },
            RtlStmt::Assign {
                target: "s3_d_w".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s3_dx_w"), 8),
            },
            RtlStmt::Assign {
                target: "s4_c_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s3_c"), RtlExpr::id("s3_d")),
            },
            RtlStmt::Assign {
                target: "s4_bx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s3_b"), RtlExpr::id("s4_c_w")),
            },
            RtlStmt::Assign {
                target: "s4_b_w".to_string(),
                expr: RtlExpr::rotl32(RtlExpr::id("s4_bx_w"), 7),
            },
        ],
        seq_stmts: vec![
            RtlStmt::NonBlocking {
                target: "s1_valid".to_string(),
                expr: RtlExpr::id("in_valid"),
            },
            RtlStmt::NonBlocking {
                target: "s1_last".to_string(),
                expr: RtlExpr::logical_and(RtlExpr::id("in_valid"), RtlExpr::id("in_last")),
            },
            RtlStmt::NonBlocking {
                target: "s2_valid".to_string(),
                expr: RtlExpr::id("s1_valid"),
            },
            RtlStmt::NonBlocking {
                target: "s2_last".to_string(),
                expr: RtlExpr::logical_and(RtlExpr::id("s1_valid"), RtlExpr::id("s1_last")),
            },
            RtlStmt::NonBlocking {
                target: "s3_valid".to_string(),
                expr: RtlExpr::id("s2_valid"),
            },
            RtlStmt::NonBlocking {
                target: "s3_last".to_string(),
                expr: RtlExpr::logical_and(RtlExpr::id("s2_valid"), RtlExpr::id("s2_last")),
            },
            RtlStmt::NonBlocking {
                target: "out_valid".to_string(),
                expr: RtlExpr::id("s3_valid"),
            },
            RtlStmt::NonBlocking {
                target: "out_last".to_string(),
                expr: RtlExpr::logical_and(RtlExpr::id("s3_valid"), RtlExpr::id("s3_last")),
            },
        ],
        seq_data_stmts: vec![
            RtlStmt::NonBlocking { target: "s1_a".to_string(), expr: RtlExpr::id("s1_a_w") },
            RtlStmt::NonBlocking { target: "s1_b".to_string(), expr: RtlExpr::id("in_b") },
            RtlStmt::NonBlocking { target: "s1_c".to_string(), expr: RtlExpr::id("in_c") },
            RtlStmt::NonBlocking { target: "s1_d".to_string(), expr: RtlExpr::id("s1_d_w") },
            RtlStmt::NonBlocking { target: "s2_a".to_string(), expr: RtlExpr::id("s1_a") },
            RtlStmt::NonBlocking { target: "s2_b".to_string(), expr: RtlExpr::id("s2_b_w") },
            RtlStmt::NonBlocking { target: "s2_c".to_string(), expr: RtlExpr::id("s2_c_w") },
            RtlStmt::NonBlocking { target: "s2_d".to_string(), expr: RtlExpr::id("s1_d") },
            RtlStmt::NonBlocking { target: "s3_a".to_string(), expr: RtlExpr::id("s3_a_w") },
            RtlStmt::NonBlocking { target: "s3_b".to_string(), expr: RtlExpr::id("s2_b") },
            RtlStmt::NonBlocking { target: "s3_c".to_string(), expr: RtlExpr::id("s2_c") },
            RtlStmt::NonBlocking { target: "s3_d".to_string(), expr: RtlExpr::id("s3_d_w") },
            RtlStmt::NonBlocking { target: "out_a".to_string(), expr: RtlExpr::id("s3_a") },
            RtlStmt::NonBlocking { target: "out_b".to_string(), expr: RtlExpr::id("s4_b_w") },
            RtlStmt::NonBlocking { target: "out_c".to_string(), expr: RtlExpr::id("s4_c_w") },
            RtlStmt::NonBlocking { target: "out_d".to_string(), expr: RtlExpr::id("s3_d") },
        ],
    }
}

/// Combinational NIST FIPS 203 ML-KEM-1024 Montgomery NTT butterfly (`q = 3329`, `R = 2^16`)
/// built strictly from typed AST with DSP attribute on `s1_prod_w`.
pub fn build_mlkem_ntt_bf_step_module() -> RtlModule {
    RtlModule {
        name: "noble_mlkem_ntt_bf_step_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "mlkem_ntt_bf_step".to_string(),
            latency_cycles: 0,
            ii_cycles: 1,
            lanes: 1,
            uses_dsp: true,
        },
        ports: vec![
            RtlPort::input_wire("in_u", 12),
            RtlPort::input_wire("in_v", 12),
            RtlPort::input_wire("in_zeta", 12),
            RtlPort::output_wire("out_u", 12),
            RtlPort::output_wire("out_v", 12),
        ],
        wires: vec![
            RtlWire::dsp("s1_prod", 24),
            RtlWire::new("s2_m", 16),
            RtlWire::new("s3_mq", 28),
            RtlWire::new("s3_sum", 29),
            RtlWire::new("s3_traw", 13),
            RtlWire::new("s4_t_sub", 13),
            RtlWire::new("s4_t", 12),
            RtlWire::new("s5_add_raw", 13),
            RtlWire::new("s5_add_sub", 13),
            RtlWire::new("s5_u_plus_q", 13),
            RtlWire::new("s5_sub_wrap", 13),
        ],
        regs: Vec::new(),
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_prod".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("in_v")]),
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("in_zeta")]),
                ),
            },
            RtlStmt::Assign {
                target: "s2_m".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::slice(RtlExpr::id("s1_prod"), 15, 0),
                    RtlExpr::lit(16, 3327),
                ),
            },
            RtlStmt::Assign {
                target: "s3_mq".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("s2_m")]),
                    RtlExpr::lit(28, 3329),
                ),
            },
            RtlStmt::Assign {
                target: "s3_sum".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(5, 0), RtlExpr::id("s1_prod")]),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s3_mq")]),
                ),
            },
            RtlStmt::Assign {
                target: "s3_traw".to_string(),
                expr: RtlExpr::slice(RtlExpr::id("s3_sum"), 28, 16),
            },
            RtlStmt::Assign {
                target: "s4_t_sub".to_string(),
                expr: RtlExpr::sub(RtlExpr::id("s3_traw"), RtlExpr::lit(13, 3329)),
            },
            RtlStmt::Assign {
                target: "s4_t".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("s3_traw"), RtlExpr::lit(13, 3329)),
                    RtlExpr::slice(RtlExpr::id("s4_t_sub"), 11, 0),
                    RtlExpr::slice(RtlExpr::id("s3_traw"), 11, 0),
                ),
            },
            RtlStmt::Assign {
                target: "s5_add_raw".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("in_u")]),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_t")]),
                ),
            },
            RtlStmt::Assign {
                target: "s5_add_sub".to_string(),
                expr: RtlExpr::sub(RtlExpr::id("s5_add_raw"), RtlExpr::lit(13, 3329)),
            },
            RtlStmt::Assign {
                target: "out_u".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("s5_add_raw"), RtlExpr::lit(13, 3329)),
                    RtlExpr::slice(RtlExpr::id("s5_add_sub"), 11, 0),
                    RtlExpr::slice(RtlExpr::id("s5_add_raw"), 11, 0),
                ),
            },
            RtlStmt::Assign {
                target: "s5_u_plus_q".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("in_u")]),
                    RtlExpr::lit(13, 3329),
                ),
            },
            RtlStmt::Assign {
                target: "s5_sub_wrap".to_string(),
                expr: RtlExpr::sub(
                    RtlExpr::id("s5_u_plus_q"),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_t")]),
                ),
            },
            RtlStmt::Assign {
                target: "out_v".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("in_u"), RtlExpr::id("s4_t")),
                    RtlExpr::sub(RtlExpr::id("in_u"), RtlExpr::id("s4_t")),
                    RtlExpr::slice(RtlExpr::id("s5_sub_wrap"), 11, 0),
                ),
            },
        ],
        seq_stmts: Vec::new(),
        seq_data_stmts: Vec::new(),
    }
}

/// Pipelined 5-stage `II = 1` NIST FIPS 203 ML-KEM-1024 Montgomery NTT DSP butterfly.
pub fn build_mlkem_ntt_bf_dsp_module() -> RtlModule {
    RtlModule {
        name: "noble_mlkem_ntt_bf_dsp_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "mlkem_ntt_bf_dsp".to_string(),
            latency_cycles: 5,
            ii_cycles: 1,
            lanes: 4,
            uses_dsp: true,
        },
        ports: vec![
            RtlPort::input_wire("clk", 1),
            RtlPort::input_wire("rst_n", 1),
            RtlPort::input_wire("in_valid", 1),
            RtlPort::input_wire("in_last", 1),
            RtlPort::input_wire("in_u", 12),
            RtlPort::input_wire("in_v", 12),
            RtlPort::input_wire("in_zeta", 12),
            RtlPort::output_reg("out_valid", 1),
            RtlPort::output_reg("out_last", 1),
            RtlPort::output_reg("out_u", 12),
            RtlPort::output_reg("out_v", 12),
        ],
        wires: vec![
            RtlWire::dsp("s1_prod_w", 24),
            RtlWire::new("s2_m_w", 16),
            RtlWire::new("s3_mq_w", 28),
            RtlWire::new("s3_sum_w", 29),
            RtlWire::new("s3_traw_w", 13),
            RtlWire::new("s4_t_sub_w", 13),
            RtlWire::new("s4_t_w", 12),
            RtlWire::new("s5_add_raw_w", 13),
            RtlWire::new("s5_add_sub_w", 13),
            RtlWire::new("s5_out_u_w", 12),
            RtlWire::new("s5_u_plus_q_w", 13),
            RtlWire::new("s5_sub_wrap_w", 13),
            RtlWire::new("s5_out_v_w", 12),
        ],
        regs: vec![
            RtlReg::new("s1_valid", 1, 0),
            RtlReg::new("s1_last", 1, 0),
            RtlReg::new("s1_u", 12, 0),
            RtlReg::new("s1_prod", 24, 0),
            RtlReg::new("s2_valid", 1, 0),
            RtlReg::new("s2_last", 1, 0),
            RtlReg::new("s2_u", 12, 0),
            RtlReg::new("s2_prod", 24, 0),
            RtlReg::new("s2_m", 16, 0),
            RtlReg::new("s3_valid", 1, 0),
            RtlReg::new("s3_last", 1, 0),
            RtlReg::new("s3_u", 12, 0),
            RtlReg::new("s3_traw", 13, 0),
            RtlReg::new("s4_valid", 1, 0),
            RtlReg::new("s4_last", 1, 0),
            RtlReg::new("s4_u", 12, 0),
            RtlReg::new("s4_t", 12, 0),
        ],
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_prod_w".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("in_v")]),
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("in_zeta")]),
                ),
            },
            RtlStmt::Assign {
                target: "s2_m_w".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::slice(RtlExpr::id("s1_prod"), 15, 0),
                    RtlExpr::lit(16, 3327),
                ),
            },
            RtlStmt::Assign {
                target: "s3_mq_w".to_string(),
                expr: RtlExpr::mul(
                    RtlExpr::concat(vec![RtlExpr::lit(12, 0), RtlExpr::id("s2_m")]),
                    RtlExpr::lit(28, 3329),
                ),
            },
            RtlStmt::Assign {
                target: "s3_sum_w".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(5, 0), RtlExpr::id("s2_prod")]),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s3_mq_w")]),
                ),
            },
            RtlStmt::Assign {
                target: "s3_traw_w".to_string(),
                expr: RtlExpr::slice(RtlExpr::id("s3_sum_w"), 28, 16),
            },
            RtlStmt::Assign {
                target: "s4_t_sub_w".to_string(),
                expr: RtlExpr::sub(RtlExpr::id("s3_traw"), RtlExpr::lit(13, 3329)),
            },
            RtlStmt::Assign {
                target: "s4_t_w".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("s3_traw"), RtlExpr::lit(13, 3329)),
                    RtlExpr::slice(RtlExpr::id("s4_t_sub_w"), 11, 0),
                    RtlExpr::slice(RtlExpr::id("s3_traw"), 11, 0),
                ),
            },
            RtlStmt::Assign {
                target: "s5_add_raw_w".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_u")]),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_t")]),
                ),
            },
            RtlStmt::Assign {
                target: "s5_add_sub_w".to_string(),
                expr: RtlExpr::sub(RtlExpr::id("s5_add_raw_w"), RtlExpr::lit(13, 3329)),
            },
            RtlStmt::Assign {
                target: "s5_out_u_w".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("s5_add_raw_w"), RtlExpr::lit(13, 3329)),
                    RtlExpr::slice(RtlExpr::id("s5_add_sub_w"), 11, 0),
                    RtlExpr::slice(RtlExpr::id("s5_add_raw_w"), 11, 0),
                ),
            },
            RtlStmt::Assign {
                target: "s5_u_plus_q_w".to_string(),
                expr: RtlExpr::add(
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_u")]),
                    RtlExpr::lit(13, 3329),
                ),
            },
            RtlStmt::Assign {
                target: "s5_sub_wrap_w".to_string(),
                expr: RtlExpr::sub(
                    RtlExpr::id("s5_u_plus_q_w"),
                    RtlExpr::concat(vec![RtlExpr::lit(1, 0), RtlExpr::id("s4_t")]),
                ),
            },
            RtlStmt::Assign {
                target: "s5_out_v_w".to_string(),
                expr: RtlExpr::ternary(
                    RtlExpr::ge(RtlExpr::id("s4_u"), RtlExpr::id("s4_t")),
                    RtlExpr::sub(RtlExpr::id("s4_u"), RtlExpr::id("s4_t")),
                    RtlExpr::slice(RtlExpr::id("s5_sub_wrap_w"), 11, 0),
                ),
            },
        ],
        seq_stmts: vec![
            RtlStmt::NonBlocking { target: "s1_valid".to_string(), expr: RtlExpr::id("in_valid") },
            RtlStmt::NonBlocking { target: "s1_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("in_valid"), RtlExpr::id("in_last")) },
            RtlStmt::NonBlocking { target: "s2_valid".to_string(), expr: RtlExpr::id("s1_valid") },
            RtlStmt::NonBlocking { target: "s2_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s1_valid"), RtlExpr::id("s1_last")) },
            RtlStmt::NonBlocking { target: "s3_valid".to_string(), expr: RtlExpr::id("s2_valid") },
            RtlStmt::NonBlocking { target: "s3_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s2_valid"), RtlExpr::id("s2_last")) },
            RtlStmt::NonBlocking { target: "s4_valid".to_string(), expr: RtlExpr::id("s3_valid") },
            RtlStmt::NonBlocking { target: "s4_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s3_valid"), RtlExpr::id("s3_last")) },
            RtlStmt::NonBlocking { target: "out_valid".to_string(), expr: RtlExpr::id("s4_valid") },
            RtlStmt::NonBlocking { target: "out_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s4_valid"), RtlExpr::id("s4_last")) },
        ],
        seq_data_stmts: vec![
            RtlStmt::NonBlocking { target: "s1_u".to_string(), expr: RtlExpr::id("in_u") },
            RtlStmt::NonBlocking { target: "s1_prod".to_string(), expr: RtlExpr::id("s1_prod_w") },
            RtlStmt::NonBlocking { target: "s2_u".to_string(), expr: RtlExpr::id("s1_u") },
            RtlStmt::NonBlocking { target: "s2_prod".to_string(), expr: RtlExpr::id("s1_prod") },
            RtlStmt::NonBlocking { target: "s2_m".to_string(), expr: RtlExpr::id("s2_m_w") },
            RtlStmt::NonBlocking { target: "s3_u".to_string(), expr: RtlExpr::id("s2_u") },
            RtlStmt::NonBlocking { target: "s3_traw".to_string(), expr: RtlExpr::id("s3_traw_w") },
            RtlStmt::NonBlocking { target: "s4_u".to_string(), expr: RtlExpr::id("s3_u") },
            RtlStmt::NonBlocking { target: "s4_t".to_string(), expr: RtlExpr::id("s4_t_w") },
            RtlStmt::NonBlocking { target: "out_u".to_string(), expr: RtlExpr::id("s5_out_u_w") },
            RtlStmt::NonBlocking { target: "out_v".to_string(), expr: RtlExpr::id("s5_out_v_w") },
        ],
    }
}

/// Combinational BLAKE3 G-function built strictly from typed AST with 3-input CSA adders.
pub fn build_blake3_g_step_module() -> RtlModule {
    RtlModule {
        name: "noble_blake3_g_step_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "blake3_g_step".to_string(),
            latency_cycles: 0,
            ii_cycles: 1,
            lanes: 1,
            uses_dsp: false,
        },
        ports: vec![
            RtlPort::input_wire("in_a", 32),
            RtlPort::input_wire("in_b", 32),
            RtlPort::input_wire("in_c", 32),
            RtlPort::input_wire("in_d", 32),
            RtlPort::input_wire("in_mx", 32),
            RtlPort::input_wire("in_my", 32),
            RtlPort::output_wire("out_a", 32),
            RtlPort::output_wire("out_b", 32),
            RtlPort::output_wire("out_c", 32),
            RtlPort::output_wire("out_d", 32),
        ],
        wires: vec![
            RtlWire::new("s1_csa_sum", 32),
            RtlWire::new("s1_csa_cry", 32),
            RtlWire::new("s1_a", 32),
            RtlWire::new("s1_dx", 32),
            RtlWire::new("s1_d", 32),
            RtlWire::new("s2_c", 32),
            RtlWire::new("s2_bx", 32),
            RtlWire::new("s2_b", 32),
            RtlWire::new("s3_csa_sum", 32),
            RtlWire::new("s3_csa_cry", 32),
            RtlWire::new("s3_a", 32),
            RtlWire::new("s3_dx", 32),
            RtlWire::new("s3_d", 32),
            RtlWire::new("s4_c", 32),
            RtlWire::new("s4_bx", 32),
            RtlWire::new("s4_b", 32),
        ],
        regs: Vec::new(),
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_csa_sum".to_string(),
                expr: RtlExpr::csa_sum(
                    RtlExpr::id("in_a"),
                    RtlExpr::id("in_b"),
                    RtlExpr::id("in_mx"),
                ),
            },
            RtlStmt::Assign {
                target: "s1_csa_cry".to_string(),
                expr: RtlExpr::csa_carry(
                    RtlExpr::id("in_a"),
                    RtlExpr::id("in_b"),
                    RtlExpr::id("in_mx"),
                ),
            },
            RtlStmt::Assign {
                target: "s1_a".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s1_csa_sum"), RtlExpr::id("s1_csa_cry")),
            },
            RtlStmt::Assign {
                target: "s1_dx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_d"), RtlExpr::id("s1_a")),
            },
            RtlStmt::Assign {
                target: "s1_d".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s1_dx"), 16),
            },
            RtlStmt::Assign {
                target: "s2_c".to_string(),
                expr: RtlExpr::add(RtlExpr::id("in_c"), RtlExpr::id("s1_d")),
            },
            RtlStmt::Assign {
                target: "s2_bx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_b"), RtlExpr::id("s2_c")),
            },
            RtlStmt::Assign {
                target: "s2_b".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s2_bx"), 12),
            },
            RtlStmt::Assign {
                target: "s3_csa_sum".to_string(),
                expr: RtlExpr::csa_sum(
                    RtlExpr::id("s1_a"),
                    RtlExpr::id("s2_b"),
                    RtlExpr::id("in_my"),
                ),
            },
            RtlStmt::Assign {
                target: "s3_csa_cry".to_string(),
                expr: RtlExpr::csa_carry(
                    RtlExpr::id("s1_a"),
                    RtlExpr::id("s2_b"),
                    RtlExpr::id("in_my"),
                ),
            },
            RtlStmt::Assign {
                target: "s3_a".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s3_csa_sum"), RtlExpr::id("s3_csa_cry")),
            },
            RtlStmt::Assign {
                target: "s3_dx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s1_d"), RtlExpr::id("s3_a")),
            },
            RtlStmt::Assign {
                target: "s3_d".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s3_dx"), 8),
            },
            RtlStmt::Assign {
                target: "s4_c".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s2_c"), RtlExpr::id("s3_d")),
            },
            RtlStmt::Assign {
                target: "s4_bx".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s2_b"), RtlExpr::id("s4_c")),
            },
            RtlStmt::Assign {
                target: "s4_b".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s4_bx"), 7),
            },
            RtlStmt::Assign {
                target: "out_a".to_string(),
                expr: RtlExpr::id("s3_a"),
            },
            RtlStmt::Assign {
                target: "out_b".to_string(),
                expr: RtlExpr::id("s4_b"),
            },
            RtlStmt::Assign {
                target: "out_c".to_string(),
                expr: RtlExpr::id("s4_c"),
            },
            RtlStmt::Assign {
                target: "out_d".to_string(),
                expr: RtlExpr::id("s3_d"),
            },
        ],
        seq_stmts: Vec::new(),
        seq_data_stmts: Vec::new(),
    }
}

/// Pipelined 4-stage `II = 1` BLAKE3 G-function lane built strictly from typed AST.
pub fn build_blake3_g_lane_module() -> RtlModule {
    RtlModule {
        name: "noble_blake3_g_lane_lap".to_string(),
        metadata: RtlPipelineMetadata {
            kernel_tag: "blake3_g_lane".to_string(),
            latency_cycles: 4,
            ii_cycles: 1,
            lanes: 4,
            uses_dsp: false,
        },
        ports: vec![
            RtlPort::input_wire("clk", 1),
            RtlPort::input_wire("rst_n", 1),
            RtlPort::input_wire("in_valid", 1),
            RtlPort::input_wire("in_last", 1),
            RtlPort::input_wire("in_a", 32),
            RtlPort::input_wire("in_b", 32),
            RtlPort::input_wire("in_c", 32),
            RtlPort::input_wire("in_d", 32),
            RtlPort::input_wire("in_mx", 32),
            RtlPort::input_wire("in_my", 32),
            RtlPort::output_reg("out_valid", 1),
            RtlPort::output_reg("out_last", 1),
            RtlPort::output_reg("out_a", 32),
            RtlPort::output_reg("out_b", 32),
            RtlPort::output_reg("out_c", 32),
            RtlPort::output_reg("out_d", 32),
        ],
        wires: vec![
            RtlWire::new("s1_csa_sum_w", 32),
            RtlWire::new("s1_csa_cry_w", 32),
            RtlWire::new("s1_a_w", 32),
            RtlWire::new("s1_dx_w", 32),
            RtlWire::new("s1_d_w", 32),
            RtlWire::new("s2_c_w", 32),
            RtlWire::new("s2_bx_w", 32),
            RtlWire::new("s2_b_w", 32),
            RtlWire::new("s3_csa_sum_w", 32),
            RtlWire::new("s3_csa_cry_w", 32),
            RtlWire::new("s3_a_w", 32),
            RtlWire::new("s3_dx_w", 32),
            RtlWire::new("s3_d_w", 32),
            RtlWire::new("s4_c_w", 32),
            RtlWire::new("s4_bx_w", 32),
            RtlWire::new("s4_b_w", 32),
        ],
        regs: vec![
            RtlReg::new("s1_valid", 1, 0),
            RtlReg::new("s1_last", 1, 0),
            RtlReg::new("s1_a", 32, 0),
            RtlReg::new("s1_b", 32, 0),
            RtlReg::new("s1_c", 32, 0),
            RtlReg::new("s1_d", 32, 0),
            RtlReg::new("s1_my", 32, 0),
            RtlReg::new("s2_valid", 1, 0),
            RtlReg::new("s2_last", 1, 0),
            RtlReg::new("s2_a", 32, 0),
            RtlReg::new("s2_b", 32, 0),
            RtlReg::new("s2_c", 32, 0),
            RtlReg::new("s2_d", 32, 0),
            RtlReg::new("s2_my", 32, 0),
            RtlReg::new("s3_valid", 1, 0),
            RtlReg::new("s3_last", 1, 0),
            RtlReg::new("s3_a", 32, 0),
            RtlReg::new("s3_b", 32, 0),
            RtlReg::new("s3_c", 32, 0),
            RtlReg::new("s3_d", 32, 0),
        ],
        comb_assigns: vec![
            RtlStmt::Assign {
                target: "s1_csa_sum_w".to_string(),
                expr: RtlExpr::csa_sum(
                    RtlExpr::id("in_a"),
                    RtlExpr::id("in_b"),
                    RtlExpr::id("in_mx"),
                ),
            },
            RtlStmt::Assign {
                target: "s1_csa_cry_w".to_string(),
                expr: RtlExpr::csa_carry(
                    RtlExpr::id("in_a"),
                    RtlExpr::id("in_b"),
                    RtlExpr::id("in_mx"),
                ),
            },
            RtlStmt::Assign {
                target: "s1_a_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s1_csa_sum_w"), RtlExpr::id("s1_csa_cry_w")),
            },
            RtlStmt::Assign {
                target: "s1_dx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("in_d"), RtlExpr::id("s1_a_w")),
            },
            RtlStmt::Assign {
                target: "s1_d_w".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s1_dx_w"), 16),
            },
            RtlStmt::Assign {
                target: "s2_c_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s1_c"), RtlExpr::id("s1_d")),
            },
            RtlStmt::Assign {
                target: "s2_bx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s1_b"), RtlExpr::id("s2_c_w")),
            },
            RtlStmt::Assign {
                target: "s2_b_w".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s2_bx_w"), 12),
            },
            RtlStmt::Assign {
                target: "s3_csa_sum_w".to_string(),
                expr: RtlExpr::csa_sum(
                    RtlExpr::id("s2_a"),
                    RtlExpr::id("s2_b"),
                    RtlExpr::id("s2_my"),
                ),
            },
            RtlStmt::Assign {
                target: "s3_csa_cry_w".to_string(),
                expr: RtlExpr::csa_carry(
                    RtlExpr::id("s2_a"),
                    RtlExpr::id("s2_b"),
                    RtlExpr::id("s2_my"),
                ),
            },
            RtlStmt::Assign {
                target: "s3_a_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s3_csa_sum_w"), RtlExpr::id("s3_csa_cry_w")),
            },
            RtlStmt::Assign {
                target: "s3_dx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s2_d"), RtlExpr::id("s3_a_w")),
            },
            RtlStmt::Assign {
                target: "s3_d_w".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s3_dx_w"), 8),
            },
            RtlStmt::Assign {
                target: "s4_c_w".to_string(),
                expr: RtlExpr::add(RtlExpr::id("s3_c"), RtlExpr::id("s3_d")),
            },
            RtlStmt::Assign {
                target: "s4_bx_w".to_string(),
                expr: RtlExpr::bit_xor(RtlExpr::id("s3_b"), RtlExpr::id("s4_c_w")),
            },
            RtlStmt::Assign {
                target: "s4_b_w".to_string(),
                expr: RtlExpr::rotr32(RtlExpr::id("s4_bx_w"), 7),
            },
        ],
        seq_stmts: vec![
            RtlStmt::NonBlocking { target: "s1_valid".to_string(), expr: RtlExpr::id("in_valid") },
            RtlStmt::NonBlocking { target: "s1_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("in_valid"), RtlExpr::id("in_last")) },
            RtlStmt::NonBlocking { target: "s2_valid".to_string(), expr: RtlExpr::id("s1_valid") },
            RtlStmt::NonBlocking { target: "s2_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s1_valid"), RtlExpr::id("s1_last")) },
            RtlStmt::NonBlocking { target: "s3_valid".to_string(), expr: RtlExpr::id("s2_valid") },
            RtlStmt::NonBlocking { target: "s3_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s2_valid"), RtlExpr::id("s2_last")) },
            RtlStmt::NonBlocking { target: "out_valid".to_string(), expr: RtlExpr::id("s3_valid") },
            RtlStmt::NonBlocking { target: "out_last".to_string(), expr: RtlExpr::logical_and(RtlExpr::id("s3_valid"), RtlExpr::id("s3_last")) },
        ],
        seq_data_stmts: vec![
            RtlStmt::NonBlocking { target: "s1_a".to_string(), expr: RtlExpr::id("s1_a_w") },
            RtlStmt::NonBlocking { target: "s1_b".to_string(), expr: RtlExpr::id("in_b") },
            RtlStmt::NonBlocking { target: "s1_c".to_string(), expr: RtlExpr::id("in_c") },
            RtlStmt::NonBlocking { target: "s1_d".to_string(), expr: RtlExpr::id("s1_d_w") },
            RtlStmt::NonBlocking { target: "s1_my".to_string(), expr: RtlExpr::id("in_my") },
            RtlStmt::NonBlocking { target: "s2_a".to_string(), expr: RtlExpr::id("s1_a") },
            RtlStmt::NonBlocking { target: "s2_b".to_string(), expr: RtlExpr::id("s2_b_w") },
            RtlStmt::NonBlocking { target: "s2_c".to_string(), expr: RtlExpr::id("s2_c_w") },
            RtlStmt::NonBlocking { target: "s2_d".to_string(), expr: RtlExpr::id("s1_d") },
            RtlStmt::NonBlocking { target: "s2_my".to_string(), expr: RtlExpr::id("s1_my") },
            RtlStmt::NonBlocking { target: "s3_a".to_string(), expr: RtlExpr::id("s3_a_w") },
            RtlStmt::NonBlocking { target: "s3_b".to_string(), expr: RtlExpr::id("s2_b") },
            RtlStmt::NonBlocking { target: "s3_c".to_string(), expr: RtlExpr::id("s2_c") },
            RtlStmt::NonBlocking { target: "s3_d".to_string(), expr: RtlExpr::id("s3_d_w") },
            RtlStmt::NonBlocking { target: "out_a".to_string(), expr: RtlExpr::id("s3_a") },
            RtlStmt::NonBlocking { target: "out_b".to_string(), expr: RtlExpr::id("s4_b_w") },
            RtlStmt::NonBlocking { target: "out_c".to_string(), expr: RtlExpr::id("s4_c_w") },
            RtlStmt::NonBlocking { target: "out_d".to_string(), expr: RtlExpr::id("s3_d") },
        ],
    }
}

// ============================================================================
// Independent Golden Reference Verilog Specifications (Algebraically Distinct)
// ============================================================================

const GOLDEN_CHACHA20_QR_STEP_VERILOG: &str = r#"module gold_chacha20_qr_step (
    input  wire [31:0] in_a,
    input  wire [31:0] in_b,
    input  wire [31:0] in_c,
    input  wire [31:0] in_d,
    output wire [31:0] out_a,
    output wire [31:0] out_b,
    output wire [31:0] out_c,
    output wire [31:0] out_d
);
    wire [31:0] a1 = in_a + in_b;
    wire [31:0] d1x = in_d ^ a1;
    wire [31:0] d1 = (d1x << 16) | (d1x >> 16);

    wire [31:0] c1 = in_c + d1;
    wire [31:0] b1x = in_b ^ c1;
    wire [31:0] b1 = (b1x << 12) | (b1x >> 20);

    wire [31:0] a2 = a1 + b1;
    wire [31:0] d2x = d1 ^ a2;
    wire [31:0] d2 = (d2x << 8) | (d2x >> 24);

    wire [31:0] c2 = c1 + d2;
    wire [31:0] b2x = b1 ^ c2;
    wire [31:0] b2 = (b2x << 7) | (b2x >> 25);

    assign out_a = a2;
    assign out_b = b2;
    assign out_c = c2;
    assign out_d = d2;
endmodule
"#;

/// Independent shift-add prime decomposition golden spec for ML-KEM Montgomery NTT butterfly.
/// Uses `3327 = 4096 - 512 - 256 - 1` and `3329 = 2048 + 1024 + 256 + 1` instead of `*`.
/// Shares the `s1_prod` cutpoint name so Yosys proves `s1_prod` equivalence first and then
/// proves exact shift-add vs `* 3327` / `* 3329` Montgomery reduction + butterfly add/sub in <1s.
const GOLDEN_MLKEM_NTT_BF_STEP_VERILOG: &str = r#"module gold_mlkem_ntt_bf_step (
    input  wire [11:0] in_u,
    input  wire [11:0] in_v,
    input  wire [11:0] in_zeta,
    output wire [11:0] out_u,
    output wire [11:0] out_v
);
    wire [23:0] s1_prod = {12'd0, in_v} * {12'd0, in_zeta};
    wire [15:0] p_lo = s1_prod[15:0];
    wire [15:0] s2_m = (p_lo << 12) - (p_lo << 9) - (p_lo << 8) - p_lo;

    wire [27:0] m28 = {12'd0, s2_m};
    wire [27:0] s3_mq = (m28 << 11) + (m28 << 10) + (m28 << 8) + m28;
    wire [28:0] s3_sum = {5'd0, s1_prod} + {1'b0, s3_mq};
    wire [12:0] s3_traw = s3_sum[28:16];
    wire [11:0] s4_t = (s3_traw >= 13'd3329) ? (s3_traw - 13'd3329) : s3_traw[11:0];

    wire [12:0] sum = {1'b0, in_u} + {1'b0, s4_t};
    assign out_u = (sum >= 13'd3329) ? (sum - 13'd3329) : sum[11:0];
    assign out_v = (in_u >= s4_t) ? (in_u - s4_t) : ({1'b0, in_u} + 13'd3329 - {1'b0, s4_t});
endmodule
"#;

/// Independent naive 3-input add + shift-OR rotate golden spec for BLAKE3 G-function
/// (proves bit-exact equivalence against our 1-carry-chain CSA implementation!).
const GOLDEN_BLAKE3_G_STEP_VERILOG: &str = r#"module gold_blake3_g_step (
    input  wire [31:0] in_a,
    input  wire [31:0] in_b,
    input  wire [31:0] in_c,
    input  wire [31:0] in_d,
    input  wire [31:0] in_mx,
    input  wire [31:0] in_my,
    output wire [31:0] out_a,
    output wire [31:0] out_b,
    output wire [31:0] out_c,
    output wire [31:0] out_d
);
    wire [31:0] a1 = (in_a + in_b) + in_mx;
    wire [31:0] d1x = in_d ^ a1;
    wire [31:0] d1 = (d1x >> 16) | (d1x << 16);

    wire [31:0] c1 = in_c + d1;
    wire [31:0] b1x = in_b ^ c1;
    wire [31:0] b1 = (b1x >> 12) | (b1x << 20);

    wire [31:0] a2 = (a1 + b1) + in_my;
    wire [31:0] d2x = d1 ^ a2;
    wire [31:0] d2 = (d2x >> 8) | (d2x << 24);

    wire [31:0] c2 = c1 + d2;
    wire [31:0] b2x = b1 ^ c2;
    wire [31:0] b2 = (b2x >> 7) | (b2x << 25);

    assign out_a = a2;
    assign out_b = b2;
    assign out_c = c2;
    assign out_d = d2;
endmodule
"#;

fn parse_equiv_counts(stdout: &str) -> Result<(u64, u64), String> {
    let mut proven: Option<u64> = None;
    let mut unproven: Option<u64> = None;
    let mut saw_success = false;
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed == "Equivalence successfully proven!" {
            saw_success = true;
        }
        // Yosys 0.70 format: "Of those cells 128 are proven and 0 are unproven."
        if let Some(rest) = trimmed.strip_prefix("Of those cells ") {
            if let Some((p_part, u_part)) = rest.split_once(" are proven and ") {
                if let Some(u_num) = u_part.strip_suffix(" are unproven.") {
                    if let (Ok(p), Ok(u)) = (p_part.trim().parse::<u64>(), u_num.trim().parse::<u64>())
                    {
                        proven = Some(p);
                        unproven = Some(u);
                    }
                }
            }
        }
    }
    let p = proven.ok_or_else(|| {
        format!("E_YOSYS_EQUIV_PARSE: could not parse proven cell count from stdout:\n{stdout}")
    })?;
    let u = unproven.unwrap_or(1);
    if !saw_success || p == 0 || u != 0 {
        return Err(format!(
            "E_YOSYS_EQUIV_UNPROVEN: success={saw_success}, proven={p}, unproven={u}"
        ));
    }
    Ok((p, u))
}

pub fn run_yosys_equiv_pair(
    yosys_bin: &str,
    work_dir: &Path,
    kernel_label: &str,
    gold_path: &Path,
    gold_module: &str,
    gate_path: &Path,
    gate_module: &str,
    proof_mode: &str,
    seq_depth: Option<u32>,
) -> Result<YosysEquivReceipt, String> {
    let gold_module = validate_yosys_ident(gold_module, "gold_module")?;
    let gate_module = validate_yosys_ident(gate_module, "gate_module")?;
    let gold_canon = fs::canonicalize(gold_path)
        .map_err(|e| format!("E_YOSYS_CANON_GOLD: {e}"))?;
    let gate_canon = fs::canonicalize(gate_path)
        .map_err(|e| format!("E_YOSYS_CANON_GATE: {e}"))?;
    let gold_s = validate_yosys_path(&gold_canon, "gold")?;
    let gate_s = validate_yosys_path(&gate_canon, "gate")?;
    let gold_src = fs::read_to_string(gold_path)
        .map_err(|e| format!("E_YOSYS_READ_GOLD: {e}"))?;
    let gate_src = fs::read_to_string(gate_path)
        .map_err(|e| format!("E_YOSYS_READ_GATE: {e}"))?;

    let equiv_script = match seq_depth {
        Some(depth) => format!(
            "read_verilog {gold_s}\n\
             prep -top {gold_module}\n\
             flatten\n\
             opt\n\
             wreduce\n\
             async2sync\n\
             design -stash gold\n\
             read_verilog {gate_s}\n\
             prep -top {gate_module}\n\
             flatten\n\
             opt\n\
             wreduce\n\
             async2sync\n\
             design -stash gate\n\
             design -copy-from gold -as gold {gold_module}\n\
             design -copy-from gate -as gate {gate_module}\n\
             equiv_make gold gate equiv\n\
             prep -top equiv\n\
             simplemap t:$dff\n\
             opt_merge -share_all\n\
             opt_clean\n\
             equiv_struct\n\
             equiv_simple -seq {depth}\n\
             equiv_induct -seq {depth}\n\
             equiv_status -assert\n"
        ),
        None => format!(
            "read_verilog {gold_s}\n\
             prep -top {gold_module}\n\
             flatten\n\
             opt\n\
             wreduce\n\
             design -stash gold\n\
             read_verilog {gate_s}\n\
             prep -top {gate_module}\n\
             flatten\n\
             opt\n\
             wreduce\n\
             design -stash gate\n\
             design -copy-from gold -as gold {gold_module}\n\
             design -copy-from gate -as gate {gate_module}\n\
             equiv_make gold gate equiv\n\
             prep -top equiv\n\
             equiv_struct\n\
             equiv_simple -undef\n\
             equiv_status -assert\n"
        ),
    };
    let ys_guard = PrivateYosysScript::write("noble-yosys-equiv", &equiv_script)?;

    let t0 = Instant::now();
    let out = Command::new(yosys_bin)
        .current_dir(work_dir)
        .arg("-s")
        .arg(&ys_guard.script_path)
        .output()
        .map_err(|e| format!("E_YOSYS_EQUIV_EXEC ({kernel_label}): {e}"))?;
    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0;

    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    if !out.status.success() {
        return Err(format!(
            "E_YOSYS_EQUIV_FAIL ({kernel_label}): exit={:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            out.status.code()
        ));
    }
    let (proven_cells, unproven_cells) = parse_equiv_counts(&stdout)?;

    Ok(YosysEquivReceipt {
        kernel: kernel_label.to_string(),
        gold_module: gold_module.to_string(),
        gate_module: gate_module.to_string(),
        proof_mode: proof_mode.to_string(),
        gold_blake3: rtl_domain_blake3(&gold_src),
        gate_blake3: rtl_domain_blake3(&gate_src),
        equiv_verified: true,
        proven_cells,
        unproven_cells,
        elapsed_ms,
    })
}

#[derive(Clone, Debug, Serialize)]
pub struct RtlLapSuiteReceipt {
    pub status: String,
    pub roundtrip_verifications: Vec<RoundtripVerification>,
    pub yosys_equiv_receipts: Vec<YosysEquivReceipt>,
    pub all_roundtrips_exact: bool,
    pub all_yosys_equiv_verified: bool,
    pub total_proven_equiv_cells: u64,
}

/// Runs the complete Bidirectional Typed RTL-LAP roundtrip + Live Yosys formal equivalence suite:
///   1. Emits & structurally roundtrips all 6 typed RTL-LAP modules (3 combinational + 3 pipelined).
///   2. Proves combinational bit-exact equivalence (`equiv_make`/`equiv_simple`/`equiv_status -assert`)
///      against algebraically distinct golden Verilog specs for ChaCha20 QR, ML-KEM NTT, and BLAKE3 G.
///   3. Proves sequential pipeline equivalence (`equiv_make`/`equiv_simple -seq`/`equiv_induct`/`equiv_status -assert`)
///      between RTL-LAP emitted pipelined lanes and the synthesized `tools/noble-rtl/noble_spatial_crypto_rtl.v` lanes.
pub fn run_rtl_lap_and_yosys_equiv_suite(
    yosys_bin: &str,
    spatial_rtl_path: &Path,
    work_dir: &Path,
) -> Result<RtlLapSuiteReceipt, String> {
    fs::create_dir_all(work_dir).map_err(|e| format!("E_RTL_LAP_MKDIR: {e}"))?;

    let cc_step = build_chacha20_qr_step_module();
    let ntt_step = build_mlkem_ntt_bf_step_module();
    let b3_step = build_blake3_g_step_module();
    let cc_lane = build_chacha20_qr_lane_module();
    let ntt_lane = build_mlkem_ntt_bf_dsp_module();
    let b3_lane = build_blake3_g_lane_module();

    let (cc_step_em, cc_step_rt) = verify_roundtrip(&cc_step)?;
    let (ntt_step_em, ntt_step_rt) = verify_roundtrip(&ntt_step)?;
    let (b3_step_em, b3_step_rt) = verify_roundtrip(&b3_step)?;
    let (cc_lane_em, cc_lane_rt) = verify_roundtrip(&cc_lane)?;
    let (ntt_lane_em, ntt_lane_rt) = verify_roundtrip(&ntt_lane)?;
    let (b3_lane_em, b3_lane_rt) = verify_roundtrip(&b3_lane)?;

    let write_v = |name: &str, body: &str| -> Result<std::path::PathBuf, String> {
        let p = work_dir.join(name);
        fs::write(&p, body).map_err(|e| format!("E_RTL_LAP_WRITE ({name}): {e}"))?;
        Ok(p)
    };

    let cc_gold_p = write_v("gold_chacha20_qr_step.v", GOLDEN_CHACHA20_QR_STEP_VERILOG)?;
    let ntt_gold_p = write_v("gold_mlkem_ntt_bf_step.v", GOLDEN_MLKEM_NTT_BF_STEP_VERILOG)?;
    let b3_gold_p = write_v("gold_blake3_g_step.v", GOLDEN_BLAKE3_G_STEP_VERILOG)?;

    let cc_step_p = write_v("gate_chacha20_qr_step_lap.v", &cc_step_em.verilog)?;
    let ntt_step_p = write_v("gate_mlkem_ntt_bf_step_lap.v", &ntt_step_em.verilog)?;
    let b3_step_p = write_v("gate_blake3_g_step_lap.v", &b3_step_em.verilog)?;

    let cc_lane_p = write_v("gate_chacha20_qr_lane_lap.v", &cc_lane_em.verilog)?;
    let ntt_lane_p = write_v("gate_mlkem_ntt_bf_dsp_lap.v", &ntt_lane_em.verilog)?;
    let b3_lane_p = write_v("gate_blake3_g_lane_lap.v", &b3_lane_em.verilog)?;

    let mut equiv_receipts = Vec::with_capacity(6);
    // 3 Combinational datapath proofs against algebraically distinct golden specs
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "chacha20_qr_comb_vs_shift_or_gold",
        &cc_gold_p,
        "gold_chacha20_qr_step",
        &cc_step_p,
        &cc_step_em.module_name,
        "combinational_equiv_simple",
        None,
    )?);
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "mlkem_ntt_bf_comb_vs_shift_add_gold",
        &ntt_gold_p,
        "gold_mlkem_ntt_bf_step",
        &ntt_step_p,
        &ntt_step_em.module_name,
        "combinational_equiv_simple",
        None,
    )?);
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "blake3_g_csa_comb_vs_naive_add3_gold",
        &b3_gold_p,
        "gold_blake3_g_step",
        &b3_step_p,
        &b3_step_em.module_name,
        "combinational_equiv_simple",
        None,
    )?);

    // 3 Sequential pipeline equivalence proofs linking RTL-LAP lanes to synthesized hardware RTL
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "chacha20_qr_lane_seq_vs_synthesized_rtl",
        spatial_rtl_path,
        "noble_chacha20_qr_lane",
        &cc_lane_p,
        &cc_lane_em.module_name,
        "sequential_equiv_simple_induct_seq5",
        Some(5),
    )?);
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "mlkem_ntt_bf_dsp_seq_vs_synthesized_rtl",
        spatial_rtl_path,
        "noble_mlkem_ntt_bf_dsp",
        &ntt_lane_p,
        &ntt_lane_em.module_name,
        "sequential_equiv_simple_induct_seq6",
        Some(6),
    )?);
    equiv_receipts.push(run_yosys_equiv_pair(
        yosys_bin,
        work_dir,
        "blake3_g_lane_seq_vs_synthesized_rtl",
        spatial_rtl_path,
        "noble_blake3_g_lane",
        &b3_lane_p,
        &b3_lane_em.module_name,
        "sequential_equiv_simple_induct_seq5",
        Some(5),
    )?);

    let total_proven = equiv_receipts.iter().map(|r| r.proven_cells).sum();
    let roundtrip_verifications = vec![
        cc_step_rt,
        ntt_step_rt,
        b3_step_rt,
        cc_lane_rt,
        ntt_lane_rt,
        b3_lane_rt,
    ];
    let all_rt = roundtrip_verifications.iter().all(|r| r.roundtrip_exact);
    let all_eq = equiv_receipts
        .iter()
        .all(|r| r.equiv_verified && r.unproven_cells == 0);

    Ok(RtlLapSuiteReceipt {
        status: if all_rt && all_eq {
            "PASS".to_string()
        } else {
            "FAIL".to_string()
        },
        roundtrip_verifications,
        yosys_equiv_receipts: equiv_receipts,
        all_roundtrips_exact: all_rt,
        all_yosys_equiv_verified: all_eq,
        total_proven_equiv_cells: total_proven,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rtl_lap_all_modules_roundtrip_exact() {
        let modules = [
            build_chacha20_qr_step_module(),
            build_chacha20_qr_lane_module(),
            build_mlkem_ntt_bf_step_module(),
            build_mlkem_ntt_bf_dsp_module(),
            build_blake3_g_step_module(),
            build_blake3_g_lane_module(),
        ];
        for m in &modules {
            let (emitted, rt) = verify_roundtrip(m).expect("roundtrip must pass");
            assert!(rt.roundtrip_exact);
            assert_eq!(emitted.module_name, m.name);
            assert_eq!(emitted.signature.ports, m.ports);
            assert_eq!(emitted.signature.metadata, m.metadata);
        }
    }

    #[test]
    fn rtl_lap_rejects_raw_injection_identifiers() {
        let mut bad = build_chacha20_qr_step_module();
        bad.ports[0].name = "in_a; assign out_a = 32'd0; //".to_string();
        let err = bad.emit_verilog().expect_err("must reject injection");
        assert!(err.contains("E_RTL_IDENT"));
    }
}
