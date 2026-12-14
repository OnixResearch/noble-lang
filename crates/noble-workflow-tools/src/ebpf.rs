#![forbid(unsafe_code)]
//! Untrusted Noble-SSA -> `EM_BPF` (`e_machine = 247`) ELF64 Compiler, Verifier & VM.
//!
//! Ports `tools/noble-ebpf/ebpf-lower.mjs`.
//! - Strictly fail-closed on unguarded loads (`E_EBPF_UNGUARDED_LOAD`), out-of-range shifts/masks
//!   (`E_EBPF_INVALID_SHIFT_OR_MASK`), unreachable statements after `ret`
//!   (`E_EBPF_UNREACHABLE_AFTER_RET`), and signed 16-bit jump offset overflow.
//! - Emits relocatable `EM_BPF` ELF64 object (`.o`) with `xdp` + `license` (`"GPL\0"`) +
//!   `.symtab`/`.strtab`/`.shstrtab`.
//! - NEVER fabricates a verified `impl_cert` (always marks `verified: false`,
//!   `trust_role: "untrusted_compiler_candidate"`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use serde::Serialize;
use serde_json::json;

use crate::common::{blake3_hex, ParsedArgs};

pub const MAX_STACK_BYTES: usize = 512;
pub const NUM_REGS: usize = 11;
pub const EM_BPF: u16 = 247;
pub const ET_REL: u16 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum XdpVerdict {
    Aborted = 0,
    Drop = 1,
    Pass = 2,
    Tx = 3,
}

impl XdpVerdict {
    fn parse(tok: &str) -> Result<Self, String> {
        match tok.trim() {
            "xdp_aborted" => Ok(Self::Aborted),
            "xdp_drop" => Ok(Self::Drop),
            "xdp_pass" => Ok(Self::Pass),
            "xdp_tx" => Ok(Self::Tx),
            other => Err(format!("Unknown XDP verdict: '{other}'")),
        }
    }

    pub const fn code(self) -> i32 {
        self as i32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum LoadWidth {
    U8,
    U16,
    U32,
    U64,
}

impl LoadWidth {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "u8" => Ok(Self::U8),
            "u16" => Ok(Self::U16),
            "u32" => Ok(Self::U32),
            "u64" => Ok(Self::U64),
            other => Err(format!("Invalid load width '{other}'")),
        }
    }

    pub const fn bytes(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    const fn ldx_opcode(self) -> u8 {
        match self {
            Self::U8 => 0x71,
            Self::U16 => 0x69,
            Self::U32 => 0x61,
            Self::U64 => 0x79,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum JmpCmp {
    Eq,
    Ne,
    Gt,
    Ge,
    Lt,
    Le,
    Jset,
}

impl JmpCmp {
    fn parse(op: &str) -> Result<Self, String> {
        match op {
            "==" => Ok(Self::Eq),
            "!=" => Ok(Self::Ne),
            ">" => Ok(Self::Gt),
            ">=" => Ok(Self::Ge),
            "<" => Ok(Self::Lt),
            "<=" => Ok(Self::Le),
            "&" => Ok(Self::Jset),
            other => Err(format!("Unsupported comparison operator: '{other}'")),
        }
    }

    const fn jmp_imm_opcode(self) -> u8 {
        match self {
            Self::Eq => 0x15,
            Self::Gt => 0x25,
            Self::Ge => 0x35,
            Self::Jset => 0x45,
            Self::Ne => 0x55,
            Self::Lt => 0xa5,
            Self::Le => 0xb5,
        }
    }

    const fn jmp_reg_opcode(self) -> u8 {
        match self {
            Self::Eq => 0x1d,
            Self::Gt => 0x2d,
            Self::Ge => 0x3d,
            Self::Jset => 0x4d,
            Self::Ne => 0x5d,
            Self::Lt => 0xad,
            Self::Le => 0xbd,
        }
    }

    const fn eval(self, lhs: u64, rhs: u64) -> bool {
        match self {
            Self::Eq => lhs == rhs,
            Self::Ne => lhs != rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Jset => (lhs & rhs) != 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum XdpExpr {
    LoadBe { width: LoadWidth, off: u16 },
    AndImm { expr: Box<XdpExpr>, mask: i32 },
    RshImm { expr: Box<XdpExpr>, shift: u8 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum XdpProg {
    Ret {
        verdict: XdpVerdict,
    },
    GuardLen {
        min_len: u16,
        on_short: XdpVerdict,
        next: Box<XdpProg>,
    },
    BranchCmp {
        expr: XdpExpr,
        cmp: JmpCmp,
        imm: i32,
        on_true: Box<XdpProg>,
        on_false: Box<XdpProg>,
    },
}

#[derive(Clone, Debug)]
pub struct ParsedXdp {
    pub func_name: String,
    pub prog: XdpProg,
}

fn parse_i64_lit(tok: &str) -> Result<i64, String> {
    let s = tok.trim();
    if let Some(neg) = s.strip_prefix('-') {
        let abs = if let Some(hex) = neg.strip_prefix("0x").or_else(|| neg.strip_prefix("0X")) {
            i64::from_str_radix(hex, 16)
        } else {
            neg.parse::<i64>()
        }
        .map_err(|_| format!("Invalid integer literal: '{tok}'"))?;
        Ok(-abs)
    } else if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).map_err(|_| format!("Invalid integer literal: '{tok}'"))
    } else {
        s.parse::<i64>()
            .map_err(|_| format!("Invalid integer literal: '{tok}'"))
    }
}

fn parse_block(
    lines: &[String],
    start_idx: usize,
    env: &BTreeMap<String, XdpExpr>,
    proven_len: usize,
) -> Result<(XdpProg, usize), String> {
    let mut local_env = env.clone();
    let mut idx = start_idx;

    while idx < lines.len() {
        let line = &lines[idx];

        if let Some(v_tok) = line.strip_prefix("ret ") {
            if idx + 1 < lines.len() {
                return Err(format!(
                    "E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement after ret: '{}'",
                    lines[idx + 1]
                ));
            }
            return Ok((
                XdpProg::Ret {
                    verdict: XdpVerdict::parse(v_tok)?,
                },
                idx + 1,
            ));
        }

        if let Some(rest) = line.strip_prefix("pkt.guard_len ") {
            let (len_tok, after_comma) = rest
                .split_once(',')
                .ok_or_else(|| format!("Malformed pkt.guard_len: '{line}'"))?;
            let on_short_tok = after_comma
                .trim()
                .strip_prefix("on_short ")
                .ok_or_else(|| format!("Malformed pkt.guard_len on_short: '{line}'"))?;
            let min_i64 = parse_i64_lit(len_tok)?;
            if !(0..=65535).contains(&min_i64) {
                return Err(format!("Invalid pkt.guard_len bound: {min_i64}"));
            }
            let min_len = min_i64 as u16;
            let on_short = XdpVerdict::parse(on_short_tok)?;
            let (next_prog, next_idx) =
                parse_block(lines, idx + 1, &local_env, proven_len.max(usize::from(min_len)))?;
            return Ok((
                XdpProg::GuardLen {
                    min_len,
                    on_short,
                    next: Box::new(next_prog),
                },
                next_idx,
            ));
        }

        if line.starts_with('%') {
            let (dst_raw, rhs_raw) = line
                .split_once('=')
                .ok_or_else(|| format!("Unrecognized .nssa XDP statement: '{line}'"))?;
            let dst = dst_raw
                .trim()
                .strip_prefix('%')
                .ok_or_else(|| format!("Bad SSA dst '{dst_raw}'"))?
                .to_string();
            let rhs = rhs_raw.trim();

            if let Some(after_load) = rhs.strip_prefix("pkt.load_be.") {
                let mut parts = after_load.split_whitespace();
                let w_str = parts
                    .next()
                    .ok_or_else(|| format!("Missing width in '{line}'"))?;
                let off_str = parts
                    .next()
                    .ok_or_else(|| format!("Missing offset in '{line}'"))?;
                let width = LoadWidth::parse(w_str)?;
                let off_i64 = parse_i64_lit(off_str)?;
                if !(0..32768).contains(&off_i64) || (off_i64 as usize) + width.bytes() > proven_len
                {
                    return Err(format!(
                        "E_EBPF_UNGUARDED_LOAD: textual load %{dst} = pkt.load_be.{w_str} {off_i64} exceeds proven_len={proven_len}"
                    ));
                }
                local_env.insert(
                    dst,
                    XdpExpr::LoadBe {
                        width,
                        off: off_i64 as u16,
                    },
                );
                idx += 1;
                continue;
            }

            if let Some(after_rsh) = rhs.strip_prefix("u64.rsh ") {
                let (src_tok, imm_tok) = after_rsh
                    .split_once(',')
                    .ok_or_else(|| format!("Bad u64.rsh '{line}'"))?;
                let src = src_tok
                    .trim()
                    .strip_prefix('%')
                    .ok_or_else(|| format!("Bad SSA src '{src_tok}'"))?;
                let src_expr = local_env
                    .get(src)
                    .ok_or_else(|| format!("Undefined SSA value %{src}"))?
                    .clone();
                let shift = parse_i64_lit(imm_tok)?;
                if !(0..64).contains(&shift) {
                    return Err(format!(
                        "E_EBPF_INVALID_SHIFT_OR_MASK: u64.rsh shift {shift} outside [0, 63]"
                    ));
                }
                local_env.insert(
                    dst,
                    XdpExpr::RshImm {
                        expr: Box::new(src_expr),
                        shift: shift as u8,
                    },
                );
                idx += 1;
                continue;
            }

            if let Some(after_and) = rhs.strip_prefix("u64.and ") {
                let (src_tok, imm_tok) = after_and
                    .split_once(',')
                    .ok_or_else(|| format!("Bad u64.and '{line}'"))?;
                let src = src_tok
                    .trim()
                    .strip_prefix('%')
                    .ok_or_else(|| format!("Bad SSA src '{src_tok}'"))?;
                let src_expr = local_env
                    .get(src)
                    .ok_or_else(|| format!("Undefined SSA value %{src}"))?
                    .clone();
                let mask = parse_i64_lit(imm_tok)?;
                if !(0..=i64::from(i32::MAX)).contains(&mask) {
                    return Err(format!(
                        "E_EBPF_INVALID_SHIFT_OR_MASK: u64.and mask {mask} outside [0, 2147483647]"
                    ));
                }
                local_env.insert(
                    dst,
                    XdpExpr::AndImm {
                        expr: Box::new(src_expr),
                        mask: mask as i32,
                    },
                );
                idx += 1;
                continue;
            }
        }

        if let Some(after_if) = line.strip_prefix("if ") {
            let cond_str = after_if
                .trim()
                .strip_suffix('{')
                .ok_or_else(|| format!("Malformed if header: '{line}'"))?
                .trim();
            let toks: Vec<&str> = cond_str.split_whitespace().collect();
            if toks.len() != 3 {
                return Err(format!("Malformed if condition: '{line}'"));
            }
            let lhs_name = toks[0]
                .strip_prefix('%')
                .ok_or_else(|| format!("Expected %var in if condition: '{line}'"))?;
            let expr = local_env
                .get(lhs_name)
                .ok_or_else(|| format!("Undefined SSA value %{lhs_name}"))?
                .clone();
            let cmp = JmpCmp::parse(toks[1])?;
            let imm_i64 = parse_i64_lit(toks[2])?;
            if !(0..=i64::from(i32::MAX)).contains(&imm_i64) {
                return Err(format!("If immediate out of range: {imm_i64}"));
            }

            let mut depth = 1usize;
            let mut close_idx = idx + 1;
            while close_idx < lines.len() && depth > 0 {
                let cur = &lines[close_idx];
                if cur.starts_with('}') {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    if cur.ends_with('{') {
                        depth += 1;
                    }
                } else if cur.ends_with('{') {
                    depth += 1;
                }
                close_idx += 1;
            }
            if depth != 0 || close_idx >= lines.len() {
                return Err(format!("Unclosed if block at line: '{line}'"));
            }
            let close_line = &lines[close_idx];
            let is_else = close_line.starts_with('}')
                && close_line.contains("else")
                && close_line.ends_with('{');
            if close_line != "}" && !is_else {
                return Err(format!("Invalid closing brace line: '{close_line}'"));
            }

            let then_slice = &lines[idx + 1..close_idx];
            let (then_prog, then_consumed) = parse_block(then_slice, 0, &local_env, proven_len)?;
            if then_consumed != then_slice.len() {
                return Err(format!(
                    "E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement in then block: '{}'",
                    then_slice[then_consumed]
                ));
            }

            if is_else {
                let mut e_depth = 1usize;
                let mut e_close = close_idx + 1;
                while e_close < lines.len() && e_depth > 0 {
                    let cur = &lines[e_close];
                    if cur.starts_with('}') {
                        e_depth -= 1;
                        if e_depth == 0 {
                            break;
                        }
                        if cur.ends_with('{') {
                            e_depth += 1;
                        }
                    } else if cur.ends_with('{') {
                        e_depth += 1;
                    }
                    e_close += 1;
                }
                if e_depth != 0 || e_close >= lines.len() || lines[e_close] != "}" {
                    return Err("Unclosed else block".to_string());
                }
                if e_close + 1 < lines.len() {
                    return Err(format!(
                        "E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement after if/else: '{}'",
                        lines[e_close + 1]
                    ));
                }
                let else_slice = &lines[close_idx + 1..e_close];
                let (else_prog, else_consumed) =
                    parse_block(else_slice, 0, &local_env, proven_len)?;
                if else_consumed != else_slice.len() {
                    return Err("E_EBPF_UNREACHABLE_AFTER_RET: unreachable in else".to_string());
                }
                return Ok((
                    XdpProg::BranchCmp {
                        expr,
                        cmp,
                        imm: imm_i64 as i32,
                        on_true: Box::new(then_prog),
                        on_false: Box::new(else_prog),
                    },
                    e_close + 1,
                ));
            } else {
                let (false_prog, false_consumed) =
                    parse_block(lines, close_idx + 1, &local_env, proven_len)?;
                if false_consumed != lines.len() {
                    return Err(
                        "E_EBPF_UNREACHABLE_AFTER_RET: unreachable after if fallthrough"
                            .to_string(),
                    );
                }
                return Ok((
                    XdpProg::BranchCmp {
                        expr,
                        cmp,
                        imm: imm_i64 as i32,
                        on_true: Box::new(then_prog),
                        on_false: Box::new(false_prog),
                    },
                    false_consumed,
                ));
            }
        }

        return Err(format!("Unrecognized .nssa XDP statement: '{line}'"));
    }

    Err("XDP block terminated without `ret <verdict>`".to_string())
}

pub fn parse_nssa_xdp_source(source: &str) -> Result<ParsedXdp, String> {
    let raw_lines: Vec<String> = source
        .lines()
        .map(|l| l.split("//").next().unwrap_or("").trim().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    if raw_lines.len() < 2 {
        return Err("Empty or truncated .nssa XDP source".to_string());
    }
    let hdr = &raw_lines[0];
    let after_fn = hdr
        .strip_prefix("fn ")
        .ok_or_else(|| format!("Invalid .nssa XDP function header: '{hdr}'"))?;
    let (func_name_raw, sig_rest) = after_fn
        .split_once('(')
        .ok_or_else(|| format!("Invalid .nssa XDP function header: '{hdr}'"))?;
    if !sig_rest.contains("xdp_md") || !sig_rest.contains("xdp_verdict") || !sig_rest.ends_with('{')
    {
        return Err(format!("Invalid .nssa XDP function header: '{hdr}'"));
    }
    if raw_lines.last().map(String::as_str) != Some("}") {
        return Err("Missing closing '}' for .nssa XDP function".to_string());
    }
    let body = &raw_lines[1..raw_lines.len() - 1];
    let (prog, consumed) = parse_block(body, 0, &BTreeMap::new(), 0)?;
    if consumed != body.len() {
        return Err(format!(
            "E_EBPF_UNREACHABLE_AFTER_RET: unconsumed trailing statement '{}'",
            body[consumed]
        ));
    }
    Ok(ParsedXdp {
        func_name: func_name_raw.trim().to_string(),
        prog,
    })
}

fn load_be(width: LoadWidth, pkt: &[u8], off: usize) -> u64 {
    let b = |i: usize| -> u64 { u64::from(pkt.get(i).copied().unwrap_or(0)) };
    match width {
        LoadWidth::U8 => b(off),
        LoadWidth::U16 => (b(off) << 8) | b(off + 1),
        LoadWidth::U32 => (b(off) << 24) | (b(off + 1) << 16) | (b(off + 2) << 8) | b(off + 3),
        LoadWidth::U64 => {
            (b(off) << 56)
                | (b(off + 1) << 48)
                | (b(off + 2) << 40)
                | (b(off + 3) << 32)
                | (b(off + 4) << 24)
                | (b(off + 5) << 16)
                | (b(off + 6) << 8)
                | b(off + 7)
        }
    }
}

fn load_le(width: LoadWidth, pkt: &[u8], off: usize) -> u64 {
    let b = |i: usize| -> u64 { u64::from(pkt.get(i).copied().unwrap_or(0)) };
    match width {
        LoadWidth::U8 => b(off),
        LoadWidth::U16 => b(off) | (b(off + 1) << 8),
        LoadWidth::U32 => b(off) | (b(off + 1) << 8) | (b(off + 2) << 16) | (b(off + 3) << 24),
        LoadWidth::U64 => {
            b(off)
                | (b(off + 1) << 8)
                | (b(off + 2) << 16)
                | (b(off + 3) << 24)
                | (b(off + 4) << 32)
                | (b(off + 5) << 40)
                | (b(off + 6) << 48)
                | (b(off + 7) << 56)
        }
    }
}

pub fn eval_xdp_expr(pkt: &[u8], expr: &XdpExpr) -> u64 {
    match expr {
        XdpExpr::LoadBe { width, off } => load_be(*width, pkt, usize::from(*off)),
        XdpExpr::AndImm { expr, mask } => eval_xdp_expr(pkt, expr) & (*mask as u64),
        XdpExpr::RshImm { expr, shift } => eval_xdp_expr(pkt, expr) >> (u32::from(*shift) & 63),
    }
}

pub fn eval_xdp_prog(prog: &XdpProg, pkt: &[u8]) -> XdpVerdict {
    match prog {
        XdpProg::Ret { verdict } => *verdict,
        XdpProg::GuardLen {
            min_len,
            on_short,
            next,
        } => {
            if pkt.len() < usize::from(*min_len) {
                *on_short
            } else {
                eval_xdp_prog(next, pkt)
            }
        }
        XdpProg::BranchCmp {
            expr,
            cmp,
            imm,
            on_true,
            on_false,
        } => {
            let val = eval_xdp_expr(pkt, expr);
            if cmp.eval(val, *imm as u64) {
                eval_xdp_prog(on_true, pkt)
            } else {
                eval_xdp_prog(on_false, pkt)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EbpfInstr {
    LdxMem { w: LoadWidth, dst: u8, src: u8, off: i16 },
    Alu64Imm { op: u8, dst: u8, imm: i32 },
    Alu64Reg { op: u8, dst: u8, src: u8 },
    BeSwap { bits: i32, dst: u8 },
    JmpImm { cmp: JmpCmp, dst: u8, off: i16, imm: i32 },
    JmpReg { cmp: JmpCmp, dst: u8, src: u8, off: i16 },
    Exit,
}

fn compile_expr(expr: &XdpExpr, out: &mut Vec<EbpfInstr>) {
    match expr {
        XdpExpr::LoadBe { width, off } => {
            out.push(EbpfInstr::LdxMem {
                w: *width,
                dst: 5,
                src: 2,
                off: *off as i16,
            });
            match width {
                LoadWidth::U8 => {}
                LoadWidth::U16 => out.push(EbpfInstr::BeSwap { bits: 16, dst: 5 }),
                LoadWidth::U32 => out.push(EbpfInstr::BeSwap { bits: 32, dst: 5 }),
                LoadWidth::U64 => out.push(EbpfInstr::BeSwap { bits: 64, dst: 5 }),
            }
        }
        XdpExpr::AndImm { expr, mask } => {
            compile_expr(expr, out);
            out.push(EbpfInstr::Alu64Imm {
                op: 0x57, // AND64_IMM
                dst: 5,
                imm: *mask,
            });
        }
        XdpExpr::RshImm { expr, shift } => {
            compile_expr(expr, out);
            out.push(EbpfInstr::Alu64Imm {
                op: 0x77, // RSH64_IMM
                dst: 5,
                imm: i32::from(*shift),
            });
        }
    }
}

fn compile_body(prog: &XdpProg) -> Result<Vec<EbpfInstr>, String> {
    match prog {
        XdpProg::Ret { verdict } => Ok(vec![
            EbpfInstr::Alu64Imm {
                op: 0xb7, // MOV64_IMM
                dst: 0,
                imm: verdict.code(),
            },
            EbpfInstr::Exit,
        ]),
        XdpProg::GuardLen {
            min_len,
            on_short,
            next,
        } => {
            let next_insns = compile_body(next)?;
            let off = i16::try_from(next_insns.len())
                .map_err(|_| "E_EBPF_BRANCH_OFFSET_OVERFLOW".to_string())?;
            let mut out = Vec::with_capacity(5 + next_insns.len());
            out.push(EbpfInstr::Alu64Reg {
                op: 0xbf, // MOV64_REG
                dst: 4,
                src: 2,
            });
            out.push(EbpfInstr::Alu64Imm {
                op: 0x07, // ADD64_IMM
                dst: 4,
                imm: i32::from(*min_len),
            });
            out.push(EbpfInstr::JmpReg {
                cmp: JmpCmp::Gt,
                dst: 4,
                src: 3,
                off,
            });
            out.extend(next_insns);
            out.push(EbpfInstr::Alu64Imm {
                op: 0xb7,
                dst: 0,
                imm: on_short.code(),
            });
            out.push(EbpfInstr::Exit);
            Ok(out)
        }
        XdpProg::BranchCmp {
            expr,
            cmp,
            imm,
            on_true,
            on_false,
        } => {
            let mut e_insns = Vec::new();
            compile_expr(expr, &mut e_insns);
            let f_insns = compile_body(on_false)?;
            let t_insns = compile_body(on_true)?;
            let off = i16::try_from(f_insns.len())
                .map_err(|_| "E_EBPF_BRANCH_OFFSET_OVERFLOW".to_string())?;
            let mut out = Vec::with_capacity(e_insns.len() + 1 + f_insns.len() + t_insns.len());
            out.extend(e_insns);
            out.push(EbpfInstr::JmpImm {
                cmp: *cmp,
                dst: 5,
                off,
                imm: *imm,
            });
            out.extend(f_insns);
            out.extend(t_insns);
            Ok(out)
        }
    }
}

pub fn compile_xdp_to_ebpf(prog: &XdpProg) -> Result<Vec<EbpfInstr>, String> {
    let mut out = vec![
        EbpfInstr::LdxMem {
            w: LoadWidth::U32,
            dst: 2,
            src: 1,
            off: 0,
        },
        EbpfInstr::LdxMem {
            w: LoadWidth::U32,
            dst: 3,
            src: 1,
            off: 4,
        },
    ];
    out.extend(compile_body(prog)?);
    Ok(out)
}

fn pack_ebpf8(opcode: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut buf = [0u8; 8];
    buf[0] = opcode;
    buf[1] = ((src & 0x0f) << 4) | (dst & 0x0f);
    buf[2..4].copy_from_slice(&off.to_le_bytes());
    buf[4..8].copy_from_slice(&imm.to_le_bytes());
    buf
}

pub fn encode_ebpf_program(insns: &[EbpfInstr]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insns.len() * 8);
    for ins in insns {
        let bytes = match *ins {
            EbpfInstr::LdxMem { w, dst, src, off } => pack_ebpf8(w.ldx_opcode(), dst, src, off, 0),
            EbpfInstr::Alu64Imm { op, dst, imm } => pack_ebpf8(op, dst, 0, 0, imm),
            EbpfInstr::Alu64Reg { op, dst, src } => pack_ebpf8(op, dst, src, 0, 0),
            EbpfInstr::BeSwap { bits, dst } => pack_ebpf8(0xdc, dst, 0, 0, bits),
            EbpfInstr::JmpImm { cmp, dst, off, imm } => {
                pack_ebpf8(cmp.jmp_imm_opcode(), dst, 0, off, imm)
            }
            EbpfInstr::JmpReg { cmp, dst, src, off } => {
                pack_ebpf8(cmp.jmp_reg_opcode(), dst, src, off, 0)
            }
            EbpfInstr::Exit => pack_ebpf8(0x95, 0, 0, 0, 0),
        };
        out.extend_from_slice(&bytes);
    }
    out
}

pub fn decode_ebpf_program(bytes: &[u8]) -> Result<Vec<EbpfInstr>, String> {
    if !bytes.len().is_multiple_of(8) {
        return Err("eBPF bytecode length must be a multiple of 8".to_string());
    }
    let mut out = Vec::with_capacity(bytes.len() / 8);
    for chunk in bytes.chunks_exact(8) {
        let op = chunk[0];
        let dst = chunk[1] & 0x0f;
        let src = (chunk[1] >> 4) & 0x0f;
        let off = i16::from_le_bytes([chunk[2], chunk[3]]);
        let imm = i32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if usize::from(dst) >= NUM_REGS || usize::from(src) >= NUM_REGS {
            return Err("Invalid eBPF register index".to_string());
        }
        let ins = match op {
            0x71 if imm == 0 => EbpfInstr::LdxMem { w: LoadWidth::U8, dst, src, off },
            0x69 if imm == 0 => EbpfInstr::LdxMem { w: LoadWidth::U16, dst, src, off },
            0x61 if imm == 0 => EbpfInstr::LdxMem { w: LoadWidth::U32, dst, src, off },
            0x79 if imm == 0 => EbpfInstr::LdxMem { w: LoadWidth::U64, dst, src, off },
            0xb7 | 0x07 | 0x17 | 0x57 | 0x47 | 0xa7 | 0x67 | 0x77 if src == 0 && off == 0 => {
                EbpfInstr::Alu64Imm { op, dst, imm }
            }
            0xbf | 0x0f | 0x1f | 0x5f | 0x4f | 0xaf | 0x6f | 0x7f if off == 0 && imm == 0 => {
                EbpfInstr::Alu64Reg { op, dst, src }
            }
            0xdc if src == 0 && off == 0 && matches!(imm, 16 | 32 | 64) => {
                EbpfInstr::BeSwap { bits: imm, dst }
            }
            0x15 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Eq, dst, off, imm },
            0x25 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Gt, dst, off, imm },
            0x35 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Ge, dst, off, imm },
            0x45 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Jset, dst, off, imm },
            0x55 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Ne, dst, off, imm },
            0xa5 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Lt, dst, off, imm },
            0xb5 if src == 0 => EbpfInstr::JmpImm { cmp: JmpCmp::Le, dst, off, imm },
            0x1d if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Eq, dst, src, off },
            0x2d if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Gt, dst, src, off },
            0x3d if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Ge, dst, src, off },
            0x4d if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Jset, dst, src, off },
            0x5d if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Ne, dst, src, off },
            0xad if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Lt, dst, src, off },
            0xbd if imm == 0 => EbpfInstr::JmpReg { cmp: JmpCmp::Le, dst, src, off },
            0x95 if dst == 0 && src == 0 && off == 0 && imm == 0 => EbpfInstr::Exit,
            _ => return Err(format!("Unsupported/malformed eBPF opcode 0x{op:02x}")),
        };
        out.push(ins);
    }
    Ok(out)
}

pub fn exec_ebpf_bytes(bytes: &[u8], pkt: &[u8], fuel: usize) -> Result<i32, String> {
    let insns = decode_ebpf_program(bytes)?;
    let mut regs = [0u64; NUM_REGS];
    let pkt_base: u64 = 0x10000;
    let data_end = pkt_base.wrapping_add(pkt.len() as u64);
    let mut pc: isize = 0;

    for _ in 0..fuel {
        if pc < 0 || (pc as usize) >= insns.len() {
            return Err("eBPF VM pc out of bounds".to_string());
        }
        match insns[pc as usize] {
            EbpfInstr::LdxMem { w, dst, src, off } => {
                if dst == 10 {
                    return Err("eBPF VM forbidden write to r10".to_string());
                }
                if src == 1 {
                    match (w, off) {
                        (LoadWidth::U32, 0) => regs[usize::from(dst)] = pkt_base,
                        (LoadWidth::U32, 4) => regs[usize::from(dst)] = data_end,
                        _ => return Err("eBPF VM ctx out of bounds".to_string()),
                    }
                } else if src == 2 {
                    if off < 0 || (off as usize) + w.bytes() > pkt.len() {
                        return Err("eBPF VM packet load out of bounds".to_string());
                    }
                    regs[usize::from(dst)] = load_le(w, pkt, off as usize);
                } else {
                    return Err("eBPF VM invalid pointer load".to_string());
                }
                pc += 1;
            }
            EbpfInstr::Alu64Imm { op, dst, imm } => {
                if dst == 10 {
                    return Err("eBPF VM forbidden write to r10".to_string());
                }
                let lhs = regs[usize::from(dst)];
                let rhs = (imm as i64) as u64;
                regs[usize::from(dst)] = match op {
                    0xb7 => rhs,
                    0x07 => lhs.wrapping_add(rhs),
                    0x17 => lhs.wrapping_sub(rhs),
                    0x57 => lhs & rhs,
                    0x47 => lhs | rhs,
                    0xa7 => lhs ^ rhs,
                    0x67 => lhs.wrapping_shl((rhs & 63) as u32),
                    0x77 => lhs.wrapping_shr((rhs & 63) as u32),
                    _ => return Err("eBPF VM unknown alu64Imm op".to_string()),
                };
                pc += 1;
            }
            EbpfInstr::Alu64Reg { op, dst, src } => {
                if dst == 10 {
                    return Err("eBPF VM forbidden write to r10".to_string());
                }
                let lhs = regs[usize::from(dst)];
                let rhs = regs[usize::from(src)];
                regs[usize::from(dst)] = match op {
                    0xbf => rhs,
                    0x0f => lhs.wrapping_add(rhs),
                    0x1f => lhs.wrapping_sub(rhs),
                    0x5f => lhs & rhs,
                    0x4f => lhs | rhs,
                    0xaf => lhs ^ rhs,
                    0x6f => lhs.wrapping_shl((rhs & 63) as u32),
                    0x7f => lhs.wrapping_shr((rhs & 63) as u32),
                    _ => return Err("eBPF VM unknown alu64Reg op".to_string()),
                };
                pc += 1;
            }
            EbpfInstr::BeSwap { bits, dst } => {
                let v = regs[usize::from(dst)];
                regs[usize::from(dst)] = match bits {
                    16 => u64::from((v as u16).swap_bytes()),
                    32 => u64::from((v as u32).swap_bytes()),
                    64 => v.swap_bytes(),
                    _ => return Err("eBPF VM invalid swap width".to_string()),
                };
                pc += 1;
            }
            EbpfInstr::JmpImm { cmp, dst, off, imm } => {
                let rhs = (imm as i64) as u64;
                if cmp.eval(regs[usize::from(dst)], rhs) {
                    pc += 1 + isize::from(off);
                } else {
                    pc += 1;
                }
            }
            EbpfInstr::JmpReg { cmp, dst, src, off } => {
                if cmp.eval(regs[usize::from(dst)], regs[usize::from(src)]) {
                    pc += 1 + isize::from(off);
                } else {
                    pc += 1;
                }
            }
            EbpfInstr::Exit => return Ok(regs[0] as i32),
        }
    }
    Err("eBPF VM out of fuel".to_string())
}

const fn align_up_8(n: usize) -> usize {
    (n + 7) & !7
}

pub fn build_ebpf_elf64(func_name: &str, bytecode: &[u8]) -> Vec<u8> {
    let license_bytes = b"GPL\0";
    let mut shstrtab = Vec::new();
    let mut sh_offsets = [0u32; 6];
    let sh_names = ["", "xdp", "license", ".symtab", ".strtab", ".shstrtab"];
    for (i, name) in sh_names.iter().enumerate() {
        sh_offsets[i] = shstrtab.len() as u32;
        shstrtab.extend_from_slice(name.as_bytes());
        shstrtab.push(0);
    }

    let mut strtab = vec![0u8];
    let func_name_off = strtab.len() as u32;
    strtab.extend_from_slice(func_name.as_bytes());
    strtab.push(0);

    let mut symtab = vec![0u8; 48];
    symtab[24..28].copy_from_slice(&func_name_off.to_le_bytes());
    symtab[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
    symtab[30..32].copy_from_slice(&1u16.to_le_bytes()); // section 1 (xdp)
    symtab[40..48].copy_from_slice(&(bytecode.len() as u64).to_le_bytes());

    let ehdr_size = 64usize;
    let xdp_off = align_up_8(ehdr_size);
    let license_off = xdp_off + bytecode.len();
    let symtab_off = align_up_8(license_off + license_bytes.len());
    let strtab_off = symtab_off + symtab.len();
    let shstrtab_off = strtab_off + strtab.len();
    let shdr_off = align_up_8(shstrtab_off + shstrtab.len());
    let total_size = shdr_off + 6 * 64;

    let mut elf = vec![0u8; total_size];
    elf[0..8].copy_from_slice(&[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]);
    elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_BPF.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[40..48].copy_from_slice(&(shdr_off as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf[60..62].copy_from_slice(&6u16.to_le_bytes());
    elf[62..64].copy_from_slice(&5u16.to_le_bytes());

    elf[xdp_off..xdp_off + bytecode.len()].copy_from_slice(bytecode);
    elf[license_off..license_off + license_bytes.len()].copy_from_slice(license_bytes);
    elf[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
    elf[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

    let write_shdr = |buf: &mut [u8],
                      idx: usize,
                      name_off: u32,
                      sh_type: u32,
                      flags: u64,
                      offset: usize,
                      size: usize,
                      link: u32,
                      info: u32,
                      align: u64,
                      entsize: u64| {
        let base = shdr_off + idx * 64;
        buf[base..base + 4].copy_from_slice(&name_off.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&sh_type.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&flags.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&(offset as u64).to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&(size as u64).to_le_bytes());
        buf[base + 40..base + 44].copy_from_slice(&link.to_le_bytes());
        buf[base + 44..base + 48].copy_from_slice(&info.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&align.to_le_bytes());
        buf[base + 56..base + 64].copy_from_slice(&entsize.to_le_bytes());
    };

    write_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    write_shdr(&mut elf, 1, sh_offsets[1], 1, 0x6, xdp_off, bytecode.len(), 0, 0, 8, 0);
    write_shdr(&mut elf, 2, sh_offsets[2], 1, 0x2, license_off, license_bytes.len(), 0, 0, 1, 0);
    write_shdr(&mut elf, 3, sh_offsets[3], 2, 0, symtab_off, symtab.len(), 4, 1, 8, 24);
    write_shdr(&mut elf, 4, sh_offsets[4], 3, 0, strtab_off, strtab.len(), 0, 0, 1, 0);
    write_shdr(&mut elf, 5, sh_offsets[5], 3, 0, shstrtab_off, shstrtab.len(), 0, 0, 1, 0);
    elf
}

pub fn run_ebpf_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools ebpf <lower|validate> --in <file.nssa> [--out-elf <file.o>]"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    let in_path = parsed
        .get("in")
        .or_else(|| parsed.positionals.first().map(String::as_str))
        .ok_or_else(|| "ebpf requires --in <file.nssa>".to_string())?;
    let src = fs::read_to_string(in_path).map_err(|e| format!("Failed reading {in_path}: {e}"))?;
    let xdp = parse_nssa_xdp_source(&src)?;
    let insns = compile_xdp_to_ebpf(&xdp.prog)?;
    let bytecode = encode_ebpf_program(&insns);
    let decoded = decode_ebpf_program(&bytecode)?;
    if decoded != insns {
        return Err("eBPF encode/decode round-trip mismatch".to_string());
    }
    let elf = build_ebpf_elf64(&xdp.func_name, &bytecode);

    if let Some(out_elf) = parsed.get("out-elf") {
        let p = PathBuf::from(out_elf);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed creating {}: {e}", parent.display()))?;
        }
        fs::write(&p, &elf).map_err(|e| format!("Failed writing {}: {e}", p.display()))?;
    }

    let report = json!({
        "schema": "noble-ebpf-lower/v1",
        "trust_role": "untrusted_compiler_candidate",
        "verified": false,
        "func_name": xdp.func_name,
        "instr_count": insns.len(),
        "bytecode_len": bytecode.len(),
        "bytecode_blake3": blake3_hex(&bytecode),
        "elf_len": elf.len(),
        "elf_blake3": blake3_hex(&elf),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&report).map_err(|e| format!("JSON error: {e}"))?
    );
    Ok(())
}
