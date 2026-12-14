//! WASM 1.0 `T2` Bytecode Decoder, Symbolic Stack Validator & 5th-Byte ULEB128/SLEB128
//! Fail-Closed Checker (`wasm-uleb-check`).
//!
//! Direct Rust port of the WASM `T2` decoder, standalone WASM module builder, and
//! 5th-byte ULEB128 overflow guard from `tools/noble-core/noble-core.mjs` (retiring
//! deprecated `.ncore` surface syntax while preserving the WASM decoder security check).

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

/// WASM 1.0 opcode constants supported by Noble's T2 symbolic validator.
pub const WASM_OP_END: u8 = 0x0b;
pub const WASM_OP_SELECT: u8 = 0x1b;
pub const WASM_OP_LOCAL_GET: u8 = 0x20;
pub const WASM_OP_I32_CONST: u8 = 0x41;
pub const WASM_OP_I32_EQ: u8 = 0x46;
pub const WASM_OP_I32_LT_U: u8 = 0x49;
pub const WASM_OP_I32_GE_U: u8 = 0x4f;
pub const WASM_OP_I32_ADD: u8 = 0x6a;
pub const WASM_OP_I32_SUB: u8 = 0x6b;
pub const WASM_OP_I32_MUL: u8 = 0x6c;
pub const WASM_OP_I32_AND: u8 = 0x71;
pub const WASM_OP_I32_XOR: u8 = 0x73;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WasmDiagnostic {
    pub code: String,
    pub category: String,
    pub stage: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub details: Option<Value>,
}

impl WasmDiagnostic {
    fn cert_invalid(stage: &str, code: &str, message: impl Into<String>, details: Option<Value>) -> Self {
        Self {
            code: code.to_string(),
            category: "E_CERT_INVALID".to_string(),
            stage: stage.to_string(),
            message: message.into(),
            details,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum WasmInstr {
    LocalGet { index: u32 },
    I32Const { value: u32 },
    Add,
    Sub,
    Mul,
    Band,
    Xor,
    Eq,
    LtU,
    GeU,
    Select,
    End,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum SsaExpr {
    Var {
        index: u32,
    },
    Const32 {
        value: u32,
    },
    Add {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Sub {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Mul {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Band {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Xor {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Eq {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    LtU {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    GeU {
        a: Box<SsaExpr>,
        b: Box<SsaExpr>,
    },
    Ite {
        cond: Box<SsaExpr>,
        #[serde(rename = "thenExpr")]
        then_expr: Box<SsaExpr>,
        #[serde(rename = "elseExpr")]
        else_expr: Box<SsaExpr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WasmImport {
    pub r#mod: String,
    pub field: String,
    pub kind: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmFuncSpec<'a> {
    pub name: &'a str,
    pub arity: u32,
    pub body_bytes: &'a [u8],
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WasmDecodeResult {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub instrs: Option<Vec<WasmInstr>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<WasmDiagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WasmValidationResult {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verification_tier: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub host_wasm_jit_outside_lean_tcb: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub body_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<WasmDiagnostic>,
}

pub fn encode_uleb128(mut n: u32) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut byte = (n & 0x7f) as u8;
        n >>= 7;
        if n != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if n == 0 {
            break;
        }
    }
    out
}

pub fn encode_sleb128_i32(u: u32) -> Vec<u8> {
    let mut v = u as i32;
    let mut out = Vec::new();
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
    out
}

fn emit_ssa_expr_bytes(expr: &SsaExpr, out: &mut Vec<u8>) {
    match expr {
        SsaExpr::Var { index } => {
            out.push(WASM_OP_LOCAL_GET);
            out.extend_from_slice(&encode_uleb128(*index));
        }
        SsaExpr::Const32 { value } => {
            out.push(WASM_OP_I32_CONST);
            out.extend_from_slice(&encode_sleb128_i32(*value));
        }
        SsaExpr::Add { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_ADD);
        }
        SsaExpr::Sub { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_SUB);
        }
        SsaExpr::Mul { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_MUL);
        }
        SsaExpr::Xor { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_XOR);
        }
        SsaExpr::Band { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_AND);
        }
        SsaExpr::Eq { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_EQ);
        }
        SsaExpr::LtU { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_LT_U);
        }
        SsaExpr::GeU { a, b } => {
            emit_ssa_expr_bytes(a, out);
            emit_ssa_expr_bytes(b, out);
            out.push(WASM_OP_I32_GE_U);
        }
        SsaExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            emit_ssa_expr_bytes(then_expr, out);
            emit_ssa_expr_bytes(else_expr, out);
            emit_ssa_expr_bytes(cond, out);
            out.push(WASM_OP_SELECT);
        }
    }
}

pub fn emit_wasm_body_bytes(expr: &SsaExpr) -> Vec<u8> {
    let mut out = Vec::new();
    emit_ssa_expr_bytes(expr, &mut out);
    out.push(WASM_OP_END);
    out
}

fn encode_section(id: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 5 + payload.len());
    out.push(id);
    out.extend_from_slice(&encode_uleb128(payload.len() as u32));
    out.extend_from_slice(payload);
    out
}

fn encode_string(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(5 + bytes.len());
    out.extend_from_slice(&encode_uleb128(bytes.len() as u32));
    out.extend_from_slice(bytes);
    out
}

/// Emit a complete standalone WebAssembly 1.0 binary (`\0asm\x01\x00\x00\x00`)
/// exporting one or more compiled functions.
pub fn build_standalone_wasm_module(func_specs: &[WasmFuncSpec<'_>]) -> Vec<u8> {
    let mut out = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];

    let mut types: Vec<u32> = Vec::new();
    let mut type_indices: Vec<u32> = Vec::with_capacity(func_specs.len());
    for f in func_specs {
        if let Some(pos) = types.iter().position(|&a| a == f.arity) {
            type_indices.push(pos as u32);
        } else {
            type_indices.push(types.len() as u32);
            types.push(f.arity);
        }
    }

    // Section 1: Type section
    let mut type_payload = encode_uleb128(types.len() as u32);
    for &arity in &types {
        type_payload.push(0x60);
        type_payload.extend_from_slice(&encode_uleb128(arity));
        type_payload.extend(std::iter::repeat_n(0x7fu8, arity as usize));
        type_payload.push(0x01);
        type_payload.push(0x7f);
    }
    out.extend_from_slice(&encode_section(1, &type_payload));

    // Section 3: Function section
    let mut func_payload = encode_uleb128(func_specs.len() as u32);
    for &ti in &type_indices {
        func_payload.extend_from_slice(&encode_uleb128(ti));
    }
    out.extend_from_slice(&encode_section(3, &func_payload));

    // Section 7: Export section
    let mut export_payload = encode_uleb128(func_specs.len() as u32);
    for (idx, f) in func_specs.iter().enumerate() {
        export_payload.extend_from_slice(&encode_string(f.name));
        export_payload.push(0x00);
        export_payload.extend_from_slice(&encode_uleb128(idx as u32));
    }
    out.extend_from_slice(&encode_section(7, &export_payload));

    // Section 10: Code section
    let mut code_payload = encode_uleb128(func_specs.len() as u32);
    for f in func_specs {
        let mut entry = Vec::with_capacity(1 + f.body_bytes.len());
        entry.push(0x00);
        entry.extend_from_slice(f.body_bytes);
        code_payload.extend_from_slice(&encode_uleb128(entry.len() as u32));
        code_payload.extend_from_slice(&entry);
    }
    out.extend_from_slice(&encode_section(10, &code_payload));

    out
}

/// Strict WebAssembly 1.0 body decoder matching `NobleCoreWasmT2Sem.lean` & `tools/noble-core/noble-core.mjs`.
/// Rejects 5th-byte ULEB128 upper-bit overflow (`(b & 0xf0) != 0`), non-canonical 5th-byte SLEB128,
/// truncated/overlong varints, trailing bytes after `0x0b`, missing `0x0b`, and disallowed opcodes.
pub fn decode_wasm_body_bytes(bytes: &[u8]) -> WasmDecodeResult {
    let mut instrs = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let op = bytes[i];
        i += 1;
        match op {
            WASM_OP_LOCAL_GET => {
                let mut acc: u32 = 0;
                let mut shift: u32 = 0;
                let mut count: u32 = 0;
                let mut done = false;
                while i < bytes.len() && count < 5 {
                    let b = bytes[i];
                    i += 1;
                    if count == 4 && (b & 0xf0) != 0 {
                        return WasmDecodeResult {
                            ok: false,
                            instrs: None,
                            diagnostic: Some(WasmDiagnostic::cert_invalid(
                                "wasm_t2_decode",
                                "E_WASM_BAD_OPCODE",
                                "Invalid upper bits in 5th ULEB128 byte for local.get (extra bits in varint)",
                                None,
                            )),
                        };
                    }
                    acc |= u32::from(b & 0x7f) << shift;
                    shift += 7;
                    count += 1;
                    if (b & 0x80) == 0 {
                        done = true;
                        break;
                    }
                }
                if !done {
                    return WasmDecodeResult {
                        ok: false,
                        instrs: None,
                        diagnostic: Some(WasmDiagnostic::cert_invalid(
                            "wasm_t2_decode",
                            "E_WASM_BAD_OPCODE",
                            "Truncated or overlong ULEB128 immediate for local.get",
                            None,
                        )),
                    };
                }
                instrs.push(WasmInstr::LocalGet { index: acc });
            }
            WASM_OP_I32_CONST => {
                let mut acc: i32 = 0;
                let mut shift: u32 = 0;
                let mut count: u32 = 0;
                let mut done = false;
                while i < bytes.len() && count < 5 {
                    let b = bytes[i];
                    i += 1;
                    acc |= i32::from(b & 0x7f).wrapping_shl(shift);
                    shift += 7;
                    count += 1;
                    if (b & 0x80) == 0 {
                        if count == 5 {
                            let sign_top = b & 0x78;
                            if sign_top != 0x00 && sign_top != 0x78 {
                                return WasmDecodeResult {
                                    ok: false,
                                    instrs: None,
                                    diagnostic: Some(WasmDiagnostic::cert_invalid(
                                        "wasm_t2_decode",
                                        "E_WASM_BAD_OPCODE",
                                        "Non-canonical 5th SLEB128 byte for i32.const",
                                        None,
                                    )),
                                };
                            }
                        } else if shift < 32 && (b & 0x40) != 0 {
                            acc |= (-1i32).wrapping_shl(shift);
                        }
                        done = true;
                        break;
                    }
                }
                if !done {
                    return WasmDecodeResult {
                        ok: false,
                        instrs: None,
                        diagnostic: Some(WasmDiagnostic::cert_invalid(
                            "wasm_t2_decode",
                            "E_WASM_BAD_OPCODE",
                            "Truncated or overlong SLEB128 immediate for i32.const",
                            None,
                        )),
                    };
                }
                instrs.push(WasmInstr::I32Const { value: acc as u32 });
            }
            WASM_OP_I32_ADD => instrs.push(WasmInstr::Add),
            WASM_OP_I32_SUB => instrs.push(WasmInstr::Sub),
            WASM_OP_I32_MUL => instrs.push(WasmInstr::Mul),
            WASM_OP_I32_AND => instrs.push(WasmInstr::Band),
            WASM_OP_I32_XOR => instrs.push(WasmInstr::Xor),
            WASM_OP_I32_EQ => instrs.push(WasmInstr::Eq),
            WASM_OP_I32_LT_U => instrs.push(WasmInstr::LtU),
            WASM_OP_I32_GE_U => instrs.push(WasmInstr::GeU),
            WASM_OP_SELECT => instrs.push(WasmInstr::Select),
            WASM_OP_END => {
                if i != bytes.len() {
                    return WasmDecodeResult {
                        ok: false,
                        instrs: None,
                        diagnostic: Some(WasmDiagnostic::cert_invalid(
                            "wasm_t2_decode",
                            "E_WASM_BAD_OPCODE",
                            "Trailing bytes after function end (0x0B)",
                            None,
                        )),
                    };
                }
                instrs.push(WasmInstr::End);
                return WasmDecodeResult {
                    ok: true,
                    instrs: Some(instrs),
                    diagnostic: None,
                };
            }
            other => {
                return WasmDecodeResult {
                    ok: false,
                    instrs: None,
                    diagnostic: Some(WasmDiagnostic::cert_invalid(
                        "wasm_t2_decode",
                        "E_WASM_BAD_OPCODE",
                        format!("Unsupported or disallowed WASM opcode 0x{other:02x}"),
                        Some(json!({ "opcode": other })),
                    )),
                };
            }
        }
    }
    WasmDecodeResult {
        ok: false,
        instrs: None,
        diagnostic: Some(WasmDiagnostic::cert_invalid(
            "wasm_t2_decode",
            "E_WASM_BAD_OPCODE",
            "Missing terminating 0x0B (end) opcode",
            None,
        )),
    }
}

pub fn validate_wasm_t2(
    imports: &[WasmImport],
    body_bytes: &[u8],
    target_ssa: &SsaExpr,
    allowed_imports: &[WasmImport],
) -> WasmValidationResult {
    for imp in imports {
        let allowed = allowed_imports
            .iter()
            .any(|a| a.r#mod == imp.r#mod && a.field == imp.field && a.kind == imp.kind);
        if !allowed {
            return WasmValidationResult {
                ok: false,
                verification_tier: None,
                host_wasm_jit_outside_lean_tcb: None,
                body_blake3: None,
                diagnostic: Some(WasmDiagnostic::cert_invalid(
                    "wasm_t2_capability",
                    "E_WASM_UNAUTHORIZED_IMPORT",
                    format!(
                        "Unauthorized WASM host import '{}.{}' (kind {})",
                        imp.r#mod, imp.field, imp.kind
                    ),
                    Some(json!({ "import": imp })),
                )),
            };
        }
    }

    let dec = decode_wasm_body_bytes(body_bytes);
    let Some(instrs) = dec.instrs else {
        return WasmValidationResult {
            ok: false,
            verification_tier: None,
            host_wasm_jit_outside_lean_tcb: None,
            body_blake3: None,
            diagnostic: dec.diagnostic,
        };
    };

    let mut stk: Vec<SsaExpr> = Vec::new();
    for ins in instrs {
        match ins {
            WasmInstr::LocalGet { index } => stk.push(SsaExpr::Var { index }),
            WasmInstr::I32Const { value } => stk.push(SsaExpr::Const32 { value }),
            WasmInstr::Select => {
                if stk.len() < 3 {
                    return WasmValidationResult {
                        ok: false,
                        verification_tier: None,
                        host_wasm_jit_outside_lean_tcb: None,
                        body_blake3: None,
                        diagnostic: Some(WasmDiagnostic::cert_invalid(
                            "wasm_t2_validate",
                            "E_WASM_STACK_UNDERFLOW",
                            "Stack underflow on WASM 'select' instruction (requires 3 operands)",
                            None,
                        )),
                    };
                }
                let c = stk.pop().expect("len >= 3");
                let f = stk.pop().expect("len >= 2");
                let t = stk.pop().expect("len >= 1");
                stk.push(SsaExpr::Ite {
                    cond: Box::new(c),
                    then_expr: Box::new(t),
                    else_expr: Box::new(f),
                });
            }
            WasmInstr::End => break,
            bin => {
                if stk.len() < 2 {
                    return WasmValidationResult {
                        ok: false,
                        verification_tier: None,
                        host_wasm_jit_outside_lean_tcb: None,
                        body_blake3: None,
                        diagnostic: Some(WasmDiagnostic::cert_invalid(
                            "wasm_t2_validate",
                            "E_WASM_STACK_UNDERFLOW",
                            format!("Stack underflow on WASM binary op '{bin:?}' (requires 2 operands)"),
                            None,
                        )),
                    };
                }
                let b = Box::new(stk.pop().expect("len >= 2"));
                let a = Box::new(stk.pop().expect("len >= 1"));
                let expr = match bin {
                    WasmInstr::Add => SsaExpr::Add { a, b },
                    WasmInstr::Sub => SsaExpr::Sub { a, b },
                    WasmInstr::Mul => SsaExpr::Mul { a, b },
                    WasmInstr::Band => SsaExpr::Band { a, b },
                    WasmInstr::Xor => SsaExpr::Xor { a, b },
                    WasmInstr::Eq => SsaExpr::Eq { a, b },
                    WasmInstr::LtU => SsaExpr::LtU { a, b },
                    WasmInstr::GeU => SsaExpr::GeU { a, b },
                    WasmInstr::LocalGet { .. }
                    | WasmInstr::I32Const { .. }
                    | WasmInstr::Select
                    | WasmInstr::End => unreachable!(),
                };
                stk.push(expr);
            }
        }
    }

    if stk.len() != 1 || &stk[0] != target_ssa {
        return WasmValidationResult {
            ok: false,
            verification_tier: None,
            host_wasm_jit_outside_lean_tcb: None,
            body_blake3: None,
            diagnostic: Some(WasmDiagnostic::cert_invalid(
                "wasm_t2_validate",
                "E_CERT_INVALID_STEP",
                "Decoded WASM symbolic expression does not match elaborated Noble SSA target",
                Some(json!({ "stack_depth": stk.len() })),
            )),
        };
    }

    WasmValidationResult {
        ok: true,
        verification_tier: Some("T2_WASM_BYTECODE".to_string()),
        host_wasm_jit_outside_lean_tcb: Some(true),
        body_blake3: Some(blake3::hash(body_bytes).to_hex().to_string()),
        diagnostic: None,
    }
}

/// Run the canonical CI regression check for WASM 5th-byte ULEB128 overflow (`20 80 80 80 80 10 0b`)
/// plus SLEB128 overflow and canonical positive control (`20 00 0b`).
pub fn run_ci_regression_check() -> Result<Value, String> {
    let overflow_body = [0x20u8, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b];
    let dec_bad = decode_wasm_body_bytes(&overflow_body);
    if dec_bad.ok {
        return Err("5th-byte ULEB128 overflow must be rejected by decode_wasm_body_bytes".to_string());
    }
    let bad_code = dec_bad
        .diagnostic
        .as_ref()
        .map(|d| d.code.as_str())
        .unwrap_or("");
    if bad_code != "E_WASM_BAD_OPCODE" {
        return Err(format!("expected E_WASM_BAD_OPCODE on decode, got {bad_code}"));
    }

    let var0 = SsaExpr::Var { index: 0 };
    let val_bad = validate_wasm_t2(&[], &overflow_body, &var0, &[]);
    if val_bad.ok {
        return Err("5th-byte ULEB128 overflow must be rejected by validate_wasm_t2".to_string());
    }
    let val_bad_code = val_bad
        .diagnostic
        .as_ref()
        .map(|d| d.code.as_str())
        .unwrap_or("");
    if val_bad_code != "E_WASM_BAD_OPCODE" {
        return Err(format!(
            "expected E_WASM_BAD_OPCODE on validate_wasm_t2, got {val_bad_code}"
        ));
    }

    // Non-canonical 5th-byte SLEB128 for i32.const
    let bad_sleb = [0x41u8, 0x80, 0x80, 0x80, 0x80, 0x20, 0x0b];
    let dec_sleb_bad = decode_wasm_body_bytes(&bad_sleb);
    if dec_sleb_bad.ok
        || dec_sleb_bad
            .diagnostic
            .as_ref()
            .map(|d| d.code.as_str())
            != Some("E_WASM_BAD_OPCODE")
    {
        return Err("5th-byte SLEB128 non-canonical overflow must fail closed with E_WASM_BAD_OPCODE".to_string());
    }

    // Positive control: canonical local.get 0 ; end
    let good_body = [0x20u8, 0x00, 0x0b];
    let val_good = validate_wasm_t2(&[], &good_body, &var0, &[]);
    if !val_good.ok {
        return Err(format!(
            "canonical local.get 0 positive control failed: {:?}",
            val_good.diagnostic
        ));
    }
    let good_wasm = build_standalone_wasm_module(&[WasmFuncSpec {
        name: "good",
        arity: 1,
        body_bytes: &good_body,
    }]);
    let bad_wasm = build_standalone_wasm_module(&[WasmFuncSpec {
        name: "bad",
        arity: 1,
        body_bytes: &overflow_body,
    }]);

    Ok(json!({
        "schema": "noble-wasm-uleb-check/v1",
        "passed": true,
        "overflow_body_hex": "2080808080100b",
        "overflow_rejected_code": bad_code,
        "sleb_overflow_rejected_code": "E_WASM_BAD_OPCODE",
        "positive_body_hex": "20000b",
        "positive_body_blake3": val_good.body_blake3,
        "good_wasm_bytes": good_wasm.len(),
        "bad_wasm_bytes": bad_wasm.len(),
        "good_wasm_blake3": blake3::hash(&good_wasm).to_hex().to_string(),
        "bad_wasm_blake3": blake3::hash(&bad_wasm).to_hex().to_string(),
    }))
}

fn parse_hex_bytes(input: &str) -> Result<Vec<u8>, String> {
    let cleaned: String = input
        .chars()
        .filter(|c| !c.is_ascii_whitespace() && *c != '_' && *c != ':')
        .collect();
    if !cleaned.len().is_multiple_of(2) {
        return Err(format!("hex byte string must have even length, got {}", cleaned.len()));
    }
    let mut out = Vec::with_capacity(cleaned.len() / 2);
    let bytes = cleaned.as_bytes();
    for pair in bytes.chunks_exact(2) {
        let s = std::str::from_utf8(pair).map_err(|e| e.to_string())?;
        let val = u8::from_str_radix(s, 16)
            .map_err(|e| format!("invalid hex byte '{s}': {e}"))?;
        out.push(val);
    }
    Ok(out)
}

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let mut decode_hex: Option<String> = None;
    let mut json_out = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" | "--ci-guard" => {}
            "--json" => json_out = true,
            "--decode-hex" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--decode-hex requires a hex string".to_string())?;
                decode_hex = Some(val.clone());
            }
            other => {
                return Err(format!(
                    "unknown wasm-uleb-check argument: {other}\nusage: noble-tools wasm-uleb-check [--self-test] [--decode-hex <HEX>] [--json]"
                ));
            }
        }
        i += 1;
    }

    if let Some(hex) = decode_hex {
        let bytes = parse_hex_bytes(&hex)?;
        let res = decode_wasm_body_bytes(&bytes);
        println!(
            "{}",
            serde_json::to_string_pretty(&res).map_err(|e| e.to_string())?
        );
        if res.ok {
            return Ok(());
        }
        let code = res
            .diagnostic
            .as_ref()
            .map(|d| d.code.as_str())
            .unwrap_or("E_WASM_BAD_OPCODE");
        return Err(format!("wasm-uleb-check decode failed: {code}"));
    }

    let report = run_ci_regression_check()?;
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else {
        println!("PASS: noble-tools wasm-uleb-check 5th-byte ULEB128/SLEB128 overflow rejected fail-closed & canonical local.get 0 accepted");
    }
    Ok(())
}
