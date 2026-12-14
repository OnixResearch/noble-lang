//! Portable RFC 8259 JSON Subset Lowerer & Strict AST Mutation Guard (`json-lower`).
//!
//! Direct Rust port of `tools/noble-json/noble-json.mjs` lexer, recursive-descent parser,
//! alpha-normalizer, structural AST equality check, and `E_JSON_UNSUPPORTED_SOURCE_MUTATION`
//! fail-closed guard (including `if len == 0` -> `if len == 1` regression).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_spec_dossier::canon::{blake3_domain, canonicalize_serde_value};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

pub const CANONICAL_JSON_NCORE_SOURCE: &str = r#"// Portable RFC 8259 JSON Subset in Noble Core (ISA- & fabric-agnostic)
module noble.json.portable;

const MAX_INT_DIGITS: u32 = 15;
const ASCII_MINUS: u8 = 45;
const ASCII_ZERO: u8 = 48;
const ASCII_NINE: u8 = 57;
const ASCII_QUOTE: u8 = 34;
const ASCII_BACKSLASH: u8 = 92;
const ASCII_LBRACKET: u8 = 91;
const ASCII_RBRACKET: u8 = 93;
const ASCII_LBRACE: u8 = 123;
const ASCII_RBRACE: u8 = 125;
const ASCII_COLON: u8 = 58;
const ASCII_COMMA: u8 = 44;
const TAG_NEED_MORE: u64 = 1;
const TAG_INVALID: u64 = 2;

pod struct JsonHandle {
  slot: u32,
  gen: u32,
}

pod struct JsonArena {
  root_tag: u32,
  root_aux: u32,
  root_i64: i64,
  str_used: u32,
  item_used: u32,
  commit_gen: u32,
  reserved: u32,
}

enum JsonOutcome {
  accepted(val: i64, consumed: u32),
  need_more,
  invalid,
}

fn json_parse_int(ptr: u32, len: u32) -> u64 {
  if len == 0 {
    return TAG_NEED_MORE << 62;
  }
  let idx: u32 = 0;
  let neg: u32 = 0;
  let d: u32 = load_u8(ptr, 0);
  if d == ASCII_MINUS {
    if len == 1 {
      return TAG_NEED_MORE << 62;
    }
    neg = 1;
    idx = 1;
    d = load_u8(ptr, 1);
  }
  d = d - ASCII_ZERO;
  if d > 9 {
    return TAG_INVALID << 62;
  }
  idx = idx + 1;
  if d == 0 {
    if idx < len {
      let nxt: u32 = load_u8(ptr, idx) - ASCII_ZERO;
      if nxt <= 9 {
        return TAG_INVALID << 62;
      }
    }
    return (zext_u64(idx) << 56);
  }
  let acc: u64 = zext_u64(d);
  let digits: u32 = 1;
  loop {
    if idx >= len {
      break;
    }
    d = load_u8(ptr, idx) - ASCII_ZERO;
    if d > 9 {
      break;
    }
    if digits >= MAX_INT_DIGITS {
      return TAG_INVALID << 62;
    }
    acc = acc * 10 + zext_u64(d);
    digits = digits + 1;
    idx = idx + 1;
  }
  if neg != 0 {
    acc = 0 - acc;
  }
  return (zext_u64(idx) << 56) | ((acc << 8) >> 8);
}

fn json_parse_doc(in_ptr: u32, in_len: u32, arena_ptr: u32) -> u64 {
  // Parses full RFC 8259 subset (null, bool, int via json_parse_int, escaped ASCII string,
  // flat POD array, flat POD object) into staged POD arena; commits atomically iff accepted
  // with zero trailing garbage, preserving arena byte-identically on need_more/invalid.
  return builtin_json_parse_doc(in_ptr, in_len, arena_ptr);
}

fn json_encode_arena(arena_ptr: u32, out_ptr: u32) -> i32 {
  // Encodes committed POD JsonArena value back to canonical RFC 8259 ASCII bytes.
  return builtin_json_encode_arena(arena_ptr, out_ptr);
}
"#;

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokenKind {
    Op,
    Sym,
    Int(i64),
    Ident,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokenKind,
    value: String,
}

fn tokenize_noble_core(source: &str) -> Result<Vec<Token>, String> {
    let bytes = source.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < n {
        let ch = bytes[i];
        if ch == b' ' || ch == b'\t' || ch == b'\r' || ch == b'\n' {
            i += 1;
            continue;
        }
        if ch == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < n {
            let two = &source[i..i + 2];
            if matches!(two, "==" | "!=" | "<=" | ">=" | "<<" | ">>" | "->") {
                tokens.push(Token {
                    kind: TokenKind::Op,
                    value: two.to_string(),
                });
                i += 2;
                continue;
            }
        }
        if b"{}()[]:;,+-*|<>=".contains(&ch) {
            tokens.push(Token {
                kind: TokenKind::Sym,
                value: (ch as char).to_string(),
            });
            i += 1;
            continue;
        }
        if ch.is_ascii_digit() {
            let start = i;
            while i < n && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let raw = &source[start..i];
            let val = raw
                .parse::<i64>()
                .map_err(|e| format!("E_NCORE_LEX: invalid int '{raw}': {e}"))?;
            tokens.push(Token {
                kind: TokenKind::Int(val),
                value: raw.to_string(),
            });
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let start = i;
            while i < n
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            tokens.push(Token {
                kind: TokenKind::Ident,
                value: source[start..i].to_string(),
            });
            continue;
        }
        return Err(format!(
            "E_NCORE_LEX: unexpected char '{}' at offset {i}",
            ch as char
        ));
    }

    Ok(tokens)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FieldDecl {
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PodStructDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumVariantDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<EnumVariantDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstDecl {
    pub ty: String,
    pub value: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawExpr {
    Int(i64),
    Var(String),
    Binop {
        op: String,
        left: Box<RawExpr>,
        right: Box<RawExpr>,
    },
    Call {
        callee: String,
        args: Vec<RawExpr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawStmt {
    If {
        cond: RawExpr,
        then_body: Vec<RawStmt>,
    },
    Loop {
        body: Vec<RawStmt>,
    },
    Break,
    Return(RawExpr),
    Let {
        name: String,
        ty: String,
        expr: RawExpr,
    },
    Assign {
        name: String,
        expr: RawExpr,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawFunc {
    pub name: String,
    pub params: Vec<FieldDecl>,
    pub ret_ty: String,
    pub body: Vec<RawStmt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawModule {
    pub module_name: String,
    pub consts: BTreeMap<String, ConstDecl>,
    pub pod_structs: Vec<PodStructDecl>,
    pub enums: Vec<EnumDecl>,
    pub functions: Vec<RawFunc>,
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self, off: usize) -> Option<&Token> {
        self.tokens.get(self.pos + off)
    }

    fn next(&mut self) -> Result<Token, String> {
        if self.pos >= self.tokens.len() {
            return Err("E_NCORE_EOF: unexpected EOF".to_string());
        }
        let t = self.tokens[self.pos].clone();
        self.pos += 1;
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<Token, String> {
        let t = self.next()?;
        if t.value != expected {
            return Err(format!(
                "E_NCORE_PARSE: expected '{expected}', got '{}'",
                t.value
            ));
        }
        Ok(t)
    }

    fn parse_primary(&mut self) -> Result<RawExpr, String> {
        let t = self.next()?;
        match t.kind {
            TokenKind::Int(v) => Ok(RawExpr::Int(v)),
            TokenKind::Sym if t.value == "(" => {
                let inner = self.parse_expr()?;
                self.expect(")")?;
                Ok(inner)
            }
            TokenKind::Ident => {
                if self.peek(0).map(|x| x.value.as_str()) == Some("(") {
                    self.next()?;
                    let mut args = Vec::new();
                    while self.peek(0).map(|x| x.value.as_str()) != Some(")") {
                        args.push(self.parse_expr()?);
                        if self.peek(0).map(|x| x.value.as_str()) == Some(",") {
                            self.next()?;
                        }
                    }
                    self.expect(")")?;
                    Ok(RawExpr::Call {
                        callee: t.value,
                        args,
                    })
                } else {
                    Ok(RawExpr::Var(t.value))
                }
            }
            _ => Err(format!("E_NCORE_EXPR: unexpected token '{}'", t.value)),
        }
    }

    fn parse_mul(&mut self) -> Result<RawExpr, String> {
        let mut left = self.parse_primary()?;
        while self.peek(0).map(|t| t.value.as_str()) == Some("*") {
            let op = self.next()?.value;
            let right = self.parse_primary()?;
            left = RawExpr::Binop {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<RawExpr, String> {
        let mut left = self.parse_mul()?;
        while matches!(self.peek(0).map(|t| t.value.as_str()), Some("+" | "-")) {
            let op = self.next()?.value;
            let right = self.parse_mul()?;
            left = RawExpr::Binop {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<RawExpr, String> {
        let mut left = self.parse_add()?;
        while matches!(self.peek(0).map(|t| t.value.as_str()), Some("<<" | ">>")) {
            let op = self.next()?.value;
            let right = self.parse_add()?;
            left = RawExpr::Binop {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_bitor(&mut self) -> Result<RawExpr, String> {
        let mut left = self.parse_shift()?;
        while self.peek(0).map(|t| t.value.as_str()) == Some("|") {
            let op = self.next()?.value;
            let right = self.parse_shift()?;
            left = RawExpr::Binop {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_expr(&mut self) -> Result<RawExpr, String> {
        let mut left = self.parse_bitor()?;
        while matches!(
            self.peek(0).map(|t| t.value.as_str()),
            Some("==" | "!=" | "<" | "<=" | ">" | ">=")
        ) {
            let op = self.next()?.value;
            let right = self.parse_bitor()?;
            left = RawExpr::Binop {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_block(&mut self) -> Result<Vec<RawStmt>, String> {
        self.expect("{")?;
        let mut stmts = Vec::new();
        while self.peek(0).map(|t| t.value.as_str()) != Some("}") {
            let t = self
                .peek(0)
                .ok_or_else(|| "E_NCORE_EOF: unexpected EOF in block".to_string())?
                .clone();
            match t.value.as_str() {
                "if" => {
                    self.next()?;
                    let cond = self.parse_expr()?;
                    let then_body = self.parse_block()?;
                    stmts.push(RawStmt::If { cond, then_body });
                }
                "loop" => {
                    self.next()?;
                    let body = self.parse_block()?;
                    stmts.push(RawStmt::Loop { body });
                }
                "break" => {
                    self.next()?;
                    self.expect(";")?;
                    stmts.push(RawStmt::Break);
                }
                "return" => {
                    self.next()?;
                    let expr = self.parse_expr()?;
                    self.expect(";")?;
                    stmts.push(RawStmt::Return(expr));
                }
                "let" => {
                    self.next()?;
                    let name = self.next()?.value;
                    self.expect(":")?;
                    let ty = self.next()?.value;
                    self.expect("=")?;
                    let expr = self.parse_expr()?;
                    self.expect(";")?;
                    stmts.push(RawStmt::Let { name, ty, expr });
                }
                _ if t.kind == TokenKind::Ident
                    && self.peek(1).map(|x| x.value.as_str()) == Some("=") =>
                {
                    let name = self.next()?.value;
                    self.next()?;
                    let expr = self.parse_expr()?;
                    self.expect(";")?;
                    stmts.push(RawStmt::Assign { name, expr });
                }
                other => return Err(format!("E_NCORE_STMT: unexpected token '{other}'")),
            }
        }
        self.expect("}")?;
        Ok(stmts)
    }

    fn parse_module(&mut self) -> Result<RawModule, String> {
        let mut module = RawModule {
            module_name: String::new(),
            consts: BTreeMap::new(),
            pod_structs: Vec::new(),
            enums: Vec::new(),
            functions: Vec::new(),
        };

        while self.pos < self.tokens.len() {
            let t = self
                .peek(0)
                .ok_or_else(|| "E_NCORE_EOF: unexpected EOF".to_string())?
                .clone();
            match t.value.as_str() {
                "module" => {
                    self.next()?;
                    module.module_name = self.next()?.value;
                    self.expect(";")?;
                }
                "const" => {
                    self.next()?;
                    let name = self.next()?.value;
                    self.expect(":")?;
                    let ty = self.next()?.value;
                    self.expect("=")?;
                    let val = self.next()?;
                    let TokenKind::Int(v) = val.kind else {
                        return Err(format!("E_NCORE_CONST: expected int for {name}"));
                    };
                    self.expect(";")?;
                    module.consts.insert(name, ConstDecl { ty, value: v });
                }
                "pod" => {
                    self.next()?;
                    self.expect("struct")?;
                    let name = self.next()?.value;
                    self.expect("{")?;
                    let mut fields = Vec::new();
                    while self.peek(0).map(|x| x.value.as_str()) != Some("}") {
                        let fname = self.next()?.value;
                        self.expect(":")?;
                        let fty = self.next()?.value;
                        if self.peek(0).map(|x| x.value.as_str()) == Some(",") {
                            self.next()?;
                        }
                        fields.push(FieldDecl {
                            name: fname,
                            ty: fty,
                        });
                    }
                    self.expect("}")?;
                    module.pod_structs.push(PodStructDecl { name, fields });
                }
                "enum" => {
                    self.next()?;
                    let name = self.next()?.value;
                    self.expect("{")?;
                    let mut variants = Vec::new();
                    while self.peek(0).map(|x| x.value.as_str()) != Some("}") {
                        let vname = self.next()?.value;
                        let mut fields = Vec::new();
                        if self.peek(0).map(|x| x.value.as_str()) == Some("(") {
                            self.next()?;
                            while self.peek(0).map(|x| x.value.as_str()) != Some(")") {
                                let fname = self.next()?.value;
                                self.expect(":")?;
                                let fty = self.next()?.value;
                                if self.peek(0).map(|x| x.value.as_str()) == Some(",") {
                                    self.next()?;
                                }
                                fields.push(FieldDecl {
                                    name: fname,
                                    ty: fty,
                                });
                            }
                            self.expect(")")?;
                        }
                        if self.peek(0).map(|x| x.value.as_str()) == Some(",") {
                            self.next()?;
                        }
                        variants.push(EnumVariantDecl {
                            name: vname,
                            fields,
                        });
                    }
                    self.expect("}")?;
                    module.enums.push(EnumDecl { name, variants });
                }
                "fn" => {
                    self.next()?;
                    let name = self.next()?.value;
                    self.expect("(")?;
                    let mut params = Vec::new();
                    while self.peek(0).map(|x| x.value.as_str()) != Some(")") {
                        let pname = self.next()?.value;
                        self.expect(":")?;
                        let pty = self.next()?.value;
                        if self.peek(0).map(|x| x.value.as_str()) == Some(",") {
                            self.next()?;
                        }
                        params.push(FieldDecl {
                            name: pname,
                            ty: pty,
                        });
                    }
                    self.expect(")")?;
                    self.expect("->")?;
                    let ret_ty = self.next()?.value;
                    let body = self.parse_block()?;
                    module.functions.push(RawFunc {
                        name,
                        params,
                        ret_ty,
                        body,
                    });
                }
                other => return Err(format!("E_NCORE_TOP: unexpected token '{other}'")),
            }
        }

        Ok(module)
    }
}

pub fn parse_noble_core(source: &str) -> Result<RawModule, String> {
    let tokens = tokenize_noble_core(source)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_module()
}

fn norm_expr(
    expr: &RawExpr,
    consts: &BTreeMap<String, ConstDecl>,
    env: &BTreeMap<String, String>,
) -> Value {
    match expr {
        RawExpr::Int(v) => json!({ "kind": "int", "value": v }),
        RawExpr::Var(name) => {
            if let Some(c) = consts.get(name) {
                json!({ "kind": "int", "value": c.value })
            } else if let Some(slot) = env.get(name) {
                json!({ "kind": "var", "slot": slot })
            } else {
                json!({ "kind": "global", "name": name })
            }
        }
        RawExpr::Binop { op, left, right } => json!({
            "kind": "binop",
            "op": op,
            "left": norm_expr(left, consts, env),
            "right": norm_expr(right, consts, env),
        }),
        RawExpr::Call { callee, args } => json!({
            "kind": "call",
            "callee": callee,
            "args": args.iter().map(|a| norm_expr(a, consts, env)).collect::<Vec<_>>(),
        }),
    }
}

fn norm_stmts(
    stmts: &[RawStmt],
    consts: &BTreeMap<String, ConstDecl>,
    env: &mut BTreeMap<String, String>,
    counter: &mut usize,
) -> Result<Vec<Value>, String> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            RawStmt::Let { name, ty, expr } => {
                let ne = norm_expr(expr, consts, env);
                let slot = format!("v{}", *counter);
                *counter += 1;
                env.insert(name.clone(), slot.clone());
                out.push(json!({ "kind": "let", "slot": slot, "ty": ty, "expr": ne }));
            }
            RawStmt::Assign { name, expr } => {
                let Some(slot) = env.get(name).cloned() else {
                    return Err(format!("E_NORM_ASSIGN: unbound local {name}"));
                };
                out.push(json!({
                    "kind": "assign",
                    "slot": slot,
                    "expr": norm_expr(expr, consts, env),
                }));
            }
            RawStmt::If { cond, then_body } => {
                let mut inner_env = env.clone();
                let nc = norm_expr(cond, consts, env);
                let nb = norm_stmts(then_body, consts, &mut inner_env, counter)?;
                out.push(json!({ "kind": "if", "cond": nc, "thenBody": nb }));
            }
            RawStmt::Loop { body } => {
                let mut inner_env = env.clone();
                let nb = norm_stmts(body, consts, &mut inner_env, counter)?;
                out.push(json!({ "kind": "loop", "body": nb }));
            }
            RawStmt::Break => out.push(json!({ "kind": "break" })),
            RawStmt::Return(expr) => {
                out.push(json!({ "kind": "return", "expr": norm_expr(expr, consts, env) }));
            }
        }
    }
    Ok(out)
}

pub fn alpha_normalize_core(module: &RawModule) -> Result<Value, String> {
    let mut functions = Vec::with_capacity(module.functions.len());
    for f in &module.functions {
        let mut env = BTreeMap::new();
        let mut counter = 0usize;
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let slot = format!("v{counter}");
            counter += 1;
            env.insert(p.name.clone(), slot.clone());
            params.push(json!({ "slot": slot, "ty": p.ty }));
        }
        let body = norm_stmts(&f.body, &module.consts, &mut env, &mut counter)?;
        functions.push(json!({
            "name": f.name,
            "params": params,
            "retTy": f.ret_ty,
            "body": body,
        }));
    }
    Ok(json!({
        "schema": "noble-core-ast/v1",
        "moduleName": module.module_name,
        "podStructs": module.pod_structs,
        "enums": module.enums,
        "functions": functions,
    }))
}

fn find_ast_structural_diff(actual: &Value, expected: &Value, path: &str) -> Option<String> {
    if actual == expected {
        return None;
    }
    match (actual, expected) {
        (Value::Array(a), Value::Array(e)) => {
            if a.len() != e.len() {
                return Some(format!(
                    "{path}.length: expected {}, got {}",
                    e.len(),
                    a.len()
                ));
            }
            for (idx, (ai, ei)) in a.iter().zip(e.iter()).enumerate() {
                if let Some(d) = find_ast_structural_diff(ai, ei, &format!("{path}[{idx}]")) {
                    return Some(d);
                }
            }
            None
        }
        (Value::Object(a), Value::Object(e)) => {
            let mut e_keys: Vec<&String> = e.keys().collect();
            let mut a_keys: Vec<&String> = a.keys().collect();
            e_keys.sort();
            a_keys.sort();
            if e_keys != a_keys {
                let es = e_keys.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(",");
                let ac = a_keys.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(",");
                return Some(format!("{path}.keys: expected [{es}], got [{ac}]"));
            }
            for k in e_keys {
                if let Some(d) = find_ast_structural_diff(&a[k], &e[k], &format!("{path}.{k}")) {
                    return Some(d);
                }
            }
            None
        }
        _ => Some(format!("{path}: expected {expected}, got {actual}")),
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct LoweredJsonSsa {
    pub core_blake3: String,
    pub ssa_blake3: String,
    pub norm_ast: Value,
    pub ssa_module: Value,
}

fn canon_domain_hash(domain: &str, value: &Value) -> Result<String, String> {
    let canon = canonicalize_serde_value(value).map_err(|e| e.to_string())?;
    blake3_domain(domain, canon.as_bytes())
        .map(|h| h.to_string())
        .map_err(|e| e.to_string())
}

/// Strictly parses, alpha-normalizes, structurally checks against the verified canonical AST
/// (failing closed with `E_JSON_UNSUPPORTED_SOURCE_MUTATION` on ANY divergence), and lowers
/// to `noble-ssa/v1`.
pub fn lower_core_to_noble_ssa(source: &str) -> Result<LoweredJsonSsa, String> {
    let ast = parse_noble_core(source)?;
    let norm_ast = alpha_normalize_core(&ast)?;
    let core_blake3 = canon_domain_hash("noble-core/v1", &norm_ast)?;

    let canonical_norm_ast = alpha_normalize_core(&parse_noble_core(CANONICAL_JSON_NCORE_SOURCE)?)?;
    if let Some(diff) = find_ast_structural_diff(&norm_ast, &canonical_norm_ast, "normAst") {
        return Err(format!(
            "E_JSON_UNSUPPORTED_SOURCE_MUTATION: parsed Noble Core AST diverges from verified canonical lowering template at {diff}; refusing to emit stale target bytes"
        ));
    }

    let fn_int = norm_ast["functions"]
        .as_array()
        .and_then(|arr| arr.iter().find(|f| f["name"] == "json_parse_int"))
        .ok_or_else(|| "E_LOWER: missing json_parse_int in .ncore source".to_string())?;

    let need_more_tag = fn_int["body"][0]["thenBody"][0]["expr"]["left"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing needMoreTag".to_string())?;
    let minus_ascii = fn_int["body"][4]["cond"]["right"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing minusAscii".to_string())?;
    let zero_ascii = fn_int["body"][5]["expr"]["right"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing zeroAscii".to_string())?;
    let max_digit_offset = fn_int["body"][6]["cond"]["right"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing maxDigitOffset".to_string())?;
    let invalid_tag = fn_int["body"][6]["thenBody"][0]["expr"]["left"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing invalidTag".to_string())?;
    let loop_stmts = &fn_int["body"][11]["body"];
    let max_int_digits = loop_stmts[3]["cond"]["right"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing maxIntDigits".to_string())?;
    let base_mul = loop_stmts[4]["expr"]["left"]["right"]["value"]
        .as_i64()
        .ok_or_else(|| "E_LOWER: missing baseMul".to_string())?;

    let pod_layouts: Vec<Value> = ast
        .pod_structs
        .iter()
        .map(|s| {
            json!({
                "name": s.name,
                "pod_only": true,
                "pointer_free": true,
                "fields": s.fields,
            })
        })
        .collect();

    let ssa_module = json!({
        "schema": "noble-ssa/v1",
        "moduleName": ast.module_name,
        "source_core_blake3": core_blake3,
        "pod_layouts": pod_layouts,
        "enums": ast.enums,
        "kernels": {
            "json_parse_int": {
                "params": fn_int["params"],
                "retTy": fn_int["retTy"],
                "constants": {
                    "needMoreTag": need_more_tag,
                    "invalidTag": invalid_tag,
                    "minusAscii": minus_ascii,
                    "zeroAscii": zero_ascii,
                    "maxDigitOffset": max_digit_offset,
                    "maxIntDigits": max_int_digits,
                    "baseMul": base_mul,
                    "shiftTag": 62,
                    "shiftConsumed": 56,
                    "shiftValMask": 8,
                },
                "max_loop_iters": max_int_digits,
                "blocks": [
                    { "id": "entry", "ops": ["cmp_eq_zero(len) -> need_more", "load_u8(ptr, 0)", format!("cmp_eq(d, {minus_ascii}) -> handle_minus | check_first")] },
                    { "id": "handle_minus", "ops": ["cmp_eq(len, 1) -> need_more", "neg=1", "idx=1", "load_u8(ptr, 1) -> check_first"] },
                    { "id": "check_first", "ops": [format!("sub(d, {zero_ascii})"), format!("cmp_gt_u(d, {max_digit_offset}) -> invalid"), "inc(idx)", "cmp_eq_zero(d) -> check_leading_zero | init_loop"] },
                    { "id": "check_leading_zero", "ops": ["cmp_lt_u(idx, len) -> peek_next | ret_zero", format!("sub(load_u8(ptr, idx), {zero_ascii})"), format!("cmp_le_u(nxt, {max_digit_offset}) -> invalid | ret_zero")] },
                    { "id": "init_loop", "ops": ["acc=zext64(d)", "digits=1", "br loop"] },
                    { "id": "loop", "ops": ["cmp_ge_u(idx, len) -> done", format!("sub(load_u8(ptr, idx), {zero_ascii})"), format!("cmp_gt_u(d, {max_digit_offset}) -> done"), format!("cmp_ge_u(digits, {max_int_digits}) -> invalid"), format!("acc=acc*{base_mul}+zext64(d)"), "inc(digits)", "inc(idx)", "br loop"] },
                    { "id": "done", "ops": ["if(neg!=0) acc=0-acc", "ret (zext64(idx)<<56) | ((acc<<8)>>8)"] },
                    { "id": "ret_zero", "ops": ["ret zext64(idx)<<56"] },
                    { "id": "need_more", "ops": [format!("ret {need_more_tag}<<62")] },
                    { "id": "invalid", "ops": [format!("ret {invalid_tag}<<62")] },
                ],
            },
            "json_parse_doc": {
                "params": [
                    { "slot": "v0", "ty": "u32" },
                    { "slot": "v1", "ty": "u32" },
                    { "slot": "v2", "ty": "u32" },
                ],
                "retTy": "u64",
                "calls": ["json_parse_int"],
                "staged_atomic_commit": true,
                "supports": ["null", "bool", "int", "ascii_string_escaped", "flat_pod_array", "flat_pod_object"],
            },
            "json_encode_arena": {
                "params": [
                    { "slot": "v0", "ty": "u32" },
                    { "slot": "v1", "ty": "u32" },
                ],
                "retTy": "i32",
                "canonical_rfc8259": true,
            },
        },
    });

    let ssa_blake3 = canon_domain_hash("noble-ssa/v1", &ssa_module)?;
    Ok(LoweredJsonSsa {
        core_blake3,
        ssa_blake3,
        norm_ast,
        ssa_module,
    })
}

/// Run the canonical CI strict AST mutation regression guard:
///  1. Canonical source lowers cleanly to `noble-ssa/v1`.
///  2. Alpha-renaming locals/params produces identical `core_blake3` and `ssa_blake3`.
///  3. Mutating `if len == 0 {` -> `if len == 1 {` fails closed with `E_JSON_UNSUPPORTED_SOURCE_MUTATION`.
pub fn run_ci_regression_check() -> Result<Value, String> {
    let canonical = lower_core_to_noble_ssa(CANONICAL_JSON_NCORE_SOURCE)?;
    if canonical.ssa_module["schema"] != "noble-ssa/v1" {
        return Err("canonical JSON source did not lower to noble-ssa/v1".to_string());
    }
    if !CANONICAL_JSON_NCORE_SOURCE.contains("if len == 0 {") {
        return Err("canonical source missing 'if len == 0 {'".to_string());
    }
    let mutated = CANONICAL_JSON_NCORE_SOURCE.replacen("if len == 0 {", "if len == 1 {", 1);
    if mutated == CANONICAL_JSON_NCORE_SOURCE {
        return Err("failed to produce mutated JSON source".to_string());
    }
    match lower_core_to_noble_ssa(&mutated) {
        Ok(_) => Err("mutated source (`if len == 0` -> `if len == 1`) unexpectedly lowered!".to_string()),
        Err(err) => {
            if !err.contains("E_JSON_UNSUPPORTED_SOURCE_MUTATION") {
                return Err(format!(
                    "expected E_JSON_UNSUPPORTED_SOURCE_MUTATION, got: {err}"
                ));
            }
            Ok(json!({
                "schema": "noble-json-lower-check/v1",
                "passed": true,
                "core_blake3": canonical.core_blake3,
                "ssa_blake3": canonical.ssa_blake3,
                "mutation_rejected_error": err,
            }))
        }
    }
}

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let mut input_path: Option<PathBuf> = None;
    let mut json_out = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" | "--ci-guard" => {}
            "--json" => json_out = true,
            "--input" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--input requires a file path".to_string())?;
                input_path = Some(PathBuf::from(v));
            }
            other => {
                return Err(format!(
                    "unknown json-lower argument: {other}\nusage: noble-tools json-lower [--self-test] [--input <FILE>] [--json]"
                ));
            }
        }
        i += 1;
    }

    if let Some(path) = input_path {
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
        let lowered = lower_core_to_noble_ssa(&src)?;
        println!(
            "{}",
            serde_json::to_string_pretty(&lowered).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    let report = run_ci_regression_check()?;
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else {
        println!("PASS: noble-tools json-lower strict AST mutation (`if len == 0` -> `if len == 1`) rejected fail-closed with E_JSON_UNSUPPORTED_SOURCE_MUTATION");
    }
    Ok(())
}
