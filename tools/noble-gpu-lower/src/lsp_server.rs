//! Real JSON-RPC 2.0 / LSP 3.17 Language Server (`noble-lsp`) for `.nssa` modules
//! plus unified `noble-gpu-lower check <FILE.nssa> [--verify-alive2]` CLI UX (`GPU-HW-37`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`) with zero external LSP dependencies:
//! - Standard `Content-Length: N\r\n\r\n` stdio JSON-RPC 2.0 framing
//! - Lifecycle: `initialize`, `initialized`, `shutdown`, `exit`
//! - Live diagnostics (`textDocument/didOpen`, `didChange`, `didSave`, `didClose`
//!   -> `textDocument/publishDiagnostics`) backed by `nssa_module::lower_nssa_module_to_llvm`
//! - `textDocument/hover` on `fn` names, `struct` names, SSA `%var`s, and struct fields
//! - `textDocument/definition` on `call` sites, `struct.new`, type annotations, and `%var` uses
//! - `textDocument/codeAction` + `workspace/executeCommand` (`noble.verifyAlive2`) running
//!   pinned LLVM 21 `opt -passes=default<O3>` + live Alive2 v21.0 `alive-tv`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::ir::blake3_domain;
use crate::nssa_module::{lower_nssa_module_to_llvm, NssaModuleArtifacts};

const DEFAULT_LLVM21_BIN_DIR: &str = "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin";
const DEFAULT_ALIVE2_BIN: &str = "/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv";

static TMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

// ---------------------------------------------------------------------------
// LSP 3.17 Core Data Structures
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
pub struct LspPosition {
    pub line: u32,
    pub character: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LspRange {
    pub start: LspPosition,
    pub end: LspPosition,
}

impl LspRange {
    fn contains_strict(&self, pos: LspPosition) -> bool {
        pos >= self.start && pos < self.end
    }

    fn contains_inclusive(&self, pos: LspPosition) -> bool {
        pos >= self.start && pos <= self.end
    }

    fn overlaps(&self, other: LspRange) -> bool {
        self.start <= other.end && other.start <= self.end
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LspLocation {
    pub uri: String,
    pub range: LspRange,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LspDiagnostic {
    pub range: LspRange,
    pub severity: u32,
    pub code: String,
    pub source: String,
    pub message: String,
}

// ---------------------------------------------------------------------------
// CLI Types
// ---------------------------------------------------------------------------

/// CLI arguments for `noble-gpu-lower check <FILE.nssa> [--verify-alive2]`.
#[derive(Clone, Debug)]
pub struct CheckCliArgs {
    pub nssa_path: PathBuf,
    pub verify_alive2: bool,
    pub fn_filter: Option<String>,
}

// ---------------------------------------------------------------------------
// Source-Located Tokenizer (UTF-16 LSP Columns)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct SpanTok {
    text: String,
    line0: u32,
    start_col: u32,
    end_col: u32,
}

impl SpanTok {
    fn range(&self) -> LspRange {
        LspRange {
            start: LspPosition {
                line: self.line0,
                character: self.start_col,
            },
            end: LspPosition {
                line: self.line0,
                character: self.end_col,
            },
        }
    }

    fn line1(&self) -> u32 {
        self.line0 + 1
    }
}

fn byte_offset_to_utf16_col(line: &str, byte_idx: usize) -> u32 {
    line[..byte_idx.min(line.len())].encode_utf16().count() as u32
}

fn strip_comment(raw_line: &str) -> &str {
    let s = raw_line.split("//").next().unwrap_or(raw_line);
    s.split('#').next().unwrap_or(s)
}

fn tokenize_with_spans(src: &str) -> Vec<SpanTok> {
    let mut toks = Vec::new();
    for (line_idx, raw_line) in src.lines().enumerate() {
        let line0 = line_idx as u32;
        let code = strip_comment(raw_line);
        let bytes = code.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && (&code[i..i + 2] == "->" || &code[i..i + 2] == "=>") {
                let start_col = byte_offset_to_utf16_col(code, i);
                let end_col = byte_offset_to_utf16_col(code, i + 2);
                toks.push(SpanTok {
                    text: code[i..i + 2].to_string(),
                    line0,
                    start_col,
                    end_col,
                });
                i += 2;
                continue;
            }
            if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
                let start_col = byte_offset_to_utf16_col(code, i);
                let end_col = byte_offset_to_utf16_col(code, i + 1);
                toks.push(SpanTok {
                    text: ch.to_string(),
                    line0,
                    start_col,
                    end_col,
                });
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_ascii_whitespace()
                    || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';')
                {
                    break;
                }
                if i + 1 < bytes.len() && (&code[i..i + 2] == "->" || &code[i..i + 2] == "=>") {
                    break;
                }
                i += 1;
            }
            let start_col = byte_offset_to_utf16_col(code, start);
            let end_col = byte_offset_to_utf16_col(code, i);
            toks.push(SpanTok {
                text: code[start..i].to_string(),
                line0,
                start_col,
                end_col,
            });
        }
    }
    toks
}

// ---------------------------------------------------------------------------
// Alpha-Normalization & Symbol Table / Semantic Index
// ---------------------------------------------------------------------------

/// Computes an alpha-invariant BLAKE3 digest over a token slice by normalizing
/// every `%var` identifier in first-appearance order into `%0`, `%1`, `%2`, ...
pub fn alpha_blake3_tokens(toks: &[&str]) -> String {
    let mut map: BTreeMap<&str, String> = BTreeMap::new();
    let mut normalized = Vec::with_capacity(toks.len());
    for &t in toks {
        if t.starts_with('%') {
            let next_id = map.len();
            let norm = map
                .entry(t)
                .or_insert_with(|| format!("%{next_id}"))
                .clone();
            normalized.push(norm);
        } else {
            normalized.push(t.to_string());
        }
    }
    blake3_domain("noble-nssa-alpha/v1", normalized.join(" ").as_bytes())
}

#[derive(Clone, Debug)]
struct StructFieldInfo {
    name: String,
    ty: String,
    range: LspRange,
}

#[derive(Clone, Debug)]
struct StructInfo {
    name: String,
    name_range: LspRange,
    decl_line1: u32,
    fields: Vec<StructFieldInfo>,
    llvm_layout: String,
}

#[derive(Clone, Debug)]
struct VarInfo {
    name: String,
    ty: String,
    def_line1: u32,
    def_range: LspRange,
    kind_note: String,
}

#[derive(Clone, Debug)]
struct FnInfo {
    name: String,
    name_range: LspRange,
    decl_range: LspRange,
    decl_line1: u32,
    buf_params: Vec<String>,
    value_params: Vec<(String, String)>,
    ret_ty: String,
    signature: String,
    alpha_blake3: String,
    has_loop: bool,
    has_calls: bool,
    vars: BTreeMap<String, VarInfo>,
}

#[derive(Clone, Debug)]
enum RefTarget {
    Function(String),
    Struct(String),
    Var {
        fn_name: String,
        var_name: String,
    },
    StructField {
        struct_name: String,
        field_name: String,
    },
}

#[derive(Clone, Debug)]
struct SymbolRef {
    range: LspRange,
    target: RefTarget,
}

#[derive(Clone, Debug)]
struct DocumentAnalysis {
    source: String,
    structs: Vec<StructInfo>,
    struct_map: BTreeMap<String, usize>,
    functions: Vec<FnInfo>,
    fn_map: BTreeMap<String, usize>,
    refs: Vec<SymbolRef>,
    module_alpha_blake3: String,
    diagnostics: Vec<LspDiagnostic>,
    artifacts: Option<NssaModuleArtifacts>,
}

fn format_value_ty(raw_ty: &str, known_structs: &BTreeSet<String>) -> String {
    match raw_ty {
        "i64" => "i64".to_string(),
        "f64" => "f64".to_string(),
        other if known_structs.contains(other) => format!("struct {other}"),
        other => other.to_string(),
    }
}

fn raw_llvm_ty(ty: &str, known_structs: &BTreeSet<String>) -> String {
    match ty {
        "i64" => "i64".to_string(),
        "f64" => "double".to_string(),
        other if known_structs.contains(other) => format!("%struct.{other}"),
        other => other.to_string(),
    }
}

fn infer_operand_ty(tok: &str, vars: &BTreeMap<String, VarInfo>) -> String {
    if tok.starts_with('%') {
        return vars
            .get(tok)
            .map(|v| v.ty.clone())
            .unwrap_or_else(|| "i64".to_string());
    }
    if tok.starts_with("0x") || tok.starts_with("0X") || tok.parse::<i64>().is_ok() {
        return "i64".to_string();
    }
    if tok.parse::<f64>().is_ok() {
        return "f64".to_string();
    }
    "unknown".to_string()
}

fn index_nssa_document(src: &str) -> DocumentAnalysis {
    let toks = tokenize_with_spans(src);
    let mut structs: Vec<StructInfo> = Vec::new();
    let mut struct_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut known_structs: BTreeSet<String> = BTreeSet::new();
    let mut functions: Vec<FnInfo> = Vec::new();
    let mut fn_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut refs: Vec<SymbolRef> = Vec::new();

    // Pass 1: Collect struct definitions and function signatures/ranges first so
    // forward references and cross-function calls resolve cleanly during body indexing.
    let mut fn_body_spans: Vec<(usize, usize, usize)> = Vec::new(); // (fn_idx, body_start_tok, body_end_tok)

    let mut i = 0usize;
    while i < toks.len() {
        if toks[i].text == "struct" && i + 1 < toks.len() {
            let decl_line1 = toks[i].line1();
            let name_tok = &toks[i + 1];
            let sname = name_tok.text.clone();
            let name_range = name_tok.range();
            refs.push(SymbolRef {
                range: name_range,
                target: RefTarget::Struct(sname.clone()),
            });
            known_structs.insert(sname.clone());

            let mut fields = Vec::new();
            let mut j = i + 2;
            if j < toks.len() && toks[j].text == "{" {
                j += 1;
                while j < toks.len() && toks[j].text != "}" {
                    let fname_tok = &toks[j];
                    if j + 2 < toks.len() && toks[j + 1].text == ":" {
                        let fty_tok = &toks[j + 2];
                        refs.push(SymbolRef {
                            range: fname_tok.range(),
                            target: RefTarget::StructField {
                                struct_name: sname.clone(),
                                field_name: fname_tok.text.clone(),
                            },
                        });
                        if known_structs.contains(&fty_tok.text) {
                            refs.push(SymbolRef {
                                range: fty_tok.range(),
                                target: RefTarget::Struct(fty_tok.text.clone()),
                            });
                        }
                        fields.push(StructFieldInfo {
                            name: fname_tok.text.clone(),
                            ty: fty_tok.text.clone(),
                            range: fname_tok.range(),
                        });
                        j += 3;
                        if j < toks.len() && toks[j].text == "," {
                            j += 1;
                        }
                    } else {
                        j += 1;
                    }
                }
                if j < toks.len() && toks[j].text == "}" {
                    j += 1;
                }
            }
            let llvm_fields: Vec<String> = fields
                .iter()
                .map(|f| raw_llvm_ty(&f.ty, &known_structs))
                .collect();
            let llvm_layout = format!("%struct.{sname} = type {{ {} }}", llvm_fields.join(", "));
            let idx = structs.len();
            struct_map.entry(sname.clone()).or_insert(idx);
            structs.push(StructInfo {
                name: sname,
                name_range,
                decl_line1,
                fields,
                llvm_layout,
            });
            i = j;
            continue;
        }

        if toks[i].text == "fn" && i + 1 < toks.len() {
            let fn_start_tok = i;
            let decl_start_pos = toks[i].range().start;
            let decl_line1 = toks[i].line1();
            let name_tok = &toks[i + 1];
            let fname = name_tok.text.clone();
            let name_range = name_tok.range();
            refs.push(SymbolRef {
                range: name_range,
                target: RefTarget::Function(fname.clone()),
            });

            let mut buf_params = Vec::new();
            let mut value_params = Vec::new();
            let mut vars: BTreeMap<String, VarInfo> = BTreeMap::new();
            let mut sig_parts = Vec::new();

            let mut j = i + 2;
            if j < toks.len() && toks[j].text == "(" {
                j += 1;
                while j < toks.len() && toks[j].text != ")" {
                    if toks[j].text == "buf" && j + 1 < toks.len() {
                        let btok = &toks[j + 1];
                        buf_params.push(btok.text.clone());
                        sig_parts.push(format!("buf {}", btok.text));
                        vars.entry(btok.text.clone()).or_insert(VarInfo {
                            name: btok.text.clone(),
                            ty: "Buffer".to_string(),
                            def_line1: btok.line1(),
                            def_range: btok.range(),
                            kind_note: "linear `noalias` buffer parameter".to_string(),
                        });
                        refs.push(SymbolRef {
                            range: btok.range(),
                            target: RefTarget::Var {
                                fn_name: fname.clone(),
                                var_name: btok.text.clone(),
                            },
                        });
                        j += 2;
                    } else if toks[j].text.starts_with('%')
                        && j + 2 < toks.len()
                        && toks[j + 1].text == ":"
                    {
                        let ptok = &toks[j];
                        let ttok = &toks[j + 2];
                        let disp_ty = format_value_ty(&ttok.text, &known_structs);
                        value_params.push((ptok.text.clone(), ttok.text.clone()));
                        sig_parts.push(format!("{}: {}", ptok.text, ttok.text));
                        vars.entry(ptok.text.clone()).or_insert(VarInfo {
                            name: ptok.text.clone(),
                            ty: disp_ty,
                            def_line1: ptok.line1(),
                            def_range: ptok.range(),
                            kind_note: "function value parameter".to_string(),
                        });
                        refs.push(SymbolRef {
                            range: ptok.range(),
                            target: RefTarget::Var {
                                fn_name: fname.clone(),
                                var_name: ptok.text.clone(),
                            },
                        });
                        if known_structs.contains(&ttok.text) {
                            refs.push(SymbolRef {
                                range: ttok.range(),
                                target: RefTarget::Struct(ttok.text.clone()),
                            });
                        }
                        j += 3;
                    } else {
                        j += 1;
                    }
                    if j < toks.len() && toks[j].text == "," {
                        j += 1;
                    }
                }
                if j < toks.len() && toks[j].text == ")" {
                    j += 1;
                }
            }

            let mut ret_ty = "i64".to_string();
            if j + 1 < toks.len() && toks[j].text == "->" {
                let rtok = &toks[j + 1];
                ret_ty = rtok.text.clone();
                if known_structs.contains(&ret_ty) {
                    refs.push(SymbolRef {
                        range: rtok.range(),
                        target: RefTarget::Struct(ret_ty.clone()),
                    });
                }
                j += 2;
            }

            let body_start = j;
            let mut body_end = j;
            let mut decl_end_pos = toks
                .get(j.saturating_sub(1))
                .map(|t| t.range().end)
                .unwrap_or(name_range.end);
            if j < toks.len() && toks[j].text == "{" {
                let mut depth = 0usize;
                while j < toks.len() {
                    if toks[j].text == "{" {
                        depth += 1;
                    } else if toks[j].text == "}" {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            decl_end_pos = toks[j].range().end;
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
                body_end = j;
            }

            let fn_tok_strs: Vec<&str> = toks[fn_start_tok..body_end.min(toks.len())]
                .iter()
                .map(|t| t.text.as_str())
                .collect();
            let alpha_blake3 = alpha_blake3_tokens(&fn_tok_strs);
            let signature = format!("fn {fname}({}) -> {ret_ty}", sig_parts.join(", "));
            let fn_idx = functions.len();
            fn_map.entry(fname.clone()).or_insert(fn_idx);
            functions.push(FnInfo {
                name: fname,
                name_range,
                decl_range: LspRange {
                    start: decl_start_pos,
                    end: decl_end_pos,
                },
                decl_line1,
                buf_params,
                value_params,
                ret_ty,
                signature,
                alpha_blake3,
                has_loop: false,
                has_calls: false,
                vars,
            });
            fn_body_spans.push((fn_idx, body_start, body_end));
            i = j.max(i + 1);
            continue;
        }

        i += 1;
    }

    // Build callee return type map for inferring `%x = call foo(...)`
    let fn_ret_types: BTreeMap<String, String> = functions
        .iter()
        .map(|f| (f.name.clone(), format_value_ty(&f.ret_ty, &known_structs)))
        .collect();

    // Build struct field lookup map for inferring `%x = struct.get %s, field`
    let struct_field_types: BTreeMap<(String, String), String> = structs
        .iter()
        .flat_map(|s| {
            let sname = s.name.clone();
            let ks = &known_structs;
            s.fields
                .iter()
                .map(move |f| ((sname.clone(), f.name.clone()), format_value_ty(&f.ty, ks)))
        })
        .collect();

    // Pass 2: Walk each function body to infer `%var` types and collect call/struct/var references.
    for (fn_idx, body_start, body_end) in fn_body_spans {
        let fname = functions[fn_idx].name.clone();
        let mut vars = std::mem::take(&mut functions[fn_idx].vars);
        let mut has_loop = false;
        let mut has_calls = false;
        let end = body_end.min(toks.len());
        let mut k = body_start;

        while k < end {
            let t = &toks[k];
            match t.text.as_str() {
                "iterate" => {
                    has_loop = true;
                    // iterate <count> (%idx [, %acc = <init>]) { ... }
                    if let Some(lparen) = (k + 1..end).find(|&p| toks[p].text == "(") {
                        if lparen + 1 < end && toks[lparen + 1].text.starts_with('%') {
                            let idx_tok = &toks[lparen + 1];
                            vars.entry(idx_tok.text.clone()).or_insert(VarInfo {
                                name: idx_tok.text.clone(),
                                ty: "i64".to_string(),
                                def_line1: idx_tok.line1(),
                                def_range: idx_tok.range(),
                                kind_note: "loop index variable".to_string(),
                            });
                        }
                        if lparen + 5 < end
                            && toks[lparen + 2].text == ","
                            && toks[lparen + 3].text.starts_with('%')
                            && toks[lparen + 4].text == "="
                        {
                            let acc_tok = &toks[lparen + 3];
                            let init_ty = infer_operand_ty(&toks[lparen + 5].text, &vars);
                            vars.entry(acc_tok.text.clone()).or_insert(VarInfo {
                                name: acc_tok.text.clone(),
                                ty: init_ty,
                                def_line1: acc_tok.line1(),
                                def_range: acc_tok.range(),
                                kind_note: "loop accumulator variable".to_string(),
                            });
                        }
                    }
                    k += 1;
                }
                "inl" | "inr"
                    if k + 3 < end && toks[k + 1].text == "(" && toks[k + 3].text == ")" =>
                {
                    let btok = &toks[k + 2];
                    if btok.text.starts_with('%') {
                        vars.entry(btok.text.clone()).or_insert(VarInfo {
                            name: btok.text.clone(),
                            ty: "i64".to_string(),
                            def_line1: btok.line1(),
                            def_range: btok.range(),
                            kind_note: "sum case branch binding".to_string(),
                        });
                        refs.push(SymbolRef {
                            range: btok.range(),
                            target: RefTarget::Var {
                                fn_name: fname.clone(),
                                var_name: btok.text.clone(),
                            },
                        });
                    }
                    k += 4;
                }
                "(" if k + 6 < end
                    && toks[k + 1].text.starts_with('%')
                    && toks[k + 2].text == ","
                    && toks[k + 3].text.starts_with('%')
                    && toks[k + 4].text == ")"
                    && toks[k + 5].text == "="
                    && toks[k + 6].text == "unpair" =>
                {
                    let ltok = &toks[k + 1];
                    let rtok = &toks[k + 3];
                    let (lty, rty) = if k + 7 < end {
                        let src_ty = infer_operand_ty(&toks[k + 7].text, &vars);
                        split_pair_ty(&src_ty)
                    } else {
                        ("i64".to_string(), "i64".to_string())
                    };
                    vars.entry(ltok.text.clone()).or_insert(VarInfo {
                        name: ltok.text.clone(),
                        ty: lty,
                        def_line1: ltok.line1(),
                        def_range: ltok.range(),
                        kind_note: "unpair left SSA binding".to_string(),
                    });
                    vars.entry(rtok.text.clone()).or_insert(VarInfo {
                        name: rtok.text.clone(),
                        ty: rty,
                        def_line1: rtok.line1(),
                        def_range: rtok.range(),
                        kind_note: "unpair right SSA binding".to_string(),
                    });
                    refs.push(SymbolRef {
                        range: ltok.range(),
                        target: RefTarget::Var {
                            fn_name: fname.clone(),
                            var_name: ltok.text.clone(),
                        },
                    });
                    refs.push(SymbolRef {
                        range: rtok.range(),
                        target: RefTarget::Var {
                            fn_name: fname.clone(),
                            var_name: rtok.text.clone(),
                        },
                    });
                    k += 7;
                }
                s if s.starts_with('%') && k + 2 < end && toks[k + 1].text == "=" => {
                    let dst_tok = &toks[k];
                    let rhs_tok = &toks[k + 2];
                    refs.push(SymbolRef {
                        range: dst_tok.range(),
                        target: RefTarget::Var {
                            fn_name: fname.clone(),
                            var_name: dst_tok.text.clone(),
                        },
                    });
                    let (inferred_ty, note) = match rhs_tok.text.as_str() {
                        "call" => {
                            has_calls = true;
                            let callee = toks.get(k + 3).map(|c| c.text.as_str()).unwrap_or("");
                            if let Some(ctok) = toks.get(k + 3) {
                                refs.push(SymbolRef {
                                    range: ctok.range(),
                                    target: RefTarget::Function(ctok.text.clone()),
                                });
                            }
                            let ty = fn_ret_types
                                .get(callee)
                                .cloned()
                                .unwrap_or_else(|| "i64".to_string());
                            (ty, format!("result of `call {callee}(...)`"))
                        }
                        "struct.new" => {
                            let sname = toks.get(k + 3).map(|c| c.text.as_str()).unwrap_or("");
                            if let Some(stok) = toks.get(k + 3) {
                                refs.push(SymbolRef {
                                    range: stok.range(),
                                    target: RefTarget::Struct(stok.text.clone()),
                                });
                            }
                            // Also record struct field refs inside `{ field: val, ... }`
                            if k + 4 < end && toks[k + 4].text == "{" {
                                let mut m = k + 5;
                                while m < end && toks[m].text != "}" {
                                    if m + 1 < end && toks[m + 1].text == ":" {
                                        refs.push(SymbolRef {
                                            range: toks[m].range(),
                                            target: RefTarget::StructField {
                                                struct_name: sname.to_string(),
                                                field_name: toks[m].text.clone(),
                                            },
                                        });
                                        m += 2;
                                    } else {
                                        m += 1;
                                    }
                                }
                            }
                            (
                                format!("struct {sname}"),
                                format!("flat zero-`alloca` value of `struct {sname}`"),
                            )
                        }
                        "struct.get" => {
                            let src_var = toks.get(k + 3).map(|c| c.text.as_str()).unwrap_or("");
                            let field_tok = toks.get(k + 5);
                            let src_struct_name = vars
                                .get(src_var)
                                .and_then(|v| v.ty.strip_prefix("struct "))
                                .map(ToString::to_string);
                            let ty = match (&src_struct_name, field_tok) {
                                (Some(sn), Some(ft)) => {
                                    refs.push(SymbolRef {
                                        range: ft.range(),
                                        target: RefTarget::StructField {
                                            struct_name: sn.clone(),
                                            field_name: ft.text.clone(),
                                        },
                                    });
                                    struct_field_types
                                        .get(&(sn.clone(), ft.text.clone()))
                                        .cloned()
                                        .unwrap_or_else(|| "i64".to_string())
                                }
                                _ => "i64".to_string(),
                            };
                            (ty, "extracted struct field value".to_string())
                        }
                        "slice.view" => (
                            "Slice".to_string(),
                            "bounds-checked linear slice view".to_string(),
                        ),
                        "slice.load" | "buf.load" | "slice.len" | "f64.to_i64" => {
                            ("i64".to_string(), "SSA scalar `i64` binding".to_string())
                        }
                        "fslice.load" | "fbuf.load" | "i64.to_f64" => {
                            ("f64".to_string(), "SSA scalar `f64` binding".to_string())
                        }
                        "inl" | "inr" => ("sum".to_string(), "tagged sum ADT value".to_string()),
                        "pair" => {
                            let t1 = toks
                                .get(k + 3)
                                .map(|a| infer_operand_ty(&a.text, &vars))
                                .unwrap_or_else(|| "i64".to_string());
                            let t2 = toks
                                .get(k + 5)
                                .map(|b| infer_operand_ty(&b.text, &vars))
                                .unwrap_or_else(|| "i64".to_string());
                            (format!("pair({t1}, {t2})"), "SSA pair value".to_string())
                        }
                        "iterate" => {
                            has_loop = true;
                            let acc_ty = find_iterate_acc_init_ty(&toks[k + 2..end], &vars);
                            (acc_ty, "SSA loop accumulator result".to_string())
                        }
                        "if" | "case" => {
                            // Infer from first `yield <op>` inside the construct if possible, else i64
                            let yty = infer_branch_yield_ty(&toks[k + 2..end], &vars);
                            (yty, format!("SSA `{}` merge value", rhs_tok.text))
                        }
                        op if op.starts_with("f64.") => {
                            ("f64".to_string(), format!("result of `{op}`"))
                        }
                        op if op.starts_with("i64.") => {
                            ("i64".to_string(), format!("result of `{op}`"))
                        }
                        op => ("i64".to_string(), format!("SSA binding from `{op}`")),
                    };

                    vars.entry(dst_tok.text.clone()).or_insert(VarInfo {
                        name: dst_tok.text.clone(),
                        ty: inferred_ty,
                        def_line1: dst_tok.line1(),
                        def_range: dst_tok.range(),
                        kind_note: note,
                    });
                    k += 2;
                }
                s if s.starts_with('%') => {
                    refs.push(SymbolRef {
                        range: t.range(),
                        target: RefTarget::Var {
                            fn_name: fname.clone(),
                            var_name: t.text.clone(),
                        },
                    });
                    k += 1;
                }
                _ => {
                    k += 1;
                }
            }
        }

        functions[fn_idx].vars = vars;
        functions[fn_idx].has_loop = has_loop;
        functions[fn_idx].has_calls = has_calls;
    }

    // Compute module-level alpha_blake3 combining struct layouts and per-fn alpha hashes.
    let mut mod_parts = Vec::new();
    for s in &structs {
        mod_parts.push(format!("struct:{}:{}", s.name, s.llvm_layout));
    }
    for f in &functions {
        mod_parts.push(format!("fn:{}:{}", f.name, f.alpha_blake3));
    }
    let module_alpha_blake3 = if mod_parts.is_empty() {
        blake3_domain("noble-nssa-module-alpha/v1", src.as_bytes())
    } else {
        blake3_domain("noble-nssa-module-alpha/v1", mod_parts.join("|").as_bytes())
    };

    // Authoritative lowering & verification via `nssa_module::lower_nssa_module_to_llvm`.
    let entry_name = functions.last().map(|f| f.name.as_str()).unwrap_or("main");
    let (diagnostics, artifacts) =
        match lower_nssa_module_to_llvm(src, entry_name, "document.nssa", ".", false) {
            Ok(art) => (Vec::new(), Some(art)),
            Err(err_msg) => {
                let diag = parse_error_to_diagnostic(src, &err_msg, &functions);
                (vec![diag], None)
            }
        };

    DocumentAnalysis {
        source: src.to_string(),
        structs,
        struct_map,
        functions,
        fn_map,
        refs,
        module_alpha_blake3,
        diagnostics,
        artifacts,
    }
}

fn split_pair_ty(ty: &str) -> (String, String) {
    if let Some(inner) = ty.strip_prefix("pair(").and_then(|s| s.strip_suffix(')')) {
        if let Some((a, b)) = inner.split_once(',') {
            return (a.trim().to_string(), b.trim().to_string());
        }
    }
    ("i64".to_string(), "i64".to_string())
}

fn find_iterate_acc_init_ty(slice: &[SpanTok], vars: &BTreeMap<String, VarInfo>) -> String {
    if let Some(lparen) = slice.iter().position(|t| t.text == "(") {
        if lparen + 5 < slice.len()
            && slice[lparen + 2].text == ","
            && slice[lparen + 4].text == "="
        {
            return infer_operand_ty(&slice[lparen + 5].text, vars);
        }
    }
    "i64".to_string()
}

fn infer_branch_yield_ty(slice: &[SpanTok], vars: &BTreeMap<String, VarInfo>) -> String {
    let mut depth = 0usize;
    let mut saw_open = false;
    for idx in 0..slice.len() {
        let txt = slice[idx].text.as_str();
        if txt == "{" {
            depth += 1;
            saw_open = true;
        } else if txt == "}" {
            depth = depth.saturating_sub(1);
            if saw_open && depth == 0 {
                break;
            }
        } else if txt == "yield" && depth == 1 && idx + 1 < slice.len() {
            let ytok = &slice[idx + 1].text;
            let ty = infer_operand_ty(ytok, vars);
            if ty != "unknown" {
                return ty;
            }
        }
    }
    "i64".to_string()
}

// ---------------------------------------------------------------------------
// Diagnostic Extraction from `nssa_module` Errors
// ---------------------------------------------------------------------------

fn extract_error_code(err: &str) -> String {
    let first = err.split_whitespace().next().unwrap_or("");
    let cleaned = first.trim_end_matches(':');
    if cleaned.starts_with("E_") && cleaned.len() > 2 {
        cleaned.to_string()
    } else {
        "E_PARSE".to_string()
    }
}

fn extract_1based_line(err: &str) -> Option<u32> {
    let marker = "(line ";
    let idx = err.find(marker)?;
    let rest = &err[idx + marker.len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<u32>().ok().filter(|&n| n >= 1)
}

fn extract_backticked_tokens(err: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = err;
    while let Some(start) = rest.find('`') {
        let after = &rest[start + 1..];
        if let Some(end) = after.find('`') {
            out.push(&after[..end]);
            rest = &after[end + 1..];
        } else {
            break;
        }
    }
    out
}

fn find_token_col_on_line(raw_line: &str, needle: &str) -> Option<(u32, u32)> {
    if needle.is_empty() {
        return None;
    }
    let code = strip_comment(raw_line);
    let mut search_from = 0usize;
    while let Some(rel) = code[search_from..].find(needle) {
        let pos = search_from + rel;
        let end = pos + needle.len();
        let left_ok = pos == 0
            || !matches!(
                code.as_bytes()[pos - 1] as char,
                'a'..='z' | 'A'..='Z' | '0'..='9' | '_' | '%'
            );
        let right_ok = end == code.len()
            || !matches!(
                code.as_bytes()[end] as char,
                'a'..='z' | 'A'..='Z' | '0'..='9' | '_'
            );
        if left_ok && right_ok {
            return Some((
                byte_offset_to_utf16_col(code, pos),
                byte_offset_to_utf16_col(code, end),
            ));
        }
        search_from = pos + 1;
    }
    None
}

fn parse_error_to_diagnostic(src: &str, err: &str, functions: &[FnInfo]) -> LspDiagnostic {
    let code = extract_error_code(err);
    let lines: Vec<&str> = src.lines().collect();
    let backticked = extract_backticked_tokens(err);

    // Determine 0-indexed line number
    let line0: u32 = if let Some(l1) = extract_1based_line(err) {
        l1.saturating_sub(1)
            .min(lines.len().saturating_sub(1) as u32)
    } else if let Some(found_line) = find_fallback_line(&lines, &backticked, functions) {
        found_line
    } else if code == "E_PARSE_EOF" {
        lines.len().saturating_sub(1) as u32
    } else {
        0
    };

    let raw_line = lines.get(line0 as usize).copied().unwrap_or("");

    // Prefer highlighting the specific offending symbol on that line (check backticked
    // tokens from right to left so e.g. `field` wins over `StructName`).
    let (start_col, end_col) = backticked
        .iter()
        .rev()
        .find_map(|tok| find_token_col_on_line(raw_line, tok))
        .unwrap_or_else(|| {
            let trimmed_start = raw_line.len() - raw_line.trim_start().len();
            let trimmed_end = raw_line.trim_end().len().max(trimmed_start);
            (
                byte_offset_to_utf16_col(raw_line, trimmed_start),
                byte_offset_to_utf16_col(raw_line, trimmed_end),
            )
        });

    LspDiagnostic {
        range: LspRange {
            start: LspPosition {
                line: line0,
                character: start_col,
            },
            end: LspPosition {
                line: line0,
                character: end_col,
            },
        },
        severity: 1, // Error
        code,
        source: "noble-lsp".to_string(),
        message: err.to_string(),
    }
}

fn find_fallback_line(lines: &[&str], backticked: &[&str], functions: &[FnInfo]) -> Option<u32> {
    for tok in backticked.iter().rev() {
        if tok.starts_with('%') {
            for (idx, line) in lines.iter().enumerate() {
                if find_token_col_on_line(line, tok).is_some() {
                    return Some(idx as u32);
                }
            }
        }
        if let Some(f) = functions.iter().find(|f| f.name == *tok) {
            return Some(f.decl_line1.saturating_sub(1));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Hover, Go-to-Definition, Code Actions
// ---------------------------------------------------------------------------

impl DocumentAnalysis {
    fn ref_at(&self, pos: LspPosition) -> Option<&SymbolRef> {
        self.refs
            .iter()
            .find(|r| r.range.contains_strict(pos))
            .or_else(|| self.refs.iter().find(|r| r.range.contains_inclusive(pos)))
    }

    fn hover_at(&self, pos: LspPosition) -> Option<Value> {
        let sym = self.ref_at(pos)?;
        let markdown = match &sym.target {
            RefTarget::Function(fn_name) => {
                let f = self.fn_map.get(fn_name).map(|&idx| &self.functions[idx])?;
                let (zero_alloca_str, noalias_str) = match &self.artifacts {
                    Some(art) => (
                        if art.zero_alloca_verified {
                            "verified (0 `alloca`)"
                        } else {
                            "unverified"
                        },
                        if art.affine_cert.proven_disjoint_buffers && art.llvm_audit.passed {
                            "proven disjoint (`noalias` LLVM audit passed)"
                        } else {
                            "unverified"
                        },
                    ),
                    None => ("pending (module has diagnostics)", "pending"),
                };
                format!(
                    "```nssa\n{}\n```\n\n- **alpha_blake3**: `{}`\n- **zero_alloca**: {}\n- **noalias provenance**: {}\n- **buffers**: {} | **defined**: line {}",
                    f.signature,
                    f.alpha_blake3,
                    zero_alloca_str,
                    noalias_str,
                    f.buf_params.len(),
                    f.decl_line1
                )
            }
            RefTarget::Struct(struct_name) => {
                let s = self
                    .struct_map
                    .get(struct_name)
                    .map(|&idx| &self.structs[idx])?;
                let fields_block: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| format!("  {}: {},", f.name, f.ty))
                    .collect();
                format!(
                    "```nssa\nstruct {} {{\n{}\n}}\n```\n\n- **Flat zero-`alloca` layout**: `{}`\n- **Fields**: {} | **defined**: line {}",
                    s.name,
                    fields_block.join("\n"),
                    s.llvm_layout,
                    s.fields.len(),
                    s.decl_line1
                )
            }
            RefTarget::Var { fn_name, var_name } => {
                let f = self.fn_map.get(fn_name).map(|&idx| &self.functions[idx])?;
                let v = f.vars.get(var_name)?;
                format!(
                    "```nssa\n{}: {}\n```\n\n- **Type**: `{}`\n- **Defined at**: line {} (in `{}`)\n- **Kind**: {}",
                    v.name, v.ty, v.ty, v.def_line1, f.name, v.kind_note
                )
            }
            RefTarget::StructField {
                struct_name,
                field_name,
            } => {
                let s = self
                    .struct_map
                    .get(struct_name)
                    .map(|&idx| &self.structs[idx])?;
                let fld = s.fields.iter().find(|f| f.name == *field_name)?;
                format!(
                    "```nssa\n{}.{}: {}\n```\n\n- **Struct**: `{}` (line {})\n- **Field defined at**: line {}",
                    s.name,
                    fld.name,
                    fld.ty,
                    s.name,
                    s.decl_line1,
                    fld.range.start.line + 1
                )
            }
        };

        Some(json!({
            "contents": {
                "kind": "markdown",
                "value": markdown,
            },
            "range": sym.range,
        }))
    }

    fn definition_at(&self, uri: &str, pos: LspPosition) -> Option<LspLocation> {
        let sym = self.ref_at(pos)?;
        let range = match &sym.target {
            RefTarget::Function(fn_name) => self
                .fn_map
                .get(fn_name)
                .map(|&idx| self.functions[idx].name_range)?,
            RefTarget::Struct(struct_name) => self
                .struct_map
                .get(struct_name)
                .map(|&idx| self.structs[idx].name_range)?,
            RefTarget::Var { fn_name, var_name } => {
                let f = self.fn_map.get(fn_name).map(|&idx| &self.functions[idx])?;
                f.vars.get(var_name)?.def_range
            }
            RefTarget::StructField {
                struct_name,
                field_name,
            } => {
                let s = self
                    .struct_map
                    .get(struct_name)
                    .map(|&idx| &self.structs[idx])?;
                s.fields.iter().find(|f| f.name == *field_name)?.range
            }
        };
        Some(LspLocation {
            uri: uri.to_string(),
            range,
        })
    }

    fn code_actions_for(&self, uri: &str, range: Option<LspRange>) -> Vec<Value> {
        let mut selected: Vec<&FnInfo> = match range {
            Some(req_range) => self
                .functions
                .iter()
                .filter(|f| f.decl_range.overlaps(req_range))
                .collect(),
            None => Vec::new(),
        };
        if selected.is_empty() {
            selected = self.functions.iter().collect();
        }
        selected
            .into_iter()
            .map(|f| {
                let title = format!("Verify with Alive2 v21.0 ({})", f.name);
                json!({
                    "title": title,
                    "kind": "source.verify.alive2",
                    "command": {
                        "title": title,
                        "command": "noble.verifyAlive2",
                        "arguments": [
                            {
                                "uri": uri,
                                "fn_name": f.name,
                            }
                        ]
                    }
                })
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Live Alive2 v21.0 Verification Engine
// ---------------------------------------------------------------------------

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        let seq = TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("{prefix}_{pid}_{seq}"));
        std::fs::create_dir_all(&dir)
            .map_err(|e| format!("failed creating temp dir {}: {e}", dir.display()))?;
        Ok(Self { path: dir })
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn env_or(key: &str, default: &str) -> String {
    std::env::var(key)
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| default.to_string())
}

fn run_cmd_capture(bin: &str, args: &[&str]) -> Result<(i32, String, String), String> {
    let out = Command::new(bin)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("failed executing `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

fn alive2_output_is_sound(rc: i32, stdout: &str) -> bool {
    rc == 0
        && stdout.contains("Transformation seems to be correct!")
        && stdout.contains("0 incorrect transformations")
}

fn extract_alive2_summary(stdout: &str) -> String {
    let summary_lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.contains("correct transformations")
                || l.contains("incorrect transformations")
                || l.contains("Transformation seems to be correct!")
        })
        .collect();
    if summary_lines.is_empty() {
        stdout
            .trim()
            .lines()
            .take(4)
            .collect::<Vec<_>>()
            .join(" | ")
    } else {
        summary_lines.join(" | ")
    }
}

/// Compiles `.nssa` to `raw.ll` -> `opt -passes=default<O3>` -> `o3.ll` and runs
/// pinned Alive2 v21.0 `alive-tv --disable-poison-input --disable-undef-input` on `fn_name`.
fn verify_nssa_fn_with_alive2(analysis: &DocumentAnalysis, fn_name: &str) -> Result<Value, String> {
    let t0 = Instant::now();
    let fn_info = analysis
        .fn_map
        .get(fn_name)
        .map(|&idx| &analysis.functions[idx])
        .ok_or_else(|| format!("E_UNKNOWN_FN: function `{fn_name}` not found in document"))?;

    let art = match &analysis.artifacts {
        Some(a) => a.clone(),
        None => lower_nssa_module_to_llvm(&analysis.source, fn_name, "document.nssa", ".", false)?,
    };

    let llvm_bin_dir = env_or("NOBLE_LLVM21_BIN_DIR", DEFAULT_LLVM21_BIN_DIR);
    let opt_bin = format!("{llvm_bin_dir}/opt");
    let alive_bin = env_or("NOBLE_ALIVE2_BIN", DEFAULT_ALIVE2_BIN);

    let tmp = TempDirGuard::new("noble_lsp_alive2")?;
    let raw_ll = tmp.path.join("raw.ll");
    let o3_ll = tmp.path.join("o3.ll");
    let inlined_ll = tmp.path.join("inlined.ll");

    std::fs::write(&raw_ll, &art.llvm_x86_64_ir).map_err(|e| e.to_string())?;

    let raw_s = raw_ll.to_string_lossy().into_owned();
    let o3_s = o3_ll.to_string_lossy().into_owned();
    let inlined_s = inlined_ll.to_string_lossy().into_owned();

    let (opt_rc, _opt_out, opt_err) = run_cmd_capture(
        &opt_bin,
        &["-passes=default<O3>", "-S", &raw_s, "-o", &o3_s],
    )?;
    if opt_rc != 0 {
        return Err(format!("opt -passes=default<O3> failed: {opt_err}"));
    }

    let func_flag = format!("--func={fn_name}");
    let (mut arc, mut aout, mut aerr) = run_cmd_capture(
        &alive_bin,
        &[
            "--disable-poison-input",
            "--disable-undef-input",
            &func_flag,
            &raw_s,
            &o3_s,
        ],
    )?;
    let mut mode = "raw_vs_o3";

    // Cross-function calls get inlined by -O3; if direct raw.ll vs o3.ll does not verify
    // because the callee body was inlined, compare post-inline IR vs -O3 IR.
    if !alive2_output_is_sound(arc, &aout) && fn_info.has_calls {
        let (irc, _, ierr) = run_cmd_capture(
            &opt_bin,
            &["-passes=inline", "-S", &raw_s, "-o", &inlined_s],
        )?;
        if irc == 0 {
            let (arc2, aout2, aerr2) = run_cmd_capture(
                &alive_bin,
                &[
                    "--disable-poison-input",
                    "--disable-undef-input",
                    &func_flag,
                    &inlined_s,
                    &o3_s,
                ],
            )?;
            arc = arc2;
            aout = aout2;
            aerr = aerr2;
            mode = "inlined_vs_o3";
        } else {
            return Err(format!("opt -passes=inline failed: {ierr}"));
        }
    }

    let elapsed_ms = t0.elapsed().as_millis() as u64;
    if alive2_output_is_sound(arc, &aout) {
        Ok(json!({
            "status": "ok",
            "outcome": "sound",
            "fn_name": fn_name,
            "alpha_blake3": fn_info.alpha_blake3,
            "alive2_mode": mode,
            "alive2_summary": extract_alive2_summary(&aout),
            "elapsed_ms": elapsed_ms,
        }))
    } else {
        Ok(json!({
            "status": "error",
            "outcome": "unsound",
            "fn_name": fn_name,
            "alpha_blake3": fn_info.alpha_blake3,
            "alive2_mode": mode,
            "exit_code": arc,
            "stdout": aout,
            "stderr": aerr,
            "elapsed_ms": elapsed_ms,
        }))
    }
}

// ---------------------------------------------------------------------------
// Unified `noble-gpu-lower check <FILE.nssa> [--verify-alive2]` CLI
// ---------------------------------------------------------------------------

pub fn run_check_cli(args: &CheckCliArgs) -> Result<(Value, bool), String> {
    let t0 = Instant::now();
    let src = std::fs::read_to_string(&args.nssa_path)
        .map_err(|e| format!("failed reading {}: {e}", args.nssa_path.display()))?;
    let analysis = index_nssa_document(&src);

    let structs_json: Vec<Value> = analysis
        .structs
        .iter()
        .map(|s| {
            json!({
                "name": s.name,
                "line": s.decl_line1,
                "fields": s.fields.iter().map(|f| vec![f.name.clone(), f.ty.clone()]).collect::<Vec<_>>(),
                "llvm_layout": s.llvm_layout,
            })
        })
        .collect();

    let functions_json: Vec<Value> = analysis
        .functions
        .iter()
        .map(|f| {
            json!({
                "name": f.name,
                "line": f.decl_line1,
                "signature": f.signature,
                "num_buffers": f.buf_params.len(),
                "value_params": f.value_params.iter().map(|(_, t)| t.clone()).collect::<Vec<_>>(),
                "ret_ty": f.ret_ty,
                "alpha_blake3": f.alpha_blake3,
                "has_loop": f.has_loop,
            })
        })
        .collect();

    let valid = analysis.diagnostics.is_empty() && analysis.artifacts.is_some();
    let (raw_source_blake3, zero_alloca, affine_proven_disjoint, llvm_audit_passed) =
        match &analysis.artifacts {
            Some(art) => (
                art.raw_source_blake3.clone(),
                art.zero_alloca_verified,
                art.affine_cert.proven_disjoint_buffers,
                art.llvm_audit.passed,
            ),
            None => (
                blake3_domain("nssa-module-raw/v1", src.as_bytes()),
                false,
                false,
                false,
            ),
        };

    let mut alive2_json: Value = Value::Null;
    let mut alive2_ok = true;

    if args.verify_alive2 && valid {
        let mut verified = Vec::new();
        let mut skipped_loops = Vec::new();

        for f in &analysis.functions {
            if let Some(ref only) = args.fn_filter {
                if &f.name != only {
                    continue;
                }
            }
            if f.has_loop && args.fn_filter.is_none() {
                skipped_loops.push(f.name.clone());
                continue;
            }
            let res = verify_nssa_fn_with_alive2(&analysis, &f.name)?;
            if res.get("outcome").and_then(Value::as_str) != Some("sound") {
                alive2_ok = false;
            }
            verified.push(res);
        }

        let outcome = if !alive2_ok {
            "unsound"
        } else if !verified.is_empty() {
            "sound"
        } else {
            "skipped_loops_only"
        };

        alive2_json = json!({
            "status": if alive2_ok { "ok" } else { "error" },
            "outcome": outcome,
            "verified_functions": verified,
            "skipped_loop_functions": skipped_loops,
        });
    }

    let overall_ok = valid && alive2_ok;
    let payload = json!({
        "status": if overall_ok { "ok" } else { "error" },
        "schema": "noble-nssa-check/v1",
        "file": args.nssa_path.display().to_string(),
        "valid": valid,
        "diagnostics": analysis.diagnostics,
        "module_alpha_blake3": analysis.module_alpha_blake3,
        "raw_source_blake3": raw_source_blake3,
        "zero_alloca": zero_alloca,
        "affine_proven_disjoint": affine_proven_disjoint,
        "llvm_audit_passed": llvm_audit_passed,
        "symbols": {
            "structs": structs_json,
            "functions": functions_json,
        },
        "alive2": alive2_json,
        "elapsed_ms": t0.elapsed().as_millis() as u64,
    });

    Ok((payload, overall_ok))
}

// ---------------------------------------------------------------------------
// JSON-RPC 2.0 / LSP 3.17 Transport & Server State Machine
// ---------------------------------------------------------------------------

pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;
    let mut line = String::new();

    loop {
        line.clear();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed reading LSP header: {e}"))?;
        if n == 0 {
            if !saw_any_header {
                return Ok(None);
            }
            return Err("unexpected EOF while reading LSP headers".to_string());
        }
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            if saw_any_header {
                break;
            }
            continue;
        }
        saw_any_header = true;
        if let Some((name, val)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("Content-Length") {
                let len = val
                    .trim()
                    .parse::<usize>()
                    .map_err(|e| format!("invalid Content-Length `{val}`: {e}"))?;
                content_length = Some(len);
            }
        }
    }

    let len = content_length.ok_or_else(|| "missing Content-Length header".to_string())?;
    let mut body = vec![0u8; len];
    reader
        .read_exact(&mut body)
        .map_err(|e| format!("failed reading LSP body ({len} bytes): {e}"))?;
    let val: Value =
        serde_json::from_slice(&body).map_err(|e| format!("invalid JSON-RPC body: {e}"))?;
    Ok(Some(val))
}

pub fn write_lsp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), String> {
    let payload = serde_json::to_string(msg).map_err(|e| e.to_string())?;
    write!(
        writer,
        "Content-Length: {}\r\n\r\n{}",
        payload.len(),
        payload
    )
    .map_err(|e| format!("failed writing LSP message: {e}"))?;
    writer
        .flush()
        .map_err(|e| format!("failed flushing LSP output: {e}"))
}

struct OpenDocument {
    version: Option<i64>,
    analysis: DocumentAnalysis,
}

pub struct LspServer {
    documents: BTreeMap<String, OpenDocument>,
    initialized: bool,
    shutdown_requested: bool,
}

impl Default for LspServer {
    fn default() -> Self {
        Self::new()
    }
}

impl LspServer {
    pub fn new() -> Self {
        Self {
            documents: BTreeMap::new(),
            initialized: false,
            shutdown_requested: false,
        }
    }

    /// Handles one incoming JSON-RPC 2.0 message, returning zero or more outgoing
    /// JSON-RPC responses/notifications plus an optional exit code when `exit` arrives.
    pub fn handle_message(&mut self, msg: &Value) -> (Vec<Value>, Option<i32>) {
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        match method {
            "initialize" => {
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": 1,
                        "hoverProvider": true,
                        "definitionProvider": true,
                        "codeActionProvider": true,
                        "executeCommandProvider": {
                            "commands": ["noble.verifyAlive2"]
                        }
                    },
                    "serverInfo": {
                        "name": "noble-lsp",
                        "version": "0.1.0"
                    }
                });
                (vec![ok_response(id, result)], None)
            }
            "initialized" => {
                self.initialized = true;
                (Vec::new(), None)
            }
            "shutdown" => {
                self.shutdown_requested = true;
                (vec![ok_response(id, Value::Null)], None)
            }
            "exit" => {
                let code = if self.shutdown_requested { 0 } else { 1 };
                (Vec::new(), Some(code))
            }
            "textDocument/didOpen" => {
                let out = self.on_did_open(&params);
                (out, None)
            }
            "textDocument/didChange" => {
                let out = self.on_did_change(&params);
                (out, None)
            }
            "textDocument/didSave" => {
                let out = self.on_did_save(&params);
                (out, None)
            }
            "textDocument/didClose" => {
                let out = self.on_did_close(&params);
                (out, None)
            }
            "textDocument/hover" => {
                let res = self.on_hover(&params);
                (vec![ok_response(id, res)], None)
            }
            "textDocument/definition" => {
                let res = self.on_definition(&params);
                (vec![ok_response(id, res)], None)
            }
            "textDocument/codeAction" => {
                let res = self.on_code_action(&params);
                (vec![ok_response(id, res)], None)
            }
            "workspace/executeCommand" => {
                let resp = match self.on_execute_command(&params) {
                    Ok(val) => ok_response(id, val),
                    Err((code, message)) => err_response(id, code, &message),
                };
                (vec![resp], None)
            }
            m if m.starts_with("$/") => {
                // Standard LSP protocol notifications such as $/cancelRequest, $/setTrace
                (Vec::new(), None)
            }
            _ => {
                if id.is_some() {
                    (
                        vec![err_response(
                            id,
                            -32601,
                            &format!("Method not found: {method}"),
                        )],
                        None,
                    )
                } else {
                    (Vec::new(), None)
                }
            }
        }
    }

    fn publish_diagnostics_notification(
        uri: &str,
        version: Option<i64>,
        diagnostics: &[LspDiagnostic],
    ) -> Value {
        let mut params = serde_json::Map::new();
        params.insert("uri".to_string(), json!(uri));
        if let Some(v) = version {
            params.insert("version".to_string(), json!(v));
        }
        params.insert("diagnostics".to_string(), json!(diagnostics));
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": Value::Object(params),
        })
    }

    fn on_did_open(&mut self, params: &Value) -> Vec<Value> {
        let td = match params.get("textDocument") {
            Some(v) => v,
            None => return Vec::new(),
        };
        let uri = match td.get("uri").and_then(Value::as_str) {
            Some(u) => u.to_string(),
            None => return Vec::new(),
        };
        let text = td.get("text").and_then(Value::as_str).unwrap_or("");
        let version = td.get("version").and_then(Value::as_i64);
        let analysis = index_nssa_document(text);
        let notif = Self::publish_diagnostics_notification(&uri, version, &analysis.diagnostics);
        self.documents
            .insert(uri, OpenDocument { version, analysis });
        vec![notif]
    }

    fn on_did_change(&mut self, params: &Value) -> Vec<Value> {
        let td = match params.get("textDocument") {
            Some(v) => v,
            None => return Vec::new(),
        };
        let uri = match td.get("uri").and_then(Value::as_str) {
            Some(u) => u.to_string(),
            None => return Vec::new(),
        };
        let version = td.get("version").and_then(Value::as_i64);
        let new_text = params
            .get("contentChanges")
            .and_then(Value::as_array)
            .and_then(|arr| arr.last())
            .and_then(|c| c.get("text"))
            .and_then(Value::as_str);
        let text = match new_text {
            Some(t) => t,
            None => return Vec::new(),
        };
        let analysis = index_nssa_document(text);
        let notif = Self::publish_diagnostics_notification(&uri, version, &analysis.diagnostics);
        self.documents
            .insert(uri, OpenDocument { version, analysis });
        vec![notif]
    }

    fn on_did_save(&mut self, params: &Value) -> Vec<Value> {
        let uri = match params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        {
            Some(u) => u.to_string(),
            None => return Vec::new(),
        };
        if let Some(text) = params.get("text").and_then(Value::as_str) {
            let version = self.documents.get(&uri).and_then(|d| d.version);
            let analysis = index_nssa_document(text);
            let notif =
                Self::publish_diagnostics_notification(&uri, version, &analysis.diagnostics);
            self.documents
                .insert(uri, OpenDocument { version, analysis });
            return vec![notif];
        }
        if let Some(doc) = self.documents.get(&uri) {
            return vec![Self::publish_diagnostics_notification(
                &uri,
                doc.version,
                &doc.analysis.diagnostics,
            )];
        }
        Vec::new()
    }

    fn on_did_close(&mut self, params: &Value) -> Vec<Value> {
        let uri = match params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        {
            Some(u) => u.to_string(),
            None => return Vec::new(),
        };
        self.documents.remove(&uri);
        vec![Self::publish_diagnostics_notification(&uri, None, &[])]
    }

    fn on_hover(&self, params: &Value) -> Value {
        let (uri, pos) = match extract_text_doc_position(params) {
            Some(v) => v,
            None => return Value::Null,
        };
        self.documents
            .get(&uri)
            .and_then(|doc| doc.analysis.hover_at(pos))
            .unwrap_or(Value::Null)
    }

    fn on_definition(&self, params: &Value) -> Value {
        let (uri, pos) = match extract_text_doc_position(params) {
            Some(v) => v,
            None => return Value::Null,
        };
        self.documents
            .get(&uri)
            .and_then(|doc| doc.analysis.definition_at(&uri, pos))
            .map(|loc| json!(loc))
            .unwrap_or(Value::Null)
    }

    fn on_code_action(&self, params: &Value) -> Value {
        let uri = match params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        {
            Some(u) => u,
            None => return json!([]),
        };
        let range: Option<LspRange> = params
            .get("range")
            .and_then(|r| serde_json::from_value(r.clone()).ok());
        let actions = self
            .documents
            .get(uri)
            .map(|doc| doc.analysis.code_actions_for(uri, range))
            .unwrap_or_default();
        json!(actions)
    }

    fn on_execute_command(&self, params: &Value) -> Result<Value, (i32, String)> {
        let command = params
            .get("command")
            .and_then(Value::as_str)
            .ok_or((-32602, "missing `command` in executeCommand".to_string()))?;
        if command != "noble.verifyAlive2" {
            return Err((-32601, format!("unknown command `{command}`")));
        }

        let args = params
            .get("arguments")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        let mut uri: Option<String> = None;
        let mut fn_name: Option<String> = None;
        let mut inline_source: Option<String> = None;

        if let Some(first) = args.first() {
            if let Some(obj) = first.as_object() {
                uri = obj
                    .get("uri")
                    .and_then(Value::as_str)
                    .map(ToString::to_string);
                fn_name = obj
                    .get("fn_name")
                    .and_then(Value::as_str)
                    .map(ToString::to_string);
                inline_source = obj
                    .get("source")
                    .and_then(Value::as_str)
                    .map(ToString::to_string);
            } else if let Some(s) = first.as_str() {
                uri = Some(s.to_string());
                fn_name = args.get(1).and_then(Value::as_str).map(ToString::to_string);
            }
        }

        let owned_analysis: Option<DocumentAnalysis>;
        let analysis: &DocumentAnalysis = if let Some(src) = inline_source {
            owned_analysis = Some(index_nssa_document(&src));
            owned_analysis.as_ref().unwrap()
        } else {
            let doc_uri = uri.ok_or((
                -32602,
                "noble.verifyAlive2 requires `{ uri, fn_name }` argument".to_string(),
            ))?;
            if let Some(doc) = self.documents.get(&doc_uri) {
                &doc.analysis
            } else if let Some(fs_path) = uri_to_path(&doc_uri) {
                let src = std::fs::read_to_string(&fs_path)
                    .map_err(|e| (-32602, format!("failed reading {}: {e}", fs_path.display())))?;
                owned_analysis = Some(index_nssa_document(&src));
                owned_analysis.as_ref().unwrap()
            } else {
                return Err((-32602, format!("document `{doc_uri}` is not open")));
            }
        };

        let target_fn = fn_name
            .or_else(|| {
                analysis
                    .functions
                    .iter()
                    .find(|f| !f.has_loop)
                    .or_else(|| analysis.functions.first())
                    .map(|f| f.name.clone())
            })
            .ok_or((-32602, "no functions found in document".to_string()))?;

        verify_nssa_fn_with_alive2(analysis, &target_fn).map_err(|e| (-32603, e))
    }
}

fn uri_to_path(uri: &str) -> Option<PathBuf> {
    uri.strip_prefix("file://")
        .map(Path::new)
        .map(Path::to_path_buf)
}

fn extract_text_doc_position(params: &Value) -> Option<(String, LspPosition)> {
    let uri = params
        .get("textDocument")
        .and_then(|td| td.get("uri"))
        .and_then(Value::as_str)?
        .to_string();
    let pos: LspPosition = serde_json::from_value(params.get("position")?.clone()).ok()?;
    Some((uri, pos))
}

fn ok_response(id: Option<Value>, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id.unwrap_or(Value::Null),
        "result": result,
    })
}

fn err_response(id: Option<Value>, code: i32, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id.unwrap_or(Value::Null),
        "error": {
            "code": code,
            "message": message,
        }
    })
}

/// Runs the JSON-RPC 2.0 LSP message loop over arbitrary `BufRead` / `Write` streams.
pub fn run_lsp_loop<R: BufRead, W: Write>(reader: &mut R, writer: &mut W) -> Result<i32, String> {
    let mut server = LspServer::new();
    while let Some(msg) = read_lsp_message(reader)? {
        let (outgoing, exit_code) = server.handle_message(&msg);
        for out in outgoing {
            write_lsp_message(writer, &out)?;
        }
        if let Some(code) = exit_code {
            return Ok(code);
        }
    }
    Ok(0)
}

/// Entrypoint for `noble-gpu-lower lsp` serving LSP 3.17 over stdio.
pub fn run_lsp_stdio() -> Result<i32, String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    run_lsp_loop(&mut reader, &mut writer)
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    const SAMPLE_NSSA: &str = "\
// Multi-function .nssa test module
struct FrameHdr {
  magic: i64,
  len: i64,
  flags: i64,
}

fn parse_hdr(%w: i64) -> FrameHdr {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %flags_raw = i64.shr %w, 16
  %flags = i64.and %flags_raw, 65535
  %hdr = struct.new FrameHdr { magic: %magic, len: %len, flags: %flags }
  ret %hdr
}

fn score_frame(%w: i64) -> i64 {
  %hdr = call parse_hdr(%w)
  %m = struct.get %hdr, magic
  %l = struct.get %hdr, len
  %f = struct.get %hdr, flags
  %is_magic = i64.eq %m, 20034
  %len_ok = i64.lt %l, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %xf = i64.xor %w, %f
    %x = i64.xor %xf, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %l, 3735879680
    yield %err
  }
  ret %tag
}

fn validate_stream(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %in_s = slice.view %frames, 0, %n
  %out_s = slice.view %out_tags, 0, %n
  %digest = iterate %n (%i, %acc = 0) {
    %w = slice.load %in_s, %i
    %tag = call score_frame(%w)
    slice.store %out_s, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
";

    fn frame(msg: &Value) -> Vec<u8> {
        let mut buf = Vec::new();
        write_lsp_message(&mut buf, msg).unwrap();
        buf
    }

    #[test]
    fn alpha_blake3_is_invariant_under_ssa_var_renaming() {
        let a1 =
            index_nssa_document("fn add1(%x: i64) -> i64 {\n  %y = i64.add %x, 1\n  ret %y\n}\n");
        let a2 = index_nssa_document(
            "fn add1(%alpha_in: i64) -> i64 {\n  %renamed_out = i64.add %alpha_in, 1\n  ret %renamed_out\n}\n",
        );
        assert_eq!(a1.functions[0].alpha_blake3, a2.functions[0].alpha_blake3);
        assert_eq!(a1.module_alpha_blake3, a2.module_alpha_blake3);
    }

    #[test]
    fn lsp_lifecycle_diagnostics_hover_definition_and_code_actions() {
        let uri = "file:///tmp/wire_stream.nssa";
        let mut input = Vec::new();
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "processId": null, "rootUri": null, "capabilities": {} }
        })));
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "method": "initialized",
            "params": {}
        })));
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "nssa",
                    "version": 1,
                    "text": SAMPLE_NSSA
                }
            }
        })));
        // Hover on `parse_hdr` fn decl (line 7, char 4)
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 7, "character": 4 }
            }
        })));
        // Hover on `FrameHdr` struct decl (line 1, char 8)
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 1, "character": 8 }
            }
        })));
        // Hover on `%in_s` (Slice, line 39, char 3)
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 39, "character": 3 }
            }
        })));
        // Go-to-definition on `call parse_hdr(%w)` (line 19, char 15)
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 19, "character": 15 }
            }
        })));
        // Go-to-definition on `struct.new FrameHdr` (line 14, char 21)
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 14, "character": 21 }
            }
        })));
        // Code actions
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 7, "character": 0 },
                    "end": { "line": 16, "character": 1 }
                },
                "context": { "diagnostics": [] }
            }
        })));
        // Live didChange with E_SSA_REDEF
        let bad_redef = "fn bad(%x: i64) -> i64 {\n  %x = i64.add %x, 1\n  ret %x\n}\n";
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": bad_redef }]
            }
        })));
        // Shutdown + exit
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "shutdown",
            "params": null
        })));
        input.extend_from_slice(&frame(&json!({
            "jsonrpc": "2.0",
            "method": "exit",
            "params": null
        })));

        let mut reader = Cursor::new(input);
        let mut output = Vec::new();
        let exit_code = run_lsp_loop(&mut reader, &mut output).unwrap();
        assert_eq!(exit_code, 0);

        let mut out_reader = Cursor::new(output);
        let mut msgs = Vec::new();
        while let Some(m) = read_lsp_message(&mut out_reader).unwrap() {
            msgs.push(m);
        }

        // 1: initialize
        assert_eq!(msgs[0]["id"], 1);
        assert_eq!(msgs[0]["result"]["capabilities"]["textDocumentSync"], 1);
        assert_eq!(msgs[0]["result"]["capabilities"]["hoverProvider"], true);
        assert_eq!(
            msgs[0]["result"]["capabilities"]["definitionProvider"],
            true
        );
        assert_eq!(
            msgs[0]["result"]["capabilities"]["codeActionProvider"],
            true
        );
        assert_eq!(
            msgs[0]["result"]["capabilities"]["executeCommandProvider"]["commands"],
            json!(["noble.verifyAlive2"])
        );

        // 2: publishDiagnostics for valid SAMPLE_NSSA -> 0 errors
        assert_eq!(msgs[1]["method"], "textDocument/publishDiagnostics");
        assert_eq!(msgs[1]["params"]["diagnostics"], json!([]));

        // 3: hover on fn parse_hdr
        assert_eq!(msgs[2]["id"], 2);
        let h_fn = msgs[2]["result"]["contents"]["value"].as_str().unwrap();
        assert!(h_fn.contains("fn parse_hdr(%w: i64) -> FrameHdr"));
        assert!(h_fn.contains("alpha_blake3"));
        assert!(h_fn.contains("zero_alloca"));
        assert!(h_fn.contains("noalias"));

        // 4: hover on struct FrameHdr
        assert_eq!(msgs[3]["id"], 3);
        let h_st = msgs[3]["result"]["contents"]["value"].as_str().unwrap();
        assert!(h_st.contains("struct FrameHdr"));
        assert!(h_st.contains("%struct.FrameHdr = type { i64, i64, i64 }"));

        // 5: hover on %in_s (Slice)
        assert_eq!(msgs[4]["id"], 4);
        let h_var = msgs[4]["result"]["contents"]["value"].as_str().unwrap();
        assert!(h_var.contains("%in_s: Slice"));
        assert!(h_var.contains("line 40"));

        // 6: definition of call parse_hdr -> line 7, char 3..12
        assert_eq!(msgs[5]["id"], 5);
        assert_eq!(msgs[5]["result"]["uri"], uri);
        assert_eq!(msgs[5]["result"]["range"]["start"]["line"], 7);
        assert_eq!(msgs[5]["result"]["range"]["start"]["character"], 3);

        // 7: definition of struct.new FrameHdr -> line 1, char 7..15
        assert_eq!(msgs[6]["id"], 6);
        assert_eq!(msgs[6]["result"]["uri"], uri);
        assert_eq!(msgs[6]["result"]["range"]["start"]["line"], 1);
        assert_eq!(msgs[6]["result"]["range"]["start"]["character"], 7);

        // 8: codeAction for parse_hdr
        assert_eq!(msgs[7]["id"], 7);
        let actions = msgs[7]["result"].as_array().unwrap();
        assert!(!actions.is_empty());
        assert!(actions[0]["title"]
            .as_str()
            .unwrap()
            .contains("Verify with Alive2 v21.0"));
        assert_eq!(actions[0]["command"]["command"], "noble.verifyAlive2");

        // 9: publishDiagnostics for bad_redef -> E_SSA_REDEF on line 1
        assert_eq!(msgs[8]["method"], "textDocument/publishDiagnostics");
        let diags = msgs[8]["params"]["diagnostics"].as_array().unwrap();
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0]["code"], "E_SSA_REDEF");
        assert_eq!(diags[0]["severity"], 1);
        assert_eq!(diags[0]["range"]["start"]["line"], 1);
        assert_eq!(diags[0]["range"]["start"]["character"], 2);

        // 10: shutdown response
        assert_eq!(msgs[9]["id"], 8);
        assert_eq!(msgs[9]["result"], Value::Null);
    }

    #[test]
    fn diagnostics_report_exact_codes_and_lines_for_struct_alias_type_and_parse_errors() {
        let bad_field = "\
struct FrameHdr { magic: i64, len: i64 }
fn f(%a: i64, %b: i64) -> i64 {
  %h = struct.new FrameHdr { magic: %a, len: %b }
  %x = struct.get %h, missing_f
  ret %x
}
";
        let d1 = index_nssa_document(bad_field).diagnostics;
        assert_eq!(d1.len(), 1);
        assert_eq!(d1[0].code, "E_STRUCT_UNKNOWN_FIELD");
        assert_eq!(d1[0].range.start.line, 3);
        assert_eq!(d1[0].range.start.character, 22);

        let bad_alias = "\
fn copy_pair(buf %a, buf %b) -> i64 {
  %v = buf.load %a, 0
  buf.store %b, 0, %v
  ret %v
}
fn caller(buf %b0) -> i64 {
  %r = call copy_pair(%b0, %b0)
  ret %r
}
";
        let d2 = index_nssa_document(bad_alias).diagnostics;
        assert_eq!(d2.len(), 1);
        assert_eq!(d2[0].code, "E_AFFINE_ALIAS_VIOLATION");
        assert_eq!(d2[0].range.start.line, 6);

        let bad_type = "\
fn f(%x: f64) -> i64 {
  %y = i64.add %x, 1
  ret %y
}
";
        let d3 = index_nssa_document(bad_type).diagnostics;
        assert_eq!(d3.len(), 1);
        assert_eq!(d3[0].code, "E_TYPE_MISMATCH");

        let bad_syntax = "\
fn broken(%x: i64) -> i64 {
  %y = i64.add %x 1
  ret %y
}
";
        let d4 = index_nssa_document(bad_syntax).diagnostics;
        assert_eq!(d4.len(), 1);
        assert!(d4[0].code.starts_with("E_PARSE"));
        assert_eq!(d4[0].range.start.line, 1);
    }
}
