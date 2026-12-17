//! Real JSON-RPC 2.0 / LSP 3.17 Language Server (`noble-lsp`) for `.nssa` modules
//! plus unified `noble-gpu-lower check <FILE.nssa> [--verify-alive2]` CLI UX (`GPU-HW-37` + `GPU-HW-40`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`) with zero external LSP dependencies:
//! - Standard `Content-Length: N\r\n\r\n` stdio JSON-RPC 2.0 framing
//! - Lifecycle: `initialize` (with optional workspace root `.nssa` scan), `initialized`, `shutdown`, `exit`
//! - Live diagnostics (`textDocument/didOpen`, `didChange`, `didSave`, `didClose`
//!   -> `textDocument/publishDiagnostics`) backed by `nssa_module::lower_nssa_module_to_llvm`
//!   with workspace-wide cross-file symbol & `#<hash>` resolution
//! - Workspace-wide content-addressed `hash_index` (`alpha_blake3` -> `(uri, FnDefLocation)`)
//! - Zero-Hash-Churn Instant Rename (`textDocument/prepareRename` + `textDocument/rename`)
//!   for SSA `%var`, `fn`, `struct`, and `enum` across all workspace documents with `E_SSA_REDEF` refusal
//! - `textDocument/hover` on `fn` names, `call #<hash>`, `struct`/`enum` names, SSA `%var`s, and fields
//! - `textDocument/definition` on `call` sites, cross-file `call #<hash>`, `struct.new`, `enum.new`,
//!   `match` arms, type annotations, and `%var` uses
//! - `textDocument/references` across all workspace documents (finding both human-name AND `#<hash>` callers)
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

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_module::{lower_nssa_module_to_llvm, NssaModuleArtifacts};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
pub struct LspLocation {
    pub uri: String,
    pub range: LspRange,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LspTextEdit {
    pub range: LspRange,
    #[serde(rename = "newText")]
    pub new_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnDefLocation {
    pub fn_name: String,
    pub name_range: LspRange,
    pub decl_range: LspRange,
    pub decl_line1: u32,
    pub signature: String,
    pub alpha_blake3: String,
    pub buf_params_len: usize,
    pub zero_alloca_verified: Option<bool>,
    pub noalias_verified: Option<bool>,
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

fn floor_char_boundary(s: &str, idx: usize) -> usize {
    let mut clamped = idx.min(s.len());
    while clamped > 0 && !s.is_char_boundary(clamped) {
        clamped -= 1;
    }
    clamped
}

fn safe_str_prefix(s: &str, max_bytes: usize) -> &str {
    let end = floor_char_boundary(s, max_bytes);
    s.get(..end).unwrap_or("")
}

fn byte_offset_to_utf16_col(line: &str, byte_idx: usize) -> u32 {
    let clamped = floor_char_boundary(line, byte_idx);
    line.get(..clamped)
        .map_or(0, |prefix| prefix.encode_utf16().count() as u32)
}

fn strip_comment(raw_line: &str) -> &str {
    let s = raw_line.split("//").next().unwrap_or(raw_line);
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            // Preserve content-addressed `#<hex>` references (e.g. `call #a1b2c3d4(...)`)
            // while still treating leading `# ...` or non-hash `# ...` as comments.
            let has_code_before = !s.get(..i).unwrap_or("").trim().is_empty();
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_hexdigit() {
                j += 1;
            }
            let hex_len = j - (i + 1);
            let delim_after = j == bytes.len()
                || bytes[j].is_ascii_whitespace()
                || matches!(bytes[j], b'(' | b')' | b',' | b';' | b'}');
            if has_code_before && hex_len >= 4 && delim_after {
                i = j;
                continue;
            }
            return s.get(..i).unwrap_or("");
        }
        i += 1;
    }
    s
}

fn tokenize_with_spans(src: &str) -> Vec<SpanTok> {
    let mut toks = Vec::new();
    for (line_idx, raw_line) in src.lines().enumerate() {
        let line0 = line_idx as u32;
        let code = strip_comment(raw_line);
        let bytes = code.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i].is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if let Some(two @ (b"->" | b"=>" | b"::")) = bytes.get(i..i + 2) {
                let start_col = byte_offset_to_utf16_col(code, i);
                let end_col = byte_offset_to_utf16_col(code, i + 2);
                toks.push(SpanTok {
                    text: String::from_utf8_lossy(two).into_owned(),
                    line0,
                    start_col,
                    end_col,
                });
                i += 2;
                continue;
            }
            if matches!(
                bytes[i],
                b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';'
            ) {
                let ch = bytes[i] as char;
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
                let b = bytes[i];
                if b.is_ascii_whitespace()
                    || matches!(b, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                {
                    break;
                }
                if matches!(bytes.get(i..i + 2), Some(b"->" | b"=>" | b"::")) {
                    break;
                }
                let step = code
                    .get(i..)
                    .and_then(|rest| rest.chars().next())
                    .map_or(1, char::len_utf8);
                i += step;
            }
            let start_col = byte_offset_to_utf16_col(code, start);
            let end_col = byte_offset_to_utf16_col(code, i);
            let tok_text = code.get(start..i).unwrap_or("").to_string();
            toks.push(SpanTok {
                text: tok_text,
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

/// Computes a zero-hash-churn, alpha-invariant BLAKE3 digest over a token slice by:
/// - Anonymizing the function's own human nickname (`fn <name>` and self-calls `call <name>`) to `@self`
/// - Normalizing every `%var` identifier in first-appearance order into `%0`, `%1`, `%2`, ...
pub fn alpha_blake3_tokens(toks: &[&str]) -> String {
    canonical_fn_alpha_blake3(
        toks,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
    )
}

/// Computes a workspace-canonical Merkle `alpha_blake3` digest for a function:
/// - Invariant under `%var` renaming (`%0`, `%1`, ...)
/// - Invariant under `fn` nickname renaming (`fn @self`, self-calls `call @self`)
/// - Invariant under callee `fn` renaming (`call <callee>` and `call #<prefix>` both normalize to `#<full_64_hex>`)
/// - Invariant under `struct` / `enum` renaming (normalized to structural type signatures)
fn canonical_fn_alpha_blake3(
    toks: &[&str],
    struct_canon_sigs: &BTreeMap<String, String>,
    enum_canon_sigs: &BTreeMap<String, String>,
    callee_hashes: &BTreeMap<String, String>,
    known_hashes: &BTreeSet<String>,
) -> String {
    let self_fn_name = if toks.len() >= 2 && toks[0] == "fn" {
        Some(toks[1])
    } else {
        None
    };

    let mut map: BTreeMap<&str, String> = BTreeMap::new();
    let mut normalized = Vec::with_capacity(toks.len());

    for (idx, &t) in toks.iter().enumerate() {
        let prev = idx.checked_sub(1).and_then(|p| toks.get(p)).copied();
        let next = toks.get(idx + 1).copied();

        if idx == 1 && prev == Some("fn") {
            normalized.push("@self".to_string());
            continue;
        }

        if prev == Some("call") {
            if let Some(hex_prefix) = t.strip_prefix('#') {
                let lower = hex_prefix.to_ascii_lowercase();
                let mut matches = known_hashes.iter().filter(|h| h.starts_with(&lower));
                if let (Some(first), None) = (matches.next(), matches.next()) {
                    normalized.push(format!("#{first}"));
                } else {
                    normalized.push(format!("#{lower}"));
                }
            } else if Some(t) == self_fn_name {
                normalized.push("@self".to_string());
            } else if let Some(callee_hash) = callee_hashes.get(t) {
                normalized.push(format!("#{callee_hash}"));
            } else {
                normalized.push(t.to_string());
            }
            continue;
        }

        if t.starts_with('%') {
            let next_id = map.len();
            let norm = map
                .entry(t)
                .or_insert_with(|| format!("%{next_id}"))
                .clone();
            normalized.push(norm);
            continue;
        }

        let in_type_position = matches!(
            prev,
            Some(":") | Some("->") | Some("struct.new") | Some("enum.new")
        ) || next == Some("::");
        if in_type_position {
            if let Some(sig) = struct_canon_sigs.get(t) {
                normalized.push(sig.clone());
                continue;
            }
            if let Some(sig) = enum_canon_sigs.get(t) {
                normalized.push(sig.clone());
                continue;
            }
        }

        normalized.push(t.to_string());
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
    decl_range: LspRange,
    decl_line1: u32,
    fields: Vec<StructFieldInfo>,
    llvm_layout: String,
}

#[derive(Clone, Debug)]
struct EnumVariantInfo {
    name: String,
    payload_ty: Option<String>,
    range: LspRange,
}

#[derive(Clone, Debug)]
struct EnumInfo {
    name: String,
    name_range: LspRange,
    decl_range: LspRange,
    decl_line1: u32,
    variants: Vec<EnumVariantInfo>,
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
    raw_tokens: Vec<String>,
    alpha_blake3: String,
    has_loop: bool,
    has_calls: bool,
    vars: BTreeMap<String, VarInfo>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RefTarget {
    Function(String),
    HashCall(String),
    Struct(String),
    Enum(String),
    NamedType(String),
    Var {
        fn_name: String,
        var_name: String,
    },
    StructField {
        struct_name: String,
        field_name: String,
    },
    EnumVariant {
        enum_name: String,
        variant_name: String,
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
    enums: Vec<EnumInfo>,
    enum_map: BTreeMap<String, usize>,
    functions: Vec<FnInfo>,
    fn_map: BTreeMap<String, usize>,
    refs: Vec<SymbolRef>,
    module_alpha_blake3: String,
    diagnostics: Vec<LspDiagnostic>,
    artifacts: Option<NssaModuleArtifacts>,
}

fn format_value_ty(
    raw_ty: &str,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> String {
    match raw_ty {
        "i64" => "i64".to_string(),
        "f64" => "f64".to_string(),
        other if known_structs.contains(other) => format!("struct {other}"),
        other if known_enums.contains(other) => format!("enum {other}"),
        other => other.to_string(),
    }
}

fn raw_llvm_ty(
    ty: &str,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> String {
    match ty {
        "i64" => "i64".to_string(),
        "f64" => "double".to_string(),
        other if known_structs.contains(other) => format!("%struct.{other}"),
        other if known_enums.contains(other) => format!("%enum.{other}"),
        other => other.to_string(),
    }
}

fn build_canonical_type_sigs(
    structs: &BTreeMap<String, StructInfo>,
    enums: &BTreeMap<String, EnumInfo>,
) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    fn expand_ty(
        ty: &str,
        structs: &BTreeMap<String, StructInfo>,
        enums: &BTreeMap<String, EnumInfo>,
        depth: usize,
    ) -> String {
        if depth > 16 {
            return ty.to_string();
        }
        if let Some(s) = structs.get(ty) {
            let fields: Vec<String> = s
                .fields
                .iter()
                .map(|f| format!("{}:{}", f.name, expand_ty(&f.ty, structs, enums, depth + 1)))
                .collect();
            return format!("@struct{{{}}}", fields.join(","));
        }
        if let Some(e) = enums.get(ty) {
            let vars: Vec<String> = e
                .variants
                .iter()
                .map(|v| match &v.payload_ty {
                    Some(pt) => format!("{}({})", v.name, expand_ty(pt, structs, enums, depth + 1)),
                    None => v.name.clone(),
                })
                .collect();
            return format!("@enum{{{}}}", vars.join(","));
        }
        ty.to_string()
    }

    let mut s_sigs = BTreeMap::new();
    for name in structs.keys() {
        s_sigs.insert(name.clone(), expand_ty(name, structs, enums, 0));
    }
    let mut e_sigs = BTreeMap::new();
    for name in enums.keys() {
        e_sigs.insert(name.clone(), expand_ty(name, structs, enums, 0));
    }
    (s_sigs, e_sigs)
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

fn type_ref_target(
    ty_name: &str,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> Option<RefTarget> {
    if matches!(ty_name, "i64" | "f64" | "sum") || ty_name.starts_with('%') {
        return None;
    }
    if known_structs.contains(ty_name) {
        Some(RefTarget::Struct(ty_name.to_string()))
    } else if known_enums.contains(ty_name) {
        Some(RefTarget::Enum(ty_name.to_string()))
    } else {
        Some(RefTarget::NamedType(ty_name.to_string()))
    }
}

fn compute_module_alpha_blake3(
    src: &str,
    structs: &[StructInfo],
    enums: &[EnumInfo],
    functions: &[FnInfo],
    struct_canon_sigs: &BTreeMap<String, String>,
    enum_canon_sigs: &BTreeMap<String, String>,
) -> String {
    let mut mod_parts = Vec::new();
    for s in structs {
        let sig = struct_canon_sigs
            .get(&s.name)
            .cloned()
            .unwrap_or_else(|| s.llvm_layout.clone());
        mod_parts.push(format!("struct:{sig}"));
    }
    for e in enums {
        let sig = enum_canon_sigs
            .get(&e.name)
            .cloned()
            .unwrap_or_else(|| e.llvm_layout.clone());
        mod_parts.push(format!("enum:{sig}"));
    }
    for f in functions {
        mod_parts.push(format!("fn:{}", f.alpha_blake3));
    }
    if mod_parts.is_empty() {
        blake3_domain("noble-nssa-module-alpha/v1", src.as_bytes())
    } else {
        blake3_domain("noble-nssa-module-alpha/v1", mod_parts.join("|").as_bytes())
    }
}

fn parse_nssa_structure(src: &str) -> DocumentAnalysis {
    let toks = tokenize_with_spans(src);
    let mut structs: Vec<StructInfo> = Vec::new();
    let mut struct_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut known_structs: BTreeSet<String> = BTreeSet::new();
    let mut enums: Vec<EnumInfo> = Vec::new();
    let mut enum_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut known_enums: BTreeSet<String> = BTreeSet::new();
    let mut functions: Vec<FnInfo> = Vec::new();
    let mut fn_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut refs: Vec<SymbolRef> = Vec::new();

    // Pass 1: Collect struct/enum definitions and function signatures/ranges first so
    // forward references and cross-function calls resolve cleanly during body indexing.
    let mut fn_body_spans: Vec<(usize, usize, usize)> = Vec::new(); // (fn_idx, body_start_tok, body_end_tok)

    let mut i = 0usize;
    while i < toks.len() {
        if toks[i].text == "struct" && i + 1 < toks.len() {
            let decl_start_pos = toks[i].range().start;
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
            let mut decl_end_pos = name_range.end;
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
                        if let Some(target) =
                            type_ref_target(&fty_tok.text, &known_structs, &known_enums)
                        {
                            refs.push(SymbolRef {
                                range: fty_tok.range(),
                                target,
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
                    decl_end_pos = toks[j].range().end;
                    j += 1;
                }
            }
            let llvm_fields: Vec<String> = fields
                .iter()
                .map(|f| raw_llvm_ty(&f.ty, &known_structs, &known_enums))
                .collect();
            let llvm_layout = format!("%struct.{sname} = type {{ {} }}", llvm_fields.join(", "));
            let idx = structs.len();
            struct_map.entry(sname.clone()).or_insert(idx);
            structs.push(StructInfo {
                name: sname,
                name_range,
                decl_range: LspRange {
                    start: decl_start_pos,
                    end: decl_end_pos,
                },
                decl_line1,
                fields,
                llvm_layout,
            });
            i = j.max(i + 1);
            continue;
        }

        if toks[i].text == "enum" && i + 1 < toks.len() {
            let decl_start_pos = toks[i].range().start;
            let decl_line1 = toks[i].line1();
            let name_tok = &toks[i + 1];
            let ename = name_tok.text.clone();
            let name_range = name_tok.range();
            refs.push(SymbolRef {
                range: name_range,
                target: RefTarget::Enum(ename.clone()),
            });
            known_enums.insert(ename.clone());

            let mut variants = Vec::new();
            let mut j = i + 2;
            let mut decl_end_pos = name_range.end;
            if j < toks.len() && toks[j].text == "{" {
                j += 1;
                while j < toks.len() && toks[j].text != "}" {
                    let vtok = &toks[j];
                    if vtok.text == "," || vtok.text == ";" {
                        j += 1;
                        continue;
                    }
                    let vname = vtok.text.clone();
                    let vrange = vtok.range();
                    refs.push(SymbolRef {
                        range: vrange,
                        target: RefTarget::EnumVariant {
                            enum_name: ename.clone(),
                            variant_name: vname.clone(),
                        },
                    });
                    j += 1;
                    let mut payload_ty = None;
                    if j < toks.len() && toks[j].text == "(" {
                        j += 1;
                        if j < toks.len() && toks[j].text == ")" {
                            j += 1;
                        } else if j < toks.len() {
                            let pty_tok = &toks[j];
                            payload_ty = Some(pty_tok.text.clone());
                            if let Some(target) =
                                type_ref_target(&pty_tok.text, &known_structs, &known_enums)
                            {
                                refs.push(SymbolRef {
                                    range: pty_tok.range(),
                                    target,
                                });
                            }
                            j += 1;
                            if j < toks.len() && toks[j].text == ")" {
                                j += 1;
                            }
                        }
                    }
                    variants.push(EnumVariantInfo {
                        name: vname,
                        payload_ty,
                        range: vrange,
                    });
                    if j < toks.len() && toks[j].text == "," {
                        j += 1;
                    }
                }
                if j < toks.len() && toks[j].text == "}" {
                    decl_end_pos = toks[j].range().end;
                    j += 1;
                }
            }
            let has_payload = variants.iter().any(|v| v.payload_ty.is_some());
            let llvm_layout = if has_payload {
                format!("%enum.{ename} = type {{ i64, i64 }}")
            } else {
                format!("%enum.{ename} = type {{ i64 }}")
            };
            let idx = enums.len();
            enum_map.entry(ename.clone()).or_insert(idx);
            enums.push(EnumInfo {
                name: ename,
                name_range,
                decl_range: LspRange {
                    start: decl_start_pos,
                    end: decl_end_pos,
                },
                decl_line1,
                variants,
                llvm_layout,
            });
            i = j.max(i + 1);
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
                    if (toks[j].text == "buf" || toks[j].text == "buf.u8") && j + 1 < toks.len() {
                        let bkind = &toks[j].text;
                        let btok = &toks[j + 1];
                        buf_params.push(btok.text.clone());
                        sig_parts.push(format!("{bkind} {}", btok.text));
                        vars.entry(btok.text.clone()).or_insert(VarInfo {
                            name: btok.text.clone(),
                            ty: if bkind == "buf.u8" {
                                "Buffer<u8>".to_string()
                            } else {
                                "Buffer".to_string()
                            },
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
                        let disp_ty = format_value_ty(&ttok.text, &known_structs, &known_enums);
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
                        if let Some(target) =
                            type_ref_target(&ttok.text, &known_structs, &known_enums)
                        {
                            refs.push(SymbolRef {
                                range: ttok.range(),
                                target,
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
                if let Some(target) = type_ref_target(&ret_ty, &known_structs, &known_enums) {
                    refs.push(SymbolRef {
                        range: rtok.range(),
                        target,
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

            let raw_tokens: Vec<String> = toks[fn_start_tok..body_end.min(toks.len())]
                .iter()
                .map(|t| t.text.clone())
                .collect();
            let fn_tok_strs: Vec<&str> = raw_tokens.iter().map(String::as_str).collect();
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
                raw_tokens,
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
        .map(|f| {
            (
                f.name.clone(),
                format_value_ty(&f.ret_ty, &known_structs, &known_enums),
            )
        })
        .collect();

    // Build struct field lookup map for inferring `%x = struct.get %s, field`
    let struct_field_types: BTreeMap<(String, String), String> = structs
        .iter()
        .flat_map(|s| {
            let sname = s.name.clone();
            let ks = &known_structs;
            let ke = &known_enums;
            s.fields.iter().map(move |f| {
                (
                    (sname.clone(), f.name.clone()),
                    format_value_ty(&f.ty, ks, ke),
                )
            })
        })
        .collect();

    // Pass 2: Walk each function body to infer `%var` types and collect call/struct/enum/var references.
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
                    let mut advance = 2usize;
                    let (inferred_ty, note) = match rhs_tok.text.as_str() {
                        "call" => {
                            has_calls = true;
                            let callee = toks.get(k + 3).map(|c| c.text.as_str()).unwrap_or("");
                            if let Some(ctok) = toks.get(k + 3) {
                                if let Some(hash_prefix) = ctok.text.strip_prefix('#') {
                                    refs.push(SymbolRef {
                                        range: ctok.range(),
                                        target: RefTarget::HashCall(
                                            hash_prefix.to_ascii_lowercase(),
                                        ),
                                    });
                                } else {
                                    refs.push(SymbolRef {
                                        range: ctok.range(),
                                        target: RefTarget::Function(ctok.text.clone()),
                                    });
                                }
                                advance = 4;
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
                                advance = 4;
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
                            let src_struct_name = vars.get(src_var).and_then(|v| {
                                v.ty.strip_prefix("struct ")
                                    .map(ToString::to_string)
                                    .or_else(|| {
                                        if !matches!(
                                            v.ty.as_str(),
                                            "i64"
                                                | "f64"
                                                | "Buffer"
                                                | "Buffer<u8>"
                                                | "Slice"
                                                | "Slice<u8>"
                                                | "sum"
                                                | "unknown"
                                        ) && !v.ty.starts_with("enum ")
                                            && !v.ty.starts_with("pair(")
                                        {
                                            Some(v.ty.clone())
                                        } else {
                                            None
                                        }
                                    })
                            });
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
                            advance = 3;
                            (ty, "extracted struct field value".to_string())
                        }
                        "enum.new" => {
                            let ename = toks.get(k + 3).map(|c| c.text.as_str()).unwrap_or("");
                            advance = 3;
                            (
                                format!("enum {ename}"),
                                format!("flat zero-`alloca` value of `enum {ename}`"),
                            )
                        }
                        "slice.view" => (
                            "Slice".to_string(),
                            "bounds-checked linear slice view".to_string(),
                        ),
                        "slice.view.u8" => (
                            "Slice<u8>".to_string(),
                            "bounds-checked linear byte slice view".to_string(),
                        ),
                        "slice.load" | "slice.load.u8" | "buf.load" | "buf.load.u8"
                        | "slice.len" | "slice.len.u8" | "f64.to_i64" => {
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
                        "if" | "case" | "match" => {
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
                    k += advance;
                }
                s if !s.starts_with('%') && k + 2 < end && toks[k + 1].text == "::" => {
                    let ename = toks[k].text.clone();
                    let vname = toks[k + 2].text.clone();
                    refs.push(SymbolRef {
                        range: toks[k].range(),
                        target: RefTarget::Enum(ename.clone()),
                    });
                    refs.push(SymbolRef {
                        range: toks[k + 2].range(),
                        target: RefTarget::EnumVariant {
                            enum_name: ename,
                            variant_name: vname,
                        },
                    });
                    // Match arm binding: `EnumName::Variant(%bind) =>`
                    if k + 6 < end
                        && toks[k + 3].text == "("
                        && toks[k + 4].text.starts_with('%')
                        && toks[k + 5].text == ")"
                        && toks[k + 6].text == "=>"
                    {
                        let btok = &toks[k + 4];
                        vars.entry(btok.text.clone()).or_insert(VarInfo {
                            name: btok.text.clone(),
                            ty: "i64".to_string(),
                            def_line1: btok.line1(),
                            def_range: btok.range(),
                            kind_note: "enum match arm binding".to_string(),
                        });
                        refs.push(SymbolRef {
                            range: btok.range(),
                            target: RefTarget::Var {
                                fn_name: fname.clone(),
                                var_name: btok.text.clone(),
                            },
                        });
                        k += 7;
                    } else {
                        k += 3;
                    }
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

    let struct_by_name: BTreeMap<String, StructInfo> = structs
        .iter()
        .map(|s| (s.name.clone(), s.clone()))
        .collect();
    let enum_by_name: BTreeMap<String, EnumInfo> =
        enums.iter().map(|e| (e.name.clone(), e.clone())).collect();
    let (struct_canon_sigs, enum_canon_sigs) =
        build_canonical_type_sigs(&struct_by_name, &enum_by_name);

    // Local fixed-point convergence of canonical Merkle hashes across functions in this doc.
    let mut callee_hashes: BTreeMap<String, String> = BTreeMap::new();
    let mut known_hashes: BTreeSet<String> = BTreeSet::new();
    for _ in 0..=functions.len().min(8) {
        let mut changed = false;
        for f in &mut functions {
            let tok_refs: Vec<&str> = f.raw_tokens.iter().map(String::as_str).collect();
            let h = canonical_fn_alpha_blake3(
                &tok_refs,
                &struct_canon_sigs,
                &enum_canon_sigs,
                &callee_hashes,
                &known_hashes,
            );
            if f.alpha_blake3 != h {
                f.alpha_blake3 = h;
                changed = true;
            }
        }
        callee_hashes.clear();
        known_hashes.clear();
        for f in &functions {
            callee_hashes.insert(f.name.clone(), f.alpha_blake3.clone());
            known_hashes.insert(f.alpha_blake3.clone());
        }
        if !changed {
            break;
        }
    }

    let module_alpha_blake3 = compute_module_alpha_blake3(
        src,
        &structs,
        &enums,
        &functions,
        &struct_canon_sigs,
        &enum_canon_sigs,
    );

    DocumentAnalysis {
        source: src.to_string(),
        structs,
        struct_map,
        enums,
        enum_map,
        functions,
        fn_map,
        refs,
        module_alpha_blake3,
        diagnostics: Vec::new(),
        artifacts: None,
    }
}

fn index_nssa_document(src: &str) -> DocumentAnalysis {
    let mut analysis = parse_nssa_structure(src);

    // Authoritative lowering & verification via `nssa_module::lower_nssa_module_to_llvm`.
    let entry_name = analysis
        .functions
        .last()
        .map(|f| f.name.as_str())
        .unwrap_or("main");
    let (diagnostics, artifacts) =
        match lower_nssa_module_to_llvm(src, entry_name, "document.nssa", ".", false) {
            Ok(art) => (Vec::new(), Some(art)),
            Err(err_msg) => {
                let diag = parse_error_to_diagnostic(src, &err_msg, &analysis.functions);
                (vec![diag], None)
            }
        };
    analysis.diagnostics = diagnostics;
    analysis.artifacts = artifacts;
    analysis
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
// Hover, Go-to-Definition, Code Actions, & Source Range Utilities
// ---------------------------------------------------------------------------

fn utf16_col_to_byte_offset(line: &str, utf16_col: u32) -> usize {
    let mut u16_seen = 0u32;
    for (byte_idx, ch) in line.char_indices() {
        if u16_seen >= utf16_col {
            return byte_idx;
        }
        u16_seen += ch.len_utf16() as u32;
    }
    line.len()
}

fn slice_source_range(src: &str, range: LspRange) -> String {
    let mut line_starts: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    for segment in src.split('\n') {
        let end = pos + segment.len();
        line_starts.push((pos, end));
        pos = end + 1;
    }
    if line_starts.is_empty() {
        return String::new();
    }
    let s_line = (range.start.line as usize).min(line_starts.len() - 1);
    let e_line = (range.end.line as usize).min(line_starts.len() - 1);
    let (sl_start, sl_end) = line_starts[s_line];
    let (el_start, el_end) = line_starts[e_line];
    let start_byte = sl_start
        + utf16_col_to_byte_offset(src.get(sl_start..sl_end).unwrap_or(""), range.start.character);
    let end_byte = el_start
        + utf16_col_to_byte_offset(src.get(el_start..el_end).unwrap_or(""), range.end.character);
    if start_byte <= end_byte
        && end_byte <= src.len()
        && src.is_char_boundary(start_byte)
        && src.is_char_boundary(end_byte)
    {
        src.get(start_byte..end_byte).unwrap_or("").to_string()
    } else {
        String::new()
    }
}

fn format_provenance_status(
    zero_alloca: Option<bool>,
    noalias: Option<bool>,
) -> (&'static str, &'static str) {
    let za = match zero_alloca {
        Some(true) => "verified (0 `alloca`)",
        Some(false) => "unverified",
        None => "pending (module has diagnostics)",
    };
    let na = match noalias {
        Some(true) => "proven disjoint (`noalias` LLVM audit passed)",
        Some(false) => "unverified",
        None => "pending",
    };
    (za, na)
}

fn format_fn_hover_markdown(uri: &str, def: &FnDefLocation) -> String {
    let (zero_alloca_str, noalias_str) =
        format_provenance_status(def.zero_alloca_verified, def.noalias_verified);
    let short_hash = safe_str_prefix(&def.alpha_blake3, 16);
    format!(
        "```nssa\n{}\n```\n\n- **nickname**: `{}` (`#{}`)\n- **alpha_blake3**: `{}`\n- **defined**: `{}` line {}\n- **zero_alloca**: {}\n- **noalias provenance**: {}\n- **buffers**: {}",
        def.signature,
        def.fn_name,
        short_hash,
        def.alpha_blake3,
        uri,
        def.decl_line1,
        zero_alloca_str,
        noalias_str,
        def.buf_params_len,
    )
}

fn format_struct_hover_markdown(uri: &str, s: &StructInfo) -> String {
    let fields_block: Vec<String> = s
        .fields
        .iter()
        .map(|f| format!("  {}: {},", f.name, f.ty))
        .collect();
    format!(
        "```nssa\nstruct {} {{\n{}\n}}\n```\n\n- **Flat zero-`alloca` layout**: `{}`\n- **Fields**: {} | **defined**: `{}` line {}",
        s.name,
        fields_block.join("\n"),
        s.llvm_layout,
        s.fields.len(),
        uri,
        s.decl_line1
    )
}

fn format_enum_hover_markdown(uri: &str, e: &EnumInfo) -> String {
    let variants_block: Vec<String> = e
        .variants
        .iter()
        .map(|v| match &v.payload_ty {
            Some(pt) => format!("  {}({pt}),", v.name),
            None => format!("  {},", v.name),
        })
        .collect();
    format!(
        "```nssa\nenum {} {{\n{}\n}}\n```\n\n- **Flat zero-`alloca` layout**: `{}`\n- **Variants**: {} | **defined**: `{}` line {}",
        e.name,
        variants_block.join("\n"),
        e.llvm_layout,
        e.variants.len(),
        uri,
        e.decl_line1
    )
}

fn is_valid_ssa_var_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix('%') else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn is_valid_nssa_ident(name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    let bytes = name.as_bytes();
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return false;
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return false;
    }
    !matches!(
        name,
        "fn" | "struct"
            | "enum"
            | "buf"
            | "ret"
            | "yield"
            | "call"
            | "if"
            | "else"
            | "iterate"
            | "match"
            | "case"
            | "inl"
            | "inr"
            | "pair"
            | "unpair"
            | "i64"
            | "f64"
            | "sum"
    )
}

fn adjust_error_line_offset(err: &str, prefix_lines: u32) -> String {
    if prefix_lines == 0 {
        return err.to_string();
    }
    let marker = "(line ";
    if let Some(idx) = err.find(marker) {
        let rest = &err[idx + marker.len()..];
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(line_no) = digits.parse::<u32>() {
            if line_no > prefix_lines {
                let adj = line_no - prefix_lines;
                let after = &rest[digits.len()..];
                return format!("{}{}{}{}", &err[..idx], marker, adj, after);
            }
        }
    }
    err.to_string()
}

impl DocumentAnalysis {
    fn ref_at(&self, pos: LspPosition) -> Option<&SymbolRef> {
        self.refs
            .iter()
            .find(|r| r.range.contains_strict(pos))
            .or_else(|| self.refs.iter().find(|r| r.range.contains_inclusive(pos)))
    }

    fn fn_def_location(&self, f: &FnInfo) -> FnDefLocation {
        let (zero_alloca_verified, noalias_verified) = match &self.artifacts {
            Some(art) => (
                Some(art.zero_alloca_verified),
                Some(art.affine_cert.proven_disjoint_buffers && art.llvm_audit.passed),
            ),
            None => (None, None),
        };
        FnDefLocation {
            fn_name: f.name.clone(),
            name_range: f.name_range,
            decl_range: f.decl_range,
            decl_line1: f.decl_line1,
            signature: f.signature.clone(),
            alpha_blake3: f.alpha_blake3.clone(),
            buf_params_len: f.buf_params.len(),
            zero_alloca_verified,
            noalias_verified,
        }
    }

    fn has_cross_file_or_hash_deps(&self) -> bool {
        self.refs.iter().any(|r| match &r.target {
            RefTarget::HashCall(_) => true,
            RefTarget::Function(name) => !self.fn_map.contains_key(name),
            RefTarget::Struct(name) => !self.struct_map.contains_key(name),
            RefTarget::Enum(name) => !self.enum_map.contains_key(name),
            RefTarget::NamedType(name) => {
                !self.struct_map.contains_key(name) && !self.enum_map.contains_key(name)
            }
            _ => false,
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
        let pid = std::process::id();
        for _ in 0..64 {
            let seq = TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let mut h = blake3::Hasher::new();
            h.update(&pid.to_le_bytes());
            h.update(&seq.to_le_bytes());
            h.update(&nanos.to_le_bytes());
            let nonce = &h.finalize().to_hex()[..16];
            let dir = std::env::temp_dir().join(format!("{prefix}_{pid}_{seq}_{nonce}"));
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Ok(Self { path: dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!("failed creating private temp dir {}: {e}", dir.display()));
                }
            }
        }
        Err("exhausted retries creating private temp dir".to_string())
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

        let mut per_function = BTreeMap::new();
        for res in &verified {
            if let (Some(name), Some(out)) = (
                res.get("fn_name").and_then(Value::as_str),
                res.get("outcome").and_then(Value::as_str),
            ) {
                per_function.insert(name.to_string(), out.to_string());
            }
        }
        for name in &skipped_loops {
            per_function.insert(name.clone(), "skipped_loop".to_string());
        }

        let scope = if !verified.is_empty() && skipped_loops.is_empty() {
            "complete"
        } else if !verified.is_empty() {
            "partial"
        } else {
            "none"
        };

        let outcome = if !alive2_ok {
            "unsound"
        } else if !verified.is_empty() && skipped_loops.is_empty() {
            "sound"
        } else if !verified.is_empty() {
            "partial_sound"
        } else {
            "skipped_loops_only"
        };

        alive2_json = json!({
            "status": if alive2_ok { "ok" } else { "error" },
            "outcome": outcome,
            "scope": scope,
            "per_function": per_function,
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

/// Hard upper bound on LSP `Content-Length` (16 MiB) enforced before allocation to prevent OOM DoS.
pub const MAX_LSP_CONTENT_LENGTH: usize = 16 * 1024 * 1024;
const MAX_LSP_HEADER_LINES: usize = 64;
const MAX_LSP_HEADER_LINE_BYTES: usize = 16 * 1024;

pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;
    let mut header_lines = 0usize;
    loop {
        let mut raw = Vec::new();
        let mut hit_newline = false;
        loop {
            let buf = reader
                .fill_buf()
                .map_err(|e| format!("failed reading LSP header: {e}"))?;
            if buf.is_empty() {
                break;
            }
            if let Some(pos) = buf.iter().position(|&b| b == b'\n') {
                if raw.len().saturating_add(pos).saturating_add(1) > MAX_LSP_HEADER_LINE_BYTES {
                    return Err(format!(
                        "E_LSP_HEADER_LINE_LIMIT: header line exceeds maximum {MAX_LSP_HEADER_LINE_BYTES} bytes"
                    ));
                }
                raw.extend_from_slice(&buf[..=pos]);
                reader.consume(pos + 1);
                hit_newline = true;
                break;
            }
            if raw.len().saturating_add(buf.len()) > MAX_LSP_HEADER_LINE_BYTES {
                return Err(format!(
                    "E_LSP_HEADER_LINE_LIMIT: header line exceeds maximum {MAX_LSP_HEADER_LINE_BYTES} bytes"
                ));
            }
            let len = buf.len();
            raw.extend_from_slice(buf);
            reader.consume(len);
        }
        if raw.is_empty() && !hit_newline {
            if !saw_any_header {
                return Ok(None);
            }
            return Err("unexpected EOF while reading LSP headers".to_string());
        }
        let line = String::from_utf8(raw)
            .map_err(|e| format!("invalid UTF-8 LSP header line: {e}"))?;
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            if saw_any_header {
                break;
            }
            continue;
        }
        saw_any_header = true;
        header_lines += 1;
        if header_lines > MAX_LSP_HEADER_LINES {
            return Err(format!(
                "E_LSP_HEADER_LIMIT: exceeded maximum {MAX_LSP_HEADER_LINES} LSP header lines"
            ));
        }
        if let Some((name, val)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("Content-Length") {
                let len = val
                    .trim()
                    .parse::<usize>()
                    .map_err(|e| format!("invalid Content-Length `{val}`: {e}"))?;
                if len > MAX_LSP_CONTENT_LENGTH {
                    return Err(format!(
                        "E_LSP_CONTENT_LENGTH_EXCEEDED: Content-Length {len} exceeds maximum {MAX_LSP_CONTENT_LENGTH} bytes"
                    ));
                }
                content_length = Some(len);
            }
        }
    }

    let len = content_length.ok_or_else(|| "missing Content-Length header".to_string())?;
    if len > MAX_LSP_CONTENT_LENGTH {
        return Err(format!(
            "E_LSP_CONTENT_LENGTH_EXCEEDED: Content-Length {len} exceeds maximum {MAX_LSP_CONTENT_LENGTH} bytes"
        ));
    }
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

enum HashLookupResult {
    NotFound,
    Unique(String, Vec<(String, FnDefLocation)>),
    Ambiguous(Vec<String>),
}

/// Applies non-overlapping LSP `TextEdit`s to a document string in reverse order.
pub fn apply_text_edits(src: &str, edits: &[LspTextEdit]) -> String {
    if edits.is_empty() {
        return src.to_string();
    }
    let mut line_starts: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    for segment in src.split('\n') {
        let end = pos + segment.len();
        line_starts.push((pos, end));
        pos = end + 1;
    }
    if line_starts.is_empty() {
        return src.to_string();
    }

    let pos_to_byte = |p: LspPosition| -> usize {
        let line_idx = (p.line as usize).min(line_starts.len() - 1);
        let (ls, le) = line_starts[line_idx];
        ls + utf16_col_to_byte_offset(src.get(ls..le).unwrap_or(""), p.character)
    };

    let mut byte_edits: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            (
                pos_to_byte(e.range.start),
                pos_to_byte(e.range.end),
                e.new_text.as_str(),
            )
        })
        .collect();
    byte_edits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

    let mut out = src.to_string();
    let mut prev_start = usize::MAX;
    for (start, end, replacement) in byte_edits {
        if start <= end
            && end <= out.len()
            && end <= prev_start
            && out.is_char_boundary(start)
            && out.is_char_boundary(end)
        {
            out.replace_range(start..end, replacement);
            prev_start = start;
        }
    }
    out
}

pub struct LspServer {
    root_uri: Option<String>,
    documents: BTreeMap<String, OpenDocument>,
    workspace_files: BTreeMap<String, DocumentAnalysis>,
    hash_index: BTreeMap<String, Vec<(String, FnDefLocation)>>,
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
            root_uri: None,
            documents: BTreeMap::new(),
            workspace_files: BTreeMap::new(),
            hash_index: BTreeMap::new(),
            initialized: false,
            shutdown_requested: false,
        }
    }

    /// Exposes the live workspace content-addressed `hash_index` for inspection/testing.
    pub fn hash_index(&self) -> &BTreeMap<String, Vec<(String, FnDefLocation)>> {
        &self.hash_index
    }

    fn all_doc_uris(&self) -> Vec<String> {
        let mut uris: BTreeSet<String> = self.documents.keys().cloned().collect();
        for u in self.workspace_files.keys() {
            uris.insert(u.clone());
        }
        uris.into_iter().collect()
    }

    fn get_doc_analysis(&self, uri: &str) -> Option<&DocumentAnalysis> {
        self.documents
            .get(uri)
            .map(|d| &d.analysis)
            .or_else(|| self.workspace_files.get(uri))
    }

    fn lookup_hash_prefix(&self, prefix: &str) -> HashLookupResult {
        let lower = prefix.trim_start_matches('#').to_ascii_lowercase();
        if lower.is_empty() || !lower.chars().all(|c| c.is_ascii_hexdigit()) {
            return HashLookupResult::NotFound;
        }
        let matches: Vec<(&String, &Vec<(String, FnDefLocation)>)> = self
            .hash_index
            .iter()
            .filter(|(full_hash, _)| full_hash.starts_with(&lower))
            .collect();
        match matches.len() {
            0 => HashLookupResult::NotFound,
            1 => HashLookupResult::Unique(matches[0].0.clone(), matches[0].1.clone()),
            _ => HashLookupResult::Ambiguous(matches.into_iter().map(|(h, _)| h.clone()).collect()),
        }
    }

    fn find_fn_in_workspace(
        &self,
        preferred_uri: &str,
        fn_name: &str,
    ) -> Option<(String, FnDefLocation)> {
        if let Some(doc) = self.get_doc_analysis(preferred_uri) {
            if let Some(&idx) = doc.fn_map.get(fn_name) {
                return Some((
                    preferred_uri.to_string(),
                    doc.fn_def_location(&doc.functions[idx]),
                ));
            }
        }
        for uri in self.all_doc_uris() {
            if uri == preferred_uri {
                continue;
            }
            if let Some(doc) = self.get_doc_analysis(&uri) {
                if let Some(&idx) = doc.fn_map.get(fn_name) {
                    return Some((uri, doc.fn_def_location(&doc.functions[idx])));
                }
            }
        }
        None
    }

    fn find_struct_in_workspace(
        &self,
        preferred_uri: &str,
        struct_name: &str,
    ) -> Option<(String, &StructInfo)> {
        if let Some(doc) = self.get_doc_analysis(preferred_uri) {
            if let Some(&idx) = doc.struct_map.get(struct_name) {
                return Some((preferred_uri.to_string(), &doc.structs[idx]));
            }
        }
        for uri in self.all_doc_uris() {
            if uri == preferred_uri {
                continue;
            }
            if let Some(doc) = self.get_doc_analysis(&uri) {
                if let Some(&idx) = doc.struct_map.get(struct_name) {
                    return Some((uri, &doc.structs[idx]));
                }
            }
        }
        None
    }

    fn find_enum_in_workspace(
        &self,
        preferred_uri: &str,
        enum_name: &str,
    ) -> Option<(String, &EnumInfo)> {
        if let Some(doc) = self.get_doc_analysis(preferred_uri) {
            if let Some(&idx) = doc.enum_map.get(enum_name) {
                return Some((preferred_uri.to_string(), &doc.enums[idx]));
            }
        }
        for uri in self.all_doc_uris() {
            if uri == preferred_uri {
                continue;
            }
            if let Some(doc) = self.get_doc_analysis(&uri) {
                if let Some(&idx) = doc.enum_map.get(enum_name) {
                    return Some((uri, &doc.enums[idx]));
                }
            }
        }
        None
    }

    fn scan_workspace_root(&mut self, root_path: &Path) {
        if !root_path.is_dir() {
            return;
        }
        let mut found = Vec::new();
        collect_nssa_files(root_path, 0, 3, 256, &mut found);
        for path in found {
            if let Ok(src) = std::fs::read_to_string(&path) {
                let uri = format!("file://{}", path.display());
                if !self.documents.contains_key(&uri) {
                    let analysis = parse_nssa_structure(&src);
                    self.workspace_files.insert(uri, analysis);
                }
            }
        }
        self.rebuild_workspace_index(None);
    }

    fn rebuild_workspace_index(&mut self, primary_uri: Option<&str>) {
        // 1. Collect merged workspace structs & enums for canonical type normalization.
        let uris = self.all_doc_uris();
        let mut all_structs: BTreeMap<String, StructInfo> = BTreeMap::new();
        let mut all_enums: BTreeMap<String, EnumInfo> = BTreeMap::new();
        let mut total_fns = 0usize;

        for uri in &uris {
            if let Some(doc) = self.get_doc_analysis(uri) {
                for s in &doc.structs {
                    all_structs
                        .entry(s.name.clone())
                        .or_insert_with(|| s.clone());
                }
                for e in &doc.enums {
                    all_enums.entry(e.name.clone()).or_insert_with(|| e.clone());
                }
                total_fns += doc.functions.len();
            }
        }
        let (struct_canon_sigs, enum_canon_sigs) =
            build_canonical_type_sigs(&all_structs, &all_enums);

        // 2. Converge canonical workspace-wide Merkle `alpha_blake3` hashes across all docs.
        let mut callee_hashes: BTreeMap<String, String> = BTreeMap::new();
        let mut known_hashes: BTreeSet<String> = BTreeSet::new();
        for uri in &uris {
            if let Some(doc) = self.get_doc_analysis(uri) {
                for f in &doc.functions {
                    callee_hashes
                        .entry(f.name.clone())
                        .or_insert_with(|| f.alpha_blake3.clone());
                    known_hashes.insert(f.alpha_blake3.clone());
                }
            }
        }

        let max_iters = (total_fns + 2).min(16);
        for _ in 0..max_iters {
            let mut changed = false;
            for uri in &uris {
                let doc_opt = if let Some(od) = self.documents.get_mut(uri) {
                    Some(&mut od.analysis)
                } else {
                    self.workspace_files.get_mut(uri)
                };
                if let Some(doc) = doc_opt {
                    for f in &mut doc.functions {
                        let tok_refs: Vec<&str> = f.raw_tokens.iter().map(String::as_str).collect();
                        let h = canonical_fn_alpha_blake3(
                            &tok_refs,
                            &struct_canon_sigs,
                            &enum_canon_sigs,
                            &callee_hashes,
                            &known_hashes,
                        );
                        if f.alpha_blake3 != h {
                            f.alpha_blake3 = h;
                            changed = true;
                        }
                    }
                }
            }
            callee_hashes.clear();
            known_hashes.clear();
            for uri in &uris {
                if let Some(doc) = self.get_doc_analysis(uri) {
                    for f in &doc.functions {
                        callee_hashes
                            .entry(f.name.clone())
                            .or_insert_with(|| f.alpha_blake3.clone());
                        known_hashes.insert(f.alpha_blake3.clone());
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Update module_alpha_blake3 on all docs.
        for uri in &uris {
            let doc_opt = if let Some(od) = self.documents.get_mut(uri) {
                Some(&mut od.analysis)
            } else {
                self.workspace_files.get_mut(uri)
            };
            if let Some(doc) = doc_opt {
                doc.module_alpha_blake3 = compute_module_alpha_blake3(
                    &doc.source,
                    &doc.structs,
                    &doc.enums,
                    &doc.functions,
                    &struct_canon_sigs,
                    &enum_canon_sigs,
                );
            }
        }

        // 3. Populate `hash_index` before lowering so hash-call resolution sees fresh hashes.
        self.populate_hash_index(&uris);

        // 4. Lower primary document + any open cross-file docs + newly scanned workspace files.
        let mut to_lower: Vec<String> = Vec::new();
        if let Some(pu) = primary_uri {
            if self.documents.contains_key(pu) {
                to_lower.push(pu.to_string());
            }
        }
        for (uri, od) in &self.documents {
            if primary_uri == Some(uri.as_str()) {
                continue;
            }
            if od.analysis.has_cross_file_or_hash_deps() || od.analysis.artifacts.is_none() {
                to_lower.push(uri.clone());
            }
        }
        for (uri, doc) in &self.workspace_files {
            if self.documents.contains_key(uri) {
                continue;
            }
            if doc.artifacts.is_none() && doc.diagnostics.is_empty() {
                to_lower.push(uri.clone());
            }
        }

        for uri in to_lower {
            let (diags, art) = self.lower_document_in_workspace(&uri);
            if let Some(od) = self.documents.get_mut(&uri) {
                od.analysis.diagnostics = diags;
                od.analysis.artifacts = art;
            } else if let Some(wf) = self.workspace_files.get_mut(&uri) {
                wf.diagnostics = diags;
                wf.artifacts = art;
            }
        }

        // 5. Refresh `hash_index` with up-to-date `zero_alloca` / `noalias` provenance.
        self.populate_hash_index(&uris);
    }

    fn populate_hash_index(&mut self, uris: &[String]) {
        let mut idx: BTreeMap<String, Vec<(String, FnDefLocation)>> = BTreeMap::new();
        for uri in uris {
            if let Some(doc) = self.get_doc_analysis(uri) {
                for f in &doc.functions {
                    idx.entry(f.alpha_blake3.clone())
                        .or_default()
                        .push((uri.clone(), doc.fn_def_location(f)));
                }
            }
        }
        for entries in idx.values_mut() {
            entries.sort_by(|a, b| {
                a.0.cmp(&b.0)
                    .then_with(|| a.1.decl_line1.cmp(&b.1.decl_line1))
            });
        }
        self.hash_index = idx;
    }

    fn lower_document_in_workspace(
        &self,
        uri: &str,
    ) -> (Vec<LspDiagnostic>, Option<NssaModuleArtifacts>) {
        let Some(doc) = self.get_doc_analysis(uri) else {
            return (Vec::new(), None);
        };

        // Fast path: self-contained single file with no cross-file deps or `#<hash>` calls.
        if !doc.has_cross_file_or_hash_deps() {
            let entry_name = doc
                .functions
                .last()
                .map(|f| f.name.as_str())
                .unwrap_or("main");
            return match lower_nssa_module_to_llvm(
                &doc.source,
                entry_name,
                "document.nssa",
                ".",
                false,
            ) {
                Ok(art) => (Vec::new(), Some(art)),
                Err(err_msg) => {
                    let diag = parse_error_to_diagnostic(&doc.source, &err_msg, &doc.functions);
                    (vec![diag], None)
                }
            };
        }

        // Resolve `#<hash>` calls in this document and collect diagnostics for missing/ambiguous hashes.
        let mut hash_diags: Vec<LspDiagnostic> = Vec::new();
        let mut hash_edits: Vec<LspTextEdit> = Vec::new();
        let local_fn_names: BTreeSet<String> = doc.fn_map.keys().cloned().collect();
        let local_struct_names: BTreeSet<String> = doc.struct_map.keys().cloned().collect();
        let local_enum_names: BTreeSet<String> = doc.enum_map.keys().cloned().collect();

        // Track external symbols to synthesize into the combined lowering buffer.
        // Keyed by (source_uri, fn_name, emitted_name) to avoid duplicates.
        let mut needed_fns: Vec<(String, String, String)> = Vec::new();
        let mut seen_fn_emitted: BTreeSet<String> = local_fn_names.clone();
        let mut needed_structs: BTreeMap<String, String> = BTreeMap::new();
        let mut needed_enums: BTreeMap<String, String> = BTreeMap::new();

        for r in &doc.refs {
            match &r.target {
                RefTarget::HashCall(prefix) => match self.lookup_hash_prefix(prefix) {
                    HashLookupResult::NotFound => {
                        hash_diags.push(LspDiagnostic {
                            range: r.range,
                            severity: 1,
                            code: "E_HASH_NOT_FOUND".to_string(),
                            source: "noble-lsp".to_string(),
                            message: format!(
                                "E_HASH_NOT_FOUND: no function in workspace matches content hash `#{prefix}`"
                            ),
                        });
                    }
                    HashLookupResult::Ambiguous(candidates) => {
                        hash_diags.push(LspDiagnostic {
                            range: r.range,
                            severity: 1,
                            code: "E_HASH_AMBIGUOUS".to_string(),
                            source: "noble-lsp".to_string(),
                            message: format!(
                                "E_HASH_AMBIGUOUS: hash prefix `#{prefix}` matches {} distinct functions ({})",
                                candidates.len(),
                                candidates
                                    .iter()
                                    .map(|h| format!("#{}", safe_str_prefix(h, 12)))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                        });
                    }
                    HashLookupResult::Unique(full_hash, defs) => {
                        if let Some((def_uri, def_loc)) = defs.first() {
                            let emitted_name = if def_uri == uri {
                                def_loc.fn_name.clone()
                            } else if local_fn_names.contains(&def_loc.fn_name) {
                                format!("__noble_h_{}", safe_str_prefix(&full_hash, 16))
                            } else {
                                def_loc.fn_name.clone()
                            };
                            hash_edits.push(LspTextEdit {
                                range: r.range,
                                new_text: emitted_name.clone(),
                            });
                            if def_uri != uri && seen_fn_emitted.insert(emitted_name.clone()) {
                                needed_fns.push((
                                    def_uri.clone(),
                                    def_loc.fn_name.clone(),
                                    emitted_name,
                                ));
                            }
                        }
                    }
                },
                RefTarget::Function(fn_name)
                    if !local_fn_names.contains(fn_name) && !seen_fn_emitted.contains(fn_name) =>
                {
                    if let Some((def_uri, def_loc)) = self.find_fn_in_workspace(uri, fn_name) {
                        seen_fn_emitted.insert(def_loc.fn_name.clone());
                        needed_fns.push((def_uri, def_loc.fn_name.clone(), def_loc.fn_name));
                    }
                }
                RefTarget::Struct(sname)
                    if !local_struct_names.contains(sname)
                        && !needed_structs.contains_key(sname) =>
                {
                    if let Some((def_uri, sinfo)) = self.find_struct_in_workspace(uri, sname) {
                        if let Some(def_doc) = self.get_doc_analysis(&def_uri) {
                            needed_structs.insert(
                                sname.clone(),
                                slice_source_range(&def_doc.source, sinfo.decl_range),
                            );
                        }
                    }
                }
                RefTarget::Enum(ename)
                    if !local_enum_names.contains(ename) && !needed_enums.contains_key(ename) =>
                {
                    if let Some((def_uri, einfo)) = self.find_enum_in_workspace(uri, ename) {
                        if let Some(def_doc) = self.get_doc_analysis(&def_uri) {
                            needed_enums.insert(
                                ename.clone(),
                                slice_source_range(&def_doc.source, einfo.decl_range),
                            );
                        }
                    }
                }
                RefTarget::NamedType(tname)
                    if !local_struct_names.contains(tname)
                        && !local_enum_names.contains(tname)
                        && !needed_structs.contains_key(tname)
                        && !needed_enums.contains_key(tname) =>
                {
                    if let Some((def_uri, sinfo)) = self.find_struct_in_workspace(uri, tname) {
                        if let Some(def_doc) = self.get_doc_analysis(&def_uri) {
                            needed_structs.insert(
                                tname.clone(),
                                slice_source_range(&def_doc.source, sinfo.decl_range),
                            );
                        }
                    } else if let Some((def_uri, einfo)) = self.find_enum_in_workspace(uri, tname) {
                        if let Some(def_doc) = self.get_doc_analysis(&def_uri) {
                            needed_enums.insert(
                                tname.clone(),
                                slice_source_range(&def_doc.source, einfo.decl_range),
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        if !hash_diags.is_empty() {
            return (hash_diags, None);
        }

        // Transitively collect any struct/enum/fn dependencies referenced by imported functions.
        let mut cursor = 0usize;
        let mut imported_fn_sources: Vec<String> = Vec::new();
        while cursor < needed_fns.len() {
            let (def_uri, orig_name, emitted_name) = needed_fns[cursor].clone();
            cursor += 1;
            let Some(def_doc) = self.get_doc_analysis(&def_uri) else {
                continue;
            };
            let Some(&fidx) = def_doc.fn_map.get(&orig_name) else {
                continue;
            };
            let finfo = &def_doc.functions[fidx];
            let mut fn_edits: Vec<LspTextEdit> = Vec::new();
            if emitted_name != orig_name {
                fn_edits.push(LspTextEdit {
                    range: finfo.name_range,
                    new_text: emitted_name.clone(),
                });
            }
            for r in &def_doc.refs {
                if !finfo.decl_range.overlaps(r.range) {
                    continue;
                }
                match &r.target {
                    RefTarget::HashCall(prefix) => {
                        if let HashLookupResult::Unique(fh, defs) = self.lookup_hash_prefix(prefix)
                        {
                            if let Some((t_uri, t_loc)) = defs.first() {
                                let t_emit =
                                    if local_fn_names.contains(&t_loc.fn_name) && t_uri != uri {
                                        format!("__noble_h_{}", safe_str_prefix(&fh, 16))
                                    } else {
                                        t_loc.fn_name.clone()
                                    };
                                fn_edits.push(LspTextEdit {
                                    range: r.range,
                                    new_text: t_emit.clone(),
                                });
                                if t_uri != uri && seen_fn_emitted.insert(t_emit.clone()) {
                                    needed_fns.push((t_uri.clone(), t_loc.fn_name.clone(), t_emit));
                                }
                            }
                        }
                    }
                    RefTarget::Function(callee)
                        if callee != &orig_name && !seen_fn_emitted.contains(callee) =>
                    {
                        if let Some((t_uri, t_loc)) = self.find_fn_in_workspace(&def_uri, callee) {
                            seen_fn_emitted.insert(t_loc.fn_name.clone());
                            needed_fns.push((t_uri, t_loc.fn_name.clone(), t_loc.fn_name));
                        }
                    }
                    RefTarget::Struct(sn) | RefTarget::NamedType(sn) => {
                        if !local_struct_names.contains(sn) && !needed_structs.contains_key(sn) {
                            if let Some((s_uri, sinfo)) =
                                self.find_struct_in_workspace(&def_uri, sn)
                            {
                                if let Some(s_doc) = self.get_doc_analysis(&s_uri) {
                                    needed_structs.insert(
                                        sn.clone(),
                                        slice_source_range(&s_doc.source, sinfo.decl_range),
                                    );
                                }
                            }
                        }
                        if !local_enum_names.contains(sn) && !needed_enums.contains_key(sn) {
                            if let Some((e_uri, einfo)) = self.find_enum_in_workspace(&def_uri, sn)
                            {
                                if let Some(e_doc) = self.get_doc_analysis(&e_uri) {
                                    needed_enums.insert(
                                        sn.clone(),
                                        slice_source_range(&e_doc.source, einfo.decl_range),
                                    );
                                }
                            }
                        }
                    }
                    RefTarget::Enum(en)
                        if !local_enum_names.contains(en) && !needed_enums.contains_key(en) =>
                    {
                        if let Some((e_uri, einfo)) = self.find_enum_in_workspace(&def_uri, en) {
                            if let Some(e_doc) = self.get_doc_analysis(&e_uri) {
                                needed_enums.insert(
                                    en.clone(),
                                    slice_source_range(&e_doc.source, einfo.decl_range),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            let rewritten_def_doc = apply_text_edits(&def_doc.source, &fn_edits);
            let fn_slice = if fn_edits.is_empty() {
                slice_source_range(&def_doc.source, finfo.decl_range)
            } else {
                // Re-parse range if edits shifted columns on the same lines.
                let reparsed = parse_nssa_structure(&rewritten_def_doc);
                reparsed
                    .fn_map
                    .get(&emitted_name)
                    .map(|&idx| {
                        slice_source_range(&rewritten_def_doc, reparsed.functions[idx].decl_range)
                    })
                    .unwrap_or_else(|| slice_source_range(&def_doc.source, finfo.decl_range))
            };
            imported_fn_sources.push(fn_slice);
        }

        // Build combined buffer: external structs/enums prefix + line-preserving body + external fns suffix.
        let mut prefix = String::new();
        for s_src in needed_structs.values() {
            prefix.push_str(s_src);
            prefix.push('\n');
        }
        for e_src in needed_enums.values() {
            prefix.push_str(e_src);
            prefix.push('\n');
        }
        let prefix_lines = prefix.bytes().filter(|&b| b == b'\n').count() as u32;

        let rewritten_body = apply_text_edits(&doc.source, &hash_edits);
        let mut combined = String::with_capacity(prefix.len() + rewritten_body.len() + 256);
        combined.push_str(&prefix);
        combined.push_str(&rewritten_body);
        if !combined.ends_with('\n') {
            combined.push('\n');
        }
        for fn_src in imported_fn_sources {
            combined.push('\n');
            combined.push_str(&fn_src);
            combined.push('\n');
        }

        let entry_name = doc
            .functions
            .last()
            .map(|f| f.name.as_str())
            .unwrap_or("main");
        match lower_nssa_module_to_llvm(&combined, entry_name, "document.nssa", ".", false) {
            Ok(art) => (Vec::new(), Some(art)),
            Err(err_msg) => {
                let adj_err = adjust_error_line_offset(&err_msg, prefix_lines);
                let diag = parse_error_to_diagnostic(&doc.source, &adj_err, &doc.functions);
                (vec![diag], None)
            }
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
                let root_uri = params
                    .get("rootUri")
                    .and_then(Value::as_str)
                    .map(ToString::to_string)
                    .or_else(|| {
                        params
                            .get("workspaceFolders")
                            .and_then(Value::as_array)
                            .and_then(|arr| arr.first())
                            .and_then(|f| f.get("uri"))
                            .and_then(Value::as_str)
                            .map(ToString::to_string)
                    });
                self.root_uri = root_uri.clone();
                if let Some(ref uri) = root_uri {
                    if let Some(root_path) = uri_to_path(uri) {
                        self.scan_workspace_root(&root_path);
                    }
                }
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": 1,
                        "hoverProvider": true,
                        "definitionProvider": true,
                        "referencesProvider": true,
                        "renameProvider": {
                            "prepareProvider": true
                        },
                        "codeActionProvider": true,
                        "executeCommandProvider": {
                            "commands": ["noble.verifyAlive2"]
                        }
                    },
                    "serverInfo": {
                        "name": "noble-lsp",
                        "version": "0.2.0"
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
            "textDocument/references" => {
                let res = self.on_references(&params);
                (vec![ok_response(id, res)], None)
            }
            "textDocument/prepareRename" => {
                let resp = match self.on_prepare_rename(&params) {
                    Ok(val) => ok_response(id, val),
                    Err((code, message)) => err_response(id, code, &message),
                };
                (vec![resp], None)
            }
            "textDocument/rename" => {
                let resp = match self.on_rename(&params) {
                    Ok(val) => ok_response(id, val),
                    Err((code, message)) => err_response(id, code, &message),
                };
                (vec![resp], None)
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
        let analysis = parse_nssa_structure(text);
        self.documents
            .insert(uri.clone(), OpenDocument { version, analysis });
        self.rebuild_workspace_index(Some(&uri));
        let diags = self
            .documents
            .get(&uri)
            .map(|d| d.analysis.diagnostics.clone())
            .unwrap_or_default();
        vec![Self::publish_diagnostics_notification(
            &uri, version, &diags,
        )]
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
        let analysis = parse_nssa_structure(text);
        self.documents
            .insert(uri.clone(), OpenDocument { version, analysis });
        self.rebuild_workspace_index(Some(&uri));
        let diags = self
            .documents
            .get(&uri)
            .map(|d| d.analysis.diagnostics.clone())
            .unwrap_or_default();
        vec![Self::publish_diagnostics_notification(
            &uri, version, &diags,
        )]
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
            let analysis = parse_nssa_structure(text);
            self.documents
                .insert(uri.clone(), OpenDocument { version, analysis });
            self.rebuild_workspace_index(Some(&uri));
            let diags = self
                .documents
                .get(&uri)
                .map(|d| d.analysis.diagnostics.clone())
                .unwrap_or_default();
            return vec![Self::publish_diagnostics_notification(
                &uri, version, &diags,
            )];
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
        if let Ok(path) = resolve_confined_workspace_file(self.root_uri.as_deref(), &uri) {
            if let Ok(src) = std::fs::read_to_string(&path) {
                self.workspace_files
                    .insert(uri.clone(), parse_nssa_structure(&src));
            } else {
                self.workspace_files.remove(&uri);
            }
        } else {
            self.workspace_files.remove(&uri);
        }
        self.rebuild_workspace_index(None);
        vec![Self::publish_diagnostics_notification(&uri, None, &[])]
    }

    fn on_hover(&self, params: &Value) -> Value {
        let (uri, pos) = match extract_text_doc_position(params) {
            Some(v) => v,
            None => return Value::Null,
        };
        let Some(doc) = self.get_doc_analysis(&uri) else {
            return Value::Null;
        };
        let Some(sym) = doc.ref_at(pos) else {
            return Value::Null;
        };

        let markdown: Option<String> = match &sym.target {
            RefTarget::Function(fn_name) => self
                .find_fn_in_workspace(&uri, fn_name)
                .map(|(def_uri, def_loc)| format_fn_hover_markdown(&def_uri, &def_loc)),
            RefTarget::HashCall(prefix) => match self.lookup_hash_prefix(prefix) {
                HashLookupResult::Unique(_, defs) => defs
                    .first()
                    .map(|(def_uri, def_loc)| format_fn_hover_markdown(def_uri, def_loc)),
                HashLookupResult::Ambiguous(hashes) => Some(format!(
                    "**Ambiguous content hash** `#{prefix}` matches {} functions:\n{}",
                    hashes.len(),
                    hashes
                        .iter()
                        .map(|h| format!("- `#{}`", safe_str_prefix(h, 16)))
                        .collect::<Vec<_>>()
                        .join("\n")
                )),
                HashLookupResult::NotFound => Some(format!(
                    "**Unresolved content hash** `#{prefix}` (not found in workspace hash index)"
                )),
            },
            RefTarget::Struct(struct_name) => self
                .find_struct_in_workspace(&uri, struct_name)
                .map(|(def_uri, s)| format_struct_hover_markdown(&def_uri, s)),
            RefTarget::Enum(enum_name) => self
                .find_enum_in_workspace(&uri, enum_name)
                .map(|(def_uri, e)| format_enum_hover_markdown(&def_uri, e)),
            RefTarget::NamedType(type_name) => {
                if let Some((def_uri, s)) = self.find_struct_in_workspace(&uri, type_name) {
                    Some(format_struct_hover_markdown(&def_uri, s))
                } else {
                    self.find_enum_in_workspace(&uri, type_name)
                        .map(|(def_uri, e)| format_enum_hover_markdown(&def_uri, e))
                }
            }
            RefTarget::Var { fn_name, var_name } => {
                doc.fn_map.get(fn_name).and_then(|&idx| {
                    let f = &doc.functions[idx];
                    let v = f.vars.get(var_name)?;
                    Some(format!(
                        "```nssa\n{}: {}\n```\n\n- **Type**: `{}`\n- **Defined at**: line {} (in `{}`)\n- **Kind**: {}",
                        v.name, v.ty, v.ty, v.def_line1, f.name, v.kind_note
                    ))
                })
            }
            RefTarget::StructField {
                struct_name,
                field_name,
            } => self
                .find_struct_in_workspace(&uri, struct_name)
                .and_then(|(def_uri, s)| {
                    let fld = s.fields.iter().find(|f| f.name == *field_name)?;
                    Some(format!(
                        "```nssa\n{}.{}: {}\n```\n\n- **Struct**: `{}` (`{}` line {})\n- **Field defined at**: line {}",
                        s.name,
                        fld.name,
                        fld.ty,
                        s.name,
                        def_uri,
                        s.decl_line1,
                        fld.range.start.line + 1
                    ))
                }),
            RefTarget::EnumVariant {
                enum_name,
                variant_name,
            } => self
                .find_enum_in_workspace(&uri, enum_name)
                .and_then(|(def_uri, e)| {
                    let var = e.variants.iter().find(|v| v.name == *variant_name)?;
                    let payload = var
                        .payload_ty
                        .as_deref()
                        .map(|t| format!("({t})"))
                        .unwrap_or_default();
                    Some(format!(
                        "```nssa\n{}::{}{}\n```\n\n- **Enum**: `{}` (`{}` line {})\n- **Variant defined at**: line {}",
                        e.name,
                        var.name,
                        payload,
                        e.name,
                        def_uri,
                        e.decl_line1,
                        var.range.start.line + 1
                    ))
                }),
        };

        match markdown {
            Some(md) => json!({
                "contents": {
                    "kind": "markdown",
                    "value": md,
                },
                "range": sym.range,
            }),
            None => Value::Null,
        }
    }

    fn on_definition(&self, params: &Value) -> Value {
        let (uri, pos) = match extract_text_doc_position(params) {
            Some(v) => v,
            None => return Value::Null,
        };
        let Some(doc) = self.get_doc_analysis(&uri) else {
            return Value::Null;
        };
        let Some(sym) = doc.ref_at(pos) else {
            return Value::Null;
        };

        let loc: Option<LspLocation> = match &sym.target {
            RefTarget::HashCall(prefix) => match self.lookup_hash_prefix(prefix) {
                HashLookupResult::Unique(_, defs) => {
                    defs.first().map(|(def_uri, def_loc)| LspLocation {
                        uri: def_uri.clone(),
                        range: def_loc.name_range,
                    })
                }
                _ => None,
            },
            RefTarget::Function(fn_name) => {
                self.find_fn_in_workspace(&uri, fn_name)
                    .map(|(def_uri, def_loc)| LspLocation {
                        uri: def_uri,
                        range: def_loc.name_range,
                    })
            }
            RefTarget::Struct(struct_name) => {
                self.find_struct_in_workspace(&uri, struct_name)
                    .map(|(def_uri, s)| LspLocation {
                        uri: def_uri,
                        range: s.name_range,
                    })
            }
            RefTarget::Enum(enum_name) => {
                self.find_enum_in_workspace(&uri, enum_name)
                    .map(|(def_uri, e)| LspLocation {
                        uri: def_uri,
                        range: e.name_range,
                    })
            }
            RefTarget::NamedType(type_name) => {
                if let Some((def_uri, s)) = self.find_struct_in_workspace(&uri, type_name) {
                    Some(LspLocation {
                        uri: def_uri,
                        range: s.name_range,
                    })
                } else {
                    self.find_enum_in_workspace(&uri, type_name)
                        .map(|(def_uri, e)| LspLocation {
                            uri: def_uri,
                            range: e.name_range,
                        })
                }
            }
            RefTarget::Var { fn_name, var_name } => doc.fn_map.get(fn_name).and_then(|&idx| {
                let def_range = doc.functions[idx].vars.get(var_name)?.def_range;
                Some(LspLocation {
                    uri: uri.clone(),
                    range: def_range,
                })
            }),
            RefTarget::StructField {
                struct_name,
                field_name,
            } => self
                .find_struct_in_workspace(&uri, struct_name)
                .and_then(|(def_uri, s)| {
                    let fld = s.fields.iter().find(|f| f.name == *field_name)?;
                    Some(LspLocation {
                        uri: def_uri,
                        range: fld.range,
                    })
                }),
            RefTarget::EnumVariant {
                enum_name,
                variant_name,
            } => self
                .find_enum_in_workspace(&uri, enum_name)
                .and_then(|(def_uri, e)| {
                    let var = e.variants.iter().find(|v| v.name == *variant_name)?;
                    Some(LspLocation {
                        uri: def_uri,
                        range: var.range,
                    })
                }),
        };

        loc.map(|l| json!(l)).unwrap_or(Value::Null)
    }

    fn on_references(&self, params: &Value) -> Value {
        let (uri, pos) = match extract_text_doc_position(params) {
            Some(v) => v,
            None => return json!([]),
        };
        let include_decl = params
            .get("context")
            .and_then(|c| c.get("includeDeclaration"))
            .and_then(Value::as_bool)
            .unwrap_or(true);

        let Some(doc) = self.get_doc_analysis(&uri) else {
            return json!([]);
        };
        let Some(sym) = doc.ref_at(pos) else {
            return json!([]);
        };

        let mut locs: BTreeSet<LspLocation> = BTreeSet::new();
        let all_uris = self.all_doc_uris();

        match &sym.target {
            RefTarget::Function(fn_name) => {
                let def_info = self.find_fn_in_workspace(&uri, fn_name);
                let target_hash = def_info.as_ref().map(|(_, d)| d.alpha_blake3.clone());
                let def_loc = def_info.map(|(du, d)| (du, d.name_range));

                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        match &r.target {
                            RefTarget::Function(n) if n == fn_name => {
                                let is_decl = def_loc
                                    .as_ref()
                                    .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                                if include_decl || !is_decl {
                                    locs.insert(LspLocation {
                                        uri: doc_uri.clone(),
                                        range: r.range,
                                    });
                                }
                            }
                            RefTarget::HashCall(prefix) => {
                                if let Some(ref th) = target_hash {
                                    if let HashLookupResult::Unique(full, _) =
                                        self.lookup_hash_prefix(prefix)
                                    {
                                        if &full == th {
                                            locs.insert(LspLocation {
                                                uri: doc_uri.clone(),
                                                range: r.range,
                                            });
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            RefTarget::HashCall(prefix) => {
                if let HashLookupResult::Unique(target_hash, defs) = self.lookup_hash_prefix(prefix)
                {
                    let target_names: BTreeSet<String> =
                        defs.iter().map(|(_, d)| d.fn_name.clone()).collect();
                    let decl_set: BTreeSet<(String, LspRange)> = defs
                        .iter()
                        .map(|(u, d)| (u.clone(), d.name_range))
                        .collect();

                    for doc_uri in &all_uris {
                        let Some(d) = self.get_doc_analysis(doc_uri) else {
                            continue;
                        };
                        for r in &d.refs {
                            match &r.target {
                                RefTarget::Function(n) if target_names.contains(n) => {
                                    let is_decl = decl_set.contains(&(doc_uri.clone(), r.range));
                                    if include_decl || !is_decl {
                                        locs.insert(LspLocation {
                                            uri: doc_uri.clone(),
                                            range: r.range,
                                        });
                                    }
                                }
                                RefTarget::HashCall(p) => {
                                    if let HashLookupResult::Unique(full, _) =
                                        self.lookup_hash_prefix(p)
                                    {
                                        if full == target_hash {
                                            locs.insert(LspLocation {
                                                uri: doc_uri.clone(),
                                                range: r.range,
                                            });
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            RefTarget::Struct(sname) => {
                let def_loc = self
                    .find_struct_in_workspace(&uri, sname)
                    .map(|(du, s)| (du, s.name_range));
                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        let matches = matches!(
                            &r.target,
                            RefTarget::Struct(n) | RefTarget::NamedType(n) if n == sname
                        );
                        if matches {
                            let is_decl = def_loc
                                .as_ref()
                                .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                            if include_decl || !is_decl {
                                locs.insert(LspLocation {
                                    uri: doc_uri.clone(),
                                    range: r.range,
                                });
                            }
                        }
                    }
                }
            }
            RefTarget::Enum(ename) => {
                let def_loc = self
                    .find_enum_in_workspace(&uri, ename)
                    .map(|(du, e)| (du, e.name_range));
                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        let matches = matches!(
                            &r.target,
                            RefTarget::Enum(n) | RefTarget::NamedType(n) if n == ename
                        );
                        if matches {
                            let is_decl = def_loc
                                .as_ref()
                                .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                            if include_decl || !is_decl {
                                locs.insert(LspLocation {
                                    uri: doc_uri.clone(),
                                    range: r.range,
                                });
                            }
                        }
                    }
                }
            }
            RefTarget::NamedType(tname) => {
                let def_loc = self
                    .find_struct_in_workspace(&uri, tname)
                    .map(|(du, s)| (du, s.name_range))
                    .or_else(|| {
                        self.find_enum_in_workspace(&uri, tname)
                            .map(|(du, e)| (du, e.name_range))
                    });
                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        let matches = matches!(
                            &r.target,
                            RefTarget::Struct(n) | RefTarget::Enum(n) | RefTarget::NamedType(n)
                                if n == tname
                        );
                        if matches {
                            let is_decl = def_loc
                                .as_ref()
                                .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                            if include_decl || !is_decl {
                                locs.insert(LspLocation {
                                    uri: doc_uri.clone(),
                                    range: r.range,
                                });
                            }
                        }
                    }
                }
            }
            RefTarget::Var { fn_name, var_name } => {
                let def_range = doc
                    .fn_map
                    .get(fn_name)
                    .and_then(|&idx| doc.functions[idx].vars.get(var_name))
                    .map(|v| v.def_range);
                for r in &doc.refs {
                    if let RefTarget::Var {
                        fn_name: rf,
                        var_name: rv,
                    } = &r.target
                    {
                        if rf == fn_name && rv == var_name {
                            let is_decl = def_range.is_some_and(|dr| dr == r.range);
                            if include_decl || !is_decl {
                                locs.insert(LspLocation {
                                    uri: uri.clone(),
                                    range: r.range,
                                });
                            }
                        }
                    }
                }
            }
            RefTarget::StructField {
                struct_name,
                field_name,
            } => {
                let def_loc =
                    self.find_struct_in_workspace(&uri, struct_name)
                        .and_then(|(du, s)| {
                            s.fields
                                .iter()
                                .find(|f| f.name == *field_name)
                                .map(|f| (du, f.range))
                        });
                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        if let RefTarget::StructField {
                            struct_name: rs,
                            field_name: rf,
                        } = &r.target
                        {
                            if rs == struct_name && rf == field_name {
                                let is_decl = def_loc
                                    .as_ref()
                                    .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                                if include_decl || !is_decl {
                                    locs.insert(LspLocation {
                                        uri: doc_uri.clone(),
                                        range: r.range,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            RefTarget::EnumVariant {
                enum_name,
                variant_name,
            } => {
                let def_loc = self
                    .find_enum_in_workspace(&uri, enum_name)
                    .and_then(|(du, e)| {
                        e.variants
                            .iter()
                            .find(|v| v.name == *variant_name)
                            .map(|v| (du, v.range))
                    });
                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    for r in &d.refs {
                        if let RefTarget::EnumVariant {
                            enum_name: re,
                            variant_name: rv,
                        } = &r.target
                        {
                            if re == enum_name && rv == variant_name {
                                let is_decl = def_loc
                                    .as_ref()
                                    .is_some_and(|(du, dr)| du == doc_uri && *dr == r.range);
                                if include_decl || !is_decl {
                                    locs.insert(LspLocation {
                                        uri: doc_uri.clone(),
                                        range: r.range,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        let ordered: Vec<LspLocation> = locs.into_iter().collect();
        json!(ordered)
    }

    fn on_prepare_rename(&self, params: &Value) -> Result<Value, (i32, String)> {
        let (uri, pos) = extract_text_doc_position(params).ok_or((
            -32602,
            "missing textDocument/position in prepareRename".to_string(),
        ))?;
        let Some(doc) = self.get_doc_analysis(&uri) else {
            return Ok(Value::Null);
        };
        let Some(sym) = doc.ref_at(pos) else {
            return Ok(Value::Null);
        };

        let placeholder = match &sym.target {
            RefTarget::Var { var_name, .. } => var_name.clone(),
            RefTarget::Function(fn_name) => fn_name.clone(),
            RefTarget::Struct(sname) => sname.clone(),
            RefTarget::Enum(ename) => ename.clone(),
            RefTarget::NamedType(tname) => tname.clone(),
            RefTarget::HashCall(prefix) => {
                return Err((
                    -32602,
                    format!(
                        "E_RENAME_IMMUTABLE_HASH: content-addressed hash `#{prefix}` is immutable; rename the function nickname instead"
                    ),
                ));
            }
            RefTarget::StructField { .. } | RefTarget::EnumVariant { .. } => {
                return Ok(Value::Null);
            }
        };

        Ok(json!({
            "range": sym.range,
            "placeholder": placeholder,
        }))
    }

    fn on_rename(&self, params: &Value) -> Result<Value, (i32, String)> {
        let (uri, pos) = extract_text_doc_position(params).ok_or((
            -32602,
            "missing textDocument/position in rename".to_string(),
        ))?;
        let new_name = params.get("newName").and_then(Value::as_str).ok_or((
            -32602,
            "missing `newName` in textDocument/rename".to_string(),
        ))?;

        let doc = self
            .get_doc_analysis(&uri)
            .ok_or((-32602, format!("document `{uri}` is not open")))?;
        let sym = doc.ref_at(pos).ok_or((
            -32602,
            "E_RENAME_NO_SYMBOL: no renameable symbol at cursor".to_string(),
        ))?;

        let mut changes: BTreeMap<String, Vec<LspTextEdit>> = BTreeMap::new();
        let all_uris = self.all_doc_uris();

        match &sym.target {
            RefTarget::Var { fn_name, var_name } => {
                if !is_valid_ssa_var_name(new_name) {
                    return Err((
                        -32602,
                        format!(
                            "E_PARSE_SSA_NAME: invalid SSA variable name `{new_name}` (must match `%[A-Za-z0-9_]+`)"
                        ),
                    ));
                }
                let fidx = doc
                    .fn_map
                    .get(fn_name)
                    .copied()
                    .ok_or((-32602, format!("enclosing function `{fn_name}` not found")))?;
                let finfo = &doc.functions[fidx];
                if new_name != var_name && finfo.vars.contains_key(new_name) {
                    return Err((
                        -32602,
                        format!(
                            "E_SSA_REDEF: SSA value `{new_name}` is already defined in function `{fn_name}` (single assignment only — no shadowing or mutation!)"
                        ),
                    ));
                }

                let mut ranges: BTreeSet<LspRange> = BTreeSet::new();
                for r in &doc.refs {
                    if let RefTarget::Var {
                        fn_name: rf,
                        var_name: rv,
                    } = &r.target
                    {
                        if rf == fn_name && rv == var_name {
                            ranges.insert(r.range);
                        }
                    }
                }
                let edits: Vec<LspTextEdit> = ranges
                    .into_iter()
                    .map(|range| LspTextEdit {
                        range,
                        new_text: new_name.to_string(),
                    })
                    .collect();
                if !edits.is_empty() {
                    changes.insert(uri, edits);
                }
            }
            RefTarget::Function(old_name) => {
                if !is_valid_nssa_ident(new_name) {
                    return Err((
                        -32602,
                        format!("E_RENAME_INVALID_IDENT: invalid function identifier `{new_name}`"),
                    ));
                }
                if new_name != old_name {
                    for doc_uri in &all_uris {
                        if let Some(d) = self.get_doc_analysis(doc_uri) {
                            if d.fn_map.contains_key(new_name) {
                                return Err((
                                    -32602,
                                    format!(
                                        "E_FN_REDEF: function `{new_name}` is already defined in `{doc_uri}`"
                                    ),
                                ));
                            }
                            if d.struct_map.contains_key(new_name)
                                || d.enum_map.contains_key(new_name)
                            {
                                return Err((
                                    -32602,
                                    format!(
                                        "E_FN_REDEF: symbol `{new_name}` conflicts with type in `{doc_uri}`"
                                    ),
                                ));
                            }
                        }
                    }
                }

                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    let mut ranges: BTreeSet<LspRange> = BTreeSet::new();
                    for r in &d.refs {
                        if let RefTarget::Function(n) = &r.target {
                            if n == old_name {
                                ranges.insert(r.range);
                            }
                        }
                    }
                    if !ranges.is_empty() {
                        changes.insert(
                            doc_uri.clone(),
                            ranges
                                .into_iter()
                                .map(|range| LspTextEdit {
                                    range,
                                    new_text: new_name.to_string(),
                                })
                                .collect(),
                        );
                    }
                }
            }
            RefTarget::Struct(old_name)
            | RefTarget::Enum(old_name)
            | RefTarget::NamedType(old_name) => {
                if !is_valid_nssa_ident(new_name) {
                    return Err((
                        -32602,
                        format!("E_RENAME_INVALID_IDENT: invalid type identifier `{new_name}`"),
                    ));
                }
                let is_enum = matches!(&sym.target, RefTarget::Enum(_))
                    || (matches!(&sym.target, RefTarget::NamedType(_))
                        && self.find_enum_in_workspace(&uri, old_name).is_some());
                let is_struct = matches!(&sym.target, RefTarget::Struct(_))
                    || (!is_enum && self.find_struct_in_workspace(&uri, old_name).is_some());

                if !is_struct && !is_enum {
                    return Err((
                        -32602,
                        format!("E_STRUCT_UNKNOWN: unknown type `{old_name}`"),
                    ));
                }

                if new_name != old_name {
                    for doc_uri in &all_uris {
                        if let Some(d) = self.get_doc_analysis(doc_uri) {
                            if d.struct_map.contains_key(new_name)
                                || d.enum_map.contains_key(new_name)
                                || d.fn_map.contains_key(new_name)
                            {
                                let code = if is_enum {
                                    "E_ENUM_REDEF"
                                } else {
                                    "E_STRUCT_REDEF"
                                };
                                return Err((
                                    -32602,
                                    format!(
                                        "{code}: symbol `{new_name}` already exists in `{doc_uri}`"
                                    ),
                                ));
                            }
                        }
                    }
                }

                for doc_uri in &all_uris {
                    let Some(d) = self.get_doc_analysis(doc_uri) else {
                        continue;
                    };
                    let mut ranges: BTreeSet<LspRange> = BTreeSet::new();
                    for r in &d.refs {
                        let matches = if is_enum {
                            matches!(
                                &r.target,
                                RefTarget::Enum(n) | RefTarget::NamedType(n) if n == old_name
                            )
                        } else {
                            matches!(
                                &r.target,
                                RefTarget::Struct(n) | RefTarget::NamedType(n) if n == old_name
                            )
                        };
                        if matches {
                            ranges.insert(r.range);
                        }
                    }
                    if !ranges.is_empty() {
                        changes.insert(
                            doc_uri.clone(),
                            ranges
                                .into_iter()
                                .map(|range| LspTextEdit {
                                    range,
                                    new_text: new_name.to_string(),
                                })
                                .collect(),
                        );
                    }
                }
            }
            RefTarget::HashCall(prefix) => {
                return Err((
                    -32602,
                    format!(
                        "E_RENAME_IMMUTABLE_HASH: cannot rename content-addressed hash `#{prefix}`; rename the function's human nickname instead"
                    ),
                ));
            }
            RefTarget::StructField { .. } | RefTarget::EnumVariant { .. } => {
                return Err((
                    -32602,
                    "E_RENAME_UNSUPPORTED: renaming fields/variants is not supported".to_string(),
                ));
            }
        }

        Ok(json!({
            "changes": changes,
        }))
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
            .get_doc_analysis(uri)
            .map(|doc| doc.code_actions_for(uri, range))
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
            if let Some(doc) = self.get_doc_analysis(&doc_uri) {
                doc
            } else if uri_to_path(&doc_uri).is_some() {
                let fs_path =
                    resolve_confined_workspace_file(self.root_uri.as_deref(), &doc_uri)?;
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

fn collect_nssa_files(
    dir: &Path,
    depth: usize,
    max_depth: usize,
    max_files: usize,
    out: &mut Vec<PathBuf>,
) {
    if depth > max_depth || out.len() >= max_files {
        return;
    }
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if out.len() >= max_files {
            break;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        let Ok(meta) = std::fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if name.starts_with('.') || name == "target" || name == "node_modules" {
                continue;
            }
            collect_nssa_files(&path, depth + 1, max_depth, max_files, out);
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
}

fn uri_to_path(uri: &str) -> Option<PathBuf> {
    uri.strip_prefix("file://")
        .map(Path::new)
        .map(Path::to_path_buf)
}

/// Resolves a `file://` URI strictly inside the canonical workspace `root_uri`, rejecting:
/// - uninitialized workspace roots,
/// - any `..` (`Component::ParentDir`) traversal component,
/// - any symlink or path resolving outside the canonical workspace root.
fn resolve_confined_workspace_file(
    root_uri: Option<&str>,
    doc_uri: &str,
) -> Result<PathBuf, (i32, String)> {
    let root_uri = root_uri.ok_or_else(|| {
        (
            -32602,
            "E_LSP_PATH_OUTSIDE_WORKSPACE: no workspace root initialized".to_string(),
        )
    })?;
    let root_path = uri_to_path(root_uri).ok_or_else(|| {
        (
            -32602,
            format!("E_LSP_PATH_OUTSIDE_WORKSPACE: invalid workspace root URI `{root_uri}`"),
        )
    })?;
    let canon_root = std::fs::canonicalize(&root_path).map_err(|e| {
        (
            -32602,
            format!(
                "E_LSP_PATH_OUTSIDE_WORKSPACE: cannot canonicalize workspace root `{}`: {e}",
                root_path.display()
            ),
        )
    })?;
    let raw_path = uri_to_path(doc_uri).ok_or_else(|| {
        (
            -32602,
            format!("E_LSP_PATH_OUTSIDE_WORKSPACE: non-file URI `{doc_uri}`"),
        )
    })?;
    if raw_path
        .components()
        .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err((
            -32602,
            format!(
                "E_LSP_PATH_OUTSIDE_WORKSPACE: parent-directory traversal `..` forbidden in `{doc_uri}`"
            ),
        ));
    }
    let canon_target = std::fs::canonicalize(&raw_path).map_err(|e| {
        (
            -32602,
            format!(
                "E_LSP_PATH_OUTSIDE_WORKSPACE: failed canonicalizing `{}`: {e}",
                raw_path.display()
            ),
        )
    })?;
    if !canon_target.starts_with(&canon_root) {
        return Err((
            -32602,
            format!(
                "E_LSP_PATH_OUTSIDE_WORKSPACE: `{}` escapes workspace root `{}`",
                doc_uri,
                canon_root.display()
            ),
        ));
    }
    Ok(canon_target)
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

    #[test]
    fn alpha_blake3_zero_hash_churn_under_var_fn_struct_and_enum_rename() {
        let src1 = "\
struct Pair {
  x: i64,
  y: i64,
}
enum Mode {
  Add,
  Scale(i64),
}
fn eval_pair(%p: Pair, %m: Mode) -> i64 {
  %a = struct.get %p, x
  %b = struct.get %p, y
  %out = match %m {
    Mode::Add => {
      %s = i64.add %a, %b
      yield %s
    },
    Mode::Scale(%k) => {
      %t = i64.mul %a, %k
      %u = i64.add %t, %b
      yield %u
    }
  }
  ret %out
}
";
        let src2 = "\
struct Vec2 {
  x: i64,
  y: i64,
}
enum OpKind {
  Add,
  Scale(i64),
}
fn compute_vec(%vec: Vec2, %op: OpKind) -> i64 {
  %lhs = struct.get %vec, x
  %rhs = struct.get %vec, y
  %res = match %op {
    OpKind::Add => {
      %sum = i64.add %lhs, %rhs
      yield %sum
    },
    OpKind::Scale(%factor) => {
      %prod = i64.mul %lhs, %factor
      %acc = i64.add %prod, %rhs
      yield %acc
    }
  }
  ret %res
}
";
        let a1 = index_nssa_document(src1);
        let a2 = index_nssa_document(src2);
        assert!(a1.diagnostics.is_empty(), "{:?}", a1.diagnostics);
        assert!(a2.diagnostics.is_empty(), "{:?}", a2.diagnostics);
        assert_eq!(a1.functions[0].alpha_blake3, a2.functions[0].alpha_blake3);
        assert_eq!(a1.module_alpha_blake3, a2.module_alpha_blake3);
    }

    fn apply_workspace_edit_map(docs: &mut BTreeMap<String, String>, ws_edit: &Value) {
        let changes = ws_edit["changes"]
            .as_object()
            .expect("WorkspaceEdit.changes");
        for (uri, edits_val) in changes {
            let edits: Vec<LspTextEdit> =
                serde_json::from_value(edits_val.clone()).expect("TextEdit[]");
            let cur = docs.get(uri).expect("doc exists");
            let updated = apply_text_edits(cur, &edits);
            docs.insert(uri.clone(), updated);
        }
    }

    fn find_token_pos(src: &str, line_match: &str, needle: &str) -> LspPosition {
        let (line_idx, line_str) = src
            .lines()
            .enumerate()
            .find(|(_, l)| l.contains(line_match))
            .unwrap_or_else(|| panic!("line matching `{line_match}` not found in:\n{src}"));
        let col = line_str
            .find(needle)
            .unwrap_or_else(|| panic!("needle `{needle}` not found on line `{line_str}`"));
        LspPosition {
            line: line_idx as u32,
            character: byte_offset_to_utf16_col(line_str, col),
        }
    }

    #[test]
    fn workspace_hash_index_cross_file_hover_definition_references_and_rename() {
        let lib_uri = "file:///ws/lib_math.nssa".to_string();
        let app_uri = "file:///ws/app_main.nssa".to_string();

        let lib_src = "\
struct Pair {
  x: i64,
  y: i64,
}

enum Op {
  Add,
  Mul(i64),
}

fn poly_mix(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %a, %a
  %t1 = i64.add %t0, %b
  ret %t1
}

fn pair_apply(%p: Pair, %op: Op) -> i64 {
  %px = struct.get %p, x
  %py = struct.get %p, y
  %r = match %op {
    Op::Add => {
      %s = i64.add %px, %py
      yield %s
    },
    Op::Mul(%k) => {
      %m = i64.mul %px, %k
      %s2 = i64.add %m, %py
      yield %s2
    }
  }
  ret %r
}
"
        .to_string();

        let mut server = LspServer::new();
        let (init_out, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "processId": null, "rootUri": null, "capabilities": {} }
        }));
        assert_eq!(
            init_out[0]["result"]["capabilities"]["renameProvider"]["prepareProvider"],
            true
        );
        assert_eq!(
            init_out[0]["result"]["capabilities"]["referencesProvider"],
            true
        );

        // Open lib_math.nssa
        let (open_lib, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": lib_uri, "languageId": "nssa", "version": 1, "text": lib_src }
            }
        }));
        assert_eq!(open_lib[0]["params"]["diagnostics"], json!([]));

        // Discover poly_mix's canonical alpha_blake3 via hover
        let poly_pos = find_token_pos(&lib_src, "fn poly_mix(", "poly_mix");
        let (hover_poly, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": { "textDocument": { "uri": lib_uri }, "position": poly_pos }
        }));
        let hover_md = hover_poly[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap();
        assert!(hover_md.contains("`poly_mix`"));
        assert!(hover_md.contains(&lib_uri));
        assert!(hover_md.contains("zero_alloca"));
        assert!(hover_md.contains("noalias"));
        let poly_hash = server.documents.get(&lib_uri).unwrap().analysis.functions[0]
            .alpha_blake3
            .clone();
        let short_hash = &poly_hash[..16];
        assert!(hover_md.contains(&format!("#{short_hash}")));
        assert!(hover_md.contains(&poly_hash));
        assert!(server.hash_index().contains_key(&poly_hash));

        // Open app_main.nssa calling BOTH `poly_mix` and `#<short_hash>`, plus `Pair` and `Op`
        let app_src = format!(
            "\
fn run_all(%u: i64, %v: i64) -> i64 {{
  %p = struct.new Pair {{ x: %u, y: %v }}
  %o = enum.new Op::Mul(3)
  %r0 = call pair_apply(%p, %o)
  %r1 = call poly_mix(%u, %v)
  %r2 = call #{short_hash}(%u, %v)
  %s1 = i64.add %r0, %r1
  %s2 = i64.add %s1, %r2
  ret %s2
}}
"
        );
        let (open_app, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": app_uri, "languageId": "nssa", "version": 1, "text": app_src }
            }
        }));
        assert_eq!(
            open_app[0]["params"]["diagnostics"],
            json!([]),
            "app_main should lower cleanly across files: {:?}",
            open_app[0]
        );
        let run_all_hash_before = server.documents.get(&app_uri).unwrap().analysis.functions[0]
            .alpha_blake3
            .clone();

        // Cross-file hover on `call #<short_hash>`
        let hash_call_pos = find_token_pos(
            &app_src,
            &format!("call #{short_hash}"),
            &format!("#{short_hash}"),
        );
        let (hover_hash, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/hover",
            "params": { "textDocument": { "uri": app_uri }, "position": hash_call_pos }
        }));
        let hh_md = hover_hash[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap();
        assert!(hh_md.contains("`poly_mix`"));
        assert!(hh_md.contains(&poly_hash));
        assert!(hh_md.contains(&lib_uri));
        assert!(hh_md.contains("zero_alloca"));

        // Cross-file definition on `call #<short_hash>` jumps to lib_math.nssa exact line/col
        let (def_hash, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/definition",
            "params": { "textDocument": { "uri": app_uri }, "position": hash_call_pos }
        }));
        assert_eq!(def_hash[0]["result"]["uri"], lib_uri);
        assert_eq!(
            def_hash[0]["result"]["range"]["start"]["line"],
            poly_pos.line
        );
        assert_eq!(
            def_hash[0]["result"]["range"]["start"]["character"],
            poly_pos.character
        );

        // Cross-file references on `fn poly_mix` finds decl + human-name caller + `#<hash>` caller
        let (refs_out, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/references",
            "params": {
                "textDocument": { "uri": lib_uri },
                "position": poly_pos,
                "context": { "includeDeclaration": true }
            }
        }));
        let ref_locs: Vec<LspLocation> =
            serde_json::from_value(refs_out[0]["result"].clone()).unwrap();
        assert_eq!(
            ref_locs.len(),
            3,
            "expected decl + name call + hash call: {ref_locs:?}"
        );
        assert!(ref_locs
            .iter()
            .any(|l| l.uri == lib_uri && l.range.start == poly_pos));
        assert!(ref_locs
            .iter()
            .any(|l| l.uri == app_uri && l.range.start == hash_call_pos));

        // Refusal: renaming `%t0` to already-bound `%a` returns E_SSA_REDEF error
        let t0_pos = find_token_pos(&lib_src, "%t0 = i64.mul", "%t0");
        let (redef_err, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": lib_uri }, "position": t0_pos, "newName": "%a" }
        }));
        assert!(
            redef_err[0]["error"]["message"]
                .as_str()
                .unwrap()
                .contains("E_SSA_REDEF"),
            "expected E_SSA_REDEF refusal: {:?}",
            redef_err[0]
        );

        // Refusal: renaming immutable `#<hash>` fails cleanly
        let (hash_rename_err, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": app_uri }, "position": hash_call_pos, "newName": "other" }
        }));
        assert!(hash_rename_err[0]["error"]["message"]
            .as_str()
            .unwrap()
            .contains("E_RENAME_IMMUTABLE_HASH"));

        let mut docs = BTreeMap::from([(lib_uri.clone(), lib_src), (app_uri.clone(), app_src)]);

        // 1) prepareRename + rename `%t0` -> `%sq` (zero hash churn!)
        let (prep_var, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "textDocument/prepareRename",
            "params": { "textDocument": { "uri": lib_uri }, "position": t0_pos }
        }));
        assert_eq!(prep_var[0]["result"]["placeholder"], "%t0");

        let (ren_var, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 9,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": lib_uri }, "position": t0_pos, "newName": "%sq" }
        }));
        apply_workspace_edit_map(&mut docs, &ren_var[0]["result"]);
        assert!(docs[&lib_uri].contains("%sq = i64.mul %a, %a"));
        assert!(docs[&lib_uri].contains("%t1 = i64.add %sq, %b"));
        let (ch_lib1, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": lib_uri, "version": 2 },
                "contentChanges": [{ "text": docs[&lib_uri] }]
            }
        }));
        assert_eq!(ch_lib1[0]["params"]["diagnostics"], json!([]));
        assert_eq!(
            server.documents.get(&lib_uri).unwrap().analysis.functions[0].alpha_blake3,
            poly_hash
        );

        // 2) Cross-file rename `fn poly_mix` -> `fn poly_kernel` (zero hash churn in BOTH files!)
        let (ren_fn, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": lib_uri }, "position": poly_pos, "newName": "poly_kernel" }
        }));
        apply_workspace_edit_map(&mut docs, &ren_fn[0]["result"]);
        assert!(docs[&lib_uri].contains("fn poly_kernel("));
        assert!(docs[&app_uri].contains("call poly_kernel(%u, %v)"));
        assert!(docs[&app_uri].contains(&format!("call #{short_hash}(%u, %v)")));
        let (ch_lib2, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": lib_uri, "version": 3 },
                "contentChanges": [{ "text": docs[&lib_uri] }]
            }
        }));
        let (ch_app2, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": app_uri, "version": 2 },
                "contentChanges": [{ "text": docs[&app_uri] }]
            }
        }));
        assert_eq!(ch_lib2[0]["params"]["diagnostics"], json!([]));
        assert_eq!(ch_app2[0]["params"]["diagnostics"], json!([]));
        assert_eq!(
            server.documents.get(&lib_uri).unwrap().analysis.functions[0].alpha_blake3,
            poly_hash
        );
        assert_eq!(
            server.documents.get(&app_uri).unwrap().analysis.functions[0].alpha_blake3,
            run_all_hash_before
        );

        // 3) Cross-file rename `struct Pair` -> `struct Vec2` and `enum Op` -> `enum Action`
        let pair_pos = find_token_pos(&docs[&lib_uri], "struct Pair {", "Pair");
        let (ren_struct, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": lib_uri }, "position": pair_pos, "newName": "Vec2" }
        }));
        apply_workspace_edit_map(&mut docs, &ren_struct[0]["result"]);
        assert!(docs[&lib_uri].contains("struct Vec2 {"));
        assert!(docs[&lib_uri].contains("fn pair_apply(%p: Vec2, %op: Op)"));
        assert!(docs[&app_uri].contains("struct.new Vec2 {"));

        server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": lib_uri, "version": 4 },
                "contentChanges": [{ "text": docs[&lib_uri] }]
            }
        }));
        server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": app_uri, "version": 3 },
                "contentChanges": [{ "text": docs[&app_uri] }]
            }
        }));

        let op_pos = find_token_pos(&docs[&lib_uri], "enum Op {", "Op");
        let (ren_enum, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "textDocument/rename",
            "params": { "textDocument": { "uri": lib_uri }, "position": op_pos, "newName": "Action" }
        }));
        apply_workspace_edit_map(&mut docs, &ren_enum[0]["result"]);
        assert!(docs[&lib_uri].contains("enum Action {"));
        assert!(docs[&lib_uri].contains("Action::Add =>"));
        assert!(docs[&lib_uri].contains("Action::Mul(%k) =>"));
        assert!(docs[&app_uri].contains("enum.new Action::Mul(3)"));

        let (ch_lib3, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": lib_uri, "version": 5 },
                "contentChanges": [{ "text": docs[&lib_uri] }]
            }
        }));
        let (ch_app3, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": app_uri, "version": 4 },
                "contentChanges": [{ "text": docs[&app_uri] }]
            }
        }));
        assert_eq!(ch_lib3[0]["params"]["diagnostics"], json!([]));
        assert_eq!(ch_app3[0]["params"]["diagnostics"], json!([]));
        assert_eq!(
            server.documents.get(&app_uri).unwrap().analysis.functions[0].alpha_blake3,
            run_all_hash_before
        );
    }

    #[test]
    fn workspace_root_scan_on_initialize_resolves_unopened_hash_target() {
        let tmp = TempDirGuard::new("noble_lsp_root_scan").unwrap();
        let lib_path = tmp.path.join("lib_unopened.nssa");
        let lib_src = "fn cube(%x: i64) -> i64 {\n  %sq = i64.mul %x, %x\n  %c = i64.mul %sq, %x\n  ret %c\n}\n";
        std::fs::write(&lib_path, lib_src).unwrap();

        let cube_hash = index_nssa_document(lib_src).functions[0]
            .alpha_blake3
            .clone();
        let short_hash = &cube_hash[..16];

        let mut server = LspServer::new();
        let root_uri = format!("file://{}", tmp.path.display());
        server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "processId": null, "rootUri": root_uri, "capabilities": {} }
        }));
        assert!(server.hash_index().contains_key(&cube_hash));

        // Open ONLY caller.nssa — lib_unopened.nssa was NEVER opened via didOpen!
        let caller_uri = format!("file://{}/caller.nssa", tmp.path.display());
        let caller_src = format!(
            "fn call_cube(%n: i64) -> i64 {{\n  %r = call #{short_hash}(%n)\n  ret %r\n}}\n"
        );
        let (open_out, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": caller_uri, "languageId": "nssa", "version": 1, "text": caller_src }
            }
        }));
        assert_eq!(open_out[0]["params"]["diagnostics"], json!([]));

        let pos = find_token_pos(
            &caller_src,
            &format!("#{short_hash}"),
            &format!("#{short_hash}"),
        );
        let (def_out, _) = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/definition",
            "params": { "textDocument": { "uri": caller_uri }, "position": pos }
        }));
        assert_eq!(
            def_out[0]["result"]["uri"],
            format!("file://{}", lib_path.display())
        );
        assert_eq!(def_out[0]["result"]["range"]["start"]["line"], 0);
        assert_eq!(def_out[0]["result"]["range"]["start"]["character"], 3);
    }

    #[test]
    fn r2_p1_23_lsp_rejects_oversized_content_length_before_allocating() {
        let oversized = format!(
            "Content-Length: {}\r\n\r\n{{}}",
            MAX_LSP_CONTENT_LENGTH + 1
        );
        let mut reader = std::io::BufReader::new(oversized.as_bytes());
        let err = read_lsp_message(&mut reader).unwrap_err();
        assert!(
            err.contains("E_LSP_CONTENT_LENGTH_EXCEEDED"),
            "expected E_LSP_CONTENT_LENGTH_EXCEEDED, got: {err}"
        );

        let huge = "Content-Length: 999999999999\r\n\r\n";
        let mut reader2 = std::io::BufReader::new(huge.as_bytes());
        let err2 = read_lsp_message(&mut reader2).unwrap_err();
        assert!(
            err2.contains("E_LSP_CONTENT_LENGTH_EXCEEDED"),
            "expected E_LSP_CONTENT_LENGTH_EXCEEDED, got: {err2}"
        );
    }

    #[test]
    fn r2_p1_23_lsp_confines_verify_alive2_uri_and_ignores_symlinks() {
        let ws = TempDirGuard::new("noble_lsp_ws").expect("ws dir");
        let outside = TempDirGuard::new("noble_lsp_outside").expect("outside dir");
        let secret_file = outside.path.join("secret.nssa");
        std::fs::write(&secret_file, "fn secret(%x: i64) -> i64 {\n  ret %x\n}\n").unwrap();

        let inside_file = ws.path.join("inside.nssa");
        std::fs::write(&inside_file, "fn ok(%x: i64) -> i64 {\n  ret %x\n}\n").unwrap();

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            symlink(&secret_file, ws.path.join("escape_file.nssa")).unwrap();
            symlink(&outside.path, ws.path.join("escape_dir")).unwrap();
        }

        // 1. collect_nssa_files MUST NOT follow symlinks (neither file nor dir symlinks).
        let mut collected = Vec::new();
        collect_nssa_files(&ws.path, 0, 4, 100, &mut collected);
        assert_eq!(collected.len(), 1, "expected only inside.nssa, got: {collected:?}");
        assert_eq!(collected[0], inside_file);

        // 2. resolve_confined_workspace_file rejects `..`, absolute outside, symlink escape, and missing root.
        let root_uri = format!("file://{}", ws.path.display());
        let inside_uri = format!("file://{}", inside_file.display());
        assert!(resolve_confined_workspace_file(Some(&root_uri), &inside_uri).is_ok());

        let dotdot_uri = format!("file://{}/../secret.nssa", ws.path.display());
        let err_dd = resolve_confined_workspace_file(Some(&root_uri), &dotdot_uri).unwrap_err();
        assert!(err_dd.1.contains("E_LSP_PATH_OUTSIDE_WORKSPACE"));

        let outside_uri = format!("file://{}", secret_file.display());
        let err_out = resolve_confined_workspace_file(Some(&root_uri), &outside_uri).unwrap_err();
        assert!(err_out.1.contains("E_LSP_PATH_OUTSIDE_WORKSPACE"));

        let err_noroot = resolve_confined_workspace_file(None, &inside_uri).unwrap_err();
        assert!(err_noroot.1.contains("E_LSP_PATH_OUTSIDE_WORKSPACE"));

        #[cfg(unix)]
        {
            let sym_uri = format!("file://{}/escape_file.nssa", ws.path.display());
            let err_sym = resolve_confined_workspace_file(Some(&root_uri), &sym_uri).unwrap_err();
            assert!(err_sym.1.contains("E_LSP_PATH_OUTSIDE_WORKSPACE"));

            // Also verify through LspServer::handle_message for `noble.verifyAlive2`.
            let mut server = LspServer::new();
            let _ = server.handle_message(&json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "rootUri": root_uri }
            }));
            let (resp_sym, _) = server.handle_message(&json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "workspace/executeCommand",
                "params": {
                    "command": "noble.verifyAlive2",
                    "arguments": [{ "uri": sym_uri }]
                }
            }));
            assert!(
                resp_sym[0]["error"]["message"]
                    .as_str()
                    .unwrap_or("")
                    .contains("E_LSP_PATH_OUTSIDE_WORKSPACE"),
                "expected E_LSP_PATH_OUTSIDE_WORKSPACE, got: {}",
                resp_sym[0]
            );
        }

        // Verify TempDirGuard sets private 0o700 permissions on Unix.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&ws.path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700, "TempDirGuard must be mode 0o700");
        }
    }

    #[test]
    fn r2_p1_23_utf8_multibyte_tokenizing_and_text_edits_never_panic() {
        let src = "fn f_éλ🦀(%x: i64) -> i64 {\n  // comment café → 🦀\n  %y = i64.add %x, 1\n  ret %y\n}\n";
        let toks = tokenize_with_spans(src);
        assert!(toks.iter().any(|t| t.text == "f_éλ🦀"));
        assert!(toks.iter().any(|t| t.text == "->"));

        // Non-char-boundary byte offsets must floor safely instead of panicking.
        // "é" (2B, 1 UTF-16), "λ" (2B, 1 UTF-16), "🦀" (4B, 2 UTF-16).
        assert_eq!(byte_offset_to_utf16_col("éλ🦀", 1), 0);
        assert_eq!(byte_offset_to_utf16_col("éλ🦀", 3), 1);
        assert_eq!(byte_offset_to_utf16_col("éλ🦀", 5), 2);
        assert_eq!(safe_str_prefix("éλ🦀", 1), "");
        assert_eq!(safe_str_prefix("éλ🦀", 3), "é");
        assert_eq!(safe_str_prefix("éλ🦀", 5), "éλ");

        // Overlapping / emoji edits must not panic.
        let edits = vec![
            LspTextEdit {
                range: LspRange {
                    start: LspPosition { line: 0, character: 3 },
                    end: LspPosition { line: 0, character: 9 },
                },
                new_text: "g_ok".to_string(),
            },
            LspTextEdit {
                range: LspRange {
                    start: LspPosition { line: 0, character: 5 },
                    end: LspPosition { line: 0, character: 10 },
                },
                new_text: "overlap".to_string(),
            },
        ];
        let edited = apply_text_edits(src, &edits);
        assert!(edited.contains("fn "));
    }
}
