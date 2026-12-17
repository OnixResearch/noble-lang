#![forbid(unsafe_code)]
//! Real `syn` + `proc_macro2::TokenStream` AST-based Verus hygiene, module-parity,
//! and reviewed-property verifier (`noble-ci-gates verus-ast-audit`).
//!
//! Eliminates regex/ad-hoc-lexer parsing of Rust/Verus source code permanently:
//! 1. **Zero forbidden Verus bypass tokens** (`assume(`, `admit(`, `external_body`,
//!    `assume_specification`, `external_fn_specification`, `external_type_specification`,
//!    `verifier::external`, `verifier::axiom`, `axiom fn`, `unsafe`, `#[allow(...)]`,
//!    `#![allow(...)]`, and `#[cfg_attr(..., allow(...))]`) across BOTH top-level AST items
//!    AND inside `verus! { ... }` macro token streams — immune to `"/*"` string literals,
//!    nested `/* /* */ */` comments, raw strings, char literals, and lifetimes `'a`.
//! 2. **Zero non-test `#[cfg(not(verus_keep_ghost))]`** outside `#[cfg(test)]` items and
//!    the single explicit `pub use noble_pcc_elf_core::{...};` re-export in
//!    `crates/noble-pcc-core/src/lib.rs`.
//! 3. **100% module-list parity** between `crates/noble-pcc-elf-core/src/lib.rs`
//!    (`pub mod ...;`) and `crates/noble-pcc-core/src/lib.rs`
//!    (`#[cfg(verus_keep_ghost)] #[path = "..."] pub mod ...;`), plus zero orphan `.rs` files.
//! 4. **100% `pub fn`, `spec fn`, and `pub const` inventory & BLAKE3-256 canonical
//!    token-stream fingerprinting** (parsing `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`
//!    attributes even across blank lines and comments), cross-checking every top-level
//!    `pub fn`, `spec fn`, and `pub const` plus canonical token-stream parity against
//!    `scripts/verus-reviewed-properties.json`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use proc_macro2::{Delimiter, Group, Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use serde::{Deserialize, Serialize};
use syn::visit::{self, Visit};
use syn::{Attribute, Expr, File, Item, ItemUse, Lit, Meta, UseTree, Visibility};

use crate::{cli_arg_val, cli_has_flag, rel_slash_path};

pub const VERUS_AST_AUDIT_SCHEMA: &str = "noble-verus-ast-audit/v1";
pub const VERUS_AST_PINS_SCHEMA: &str = "noble-verus-ast-pins/v1";
pub const REVIEWED_PINS_SCHEMA: &str = "noble-verus-reviewed-properties/v1";
pub const DEFAULT_PINS_REL_PATH: &str = "scripts/verus-reviewed-properties.json";

const CLAUSE_KEYWORDS: &[&str] = &["requires", "ensures", "decreases", "invariant", "recommends"];
const EXTRA_VERUS_HEADER_KEYWORDS: &[&str] = &["opens_invariants", "no_unwind", "via", "returns"];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ForbiddenTokenKind {
    AssumeCall,
    AdmitCall,
    ExternalBody,
    AssumeSpecification,
    ExternalFnSpecification,
    ExternalTypeSpecification,
    VerifierExternal,
    VerifierAxiom,
    AxiomFn,
    UnsafeKeyword,
    AllowAttribute,
    ExpectAttribute,
    MacroRules,
    IncludeMacro,
    PathRedirection,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ForbiddenTokenFinding {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub kind: ForbiddenTokenKind,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CfgBypassFinding {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModuleParityFinding {
    pub module: String,
    pub detail: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RosterDriftKind {
    PubFnUnpinned,
    PinnedFnMissing,
    SpecFnUnpinned,
    SpecFnStalePin,
    PubConstUnpinned,
    PubConstStalePin,
    SourcePathMismatch,
    TokenStreamDrift,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RosterDriftFinding {
    pub kind: RosterDriftKind,
    pub item: String,
    pub detail: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AstFnKind {
    PubExecFn,
    PrivateExecFn,
    PubProofFn,
    PrivateProofFn,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AstFnRecord {
    pub qualified_name: String,
    pub source: String,
    pub kind: AstFnKind,
    pub is_public_exec: bool,
    pub attributes: Vec<String>,
    pub verus_spec_payloads: Vec<String>,
    pub signature_tokens: String,
    pub inline_clauses: BTreeMap<String, Vec<String>>,
    pub token_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AstSpecFnRecord {
    pub qualified_name: String,
    pub source: String,
    pub attributes: Vec<String>,
    pub definition_tokens: String,
    pub token_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AstPubConstRecord {
    pub qualified_name: String,
    pub source: String,
    pub attributes: Vec<String>,
    pub declaration_tokens: String,
    pub token_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SingleFileHygieneReport {
    pub file: String,
    pub forbidden_token_findings: Vec<ForbiddenTokenFinding>,
    pub cfg_bypass_findings: Vec<CfgBypassFinding>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModuleAstInventory {
    pub module: String,
    pub source: String,
    pub functions: BTreeMap<String, AstFnRecord>,
    pub spec_fns: BTreeMap<String, AstSpecFnRecord>,
    pub pub_consts: BTreeMap<String, AstPubConstRecord>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FullAstInventory {
    pub functions: BTreeMap<String, AstFnRecord>,
    pub spec_fns: BTreeMap<String, AstSpecFnRecord>,
    pub pub_consts: BTreeMap<String, AstPubConstRecord>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerusAstAuditReport {
    pub schema: String,
    pub status: String,
    pub files_audited: usize,
    pub elf_core_modules: Vec<String>,
    pub core_local_modules: Vec<String>,
    pub pub_fn_count: usize,
    pub pinned_function_count: usize,
    pub spec_fn_count: usize,
    pub pub_const_count: usize,
    pub verus_spec_attr_fn_count: usize,
    pub corpus_ast_blake3: String,
    pub pins_blake3: String,
    pub legacy_python_truncated_pins: Vec<String>,
    pub forbidden_token_findings: Vec<ForbiddenTokenFinding>,
    pub cfg_bypass_findings: Vec<CfgBypassFinding>,
    pub module_parity_findings: Vec<ModuleParityFinding>,
    pub roster_and_drift_findings: Vec<RosterDriftFinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inventory: Option<FullAstInventory>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerusAstPinsFile {
    pub schema: String,
    pub corpus_ast_blake3: String,
    pub functions: BTreeMap<String, String>,
    pub spec_fns: BTreeMap<String, String>,
    pub pub_consts: BTreeMap<String, String>,
}

impl VerusAstAuditReport {
    pub fn is_clean(&self) -> bool {
        self.forbidden_token_findings.is_empty()
            && self.cfg_bypass_findings.is_empty()
            && self.module_parity_findings.is_empty()
            && self.roster_and_drift_findings.is_empty()
    }
}

#[derive(Clone, Debug, Deserialize)]
struct ReviewedPinsFile {
    schema: String,
    functions: BTreeMap<String, PinnedFunctionEntry>,
    spec_fns: BTreeMap<String, PinnedSpecFnEntry>,
    consts: BTreeMap<String, PinnedConstEntry>,
}

#[derive(Clone, Debug, Deserialize)]
struct PinnedFunctionEntry {
    source: String,
    signature: String,
    attributes: Vec<String>,
    requires: Vec<String>,
    ensures: Vec<String>,
    decreases: Vec<String>,
    invariant: Vec<String>,
    recommends: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
struct PinnedSpecFnEntry {
    source: String,
    attributes: Vec<String>,
    definition: String,
}

#[derive(Clone, Debug, Deserialize)]
struct PinnedConstEntry {
    source: String,
    attributes: Vec<String>,
    declaration: String,
}

// ============================================================================
// Canonical Token Representation & Injective BLAKE3-256 Fingerprinting
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CanonDelim {
    Paren,
    Bracket,
    Brace,
    None,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CanonToken {
    Ident(String),
    Literal(String),
    Punct(char),
    Group(CanonDelim, Vec<CanonToken>),
}

fn canon_delim(d: Delimiter) -> CanonDelim {
    match d {
        Delimiter::Parenthesis => CanonDelim::Paren,
        Delimiter::Bracket => CanonDelim::Bracket,
        Delimiter::Brace => CanonDelim::Brace,
        Delimiter::None => CanonDelim::None,
    }
}

fn canonicalize_token_stream(stream: TokenStream) -> Vec<CanonToken> {
    let mut out = Vec::new();
    for tt in stream {
        match tt {
            TokenTree::Ident(id) => out.push(CanonToken::Ident(id.to_string())),
            TokenTree::Literal(lit) => out.push(CanonToken::Literal(lit.to_string())),
            TokenTree::Punct(p) => out.push(CanonToken::Punct(p.as_char())),
            TokenTree::Group(g) => {
                let inner = canonicalize_token_stream(g.stream());
                out.push(CanonToken::Group(canon_delim(g.delimiter()), inner));
            }
        }
    }
    out
}

fn canonicalize_str_tokens(src: &str) -> Result<Vec<CanonToken>, String> {
    let ts: TokenStream = syn::parse_str(src)
        .map_err(|e| format!("failed tokenizing Rust/Verus fragment `{src}`: {e}"))?;
    Ok(canonicalize_token_stream(ts))
}

fn hash_canon_tokens(hasher: &mut blake3::Hasher, tokens: &[CanonToken]) {
    let count_u64 = u64::try_from(tokens.len()).unwrap_or(u64::MAX);
    hasher.update(&count_u64.to_le_bytes());
    for tok in tokens {
        match tok {
            CanonToken::Ident(s) => {
                hasher.update(b"I");
                let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                hasher.update(s.as_bytes());
            }
            CanonToken::Literal(s) => {
                hasher.update(b"L");
                let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                hasher.update(s.as_bytes());
            }
            CanonToken::Punct(c) => {
                hasher.update(b"P");
                let mut buf = [0u8; 4];
                let encoded = c.encode_utf8(&mut buf);
                hasher.update(&[u8::try_from(encoded.len()).unwrap_or(0)]);
                hasher.update(encoded.as_bytes());
            }
            CanonToken::Group(delim, inner) => {
                let tag: &[u8] = match delim {
                    CanonDelim::Paren => b"G(",
                    CanonDelim::Bracket => b"G[",
                    CanonDelim::Brace => b"G{",
                    CanonDelim::None => b"G_",
                };
                hasher.update(tag);
                hash_canon_tokens(hasher, inner);
            }
        }
    }
}

fn hash_length_prefixed_str(hasher: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(s.as_bytes());
}

fn span_line_col(span: Span) -> (usize, usize) {
    let start = span.start();
    (start.line, start.column + 1)
}

fn ident_base_name(id: &Ident) -> String {
    let raw = id.to_string();
    raw.strip_prefix("r#").unwrap_or(&raw).to_string()
}

fn is_punct_char(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch)
}

fn is_ident_named(tt: &TokenTree, expected: &str) -> bool {
    matches!(tt, TokenTree::Ident(id) if ident_base_name(id) == expected)
}

fn is_group_delim(tt: &TokenTree, delim: Delimiter) -> bool {
    matches!(tt, TokenTree::Group(g) if g.delimiter() == delim)
}

// ============================================================================
// Pillar 1: Token-Stream Forbidden Verus Bypass / Unsafe / #[allow] Scanner
// ============================================================================

fn scan_tokens_for_forbidden(
    file: &str,
    stream: TokenStream,
    findings: &mut Vec<ForbiddenTokenFinding>,
) {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let len = tts.len();
    let mut i = 0usize;

    while i < len {
        match &tts[i] {
            TokenTree::Ident(id) => {
                let name = ident_base_name(id);
                let (line, column) = span_line_col(id.span());
                match name.as_str() {
                    "unsafe" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::UnsafeKeyword,
                            detail: "forbidden `unsafe` token".to_string(),
                        });
                    }
                    "external_body" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::ExternalBody,
                            detail: "forbidden Verus `external_body` bypass token".to_string(),
                        });
                    }
                    "assume_specification" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::AssumeSpecification,
                            detail: "forbidden Verus `assume_specification` bypass token"
                                .to_string(),
                        });
                    }
                    "external_fn_specification" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::ExternalFnSpecification,
                            detail: "forbidden Verus `external_fn_specification` bypass token"
                                .to_string(),
                        });
                    }
                    "external_type_specification" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::ExternalTypeSpecification,
                            detail: "forbidden Verus `external_type_specification` bypass token"
                                .to_string(),
                        });
                    }
                    "assume" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::AssumeCall,
                            detail: "forbidden Verus `assume` verification-escape identifier"
                                .to_string(),
                        });
                    }
                    "admit" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::AdmitCall,
                            detail: "forbidden Verus `admit` verification-escape identifier"
                                .to_string(),
                        });
                    }
                    "external" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::VerifierExternal,
                            detail: "forbidden Verus `external` verification-escape identifier"
                                .to_string(),
                        });
                    }
                    "macro_rules" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::MacroRules,
                            detail: "forbidden `macro_rules!` definition inside verified crate"
                                .to_string(),
                        });
                    }
                    "include" => {
                        findings.push(ForbiddenTokenFinding {
                            file: file.to_string(),
                            line,
                            column,
                            kind: ForbiddenTokenKind::IncludeMacro,
                            detail: "forbidden `include!` source redirection inside verified crate"
                                .to_string(),
                        });
                    }
                    "verifier" => {
                        if i + 3 < len
                            && is_punct_char(&tts[i + 1], ':')
                            && is_punct_char(&tts[i + 2], ':')
                        {
                            if let TokenTree::Ident(rhs) = &tts[i + 3] {
                                let rhs_name = ident_base_name(rhs);
                                if rhs_name == "external" {
                                    findings.push(ForbiddenTokenFinding {
                                        file: file.to_string(),
                                        line,
                                        column,
                                        kind: ForbiddenTokenKind::VerifierExternal,
                                        detail: "forbidden `verifier::external` bypass".to_string(),
                                    });
                                    i += 4;
                                    continue;
                                } else if rhs_name == "axiom" {
                                    findings.push(ForbiddenTokenFinding {
                                        file: file.to_string(),
                                        line,
                                        column,
                                        kind: ForbiddenTokenKind::VerifierAxiom,
                                        detail: "forbidden `verifier::axiom` bypass".to_string(),
                                    });
                                    i += 4;
                                    continue;
                                }
                            }
                        }
                    }
                    "axiom" => {
                        let next_is_fn = i + 1 < len && is_ident_named(&tts[i + 1], "fn");
                        let next_is_mod_fn = i + 2 < len
                            && (is_ident_named(&tts[i + 1], "proof")
                                || is_ident_named(&tts[i + 1], "broadcast"))
                            && is_ident_named(&tts[i + 2], "fn");
                        if next_is_fn || next_is_mod_fn {
                            findings.push(ForbiddenTokenFinding {
                                file: file.to_string(),
                                line,
                                column,
                                kind: ForbiddenTokenKind::AxiomFn,
                                detail: "forbidden Verus `axiom fn` declaration".to_string(),
                            });
                        } else {
                            findings.push(ForbiddenTokenFinding {
                                file: file.to_string(),
                                line,
                                column,
                                kind: ForbiddenTokenKind::VerifierAxiom,
                                detail: "forbidden Verus `axiom` verification-escape identifier"
                                    .to_string(),
                            });
                        }
                    }
                    _ => {}
                }
            }
            TokenTree::Punct(p) if p.as_char() == '#' => {
                // Detect outer `#[...]` or inner `#![...]` attributes for `allow(...)`,
                // `expect(...)`, and `cfg_attr(..., allow(...)|expect(...))`.
                let bracket_idx = if i + 1 < len && is_punct_char(&tts[i + 1], '!') {
                    i + 2
                } else {
                    i + 1
                };
                if bracket_idx < len {
                    if let TokenTree::Group(g) = &tts[bracket_idx] {
                        if g.delimiter() == Delimiter::Bracket {
                            scan_attribute_for_allow_or_expect(file, g.stream(), findings);
                        }
                    }
                }
            }
            TokenTree::Group(g) => {
                scan_tokens_for_forbidden(file, g.stream(), findings);
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        i += 1;
    }
}

fn scan_attribute_for_allow_or_expect(
    file: &str,
    attr_stream: TokenStream,
    findings: &mut Vec<ForbiddenTokenFinding>,
) {
    let tts: Vec<TokenTree> = attr_stream.into_iter().collect();
    if tts.is_empty() {
        return;
    }
    // Ignore doc comment attributes `#[doc = "..."]`
    if is_ident_named(&tts[0], "doc") {
        return;
    }
    if let TokenTree::Ident(id) = &tts[0] {
        let name = ident_base_name(id);
        let (line, column) = span_line_col(id.span());
        if name == "allow" {
            findings.push(ForbiddenTokenFinding {
                file: file.to_string(),
                line,
                column,
                kind: ForbiddenTokenKind::AllowAttribute,
                detail: "forbidden `#[allow(...)]` / `#![allow(...)]` attribute".to_string(),
            });
            return;
        }
        if name == "expect" {
            findings.push(ForbiddenTokenFinding {
                file: file.to_string(),
                line,
                column,
                kind: ForbiddenTokenKind::ExpectAttribute,
                detail: "forbidden `#[expect(...)]` / `#![expect(...)]` lint-suppression attribute"
                    .to_string(),
            });
            return;
        }
        if name == "cfg_attr" {
            if let Some(TokenTree::Group(g)) = tts.get(1) {
                if g.delimiter() == Delimiter::Parenthesis {
                    scan_cfg_attr_args_for_allow_or_expect(file, g.stream(), findings);
                }
            }
        }
    }
}

fn scan_cfg_attr_args_for_allow_or_expect(
    file: &str,
    args_stream: TokenStream,
    findings: &mut Vec<ForbiddenTokenFinding>,
) {
    // `cfg_attr(predicate, attr1, attr2, ...)` — split top-level commas, skip predicate (index 0)
    let segments = split_top_level_commas(args_stream);
    for attr_seg in segments.into_iter().skip(1) {
        let mut ts = TokenStream::new();
        ts.extend(attr_seg);
        scan_attribute_for_allow_or_expect(file, ts, findings);
    }
}

fn split_top_level_commas(stream: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut parts = Vec::new();
    let mut cur = Vec::new();
    for tt in stream {
        if is_punct_char(&tt, ',') {
            parts.push(cur);
            cur = Vec::new();
        } else {
            cur.push(tt);
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

// ============================================================================
// Pillar 2: Exact Recursive Boolean `#[cfg(...)]` & `#[path = "..."]` Enforcement
// ============================================================================

#[derive(Clone, Debug)]
enum CfgExpr {
    VerusKeepGhost,
    Test,
    Atom(String),
    Not(Box<CfgExpr>),
    All(Vec<CfgExpr>),
    Any(Vec<CfgExpr>),
}

impl CfgExpr {
    fn contains_verus_keep_ghost(&self) -> bool {
        match self {
            Self::VerusKeepGhost => true,
            Self::Test | Self::Atom(_) => false,
            Self::Not(inner) => inner.contains_verus_keep_ghost(),
            Self::All(items) | Self::Any(items) => {
                items.iter().any(Self::contains_verus_keep_ghost)
            }
        }
    }

    fn collect_atoms(&self, atoms: &mut BTreeSet<String>) {
        match self {
            Self::VerusKeepGhost | Self::Test => {}
            Self::Atom(name) => {
                atoms.insert(name.clone());
            }
            Self::Not(inner) => inner.collect_atoms(atoms),
            Self::All(items) | Self::Any(items) => {
                for item in items {
                    item.collect_atoms(atoms);
                }
            }
        }
    }

    fn eval(&self, verus_keep_ghost: bool, is_test: bool, atom_vals: &BTreeMap<String, bool>) -> bool {
        match self {
            Self::VerusKeepGhost => verus_keep_ghost,
            Self::Test => is_test,
            Self::Atom(name) => atom_vals.get(name).copied().unwrap_or(false),
            Self::Not(inner) => !inner.eval(verus_keep_ghost, is_test, atom_vals),
            Self::All(items) => items
                .iter()
                .all(|e| e.eval(verus_keep_ghost, is_test, atom_vals)),
            Self::Any(items) => items
                .iter()
                .any(|e| e.eval(verus_keep_ghost, is_test, atom_vals)),
        }
    }
}

fn parse_cfg_meta(meta: &Meta) -> Result<CfgExpr, String> {
    match meta {
        Meta::Path(p) => {
            if p.is_ident("verus_keep_ghost") {
                Ok(CfgExpr::VerusKeepGhost)
            } else if p.is_ident("test") {
                Ok(CfgExpr::Test)
            } else {
                Ok(CfgExpr::Atom(p.to_token_stream().to_string()))
            }
        }
        Meta::NameValue(nv) => Ok(CfgExpr::Atom(nv.to_token_stream().to_string())),
        Meta::List(list) => {
            if list.path.is_ident("not") {
                let mut inner_items = Vec::new();
                list.parse_nested_meta(|nested| {
                    inner_items.push(parse_cfg_meta(&nested_to_meta(&nested)?)
                        .map_err(|e| nested.error(e))?);
                    Ok(())
                })
                .map_err(|e| e.to_string())?;
                if inner_items.len() != 1 {
                    return Err("`not(...)` expects exactly one predicate".to_string());
                }
                let Some(only) = inner_items.pop() else {
                    return Err("empty `not(...)` predicate".to_string());
                };
                Ok(CfgExpr::Not(Box::new(only)))
            } else if list.path.is_ident("all") {
                let mut inner_items = Vec::new();
                list.parse_nested_meta(|nested| {
                    inner_items.push(parse_cfg_meta(&nested_to_meta(&nested)?)
                        .map_err(|e| nested.error(e))?);
                    Ok(())
                })
                .map_err(|e| e.to_string())?;
                Ok(CfgExpr::All(inner_items))
            } else if list.path.is_ident("any") {
                let mut inner_items = Vec::new();
                list.parse_nested_meta(|nested| {
                    inner_items.push(parse_cfg_meta(&nested_to_meta(&nested)?)
                        .map_err(|e| nested.error(e))?);
                    Ok(())
                })
                .map_err(|e| e.to_string())?;
                Ok(CfgExpr::Any(inner_items))
            } else {
                Ok(CfgExpr::Atom(list.to_token_stream().to_string()))
            }
        }
    }
}

fn parse_cfg_tokens(stream: TokenStream) -> Result<CfgExpr, String> {
    let meta: Meta = syn::parse2(stream).map_err(|e| e.to_string())?;
    parse_cfg_meta(&meta)
}

/// True iff `expr` is unconditionally `false` whenever `test == false` (for every
/// assignment to `verus_keep_ghost` and all other cfg atoms).
fn cfg_expr_requires_test(expr: &CfgExpr) -> bool {
    let mut atom_set = BTreeSet::new();
    expr.collect_atoms(&mut atom_set);
    let atoms: Vec<String> = atom_set.into_iter().collect();
    if atoms.len() > 12 {
        return false;
    }
    let combinations = 1usize << atoms.len();
    let mut vals = BTreeMap::new();
    for mask in 0..combinations {
        for (bit, name) in atoms.iter().enumerate() {
            vals.insert(name.clone(), ((mask >> bit) & 1) != 0);
        }
        if expr.eval(false, false, &vals) || expr.eval(true, false, &vals) {
            return false;
        }
    }
    true
}

/// True iff there exists an assignment to unknown cfg atoms under production builds
/// (`test == false`) where `expr` evaluates to `true` under `rustc` (`verus_keep_ghost == false`)
/// and `false` under Verus (`verus_keep_ghost == true`).
///
/// Catches `not(verus_keep_ghost)`, `not(all(verus_keep_ghost))`, `not(any(verus_keep_ghost))`,
/// `all(not(verus_keep_ghost), ...)`, `any(test, not(all(verus_keep_ghost)))`, triple negations,
/// and De Morgan equivalents. Fails closed (`true`) if a predicate mentions `verus_keep_ghost`
/// with > 12 distinct unknown atoms.
fn cfg_expr_can_bypass_verus(expr: &CfgExpr) -> bool {
    if !expr.contains_verus_keep_ghost() {
        return false;
    }
    let mut atom_set = BTreeSet::new();
    expr.collect_atoms(&mut atom_set);
    let atoms: Vec<String> = atom_set.into_iter().collect();
    if atoms.len() > 12 {
        return true;
    }
    let combinations = 1usize << atoms.len();
    let mut vals = BTreeMap::new();
    for mask in 0..combinations {
        for (bit, name) in atoms.iter().enumerate() {
            vals.insert(name.clone(), ((mask >> bit) & 1) != 0);
        }
        let rustc_active = expr.eval(false, false, &vals);
        let verus_active = expr.eval(true, false, &vals);
        if rustc_active && !verus_active {
            return true;
        }
    }
    false
}

fn find_ident_span(stream: TokenStream, target: &str) -> Option<Span> {
    for tt in stream {
        match tt {
            TokenTree::Ident(id) if ident_base_name(&id) == target => return Some(id.span()),
            TokenTree::Group(g) => {
                if let Some(sp) = find_ident_span(g.stream(), target) {
                    return Some(sp);
                }
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
    None
}

fn cfg_tokens_can_bypass_verus(stream: TokenStream) -> Option<Span> {
    let ghost_span = find_ident_span(stream.clone(), "verus_keep_ghost")?;
    match parse_cfg_tokens(stream) {
        Ok(expr) => {
            if cfg_expr_can_bypass_verus(&expr) {
                Some(ghost_span)
            } else {
                None
            }
        }
        // Fail closed: unparseable cfg predicate referencing `verus_keep_ghost`.
        Err(_) => Some(ghost_span),
    }
}

fn nested_to_meta(nested: &syn::meta::ParseNestedMeta<'_>) -> syn::Result<Meta> {
    if nested.input.peek(syn::token::Paren) {
        let content;
        let delim_token = syn::parenthesized!(content in nested.input);
        let tokens: TokenStream = content.parse()?;
        Ok(Meta::List(syn::MetaList {
            path: nested.path.clone(),
            delimiter: syn::MacroDelimiter::Paren(delim_token),
            tokens,
        }))
    } else if nested.input.peek(syn::Token![=]) {
        let eq_token: syn::Token![=] = nested.input.parse()?;
        let value: Expr = nested.input.parse()?;
        Ok(Meta::NameValue(syn::MetaNameValue {
            path: nested.path.clone(),
            eq_token,
            value,
        }))
    } else {
        Ok(Meta::Path(nested.path.clone()))
    }
}

fn has_cfg_test(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if !attr.path().is_ident("cfg") {
            continue;
        }
        if let Meta::List(list) = &attr.meta {
            if let Ok(expr) = parse_cfg_tokens(list.tokens.clone()) {
                if cfg_expr_requires_test(&expr) {
                    return true;
                }
            }
        }
    }
    false
}

fn raw_attr_strings_have_cfg_test(attrs: &[String]) -> bool {
    for attr_str in attrs {
        if let Ok(parsed) = syn::parse_str::<syn::File>(&format!("{attr_str} fn _x() {{}}")) {
            if let Some(Item::Fn(f)) = parsed.items.first() {
                if has_cfg_test(&f.attrs) {
                    return true;
                }
            }
        }
    }
    false
}

fn is_exact_cfg_verus_keep_ghost(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if !attr.path().is_ident("cfg") {
            continue;
        }
        if let Meta::List(list) = &attr.meta {
            if let Ok(Meta::Path(p)) = syn::parse2::<Meta>(list.tokens.clone()) {
                if p.is_ident("verus_keep_ghost") {
                    return true;
                }
            }
        }
    }
    false
}

fn is_exact_cfg_not_verus_keep_ghost(attr: &Attribute) -> bool {
    if !attr.path().is_ident("cfg") {
        return false;
    }
    let Meta::List(list) = &attr.meta else {
        return false;
    };
    let Ok(Meta::List(not_list)) = syn::parse2::<Meta>(list.tokens.clone()) else {
        return false;
    };
    if !not_list.path.is_ident("not") {
        return false;
    }
    matches!(
        syn::parse2::<Meta>(not_list.tokens),
        Ok(Meta::Path(p)) if p.is_ident("verus_keep_ghost")
    )
}

fn is_allowed_elf_core_path_mod(item: &Item) -> bool {
    let Item::Mod(item_mod) = item else {
        return false;
    };
    if item_mod.content.is_some() || !matches!(item_mod.vis, Visibility::Public(_)) {
        return false;
    }
    let expected_file = format!("../../noble-pcc-elf-core/src/{}.rs", item_mod.ident);
    let expected_dir = format!("../../noble-pcc-elf-core/src/{}/mod.rs", item_mod.ident);
    let mut saw_cfg_ghost = false;
    let mut saw_exact_path = false;
    for attr in &item_mod.attrs {
        if attr.path().is_ident("doc") {
            continue;
        }
        if attr.path().is_ident("cfg") {
            if let Meta::List(list) = &attr.meta {
                if let Ok(Meta::Path(p)) = syn::parse2::<Meta>(list.tokens.clone()) {
                    if p.is_ident("verus_keep_ghost") {
                        saw_cfg_ghost = true;
                        continue;
                    }
                }
            }
            return false;
        }
        if attr.path().is_ident("path") {
            if let Meta::NameValue(nv) = &attr.meta {
                if let Expr::Lit(expr_lit) = &nv.value {
                    if let Lit::Str(lit_str) = &expr_lit.lit {
                        let val = lit_str.value();
                        if val == expected_file || val == expected_dir {
                            saw_exact_path = true;
                            continue;
                        }
                    }
                }
            }
            return false;
        }
        return false;
    }
    saw_cfg_ghost && saw_exact_path
}

/// Strictly closed allowlist for unconditional child `#[path = "..."] pub mod <child>;`
/// inside `crates/noble-pcc-elf-core/src/` (no `#[cfg]` permitted — Verus and `rustc`
/// unconditionally resolve the exact same audited file).
fn is_allowed_elf_child_path_mod(file: &str, item: &Item) -> bool {
    let Item::Mod(item_mod) = item else {
        return false;
    };
    if item_mod.content.is_some() || !matches!(item_mod.vis, Visibility::Public(_)) {
        return false;
    }
    let allowed: &[(&str, &str, &str)] = &[
        (
            "crates/noble-pcc-elf-core/src/elf64_loader.rs",
            "elf64_loader/riscv64.rs",
            "riscv64",
        ),
        (
            "crates/noble-pcc-elf-core/src/npkg_header_core.rs",
            "npkg_header_core/v3.rs",
            "v3",
        ),
        (
            "crates/noble-pcc-elf-core/src/lean_kernel_ind_core.rs",
            "lean_kernel_driver_core.rs",
            "driver",
        ),
    ];
    let mod_name = item_mod.ident.to_string();
    let Some(&(_, expected_path, _)) = allowed
        .iter()
        .find(|&&(f, _, m)| f == file && m == mod_name)
    else {
        return false;
    };
    let mut saw_exact_path = false;
    for attr in &item_mod.attrs {
        if attr.path().is_ident("doc") {
            continue;
        }
        if attr.path().is_ident("path") {
            if let Meta::NameValue(nv) = &attr.meta {
                if let Expr::Lit(expr_lit) = &nv.value {
                    if let Lit::Str(lit_str) = &expr_lit.lit {
                        if lit_str.value() == expected_path {
                            saw_exact_path = true;
                            continue;
                        }
                    }
                }
            }
            return false;
        }
        return false;
    }
    saw_exact_path
}

fn attr_tokens_contain_path_redirection(attr_stream: TokenStream) -> Option<Span> {
    let tts: Vec<TokenTree> = attr_stream.into_iter().collect();
    if tts.is_empty() || is_ident_named(&tts[0], "doc") {
        return None;
    }
    if let TokenTree::Ident(id) = &tts[0] {
        let name = ident_base_name(id);
        if name == "path" {
            return Some(id.span());
        }
        if name == "cfg_attr" {
            if let Some(TokenTree::Group(g)) = tts.get(1) {
                if g.delimiter() == Delimiter::Parenthesis {
                    let segments = split_top_level_commas(g.stream());
                    for attr_seg in segments.into_iter().skip(1) {
                        let mut ts = TokenStream::new();
                        ts.extend(attr_seg);
                        if let Some(sp) = attr_tokens_contain_path_redirection(ts) {
                            return Some(sp);
                        }
                    }
                }
            }
        }
    }
    None
}

fn is_allowed_cfg_attr_payload(is_crate_root_inner: bool, seg: &[TokenTree]) -> bool {
    let Some(first) = seg.first() else {
        return false;
    };
    if seg.len() == 1 && is_ident_named(first, "verus_verify") {
        return true;
    }
    if seg.len() == 2
        && is_ident_named(first, "verus_spec")
        && is_group_delim(&seg[1], Delimiter::Parenthesis)
    {
        return true;
    }
    if is_crate_root_inner && seg.len() == 2 && is_ident_named(first, "feature") {
        if let TokenTree::Group(g) = &seg[1] {
            if g.delimiter() == Delimiter::Parenthesis {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                if inner.len() == 1 && is_ident_named(&inner[0], "proc_macro_hygiene") {
                    return true;
                }
            }
        }
    }
    false
}

/// Strictly allowlist `#[cfg_attr(...)]` inside verified TCB crates:
/// ONLY `verus_spec(...)` and `verus_verify` under exact `verus_keep_ghost`, plus
/// `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]` on crate roots.
/// Rejects `cfg`, `cfg_attr`, `path`, `allow`, `expect`, and any other payload or predicate.
fn validate_cfg_attr_args(
    is_crate_root_inner: bool,
    args_stream: TokenStream,
    fallback_span: Span,
) -> Result<(), (Span, String)> {
    let segs = split_top_level_commas(args_stream);
    if segs.len() < 2 {
        return Err((
            fallback_span,
            "forbidden malformed `#[cfg_attr(...)]` without predicate and payload".to_string(),
        ));
    }
    let pred_seg = &segs[0];
    let pred_span = pred_seg
        .first()
        .map_or(fallback_span, TokenTree::span);
    if !(pred_seg.len() == 1 && is_ident_named(&pred_seg[0], "verus_keep_ghost")) {
        return Err((
            pred_span,
            "forbidden `#[cfg_attr(...)]` predicate outside `#[cfg(test)]`: only exact `verus_keep_ghost` is allowlisted".to_string(),
        ));
    }
    for payload in &segs[1..] {
        if !is_allowed_cfg_attr_payload(is_crate_root_inner, payload) {
            let pay_span = payload.first().map_or(fallback_span, TokenTree::span);
            let head = payload
                .first()
                .map_or_else(|| "<empty>".to_string(), ToString::to_string);
            return Err((
                pay_span,
                format!(
                    "forbidden `#[cfg_attr(verus_keep_ghost, {head}...)]` payload: only `verus_spec(...)` and `verus_verify` (plus `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]` on crate roots) are allowlisted"
                ),
            ));
        }
    }
    Ok(())
}

fn scan_macro_tokens_for_cfg_and_path(
    file: &str,
    stream: TokenStream,
    cfg_findings: &mut Vec<CfgBypassFinding>,
    forbidden_findings: &mut Vec<ForbiddenTokenFinding>,
) {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let len = tts.len();
    let mut i = 0usize;
    while i < len {
        match &tts[i] {
            TokenTree::Punct(p) if p.as_char() == '#' => {
                let bracket_idx = if i + 1 < len && is_punct_char(&tts[i + 1], '!') {
                    i + 2
                } else {
                    i + 1
                };
                if bracket_idx < len {
                    if let TokenTree::Group(g) = &tts[bracket_idx] {
                        if g.delimiter() == Delimiter::Bracket {
                            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                            if !inner.is_empty() && !is_ident_named(&inner[0], "doc") {
                                if let Some(sp) = attr_tokens_contain_path_redirection(g.stream()) {
                                    let (line, column) = span_line_col(sp);
                                    forbidden_findings.push(ForbiddenTokenFinding {
                                        file: file.to_string(),
                                        line,
                                        column,
                                        kind: ForbiddenTokenKind::PathRedirection,
                                        detail: "forbidden `#[path = ...]` redirection inside macro"
                                            .to_string(),
                                    });
                                }
                                if is_ident_named(&inner[0], "cfg") {
                                    if let Some(TokenTree::Group(pred_g)) = inner.get(1) {
                                        if pred_g.delimiter() == Delimiter::Parenthesis {
                                            if let Some(sp) =
                                                cfg_tokens_can_bypass_verus(pred_g.stream())
                                            {
                                                let (line, column) = span_line_col(sp);
                                                cfg_findings.push(CfgBypassFinding {
                                                    file: file.to_string(),
                                                    line,
                                                    column,
                                                    detail: "forbidden Verus-bypassing `#[cfg(...)]` predicate inside macro outside `#[cfg(test)]`".to_string(),
                                                });
                                            }
                                        }
                                    }
                                } else if is_ident_named(&inner[0], "cfg_attr") {
                                    let attr_span = inner[0].span();
                                    match inner.get(1) {
                                        Some(TokenTree::Group(args_g))
                                            if args_g.delimiter() == Delimiter::Parenthesis =>
                                        {
                                            if let Err((sp, detail)) = validate_cfg_attr_args(
                                                false,
                                                args_g.stream(),
                                                attr_span,
                                            ) {
                                                let (line, column) = span_line_col(sp);
                                                cfg_findings.push(CfgBypassFinding {
                                                    file: file.to_string(),
                                                    line,
                                                    column,
                                                    detail,
                                                });
                                            }
                                        }
                                        _ => {
                                            let (line, column) = span_line_col(attr_span);
                                            cfg_findings.push(CfgBypassFinding {
                                                file: file.to_string(),
                                                line,
                                                column,
                                                detail: "forbidden malformed `#[cfg_attr]` inside macro".to_string(),
                                            });
                                        }
                                    }
                                }
                            }
                            i = bracket_idx + 1;
                            continue;
                        }
                    }
                }
            }
            TokenTree::Ident(id) if ident_base_name(id) == "cfg" => {
                if i + 2 < len && is_punct_char(&tts[i + 1], '!') {
                    if let TokenTree::Group(g) = &tts[i + 2] {
                        if let Some(sp) = cfg_tokens_can_bypass_verus(g.stream()) {
                            let (line, column) = span_line_col(sp);
                            cfg_findings.push(CfgBypassFinding {
                                file: file.to_string(),
                                line,
                                column,
                                detail: "forbidden Verus-bypassing `cfg!(...)` predicate inside macro outside `#[cfg(test)]`".to_string(),
                            });
                        }
                    }
                }
            }
            TokenTree::Group(g) => {
                scan_macro_tokens_for_cfg_and_path(
                    file,
                    g.stream(),
                    cfg_findings,
                    forbidden_findings,
                );
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        i += 1;
    }
}

fn is_allowed_elf_core_reexport(item: &Item) -> bool {
    let Item::Use(item_use) = item else {
        return false;
    };
    if !matches!(item_use.vis, Visibility::Public(_)) {
        return false;
    }
    if item_use.leading_colon.is_some() {
        return false;
    }
    // Check tree is strictly `noble_pcc_elf_core::{ident1, ident2, ...}`
    if !is_simple_elf_core_reexport_tree(&item_use.tree) {
        return false;
    }
    // Every non-doc attribute on this re-export must be `#[cfg(not(verus_keep_ghost))]`
    let mut saw_cfg_not_ghost = false;
    for attr in &item_use.attrs {
        if attr.path().is_ident("doc") {
            continue;
        }
        if is_exact_cfg_not_verus_keep_ghost(attr) {
            saw_cfg_not_ghost = true;
        } else {
            return false;
        }
    }
    saw_cfg_not_ghost
}

fn is_simple_elf_core_reexport_tree(tree: &UseTree) -> bool {
    let UseTree::Path(use_path) = tree else {
        return false;
    };
    if use_path.ident != "noble_pcc_elf_core" {
        return false;
    }
    match use_path.tree.as_ref() {
        UseTree::Group(group) => {
            !group.items.is_empty()
                && group
                    .items
                    .iter()
                    .all(|entry| matches!(entry, UseTree::Name(_)))
        }
        UseTree::Name(_) => true,
        UseTree::Path(_) | UseTree::Rename(_) | UseTree::Glob(_) => false,
    }
}

fn item_attrs(item: &Item) -> Option<&[Attribute]> {
    match item {
        Item::Const(i) => Some(&i.attrs),
        Item::Enum(i) => Some(&i.attrs),
        Item::ExternCrate(i) => Some(&i.attrs),
        Item::Fn(i) => Some(&i.attrs),
        Item::ForeignMod(i) => Some(&i.attrs),
        Item::Impl(i) => Some(&i.attrs),
        Item::Macro(i) => Some(&i.attrs),
        Item::Mod(i) => Some(&i.attrs),
        Item::Static(i) => Some(&i.attrs),
        Item::Struct(i) => Some(&i.attrs),
        Item::Trait(i) => Some(&i.attrs),
        Item::TraitAlias(i) => Some(&i.attrs),
        Item::Type(i) => Some(&i.attrs),
        Item::Union(i) => Some(&i.attrs),
        Item::Use(i) => Some(&i.attrs),
        Item::Verbatim(_) => None,
        _ => None,
    }
}

struct CfgBypassVisitor<'a> {
    file: &'a str,
    is_core_lib_rs: bool,
    mod_depth: usize,
    findings: Vec<CfgBypassFinding>,
    path_findings: Vec<ForbiddenTokenFinding>,
    cfg_aliases: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for CfgBypassVisitor<'_> {
    fn visit_item_use(&mut self, item: &'ast ItemUse) {
        let mut aliases = BTreeSet::new();
        let mut imports_cfg = false;
        collect_cfg_use_aliases(&item.tree, false, &mut aliases, &mut imports_cfg);
        if imports_cfg || !aliases.is_empty() {
            let (line, column) = span_line_col(item.use_token.span);
            self.findings.push(CfgBypassFinding {
                file: self.file.to_string(),
                line,
                column,
                detail: "forbidden import or alias of the `cfg!` macro".to_string(),
            });
            self.cfg_aliases.extend(aliases);
        }
        visit::visit_item_use(self, item);
    }

    fn visit_item(&mut self, item: &'ast Item) {
        if let Some(attrs) = item_attrs(item) {
            if has_cfg_test(attrs) {
                return;
            }
        }
        if self.is_core_lib_rs && self.mod_depth == 0 {
            if is_allowed_elf_core_reexport(item) || is_allowed_elf_core_path_mod(item) {
                return;
            }
        }
        if self.mod_depth == 0 && is_allowed_elf_child_path_mod(self.file, item) {
            return;
        }
        if matches!(item, Item::Mod(_)) {
            self.mod_depth += 1;
            visit::visit_item(self, item);
            self.mod_depth -= 1;
        } else {
            visit::visit_item(self, item);
        }
    }

    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        if attr.path().is_ident("doc") {
            return;
        }
        if let Some(sp) = attr_tokens_contain_path_redirection(attr.meta.to_token_stream()) {
            let (line, column) = span_line_col(sp);
            self.path_findings.push(ForbiddenTokenFinding {
                file: self.file.to_string(),
                line,
                column,
                kind: ForbiddenTokenKind::PathRedirection,
                detail: "forbidden `#[path = ...]` module redirection outside `noble-pcc-core/src/lib.rs` elf-core wiring".to_string(),
            });
        }
        if attr.path().is_ident("cfg") {
            if let Meta::List(list) = &attr.meta {
                if let Some(sp) = cfg_tokens_can_bypass_verus(list.tokens.clone()) {
                    let (line, column) = span_line_col(sp);
                    self.findings.push(CfgBypassFinding {
                        file: self.file.to_string(),
                        line,
                        column,
                        detail: "forbidden Verus-bypassing `#[cfg(...)]` predicate outside `#[cfg(test)]` item or `noble-pcc-core/src/lib.rs` `pub use noble_pcc_elf_core::{...}` re-export".to_string(),
                    });
                }
            }
        } else if attr.path().is_ident("cfg_attr") {
            let is_crate_root_inner = self.mod_depth == 0
                && matches!(attr.style, syn::AttrStyle::Inner(_))
                && (self.is_core_lib_rs
                    || self.file == "crates/noble-pcc-core/src/lib.rs"
                    || self.file == "crates/noble-pcc-elf-core/src/lib.rs");
            let attr_span = attr.pound_token.span;
            match &attr.meta {
                Meta::List(list) => {
                    if let Err((sp, detail)) = validate_cfg_attr_args(
                        is_crate_root_inner,
                        list.tokens.clone(),
                        attr_span,
                    ) {
                        let (line, column) = span_line_col(sp);
                        self.findings.push(CfgBypassFinding {
                            file: self.file.to_string(),
                            line,
                            column,
                            detail,
                        });
                    }
                }
                Meta::Path(_) | Meta::NameValue(_) => {
                    let (line, column) = span_line_col(attr_span);
                    self.findings.push(CfgBypassFinding {
                        file: self.file.to_string(),
                        line,
                        column,
                        detail: "forbidden malformed `#[cfg_attr]` attribute outside `#[cfg(test)]`"
                            .to_string(),
                    });
                }
            }
        }
        visit::visit_attribute(self, attr);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let is_cfg_macro = mac
            .path
            .segments
            .iter()
            .any(|seg| {
                let name = seg.ident.to_string();
                name == "cfg" || self.cfg_aliases.contains(&name)
            });
        if is_cfg_macro {
            if let Some(sp) = cfg_tokens_can_bypass_verus(mac.tokens.clone()) {
                let (line, column) = span_line_col(sp);
                self.findings.push(CfgBypassFinding {
                    file: self.file.to_string(),
                    line,
                    column,
                    detail: "forbidden Verus-bypassing `cfg!(...)` macro predicate outside `#[cfg(test)]`".to_string(),
                });
            }
        } else {
            scan_macro_tokens_for_cfg_and_path(
                self.file,
                mac.tokens.clone(),
                &mut self.findings,
                &mut self.path_findings,
            );
        }
        visit::visit_macro(self, mac);
    }
}

fn collect_cfg_use_aliases(
    tree: &UseTree,
    path_has_cfg: bool,
    aliases: &mut BTreeSet<String>,
    imports_cfg: &mut bool,
) {
    match tree {
        UseTree::Path(p) => {
            let seg = p.ident.to_string();
            collect_cfg_use_aliases(&p.tree, path_has_cfg || seg == "cfg", aliases, imports_cfg);
        }
        UseTree::Name(n) => {
            if path_has_cfg || n.ident == "cfg" {
                *imports_cfg = true;
            }
        }
        UseTree::Rename(r) => {
            if path_has_cfg || r.ident == "cfg" {
                *imports_cfg = true;
                aliases.insert(r.rename.to_string());
            }
        }
        UseTree::Glob(_) => {
            if path_has_cfg {
                *imports_cfg = true;
            }
        }
        UseTree::Group(group) => {
            for item in &group.items {
                collect_cfg_use_aliases(item, path_has_cfg, aliases, imports_cfg);
            }
        }
    }
}

/// Audit a single Rust source file for forbidden Verus bypass tokens and
/// non-test Verus-bypassing `#[cfg(...)]` / `#[path = "..."]` using real `syn` + `proc_macro2` parsing.
pub fn audit_single_source_hygiene(
    rel_path: &str,
    source: &str,
    is_core_lib_rs: bool,
) -> Result<SingleFileHygieneReport, String> {
    let parsed_file: File = syn::parse_file(source)
        .map_err(|e| format!("E_VERUS_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;
    let full_stream: TokenStream = syn::parse_str(source)
        .map_err(|e| format!("E_VERUS_RUST_PARSE_ERROR: failed tokenizing {rel_path}: {e}"))?;

    let mut forbidden_token_findings = Vec::new();
    scan_tokens_for_forbidden(rel_path, full_stream, &mut forbidden_token_findings);

    let mut visitor = CfgBypassVisitor {
        file: rel_path,
        is_core_lib_rs,
        mod_depth: 0,
        findings: Vec::new(),
        path_findings: Vec::new(),
        cfg_aliases: BTreeSet::new(),
    };
    visitor.visit_file(&parsed_file);
    forbidden_token_findings.extend(visitor.path_findings);

    Ok(SingleFileHygieneReport {
        file: rel_path.to_string(),
        forbidden_token_findings,
        cfg_bypass_findings: visitor.findings,
    })
}

// ============================================================================
// Pillar 3: Module-List Parity Between `noble-pcc-elf-core` and `noble-pcc-core`
// ============================================================================

struct CrateModuleGraph {
    elf_core_modules: BTreeSet<String>,
    core_local_modules: BTreeSet<String>,
    module_files: BTreeMap<String, PathBuf>,
    parity_findings: Vec<ModuleParityFinding>,
}

fn extract_path_attr_value(attrs: &[Attribute]) -> Option<String> {
    for attr in attrs {
        if !attr.path().is_ident("path") {
            continue;
        }
        if let Meta::NameValue(nv) = &attr.meta {
            if let Expr::Lit(expr_lit) = &nv.value {
                if let Lit::Str(lit_str) = &expr_lit.lit {
                    return Some(lit_str.value());
                }
            }
        }
    }
    None
}

fn extract_reexported_elf_core_modules(item_use: &ItemUse) -> Vec<String> {
    let mut out = Vec::new();
    if let UseTree::Path(use_path) = &item_use.tree {
        if use_path.ident == "noble_pcc_elf_core" {
            match use_path.tree.as_ref() {
                UseTree::Group(group) => {
                    for entry in &group.items {
                        if let UseTree::Name(name) = entry {
                            out.push(name.ident.to_string());
                        }
                    }
                }
                UseTree::Name(name) => out.push(name.ident.to_string()),
                UseTree::Path(_) | UseTree::Rename(_) | UseTree::Glob(_) => {}
            }
        }
    }
    out
}

fn check_module_parity(
    core_src_dir: &Path,
    elf_core_src_dir: &Path,
    core_lib_file: &File,
    elf_core_lib_file: &File,
    all_rs_files: &[PathBuf],
) -> CrateModuleGraph {
    let mut parity_findings = Vec::new();
    let mut elf_core_modules = BTreeSet::new();
    let mut core_local_modules = BTreeSet::new();
    let mut core_wired_elf_mods: BTreeMap<String, String> = BTreeMap::new();
    let mut core_reexported_elf_mods: BTreeSet<String> = BTreeSet::new();
    let mut module_files: BTreeMap<String, PathBuf> = BTreeMap::new();

    // 1. Collect all external `pub mod <m>;` in `crates/noble-pcc-elf-core/src/lib.rs`
    for item in &elf_core_lib_file.items {
        if let Item::Mod(item_mod) = item {
            if has_cfg_test(&item_mod.attrs) {
                continue;
            }
            if item_mod.content.is_none() && matches!(item_mod.vis, Visibility::Public(_)) {
                let name = item_mod.ident.to_string();
                let target_file = elf_core_src_dir.join(format!("{name}.rs"));
                let target_dir = elf_core_src_dir.join(&name).join("mod.rs");
                if !target_file.is_file() && !target_dir.is_file() {
                    parity_findings.push(ModuleParityFinding {
                        module: name.clone(),
                        detail: format!(
                            "E_VERUS_MODULE_PARITY: `pub mod {name};` in noble-pcc-elf-core/src/lib.rs has missing file {} (and {})",
                            target_file.display(),
                            target_dir.display()
                        ),
                    });
                }
                elf_core_modules.insert(name);
            }
        }
    }
    if elf_core_modules.is_empty() {
        parity_findings.push(ModuleParityFinding {
            module: "<elf-core>".to_string(),
            detail: "E_VERUS_MODULE_PARITY: no `pub mod` declarations found in noble-pcc-elf-core/src/lib.rs".to_string(),
        });
    }

    // 2. Collect all external `pub mod <m>;` and `pub use noble_pcc_elf_core::{...};` in `crates/noble-pcc-core/src/lib.rs`
    for item in &core_lib_file.items {
        if let Some(attrs) = item_attrs(item) {
            if has_cfg_test(attrs) {
                continue;
            }
        }
        match item {
            Item::Mod(item_mod)
                if item_mod.content.is_none()
                    && matches!(item_mod.vis, Visibility::Public(_)) =>
            {
                let name = item_mod.ident.to_string();
                if let Some(path_str) = extract_path_attr_value(&item_mod.attrs) {
                    if !is_exact_cfg_verus_keep_ghost(&item_mod.attrs) {
                        parity_findings.push(ModuleParityFinding {
                            module: name.clone(),
                            detail: format!(
                                "E_VERUS_MODULE_PARITY: `#[path = \"{path_str}\"] pub mod {name};` in noble-pcc-core/src/lib.rs is missing `#[cfg(verus_keep_ghost)]`"
                            ),
                        });
                    }
                    let resolved = normalize_rel_join(core_src_dir, &path_str);
                    if !resolved.is_file() {
                        parity_findings.push(ModuleParityFinding {
                            module: name.clone(),
                            detail: format!(
                                "E_VERUS_MODULE_PARITY: wired path `{path_str}` for module `{name}` does not exist"
                            ),
                        });
                    }
                    core_wired_elf_mods.insert(name.clone(), path_str);
                    module_files.insert(name, resolved);
                } else {
                    let local_file = core_src_dir.join(format!("{name}.rs"));
                    if !local_file.is_file() {
                        parity_findings.push(ModuleParityFinding {
                            module: name.clone(),
                            detail: format!(
                                "E_VERUS_MODULE_PARITY: local `pub mod {name};` in noble-pcc-core/src/lib.rs has missing file {}",
                                local_file.display()
                            ),
                        });
                    }
                    core_local_modules.insert(name.clone());
                    module_files.insert(name, local_file);
                }
            }
            Item::Use(item_use) if is_allowed_elf_core_reexport(item) => {
                for m in extract_reexported_elf_core_modules(item_use) {
                    core_reexported_elf_mods.insert(m);
                }
            }
            _ => {}
        }
    }

    // 3. Enforce exact parity: every elf-core module must be wired in noble-pcc-core under
    //    `#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/<m>.rs"] pub mod <m>;`
    //    (or `<m>/mod.rs` for directory modules) AND re-exported under
    //    `#[cfg(not(verus_keep_ghost))] pub use noble_pcc_elf_core::{...};`.
    for m in &elf_core_modules {
        let is_dir_mod = elf_core_src_dir.join(m).join("mod.rs").is_file()
            && !elf_core_src_dir.join(format!("{m}.rs")).is_file();
        let expected_path = if is_dir_mod {
            format!("../../noble-pcc-elf-core/src/{m}/mod.rs")
        } else {
            format!("../../noble-pcc-elf-core/src/{m}.rs")
        };
        match core_wired_elf_mods.get(m) {
            Some(actual) if actual == &expected_path => {}
            Some(actual) => {
                parity_findings.push(ModuleParityFinding {
                    module: m.clone(),
                    detail: format!(
                        "E_VERUS_MODULE_PARITY: module `{m}` wired with path `{actual}`, expected `{expected_path}`"
                    ),
                });
            }
            None => {
                parity_findings.push(ModuleParityFinding {
                    module: m.clone(),
                    detail: format!(
                        "E_VERUS_MODULE_PARITY: noble-pcc-elf-core module `{m}` missing `#[cfg(verus_keep_ghost)] #[path = \"{expected_path}\"] pub mod {m};` in noble-pcc-core/src/lib.rs"
                    ),
                });
            }
        }
        if !core_reexported_elf_mods.contains(m) {
            parity_findings.push(ModuleParityFinding {
                module: m.clone(),
                detail: format!(
                    "E_VERUS_MODULE_PARITY: noble-pcc-elf-core module `{m}` missing from `#[cfg(not(verus_keep_ghost))] pub use noble_pcc_elf_core::{{...}};` in noble-pcc-core/src/lib.rs"
                ),
            });
        }
    }

    // 4. Reject stale wired modules in noble-pcc-core not present in noble-pcc-elf-core
    for m in core_wired_elf_mods.keys() {
        if !elf_core_modules.contains(m) {
            parity_findings.push(ModuleParityFinding {
                module: m.clone(),
                detail: format!(
                    "E_VERUS_MODULE_PARITY: noble-pcc-core/src/lib.rs wires `{m}` which is not declared `pub mod {m};` in noble-pcc-elf-core/src/lib.rs"
                ),
            });
        }
    }

    // 4b. Recursively discover nested external `pub mod <child>;` submodules (e.g.
    //     `tcb_parsers::*`, `lean_kernel_ind_core::driver`, `elf64_loader::riscv64`,
    //     `npkg_header_core::v3`) so they are audited, inventoried, and checked against orphans.
    let mut sub_queue: Vec<(String, PathBuf)> = module_files
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut visited = 0usize;
    while visited < sub_queue.len() && visited < 256 {
        let (parent_mod, parent_path) = sub_queue[visited].clone();
        visited += 1;
        let Ok(raw) = fs::read_to_string(&parent_path) else {
            continue;
        };
        let Ok(parsed) = syn::parse_file(&raw) else {
            continue;
        };
        let parent_dir = parent_path.parent().unwrap_or(elf_core_src_dir);
        let is_mod_rs = parent_path.file_name().and_then(|s| s.to_str()) == Some("mod.rs");
        let parent_stem = parent_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        for item in &parsed.items {
            if let Item::Mod(item_mod) = item {
                if has_cfg_test(&item_mod.attrs) {
                    continue;
                }
                if item_mod.content.is_none() && matches!(item_mod.vis, Visibility::Public(_)) {
                    let child_name = item_mod.ident.to_string();
                    let full_key = format!("{parent_mod}::{child_name}");
                    let resolved = if let Some(path_str) = extract_path_attr_value(&item_mod.attrs)
                    {
                        normalize_rel_join(parent_dir, &path_str)
                    } else {
                        let cand_file = if is_mod_rs {
                            parent_dir.join(format!("{child_name}.rs"))
                        } else {
                            parent_dir.join(parent_stem).join(format!("{child_name}.rs"))
                        };
                        let cand_dir = if is_mod_rs {
                            parent_dir.join(&child_name).join("mod.rs")
                        } else {
                            parent_dir
                                .join(parent_stem)
                                .join(&child_name)
                                .join("mod.rs")
                        };
                        if cand_file.is_file() {
                            cand_file
                        } else {
                            cand_dir
                        }
                    };
                    if !resolved.is_file() {
                        parity_findings.push(ModuleParityFinding {
                            module: full_key.clone(),
                            detail: format!(
                                "E_VERUS_MODULE_PARITY: nested `pub mod {child_name};` in {} has missing file {}",
                                parent_path.display(),
                                resolved.display()
                            ),
                        });
                    } else if !module_files.contains_key(&full_key) {
                        module_files.insert(full_key.clone(), resolved.clone());
                        sub_queue.push((full_key, resolved));
                    }
                }
            }
        }
    }

    // 5. Reject orphan `.rs` files in either src/ directory not declared in lib.rs
    let core_lib_path = core_src_dir.join("lib.rs");
    let elf_lib_path = elf_core_src_dir.join("lib.rs");
    let declared_paths: BTreeSet<PathBuf> = module_files.values().cloned().collect();
    for rs_path in all_rs_files {
        if rs_path == &core_lib_path || rs_path == &elf_lib_path {
            continue;
        }
        if !declared_paths.contains(rs_path) {
            let mod_guess = rs_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("<unknown>")
                .to_string();
            parity_findings.push(ModuleParityFinding {
                module: mod_guess,
                detail: format!(
                    "E_VERUS_MODULE_PARITY: orphan Rust source file {} is not wired as a verified module in lib.rs",
                    rs_path.display()
                ),
            });
        }
    }

    CrateModuleGraph {
        elf_core_modules,
        core_local_modules,
        module_files,
        parity_findings,
    }
}

fn normalize_rel_join(base: &Path, rel: &str) -> PathBuf {
    let mut out = base.to_path_buf();
    for comp in Path::new(rel).components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            std::path::Component::Normal(seg) => out.push(seg),
            std::path::Component::RootDir => out = PathBuf::from("/"),
            std::path::Component::Prefix(p) => out.push(p.as_os_str()),
        }
    }
    out
}

// ============================================================================
// Pillar 4: AST + `verus! { ... }` Inventory Extraction & BLAKE3 Fingerprinting
// ============================================================================

fn extract_verus_spec_payloads(attrs: &[Attribute]) -> Vec<String> {
    let mut payloads = Vec::new();
    for attr in attrs {
        if attr.path().is_ident("verus_spec") {
            if let Meta::List(list) = &attr.meta {
                payloads.push(list.tokens.to_string());
            }
        } else if attr.path().is_ident("cfg_attr") {
            if let Meta::List(list) = &attr.meta {
                let segments = split_top_level_commas(list.tokens.clone());
                for seg in segments.into_iter().skip(1) {
                    if seg.len() >= 2 && is_ident_named(&seg[0], "verus_spec") {
                        if let TokenTree::Group(g) = &seg[1] {
                            if g.delimiter() == Delimiter::Parenthesis {
                                payloads.push(g.stream().to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    payloads
}

fn non_doc_attr_strings(attrs: &[Attribute]) -> Vec<String> {
    let mut out = Vec::new();
    for attr in attrs {
        if attr.path().is_ident("doc") {
            continue;
        }
        out.push(attr.to_token_stream().to_string());
    }
    out
}

fn compute_fn_blake3(
    qualified_name: &str,
    attributes: &[String],
    signature_tokens: &str,
    inline_clauses: &BTreeMap<String, Vec<String>>,
) -> Result<String, String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-verus-ast-fn/v1\0");
    hash_length_prefixed_str(&mut hasher, qualified_name);

    let attr_count = u64::try_from(attributes.len()).unwrap_or(u64::MAX);
    hasher.update(&attr_count.to_le_bytes());
    for attr in attributes {
        let canon = canonicalize_str_tokens(attr)?;
        hash_canon_tokens(&mut hasher, &canon);
    }

    let sig_canon = canonicalize_str_tokens(signature_tokens)?;
    hash_canon_tokens(&mut hasher, &sig_canon);

    for clause_kw in CLAUSE_KEYWORDS {
        hash_length_prefixed_str(&mut hasher, clause_kw);
        let vals = inline_clauses.get(*clause_kw);
        let count = vals.map_or(0usize, Vec::len);
        let count_u64 = u64::try_from(count).unwrap_or(u64::MAX);
        hasher.update(&count_u64.to_le_bytes());
        if let Some(entries) = vals {
            for entry in entries {
                let canon = canonicalize_str_tokens(entry)?;
                hash_canon_tokens(&mut hasher, &canon);
            }
        }
    }
    Ok(hasher.finalize().to_hex().to_string())
}

fn compute_spec_fn_blake3(
    qualified_name: &str,
    attributes: &[String],
    definition_tokens: &str,
) -> Result<String, String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-verus-ast-spec-fn/v1\0");
    hash_length_prefixed_str(&mut hasher, qualified_name);

    let attr_count = u64::try_from(attributes.len()).unwrap_or(u64::MAX);
    hasher.update(&attr_count.to_le_bytes());
    for attr in attributes {
        let canon = canonicalize_str_tokens(attr)?;
        hash_canon_tokens(&mut hasher, &canon);
    }

    let def_canon = canonicalize_str_tokens(definition_tokens)?;
    hash_canon_tokens(&mut hasher, &def_canon);
    Ok(hasher.finalize().to_hex().to_string())
}

fn compute_pub_const_blake3(
    qualified_name: &str,
    attributes: &[String],
    declaration_tokens: &str,
) -> Result<String, String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-verus-ast-pub-const/v1\0");
    hash_length_prefixed_str(&mut hasher, qualified_name);

    let attr_count = u64::try_from(attributes.len()).unwrap_or(u64::MAX);
    hasher.update(&attr_count.to_le_bytes());
    for attr in attributes {
        let canon = canonicalize_str_tokens(attr)?;
        hash_canon_tokens(&mut hasher, &canon);
    }

    let decl_canon = canonicalize_str_tokens(declaration_tokens)?;
    hash_canon_tokens(&mut hasher, &decl_canon);
    Ok(hasher.finalize().to_hex().to_string())
}

fn tokens_to_string(slice: &[TokenTree]) -> String {
    let mut ts = TokenStream::new();
    ts.extend(slice.iter().cloned());
    ts.to_string()
}

fn is_verus_item_starter(tokens: &[TokenTree], idx: usize) -> bool {
    if idx >= tokens.len() {
        return true;
    }
    match &tokens[idx] {
        TokenTree::Punct(p) if p.as_char() == '#' => true,
        TokenTree::Ident(id) => {
            let name = ident_base_name(id);
            if matches!(
                name.as_str(),
                "pub"
                    | "open"
                    | "closed"
                    | "uninterp"
                    | "broadcast"
                    | "spec"
                    | "proof"
                    | "exec"
                    | "fn"
                    | "const"
                    | "struct"
                    | "enum"
                    | "trait"
                    | "impl"
                    | "type"
                    | "use"
                    | "mod"
                    | "static"
                    | "axiom"
                    | "unsafe"
                    | "extern"
                    | "async"
                    | "macro_rules"
                    | "global"
            ) {
                return true;
            }
            // Macro invocation at item level: `foo!(...)` or `foo::bar!(...)`
            idx + 1 < tokens.len() && is_punct_char(&tokens[idx + 1], '!')
        }
        _ => false,
    }
}

fn is_verus_clause_keyword(tt: &TokenTree) -> Option<&'static str> {
    let TokenTree::Ident(id) = tt else {
        return None;
    };
    let name = ident_base_name(id);
    CLAUSE_KEYWORDS.iter().copied().find(|&kw| name == kw)
}

fn is_extra_verus_header_keyword(tt: &TokenTree) -> bool {
    let TokenTree::Ident(id) = tt else {
        return false;
    };
    let name = ident_base_name(id);
    EXTRA_VERUS_HEADER_KEYWORDS.iter().any(|&kw| name == kw)
}

fn is_attr_doc(bracket_group: &Group) -> bool {
    let mut iter = bracket_group.stream().into_iter();
    matches!(iter.next(), Some(TokenTree::Ident(id)) if ident_base_name(&id) == "doc")
}

/// Extract all `spec fn`, `proof fn`, `pub fn`, `fn`, `pub const`, nested `mod`, and `impl`
/// items from a `verus! { ... }` or `verus_! { ... }` macro body using real `proc_macro2::TokenTree` parsing.
fn parse_verus_block_items(
    module_name: &str,
    rel_path: &str,
    stream: TokenStream,
    trait_impl_default_pub: bool,
    functions: &mut BTreeMap<String, AstFnRecord>,
    spec_fns: &mut BTreeMap<String, AstSpecFnRecord>,
    pub_consts: &mut BTreeMap<String, AstPubConstRecord>,
) -> Result<(), String> {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let len = tokens.len();
    let mut i = 0usize;

    while i < len {
        // Skip inner attributes `#![...]`
        if is_punct_char(&tokens[i], '#')
            && i + 1 < len
            && is_punct_char(&tokens[i + 1], '!')
            && i + 2 < len
            && is_group_delim(&tokens[i + 2], Delimiter::Bracket)
        {
            i += 3;
            continue;
        }

        // Collect outer attributes `#[...]` (excluding doc comments `#[doc = ...]`)
        let mut raw_attr_strings: Vec<String> = Vec::new();
        let mut attr_parsed_verus_spec: Vec<String> = Vec::new();
        while i + 1 < len && is_punct_char(&tokens[i], '#') {
            if let TokenTree::Group(g) = &tokens[i + 1] {
                if g.delimiter() == Delimiter::Bracket {
                    if !is_attr_doc(g) {
                        let attr_str = tokens_to_string(&tokens[i..=i + 1]);
                        if let Ok(parsed_attrs) =
                            syn::parse_str::<syn::File>(&format!("{attr_str} fn _x() {{}}"))
                        {
                            if let Some(Item::Fn(f)) = parsed_attrs.items.first() {
                                attr_parsed_verus_spec
                                    .extend(extract_verus_spec_payloads(&f.attrs));
                            }
                        }
                        raw_attr_strings.push(attr_str);
                    }
                    i += 2;
                    continue;
                }
            }
            break;
        }

        if i >= len {
            break;
        }

        let item_is_cfg_test = raw_attr_strings_have_cfg_test(&raw_attr_strings);
        let item_start = i;

        // Parse optional visibility: `pub` or `pub(...)`
        let mut is_pub = false;
        if is_ident_named(&tokens[i], "pub") {
            is_pub = true;
            i += 1;
            if i < len && is_group_delim(&tokens[i], Delimiter::Parenthesis) {
                i += 1;
            }
        }

        // Parse Verus / Rust modifiers preceding item keyword
        let mut is_spec = false;
        let mut is_proof = false;
        let mut saw_const_modifier = false;
        while i < len {
            let TokenTree::Ident(id) = &tokens[i] else {
                break;
            };
            let kw = ident_base_name(id);
            match kw.as_str() {
                "open" | "closed" | "uninterp" | "broadcast" | "exec" | "unsafe" | "async"
                | "default" => {
                    i += 1;
                }
                "spec" => {
                    is_spec = true;
                    i += 1;
                }
                "proof" => {
                    is_proof = true;
                    i += 1;
                }
                "const" => {
                    // Distinguish `pub const FOO: T = ...;` from `pub const fn foo(...)`
                    if i + 1 < len && is_ident_named(&tokens[i + 1], "fn") {
                        saw_const_modifier = true;
                        i += 1;
                    } else {
                        break;
                    }
                }
                "extern" => {
                    i += 1;
                    if i < len && matches!(&tokens[i], TokenTree::Literal(_)) {
                        i += 1;
                    }
                }
                _ => break,
            }
        }

        let _ = saw_const_modifier;
        if i >= len {
            break;
        }

        // Dispatch on item keyword
        if is_ident_named(&tokens[i], "fn") {
            let fn_kw_idx = i;
            let Some(TokenTree::Ident(name_id)) = tokens.get(fn_kw_idx + 1) else {
                return Err(format!(
                    "E_VERUS_AST_PARSE: expected identifier after `fn` inside verus! in {rel_path}"
                ));
            };
            let fn_name = name_id.to_string();
            let mut scan = fn_kw_idx + 2;

            // Skip optional generics `<...>` before parameter `(...)`
            if scan < len && is_punct_char(&tokens[scan], '<') {
                scan = skip_balanced_angles(&tokens, scan)?;
            }

            if scan >= len || !is_group_delim(&tokens[scan], Delimiter::Parenthesis) {
                return Err(format!(
                    "E_VERUS_AST_PARSE: expected parameter list `(...)` for fn `{fn_name}` in {rel_path}"
                ));
            }
            let after_params = scan + 1;

            // Scan header tail + Verus clauses up to body `{ ... }` or `;`
            let mut cursor = after_params;
            let mut body_or_semi_idx: Option<usize> = None;
            let mut first_clause_idx: Option<usize> = None;
            let mut in_clauses = false;

            while cursor < len {
                if is_punct_char(&tokens[cursor], ';') {
                    body_or_semi_idx = Some(cursor);
                    break;
                }
                if is_verus_clause_keyword(&tokens[cursor]).is_some()
                    || is_extra_verus_header_keyword(&tokens[cursor])
                {
                    if first_clause_idx.is_none() {
                        first_clause_idx = Some(cursor);
                    }
                    in_clauses = true;
                    cursor += 1;
                    continue;
                }
                if is_group_delim(&tokens[cursor], Delimiter::Brace)
                    && (!in_clauses || is_verus_item_starter(&tokens, cursor + 1))
                {
                    body_or_semi_idx = Some(cursor);
                    break;
                }
                cursor += 1;
            }

            let Some(end_idx) = body_or_semi_idx else {
                return Err(format!(
                    "E_VERUS_AST_PARSE: unterminated fn `{fn_name}` inside verus! in {rel_path}"
                ));
            };

            if !item_is_cfg_test {
                let qualified = format!("lib::{module_name}::{fn_name}");
                if is_spec {
                    let definition_tokens = tokens_to_string(&tokens[item_start..=end_idx]);
                    let token_blake3 =
                        compute_spec_fn_blake3(&qualified, &raw_attr_strings, &definition_tokens)?;
                    if spec_fns.contains_key(&qualified) {
                        return Err(format!(
                            "E_VERUS_AST_DUPLICATE: duplicate spec fn `{qualified}` in {rel_path}"
                        ));
                    }
                    spec_fns.insert(
                        qualified.clone(),
                        AstSpecFnRecord {
                            qualified_name: qualified,
                            source: rel_path.to_string(),
                            attributes: raw_attr_strings,
                            definition_tokens,
                            token_blake3,
                        },
                    );
                } else {
                    let sig_end = first_clause_idx.unwrap_or(end_idx);
                    let signature_tokens = tokens_to_string(&tokens[item_start..sig_end]);
                    let inline_clauses = extract_inline_clauses(&tokens[sig_end..end_idx]);
                    let eff_pub = is_pub || trait_impl_default_pub;
                    let kind = match (eff_pub, is_proof) {
                        (true, true) => AstFnKind::PubProofFn,
                        (false, true) => AstFnKind::PrivateProofFn,
                        (true, false) => AstFnKind::PubExecFn,
                        (false, false) => AstFnKind::PrivateExecFn,
                    };
                    let is_public_exec = matches!(kind, AstFnKind::PubExecFn);
                    let token_blake3 = compute_fn_blake3(
                        &qualified,
                        &raw_attr_strings,
                        &signature_tokens,
                        &inline_clauses,
                    )?;
                    if functions.contains_key(&qualified) {
                        return Err(format!(
                            "E_VERUS_AST_DUPLICATE: duplicate fn `{qualified}` in {rel_path}"
                        ));
                    }
                    functions.insert(
                        qualified.clone(),
                        AstFnRecord {
                            qualified_name: qualified,
                            source: rel_path.to_string(),
                            kind,
                            is_public_exec,
                            attributes: raw_attr_strings,
                            verus_spec_payloads: attr_parsed_verus_spec,
                            signature_tokens,
                            inline_clauses,
                            token_blake3,
                        },
                    );
                }
            }
            i = end_idx + 1;
        } else if is_ident_named(&tokens[i], "const") {
            let Some(TokenTree::Ident(name_id)) = tokens.get(i + 1) else {
                return Err(format!(
                    "E_VERUS_AST_PARSE: expected identifier after `const` inside verus! in {rel_path}"
                ));
            };
            let const_name = name_id.to_string();
            let mut cursor = i + 2;
            while cursor < len && !is_punct_char(&tokens[cursor], ';') {
                cursor += 1;
            }
            if cursor >= len {
                return Err(format!(
                    "E_VERUS_AST_PARSE: unterminated const `{const_name}` inside verus! in {rel_path}"
                ));
            }
            if !item_is_cfg_test && (is_pub || trait_impl_default_pub) {
                let qualified = format!("lib::{module_name}::{const_name}");
                let declaration_tokens = tokens_to_string(&tokens[item_start..=cursor]);
                let token_blake3 =
                    compute_pub_const_blake3(&qualified, &raw_attr_strings, &declaration_tokens)?;
                if pub_consts.contains_key(&qualified) {
                    return Err(format!(
                        "E_VERUS_AST_DUPLICATE: duplicate pub const `{qualified}` in {rel_path}"
                    ));
                }
                pub_consts.insert(
                    qualified.clone(),
                    AstPubConstRecord {
                        qualified_name: qualified,
                        source: rel_path.to_string(),
                        attributes: raw_attr_strings,
                        declaration_tokens,
                        token_blake3,
                    },
                );
            }
            i = cursor + 1;
        } else if is_ident_named(&tokens[i], "mod") {
            let Some(TokenTree::Ident(mod_id)) = tokens.get(i + 1) else {
                i = skip_other_verus_item(&tokens, i);
                continue;
            };
            let sub_name = mod_id.to_string();
            if let Some(TokenTree::Group(g)) = tokens.get(i + 2) {
                if g.delimiter() == Delimiter::Brace {
                    if !item_is_cfg_test {
                        let sub_mod_path = format!("{module_name}::{sub_name}");
                        parse_verus_block_items(
                            &sub_mod_path,
                            rel_path,
                            g.stream(),
                            false,
                            functions,
                            spec_fns,
                            pub_consts,
                        )?;
                    }
                    i += 3;
                    continue;
                }
            }
            i = skip_other_verus_item(&tokens, i);
        } else if is_ident_named(&tokens[i], "impl") {
            // Scan to the `{ ... }` body of the `impl` block inside `verus!` / `verus_!`
            let mut cursor = i + 1;
            let mut brace_idx: Option<usize> = None;
            while cursor < len {
                if is_group_delim(&tokens[cursor], Delimiter::Brace) {
                    brace_idx = Some(cursor);
                    break;
                }
                if is_punct_char(&tokens[cursor], ';') {
                    break;
                }
                cursor += 1;
            }
            if let Some(b_idx) = brace_idx {
                if !item_is_cfg_test {
                    let header_slice = &tokens[i + 1..b_idx];
                    let (type_name, is_trait_impl) = extract_verus_impl_target_type(header_slice);
                    if let TokenTree::Group(g) = &tokens[b_idx] {
                        let impl_mod_path = format!("{module_name}::{type_name}");
                        parse_verus_block_items(
                            &impl_mod_path,
                            rel_path,
                            g.stream(),
                            is_trait_impl,
                            functions,
                            spec_fns,
                            pub_consts,
                        )?;
                    }
                }
                i = b_idx + 1;
            } else {
                i = skip_other_verus_item(&tokens, i);
            }
        } else {
            // Skip any other non-fn / non-const Verus item (`use`, `broadcast use`, `broadcast group`,
            // `struct`, `enum`, `trait`, `type`, `static`, `global`, macro invocation).
            i = skip_other_verus_item(&tokens, i);
        }
    }

    Ok(())
}

fn extract_verus_impl_target_type(header: &[TokenTree]) -> (String, bool) {
    // Drop `where ...` suffix
    let end = header
        .iter()
        .position(|tt| is_ident_named(tt, "where"))
        .unwrap_or(header.len());
    let head = &header[..end];
    // Find top-level `for` indicating a trait impl (`impl Trait for Type`)
    let for_pos = head.iter().position(|tt| is_ident_named(tt, "for"));
    let (target_slice, is_trait_impl) = match for_pos {
        Some(pos) => (&head[pos + 1..], true),
        None => (head, false),
    };
    // Skip any leading `<...>` generic params when inherent `impl<T> Type<T>`
    let mut idx = 0usize;
    if !is_trait_impl && idx < target_slice.len() && is_punct_char(&target_slice[idx], '<') {
        if let Ok(after_angles) = skip_balanced_angles(target_slice, idx) {
            idx = after_angles;
        }
    }
    // Extract the path's final identifier before any trailing `<...>`
    let mut last_ident: Option<String> = None;
    let mut angle_depth = 0usize;
    for tt in &target_slice[idx..] {
        if is_punct_char(tt, '<') {
            angle_depth += 1;
        } else if is_punct_char(tt, '>') {
            angle_depth = angle_depth.saturating_sub(1);
        } else if angle_depth == 0 {
            if let TokenTree::Ident(id) = tt {
                last_ident = Some(id.to_string());
            }
        }
    }
    (
        last_ident.unwrap_or_else(|| tokens_to_string(target_slice)),
        is_trait_impl,
    )
}

fn skip_balanced_angles(tokens: &[TokenTree], start: usize) -> Result<usize, String> {
    let mut depth = 0usize;
    let mut i = start;
    while i < tokens.len() {
        if is_punct_char(&tokens[i], '<') {
            depth += 1;
        } else if is_punct_char(&tokens[i], '>') {
            // Skip `->`
            if i > start && is_punct_char(&tokens[i - 1], '-') {
                i += 1;
                continue;
            }
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Ok(i + 1);
            }
        }
        i += 1;
    }
    Err("E_VERUS_AST_PARSE: unbalanced `<...>` generics inside verus! block".to_string())
}

fn extract_inline_clauses(clause_tokens: &[TokenTree]) -> BTreeMap<String, Vec<String>> {
    let mut clauses: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut cur_kw: Option<&'static str> = None;
    let mut cur_buf: Vec<TokenTree> = Vec::new();

    let flush = |kw: &mut Option<&'static str>,
                 buf: &mut Vec<TokenTree>,
                 map: &mut BTreeMap<String, Vec<String>>| {
        if let Some(k) = kw.take() {
            let rendered = tokens_to_string(buf);
            if !rendered.is_empty() {
                map.entry(k.to_string()).or_default().push(rendered);
            }
        }
        buf.clear();
    };

    for tt in clause_tokens {
        if let Some(kw) = is_verus_clause_keyword(tt) {
            flush(&mut cur_kw, &mut cur_buf, &mut clauses);
            cur_kw = Some(kw);
        } else if is_extra_verus_header_keyword(tt) {
            flush(&mut cur_kw, &mut cur_buf, &mut clauses);
        } else if cur_kw.is_some() {
            cur_buf.push(tt.clone());
        }
    }
    flush(&mut cur_kw, &mut cur_buf, &mut clauses);
    clauses
}

fn skip_other_verus_item(tokens: &[TokenTree], start: usize) -> usize {
    let len = tokens.len();
    let mut i = start;
    while i < len {
        if is_punct_char(&tokens[i], ';') {
            return i + 1;
        }
        if is_group_delim(&tokens[i], Delimiter::Brace) {
            // If followed by `;`, consume it too (e.g. `use foo::{a, b};`)
            if i + 1 < len && is_punct_char(&tokens[i + 1], ';') {
                return i + 2;
            }
            return i + 1;
        }
        i += 1;
    }
    len
}

fn is_verus_macro_path(path: &syn::Path) -> bool {
    path.segments
        .last()
        .is_some_and(|seg| seg.ident == "verus" || seg.ident == "verus_")
}

fn extract_impl_self_type_name(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(tp) => tp
            .path
            .segments
            .last()
            .map(|seg| seg.ident.to_string())
            .unwrap_or_else(|| tp.to_token_stream().to_string()),
        syn::Type::Reference(tr) => extract_impl_self_type_name(&tr.elem),
        syn::Type::Group(tg) => extract_impl_self_type_name(&tg.elem),
        syn::Type::Paren(tp) => extract_impl_self_type_name(&tp.elem),
        other => other.to_token_stream().to_string(),
    }
}

fn extract_items_from_slice(
    module_path: &str,
    rel_path: &str,
    items: &[Item],
    functions: &mut BTreeMap<String, AstFnRecord>,
    spec_fns: &mut BTreeMap<String, AstSpecFnRecord>,
    pub_consts: &mut BTreeMap<String, AstPubConstRecord>,
) -> Result<(), String> {
    for item in items {
        if let Some(attrs) = item_attrs(item) {
            if has_cfg_test(attrs) {
                continue;
            }
        }
        match item {
            Item::Fn(item_fn) => {
                let fn_name = item_fn.sig.ident.to_string();
                let qualified = format!("lib::{module_path}::{fn_name}");
                let attributes = non_doc_attr_strings(&item_fn.attrs);
                let verus_spec_payloads = extract_verus_spec_payloads(&item_fn.attrs);

                let mut sig_stream = TokenStream::new();
                item_fn.vis.to_tokens(&mut sig_stream);
                item_fn.sig.to_tokens(&mut sig_stream);
                let signature_tokens = sig_stream.to_string();

                let is_public_exec = matches!(
                    item_fn.vis,
                    Visibility::Public(_) | Visibility::Restricted(_)
                );
                let kind = if is_public_exec {
                    AstFnKind::PubExecFn
                } else {
                    AstFnKind::PrivateExecFn
                };
                let inline_clauses = BTreeMap::new();
                let token_blake3 = compute_fn_blake3(
                    &qualified,
                    &attributes,
                    &signature_tokens,
                    &inline_clauses,
                )?;
                if functions.contains_key(&qualified) {
                    return Err(format!(
                        "E_VERUS_AST_DUPLICATE: duplicate fn `{qualified}` in {rel_path}"
                    ));
                }
                functions.insert(
                    qualified.clone(),
                    AstFnRecord {
                        qualified_name: qualified,
                        source: rel_path.to_string(),
                        kind,
                        is_public_exec,
                        attributes,
                        verus_spec_payloads,
                        signature_tokens,
                        inline_clauses,
                        token_blake3,
                    },
                );
            }
            Item::Const(item_const) => {
                if !matches!(
                    item_const.vis,
                    Visibility::Public(_) | Visibility::Restricted(_)
                ) {
                    continue;
                }
                let const_name = item_const.ident.to_string();
                let qualified = format!("lib::{module_path}::{const_name}");
                let attributes = non_doc_attr_strings(&item_const.attrs);

                let mut stripped_const = item_const.clone();
                stripped_const.attrs.clear();
                let declaration_tokens = stripped_const.to_token_stream().to_string();
                let token_blake3 =
                    compute_pub_const_blake3(&qualified, &attributes, &declaration_tokens)?;
                if pub_consts.contains_key(&qualified) {
                    return Err(format!(
                        "E_VERUS_AST_DUPLICATE: duplicate pub const `{qualified}` in {rel_path}"
                    ));
                }
                pub_consts.insert(
                    qualified.clone(),
                    AstPubConstRecord {
                        qualified_name: qualified,
                        source: rel_path.to_string(),
                        attributes,
                        declaration_tokens,
                        token_blake3,
                    },
                );
            }
            Item::Mod(item_mod) => {
                if let Some((_, sub_items)) = &item_mod.content {
                    let sub_path = format!("{module_path}::{}", item_mod.ident);
                    extract_items_from_slice(
                        &sub_path,
                        rel_path,
                        sub_items,
                        functions,
                        spec_fns,
                        pub_consts,
                    )?;
                }
            }
            Item::Impl(item_impl) => {
                let type_name = extract_impl_self_type_name(&item_impl.self_ty);
                let impl_path = format!("{module_path}::{type_name}");
                let is_trait_impl = item_impl.trait_.is_some();
                for impl_item in &item_impl.items {
                    match impl_item {
                        syn::ImplItem::Fn(method) => {
                            if has_cfg_test(&method.attrs) {
                                continue;
                            }
                            let fn_name = method.sig.ident.to_string();
                            let qualified = format!("lib::{impl_path}::{fn_name}");
                            let attributes = non_doc_attr_strings(&method.attrs);
                            let verus_spec_payloads = extract_verus_spec_payloads(&method.attrs);

                            let mut sig_stream = TokenStream::new();
                            method.vis.to_tokens(&mut sig_stream);
                            method.sig.to_tokens(&mut sig_stream);
                            let signature_tokens = sig_stream.to_string();

                            let is_public_exec = is_trait_impl
                                || matches!(
                                    method.vis,
                                    Visibility::Public(_) | Visibility::Restricted(_)
                                );
                            let kind = if is_public_exec {
                                AstFnKind::PubExecFn
                            } else {
                                AstFnKind::PrivateExecFn
                            };
                            let inline_clauses = BTreeMap::new();
                            let token_blake3 = compute_fn_blake3(
                                &qualified,
                                &attributes,
                                &signature_tokens,
                                &inline_clauses,
                            )?;
                            if functions.contains_key(&qualified) {
                                return Err(format!(
                                    "E_VERUS_AST_DUPLICATE: duplicate impl method `{qualified}` in {rel_path}"
                                ));
                            }
                            functions.insert(
                                qualified.clone(),
                                AstFnRecord {
                                    qualified_name: qualified,
                                    source: rel_path.to_string(),
                                    kind,
                                    is_public_exec,
                                    attributes,
                                    verus_spec_payloads,
                                    signature_tokens,
                                    inline_clauses,
                                    token_blake3,
                                },
                            );
                        }
                        syn::ImplItem::Const(c) => {
                            if has_cfg_test(&c.attrs) {
                                continue;
                            }
                            if !is_trait_impl
                                && !matches!(
                                    c.vis,
                                    Visibility::Public(_) | Visibility::Restricted(_)
                                )
                            {
                                continue;
                            }
                            let const_name = c.ident.to_string();
                            let qualified = format!("lib::{impl_path}::{const_name}");
                            let attributes = non_doc_attr_strings(&c.attrs);
                            let mut stripped = c.clone();
                            stripped.attrs.clear();
                            let declaration_tokens = stripped.to_token_stream().to_string();
                            let token_blake3 = compute_pub_const_blake3(
                                &qualified,
                                &attributes,
                                &declaration_tokens,
                            )?;
                            if pub_consts.contains_key(&qualified) {
                                return Err(format!(
                                    "E_VERUS_AST_DUPLICATE: duplicate impl pub const `{qualified}` in {rel_path}"
                                ));
                            }
                            pub_consts.insert(
                                qualified.clone(),
                                AstPubConstRecord {
                                    qualified_name: qualified,
                                    source: rel_path.to_string(),
                                    attributes,
                                    declaration_tokens,
                                    token_blake3,
                                },
                            );
                        }
                        syn::ImplItem::Macro(m) if is_verus_macro_path(&m.mac.path) => {
                            if has_cfg_test(&m.attrs) {
                                continue;
                            }
                            parse_verus_block_items(
                                &impl_path,
                                rel_path,
                                m.mac.tokens.clone(),
                                is_trait_impl,
                                functions,
                                spec_fns,
                                pub_consts,
                            )?;
                        }
                        _ => {}
                    }
                }
            }
            Item::Macro(item_mac) if is_verus_macro_path(&item_mac.mac.path) => {
                parse_verus_block_items(
                    module_path,
                    rel_path,
                    item_mac.mac.tokens.clone(),
                    false,
                    functions,
                    spec_fns,
                    pub_consts,
                )?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// Extract the full production `pub fn` / `fn` / `proof fn` / `spec fn` / `pub const` /
/// nested `mod` / inherent & trait `impl` method AST inventory for a single module source file
/// using real `syn::parse_file` + `proc_macro2::TokenStream` parsing.
pub fn extract_module_inventory(
    module_name: &str,
    rel_path: &str,
    source: &str,
) -> Result<ModuleAstInventory, String> {
    let parsed: File = syn::parse_file(source)
        .map_err(|e| format!("E_VERUS_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;

    let mut functions: BTreeMap<String, AstFnRecord> = BTreeMap::new();
    let mut spec_fns: BTreeMap<String, AstSpecFnRecord> = BTreeMap::new();
    let mut pub_consts: BTreeMap<String, AstPubConstRecord> = BTreeMap::new();

    extract_items_from_slice(
        module_name,
        rel_path,
        &parsed.items,
        &mut functions,
        &mut spec_fns,
        &mut pub_consts,
    )?;

    Ok(ModuleAstInventory {
        module: module_name.to_string(),
        source: rel_path.to_string(),
        functions,
        spec_fns,
        pub_consts,
    })
}

// ============================================================================
// Cross-Check Against `scripts/verus-reviewed-properties.json`
// ============================================================================

fn compare_attr_lists(
    pinned: &[String],
    observed: &[String],
) -> Result<Option<String>, String> {
    if pinned.len() != observed.len() {
        return Ok(Some(format!(
            "attribute count mismatch: pinned {} vs observed {}",
            pinned.len(),
            observed.len()
        )));
    }
    for (idx, (p, o)) in pinned.iter().zip(observed.iter()).enumerate() {
        let p_toks = canonicalize_str_tokens(p)?;
        let o_toks = canonicalize_str_tokens(o)?;
        if p_toks != o_toks {
            return Ok(Some(format!(
                "attribute[{idx}] token drift: pinned `{p}` vs observed `{o}`"
            )));
        }
    }
    Ok(None)
}

fn compare_clause_lists(
    clause_name: &str,
    pinned: &[String],
    observed: &[String],
) -> Result<Option<String>, String> {
    if pinned.len() != observed.len() {
        return Ok(Some(format!(
            "`{clause_name}` clause count mismatch: pinned {} vs observed {}",
            pinned.len(),
            observed.len()
        )));
    }
    for (idx, (p, o)) in pinned.iter().zip(observed.iter()).enumerate() {
        let p_toks = canonicalize_str_tokens(p)?;
        let o_toks = canonicalize_str_tokens(o)?;
        if p_toks != o_toks {
            return Ok(Some(format!(
                "`{clause_name}`[{idx}] token drift"
            )));
        }
    }
    Ok(None)
}

fn strip_ascii_ws(s: &str) -> String {
    s.chars().filter(|c| !c.is_ascii_whitespace()).collect()
}

fn cross_check_pins(
    pins: &ReviewedPinsFile,
    all_fns: &BTreeMap<String, AstFnRecord>,
    all_specs: &BTreeMap<String, AstSpecFnRecord>,
    all_consts: &BTreeMap<String, AstPubConstRecord>,
    strict_pin_tokens: bool,
) -> Result<(Vec<RosterDriftFinding>, Vec<String>), String> {
    let mut findings = Vec::new();
    let mut legacy_truncated = Vec::new();

    // 1. Every production `pub fn`, public `impl`/trait method, and `pub proof fn` MUST appear in `pins.functions`
    for (key, rec) in all_fns {
        if (rec.is_public_exec || rec.kind == AstFnKind::PubProofFn)
            && !pins.functions.contains_key(key)
        {
            let label = if rec.kind == AstFnKind::PubProofFn {
                "pub proof fn"
            } else {
                "pub fn / impl method"
            };
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubFnUnpinned,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_PUB_FN_UNPINNED: production `{label}` `{key}` ({}) is missing from scripts/verus-reviewed-properties.json",
                    rec.source
                ),
            });
        }
    }

    // 2. Every pinned function MUST exist in AST inventory with matching source & token streams
    for (key, pinned) in &pins.functions {
        let Some(obs) = all_fns.get(key) else {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PinnedFnMissing,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_PINNED_FN_MISSING: pinned function `{key}` not found in AST inventory"
                ),
            });
            continue;
        };
        if pinned.source != obs.source {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SourcePathMismatch,
                item: key.clone(),
                detail: format!(
                    "pinned source `{}` != observed `{}`",
                    pinned.source, obs.source
                ),
            });
        }
        if let Some(msg) = compare_attr_lists(&pinned.attributes, &obs.attributes)? {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: key.clone(),
                detail: msg,
            });
        }
        let p_sig = canonicalize_str_tokens(&pinned.signature)?;
        let o_sig = canonicalize_str_tokens(&obs.signature_tokens)?;
        if p_sig != o_sig {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: key.clone(),
                detail: format!(
                    "signature token drift: pinned `{}` vs observed `{}`",
                    pinned.signature, obs.signature_tokens
                ),
            });
        }
        let clause_pairs: &[(&str, &[String])] = &[
            ("requires", &pinned.requires),
            ("ensures", &pinned.ensures),
            ("decreases", &pinned.decreases),
            ("invariant", &pinned.invariant),
            ("recommends", &pinned.recommends),
        ];
        for &(clause_kw, pinned_vals) in clause_pairs {
            let obs_vals = obs
                .inline_clauses
                .get(clause_kw)
                .map_or(&[][..], Vec::as_slice);
            if let Some(msg) = compare_clause_lists(clause_kw, pinned_vals, obs_vals)? {
                findings.push(RosterDriftFinding {
                    kind: RosterDriftKind::TokenStreamDrift,
                    item: key.clone(),
                    detail: msg,
                });
            }
        }
    }

    // 3. Exact 1-to-1 parity + canonical token-stream verification for all `spec fn`s
    for (key, obs) in all_specs {
        let Some(pinned) = pins.spec_fns.get(key) else {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SpecFnUnpinned,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_SPEC_FN_UNPINNED: production `spec fn` `{key}` ({}) missing from reviewed-properties pins",
                    obs.source
                ),
            });
            continue;
        };
        if pinned.source != obs.source {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SourcePathMismatch,
                item: key.clone(),
                detail: format!(
                    "spec fn pinned source `{}` != observed `{}`",
                    pinned.source, obs.source
                ),
            });
        }
        if let Some(msg) = compare_attr_lists(&pinned.attributes, &obs.attributes)? {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: key.clone(),
                detail: format!("spec fn {msg}"),
            });
        }
        match canonicalize_str_tokens(&pinned.definition) {
            Ok(p_def) => {
                let o_def = canonicalize_str_tokens(&obs.definition_tokens)?;
                if p_def != o_def {
                    findings.push(RosterDriftFinding {
                        kind: RosterDriftKind::TokenStreamDrift,
                        item: key.clone(),
                        detail: "spec fn definition token drift".to_string(),
                    });
                }
            }
            Err(e) => {
                // Legacy Python `verus-reviewed-properties.py` truncated spec_fns whose
                // `decreases (...)` clause contained `{ ... }` (e.g. `spec_parse_pt_note_stream`).
                // Verify the pinned prefix still matches the AST-extracted definition verbatim,
                // record it honestly in `legacy_python_truncated_pins`, and fail closed under
                // `--strict-pin-tokens` or if even the prefix drifted.
                let pinned_compact = strip_ascii_ws(&pinned.definition);
                let obs_compact = strip_ascii_ws(&obs.definition_tokens);
                if !obs_compact.starts_with(&pinned_compact) || strict_pin_tokens {
                    findings.push(RosterDriftFinding {
                        kind: RosterDriftKind::TokenStreamDrift,
                        item: key.clone(),
                        detail: format!("legacy pin unparseable (Python truncation bug): {e}"),
                    });
                } else {
                    legacy_truncated.push(key.clone());
                }
            }
        }
    }
    for key in pins.spec_fns.keys() {
        if !all_specs.contains_key(key) {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SpecFnStalePin,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_SPEC_FN_STALE_PIN: pinned `spec fn` `{key}` not found in AST inventory"
                ),
            });
        }
    }

    // 4. Exact 1-to-1 parity + canonical token-stream verification for all `pub const`s
    for (key, obs) in all_consts {
        let Some(pinned) = pins.consts.get(key) else {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubConstUnpinned,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_PUB_CONST_UNPINNED: production `pub const` `{key}` ({}) missing from reviewed-properties pins",
                    obs.source
                ),
            });
            continue;
        };
        if pinned.source != obs.source {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SourcePathMismatch,
                item: key.clone(),
                detail: format!(
                    "pub const pinned source `{}` != observed `{}`",
                    pinned.source, obs.source
                ),
            });
        }
        if let Some(msg) = compare_attr_lists(&pinned.attributes, &obs.attributes)? {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: key.clone(),
                detail: format!("pub const {msg}"),
            });
        }
        let p_decl = canonicalize_str_tokens(&pinned.declaration)?;
        let o_decl = canonicalize_str_tokens(&obs.declaration_tokens)?;
        if p_decl != o_decl {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: key.clone(),
                detail: format!(
                    "pub const declaration token drift: pinned `{}` vs observed `{}`",
                    pinned.declaration, obs.declaration_tokens
                ),
            });
        }
    }
    for key in pins.consts.keys() {
        if !all_consts.contains_key(key) {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubConstStalePin,
                item: key.clone(),
                detail: format!(
                    "E_VERUS_PUB_CONST_STALE_PIN: pinned `pub const` `{key}` not found in AST inventory"
                ),
            });
        }
    }

    Ok((findings, legacy_truncated))
}

/// Build a native BLAKE3-256 AST pin file (`noble-verus-ast-pins/v1`) from an inventory.
pub fn build_ast_pins_file(
    all_fns: &BTreeMap<String, AstFnRecord>,
    all_specs: &BTreeMap<String, AstSpecFnRecord>,
    all_consts: &BTreeMap<String, AstPubConstRecord>,
) -> VerusAstPinsFile {
    let corpus_ast_blake3 = compute_corpus_ast_blake3(all_fns, all_specs, all_consts);
    let functions = all_fns
        .iter()
        .map(|(k, v)| (k.clone(), v.token_blake3.clone()))
        .collect();
    let spec_fns = all_specs
        .iter()
        .map(|(k, v)| (k.clone(), v.token_blake3.clone()))
        .collect();
    let pub_consts = all_consts
        .iter()
        .map(|(k, v)| (k.clone(), v.token_blake3.clone()))
        .collect();
    VerusAstPinsFile {
        schema: VERUS_AST_PINS_SCHEMA.to_string(),
        corpus_ast_blake3,
        functions,
        spec_fns,
        pub_consts,
    }
}

/// Verify an extracted AST inventory against a native `VerusAstPinsFile` (`noble-verus-ast-pins/v1`).
pub fn verify_ast_pins_file(
    expected: &VerusAstPinsFile,
    all_fns: &BTreeMap<String, AstFnRecord>,
    all_specs: &BTreeMap<String, AstSpecFnRecord>,
    all_consts: &BTreeMap<String, AstPubConstRecord>,
) -> Vec<RosterDriftFinding> {
    let mut findings = Vec::new();
    if expected.schema != VERUS_AST_PINS_SCHEMA {
        findings.push(RosterDriftFinding {
            kind: RosterDriftKind::TokenStreamDrift,
            item: "<schema>".to_string(),
            detail: format!(
                "AST pins schema `{}` != expected `{VERUS_AST_PINS_SCHEMA}`",
                expected.schema
            ),
        });
        return findings;
    }
    for (k, v) in all_fns {
        match expected.functions.get(k) {
            None => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubFnUnpinned,
                item: k.clone(),
                detail: format!("unpinned function `{k}` in AST pins"),
            }),
            Some(pin) if pin != &v.token_blake3 => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: k.clone(),
                detail: format!("BLAKE3 drift for `{k}`: pinned {pin} != observed {}", v.token_blake3),
            }),
            Some(_) => {}
        }
    }
    for k in expected.functions.keys() {
        if !all_fns.contains_key(k) {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PinnedFnMissing,
                item: k.clone(),
                detail: format!("stale AST pin for missing function `{k}`"),
            });
        }
    }
    for (k, v) in all_specs {
        match expected.spec_fns.get(k) {
            None => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SpecFnUnpinned,
                item: k.clone(),
                detail: format!("unpinned spec fn `{k}` in AST pins"),
            }),
            Some(pin) if pin != &v.token_blake3 => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: k.clone(),
                detail: format!("BLAKE3 drift for spec fn `{k}`: pinned {pin} != observed {}", v.token_blake3),
            }),
            Some(_) => {}
        }
    }
    for k in expected.spec_fns.keys() {
        if !all_specs.contains_key(k) {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::SpecFnStalePin,
                item: k.clone(),
                detail: format!("stale AST pin for missing spec fn `{k}`"),
            });
        }
    }
    for (k, v) in all_consts {
        match expected.pub_consts.get(k) {
            None => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubConstUnpinned,
                item: k.clone(),
                detail: format!("unpinned pub const `{k}` in AST pins"),
            }),
            Some(pin) if pin != &v.token_blake3 => findings.push(RosterDriftFinding {
                kind: RosterDriftKind::TokenStreamDrift,
                item: k.clone(),
                detail: format!("BLAKE3 drift for pub const `{k}`: pinned {pin} != observed {}", v.token_blake3),
            }),
            Some(_) => {}
        }
    }
    for k in expected.pub_consts.keys() {
        if !all_consts.contains_key(k) {
            findings.push(RosterDriftFinding {
                kind: RosterDriftKind::PubConstStalePin,
                item: k.clone(),
                detail: format!("stale AST pin for missing pub const `{k}`"),
            });
        }
    }
    findings
}

// ============================================================================
// Full Repository Audit Orchestrator & CLI
// ============================================================================

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed reading directory {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let file_type = entry
            .file_type()
            .map_err(|e| format!("failed reading file type for {}: {e}", path.display()))?;
        if file_type.is_dir() {
            collect_rs_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn compute_corpus_ast_blake3(
    all_fns: &BTreeMap<String, AstFnRecord>,
    all_specs: &BTreeMap<String, AstSpecFnRecord>,
    all_consts: &BTreeMap<String, AstPubConstRecord>,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-verus-ast-corpus/v1\0");
    hasher.update(b"FNS\0");
    for (k, v) in all_fns {
        hash_length_prefixed_str(&mut hasher, k);
        hash_length_prefixed_str(&mut hasher, &v.token_blake3);
    }
    hasher.update(b"SPECS\0");
    for (k, v) in all_specs {
        hash_length_prefixed_str(&mut hasher, k);
        hash_length_prefixed_str(&mut hasher, &v.token_blake3);
    }
    hasher.update(b"CONSTS\0");
    for (k, v) in all_consts {
        hash_length_prefixed_str(&mut hasher, k);
        hash_length_prefixed_str(&mut hasher, &v.token_blake3);
    }
    hasher.finalize().to_hex().to_string()
}

/// Audit the full repository's Verus crates (`crates/noble-pcc-core/src` and
/// `crates/noble-pcc-elf-core/src`) against `scripts/verus-reviewed-properties.json`
/// in strict pin-token mode (fail-closed on any unparseable or truncated pin).
pub fn audit_repo_verus_ast(
    repo_root: &Path,
    pins_path: &Path,
    include_inventory: bool,
) -> Result<VerusAstAuditReport, String> {
    audit_repo_verus_ast_with_options(repo_root, pins_path, include_inventory, true, None)
}

/// Audit the repository with explicit strictness and optional native AST pin verification.
pub fn audit_repo_verus_ast_with_options(
    repo_root: &Path,
    pins_path: &Path,
    include_inventory: bool,
    strict_pin_tokens: bool,
    ast_pins_path: Option<&Path>,
) -> Result<VerusAstAuditReport, String> {
    let core_src_dir = repo_root.join("crates/noble-pcc-core/src");
    let elf_core_src_dir = repo_root.join("crates/noble-pcc-elf-core/src");
    let core_lib_rs = core_src_dir.join("lib.rs");
    let elf_core_lib_rs = elf_core_src_dir.join("lib.rs");

    if !core_lib_rs.is_file() {
        return Err(format!("missing crate root {}", core_lib_rs.display()));
    }
    if !elf_core_lib_rs.is_file() {
        return Err(format!("missing crate root {}", elf_core_lib_rs.display()));
    }

    let mut rs_files = Vec::new();
    collect_rs_files(&core_src_dir, &mut rs_files)?;
    collect_rs_files(&elf_core_src_dir, &mut rs_files)?;
    rs_files.sort();
    rs_files.dedup();
    if rs_files.is_empty() {
        return Err("no `.rs` files found under noble-pcc-core/src or noble-pcc-elf-core/src".to_string());
    }

    let mut forbidden_token_findings = Vec::new();
    let mut cfg_bypass_findings = Vec::new();
    let mut parsed_sources: BTreeMap<PathBuf, String> = BTreeMap::new();

    for path in &rs_files {
        let rel = rel_slash_path(repo_root, path)?;
        let src = fs::read_to_string(path)
            .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
        let is_core_lib = path == &core_lib_rs;
        let hygiene = audit_single_source_hygiene(&rel, &src, is_core_lib)?;
        forbidden_token_findings.extend(hygiene.forbidden_token_findings);
        cfg_bypass_findings.extend(hygiene.cfg_bypass_findings);
        parsed_sources.insert(path.clone(), src);
    }

    let core_lib_src = parsed_sources
        .get(&core_lib_rs)
        .ok_or_else(|| format!("missing cached source for {}", core_lib_rs.display()))?;
    let elf_core_lib_src = parsed_sources
        .get(&elf_core_lib_rs)
        .ok_or_else(|| format!("missing cached source for {}", elf_core_lib_rs.display()))?;
    let core_lib_file = syn::parse_file(core_lib_src)
        .map_err(|e| format!("failed parsing {}: {e}", core_lib_rs.display()))?;
    let elf_core_lib_file = syn::parse_file(elf_core_lib_src)
        .map_err(|e| format!("failed parsing {}: {e}", elf_core_lib_rs.display()))?;

    let module_graph = check_module_parity(
        &core_src_dir,
        &elf_core_src_dir,
        &core_lib_file,
        &elf_core_lib_file,
        &rs_files,
    );

    let mut all_fns: BTreeMap<String, AstFnRecord> = BTreeMap::new();
    let mut all_specs: BTreeMap<String, AstSpecFnRecord> = BTreeMap::new();
    let mut all_consts: BTreeMap<String, AstPubConstRecord> = BTreeMap::new();

    for (mod_name, mod_path) in &module_graph.module_files {
        let src = match parsed_sources.get(mod_path) {
            Some(s) => s.clone(),
            None => fs::read_to_string(mod_path)
                .map_err(|e| format!("failed reading module {}: {e}", mod_path.display()))?,
        };
        let rel = rel_slash_path(repo_root, mod_path)?;
        let inv = extract_module_inventory(mod_name, &rel, &src)?;
        all_fns.extend(inv.functions);
        all_specs.extend(inv.spec_fns);
        all_consts.extend(inv.pub_consts);
    }

    // Also audit crate roots (`lib.rs`) for any unpinned top-level `pub fn` or `pub const`.
    for (root_mod, root_path) in [
        ("core_root", &core_lib_rs),
        ("elf_core_root", &elf_core_lib_rs),
    ] {
        let src = parsed_sources
            .get(root_path)
            .ok_or_else(|| format!("missing cached source for {}", root_path.display()))?;
        let rel = rel_slash_path(repo_root, root_path)?;
        let inv = extract_module_inventory(root_mod, &rel, src)?;
        all_fns.extend(inv.functions);
        all_specs.extend(inv.spec_fns);
        all_consts.extend(inv.pub_consts);
    }

    let pins_bytes = fs::read(pins_path)
        .map_err(|e| format!("failed reading reviewed pins {}: {e}", pins_path.display()))?;
    let pins_blake3 = blake3::hash(&pins_bytes).to_hex().to_string();
    let pins: ReviewedPinsFile = serde_json::from_slice(&pins_bytes)
        .map_err(|e| format!("failed parsing reviewed pins {}: {e}", pins_path.display()))?;
    if pins.schema != REVIEWED_PINS_SCHEMA {
        return Err(format!(
            "reviewed pins schema `{}` != expected `{REVIEWED_PINS_SCHEMA}`",
            pins.schema
        ));
    }

    let (mut roster_and_drift_findings, legacy_python_truncated_pins) = cross_check_pins(
        &pins,
        &all_fns,
        &all_specs,
        &all_consts,
        strict_pin_tokens,
    )?;
    if let Some(ast_pins_file_path) = ast_pins_path {
        let ast_bytes = fs::read(ast_pins_file_path).map_err(|e| {
            format!(
                "failed reading native AST pins {}: {e}",
                ast_pins_file_path.display()
            )
        })?;
        let ast_pins: VerusAstPinsFile = serde_json::from_slice(&ast_bytes).map_err(|e| {
            format!(
                "failed parsing native AST pins {}: {e}",
                ast_pins_file_path.display()
            )
        })?;
        roster_and_drift_findings.extend(verify_ast_pins_file(
            &ast_pins,
            &all_fns,
            &all_specs,
            &all_consts,
        ));
    }
    let corpus_ast_blake3 = compute_corpus_ast_blake3(&all_fns, &all_specs, &all_consts);

    let pub_fn_count = all_fns.values().filter(|f| f.is_public_exec).count();
    let verus_spec_attr_fn_count = all_fns
        .values()
        .filter(|f| !f.verus_spec_payloads.is_empty())
        .count();

    let is_clean = forbidden_token_findings.is_empty()
        && cfg_bypass_findings.is_empty()
        && module_graph.parity_findings.is_empty()
        && roster_and_drift_findings.is_empty();

    let inventory = if include_inventory {
        Some(FullAstInventory {
            functions: all_fns,
            spec_fns: all_specs,
            pub_consts: all_consts,
        })
    } else {
        None
    };

    Ok(VerusAstAuditReport {
        schema: VERUS_AST_AUDIT_SCHEMA.to_string(),
        status: if is_clean {
            "pass".to_string()
        } else {
            "fail".to_string()
        },
        files_audited: rs_files.len(),
        elf_core_modules: module_graph.elf_core_modules.into_iter().collect(),
        core_local_modules: module_graph.core_local_modules.into_iter().collect(),
        pub_fn_count,
        pinned_function_count: pins.functions.len(),
        spec_fn_count: pins.spec_fns.len(),
        pub_const_count: pins.consts.len(),
        verus_spec_attr_fn_count,
        corpus_ast_blake3,
        pins_blake3,
        legacy_python_truncated_pins,
        forbidden_token_findings,
        cfg_bypass_findings,
        module_parity_findings: module_graph.parity_findings,
        roster_and_drift_findings,
        inventory,
    })
}

pub fn run_verus_ast_audit_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if cli_has_flag(args, "--help") || cli_has_flag(args, "-h") {
        println!(
            "Usage: noble-ci-gates verus-ast-audit [--repo-root <DIR>] [--pins <PATH>] \
             [--ast-pins <PATH>] [--write-ast-pins <PATH>] [--strict-pin-tokens] \
             [--allow-legacy-truncated-pins] [--include-inventory]\n\
             \n\
             Note: strict pin token parsing is enabled by default and fails closed on any\n\
             unparseable or truncated pin in `scripts/verus-reviewed-properties.json`."
        );
        return Ok(());
    }
    let root = cli_arg_val(args, "--repo-root")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.to_path_buf());
    let pins = cli_arg_val(args, "--pins")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(DEFAULT_PINS_REL_PATH));
    let ast_pins = cli_arg_val(args, "--ast-pins").map(PathBuf::from);
    let write_ast_pins = cli_arg_val(args, "--write-ast-pins").map(PathBuf::from);
    let allow_legacy = cli_has_flag(args, "--allow-legacy-truncated-pins");
    let explicit_strict = cli_has_flag(args, "--strict-pin-tokens");
    let strict_pin_tokens = explicit_strict || !allow_legacy;
    let include_inventory = cli_has_flag(args, "--include-inventory") || write_ast_pins.is_some();

    let report = audit_repo_verus_ast_with_options(
        &root,
        &pins,
        include_inventory,
        strict_pin_tokens,
        ast_pins.as_deref(),
    )?;

    if let Some(out_path) = write_ast_pins {
        if let Some(inv) = &report.inventory {
            let ast_pins_file = build_ast_pins_file(&inv.functions, &inv.spec_fns, &inv.pub_consts);
            let json = serde_json::to_string_pretty(&ast_pins_file)
                .map_err(|e| format!("failed serializing AST pins: {e}"))?;
            fs::write(&out_path, format!("{json}\n"))
                .map_err(|e| format!("failed writing AST pins {}: {e}", out_path.display()))?;
        }
    }

    let rendered = serde_json::to_string_pretty(&report)
        .map_err(|e| format!("failed serializing verus-ast-audit JSON report: {e}"))?;
    println!("{rendered}");

    if report.is_clean() {
        Ok(())
    } else {
        Err(format!(
            "Verus AST audit failed: {} forbidden tokens, {} cfg bypasses, {} module parity errors, {} roster/drift findings",
            report.forbidden_token_findings.len(),
            report.cfg_bypass_findings.len(),
            report.module_parity_findings.len(),
            report.roster_and_drift_findings.len(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::find_repo_root;

    #[test]
    fn catches_unsafe_assume_and_axiom_hidden_after_comment_opener_string_literal() {
        let src = r#"
            pub const TRICKY: &str = "/* not actually a comment";
            pub fn sneaky_unsafe() -> u32 {
                unsafe { 42 }
            }
            #[cfg(verus_keep_ghost)]
            verus! {
                pub proof fn sneaky_assume(x: u32) ensures x == 0 {
                    let s = "/* still not a comment";
                    assume(x == 0);
                }

                #[verifier::axiom]
                pub proof fn sneaky_axiom() ensures false {}
            }
        "#;
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/sneaky.rs", src, false)
                .expect("valid Rust syntax parses cleanly");
        let kinds: BTreeSet<ForbiddenTokenKind> = report
            .forbidden_token_findings
            .iter()
            .map(|f| f.kind)
            .collect();
        assert!(kinds.contains(&ForbiddenTokenKind::UnsafeKeyword));
        assert!(kinds.contains(&ForbiddenTokenKind::AssumeCall));
        assert!(kinds.contains(&ForbiddenTokenKind::VerifierAxiom));
    }

    #[test]
    fn catches_all_verus_bypass_tokens_and_allow_attributes_including_cfg_attr() {
        let allow_outer = concat!("#", "[allow(dead_code)]");
        let allow_inner = concat!("#", "![allow(unused_variables)]");
        let cfg_allow = concat!("#", "[cfg_attr(all(), allow(clippy::all))]");
        let src = format!(
            r#"
            {allow_inner}
            {allow_outer}
            pub fn a() {{}}
            {cfg_allow}
            pub fn b() {{}}
            #[cfg(verus_keep_ghost)]
            verus! {{
                #[verifier::external_body]
                pub fn c() {{}}

                #[verifier::external]
                pub fn d() {{}}

                pub axiom fn e();

                pub proof fn f() {{ admit(); }}

                pub assume_specification[ core::mem::size_of ]() -> usize;
            }}
            "#
        );
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/bypasses.rs", &src, false)
                .expect("valid Rust syntax parses cleanly");
        let kinds: BTreeSet<ForbiddenTokenKind> = report
            .forbidden_token_findings
            .iter()
            .map(|f| f.kind)
            .collect();
        assert!(kinds.contains(&ForbiddenTokenKind::AllowAttribute));
        assert!(kinds.contains(&ForbiddenTokenKind::ExternalBody));
        assert!(kinds.contains(&ForbiddenTokenKind::VerifierExternal));
        assert!(kinds.contains(&ForbiddenTokenKind::AxiomFn));
        assert!(kinds.contains(&ForbiddenTokenKind::AdmitCall));
        assert!(kinds.contains(&ForbiddenTokenKind::AssumeSpecification));
        // Must catch all 3 allow variants (`#![allow]`, `#[allow]`, `#[cfg_attr(..., allow)]`)
        let allow_count = report
            .forbidden_token_findings
            .iter()
            .filter(|f| f.kind == ForbiddenTokenKind::AllowAttribute)
            .count();
        assert_eq!(allow_count, 3);
    }

    #[test]
    fn ignores_forbidden_words_inside_nested_comments_doc_comments_and_strings() {
        let src = r##"
            //! Doc comment mentioning `unsafe`, `assume(false)`, `verifier::axiom`, `#[allow(all)]`.
            /* Outer comment /* nested comment with unsafe { assume(false); } */ still comment */
            pub const MSG: &str = "unsafe assume(false) admit() verifier::external external_body";
            pub const RAW: &str = r#"/* unsafe { admit(); } */"#;
            pub fn clean<'a>(s: &'a [u8]) -> &'a [u8] {
                let quote_ch = '\'';
                let _ = quote_ch;
                s
            }
        "##;
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/clean.rs", src, false)
                .expect("valid Rust syntax");
        assert!(
            report.forbidden_token_findings.is_empty(),
            "expected zero false positives, got: {:?}",
            report.forbidden_token_findings
        );
        assert!(report.cfg_bypass_findings.is_empty());
    }

    #[test]
    fn catches_cfg_not_verus_keep_ghost_inside_production_function_and_any_bypass() {
        let src = r#"
            pub fn prod_fn() -> u32 {
                #[cfg(not(verus_keep_ghost))]
                {
                    return 999;
                }
                0
            }

            #[cfg(any(test, not(verus_keep_ghost)))]
            pub fn sneaky_any_bypass() -> u32 {
                1
            }

            #[cfg(all(test, not(verus_keep_ghost)))]
            mod tests {
                #[test]
                fn allowed_test() {
                    assert_eq!(1 + 1, 2);
                }
            }
        "#;
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/cfg_bad.rs", src, false)
                .expect("valid Rust syntax");
        assert_eq!(
            report.cfg_bypass_findings.len(),
            2,
            "expected both production stmt cfg bypass and `any(test, not(verus_keep_ghost))` bypass to be caught: {:?}",
            report.cfg_bypass_findings
        );
    }

    #[test]
    fn allows_exact_elf_core_reexport_only_in_core_lib_rs() {
        let src = r#"
            #[cfg(not(verus_keep_ghost))]
            pub use noble_pcc_elf_core::{elf64_loader, interval_math};
        "#;
        let core_ok =
            audit_single_source_hygiene("crates/noble-pcc-core/src/lib.rs", src, true)
                .expect("parses");
        assert!(core_ok.cfg_bypass_findings.is_empty());

        let non_core_rejected =
            audit_single_source_hygiene("crates/noble-pcc-core/src/other.rs", src, false)
                .expect("parses");
        assert_eq!(non_core_rejected.cfg_bypass_findings.len(), 1);
    }

    #[test]
    fn extracts_lifetimes_and_blank_line_separated_verus_spec_attributes_cleanly() {
        let src = r#"
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub const MAX_LEN: usize = 64;

            #[cfg_attr(verus_keep_ghost, verus_spec(
                res =>
                requires s.len() <= MAX_LEN,
                ensures res.len() == s.len(),
            ))]

            // Blank line + comment between outer attribute and `pub fn`!
            /// Doc comment on `foo`
            pub fn foo<'a>(s: &'a [u8]) -> &'a [u8] {
                s
            }

            #[cfg(verus_keep_ghost)]
            verus! {
                pub open spec fn spec_len_ok(s: Seq<u8>) -> bool {
                    s.len() <= MAX_LEN
                }

                pub proof fn lemma_len_ok(s: Seq<u8>)
                    requires
                        s.len() <= MAX_LEN,
                    ensures
                        spec_len_ok(s),
                {
                }
            }
        "#;
        let inv = extract_module_inventory("sample", "crates/noble-pcc-core/src/sample.rs", src)
            .expect("inventory extraction succeeds");

        let foo = inv
            .functions
            .get("lib::sample::foo")
            .expect("foo extracted");
        assert!(foo.is_public_exec);
        assert_eq!(foo.attributes.len(), 1);
        assert_eq!(foo.verus_spec_payloads.len(), 1);
        assert!(foo.verus_spec_payloads[0].contains("MAX_LEN"));
        assert!(foo.signature_tokens.contains("'a"));

        let spec = inv
            .spec_fns
            .get("lib::sample::spec_len_ok")
            .expect("spec fn extracted");
        assert!(spec.definition_tokens.contains("spec_len_ok"));

        let lemma = inv
            .functions
            .get("lib::sample::lemma_len_ok")
            .expect("proof fn extracted");
        assert!(!lemma.is_public_exec);
        assert_eq!(lemma.kind, AstFnKind::PubProofFn);
        assert_eq!(lemma.inline_clauses.get("requires").map(Vec::len), Some(1));
        assert_eq!(lemma.inline_clauses.get("ensures").map(Vec::len), Some(1));

        let c = inv
            .pub_consts
            .get("lib::sample::MAX_LEN")
            .expect("pub const extracted");
        assert!(c.declaration_tokens.contains("64"));

        // Verify comment-only / whitespace-only edits preserve identical BLAKE3 fingerprint!
        let reformatted = src.replace("MAX_LEN: usize = 64;", "MAX_LEN: usize = /* comment */ 64;");
        let inv2 = extract_module_inventory(
            "sample",
            "crates/noble-pcc-core/src/sample.rs",
            &reformatted,
        )
        .expect("reformatted parses");
        assert_eq!(
            inv.pub_consts.get("lib::sample::MAX_LEN").map(|r| &r.token_blake3),
            inv2.pub_consts.get("lib::sample::MAX_LEN").map(|r| &r.token_blake3),
        );

        // Verify semantic value change drifts BLAKE3 fingerprint!
        let weakened = src.replace("MAX_LEN: usize = 64;", "MAX_LEN: usize = 128;");
        let inv3 = extract_module_inventory(
            "sample",
            "crates/noble-pcc-core/src/sample.rs",
            &weakened,
        )
        .expect("weakened parses");
        assert_ne!(
            inv.pub_consts.get("lib::sample::MAX_LEN").map(|r| &r.token_blake3),
            inv3.pub_consts.get("lib::sample::MAX_LEN").map(|r| &r.token_blake3),
        );
    }

    #[test]
    fn extracts_spec_fn_with_braced_if_inside_decreases_clause_without_truncation() {
        let src = r#"
            #[cfg(verus_keep_ghost)]
            verus! {
                pub open spec fn spec_stream(pos: int, end: int) -> int
                    decreases (if end >= pos { end - pos } else { 0 }),
                {
                    if pos >= end {
                        0
                    } else {
                        1 + spec_stream(pos + 1, end)
                    }
                }
            }
        "#;
        let inv = extract_module_inventory("note", "crates/noble-pcc-core/src/note.rs", src)
            .expect("extracts full spec fn without truncation");
        let rec = inv
            .spec_fns
            .get("lib::note::spec_stream")
            .expect("spec_stream present");
        assert!(
            rec.definition_tokens.contains("spec_stream (pos + 1 , end)"),
            "body must be fully captured (not truncated at `decreases` brace): {}",
            rec.definition_tokens
        );

        // Mutating the body after `decreases (if ... { ... } else { ... })` MUST change BLAKE3!
        let mutated = src.replace("1 + spec_stream", "2 + spec_stream");
        let inv2 = extract_module_inventory("note", "crates/noble-pcc-core/src/note.rs", &mutated)
            .expect("extracts mutated");
        assert_ne!(
            inv.spec_fns.get("lib::note::spec_stream").map(|r| &r.token_blake3),
            inv2.spec_fns.get("lib::note::spec_stream").map(|r| &r.token_blake3),
        );
    }

    #[test]
    fn catches_module_parity_unpinned_pub_fn_and_weakened_contract_in_fixture() {
        let tmp = crate::create_private_temp_dir("verus-ast-fixture").expect("temp dir");
        let core_src = tmp.join("crates/noble-pcc-core/src");
        let elf_src = tmp.join("crates/noble-pcc-elf-core/src");
        let scripts_dir = tmp.join("scripts");
        fs::create_dir_all(&core_src).expect("core dir");
        fs::create_dir_all(&elf_src).expect("elf dir");
        fs::create_dir_all(&scripts_dir).expect("scripts dir");

        fs::write(
            elf_src.join("lib.rs"),
            "#![no_std]\n#![forbid(unsafe_code)]\npub mod alpha;\npub mod missing_mod;\n",
        )
        .expect("elf lib");
        fs::write(
            elf_src.join("alpha.rs"),
            "#[cfg_attr(verus_keep_ghost, verus_verify)]\npub const LIMIT: u64 = 10;\n\
             #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= LIMIT,))]\n\
             pub fn check_val(x: u64) -> u64 { if x <= LIMIT { x } else { LIMIT } }\n\
             pub fn unpinned_extra() -> u64 { 0 }\n",
        )
        .expect("alpha");
        fs::write(elf_src.join("missing_mod.rs"), "pub fn skipped() -> u64 { 1 }\n")
            .expect("missing_mod");

        // `noble-pcc-core/src/lib.rs` wires `alpha`, omits `missing_mod`, and leaves `orphan.rs` unwired.
        fs::write(
            core_src.join("lib.rs"),
            "#![no_std]\n#![forbid(unsafe_code)]\n\
             #[cfg(not(verus_keep_ghost))]\npub use noble_pcc_elf_core::{alpha};\n\
             #[cfg(verus_keep_ghost)]\n#[path = \"../../noble-pcc-elf-core/src/alpha.rs\"]\npub mod alpha;\n",
        )
        .expect("core lib");
        fs::write(core_src.join("orphan.rs"), "pub fn stray() -> u64 { 7 }\n").expect("orphan");

        // Pin `check_val` with a DIFFERENT `ensures` (simulating postcondition weakening drift!)
        let pins_json = serde_json::json!({
            "schema": REVIEWED_PINS_SCHEMA,
            "functions": {
                "lib::alpha::check_val": {
                    "source": "crates/noble-pcc-elf-core/src/alpha.rs",
                    "signature": "pub fn check_val(x: u64) -> u64",
                    "attributes": ["#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 5,))]"],
                    "requires": [],
                    "ensures": [],
                    "decreases": [],
                    "invariant": [],
                    "recommends": []
                }
            },
            "spec_fns": {},
            "consts": {
                "lib::alpha::LIMIT": {
                    "source": "crates/noble-pcc-elf-core/src/alpha.rs",
                    "attributes": ["#[cfg_attr(verus_keep_ghost, verus_verify)]"],
                    "declaration": "pub const LIMIT: u64 = 10;"
                }
            }
        });
        let pins_path = scripts_dir.join("verus-reviewed-properties.json");
        fs::write(&pins_path, pins_json.to_string()).expect("write pins");

        let report = audit_repo_verus_ast(&tmp, &pins_path, false).expect("audit runs");
        assert!(!report.is_clean());
        assert_eq!(report.status, "fail");
        assert!(
            report
                .module_parity_findings
                .iter()
                .any(|f| f.module == "missing_mod"),
            "must catch missing module wiring: {:?}",
            report.module_parity_findings
        );
        assert!(
            report
                .module_parity_findings
                .iter()
                .any(|f| f.module == "orphan"),
            "must catch orphan .rs file: {:?}",
            report.module_parity_findings
        );
        assert!(
            report
                .roster_and_drift_findings
                .iter()
                .any(|f| f.kind == RosterDriftKind::PubFnUnpinned
                    && f.item == "lib::alpha::unpinned_extra"),
            "must catch unpinned pub fn: {:?}",
            report.roster_and_drift_findings
        );
        assert!(
            report
                .roster_and_drift_findings
                .iter()
                .any(|f| f.kind == RosterDriftKind::TokenStreamDrift
                    && f.item == "lib::alpha::check_val"),
            "must catch weakened verus_spec ensures drift: {:?}",
            report.roster_and_drift_findings
        );

        crate::remove_dir_all_checked(&tmp).expect("cleanup temp fixture");
    }

    #[test]
    fn live_repo_verus_ast_audit_passes_cleanly() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let repo_root = find_repo_root(&manifest_dir).expect("locate Noble repo root");
        let pins_path = repo_root.join(DEFAULT_PINS_REL_PATH);

        let report = audit_repo_verus_ast(&repo_root, &pins_path, true)
            .expect("live repo verus AST audit runs cleanly");

        assert!(
            report.forbidden_token_findings.is_empty(),
            "forbidden token findings: {:?}",
            report.forbidden_token_findings
        );
        assert!(
            report.cfg_bypass_findings.is_empty(),
            "cfg bypass findings: {:?}",
            report.cfg_bypass_findings
        );
        assert!(
            report.module_parity_findings.is_empty(),
            "module parity findings: {:?}",
            report.module_parity_findings
        );
        assert!(
            report.roster_and_drift_findings.is_empty(),
            "roster/drift findings: {:?}",
            report.roster_and_drift_findings
        );
        assert!(report.is_clean());
        assert_eq!(report.status, "pass");
        assert!(
            report.legacy_python_truncated_pins.is_empty(),
            "strict pin tokens mode must have ZERO legacy truncated pins, got: {:?}",
            report.legacy_python_truncated_pins
        );
        assert!(report.files_audited >= 24);
        assert!(report.pub_fn_count >= 165);
        assert!(report.pinned_function_count >= 280);
        assert!(report.spec_fn_count >= 330);
        assert!(report.pub_const_count >= 184);
        assert!(report.verus_spec_attr_fn_count >= 220);

        // Verify native AST BLAKE3 pins roundtrip 100% cleanly (including the full untruncated
        // body of `lib::pvh_pt_audit::spec_parse_pt_note_stream`, inherent & trait impl methods,
        // and all `pub proof fn` lemmas!)
        let inv = report.inventory.as_ref().expect("inventory included");
        assert!(
            inv.functions
                .contains_key("lib::text_early_cutoff::Blake3HasherNoStd::new")
                && inv
                    .functions
                    .contains_key("lib::text_early_cutoff::Blake3HasherNoStd::default")
                && inv
                    .functions
                    .contains_key("lib::text_early_cutoff::TextManifestDigestV1::verify_integrity")
                && inv
                    .functions
                    .contains_key("lib::wx_hotswap_core::WxPageSlot::base_vaddr"),
            "inherent & trait impl methods for Blake3HasherNoStd, TextManifestDigestV1, and WxPageSlot must be inventoried"
        );
        let note_spec = inv
            .spec_fns
            .get("lib::pvh_pt_audit::spec_parse_pt_note_stream")
            .expect("spec_parse_pt_note_stream extracted");
        assert!(
            note_spec.definition_tokens.contains("else { 0 }")
                && note_spec.definition_tokens.len() > 250,
            "AST extractor captures complete untruncated spec_parse_pt_note_stream body"
        );
        let native_pins = build_ast_pins_file(&inv.functions, &inv.spec_fns, &inv.pub_consts);
        let native_findings =
            verify_ast_pins_file(&native_pins, &inv.functions, &inv.spec_fns, &inv.pub_consts);
        assert!(native_findings.is_empty(), "native AST pins roundtrip cleanly");
    }

    #[test]
    fn r2_p0_8a_catches_recursive_boolean_cfg_bypass_predicates() {
        let src = r#"
            #[cfg(not(all(verus_keep_ghost)))]
            pub fn bypass_not_all() -> u32 { 1 }

            #[cfg(not(any(verus_keep_ghost)))]
            pub fn bypass_not_any() -> u32 { 2 }

            #[cfg(all(not(verus_keep_ghost), not(test)))]
            pub fn bypass_all_not() -> u32 { 3 }

            #[cfg(any(test, not(all(verus_keep_ghost))))]
            pub fn bypass_any_test_not_all() -> u32 { 4 }

            #[cfg(not(not(not(verus_keep_ghost))))]
            pub fn bypass_triple_not() -> u32 { 5 }

            #[cfg_attr(not(all(verus_keep_ghost)), inline(never))]
            pub fn bypass_cfg_attr() -> u32 { 6 }

            pub fn bypass_cfg_macro() -> u32 {
                if cfg!(not(any(verus_keep_ghost))) { 7 } else { 0 }
            }

            #[cfg(verus_keep_ghost)]
            verus! {
                #[cfg(not(all(verus_keep_ghost)))]
                pub fn bypass_inside_verus_macro() -> u32 { 8 }
            }

            // Allowed: requires `test == true` unconditionally
            #[cfg(all(test, not(all(verus_keep_ghost))))]
            mod allowed_tests {
                #[test]
                fn ok() {}
            }

            // Allowed: double negation is equivalent to `verus_keep_ghost`
            #[cfg(not(not(verus_keep_ghost)))]
            pub fn allowed_double_not_ghost() {}
        "#;
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/cfg_bool.rs", src, false)
                .expect("valid Rust syntax");
        assert_eq!(
            report.cfg_bypass_findings.len(),
            8,
            "every recursive boolean Verus cfg bypass must be caught (and allowed_tests/double-not accepted): {:?}",
            report.cfg_bypass_findings
        );
    }

    #[test]
    fn r2_p0_8b_forbids_include_macro_and_path_module_redirection() {
        let src = r#"
            include!("evil_unverified.rs");

            #[path = "evil_redirect.rs"]
            mod redirected;

            #[cfg_attr(all(), path = "evil_cfg_attr.rs")]
            mod redirected_cfg_attr;

            #[cfg(verus_keep_ghost)]
            verus! {
                #[path = "evil_in_verus.rs"]
                mod in_verus;
            }
        "#;
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/redir.rs", src, false)
                .expect("valid Rust syntax");
        let kinds: BTreeSet<ForbiddenTokenKind> = report
            .forbidden_token_findings
            .iter()
            .map(|f| f.kind)
            .collect();
        assert!(kinds.contains(&ForbiddenTokenKind::IncludeMacro));
        assert!(kinds.contains(&ForbiddenTokenKind::PathRedirection));
        let path_count = report
            .forbidden_token_findings
            .iter()
            .filter(|f| f.kind == ForbiddenTokenKind::PathRedirection)
            .count();
        assert_eq!(
            path_count, 3,
            "must catch direct #[path], cfg_attr #[path], and macro-nested #[path]: {:?}",
            report.forbidden_token_findings
        );

        // Even inside `noble-pcc-core/src/lib.rs`, a non-elf-core `#[path = "..."]` is forbidden,
        // while the exact elf-core wiring `#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/foo.rs"] pub mod foo;` is allowed.
        let core_lib_ok = r#"
            #[cfg(verus_keep_ghost)]
            #[path = "../../noble-pcc-elf-core/src/foo.rs"]
            pub mod foo;
        "#;
        let ok_rep =
            audit_single_source_hygiene("crates/noble-pcc-core/src/lib.rs", core_lib_ok, true)
                .expect("parses");
        assert!(ok_rep.forbidden_token_findings.is_empty());

        let core_lib_bad = r#"
            #[cfg(verus_keep_ghost)]
            #[path = "../sneaky.rs"]
            pub mod foo;
        "#;
        let bad_rep =
            audit_single_source_hygiene("crates/noble-pcc-core/src/lib.rs", core_lib_bad, true)
                .expect("parses");
        assert!(bad_rep
            .forbidden_token_findings
            .iter()
            .any(|f| f.kind == ForbiddenTokenKind::PathRedirection));
    }

    #[test]
    fn r2_p0_8c_forbids_macro_rules_expect_and_parenthesized_escape_idents() {
        let expect_outer = concat!("#", "[expect(dead_code)]");
        let expect_cfg = concat!("#", "[cfg_attr(all(), expect(unused_variables))]");
        let src = format!(
            r#"
            {expect_outer}
            pub fn a() {{}}

            {expect_cfg}
            pub fn b() {{}}

            macro_rules! hide_escape {{
                () => {{ 1 }};
            }}

            #[cfg(verus_keep_ghost)]
            verus! {{
                pub proof fn sneaky_parens() {{
                    (assume)(false);
                    (admit)();
                    let _ = external;
                }}
            }}
            "#
        );
        let report =
            audit_single_source_hygiene("crates/noble-pcc-core/src/escapes.rs", &src, false)
                .expect("valid Rust syntax");
        let kinds: BTreeSet<ForbiddenTokenKind> = report
            .forbidden_token_findings
            .iter()
            .map(|f| f.kind)
            .collect();
        assert!(kinds.contains(&ForbiddenTokenKind::ExpectAttribute));
        assert!(kinds.contains(&ForbiddenTokenKind::MacroRules));
        assert!(kinds.contains(&ForbiddenTokenKind::AssumeCall));
        assert!(kinds.contains(&ForbiddenTokenKind::AdmitCall));
        assert!(kinds.contains(&ForbiddenTokenKind::VerifierExternal));
        let expect_count = report
            .forbidden_token_findings
            .iter()
            .filter(|f| f.kind == ForbiddenTokenKind::ExpectAttribute)
            .count();
        assert_eq!(expect_count, 2);
    }

    #[test]
    fn r2_p0_8d_inventories_verus_underscore_nested_mod_impl_methods_and_requires_pub_proof_fn_pins() {
        let src = r#"
            pub struct Widget(pub u64);

            impl Default for Widget {
                fn default() -> Self {
                    Widget(0)
                }
            }

            impl Widget {
                pub const fn value(&self) -> u64 {
                    self.0
                }
            }

            pub mod nested {
                pub fn inner_fn() -> u64 { 42 }
            }

            #[cfg(verus_keep_ghost)]
            verus_! {
                pub open spec fn spec_widget_val(w: Widget) -> u64 {
                    w.0
                }

                pub proof fn lemma_widget_unpinned(w: Widget)
                    ensures spec_widget_val(w) == w.0,
                {}
            }
        "#;
        let inv = extract_module_inventory("wmod", "crates/noble-pcc-core/src/wmod.rs", src)
            .expect("extracts verus_!, nested mod, impl methods, pub proof fn");
        assert!(inv.functions.contains_key("lib::wmod::Widget::default"));
        assert!(inv.functions.contains_key("lib::wmod::Widget::value"));
        assert!(inv.functions.contains_key("lib::wmod::nested::inner_fn"));
        assert!(inv.functions.contains_key("lib::wmod::lemma_widget_unpinned"));
        assert!(inv.spec_fns.contains_key("lib::wmod::spec_widget_val"));

        // Cross-check against empty pins: ALL of Widget::default, Widget::value,
        // nested::inner_fn, AND pub proof fn lemma_widget_unpinned MUST fail as unpinned!
        let empty_pins = ReviewedPinsFile {
            schema: REVIEWED_PINS_SCHEMA.to_string(),
            functions: BTreeMap::new(),
            spec_fns: BTreeMap::new(),
            consts: BTreeMap::new(),
        };
        let (findings, _) = cross_check_pins(
            &empty_pins,
            &inv.functions,
            &inv.spec_fns,
            &inv.pub_consts,
            true,
        )
        .expect("cross check runs");
        let unpinned_items: BTreeSet<String> = findings
            .iter()
            .filter(|f| f.kind == RosterDriftKind::PubFnUnpinned)
            .map(|f| f.item.clone())
            .collect();
        assert!(unpinned_items.contains("lib::wmod::Widget::default"));
        assert!(unpinned_items.contains("lib::wmod::Widget::value"));
        assert!(unpinned_items.contains("lib::wmod::nested::inner_fn"));
        assert!(unpinned_items.contains("lib::wmod::lemma_widget_unpinned"));
    }

    #[test]
    fn r2_p0_7_strict_pin_tokens_fails_closed_on_truncated_spec_fn_pin() {
        let src = r#"
            #[cfg(verus_keep_ghost)]
            verus! {
                pub open spec fn spec_stream(pos: int, end: int) -> int
                    decreases (if end >= pos { end - pos } else { 0 }),
                {
                    if pos >= end { 0 } else { 1 + spec_stream(pos + 1, end) }
                }
            }
        "#;
        let inv = extract_module_inventory("note", "crates/noble-pcc-core/src/note.rs", src)
            .expect("extracts full spec");
        let mut truncated_specs = BTreeMap::new();
        truncated_specs.insert(
            "lib::note::spec_stream".to_string(),
            PinnedSpecFnEntry {
                source: "crates/noble-pcc-core/src/note.rs".to_string(),
                attributes: Vec::new(),
                // Unbalanced / truncated legacy pin from old Python bug
                definition: "pub open spec fn spec_stream(pos: int, end: int) -> int decreases (if end >= pos { end - pos }".to_string(),
            },
        );
        let pins = ReviewedPinsFile {
            schema: REVIEWED_PINS_SCHEMA.to_string(),
            functions: BTreeMap::new(),
            spec_fns: truncated_specs,
            consts: BTreeMap::new(),
        };
        let (findings, legacy) =
            cross_check_pins(&pins, &inv.functions, &inv.spec_fns, &inv.pub_consts, true)
                .expect("cross check runs");
        assert!(legacy.is_empty());
        assert!(
            findings
                .iter()
                .any(|f| f.kind == RosterDriftKind::TokenStreamDrift
                    && f.item == "lib::note::spec_stream"),
            "strict_pin_tokens=true must fail closed on unparseable/truncated pin: {:?}",
            findings
        );
    }

    #[test]
    fn pass3_p0_rejects_cfg_attr_verus_bypass_payloads_fail_closed() {
        let evil_all_cfg = r#"
            #[cfg_attr(all(), cfg(not(verus_keep_ghost)))]
            pub fn backdoor_all_cfg() -> u32 { 1 }
        "#;
        let rep1 = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/evil1.rs",
            evil_all_cfg,
            false,
        )
        .expect("parses");
        assert!(
            !rep1.cfg_bypass_findings.is_empty(),
            "MUST reject #[cfg_attr(all(), cfg(not(verus_keep_ghost)))] fail-closed"
        );

        let evil_ghost_cfg_any = r#"
            #[cfg_attr(verus_keep_ghost, cfg(any()))]
            pub fn backdoor_ghost_cfg_any() -> u32 { 2 }
        "#;
        let rep2 = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/evil2.rs",
            evil_ghost_cfg_any,
            false,
        )
        .expect("parses");
        assert!(
            !rep2.cfg_bypass_findings.is_empty(),
            "MUST reject #[cfg_attr(verus_keep_ghost, cfg(any()))] fail-closed"
        );

        let evil_multi_and_nested = format!(
            "{}\n{}\n{}\n{}\n{}\n",
            "#[cfg_attr(verus_keep_ghost, verus_verify, cfg(any()))] pub fn a() {}",
            "#[cfg_attr(verus_keep_ghost, cfg_attr(all(), verus_verify))] pub fn b() {}",
            "#[cfg_attr(verus_keep_ghost, path = \"evil.rs\")] mod c;",
            concat!("#", "[cfg_attr(verus_keep_ghost, allow(dead_code))] pub fn d() {}"),
            concat!("#", "[cfg_attr(verus_keep_ghost, expect(unused))] pub fn e() {}"),
        );
        let rep3 = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/evil3.rs",
            &evil_multi_and_nested,
            false,
        )
        .expect("parses");
        assert_eq!(
            rep3.cfg_bypass_findings.len(),
            5,
            "every forbidden cfg_attr payload must be rejected: {:?}",
            rep3.cfg_bypass_findings
        );

        let evil_macro_cfg_attr = r#"
            #[cfg(verus_keep_ghost)]
            verus! {
                #[cfg_attr(all(), cfg(not(verus_keep_ghost)))]
                pub fn hidden_in_macro() -> u32 { 9 }
                #[cfg_attr(verus_keep_ghost, cfg(any()))]
                pub fn hidden_in_macro2() -> u32 { 10 }
            }
        "#;
        let rep4 = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/evil4.rs",
            evil_macro_cfg_attr,
            false,
        )
        .expect("parses");
        assert_eq!(
            rep4.cfg_bypass_findings.len(),
            2,
            "macro-nested cfg_attr bypasses must be rejected: {:?}",
            rep4.cfg_bypass_findings
        );

        // Positive controls: allowlisted verus_verify, verus_spec, and crate-root inner feature(proc_macro_hygiene).
        let ok_root = r#"
            #![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub const X: u32 = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == X))]
            pub fn get_x() -> u32 { X }
        "#;
        let rep_ok = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/lib.rs",
            ok_root,
            false,
        )
        .expect("parses");
        assert!(
            rep_ok.cfg_bypass_findings.is_empty(),
            "allowlisted crate-root cfg_attr must pass: {:?}",
            rep_ok.cfg_bypass_findings
        );

        // Non-crate-root `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]` MUST be rejected.
        let rep_non_root = audit_single_source_hygiene(
            "crates/noble-pcc-elf-core/src/other.rs",
            ok_root,
            false,
        )
        .expect("parses");
        assert_eq!(rep_non_root.cfg_bypass_findings.len(), 1);
    }
}
