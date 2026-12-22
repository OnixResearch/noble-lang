#![forbid(unsafe_code)]
//! Uncheatable AST-based Proof-Attachment & Anti-Cheat Gate (`check-proof-attachment`).
//!
//! Enforces fail-closed invariants across the Noble workspace using real `syn` +
//! `proc_macro2::TokenStream` parsing (zero regexes):
//! 1. **Exact `src/` Unit-Test Downward Ratchet (`E_UNIT_TEST_RATCHET_EXCEEDED`):**
//!    Counts every `#[test]` / `#[tokio::test]` / `#[cfg_attr(..., test)]` function across
//!    `crates/*/src/**/*.rs`, `tools/*/src/**/*.rs`, and `xtask/src/**/*.rs`, enforcing
//!    `actual <= max_src_unit_tests` via the Verus-verified
//!    [`noble_verified_cores::ratchet_core::check_downward_ratchet`].
//! 2. **Anti-Cheating Scan across ALL `verus_crates` (`E_PROOF_CHEAT_DETECTED`):**
//!    Reuses [`crate::verus_ast_gate::audit_single_source_hygiene`] across every `.rs` file
//!    in every declared Verus crate (all 15 forbidden bypass tokens + zero non-test
//!    `#[cfg(not(verus_keep_ghost))]` shadow bypasses).
//! 3. **Non-Vacuity & Attachment on Every Ledger Entry:**
//!    - `VerusAttached`: verifies `verus_prod_fns` exist with non-empty, non-vacuous
//!      `ensures`/`requires` (`E_PROOF_VACUOUS_SPEC`), `verus_witness_fns` exist as
//!      `proof fn` / `#[cfg(verus_keep_ghost)]` witness functions referencing prod/spec
//!      symbols with non-trivial assertions or `ensures` (`E_PROOF_UNATTACHED`), and any
//!      declared `prod_caller_files` actually call `verus_prod_fns` outside `#[cfg(test)]`
//!      (`E_PROOF_UNATTACHED_TO_PROD`).
//!    - `LeanTripleKernel`: verifies the Lean module lives under `verification/gpu-lower/proofs/`,
//!      has zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, and declares every
//!      listed theorem with a non-trivial type (not `: True`).
//!    - `VerusCorePlusIoIntegration`: enforces ALL `VerusAttached` checks WITH non-empty
//!      `prod_caller_files`, PLUS verifies the `tests/` integration test exists and contains
//!      genuine I/O / process / FS / net / VMM / live-exec / serde boundary tokens
//!      (`E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS`).
//! 4. **No Duplicate Entries (`E_PROOF_LEDGER_DUPLICATE`).**

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use noble_verified_cores::ratchet_core::{check_downward_ratchet, RatchetError};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use serde::{Deserialize, Serialize};
use syn::visit::{self, Visit};
use syn::{
    Attribute, Block, Expr, File, ImplItem, Item, ItemFn, Macro, Meta, Pat, ReturnType, Stmt, Type,
};

use crate::verus_ast_gate::audit_single_source_hygiene;
use crate::{cli_arg_val, cli_has_flag, rel_slash_path};

pub const UNIT_TEST_PROOF_LEDGER_SCHEMA: &str = "noble-unit-test-proof-ledger/v1";
pub const PROOF_ATTACHMENT_REPORT_SCHEMA: &str = "noble-proof-attachment-report/v1";
pub const DEFAULT_LEDGER_REL_PATH: &str = "docs/unit-test-proof-ledger.json";

const VERUS_CLAUSE_KEYWORDS: &[&str] = &[
    "requires",
    "ensures",
    "decreases",
    "invariant",
    "recommends",
    "opens_invariants",
    "no_unwind",
    "returns",
    "via",
];

/// Genuine I/O, OS, process, FS, network, VMM, live-exec, or serde boundary tokens
/// required inside `VerusCorePlusIoIntegration` tests under `tests/`.
const GENUINE_IO_BOUNDARY_TOKENS: &[&str] = &[
    "fs",
    "File",
    "OpenOptions",
    "read",
    "read_to_string",
    "write",
    "create_dir",
    "create_dir_all",
    "remove_file",
    "remove_dir_all",
    "temp_dir",
    "TempDir",
    "NamedTempFile",
    "create_private_temp_dir",
    "remove_dir_all_checked",
    "canonicalize",
    "symlink",
    "metadata",
    "symlink_metadata",
    "Command",
    "spawn",
    "output",
    "status",
    "bwrap",
    "prlimit",
    "seccomp",
    "run_capture",
    "run_status",
    "TcpListener",
    "TcpStream",
    "UdpSocket",
    "UnixListener",
    "UnixStream",
    "SocketAddr",
    "iroh",
    "cloud_hypervisor",
    "qemu",
    "kvm",
    "mmap",
    "mprotect",
    "seal_rx",
    "PROT_NONE",
    "live_exec",
    "serde_json",
    "from_str",
    "from_slice",
    "from_reader",
    "to_string",
    "to_string_pretty",
    "to_vec",
    "to_writer",
    "stdin",
    "stdout",
    "stderr",
    "current_dir",
    "current_exe",
    "env",
    "sqlite",
    "SqliteConnection",
    "run_proof_attachment_gate_cli",
    "check_proof_attachment_with_ledger",
    "check_proof_attachment",
];

// ============================================================================
// Ledger Configuration Types (Deserialize permitted ONLY on config inputs)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub enum ProofKind {
    #[serde(alias = "verus_attached")]
    VerusAttached,
    #[serde(alias = "lean_triple_kernel")]
    LeanTripleKernel,
    #[serde(alias = "verus_core_plus_io_integration")]
    VerusCorePlusIoIntegration,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MigratedTestProofEntry {
    pub original_crate: String,
    pub original_file: String,
    pub original_test_name: String,
    pub proof_kind: ProofKind,
    #[serde(default)]
    pub verus_file: Option<String>,
    #[serde(default)]
    pub verus_witness_file: Option<String>,
    #[serde(default)]
    pub verus_prod_fns: Vec<String>,
    #[serde(default)]
    pub verus_witness_fns: Vec<String>,
    #[serde(default)]
    pub prod_caller_files: Vec<String>,
    #[serde(default)]
    pub lean_file: Option<String>,
    #[serde(default)]
    pub lean_theorems: Vec<String>,
    #[serde(default)]
    pub io_integration_file: Option<String>,
    #[serde(default)]
    pub io_integration_test: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UnitTestProofLedger {
    pub schema: String,
    pub max_src_unit_tests: usize,
    pub verus_crates: Vec<String>,
    pub entries: Vec<MigratedTestProofEntry>,
}

// ============================================================================
// Verification Output Report Types (STRICTLY Serialize-only, ZERO Deserialize)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProofAttachmentFinding {
    pub code: String,
    pub path: String,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProofAttachmentReport {
    pub schema: String,
    pub status: String,
    pub actual_src_unit_tests: usize,
    pub max_src_unit_tests: usize,
    pub src_files_scanned: usize,
    pub verus_crates_audited: usize,
    pub verus_files_audited: usize,
    pub ledger_entries_verified: usize,
    pub findings: Vec<ProofAttachmentFinding>,
}

impl ProofAttachmentReport {
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty() && self.status == "pass"
    }
}

// ============================================================================
// Safe Repo Path & File Walking Helpers
// ============================================================================

fn validate_safe_rel_path(rel: &str) -> Result<&Path, String> {
    if rel.is_empty() {
        return Err("empty relative path".to_string());
    }
    let p = Path::new(rel);
    if p.is_absolute() {
        return Err(format!("absolute path forbidden: `{rel}`"));
    }
    for comp in p.components() {
        match comp {
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!("path traversal component forbidden: `{rel}`"));
            }
            Component::Normal(_) | Component::CurDir => {}
        }
    }
    Ok(p)
}

fn collect_rs_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed reading directory {}: {e}", dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|e| format!("failed reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let ft = entry
            .file_type()
            .map_err(|e| format!("failed reading file type for {}: {e}", path.display()))?;
        if ft.is_symlink() {
            continue;
        }
        if ft.is_dir() {
            collect_rs_files_recursive(&path, out)?;
        } else if ft.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Collect all `.rs` files under `crates/*/src`, `tools/*/src`, and `xtask/src`.
fn collect_all_src_rs_files(repo_root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    for top in ["crates", "tools"] {
        let parent = repo_root.join(top);
        if !parent.is_dir() {
            continue;
        }
        let mut children = Vec::new();
        for entry in fs::read_dir(&parent)
            .map_err(|e| format!("failed reading {}: {e}", parent.display()))?
        {
            let entry =
                entry.map_err(|e| format!("failed reading entry in {}: {e}", parent.display()))?;
            let path = entry.path();
            if path.is_dir() {
                children.push(path);
            }
        }
        children.sort();
        for child in children {
            let src_dir = child.join("src");
            if src_dir.is_dir() {
                collect_rs_files_recursive(&src_dir, &mut out)?;
            }
        }
    }
    let xtask_src = repo_root.join("xtask").join("src");
    if xtask_src.is_dir() {
        collect_rs_files_recursive(&xtask_src, &mut out)?;
    }
    out.sort();
    Ok(out)
}

// ============================================================================
// Pillar A: Real `syn` AST `src/` Unit-Test Counter
// ============================================================================

fn path_is_test_attr(path: &syn::Path) -> bool {
    if path.is_ident("test") {
        return true;
    }
    if path.segments.len() >= 2 {
        if let Some(last) = path.segments.last() {
            return last.ident == "test";
        }
    }
    false
}

fn meta_is_test_attr(meta: &Meta) -> bool {
    match meta {
        Meta::Path(p) => path_is_test_attr(p),
        Meta::List(list) => {
            if path_is_test_attr(&list.path) {
                return true;
            }
            if list.path.is_ident("cfg_attr") {
                let segments = split_top_level_commas(list.tokens.clone());
                for seg in segments.into_iter().skip(1) {
                    let mut ts = TokenStream::new();
                    ts.extend(seg);
                    if let Ok(nested) = syn::parse2::<Meta>(ts) {
                        if meta_is_test_attr(&nested) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        Meta::NameValue(_) => false,
    }
}

fn fn_has_test_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| meta_is_test_attr(&attr.meta))
}

struct SrcUnitTestCounter {
    count: usize,
}

impl<'ast> Visit<'ast> for SrcUnitTestCounter {
    fn visit_item_fn(&mut self, node: &'ast ItemFn) {
        if fn_has_test_attr(&node.attrs) {
            self.count += 1;
        }
        visit::visit_item_fn(self, node);
    }
}

/// Count every `#[test]` / `#[tokio::test]` / `#[cfg_attr(..., test)]` function in `source`
/// using real `syn::parse_file` AST traversal (including nested `mod`s).
pub fn count_unit_tests_in_rust_source(rel_path: &str, source: &str) -> Result<usize, String> {
    let parsed: File = syn::parse_file(source)
        .map_err(|e| format!("E_PROOF_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;
    let mut visitor = SrcUnitTestCounter { count: 0 };
    visitor.visit_file(&parsed);
    Ok(visitor.count)
}

// ============================================================================
// Pillar B: Real `syn` + `proc_macro2` Verus Function & Spec Extractor
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum FlatTok {
    Ident(String),
    Literal(String),
    Punct(char),
    Group(Delimiter, Vec<FlatTok>),
}

fn flatten_tokens(stream: TokenStream) -> Vec<FlatTok> {
    let mut out = Vec::new();
    for tt in stream {
        match tt {
            TokenTree::Ident(id) => {
                let raw = id.to_string();
                let clean = raw.strip_prefix("r#").unwrap_or(&raw).to_string();
                out.push(FlatTok::Ident(clean));
            }
            TokenTree::Literal(lit) => out.push(FlatTok::Literal(lit.to_string())),
            TokenTree::Punct(p) => out.push(FlatTok::Punct(p.as_char())),
            TokenTree::Group(g) => {
                out.push(FlatTok::Group(g.delimiter(), flatten_tokens(g.stream())));
            }
        }
    }
    out
}

fn split_top_level_commas(stream: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut parts = Vec::new();
    let mut cur = Vec::new();
    for tt in stream {
        if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
            if !cur.is_empty() {
                parts.push(cur);
                cur = Vec::new();
            }
        } else {
            cur.push(tt);
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

fn split_flat_commas(tokens: &[FlatTok]) -> Vec<Vec<FlatTok>> {
    let mut parts = Vec::new();
    let mut cur = Vec::new();
    for tok in tokens {
        if matches!(tok, FlatTok::Punct(',')) {
            if !cur.is_empty() {
                parts.push(cur);
                cur = Vec::new();
            }
        } else {
            cur.push(tok.clone());
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

fn strip_outer_parens(mut tokens: &[FlatTok]) -> &[FlatTok] {
    while tokens.len() == 1 {
        if let FlatTok::Group(Delimiter::Parenthesis, inner) = &tokens[0] {
            tokens = inner.as_slice();
        } else {
            break;
        }
    }
    tokens
}

fn split_top_level_binary_op(tokens: &[FlatTok], c1: char, c2: char) -> Option<(&[FlatTok], &[FlatTok])> {
    for i in 0..tokens.len().saturating_sub(1) {
        if matches!(tokens[i], FlatTok::Punct(a) if a == c1)
            && matches!(tokens[i + 1], FlatTok::Punct(b) if b == c2)
        {
            return Some((&tokens[..i], &tokens[i + 2..]));
        }
    }
    None
}

fn is_trivially_true_expr(raw: &[FlatTok]) -> bool {
    let tokens = strip_outer_parens(raw);
    if tokens.is_empty() {
        return true;
    }
    if tokens.len() == 1 {
        return matches!(&tokens[0], FlatTok::Ident(s) if s == "true");
    }
    if tokens.len() == 2 && matches!(tokens[0], FlatTok::Punct('!')) {
        return is_trivially_false_expr(&tokens[1..]);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '&', '&') {
        return is_trivially_true_expr(lhs) && is_trivially_true_expr(rhs);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '|', '|') {
        return is_trivially_true_expr(lhs) || is_trivially_true_expr(rhs);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '=', '=') {
        let l = strip_outer_parens(lhs);
        let r = strip_outer_parens(rhs);
        if l.len() == 1 && l == r {
            if matches!(&l[0], FlatTok::Literal(_))
                || matches!(&l[0], FlatTok::Ident(s) if s == "true" || s == "false")
            {
                return true;
            }
        }
    }
    false
}

fn is_trivially_false_expr(raw: &[FlatTok]) -> bool {
    let tokens = strip_outer_parens(raw);
    if tokens.is_empty() {
        return false;
    }
    if tokens.len() == 1 {
        return matches!(&tokens[0], FlatTok::Ident(s) if s == "false");
    }
    if tokens.len() == 2 && matches!(tokens[0], FlatTok::Punct('!')) {
        return is_trivially_true_expr(&tokens[1..]);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '&', '&') {
        return is_trivially_false_expr(lhs) || is_trivially_false_expr(rhs);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '|', '|') {
        return is_trivially_false_expr(lhs) && is_trivially_false_expr(rhs);
    }
    if let Some((lhs, rhs)) = split_top_level_binary_op(tokens, '=', '=') {
        let l = strip_outer_parens(lhs);
        let r = strip_outer_parens(rhs);
        if l.len() == 1 && r.len() == 1 {
            match (&l[0], &r[0]) {
                (FlatTok::Ident(a), FlatTok::Ident(b))
                    if (a == "true" && b == "false") || (a == "false" && b == "true") =>
                {
                    return true;
                }
                (FlatTok::Literal(a), FlatTok::Literal(b)) if a != b => {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

fn collect_idents_from_stream(stream: TokenStream, out: &mut BTreeSet<String>) {
    for tt in stream {
        match tt {
            TokenTree::Ident(id) => {
                let raw = id.to_string();
                out.insert(raw.strip_prefix("r#").unwrap_or(&raw).to_string());
            }
            TokenTree::Group(g) => collect_idents_from_stream(g.stream(), out),
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

fn collect_idents_from_flat(tokens: &[FlatTok], out: &mut BTreeSet<String>) {
    for tok in tokens {
        match tok {
            FlatTok::Ident(s) => {
                out.insert(s.clone());
            }
            FlatTok::Group(_, inner) => collect_idents_from_flat(inner, out),
            FlatTok::Literal(_) | FlatTok::Punct(_) => {}
        }
    }
}

fn stream_has_nontrivial_assertion(stream: TokenStream) -> bool {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let mut i = 0usize;
    while i < tts.len() {
        match &tts[i] {
            TokenTree::Ident(id) => {
                let raw = id.to_string();
                let name = raw.strip_prefix("r#").unwrap_or(&raw);
                match name {
                    "assert" => {
                        if let Some(TokenTree::Group(g)) = tts.get(i + 1) {
                            if g.delimiter() == Delimiter::Parenthesis {
                                let inner = flatten_tokens(g.stream());
                                if !is_trivially_true_expr(&inner) {
                                    return true;
                                }
                            }
                        } else if matches!(tts.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                        {
                            if let Some(TokenTree::Group(g)) = tts.get(i + 2) {
                                let inner = flatten_tokens(g.stream());
                                if !is_trivially_true_expr(&inner) {
                                    return true;
                                }
                            }
                        }
                    }
                    "assert_by" | "assert_by_compute" | "assert_by_nonlinear"
                    | "assert_forall_by" | "assert_bit_vector" | "assert_nonlinear_by" => {
                        if let Some(TokenTree::Group(g)) = tts.get(i + 1) {
                            let inner = flatten_tokens(g.stream());
                            if !inner.is_empty() && !is_trivially_true_expr(&inner) {
                                return true;
                            }
                        }
                    }
                    "assert_eq" | "assert_ne" => {
                        if matches!(tts.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                        {
                            if let Some(TokenTree::Group(g)) = tts.get(i + 2) {
                                let inner = flatten_tokens(g.stream());
                                if !inner.is_empty() {
                                    return true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            TokenTree::Group(g) => {
                if stream_has_nontrivial_assertion(g.stream()) {
                    return true;
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        i += 1;
    }
    false
}

#[derive(Clone, Debug)]
struct ExtractedVerusFn {
    name: String,
    qualified_name: Option<String>,
    is_proof_fn: bool,
    is_spec_fn: bool,
    is_verus_ghost_gated: bool,
    returns_unit: bool,
    requires_clauses: Vec<Vec<FlatTok>>,
    ensures_clauses: Vec<Vec<FlatTok>>,
    referenced_idents: BTreeSet<String>,
    body_has_nontrivial_assert: bool,
}

fn return_type_is_unit(output: &ReturnType) -> bool {
    match output {
        ReturnType::Default => true,
        ReturnType::Type(_, ty) => matches!(ty.as_ref(), Type::Tuple(t) if t.elems.is_empty()),
    }
}

fn verus_header_returns_unit(header_flat: &[FlatTok]) -> bool {
    // Find the first `->` before any Verus clause keyword or `where`.
    let mut i = 0usize;
    while i < header_flat.len() {
        if let FlatTok::Ident(s) = &header_flat[i] {
            if s == "where" || VERUS_CLAUSE_KEYWORDS.contains(&s.as_str()) {
                return true;
            }
        }
        if matches!(header_flat[i], FlatTok::Punct('-'))
            && matches!(header_flat.get(i + 1), Some(FlatTok::Punct('>')))
        {
            if let Some(FlatTok::Group(Delimiter::Parenthesis, inner)) = header_flat.get(i + 2) {
                if inner.is_empty() {
                    return true;
                }
            }
            return false;
        }
        i += 1;
    }
    true
}

fn parse_verus_clauses_from_flat(tokens: &[FlatTok]) -> (Vec<Vec<FlatTok>>, Vec<Vec<FlatTok>>) {
    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();

    // Skip optional `res =>` or `with ... =>` prefix inside `verus_spec(...)`
    let mut idx = 0usize;
    while idx < tokens.len() {
        if let FlatTok::Ident(s) = &tokens[idx] {
            if VERUS_CLAUSE_KEYWORDS.contains(&s.as_str()) {
                break;
            }
        }
        idx += 1;
    }

    while idx < tokens.len() {
        let kw = match &tokens[idx] {
            FlatTok::Ident(s) if VERUS_CLAUSE_KEYWORDS.contains(&s.as_str()) => s.as_str(),
            _ => {
                idx += 1;
                continue;
            }
        };
        let body_start = idx + 1;
        let mut body_end = body_start;
        while body_end < tokens.len() {
            if let FlatTok::Ident(s) = &tokens[body_end] {
                if VERUS_CLAUSE_KEYWORDS.contains(&s.as_str()) {
                    break;
                }
            }
            body_end += 1;
        }
        let body_slice = &tokens[body_start..body_end];
        if kw == "requires" {
            requires_clauses.extend(split_flat_commas(body_slice));
        } else if kw == "ensures" {
            ensures_clauses.extend(split_flat_commas(body_slice));
        }
        idx = body_end;
    }

    (requires_clauses, ensures_clauses)
}

fn attrs_has_verus_keep_ghost(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let flat = flatten_tokens(attr.meta.to_token_stream());
            let mut idents = BTreeSet::new();
            collect_idents_from_flat(&flat, &mut idents);
            if idents.contains("verus_keep_ghost") && !idents.contains("not") {
                return true;
            }
        }
    }
    false
}

fn attrs_is_cfg_test(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let flat = flatten_tokens(attr.meta.to_token_stream());
            let mut idents = BTreeSet::new();
            collect_idents_from_flat(&flat, &mut idents);
            if idents.contains("test") && !idents.contains("not") {
                return true;
            }
        }
    }
    false
}

fn extract_verus_spec_clauses_from_attrs(attrs: &[Attribute]) -> (Vec<Vec<FlatTok>>, Vec<Vec<FlatTok>>) {
    let mut reqs = Vec::new();
    let mut enss = Vec::new();
    for attr in attrs {
        if attr.path().is_ident("verus_spec") {
            if let Meta::List(list) = &attr.meta {
                let flat = flatten_tokens(list.tokens.clone());
                let (r, e) = parse_verus_clauses_from_flat(&flat);
                reqs.extend(r);
                enss.extend(e);
            }
        } else if attr.path().is_ident("cfg_attr") {
            if let Meta::List(list) = &attr.meta {
                let segs = split_top_level_commas(list.tokens.clone());
                for seg in segs.into_iter().skip(1) {
                    if let Some(TokenTree::Ident(id)) = seg.first() {
                        if id == "verus_spec" {
                            if let Some(TokenTree::Group(g)) = seg.get(1) {
                                if g.delimiter() == Delimiter::Parenthesis {
                                    let flat = flatten_tokens(g.stream());
                                    let (r, e) = parse_verus_clauses_from_flat(&flat);
                                    reqs.extend(r);
                                    enss.extend(e);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (reqs, enss)
}

fn impl_self_type_name(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|seg| seg.ident.to_string())
    } else {
        None
    }
}

fn extract_fns_from_verus_macro_tokens(
    stream: TokenStream,
    enclosing_ghost: bool,
    enclosing_type: Option<&str>,
    out: &mut Vec<ExtractedVerusFn>,
) {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let len = tts.len();
    let mut i = 0usize;

    while i < len {
        // Track preceding attributes (`#[...]`) and modifiers (`proof`, `spec`, `exec`, `pub`, etc.)
        let mut item_ghost = enclosing_ghost;
        let mut is_proof = false;
        let mut is_spec = false;
        let mut attr_reqs = Vec::new();
        let mut attr_enss = Vec::new();

        // Consume attributes & leading modifiers before `fn`, `impl`, or `mod`
        let start_i = i;
        let mut matched_item = false;

        loop {
            if i >= len {
                break;
            }
            match &tts[i] {
                TokenTree::Punct(p) if p.as_char() == '#' => {
                    let bracket_idx = if matches!(tts.get(i + 1), Some(TokenTree::Punct(p2)) if p2.as_char() == '!')
                    {
                        i + 2
                    } else {
                        i + 1
                    };
                    if let Some(TokenTree::Group(g)) = tts.get(bracket_idx) {
                        if g.delimiter() == Delimiter::Bracket {
                            let flat = flatten_tokens(g.stream());
                            let mut idents = BTreeSet::new();
                            collect_idents_from_flat(&flat, &mut idents);
                            if idents.contains("cfg")
                                && idents.contains("verus_keep_ghost")
                                && !idents.contains("not")
                            {
                                item_ghost = true;
                            }
                            if idents.contains("verus_spec") {
                                // Scan inside attribute tokens for `verus_spec(...)`
                                let attr_tts: Vec<TokenTree> = g.stream().into_iter().collect();
                                for k in 0..attr_tts.len() {
                                    if matches!(&attr_tts[k], TokenTree::Ident(id) if id == "verus_spec")
                                    {
                                        if let Some(TokenTree::Group(vg)) = attr_tts.get(k + 1) {
                                            let vflat = flatten_tokens(vg.stream());
                                            let (r, e) = parse_verus_clauses_from_flat(&vflat);
                                            attr_reqs.extend(r);
                                            attr_enss.extend(e);
                                        }
                                    }
                                }
                            }
                            i = bracket_idx + 1;
                            continue;
                        }
                    }
                    break;
                }
                TokenTree::Ident(id) => {
                    let raw = id.to_string();
                    let word = raw.strip_prefix("r#").unwrap_or(&raw);
                    match word {
                        "pub" => {
                            i += 1;
                            if matches!(tts.get(i), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                            {
                                i += 1;
                            }
                            continue;
                        }
                        "broadcast" | "open" | "closed" | "uninterp" | "exec" | "const"
                        | "async" | "default" | "tracked" | "ghost" => {
                            i += 1;
                            continue;
                        }
                        "proof" => {
                            is_proof = true;
                            i += 1;
                            continue;
                        }
                        "spec" => {
                            is_spec = true;
                            i += 1;
                            continue;
                        }
                        "fn" => {
                            matched_item = true;
                            i += 1;
                            if let Some(TokenTree::Ident(fn_id)) = tts.get(i) {
                                let fn_raw = fn_id.to_string();
                                let fn_name = fn_raw.strip_prefix("r#").unwrap_or(&fn_raw).to_string();
                                i += 1;
                                // Collect header tokens up to the body `{ ... }` or `;`
                                let mut header_ts = TokenStream::new();
                                let mut body_stream = TokenStream::new();
                                while i < len {
                                    match &tts[i] {
                                        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                                            body_stream = g.stream();
                                            i += 1;
                                            break;
                                        }
                                        TokenTree::Punct(p) if p.as_char() == ';' => {
                                            i += 1;
                                            break;
                                        }
                                        other => {
                                            header_ts.extend(std::iter::once(other.clone()));
                                            i += 1;
                                        }
                                    }
                                }
                                let header_flat = flatten_tokens(header_ts.clone());
                                let returns_unit = verus_header_returns_unit(&header_flat);
                                let (mut reqs, mut enss) = parse_verus_clauses_from_flat(&header_flat);
                                reqs.extend(attr_reqs);
                                enss.extend(attr_enss);

                                let mut referenced_idents = BTreeSet::new();
                                collect_idents_from_stream(header_ts, &mut referenced_idents);
                                collect_idents_from_stream(body_stream.clone(), &mut referenced_idents);
                                let body_has_nontrivial_assert =
                                    stream_has_nontrivial_assertion(body_stream);

                                let qualified_name = enclosing_type
                                    .map(|ty_name| format!("{ty_name}::{fn_name}"));
                                out.push(ExtractedVerusFn {
                                    name: fn_name,
                                    qualified_name,
                                    is_proof_fn: is_proof,
                                    is_spec_fn: is_spec,
                                    is_verus_ghost_gated: item_ghost || is_proof,
                                    returns_unit,
                                    requires_clauses: reqs,
                                    ensures_clauses: enss,
                                    referenced_idents,
                                    body_has_nontrivial_assert,
                                });
                            }
                            break;
                        }
                        "impl" => {
                            matched_item = true;
                            i += 1;
                            // Capture last ident before `{` as impl type name
                            let mut last_ty_ident: Option<String> = None;
                            while i < len {
                                match &tts[i] {
                                    TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                                        extract_fns_from_verus_macro_tokens(
                                            g.stream(),
                                            item_ghost,
                                            last_ty_ident.as_deref(),
                                            out,
                                        );
                                        i += 1;
                                        break;
                                    }
                                    TokenTree::Ident(ty_id) => {
                                        let s = ty_id.to_string();
                                        if s != "for" && s != "where" {
                                            last_ty_ident = Some(s);
                                        }
                                        i += 1;
                                    }
                                    _ => {
                                        i += 1;
                                    }
                                }
                            }
                            break;
                        }
                        "mod" => {
                            matched_item = true;
                            i += 1;
                            if let Some(TokenTree::Ident(_)) = tts.get(i) {
                                i += 1;
                            }
                            if let Some(TokenTree::Group(g)) = tts.get(i) {
                                if g.delimiter() == Delimiter::Brace {
                                    extract_fns_from_verus_macro_tokens(
                                        g.stream(),
                                        item_ghost,
                                        None,
                                        out,
                                    );
                                    i += 1;
                                }
                            }
                            break;
                        }
                        _ => break,
                    }
                }
                _ => break,
            }
        }

        if !matched_item {
            if i == start_i {
                i += 1;
            }
        }
    }
}

fn extract_fns_from_items(
    items: &[Item],
    enclosing_ghost: bool,
    out: &mut Vec<ExtractedVerusFn>,
) {
    for item in items {
        match item {
            Item::Fn(item_fn) => {
                if attrs_is_cfg_test(&item_fn.attrs) {
                    continue;
                }
                let is_ghost = enclosing_ghost || attrs_has_verus_keep_ghost(&item_fn.attrs);
                let (reqs, enss) = extract_verus_spec_clauses_from_attrs(&item_fn.attrs);
                let mut referenced_idents = BTreeSet::new();
                for clause in &reqs {
                    collect_idents_from_flat(clause, &mut referenced_idents);
                }
                for clause in &enss {
                    collect_idents_from_flat(clause, &mut referenced_idents);
                }
                let body_stream = item_fn.block.to_token_stream();
                collect_idents_from_stream(body_stream.clone(), &mut referenced_idents);
                let body_has_nontrivial_assert = stream_has_nontrivial_assertion(body_stream);
                out.push(ExtractedVerusFn {
                    name: item_fn.sig.ident.to_string(),
                    qualified_name: None,
                    is_proof_fn: false,
                    is_spec_fn: false,
                    is_verus_ghost_gated: is_ghost,
                    returns_unit: return_type_is_unit(&item_fn.sig.output),
                    requires_clauses: reqs,
                    ensures_clauses: enss,
                    referenced_idents,
                    body_has_nontrivial_assert,
                });
            }
            Item::Impl(item_impl) => {
                if attrs_is_cfg_test(&item_impl.attrs) {
                    continue;
                }
                let impl_ghost = enclosing_ghost || attrs_has_verus_keep_ghost(&item_impl.attrs);
                let ty_name = impl_self_type_name(&item_impl.self_ty);
                for impl_item in &item_impl.items {
                    if let ImplItem::Fn(m) = impl_item {
                        if attrs_is_cfg_test(&m.attrs) {
                            continue;
                        }
                        let is_ghost = impl_ghost || attrs_has_verus_keep_ghost(&m.attrs);
                        let (reqs, enss) = extract_verus_spec_clauses_from_attrs(&m.attrs);
                        let mut referenced_idents = BTreeSet::new();
                        for clause in &reqs {
                            collect_idents_from_flat(clause, &mut referenced_idents);
                        }
                        for clause in &enss {
                            collect_idents_from_flat(clause, &mut referenced_idents);
                        }
                        let body_stream = m.block.to_token_stream();
                        collect_idents_from_stream(body_stream.clone(), &mut referenced_idents);
                        let body_has_nontrivial_assert =
                            stream_has_nontrivial_assertion(body_stream);
                        let fn_name = m.sig.ident.to_string();
                        let qualified_name =
                            ty_name.as_ref().map(|t| format!("{t}::{fn_name}"));
                        out.push(ExtractedVerusFn {
                            name: fn_name,
                            qualified_name,
                            is_proof_fn: false,
                            is_spec_fn: false,
                            is_verus_ghost_gated: is_ghost,
                            returns_unit: return_type_is_unit(&m.sig.output),
                            requires_clauses: reqs,
                            ensures_clauses: enss,
                            referenced_idents,
                            body_has_nontrivial_assert,
                        });
                    }
                }
            }
            Item::Mod(item_mod) => {
                if attrs_is_cfg_test(&item_mod.attrs) {
                    continue;
                }
                if let Some((_, mod_items)) = &item_mod.content {
                    let mod_ghost =
                        enclosing_ghost || attrs_has_verus_keep_ghost(&item_mod.attrs);
                    extract_fns_from_items(mod_items, mod_ghost, out);
                }
            }
            Item::Macro(item_macro) => {
                if attrs_is_cfg_test(&item_macro.attrs) {
                    continue;
                }
                let is_verus_mac = item_macro
                    .mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|seg| seg.ident == "verus" || seg.ident == "verus_");
                if is_verus_mac {
                    let mac_ghost =
                        enclosing_ghost || attrs_has_verus_keep_ghost(&item_macro.attrs);
                    extract_fns_from_verus_macro_tokens(
                        item_macro.mac.tokens.clone(),
                        mac_ghost,
                        None,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

fn extract_verus_file_fns(rel_path: &str, source: &str) -> Result<Vec<ExtractedVerusFn>, String> {
    let parsed: File = syn::parse_file(source)
        .map_err(|e| format!("E_PROOF_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;
    let mut out = Vec::new();
    extract_fns_from_items(&parsed.items, false, &mut out);
    Ok(out)
}

fn find_extracted_fn<'a>(
    fns: &'a [ExtractedVerusFn],
    target: &str,
) -> Option<&'a ExtractedVerusFn> {
    if let Some(exact) = fns
        .iter()
        .find(|f| f.qualified_name.as_deref() == Some(target) || f.name == target)
    {
        return Some(exact);
    }
    let short = target.rsplit("::").next().unwrap_or(target);
    fns.iter().find(|f| f.name == short)
}

/// Public helper for `tcb_rule_ledger`: returns `true` iff `fn_name` is a real
/// Verus `proof fn` or `#[cfg(verus_keep_ghost)]` witness function in `rel_path`
/// whose source passes `verus_ast_gate::audit_single_source_hygiene` with ZERO
/// forbidden bypass tokens and ZERO cfg bypasses, and has a non-vacuous spec or
/// non-trivial assertion.
pub fn is_verified_verus_witness_in_file(rel_path: &str, content: &str, fn_name: &str) -> bool {
    if !rel_path.ends_with(".rs") || fn_name.is_empty() {
        return false;
    }
    let is_crate_root = rel_path.ends_with("/src/lib.rs");
    let Ok(hygiene) = audit_single_source_hygiene(rel_path, content, is_crate_root) else {
        return false;
    };
    if !hygiene.forbidden_token_findings.is_empty() || !hygiene.cfg_bypass_findings.is_empty() {
        return false;
    }
    let Ok(fns) = extract_verus_file_fns(rel_path, content) else {
        return false;
    };
    let Some(f) = find_extracted_fn(&fns, fn_name) else {
        return false;
    };
    let is_dedicated_verus_witness_file = (rel_path.starts_with("crates/noble-pcc-core/src/unit_proofs_")
        || rel_path.starts_with("crates/noble-verified-cores/src/"))
        && content.contains("verus!");
    if !(f.is_proof_fn || f.is_verus_ghost_gated || is_dedicated_verus_witness_file) {
        return false;
    }
    if f.requires_clauses
        .iter()
        .any(|c| is_trivially_false_expr(c))
    {
        return false;
    }
    let has_nontrivial_ensures = f
        .ensures_clauses
        .iter()
        .any(|c| !is_trivially_true_expr(c));
    let (_, transitive_assert) = collect_intra_file_witness_closure(f, &fns);
    has_nontrivial_ensures || transitive_assert
}

// ============================================================================
// Pillar C: Non-Test Production Caller AST Call-Site Analyzer
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct ProdCallSite {
    fn_name: String,
    in_debug_assert: bool,
    all_args_constant: bool,
    result_ignored: bool,
}

fn strip_raw_ident(raw: &str) -> &str {
    raw.strip_prefix("r#").unwrap_or(raw)
}

fn ident_is_all_caps_const(ident: &str) -> bool {
    let s = strip_raw_ident(ident);
    !s.is_empty()
        && s.chars().any(|c| c.is_ascii_uppercase())
        && s.chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

fn path_is_const_or_unit_variant(path: &syn::Path) -> bool {
    let Some(last) = path.segments.last() else {
        return false;
    };
    let last_str = last.ident.to_string();
    let clean = strip_raw_ident(&last_str);
    if ident_is_all_caps_const(clean) {
        return true;
    }
    if path.segments.len() == 1 && clean == "None" {
        return true;
    }
    false
}

fn is_const_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Paren(p) => is_const_expr(&p.expr),
        Expr::Group(g) => is_const_expr(&g.expr),
        Expr::Unary(u) => is_const_expr(&u.expr),
        Expr::Cast(c) => is_const_expr(&c.expr),
        Expr::Reference(r) => is_const_expr(&r.expr),
        Expr::Binary(b) => is_const_expr(&b.left) && is_const_expr(&b.right),
        Expr::Array(a) => a.elems.iter().all(is_const_expr),
        Expr::Repeat(r) => is_const_expr(&r.expr) && is_const_expr(&r.len),
        Expr::Tuple(t) => t.elems.iter().all(is_const_expr),
        Expr::Range(r) => {
            r.start.as_deref().is_none_or(is_const_expr)
                && r.end.as_deref().is_none_or(is_const_expr)
        }
        Expr::Path(ep) => path_is_const_or_unit_variant(&ep.path),
        Expr::Struct(st) => {
            st.rest.is_none() && st.fields.iter().all(|f| is_const_expr(&f.expr))
        }
        Expr::Call(call) => {
            let is_ctor = match call.func.as_ref() {
                Expr::Path(ep) => ep.path.segments.last().is_some_and(|seg| {
                    let s = seg.ident.to_string();
                    strip_raw_ident(&s)
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_uppercase())
                }),
                _ => false,
            };
            is_ctor && call.args.iter().all(is_const_expr)
        }
        Expr::Block(b) => {
            if b.block.stmts.len() == 1 {
                if let Stmt::Expr(inner, None) = &b.block.stmts[0] {
                    return is_const_expr(inner);
                }
            }
            false
        }
        Expr::Macro(em) => {
            let mac_name = em
                .mac
                .path
                .segments
                .last()
                .map(|seg| seg.ident.to_string())
                .unwrap_or_default();
            if mac_name == "vec" {
                let parts = split_top_level_commas(em.mac.tokens.clone());
                if parts.is_empty() {
                    return true;
                }
                parts.into_iter().all(|part| {
                    let mut ts = TokenStream::new();
                    ts.extend(part);
                    syn::parse2::<Expr>(ts).is_ok_and(|e| is_const_expr(&e))
                })
            } else {
                false
            }
        }
        _ => false,
    }
}

fn callee_short_name(func: &Expr) -> Option<String> {
    match func {
        Expr::Paren(p) => callee_short_name(&p.expr),
        Expr::Group(g) => callee_short_name(&g.expr),
        Expr::Path(ep) => ep
            .path
            .segments
            .last()
            .map(|seg| strip_raw_ident(&seg.ident.to_string()).to_string()),
        _ => None,
    }
}

fn callee_is_drop(func: &Expr) -> bool {
    match func {
        Expr::Paren(p) => callee_is_drop(&p.expr),
        Expr::Group(g) => callee_is_drop(&g.expr),
        Expr::Path(ep) => {
            let segs: Vec<String> = ep
                .path
                .segments
                .iter()
                .map(|s| strip_raw_ident(&s.ident.to_string()).to_string())
                .collect();
            segs.as_slice() == ["drop"]
                || segs.as_slice() == ["mem", "drop"]
                || segs.as_slice() == ["std", "mem", "drop"]
                || segs.as_slice() == ["core", "mem", "drop"]
        }
        _ => false,
    }
}

fn pat_is_wildcard(pat: &Pat) -> bool {
    match pat {
        Pat::Wild(_) => true,
        Pat::Type(pt) => pat_is_wildcard(&pt.pat),
        Pat::Paren(pp) => pat_is_wildcard(&pp.pat),
        Pat::Reference(pr) => pat_is_wildcard(&pr.pat),
        Pat::Tuple(pt) => pt.elems.iter().all(pat_is_wildcard),
        _ => false,
    }
}

fn collect_pat_bound_idents(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Ident(pi) => {
            out.insert(strip_raw_ident(&pi.ident.to_string()).to_string());
            if let Some((_, sub)) = &pi.subpat {
                collect_pat_bound_idents(sub, out);
            }
        }
        Pat::Type(pt) => collect_pat_bound_idents(&pt.pat, out),
        Pat::Paren(pp) => collect_pat_bound_idents(&pp.pat, out),
        Pat::Reference(pr) => collect_pat_bound_idents(&pr.pat, out),
        Pat::Tuple(pt) => {
            for elem in &pt.elems {
                collect_pat_bound_idents(elem, out);
            }
        }
        Pat::TupleStruct(pts) => {
            for elem in &pts.elems {
                collect_pat_bound_idents(elem, out);
            }
        }
        Pat::Struct(ps) => {
            for fp in &ps.fields {
                collect_pat_bound_idents(&fp.pat, out);
            }
        }
        Pat::Slice(ps) => {
            for elem in &ps.elems {
                collect_pat_bound_idents(elem, out);
            }
        }
        Pat::Or(po) => {
            for case in &po.cases {
                collect_pat_bound_idents(case, out);
            }
        }
        _ => {}
    }
}

fn method_enforces_result(name: &str) -> bool {
    matches!(name, "unwrap" | "expect" | "unwrap_err" | "expect_err")
}

fn method_is_pure_observer_or_combinator(name: &str) -> bool {
    matches!(
        name,
        "is_ok"
            | "is_err"
            | "is_some"
            | "is_none"
            | "ok"
            | "err"
            | "map"
            | "map_err"
            | "and_then"
            | "or_else"
            | "as_ref"
            | "as_mut"
            | "as_deref"
            | "cloned"
            | "copied"
            | "unwrap_or"
            | "unwrap_or_default"
            | "unwrap_or_else"
            | "into"
            | "to_owned"
            | "to_string"
            | "inspect"
            | "inspect_err"
    )
}

fn collect_debug_assert_fallback_calls(stream: TokenStream, out: &mut BTreeSet<String>) {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    for i in 0..tts.len() {
        match &tts[i] {
            TokenTree::Ident(id) => {
                if let Some(TokenTree::Group(g)) = tts.get(i + 1) {
                    if g.delimiter() == Delimiter::Parenthesis {
                        let raw = id.to_string();
                        out.insert(strip_raw_ident(&raw).to_string());
                    }
                }
            }
            TokenTree::Group(g) => {
                collect_debug_assert_fallback_calls(g.stream(), out);
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

struct ProdCallCollector {
    calls: Vec<ProdCallSite>,
}

impl ProdCallCollector {
    fn walk_items(&mut self, items: &[Item]) {
        for item in items {
            self.walk_item(item);
        }
    }

    fn walk_item(&mut self, item: &Item) {
        match item {
            Item::Use(_) => {
                // Deliberately ignore `use` statements: an unused import MUST NOT satisfy
                // production attachment (`E_PROOF_UNATTACHED_TO_PROD`).
            }
            Item::Mod(m) => {
                if attrs_is_cfg_test(&m.attrs) {
                    return;
                }
                if let Some((_, sub_items)) = &m.content {
                    self.walk_items(sub_items);
                }
            }
            Item::Fn(f) => {
                if attrs_is_cfg_test(&f.attrs) || fn_has_test_attr(&f.attrs) {
                    return;
                }
                let returns_value = !matches!(f.sig.output, ReturnType::Default);
                self.walk_block(&f.block, returns_value, false);
            }
            Item::Impl(imp) => {
                if attrs_is_cfg_test(&imp.attrs) {
                    return;
                }
                for impl_item in &imp.items {
                    match impl_item {
                        ImplItem::Fn(m) => {
                            if attrs_is_cfg_test(&m.attrs) || fn_has_test_attr(&m.attrs) {
                                continue;
                            }
                            let returns_value = !matches!(m.sig.output, ReturnType::Default);
                            self.walk_block(&m.block, returns_value, false);
                        }
                        ImplItem::Const(c) => {
                            if attrs_is_cfg_test(&c.attrs) {
                                continue;
                            }
                            self.walk_expr(&c.expr, true, false);
                        }
                        ImplItem::Macro(m) => {
                            if attrs_is_cfg_test(&m.attrs) {
                                continue;
                            }
                            self.walk_macro(&m.mac, false, false);
                        }
                        ImplItem::Type(_) | ImplItem::Verbatim(_) => {}
                        _ => {}
                    }
                }
            }
            Item::Trait(tr) => {
                if attrs_is_cfg_test(&tr.attrs) {
                    return;
                }
                for ti in &tr.items {
                    if let syn::TraitItem::Fn(m) = ti {
                        if attrs_is_cfg_test(&m.attrs) || fn_has_test_attr(&m.attrs) {
                            continue;
                        }
                        if let Some(block) = &m.default {
                            let returns_value = !matches!(m.sig.output, ReturnType::Default);
                            self.walk_block(block, returns_value, false);
                        }
                    }
                }
            }
            Item::Const(c) => {
                if attrs_is_cfg_test(&c.attrs) {
                    return;
                }
                self.walk_expr(&c.expr, true, false);
            }
            Item::Static(s) => {
                if attrs_is_cfg_test(&s.attrs) {
                    return;
                }
                self.walk_expr(&s.expr, true, false);
            }
            Item::Macro(m) => {
                if attrs_is_cfg_test(&m.attrs) {
                    return;
                }
                self.walk_macro(&m.mac, false, false);
            }
            _ => {}
        }
    }

    fn walk_block(&mut self, block: &Block, block_value_used: bool, in_debug_assert: bool) {
        let stmts = &block.stmts;
        for (idx, stmt) in stmts.iter().enumerate() {
            match stmt {
                Stmt::Local(local) => {
                    if attrs_is_cfg_test(&local.attrs) {
                        continue;
                    }
                    if let Some(init) = &local.init {
                        let init_used = if init.diverge.is_some() {
                            // `let Ok(v) = call(x) else { return ...; };` enforces Result in control flow
                            true
                        } else if pat_is_wildcard(&local.pat) {
                            // `let _ = call(x);` discards result unless `?` wraps the call
                            false
                        } else {
                            let mut bound = BTreeSet::new();
                            collect_pat_bound_idents(&local.pat, &mut bound);
                            if bound.is_empty() {
                                false
                            } else {
                                let mut rest_idents = BTreeSet::new();
                                for later in &stmts[idx + 1..] {
                                    collect_idents_from_stream(
                                        later.to_token_stream(),
                                        &mut rest_idents,
                                    );
                                }
                                bound.iter().any(|b| rest_idents.contains(b))
                            }
                        };
                        self.walk_expr(&init.expr, init_used, in_debug_assert);
                        if let Some((_, diverge_expr)) = &init.diverge {
                            self.walk_expr(diverge_expr, false, in_debug_assert);
                        }
                    }
                }
                Stmt::Item(item) => {
                    self.walk_item(item);
                }
                Stmt::Expr(expr, semi) => {
                    let expr_used = if semi.is_some() {
                        false
                    } else {
                        block_value_used
                    };
                    self.walk_expr(expr, expr_used, in_debug_assert);
                }
                Stmt::Macro(sm) => {
                    if attrs_is_cfg_test(&sm.attrs) {
                        continue;
                    }
                    let expr_used = if sm.semi_token.is_some() {
                        false
                    } else {
                        block_value_used
                    };
                    self.walk_macro(&sm.mac, expr_used, in_debug_assert);
                }
            }
        }
    }

    fn walk_macro(&mut self, mac: &Macro, value_used: bool, enclosing_debug_assert: bool) {
        let mac_name = mac
            .path
            .segments
            .last()
            .map(|seg| strip_raw_ident(&seg.ident.to_string()).to_string())
            .unwrap_or_default();

        let is_debug_assert = enclosing_debug_assert
            || matches!(
                mac_name.as_str(),
                "debug_assert" | "debug_assert_eq" | "debug_assert_ne"
            );

        let macro_arg_used = if is_debug_assert {
            true
        } else if matches!(
            mac_name.as_str(),
            "assert" | "assert_eq" | "assert_ne" | "ensure"
        ) {
            true
        } else if matches!(
            mac_name.as_str(),
            "println"
                | "eprintln"
                | "print"
                | "eprint"
                | "dbg"
                | "trace"
                | "debug"
                | "info"
                | "warn"
                | "error"
        ) {
            false
        } else {
            value_used
        };

        let calls_before = self.calls.len();
        let parts = split_top_level_commas(mac.tokens.clone());
        for part in parts {
            let mut ts = TokenStream::new();
            ts.extend(part);
            if let Ok(expr) = syn::parse2::<Expr>(ts.clone()) {
                self.walk_expr(&expr, macro_arg_used, is_debug_assert);
            } else if let Ok(block) = syn::parse2::<Block>(ts) {
                self.walk_block(&block, macro_arg_used, is_debug_assert);
            }
        }

        if is_debug_assert {
            // Uncheatable fallback: ensure any call-shaped `<ident>(...)` inside `debug_assert*!`
            // is flagged even if custom macro syntax did not parse as a standard `syn::Expr`.
            let captured: BTreeSet<String> = self.calls[calls_before..]
                .iter()
                .map(|c| c.fn_name.clone())
                .collect();
            let mut fallback_calls = BTreeSet::new();
            collect_debug_assert_fallback_calls(mac.tokens.clone(), &mut fallback_calls);
            for fn_name in fallback_calls {
                if !captured.contains(&fn_name) {
                    self.calls.push(ProdCallSite {
                        fn_name,
                        in_debug_assert: true,
                        all_args_constant: false,
                        result_ignored: false,
                    });
                }
            }
        }
    }

    fn walk_expr(&mut self, expr: &Expr, value_used: bool, in_debug_assert: bool) {
        match expr {
            Expr::Call(call) => {
                if attrs_is_cfg_test(&call.attrs) {
                    return;
                }
                if callee_is_drop(&call.func) {
                    for arg in &call.args {
                        self.walk_expr(arg, false, in_debug_assert);
                    }
                    return;
                }
                if let Some(fn_name) = callee_short_name(&call.func) {
                    let all_args_constant = call.args.iter().all(is_const_expr);
                    self.calls.push(ProdCallSite {
                        fn_name,
                        in_debug_assert,
                        all_args_constant,
                        result_ignored: !value_used,
                    });
                }
                self.walk_expr(&call.func, true, in_debug_assert);
                for arg in &call.args {
                    self.walk_expr(arg, true, in_debug_assert);
                }
            }
            Expr::MethodCall(mc) => {
                if attrs_is_cfg_test(&mc.attrs) {
                    return;
                }
                let method_name = strip_raw_ident(&mc.method.to_string()).to_string();
                let all_args_constant =
                    is_const_expr(&mc.receiver) && mc.args.iter().all(is_const_expr);
                let enforces = method_enforces_result(&method_name);
                self.calls.push(ProdCallSite {
                    fn_name: method_name.clone(),
                    in_debug_assert,
                    all_args_constant,
                    result_ignored: !value_used && !enforces,
                });
                let receiver_used = if enforces {
                    true
                } else if method_is_pure_observer_or_combinator(&method_name) {
                    value_used
                } else {
                    true
                };
                self.walk_expr(&mc.receiver, receiver_used, in_debug_assert);
                for arg in &mc.args {
                    self.walk_expr(arg, true, in_debug_assert);
                }
            }
            Expr::Try(t) => {
                if attrs_is_cfg_test(&t.attrs) {
                    return;
                }
                // `?` enforces `Err` / `None` in fail-closed control flow!
                self.walk_expr(&t.expr, true, in_debug_assert);
            }
            Expr::Macro(em) => {
                if attrs_is_cfg_test(&em.attrs) {
                    return;
                }
                self.walk_macro(&em.mac, value_used, in_debug_assert);
            }
            Expr::Block(b) => {
                if attrs_is_cfg_test(&b.attrs) {
                    return;
                }
                self.walk_block(&b.block, value_used, in_debug_assert);
            }
            Expr::Unsafe(u) => {
                if attrs_is_cfg_test(&u.attrs) {
                    return;
                }
                self.walk_block(&u.block, value_used, in_debug_assert);
            }
            Expr::Async(a) => {
                if attrs_is_cfg_test(&a.attrs) {
                    return;
                }
                self.walk_block(&a.block, value_used, in_debug_assert);
            }
            Expr::TryBlock(tb) => {
                if attrs_is_cfg_test(&tb.attrs) {
                    return;
                }
                self.walk_block(&tb.block, value_used, in_debug_assert);
            }
            Expr::If(eif) => {
                if attrs_is_cfg_test(&eif.attrs) {
                    return;
                }
                self.walk_expr(&eif.cond, true, in_debug_assert);
                self.walk_block(&eif.then_branch, value_used, in_debug_assert);
                if let Some((_, else_expr)) = &eif.else_branch {
                    self.walk_expr(else_expr, value_used, in_debug_assert);
                }
            }
            Expr::Let(elet) => {
                if attrs_is_cfg_test(&elet.attrs) {
                    return;
                }
                let scrutinee_used = !pat_is_wildcard(&elet.pat);
                self.walk_expr(&elet.expr, scrutinee_used, in_debug_assert);
            }
            Expr::Match(m) => {
                if attrs_is_cfg_test(&m.attrs) {
                    return;
                }
                let ignores_scrutinee =
                    m.arms.len() == 1 && pat_is_wildcard(&m.arms[0].pat);
                self.walk_expr(&m.expr, !ignores_scrutinee, in_debug_assert);
                for arm in &m.arms {
                    if attrs_is_cfg_test(&arm.attrs) {
                        continue;
                    }
                    self.walk_expr(&arm.body, value_used, in_debug_assert);
                }
            }
            Expr::While(w) => {
                if attrs_is_cfg_test(&w.attrs) {
                    return;
                }
                self.walk_expr(&w.cond, true, in_debug_assert);
                self.walk_block(&w.body, false, in_debug_assert);
            }
            Expr::ForLoop(fl) => {
                if attrs_is_cfg_test(&fl.attrs) {
                    return;
                }
                self.walk_expr(&fl.expr, true, in_debug_assert);
                self.walk_block(&fl.body, false, in_debug_assert);
            }
            Expr::Loop(lp) => {
                if attrs_is_cfg_test(&lp.attrs) {
                    return;
                }
                self.walk_block(&lp.body, false, in_debug_assert);
            }
            Expr::Return(ret) => {
                if attrs_is_cfg_test(&ret.attrs) {
                    return;
                }
                if let Some(e) = &ret.expr {
                    self.walk_expr(e, true, in_debug_assert);
                }
            }
            Expr::Break(brk) => {
                if attrs_is_cfg_test(&brk.attrs) {
                    return;
                }
                if let Some(e) = &brk.expr {
                    self.walk_expr(e, true, in_debug_assert);
                }
            }
            Expr::Closure(cl) => {
                if attrs_is_cfg_test(&cl.attrs) {
                    return;
                }
                self.walk_expr(&cl.body, true, in_debug_assert);
            }
            Expr::Paren(p) => {
                if attrs_is_cfg_test(&p.attrs) {
                    return;
                }
                self.walk_expr(&p.expr, value_used, in_debug_assert);
            }
            Expr::Group(g) => {
                if attrs_is_cfg_test(&g.attrs) {
                    return;
                }
                self.walk_expr(&g.expr, value_used, in_debug_assert);
            }
            Expr::Cast(c) => {
                if attrs_is_cfg_test(&c.attrs) {
                    return;
                }
                self.walk_expr(&c.expr, value_used, in_debug_assert);
            }
            Expr::Unary(u) => {
                if attrs_is_cfg_test(&u.attrs) {
                    return;
                }
                self.walk_expr(&u.expr, value_used, in_debug_assert);
            }
            Expr::Reference(r) => {
                if attrs_is_cfg_test(&r.attrs) {
                    return;
                }
                self.walk_expr(&r.expr, value_used, in_debug_assert);
            }
            Expr::Binary(b) => {
                if attrs_is_cfg_test(&b.attrs) {
                    return;
                }
                self.walk_expr(&b.left, value_used, in_debug_assert);
                self.walk_expr(&b.right, value_used, in_debug_assert);
            }
            Expr::Assign(a) => {
                if attrs_is_cfg_test(&a.attrs) {
                    return;
                }
                self.walk_expr(&a.left, true, in_debug_assert);
                self.walk_expr(&a.right, true, in_debug_assert);
            }
            Expr::Field(f) => {
                if attrs_is_cfg_test(&f.attrs) {
                    return;
                }
                self.walk_expr(&f.base, value_used, in_debug_assert);
            }
            Expr::Index(idx) => {
                if attrs_is_cfg_test(&idx.attrs) {
                    return;
                }
                self.walk_expr(&idx.expr, value_used, in_debug_assert);
                self.walk_expr(&idx.index, true, in_debug_assert);
            }
            Expr::Await(aw) => {
                if attrs_is_cfg_test(&aw.attrs) {
                    return;
                }
                self.walk_expr(&aw.base, value_used, in_debug_assert);
            }
            Expr::Array(a) => {
                if attrs_is_cfg_test(&a.attrs) {
                    return;
                }
                for elem in &a.elems {
                    self.walk_expr(elem, value_used, in_debug_assert);
                }
            }
            Expr::Repeat(r) => {
                if attrs_is_cfg_test(&r.attrs) {
                    return;
                }
                self.walk_expr(&r.expr, value_used, in_debug_assert);
                self.walk_expr(&r.len, true, in_debug_assert);
            }
            Expr::Tuple(t) => {
                if attrs_is_cfg_test(&t.attrs) {
                    return;
                }
                for elem in &t.elems {
                    self.walk_expr(elem, value_used, in_debug_assert);
                }
            }
            Expr::Struct(st) => {
                if attrs_is_cfg_test(&st.attrs) {
                    return;
                }
                for field in &st.fields {
                    self.walk_expr(&field.expr, value_used, in_debug_assert);
                }
                if let Some(rest) = &st.rest {
                    self.walk_expr(rest, value_used, in_debug_assert);
                }
            }
            Expr::Range(r) => {
                if attrs_is_cfg_test(&r.attrs) {
                    return;
                }
                if let Some(start) = &r.start {
                    self.walk_expr(start, value_used, in_debug_assert);
                }
                if let Some(end) = &r.end {
                    self.walk_expr(end, value_used, in_debug_assert);
                }
            }
            Expr::Yield(y) => {
                if attrs_is_cfg_test(&y.attrs) {
                    return;
                }
                if let Some(e) = &y.expr {
                    self.walk_expr(e, true, in_debug_assert);
                }
            }
            Expr::Const(c) => {
                if attrs_is_cfg_test(&c.attrs) {
                    return;
                }
                self.walk_block(&c.block, value_used, in_debug_assert);
            }
            Expr::Continue(_) | Expr::Infer(_) | Expr::Lit(_) | Expr::Path(_)
            | Expr::Verbatim(_) => {}
            _ => {}
        }
    }
}

fn collect_prod_call_sites(rel_path: &str, source: &str) -> Result<Vec<ProdCallSite>, String> {
    let parsed: File = syn::parse_file(source)
        .map_err(|e| format!("E_PROOF_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;
    let mut collector = ProdCallCollector { calls: Vec::new() };
    collector.walk_items(&parsed.items);
    Ok(collector.calls)
}

// ============================================================================
// Pillar D: `tests/` I/O Integration Test AST Verifier
// ============================================================================

struct TestFnFinder<'a> {
    target: &'a str,
    found_idents: Option<BTreeSet<String>>,
}

impl<'ast> Visit<'ast> for TestFnFinder<'_> {
    fn visit_item_fn(&mut self, node: &'ast ItemFn) {
        if self.found_idents.is_none()
            && node.sig.ident == self.target
            && fn_has_test_attr(&node.attrs)
        {
            let mut idents = BTreeSet::new();
            collect_idents_from_stream(node.block.to_token_stream(), &mut idents);
            self.found_idents = Some(idents);
        }
        visit::visit_item_fn(self, node);
    }
}

fn find_integration_test_body_idents(
    rel_path: &str,
    source: &str,
    test_name: &str,
) -> Result<Option<BTreeSet<String>>, String> {
    let parsed: File = syn::parse_file(source)
        .map_err(|e| format!("E_PROOF_RUST_PARSE_ERROR: failed parsing {rel_path}: {e}"))?;
    let mut finder = TestFnFinder {
        target: test_name,
        found_idents: None,
    };
    finder.visit_file(&parsed);
    Ok(finder.found_idents)
}

// ============================================================================
// Pillar E: Lean Proof Anti-Cheat & Non-Trivial Theorem Verifier
// ============================================================================

fn strip_lean_comments_and_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < n {
        if chars[i] == '-' && i + 1 < n && chars[i + 1] == '-' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        if chars[i] == '"' {
            out.push(' ');
            i += 1;
            while i < n {
                if chars[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

fn is_lean_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn scan_lean_forbidden_words(cleaned: &str) -> Vec<String> {
    const FORBIDDEN: &[&str] = &["sorry", "admit", "axiom", "native_decide", "bv_decide"];
    let mut hits = Vec::new();
    let chars: Vec<(usize, char)> = cleaned.char_indices().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let (start, ch) = chars[i];
        if is_lean_word_char(ch) {
            let mut end = i + 1;
            while end < chars.len() && is_lean_word_char(chars[end].1) {
                end += 1;
            }
            let byte_end = if end < chars.len() {
                chars[end].0
            } else {
                cleaned.len()
            };
            let word = &cleaned[start..byte_end];
            if FORBIDDEN.contains(&word) {
                hits.push(word.to_string());
            }
            i = end;
        } else {
            i += 1;
        }
    }
    hits
}

enum LeanTheoremCheck {
    FoundNonTrivial,
    TrivialTrue,
    Missing,
}

fn check_lean_theorem_declaration(cleaned: &str, theorem_name: &str) -> LeanTheoremCheck {
    let lines: Vec<&str> = cleaned.lines().collect();
    for (line_idx, raw_line) in lines.iter().enumerate() {
        let mut s = raw_line.trim_start();
        while let Some(after_at) = s.strip_prefix("@[") {
            if let Some(close) = after_at.find(']') {
                s = after_at[close + 1..].trim_start();
            } else {
                break;
            }
        }
        for qual in ["private", "protected"] {
            if let Some(after) = s.strip_prefix(qual) {
                if after.starts_with(char::is_whitespace) {
                    s = after.trim_start();
                    break;
                }
            }
        }
        let after_kw = if let Some(r) = s.strip_prefix("theorem") {
            if r.starts_with(char::is_whitespace) {
                Some(r.trim_start())
            } else {
                None
            }
        } else if let Some(r) = s.strip_prefix("lemma") {
            if r.starts_with(char::is_whitespace) {
                Some(r.trim_start())
            } else {
                None
            }
        } else {
            None
        };

        let Some(name_part) = after_kw else {
            continue;
        };
        let matched_rest = if let Some(rest) = name_part.strip_prefix(theorem_name) {
            if rest.chars().next().is_none_or(|c| !is_lean_word_char(c)) {
                Some(rest)
            } else {
                None
            }
        } else if let Some(dot) = name_part.find('.') {
            let after_dot = &name_part[dot + 1..];
            after_dot
                .strip_prefix(theorem_name)
                .filter(|rest| rest.chars().next().is_none_or(|c| !is_lean_word_char(c)))
        } else {
            None
        };

        let Some(first_rest) = matched_rest else {
            continue;
        };

        // Gather header up to `:=` (across up to 16 lines) to inspect the theorem type.
        let mut header = first_rest.to_string();
        let mut k = line_idx + 1;
        while !header.contains(":=") && k < lines.len() && k <= line_idx + 16 {
            header.push(' ');
            header.push_str(lines[k].trim());
            k += 1;
        }
        let before_assign = header.split(":=").next().unwrap_or(&header);
        // Find the top-level type colon `:` outside parentheses/brackets/braces.
        let mut depth = 0isize;
        let mut top_colon_pos = None;
        let bytes = before_assign.as_bytes();
        for (pos, &b) in bytes.iter().enumerate() {
            match b {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b':' if depth == 0 => {
                    top_colon_pos = Some(pos);
                    break;
                }
                _ => {}
            }
        }
        let ty_str = match top_colon_pos {
            Some(pos) => before_assign[pos + 1..].trim(),
            None => before_assign.trim(),
        };
        let mut stripped_ty = ty_str;
        while let Some(inner) = stripped_ty
            .strip_prefix('(')
            .and_then(|x| x.strip_suffix(')'))
        {
            stripped_ty = inner.trim();
        }
        if stripped_ty.is_empty() || stripped_ty == "True" {
            return LeanTheoremCheck::TrivialTrue;
        }
        return LeanTheoremCheck::FoundNonTrivial;
    }
    LeanTheoremCheck::Missing
}

// ============================================================================
// Core Verification Engine
// ============================================================================

fn path_is_inside_verus_crates(rel_file: &str, verus_crates: &[String]) -> bool {
    if !rel_file.ends_with(".rs") {
        return false;
    }
    verus_crates.iter().any(|vc| {
        let prefix = format!("{}/src/", vc.trim_end_matches('/'));
        rel_file.starts_with(&prefix)
    })
}

/// Returns `true` iff `rel_file` (e.g. `crates/noble-pcc-core/src/unit_proofs_pcc.rs`) is
/// declared as `#[cfg(verus_keep_ghost)] pub mod <stem>;` (or `mod <stem>;`) in its enclosing
/// crate's `src/lib.rs`, proving via `syn` AST that every item in the module is strictly
/// ghost-gated under Verus and never compiled into release `rustc` binaries.
fn is_ghost_gated_module_file(repo_root: &Path, rel_file: &str) -> bool {
    let p = Path::new(rel_file);
    let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
        return false;
    };
    if stem == "lib" || stem == "mod" {
        return false;
    }
    let Some(parent) = p.parent() else {
        return false;
    };
    let lib_rs = repo_root.join(parent).join("lib.rs");
    let Ok(src) = fs::read_to_string(&lib_rs) else {
        return false;
    };
    let Ok(parsed) = syn::parse_file(&src) else {
        return false;
    };
    for item in &parsed.items {
        if let Item::Mod(item_mod) = item {
            if item_mod.content.is_none()
                && item_mod.ident == stem
                && attrs_has_verus_keep_ghost(&item_mod.attrs)
            {
                return true;
            }
        }
    }
    false
}

/// Computes the bounded intra-file transitive closure of referenced identifiers and non-trivial
/// assertions reachable from `root` through helper functions defined in the SAME Verus witness
/// file (max 64 visited helpers, preventing unbounded recursion and disallowing cross-file hops).
fn collect_intra_file_witness_closure(
    root: &ExtractedVerusFn,
    witness_file_fns: &[ExtractedVerusFn],
) -> (BTreeSet<String>, bool) {
    let mut idents = root.referenced_idents.clone();
    let mut has_assert = root.body_has_nontrivial_assert;
    let mut visited: BTreeSet<String> = BTreeSet::new();
    visited.insert(root.name.clone());
    let mut frontier: Vec<String> = root.referenced_idents.iter().cloned().collect();
    let mut steps = 0usize;
    while let Some(sym) = frontier.pop() {
        if steps >= 64 {
            break;
        }
        if !visited.insert(sym.clone()) {
            continue;
        }
        if let Some(callee) = witness_file_fns.iter().find(|f| f.name == sym) {
            steps += 1;
            if callee.body_has_nontrivial_assert {
                has_assert = true;
            }
            for id in &callee.referenced_idents {
                if idents.insert(id.clone()) && !visited.contains(id) {
                    frontier.push(id.clone());
                }
            }
        }
    }
    (idents, has_assert)
}

fn verify_verus_attachment_for_entry(
    repo_root: &Path,
    verus_crates: &[String],
    verus_fn_cache: &mut BTreeMap<String, Vec<ExtractedVerusFn>>,
    prod_caller_cache: &mut BTreeMap<String, Result<Vec<ProdCallSite>, String>>,
    verus_file_opt: &Option<String>,
    verus_witness_file_opt: &Option<String>,
    verus_prod_fns: &[String],
    verus_witness_fns: &[String],
    prod_caller_files: &[String],
    require_prod_callers: bool,
    entry_label: &str,
    findings: &mut Vec<ProofAttachmentFinding>,
) {
    let Some(vf) = verus_file_opt.as_deref() else {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: entry_label.to_string(),
            detail: "missing `verus_file` for Verus-backed ledger entry".to_string(),
        });
        return;
    };
    if let Err(err) = validate_safe_rel_path(vf) {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: vf.to_string(),
            detail: format!("{entry_label}: {err}"),
        });
        return;
    }
    if !path_is_inside_verus_crates(vf, verus_crates) {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: vf.to_string(),
            detail: format!(
                "{entry_label}: verus_file `{vf}` is outside declared `verus_crates`"
            ),
        });
        return;
    }

    let wf = verus_witness_file_opt.as_deref().unwrap_or(vf);
    if let Err(err) = validate_safe_rel_path(wf) {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: wf.to_string(),
            detail: format!("{entry_label}: {err}"),
        });
        return;
    }
    if !path_is_inside_verus_crates(wf, verus_crates) {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: wf.to_string(),
            detail: format!(
                "{entry_label}: verus_witness_file `{wf}` is outside declared `verus_crates`"
            ),
        });
        return;
    }

    if verus_prod_fns.is_empty() {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: vf.to_string(),
            detail: format!("{entry_label}: `verus_prod_fns` must be non-empty"),
        });
        return;
    }
    if verus_witness_fns.is_empty() {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED".to_string(),
            path: wf.to_string(),
            detail: format!("{entry_label}: `verus_witness_fns` must be non-empty"),
        });
        return;
    }

    // Load and parse `verus_file`
    if !verus_fn_cache.contains_key(vf) {
        let abs = repo_root.join(vf);
        let src = match fs::read_to_string(&abs) {
            Ok(s) => s,
            Err(e) => {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_UNATTACHED".to_string(),
                    path: vf.to_string(),
                    detail: format!("{entry_label}: failed reading verus_file `{vf}`: {e}"),
                });
                return;
            }
        };
        match extract_verus_file_fns(vf, &src) {
            Ok(fns) => {
                verus_fn_cache.insert(vf.to_string(), fns);
            }
            Err(e) => {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_RUST_PARSE_ERROR".to_string(),
                    path: vf.to_string(),
                    detail: format!("{entry_label}: {e}"),
                });
                return;
            }
        }
    }

    // Load and parse `verus_witness_file` if distinct
    if wf != vf && !verus_fn_cache.contains_key(wf) {
        let abs = repo_root.join(wf);
        let src = match fs::read_to_string(&abs) {
            Ok(s) => s,
            Err(e) => {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_UNATTACHED".to_string(),
                    path: wf.to_string(),
                    detail: format!(
                        "{entry_label}: failed reading verus_witness_file `{wf}`: {e}"
                    ),
                });
                return;
            }
        };
        match extract_verus_file_fns(wf, &src) {
            Ok(fns) => {
                verus_fn_cache.insert(wf.to_string(), fns);
            }
            Err(e) => {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_RUST_PARSE_ERROR".to_string(),
                    path: wf.to_string(),
                    detail: format!("{entry_label}: {e}"),
                });
                return;
            }
        }
    }

    let prod_file_fns = match verus_fn_cache.get(vf) {
        Some(v) => v.clone(),
        None => return,
    };
    let witness_file_fns = match verus_fn_cache.get(wf) {
        Some(v) => v.clone(),
        None => return,
    };

    // 1. Verify every prod fn exists and has a non-empty, non-vacuous spec
    let mut target_symbols = BTreeSet::new();
    for f in &prod_file_fns {
        if f.is_spec_fn || f.name.starts_with("spec_") {
            target_symbols.insert(f.name.clone());
        }
    }
    for f in &witness_file_fns {
        if f.is_spec_fn || f.name.starts_with("spec_") {
            target_symbols.insert(f.name.clone());
        }
    }

    let mut prod_short_names = BTreeSet::new();
    let mut unit_return_prod_names = BTreeSet::new();
    for prod_fn_name in verus_prod_fns {
        let short = prod_fn_name
            .rsplit("::")
            .next()
            .unwrap_or(prod_fn_name.as_str());
        target_symbols.insert(short.to_string());
        prod_short_names.insert(short.to_string());

        let Some(rec) = find_extracted_fn(&prod_file_fns, prod_fn_name) else {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: vf.to_string(),
                detail: format!(
                    "{entry_label}: verus_prod_fn `{prod_fn_name}` not found in `{vf}`"
                ),
            });
            continue;
        };
        if rec.returns_unit {
            unit_return_prod_names.insert(short.to_string());
        }

        if rec
            .requires_clauses
            .iter()
            .any(|c| is_trivially_false_expr(c))
        {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                path: vf.to_string(),
                detail: format!(
                    "{entry_label}: verus_prod_fn `{prod_fn_name}` has vacuous `requires false` clause"
                ),
            });
        }
        if rec.ensures_clauses.is_empty() {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                path: vf.to_string(),
                detail: format!(
                    "{entry_label}: verus_prod_fn `{prod_fn_name}` missing non-empty `ensures` clause"
                ),
            });
        } else if rec.ensures_clauses.iter().all(|c| is_trivially_true_expr(c)) {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                path: vf.to_string(),
                detail: format!(
                    "{entry_label}: verus_prod_fn `{prod_fn_name}` has vacuous `ensures true` clause"
                ),
            });
        }
    }

    // 2. Verify every witness fn exists as proof fn / #[cfg(verus_keep_ghost)] (either directly
    //    on the fn or via `#[cfg(verus_keep_ghost)] pub mod <stem>;` in its enclosing crate's
    //    `src/lib.rs`), references at least one prod/spec symbol (directly or via intra-file
    //    helper calls), and has non-trivial ensures or assertion.
    let witness_file_is_ghost_mod = is_ghost_gated_module_file(repo_root, wf);
    for witness_name in verus_witness_fns {
        let Some(rec) = find_extracted_fn(&witness_file_fns, witness_name) else {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` not found in `{wf}`"
                ),
            });
            continue;
        };

        if !(rec.is_proof_fn || rec.is_verus_ghost_gated || witness_file_is_ghost_mod) {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` must be a `proof fn` or `#[cfg(verus_keep_ghost)]` witness function"
                ),
            });
        }

        if rec
            .requires_clauses
            .iter()
            .any(|c| is_trivially_false_expr(c))
        {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` has vacuous `requires false` clause"
                ),
            });
        }

        let (transitive_idents, transitive_has_nontrivial_assert) =
            collect_intra_file_witness_closure(rec, &witness_file_fns);

        let refs_target = transitive_idents
            .iter()
            .any(|id| target_symbols.contains(id));
        if !refs_target {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` does not reference any declared `verus_prod_fns` or module `spec_*` symbol"
                ),
            });
        }

        let has_nontrivial_ensures = rec
            .ensures_clauses
            .iter()
            .any(|c| !is_trivially_true_expr(c));
        let has_only_vacuous_ensures = !rec.ensures_clauses.is_empty() && !has_nontrivial_ensures;
        if has_only_vacuous_ensures && !transitive_has_nontrivial_assert {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` has only vacuous `ensures true` and no non-trivial assertion"
                ),
            });
        } else if !has_nontrivial_ensures && !transitive_has_nontrivial_assert {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: wf.to_string(),
                detail: format!(
                    "{entry_label}: verus_witness_fn `{witness_name}` contains neither a non-trivial `ensures` clause nor a non-trivial `assert(...)`"
                ),
            });
        }
    }

    // 3. Verify production caller attachment (`E_PROOF_UNATTACHED_TO_PROD`)
    if require_prod_callers && prod_caller_files.is_empty() {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_UNATTACHED_TO_PROD".to_string(),
            path: vf.to_string(),
            detail: format!(
                "{entry_label}: `VerusCorePlusIoIntegration` requires non-empty `prod_caller_files`"
            ),
        });
    }

    for caller_rel in prod_caller_files {
        if let Err(err) = validate_safe_rel_path(caller_rel) {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED_TO_PROD".to_string(),
                path: caller_rel.clone(),
                detail: format!("{entry_label}: {err}"),
            });
            continue;
        }
        let is_src_file = (caller_rel.contains("/src/") || caller_rel.starts_with("src/"))
            && caller_rel.ends_with(".rs");
        if !is_src_file {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED_TO_PROD".to_string(),
                path: caller_rel.clone(),
                detail: format!(
                    "{entry_label}: prod_caller_file `{caller_rel}` must be a production `src/**/*.rs` file"
                ),
            });
            continue;
        }
        if !prod_caller_cache.contains_key(caller_rel) {
            let abs = repo_root.join(caller_rel);
            let parsed_calls = match fs::read_to_string(&abs) {
                Ok(s) => collect_prod_call_sites(caller_rel, &s),
                Err(e) => Err(format!(
                    "READ_ERR:failed reading prod_caller_file `{caller_rel}`: {e}"
                )),
            };
            prod_caller_cache.insert(caller_rel.clone(), parsed_calls);
        }
        let call_sites = match prod_caller_cache.get(caller_rel) {
            Some(Ok(sites)) => sites,
            Some(Err(err)) => {
                let (code, detail) = if let Some(msg) = err.strip_prefix("READ_ERR:") {
                    ("E_PROOF_UNATTACHED_TO_PROD", format!("{entry_label}: {msg}"))
                } else {
                    ("E_PROOF_RUST_PARSE_ERROR", format!("{entry_label}: {err}"))
                };
                findings.push(ProofAttachmentFinding {
                    code: code.to_string(),
                    path: caller_rel.clone(),
                    detail,
                });
                continue;
            }
            None => continue,
        };

        let mut valid_call_count = 0usize;
        let mut any_call_found = false;
        for site in call_sites {
            if !prod_short_names.contains(&site.fn_name) {
                continue;
            }
            any_call_found = true;
            if site.in_debug_assert {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_ATTACHMENT_DEBUG_ASSERT".to_string(),
                    path: caller_rel.clone(),
                    detail: format!(
                        "{entry_label}: Verus function `{}` in `{caller_rel}` is called inside `debug_assert*!` (compiled out in release builds)",
                        site.fn_name
                    ),
                });
            }
            if site.all_args_constant {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_ATTACHMENT_CONSTANT_ARGS".to_string(),
                    path: caller_rel.clone(),
                    detail: format!(
                        "{entry_label}: Verus function `{}` in `{caller_rel}` is called with compile-time constant-only arguments (requires at least one genuine runtime argument)",
                        site.fn_name
                    ),
                });
            }
            let effective_result_ignored =
                site.result_ignored && !unit_return_prod_names.contains(&site.fn_name);
            if effective_result_ignored {
                findings.push(ProofAttachmentFinding {
                    code: "E_PROOF_ATTACHMENT_IGNORED_RESULT".to_string(),
                    path: caller_rel.clone(),
                    detail: format!(
                        "{entry_label}: return value of Verus function `{}` in `{caller_rel}` is discarded instead of enforced in control flow",
                        site.fn_name
                    ),
                });
            }
            if !site.in_debug_assert && !site.all_args_constant && !effective_result_ignored {
                valid_call_count += 1;
            }
        }

        if valid_call_count == 0 {
            let suffix = if any_call_found {
                "has no valid runtime, non-debug_assert, result-enforced call"
            } else {
                "does not call any function"
            };
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED_TO_PROD".to_string(),
                path: caller_rel.clone(),
                detail: format!(
                    "{entry_label}: production AST (outside `#[cfg(test)]`) in `{caller_rel}` {suffix} in `verus_prod_fns` ({verus_prod_fns:?})"
                ),
            });
        }
    }
}

/// Evaluate `docs/unit-test-proof-ledger.json` (or an explicit `ledger_path`) against `repo_root`.
pub fn check_proof_attachment_with_ledger(
    repo_root: &Path,
    ledger_path: &Path,
) -> Result<ProofAttachmentReport, String> {
    let ledger_display = rel_slash_path(repo_root, ledger_path)
        .unwrap_or_else(|_| ledger_path.display().to_string());
    let ledger_raw = fs::read_to_string(ledger_path)
        .map_err(|e| format!("failed reading proof-attachment ledger {}: {e}", ledger_path.display()))?;
    let ledger: UnitTestProofLedger = serde_json::from_str(&ledger_raw).map_err(|e| {
        format!(
            "failed parsing proof-attachment ledger {}: {e}",
            ledger_path.display()
        )
    })?;

    // Destructure every field explicitly (zero `..` wildcards).
    let UnitTestProofLedger {
        schema,
        max_src_unit_tests,
        verus_crates,
        entries,
    } = ledger;

    let mut findings = Vec::new();
    if schema != UNIT_TEST_PROOF_LEDGER_SCHEMA {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_LEDGER_SCHEMA".to_string(),
            path: ledger_display.clone(),
            detail: format!(
                "expected schema `{UNIT_TEST_PROOF_LEDGER_SCHEMA}`, got `{schema}`"
            ),
        });
    }

    // (a) Count exact `src/` unit tests across crates/*/src, tools/*/src, xtask/src via `syn`
    let src_files = collect_all_src_rs_files(repo_root)?;
    let mut actual_src_unit_tests = 0usize;
    for file_path in &src_files {
        let rel = rel_slash_path(repo_root, file_path)?;
        let src = fs::read_to_string(file_path)
            .map_err(|e| format!("failed reading {}: {e}", file_path.display()))?;
        match count_unit_tests_in_rust_source(&rel, &src) {
            Ok(n) => actual_src_unit_tests += n,
            Err(e) => findings.push(ProofAttachmentFinding {
                code: "E_PROOF_RUST_PARSE_ERROR".to_string(),
                path: rel,
                detail: e,
            }),
        }
    }

    // Enforce downward ratchet via Verus-verified `noble_verified_cores::ratchet_core::check_downward_ratchet`!
    let actual_u64 = u64::try_from(actual_src_unit_tests).unwrap_or(u64::MAX);
    let ceiling_u64 = u64::try_from(max_src_unit_tests).unwrap_or(u64::MAX);
    if let Err(RatchetError::CeilingExceeded { actual, ceiling }) =
        check_downward_ratchet(actual_u64, ceiling_u64)
    {
        findings.push(ProofAttachmentFinding {
            code: "E_UNIT_TEST_RATCHET_EXCEEDED".to_string(),
            path: ledger_display.clone(),
            detail: format!(
                "actual src/ unit test count {actual} exceeds downward ratchet ceiling {ceiling}"
            ),
        });
    }

    // (b) Anti-Cheating Scan across ALL `verus_crates`
    if verus_crates.is_empty() {
        findings.push(ProofAttachmentFinding {
            code: "E_PROOF_CHEAT_DETECTED".to_string(),
            path: ledger_display.clone(),
            detail: "`verus_crates` must be non-empty".to_string(),
        });
    }

    let mut verus_files_audited = 0usize;
    let mut verus_crates_audited = 0usize;
    for vc in &verus_crates {
        if let Err(err) = validate_safe_rel_path(vc) {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_CHEAT_DETECTED".to_string(),
                path: vc.clone(),
                detail: err,
            });
            continue;
        }
        let vc_src = repo_root.join(vc).join("src");
        if !vc_src.is_dir() {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_CHEAT_DETECTED".to_string(),
                path: vc.clone(),
                detail: format!("declared verus crate missing `src/` directory: `{vc}`"),
            });
            continue;
        }
        let mut vc_files = Vec::new();
        collect_rs_files_recursive(&vc_src, &mut vc_files)?;
        vc_files.sort();
        if vc_files.is_empty() {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_CHEAT_DETECTED".to_string(),
                path: vc.clone(),
                detail: format!("declared verus crate contains zero `.rs` files: `{vc}`"),
            });
            continue;
        }
        verus_crates_audited += 1;
        let vc_root_rel = format!("{}/src/lib.rs", vc.trim_end_matches('/'));
        for f in vc_files {
            let rel = rel_slash_path(repo_root, &f)?;
            let src = fs::read_to_string(&f)
                .map_err(|e| format!("failed reading {}: {e}", f.display()))?;
            let is_crate_root = rel == vc_root_rel;
            match audit_single_source_hygiene(&rel, &src, is_crate_root) {
                Ok(hygiene) => {
                    verus_files_audited += 1;
                    for tok in hygiene.forbidden_token_findings {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_CHEAT_DETECTED".to_string(),
                            path: tok.file,
                            detail: format!(
                                "line {} col {}: {:?} ({})",
                                tok.line, tok.column, tok.kind, tok.detail
                            ),
                        });
                    }
                    for cfg in hygiene.cfg_bypass_findings {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_CHEAT_DETECTED".to_string(),
                            path: cfg.file,
                            detail: format!("line {} col {}: {}", cfg.line, cfg.column, cfg.detail),
                        });
                    }
                }
                Err(e) => {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_CHEAT_DETECTED".to_string(),
                        path: rel,
                        detail: e,
                    });
                }
            }
        }
    }

    // (c) & (d) Non-Vacuity, Attachment, and Duplicate Entry Checks
    let mut seen_entries: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut verus_fn_cache: BTreeMap<String, Vec<ExtractedVerusFn>> = BTreeMap::new();
    let mut prod_caller_cache: BTreeMap<String, Result<Vec<ProdCallSite>, String>> = BTreeMap::new();
    let mut ledger_entries_verified = 0usize;

    for entry in &entries {
        let MigratedTestProofEntry {
            original_crate,
            original_file,
            original_test_name,
            proof_kind,
            verus_file,
            verus_witness_file,
            verus_prod_fns,
            verus_witness_fns,
            prod_caller_files,
            lean_file,
            lean_theorems,
            io_integration_file,
            io_integration_test,
        } = entry;

        let entry_label = format!("{original_crate}::{original_file}::{original_test_name}");
        let findings_before = findings.len();

        if original_crate.trim().is_empty()
            || original_file.trim().is_empty()
            || original_test_name.trim().is_empty()
        {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_UNATTACHED".to_string(),
                path: ledger_display.clone(),
                detail: format!(
                    "entry `{entry_label}` must have non-empty original_crate, original_file, and original_test_name"
                ),
            });
        }

        let dup_key = (
            original_crate.clone(),
            original_file.clone(),
            original_test_name.clone(),
        );
        if !seen_entries.insert(dup_key) {
            findings.push(ProofAttachmentFinding {
                code: "E_PROOF_LEDGER_DUPLICATE".to_string(),
                path: ledger_display.clone(),
                detail: format!("duplicate migrated test ledger entry `{entry_label}`"),
            });
            continue;
        }

        match proof_kind {
            ProofKind::VerusAttached => {
                verify_verus_attachment_for_entry(
                    repo_root,
                    &verus_crates,
                    &mut verus_fn_cache,
                    &mut prod_caller_cache,
                    verus_file,
                    verus_witness_file,
                    verus_prod_fns,
                    verus_witness_fns,
                    prod_caller_files,
                    false,
                    &entry_label,
                    &mut findings,
                );
            }
            ProofKind::LeanTripleKernel => {
                let Some(lf) = lean_file.as_deref() else {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_UNATTACHED".to_string(),
                        path: ledger_display.clone(),
                        detail: format!(
                            "{entry_label}: `LeanTripleKernel` entry missing `lean_file`"
                        ),
                    });
                    continue;
                };
                if let Err(err) = validate_safe_rel_path(lf) {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_UNATTACHED".to_string(),
                        path: lf.to_string(),
                        detail: format!("{entry_label}: {err}"),
                    });
                    continue;
                }
                if !lf.starts_with("verification/gpu-lower/proofs/") || !lf.ends_with(".lean") {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_UNATTACHED".to_string(),
                        path: lf.to_string(),
                        detail: format!(
                            "{entry_label}: lean_file `{lf}` must live under `verification/gpu-lower/proofs/` and end with `.lean`"
                        ),
                    });
                    continue;
                }
                if lean_theorems.is_empty() {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_UNATTACHED".to_string(),
                        path: lf.to_string(),
                        detail: format!(
                            "{entry_label}: `LeanTripleKernel` entry requires non-empty `lean_theorems`"
                        ),
                    });
                    continue;
                }
                let abs = repo_root.join(lf);
                let lean_src = match fs::read_to_string(&abs) {
                    Ok(s) => s,
                    Err(e) => {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_UNATTACHED".to_string(),
                            path: lf.to_string(),
                            detail: format!("{entry_label}: failed reading `{lf}`: {e}"),
                        });
                        continue;
                    }
                };
                let cleaned = strip_lean_comments_and_strings(&lean_src);
                for bad in scan_lean_forbidden_words(&cleaned) {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_CHEAT_DETECTED".to_string(),
                        path: lf.to_string(),
                        detail: format!(
                            "{entry_label}: forbidden Lean cheat token `{bad}` in `{lf}`"
                        ),
                    });
                }
                for thm in lean_theorems {
                    match check_lean_theorem_declaration(&cleaned, thm) {
                        LeanTheoremCheck::FoundNonTrivial => {}
                        LeanTheoremCheck::TrivialTrue => {
                            findings.push(ProofAttachmentFinding {
                                code: "E_PROOF_VACUOUS_SPEC".to_string(),
                                path: lf.to_string(),
                                detail: format!(
                                    "{entry_label}: Lean theorem `{thm}` has vacuous `: True` type"
                                ),
                            });
                        }
                        LeanTheoremCheck::Missing => {
                            findings.push(ProofAttachmentFinding {
                                code: "E_PROOF_UNATTACHED".to_string(),
                                path: lf.to_string(),
                                detail: format!(
                                    "{entry_label}: Lean theorem `{thm}` not declared in `{lf}`"
                                ),
                            });
                        }
                    }
                }
            }
            ProofKind::VerusCorePlusIoIntegration => {
                // 1. Must satisfy ALL VerusAttached checks WITH non-empty prod_caller_files
                verify_verus_attachment_for_entry(
                    repo_root,
                    &verus_crates,
                    &mut verus_fn_cache,
                    &mut prod_caller_cache,
                    verus_file,
                    verus_witness_file,
                    verus_prod_fns,
                    verus_witness_fns,
                    prod_caller_files,
                    true,
                    &entry_label,
                    &mut findings,
                );

                // 2. Must reference a genuine I/O integration test under `tests/`
                let (Some(io_file), Some(io_test)) = (
                    io_integration_file.as_deref(),
                    io_integration_test.as_deref(),
                ) else {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS".to_string(),
                        path: ledger_display.clone(),
                        detail: format!(
                            "{entry_label}: `VerusCorePlusIoIntegration` requires `io_integration_file` and `io_integration_test`"
                        ),
                    });
                    continue;
                };
                if let Err(err) = validate_safe_rel_path(io_file) {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS".to_string(),
                        path: io_file.to_string(),
                        detail: format!("{entry_label}: {err}"),
                    });
                    continue;
                }
                let in_tests_dir = (io_file.contains("/tests/") || io_file.starts_with("tests/"))
                    && !io_file.contains("/src/")
                    && io_file.ends_with(".rs");
                if !in_tests_dir {
                    findings.push(ProofAttachmentFinding {
                        code: "E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS".to_string(),
                        path: io_file.to_string(),
                        detail: format!(
                            "{entry_label}: io_integration_file `{io_file}` must live under `tests/` (not `src/`)"
                        ),
                    });
                    continue;
                }
                let abs = repo_root.join(io_file);
                let io_src = match fs::read_to_string(&abs) {
                    Ok(s) => s,
                    Err(e) => {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_UNATTACHED".to_string(),
                            path: io_file.to_string(),
                            detail: format!("{entry_label}: failed reading `{io_file}`: {e}"),
                        });
                        continue;
                    }
                };
                match find_integration_test_body_idents(io_file, &io_src, io_test) {
                    Ok(None) => {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_UNATTACHED".to_string(),
                            path: io_file.to_string(),
                            detail: format!(
                                "{entry_label}: integration test `#[test] fn {io_test}` not found in `{io_file}`"
                            ),
                        });
                    }
                    Ok(Some(body_idents)) => {
                        let has_io = GENUINE_IO_BOUNDARY_TOKENS
                            .iter()
                            .any(|tok| body_idents.contains(*tok));
                        if !has_io {
                            findings.push(ProofAttachmentFinding {
                                code: "E_PROOF_PURE_TEST_SMUGGLED_TO_TESTS".to_string(),
                                path: io_file.to_string(),
                                detail: format!(
                                    "{entry_label}: test `{io_test}` in `{io_file}` contains no genuine I/O, process, FS, net, VMM, live-exec, or serde boundary token"
                                ),
                            });
                        }
                    }
                    Err(e) => {
                        findings.push(ProofAttachmentFinding {
                            code: "E_PROOF_RUST_PARSE_ERROR".to_string(),
                            path: io_file.to_string(),
                            detail: format!("{entry_label}: {e}"),
                        });
                    }
                }
            }
        }

        if findings.len() == findings_before {
            ledger_entries_verified += 1;
        }
    }

    let status = if findings.is_empty() {
        "pass".to_string()
    } else {
        "fail".to_string()
    };

    Ok(ProofAttachmentReport {
        schema: PROOF_ATTACHMENT_REPORT_SCHEMA.to_string(),
        status,
        actual_src_unit_tests,
        max_src_unit_tests,
        src_files_scanned: src_files.len(),
        verus_crates_audited,
        verus_files_audited,
        ledger_entries_verified,
        findings,
    })
}

/// Evaluate the default `docs/unit-test-proof-ledger.json` under `repo_root`.
pub fn check_proof_attachment(repo_root: &Path) -> Result<ProofAttachmentReport, String> {
    let ledger_path = repo_root.join(DEFAULT_LEDGER_REL_PATH);
    check_proof_attachment_with_ledger(repo_root, &ledger_path)
}

/// CLI entrypoint for `noble-ci-gates check-proof-attachment [--repo-root <DIR>] [--ledger <PATH>] [--json]`.
pub fn run_proof_attachment_gate_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let effective_root = match cli_arg_val(args, "--repo-root") {
        Some(p) => PathBuf::from(p),
        None => repo_root.to_path_buf(),
    };
    let ledger_path = match cli_arg_val(args, "--ledger") {
        Some(p) => {
            let pb = PathBuf::from(p);
            if pb.is_absolute() {
                pb
            } else {
                effective_root.join(pb)
            }
        }
        None => effective_root.join(DEFAULT_LEDGER_REL_PATH),
    };
    let json_mode = cli_has_flag(args, "--json");

    // Validate there are no unknown flags
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--repo-root" | "--ledger" => {
                if args.get(i + 1).is_none() {
                    return Err(format!("{} requires a path argument", args[i]));
                }
                i += 2;
            }
            "--json" => {
                i += 1;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` (supported: --repo-root <DIR>, --ledger <PATH>, --json)"
                ));
            }
        }
    }

    let report = check_proof_attachment_with_ledger(&effective_root, &ledger_path)?;

    if json_mode {
        let json = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("failed serializing proof-attachment report: {e}"))?;
        println!("{json}");
    } else if report.is_clean() {
        println!(
            "PASS [PROOF-ATTACHMENT]: src_unit_tests={}/{} ({} src files), verus_crates={} ({} files clean), ledger_entries_verified={}",
            report.actual_src_unit_tests,
            report.max_src_unit_tests,
            report.src_files_scanned,
            report.verus_crates_audited,
            report.verus_files_audited,
            report.ledger_entries_verified,
        );
    } else {
        for f in &report.findings {
            eprintln!("[{}] {}: {}", f.code, f.path, f.detail);
        }
    }

    if report.is_clean() {
        Ok(())
    } else {
        Err(format!(
            "proof-attachment gate failed with {} finding(s) (first: {})",
            report.findings.len(),
            report
                .findings
                .first()
                .map_or("unknown", |f| f.code.as_str())
        ))
    }
}
