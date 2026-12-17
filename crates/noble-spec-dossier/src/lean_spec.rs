//! Lean 4 behavioral specification source canonicalization & extraction (`noble-spec/v2`).
//!
//! Matches `docs/identity-canonicalization-protocol.md` §2.6 and
//! `tools/noble-spec-dossier/dossier.mjs:stripLeanComments..extractCanonicalLeanBehavioralSpec`
//! bit-for-bit.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use serde::Serialize;

use crate::canon::{blake3_domain, canonical_json_of, Hex64};

pub const DOMAIN_BEHAVIORAL_SPEC: &str = "noble-behavioral-spec/v2";

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExtractedLeanDef {
    pub canonical_source: String,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExtractedLeanBehavioralSpec {
    pub lean_module: String,
    pub lean_defs: Vec<String>,
    pub canonical_behavioral_spec_blake3: Hex64,
    pub canonical_behavioral_spec_source: String,
    pub extracted_defs: Vec<ExtractedLeanDef>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LeanSpecError {
    pub message: String,
}

impl LeanSpecError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl std::fmt::Display for LeanSpecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for LeanSpecError {}

fn is_lean_ident_prev_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'')
}

/// If `chars[i..]` begins a Lean 4 character literal (`'a'`, `'\n'`, `'\''`, `'\x41'`, `'\u0041'`),
/// returns the exclusive end index after the closing `'`.
fn scan_lean_char_literal(chars: &[char], i: usize) -> Option<usize> {
    if chars.get(i).copied() != Some('\'') {
        return None;
    }
    if i > 0 && is_lean_ident_prev_char(chars[i - 1]) {
        return None;
    }
    let next = chars.get(i + 1).copied()?;
    if next == '\n' || next == '\'' {
        return None;
    }
    if next == '\\' {
        let esc = chars.get(i + 2).copied()?;
        match esc {
            'x' => {
                // \xHH'
                if chars.get(i + 3)?.is_ascii_hexdigit()
                    && chars.get(i + 4)?.is_ascii_hexdigit()
                    && chars.get(i + 5).copied() == Some('\'')
                {
                    return Some(i + 6);
                }
                return None;
            }
            'u' => {
                // \uHHHH'
                if chars.get(i + 3)?.is_ascii_hexdigit()
                    && chars.get(i + 4)?.is_ascii_hexdigit()
                    && chars.get(i + 5)?.is_ascii_hexdigit()
                    && chars.get(i + 6)?.is_ascii_hexdigit()
                    && chars.get(i + 7).copied() == Some('\'')
                {
                    return Some(i + 8);
                }
                return None;
            }
            _ => {
                if chars.get(i + 3).copied() == Some('\'') {
                    return Some(i + 4);
                }
                return None;
            }
        }
    }
    if chars.get(i + 2).copied() == Some('\'') {
        return Some(i + 3);
    }
    None
}

/// Strips Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`)
/// while preserving string literals (`"..."`), char literals (`'...'`), and newline boundaries.
pub fn strip_lean_comments(source: &str) -> String {
    let normalized = source.replace("\r\n", "\n");
    let chars: Vec<char> = normalized.chars().collect();
    let mut out = String::with_capacity(normalized.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_string = false;

    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();

        if in_line_comment {
            if ch == '\n' {
                in_line_comment = false;
                out.push('\n');
            }
            i += 1;
            continue;
        }

        if block_depth > 0 {
            if ch == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
                continue;
            }
            if ch == '-' && next == Some('/') {
                block_depth -= 1;
                if block_depth == 0 {
                    out.push(' ');
                }
                i += 2;
                continue;
            }
            if ch == '\n' {
                out.push('\n');
            }
            i += 1;
            continue;
        }

        if in_string {
            out.push(ch);
            if ch == '\\' {
                if let Some(escaped) = next {
                    out.push(escaped);
                    i += 2;
                    continue;
                }
            }
            if ch == '"' {
                in_string = false;
            }
            i += 1;
            continue;
        }

        if ch == '"' {
            in_string = true;
            out.push(ch);
            i += 1;
            continue;
        }

        if ch == '\'' {
            if let Some(end_idx) = scan_lean_char_literal(&chars, i) {
                for &c in &chars[i..end_idx] {
                    out.push(c);
                }
                i = end_idx;
                continue;
            }
        }

        if ch == '-' && next == Some('-') {
            in_line_comment = true;
            i += 2;
            continue;
        }

        if ch == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
            continue;
        }

        out.push(ch);
        i += 1;
    }

    out
}

/// Comment-strips and whitespace-canonicalizes Lean 4 specification source.
pub fn canonicalize_lean_source(source: &str) -> String {
    let stripped = strip_lean_comments(source);
    let chars: Vec<char> = stripped.chars().collect();
    let mut out = String::with_capacity(stripped.len());
    let mut in_string = false;
    let mut prev_space = true;
    let mut i = 0usize;

    while i < chars.len() {
        let ch = chars[i];
        if in_string {
            out.push(ch);
            if ch == '\\' {
                if let Some(escaped) = chars.get(i + 1).copied() {
                    out.push(escaped);
                    i += 2;
                    continue;
                }
            }
            if ch == '"' {
                in_string = false;
            }
            prev_space = false;
            i += 1;
            continue;
        }

        if ch == '"' {
            in_string = true;
            out.push(ch);
            prev_space = false;
            i += 1;
            continue;
        }

        if ch == '\'' {
            if let Some(end_idx) = scan_lean_char_literal(&chars, i) {
                for &c in &chars[i..end_idx] {
                    out.push(c);
                }
                prev_space = false;
                i = end_idx;
                continue;
            }
        }

        if matches!(ch, ' ' | '\t' | '\n' | '\r') {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
            i += 1;
            continue;
        }

        out.push(ch);
        prev_space = false;
        i += 1;
    }

    out.trim().to_string()
}

const MODIFIER_KEYWORDS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "local",
];

const DECL_KEYWORDS: &[&str] = &[
    "def",
    "abbrev",
    "structure",
    "inductive",
    "theorem",
    "lemma",
    "axiom",
    "opaque",
    "class",
    "instance",
];

const BOUNDARY_KEYWORDS: &[&str] = &[
    "def",
    "abbrev",
    "structure",
    "inductive",
    "theorem",
    "lemma",
    "axiom",
    "opaque",
    "class",
    "instance",
    "namespace",
    "end",
    "section",
    "open",
    "import",
    "variable",
    "universe",
    "set_option",
    "attribute",
];

fn is_word_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn strip_keyword_with_ws<'a>(s: &'a str, keywords: &[&str]) -> Option<&'a str> {
    for kw in keywords {
        if let Some(rest) = s.strip_prefix(kw) {
            let trimmed = rest.trim_start_matches(|c: char| c.is_whitespace());
            if trimmed.len() < rest.len() {
                return Some(trimmed);
            }
        }
    }
    None
}

fn starts_with_keyword_boundary(s: &str, keywords: &[&str]) -> bool {
    for kw in keywords {
        if let Some(rest) = s.strip_prefix(kw) {
            let at_boundary = rest
                .as_bytes()
                .first()
                .map(|&b| !is_word_char(b))
                .unwrap_or(true);
            if at_boundary {
                return true;
            }
        }
    }
    false
}

fn strip_leading_attr(s: &str) -> Option<&str> {
    let after_open = s.strip_prefix("@[")?;
    let close_idx = after_open.find(']')?;
    if close_idx == 0 {
        return None;
    }
    Some(&after_open[close_idx + 1..])
}

fn parse_top_level_decl_name(line: &str) -> Option<&str> {
    let mut rest = line;
    // (?:@\[[^\]]+\]\s*)*
    while let Some(after_attr) = strip_leading_attr(rest) {
        rest = after_attr.trim_start_matches(|c: char| c.is_whitespace());
    }
    // (?:(?:private|protected|noncomputable|partial|unsafe|local)\s+)*
    while let Some(after_mod) = strip_keyword_with_ws(rest, MODIFIER_KEYWORDS) {
        rest = after_mod;
    }
    // (?:def|abbrev|...)\s+
    let ident_start = strip_keyword_with_ws(rest, DECL_KEYWORDS)?;
    let bytes = ident_start.as_bytes();
    let &first = bytes.first()?;
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return None;
    }
    let mut end = 1usize;
    while end < bytes.len() {
        let b = bytes[end];
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'.') {
            end += 1;
        } else {
            break;
        }
    }
    Some(&ident_start[..end])
}

fn is_top_level_boundary(line: &str) -> bool {
    if line.starts_with('#') {
        return true;
    }
    if strip_leading_attr(line).is_some() {
        return true;
    }
    if let Some(after_mod) = strip_keyword_with_ws(line, MODIFIER_KEYWORDS) {
        if starts_with_keyword_boundary(after_mod, DECL_KEYWORDS) {
            return true;
        }
    }
    starts_with_keyword_boundary(line, BOUNDARY_KEYWORDS)
}

fn parse_namespace_or_end_ident(rest: &str) -> Option<&str> {
    let trimmed = rest.trim_start_matches(|c: char| c.is_whitespace());
    if trimmed.is_empty() {
        return None;
    }
    let bytes = trimmed.as_bytes();
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return None;
    }
    let mut end = 1usize;
    while end < bytes.len() {
        let b = bytes[end];
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'.') {
            end += 1;
        } else {
            break;
        }
    }
    Some(&trimmed[..end])
}

/// Namespace-aware strict extraction map preventing silent shadowing or duplicate declarations.
#[derive(Clone, Debug, Default)]
pub struct ExtractedLeanDeclIndex {
    pub qualified: BTreeMap<String, String>,
    pub unqualified: BTreeMap<String, String>,
    pub ambiguous_unqualified: BTreeSet<String>,
    pub duplicate_qualified: BTreeSet<String>,
}

/// Extracts top-level column-0 Lean 4 declarations with namespace tracking and duplicate detection.
pub fn extract_lean_declarations_indexed(source: &str) -> ExtractedLeanDeclIndex {
    let stripped = strip_lean_comments(source);
    let mut index = ExtractedLeanDeclIndex::default();
    let mut ns_stack: Vec<Vec<String>> = Vec::new();
    let mut current_short: Option<String> = None;
    let mut current_qualified: Option<String> = None;
    let mut current_lines: Vec<&str> = Vec::new();

    let flush = |short_name: &mut Option<String>,
                 qual_name: &mut Option<String>,
                 lines: &mut Vec<&str>,
                 idx: &mut ExtractedLeanDeclIndex| {
        if let (Some(short), Some(qual)) = (short_name.take(), qual_name.take()) {
            let joined = lines.join("\n");
            let canon = canonicalize_lean_source(&joined);
            if !canon.is_empty() {
                if idx.qualified.contains_key(&qual) {
                    idx.duplicate_qualified.insert(qual.clone());
                } else {
                    idx.qualified.insert(qual.clone(), canon.clone());
                }
                match idx.unqualified.entry(short) {
                    std::collections::btree_map::Entry::Occupied(entry) => {
                        idx.ambiguous_unqualified.insert(entry.key().clone());
                    }
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(canon);
                    }
                }
            }
        }
        lines.clear();
    };

    for line in stripped.split('\n') {
        if !line.is_empty() && !line.starts_with(' ') && !line.starts_with('\t') {
            if let Some(after_ns) = strip_keyword_with_ws(line, &["namespace"]) {
                flush(&mut current_short, &mut current_qualified, &mut current_lines, &mut index);
                if let Some(ns_ident) = parse_namespace_or_end_ident(after_ns) {
                    let segs: Vec<String> = ns_ident.split('.').map(str::to_string).collect();
                    ns_stack.push(segs);
                }
                continue;
            }
            if starts_with_keyword_boundary(line, &["end"]) {
                flush(&mut current_short, &mut current_qualified, &mut current_lines, &mut index);
                let rest = &line[3..];
                if let Some(end_ident) = parse_namespace_or_end_ident(rest) {
                    let end_segs: Vec<&str> = end_ident.split('.').collect();
                    if let Some(top) = ns_stack.last() {
                        let top_refs: Vec<&str> = top.iter().map(String::as_str).collect();
                        if top_refs == end_segs {
                            ns_stack.pop();
                        }
                    }
                } else {
                    ns_stack.pop();
                }
                continue;
            }
            if let Some(name) = parse_top_level_decl_name(line) {
                flush(&mut current_short, &mut current_qualified, &mut current_lines, &mut index);
                let mut prefix_parts: Vec<&str> = Vec::new();
                for frame in &ns_stack {
                    for seg in frame {
                        prefix_parts.push(seg.as_str());
                    }
                }
                let qual = if prefix_parts.is_empty() {
                    name.to_string()
                } else {
                    format!("{}.{name}", prefix_parts.join("."))
                };
                current_short = Some(name.to_string());
                current_qualified = Some(qual);
                current_lines.push(line);
                continue;
            }
            if is_top_level_boundary(line) {
                flush(&mut current_short, &mut current_qualified, &mut current_lines, &mut index);
                continue;
            }
        }
        if current_short.is_some() {
            current_lines.push(line);
        }
    }
    flush(&mut current_short, &mut current_qualified, &mut current_lines, &mut index);

    index
}

/// Extracts top-level column-0 Lean 4 declarations into `BTreeMap<decl_name, canonical_source>`,
/// including namespace-qualified names and excluding ambiguous shadowed short names.
pub fn extract_lean_declarations(source: &str) -> BTreeMap<String, String> {
    let idx = extract_lean_declarations_indexed(source);
    let mut out = BTreeMap::new();
    for (k, v) in idx.qualified {
        if !idx.duplicate_qualified.contains(&k) {
            out.insert(k, v);
        }
    }
    for (k, v) in idx.unqualified {
        if !idx.ambiguous_unqualified.contains(&k) {
            out.entry(k).or_insert(v);
        }
    }
    out
}

pub fn validate_relative_lean_module_path(lean_module: &str) -> Result<(), LeanSpecError> {
    if lean_module.trim().is_empty() {
        return Err(LeanSpecError::new(
            "behavioral_spec_binding requires a non-empty relative lean_module path",
        ));
    }
    if lean_module.starts_with('/')
        || lean_module.contains('\\')
        || lean_module.contains("..")
        || lean_module.contains("/home/")
        || lean_module.contains("/Users/")
        || lean_module.contains("/tmp/")
        || !lean_module.ends_with(".lean")
    {
        return Err(LeanSpecError::new(format!(
            "Invalid relative lean_module path (must be repo-relative .lean): {lean_module}"
        )));
    }
    Ok(())
}

/// Extracts and hashes canonical Lean behavioral specification definitions from disk.
pub fn extract_canonical_lean_behavioral_spec(
    lean_module: &str,
    lean_defs: &[String],
    repo_root: &Path,
) -> Result<ExtractedLeanBehavioralSpec, LeanSpecError> {
    validate_relative_lean_module_path(lean_module)?;
    if lean_defs.is_empty() {
        return Err(LeanSpecError::new(
            "extract_canonical_lean_behavioral_spec requires non-empty lean_defs array",
        ));
    }

    let mut sorted_defs_set = BTreeSet::new();
    for item in lean_defs {
        if item.is_empty() {
            return Err(LeanSpecError::new(
                "lean_defs elements must be non-empty strings",
            ));
        }
        sorted_defs_set.insert(item.clone());
    }
    let sorted_defs: Vec<String> = sorted_defs_set.into_iter().collect();

    let resolved_root = fs::canonicalize(repo_root).map_err(|e| {
        LeanSpecError::new(format!(
            "failed to canonicalize repo_root `{}`: {e}",
            repo_root.display()
        ))
    })?;
    let candidate_path = resolved_root.join(lean_module);
    if !candidate_path.exists() {
        return Err(LeanSpecError::new(format!(
            "Referenced Lean spec module not found: {lean_module}"
        )));
    }
    let full_path = fs::canonicalize(&candidate_path).map_err(|e| {
        LeanSpecError::new(format!(
            "failed to canonicalize Lean spec module `{lean_module}`: {e}"
        ))
    })?;
    if !full_path.starts_with(&resolved_root) {
        return Err(LeanSpecError::new(format!(
            "lean_module escapes repo_root: {lean_module}"
        )));
    }

    let source = fs::read_to_string(&full_path).map_err(|e| {
        LeanSpecError::new(format!(
            "failed reading Lean spec module `{lean_module}`: {e}"
        ))
    })?;
    let decl_index = extract_lean_declarations_indexed(&source);

    let mut extracted_defs = Vec::with_capacity(sorted_defs.len());
    let mut missing_defs = Vec::new();
    for name in &sorted_defs {
        if decl_index.duplicate_qualified.contains(name) {
            return Err(LeanSpecError::new(format!(
                "Lean spec module \"{lean_module}\" contains duplicate top-level declaration `{name}`"
            )));
        }
        if let Some(canon) = decl_index.qualified.get(name) {
            extracted_defs.push(ExtractedLeanDef {
                canonical_source: canon.clone(),
                name: name.clone(),
            });
            continue;
        }
        if decl_index.ambiguous_unqualified.contains(name) {
            return Err(LeanSpecError::new(format!(
                "Lean spec module \"{lean_module}\" contains duplicate/shadowed declaration `{name}` across namespaces; use a namespace-qualified name"
            )));
        }
        if let Some(canon) = decl_index.unqualified.get(name) {
            extracted_defs.push(ExtractedLeanDef {
                canonical_source: canon.clone(),
                name: name.clone(),
            });
        } else {
            missing_defs.push(name.clone());
        }
    }
    if !missing_defs.is_empty() {
        return Err(LeanSpecError::new(format!(
            "Lean spec module \"{lean_module}\" is missing referenced behavioral definition(s): {}",
            missing_defs.join(", ")
        )));
    }

    let canonical_behavioral_spec_source = extracted_defs
        .iter()
        .map(|d| d.canonical_source.as_str())
        .collect::<Vec<_>>()
        .join("\n");

    #[derive(Serialize)]
    struct BindingHashPayload<'a> {
        defs: &'a [ExtractedLeanDef],
        lean_module: &'a str,
    }
    let hash_payload = BindingHashPayload {
        defs: &extracted_defs,
        lean_module,
    };
    let canon_json = canonical_json_of(&hash_payload).map_err(|e| {
        LeanSpecError::new(format!(
            "failed to canonicalize behavioral spec payload: {e}"
        ))
    })?;
    let canonical_behavioral_spec_blake3 =
        blake3_domain(DOMAIN_BEHAVIORAL_SPEC, canon_json.as_bytes()).map_err(|e| {
            LeanSpecError::new(format!(
                "failed to hash behavioral spec payload: {e}"
            ))
        })?;

    Ok(ExtractedLeanBehavioralSpec {
        lean_module: lean_module.to_string(),
        lean_defs: sorted_defs,
        canonical_behavioral_spec_blake3,
        canonical_behavioral_spec_source,
        extracted_defs,
    })
}
