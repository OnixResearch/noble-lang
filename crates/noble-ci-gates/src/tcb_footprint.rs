#![forbid(unsafe_code)]
//! Machine-verified total receipt-dependency TCB footprint report (`tcb-footprint-report`).
//!
//! Direct Rust port of `scripts/tcb-footprint-report.mjs` (`noble-tcb-footprint-report/v2`).
//! Counts Rust production LOC (excluding `#[cfg(test)]` via Rust-aware comment/string/raw-string
//! lexing matching `scripts/check-tcb-hygiene.sh`) alongside total Rust LOC and pinned Lean 4.35
//! base-closure LOC.

use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use serde::Serialize;

/// Exact line counts for a Rust source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RustLocCount {
    pub total_loc: usize,
    pub prod_loc: usize,
}

/// Rust-aware comment/string/raw-string/char-literal + `#[cfg(test)]`-excluding production LOC
/// counter matching `scripts/check-tcb-hygiene.sh` bit-for-bit.
pub fn count_rust_loc(src: &str) -> RustLocCount {
    let cleaned = crate::source_strip::mask_rust_noncode(src);
    let clean_lines = split_lines_exact(&cleaned);
    let raw_lines = split_lines_exact(src);
    let total_loc = raw_lines.len();
    let mut prod_loc = 0usize;
    let mut in_cfg_test = false;
    let mut awaiting_item = false;
    let mut brace_depth = 0isize;

    for clean in clean_lines {
        let cs = clean.trim();
        if !in_cfg_test && !awaiting_item {
            if cs.starts_with("#[cfg(test)]") {
                awaiting_item = true;
                continue;
            }
            prod_loc += 1;
            continue;
        }
        let mut opens = 0isize;
        let mut closes = 0isize;
        for c in clean.chars() {
            if c == '{' {
                opens += 1;
            } else if c == '}' {
                closes += 1;
            }
        }
        if awaiting_item {
            if opens > 0 {
                in_cfg_test = true;
                awaiting_item = false;
                brace_depth = opens - closes;
                if brace_depth <= 0 {
                    in_cfg_test = false;
                    brace_depth = 0;
                }
            } else if cs.ends_with(';') {
                awaiting_item = false;
            }
        } else if in_cfg_test {
            brace_depth += opens - closes;
            if brace_depth <= 0 {
                in_cfg_test = false;
                brace_depth = 0;
            }
        }
    }

    RustLocCount {
        total_loc,
        prod_loc,
    }
}

/// Split lines matching Python `str.splitlines()` / JS `splitLines` for LF/CRLF/CR.
pub(crate) fn split_lines_exact(text: &str) -> Vec<&str> {
    if text.is_empty() {
        return Vec::new();
    }
    let stripped = if let Some(s) = text.strip_suffix("\r\n") {
        s
    } else if let Some(s) = text.strip_suffix('\n') {
        s
    } else if let Some(s) = text.strip_suffix('\r') {
        s
    } else {
        text
    };
    let mut out = Vec::new();
    let bytes = stripped.as_bytes();
    let mut start = 0usize;
    let mut idx = 0usize;
    while idx < bytes.len() {
        if bytes[idx] == b'\r' {
            out.push(&stripped[start..idx]);
            if idx + 1 < bytes.len() && bytes[idx + 1] == b'\n' {
                idx += 2;
            } else {
                idx += 1;
            }
            start = idx;
        } else if bytes[idx] == b'\n' {
            out.push(&stripped[start..idx]);
            idx += 1;
            start = idx;
        } else {
            idx += 1;
        }
    }
    out.push(&stripped[start..]);
    out
}

fn walk_files(repo_root: &Path, dir_rel: &str, ext: &str) -> Result<Vec<String>, String> {
    let abs_dir = repo_root.join(dir_rel);
    if !abs_dir.exists() {
        return Ok(Vec::new());
    }
    let mut results = Vec::new();
    fn visit(
        repo_root: &Path,
        current: &Path,
        ext: &str,
        results: &mut Vec<String>,
    ) -> Result<(), String> {
        let mut entries: Vec<_> = fs::read_dir(current)
            .map_err(|e| format!("failed reading directory {}: {e}", current.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("failed reading entry in {}: {e}", current.display()))?;
        entries.sort_by_key(|a| a.file_name());
        for ent in entries {
            let full = ent.path();
            let ft = ent
                .file_type()
                .map_err(|e| format!("failed reading file type for {}: {e}", full.display()))?;
            if ft.is_dir() {
                visit(repo_root, &full, ext, results)?;
            } else if ft.is_file() {
                if let Some(name) = full.file_name().and_then(|s| s.to_str()) {
                    if name.ends_with(ext) {
                        let rel = crate::rel_slash_path(repo_root, &full)?;
                        results.push(rel);
                    }
                }
            }
        }
        Ok(())
    }
    visit(repo_root, &abs_dir, ext, &mut results)?;
    Ok(results)
}

struct CrateSummary {
    file_count: usize,
    prod_loc: usize,
    total_loc: usize,
}

fn summarize_rust_files(repo_root: &Path, rel_paths: &[String]) -> Result<CrateSummary, String> {
    let mut total_loc = 0usize;
    let mut prod_loc = 0usize;
    for rel in rel_paths {
        let abs = repo_root.join(rel);
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("failed reading {}: {e}", abs.display()))?;
        let counts = count_rust_loc(&src);
        total_loc += counts.total_loc;
        prod_loc += counts.prod_loc;
    }
    Ok(CrateSummary {
        file_count: rel_paths.len(),
        prod_loc,
        total_loc,
    })
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanModuleLoc {
    pub module: String,
    pub path: String,
    pub loc: usize,
}

struct LeanFileInfo {
    path: String,
    loc: usize,
    imports: Vec<String>,
}

/// Strip comments/strings/raw-strings/char-literals (via `mask_rust_noncode`) AND exclude
/// `#[cfg(test)]` items, returning only live Rust production code tokens.
fn strip_rust_cfg_test_and_noncode(src: &str) -> String {
    let cleaned = crate::source_strip::mask_rust_noncode(src);
    let clean_lines = split_lines_exact(&cleaned);
    let mut prod_lines = Vec::with_capacity(clean_lines.len());
    let mut in_cfg_test = false;
    let mut awaiting_item = false;
    let mut brace_depth = 0isize;

    for clean in clean_lines {
        let cs = clean.trim();
        if !in_cfg_test && !awaiting_item {
            if cs.starts_with("#[cfg(test)]") {
                awaiting_item = true;
                continue;
            }
            prod_lines.push(clean);
            continue;
        }
        let mut opens = 0isize;
        let mut closes = 0isize;
        for c in clean.chars() {
            if c == '{' {
                opens += 1;
            } else if c == '}' {
                closes += 1;
            }
        }
        if awaiting_item {
            if opens > 0 {
                in_cfg_test = true;
                awaiting_item = false;
                brace_depth = opens - closes;
                if brace_depth <= 0 {
                    in_cfg_test = false;
                    brace_depth = 0;
                }
            } else if cs.ends_with(';') {
                awaiting_item = false;
            }
        } else if in_cfg_test {
            brace_depth += opens - closes;
            if brace_depth <= 0 {
                in_cfg_test = false;
                brace_depth = 0;
            }
        }
    }

    prod_lines.join("\n")
}

fn is_rust_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_ident_token(haystack: &str, token: &str, require_trailing_boundary: bool) -> bool {
    let h = haystack.as_bytes();
    let t = token.as_bytes();
    if t.is_empty() || h.len() < t.len() {
        return false;
    }
    let mut i = 0usize;
    while i + t.len() <= h.len() {
        if &h[i..i + t.len()] == t {
            let left_ok = i == 0 || !is_rust_ident_byte(h[i - 1]);
            let right_ok = if require_trailing_boundary {
                i + t.len() == h.len() || !is_rust_ident_byte(h[i + t.len()])
            } else {
                true
            };
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Return `true` iff masked Rust production code (comments, string/raw-string/char literals,
/// and `#[cfg(test)]` items stripped via [`crate::source_strip::mask_rust_noncode`]) carries a
/// real Verus verification marker (`verus!`, `verus_spec`, or `verus_verify`).
pub fn has_verus_markers(src: &str) -> bool {
    let prod = strip_rust_cfg_test_and_noncode(src);
    contains_ident_token(&prod, "verus!", false)
        || contains_ident_token(&prod, "verus_spec", true)
        || contains_ident_token(&prod, "verus_verify", true)
}

/// Return `true` iff masked Rust production code contains any `fn ` item definition.
pub fn has_rust_fn_definition(src: &str) -> bool {
    let prod = strip_rust_cfg_test_and_noncode(src);
    let b = prod.as_bytes();
    if b.len() < 3 {
        return false;
    }
    let mut i = 0usize;
    while i + 2 < b.len() {
        if b[i] == b'f' && b[i + 1] == b'n' && b[i + 2].is_ascii_whitespace() {
            let left_ok = i == 0 || !is_rust_ident_byte(b[i - 1]);
            if left_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Parse Lean 4 `import` module names after stripping `--` line comments, arbitrarily nested
/// `/- ... -/` block comments, and string literals via [`crate::source_strip::mask_lean_noncode`].
/// Supports optional leading `public` / `meta` / `private` modifiers and optional `import all`.
pub fn parse_lean_imports(src: &str) -> Vec<String> {
    let masked = crate::source_strip::mask_lean_noncode(src);
    let lines = split_lines_exact(&masked);
    let mut imports = Vec::new();
    for line in &lines {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut tokens = trimmed.split_whitespace();
        let mut saw_import = false;
        for tok in tokens.by_ref() {
            match tok {
                "public" | "meta" | "private" => continue,
                "import" => {
                    saw_import = true;
                    break;
                }
                _ => break,
            }
        }
        if saw_import {
            let mut next_tok = tokens.next();
            if next_tok == Some("all") {
                next_tok = tokens.next();
            }
            if let Some(raw_mod) = next_tok {
                let ident: String = raw_mod
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                    .collect();
                if !ident.is_empty() {
                    imports.push(ident);
                }
            }
        }
    }
    imports
}

fn count_lean_file(repo_root: &Path, rel_path: &str) -> Result<LeanFileInfo, String> {
    let abs = repo_root.join(rel_path);
    let src = fs::read_to_string(&abs)
        .map_err(|e| format!("failed reading Lean module {}: {e}", abs.display()))?;
    let lines = split_lines_exact(&src);
    let imports = parse_lean_imports(&src);
    Ok(LeanFileInfo {
        path: rel_path.to_string(),
        loc: lines.len(),
        imports,
    })
}

fn collect_lean_closure(
    repo_root: &Path,
    seed_modules: &[&str],
) -> Result<LeanGroupFootprint, String> {
    let mut visited = BTreeSet::new();
    let mut queue: VecDeque<String> = seed_modules.iter().map(|s| (*s).to_string()).collect();
    let mut entries = Vec::new();
    while let Some(mod_name) = queue.pop_front() {
        if visited.contains(&mod_name) {
            continue;
        }
        let rel = format!("verification/gpu-lower/proofs/{mod_name}.lean");
        let abs = repo_root.join(&rel);
        if !abs.is_file() {
            continue;
        }
        visited.insert(mod_name.clone());
        let info = count_lean_file(repo_root, &rel)?;
        entries.push(LeanModuleLoc {
            module: mod_name,
            path: info.path,
            loc: info.loc,
        });
        for imp in info.imports {
            if !visited.contains(&imp) {
                queue.push_back(imp);
            }
        }
    }
    entries.sort_by(|a, b| a.module.cmp(&b.module));
    let total_loc = entries.iter().map(|e| e.loc).sum();
    Ok(LeanGroupFootprint {
        file_count: entries.len(),
        total_loc,
        modules: entries,
    })
}

fn strip_toml_comment(line: &str) -> &str {
    let b = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut i = 0usize;
    while i < b.len() {
        if in_double {
            if b[i] == b'\\' {
                i = (i + 2).min(b.len());
                continue;
            }
            if b[i] == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b[i] == b'\'' {
                in_single = false;
            }
        } else if b[i] == b'"' {
            in_double = true;
        } else if b[i] == b'\'' {
            in_single = true;
        } else if b[i] == b'#' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

fn unquote_toml_segment(seg: &str) -> &str {
    let s = seg.trim();
    if s.len() >= 2
        && ((s.starts_with('"') && s.ends_with('"')) || (s.starts_with('\'') && s.ends_with('\'')))
    {
        &s[1..s.len() - 1]
    } else {
        s
    }
}

fn split_toml_dotted_segments(header_inner: &str) -> Vec<&str> {
    let b = header_inner.as_bytes();
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut i = 0usize;
    while i < b.len() {
        if in_double {
            if b[i] == b'\\' {
                i = (i + 2).min(b.len());
                continue;
            }
            if b[i] == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b[i] == b'\'' {
                in_single = false;
            }
        } else if b[i] == b'"' {
            in_double = true;
        } else if b[i] == b'\'' {
            in_single = true;
        } else if b[i] == b'.' {
            let seg = unquote_toml_segment(&header_inner[start..i]);
            if !seg.is_empty() {
                out.push(seg);
            }
            start = i + 1;
        }
        i += 1;
    }
    let last = unquote_toml_segment(&header_inner[start..]);
    if !last.is_empty() {
        out.push(last);
    }
    out
}

fn line_declares_package_rename(rhs: &str, dep_name: &str) -> bool {
    let double_pat = format!("\"{dep_name}\"");
    let single_pat = format!("'{dep_name}'");
    for part in rhs.split([',', '{', '}']) {
        if let Some((k, v)) = part.split_once('=') {
            if unquote_toml_segment(k) == "package" {
                let vt = v.trim();
                if vt == double_pat || vt == single_pat {
                    return true;
                }
            }
        }
    }
    false
}

/// Return `true` iff `src` (Cargo.toml contents) declares `dep_name` as a normal or build
/// dependency via `[dependencies]`, `[build-dependencies]`, `[dependencies.<crate>]`,
/// `[build-dependencies.<crate>]`, `[target.<cfg>.dependencies]`,
/// `[target.<cfg>.dependencies.<crate>]`, `[target.<cfg>.build-dependencies*]`, or a
/// `package = "<crate>"` renamed dependency inside any of those tables.
/// Ignores `[dev-dependencies*]` and comments.
pub fn manifest_src_has_normal_dep(src: &str, dep_name: &str) -> bool {
    let mut in_normal_deps_table = false;
    let mut in_normal_dep_subtable = false;
    for raw_line in src.lines() {
        let trimmed = strip_toml_comment(raw_line).trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('[') && !trimmed.starts_with("[[") {
            in_normal_deps_table = false;
            in_normal_dep_subtable = false;
            if let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                let segs = split_toml_dotted_segments(inner);
                match segs.as_slice() {
                    ["dependencies"] | ["build-dependencies"] => {
                        in_normal_deps_table = true;
                    }
                    ["dependencies", crate_seg, ..] | ["build-dependencies", crate_seg, ..] => {
                        if *crate_seg == dep_name {
                            return true;
                        }
                        in_normal_dep_subtable = true;
                    }
                    ["target", _, "dependencies"] | ["target", _, "build-dependencies"] => {
                        in_normal_deps_table = true;
                    }
                    ["target", _, "dependencies", crate_seg, ..]
                    | ["target", _, "build-dependencies", crate_seg, ..] => {
                        if *crate_seg == dep_name {
                            return true;
                        }
                        in_normal_dep_subtable = true;
                    }
                    _ => {}
                }
            }
            continue;
        }
        if in_normal_deps_table {
            if let Some((lhs, rhs)) = trimmed.split_once('=') {
                let key_segs = split_toml_dotted_segments(lhs);
                if key_segs.first().copied() == Some(dep_name) {
                    return true;
                }
                if line_declares_package_rename(rhs, dep_name) {
                    return true;
                }
            }
        } else if in_normal_dep_subtable {
            if let Some((lhs, rhs)) = trimmed.split_once('=') {
                if unquote_toml_segment(lhs) == "package" && unquote_toml_segment(rhs) == dep_name {
                    return true;
                }
            }
        }
    }
    false
}

fn manifest_has_normal_dep(
    repo_root: &Path,
    rel_path: &str,
    dep_name: &str,
) -> Result<bool, String> {
    let abs = repo_root.join(rel_path);
    let src = fs::read_to_string(&abs)
        .map_err(|e| format!("failed reading Cargo manifest {}: {e}", abs.display()))?;
    Ok(manifest_src_has_normal_dep(&src, dep_name))
}

fn round2(n: f64) -> f64 {
    ((n * 100.0) + 0.5).floor() / 100.0
}

fn safe_ratio(before: usize, after: usize) -> f64 {
    if after > 0 {
        round2((before as f64) / (after as f64))
    } else {
        0.0
    }
}

fn safe_pct_drop(before: usize, after: usize) -> f64 {
    if before > 0 {
        let diff = (before as f64) - (after as f64);
        round2((diff / (before as f64)) * 100.0)
    } else {
        0.0
    }
}

fn format_commas(n: usize) -> String {
    let s = n.to_string();
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, &b) in bytes.iter().enumerate() {
        let rem = bytes.len() - idx;
        if idx > 0 && rem.is_multiple_of(3) {
            out.push(',');
        }
        out.push(char::from(b));
    }
    out
}

fn format_commas_isize(n: isize) -> String {
    if n < 0 {
        format!("-{}", format_commas(n.unsigned_abs()))
    } else {
        format_commas(n as usize)
    }
}

fn format_js_float(v: f64) -> String {
    if (v - v.trunc()).abs() < 1e-12 {
        format!("{}", v as i64)
    } else {
        let s = format!("{v:.2}");
        s.trim_end_matches('0').trim_end_matches('.').to_string()
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct CrateFootprintEntry {
    pub path: String,
    pub role: String,
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct ExcludedCrateEntry {
    pub path: String,
    pub role: String,
    pub in_option_b_admission_path: bool,
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct ExcludedPvhOsEntry {
    pub path: String,
    pub role: String,
    pub in_option_b_userland_admission_path: bool,
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct ExternalBinariesDisclosure {
    pub role: String,
    pub binaries: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct RustCratesFootprint {
    pub noble_pcc_elf_core: CrateFootprintEntry,
    pub noble_ssa_ast: CrateFootprintEntry,
    pub noble_verify_core: CrateFootprintEntry,
    pub noble_witness_check: CrateFootprintEntry,
    pub noble_pcc: CrateFootprintEntry,
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanGroupFootprint {
    pub file_count: usize,
    pub total_loc: usize,
    pub modules: Vec<LeanModuleLoc>,
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanPinnedBaseClosure {
    pub path: String,
    pub role: String,
    pub minimal_base_defs: LeanGroupFootprint,
    pub canonical_isa_base_closure: LeanGroupFootprint,
    pub core_7_modules: LeanGroupFootprint,
    pub full_transitive_import_closure: LeanGroupFootprint,
}

#[derive(Clone, Debug, Serialize)]
pub struct OptionBTotals {
    pub option_b_live_rust_tcb_prod_loc: usize,
    pub option_b_zero_posix_nostd_userland_prod_loc: usize,
    pub option_b_full_including_pvh_os_rust_tcb_prod_loc: usize,
    pub option_b_pvh_os_extension_prod_loc: usize,
    pub option_b_lean_minimal_base_defs_loc: usize,
    pub option_b_lean_canonical_isa_base_loc: usize,
    pub option_b_lean_base_core7_loc: usize,
    pub option_b_lean_base_transitive_loc: usize,
    pub option_b_total_live_rust_and_minimal_lean_loc: usize,
    pub option_b_total_live_rust_and_canonical_isa_lean_loc: usize,
    pub option_b_total_live_rust_and_core7_lean_loc: usize,
    pub option_b_total_live_rust_and_transitive_lean_loc: usize,
    pub noble_pcc_depends_on_noble_ssa: bool,
    pub noble_witness_check_depends_on_noble_ssa: bool,
    pub noble_witness_check_depends_on_full_pcc_core: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct OptionBReceiptDependencies {
    pub rust_crates: RustCratesFootprint,
    pub lean_pinned_base_closure: LeanPinnedBaseClosure,
    pub totals: OptionBTotals,
}

#[derive(Clone, Debug, Serialize)]
pub struct SeparateDisclosure {
    pub noble_pcc_core_pvh_os: ExcludedPvhOsEntry,
    pub noble_ssa: ExcludedCrateEntry,
    pub external_pinned_verifier_binaries: ExternalBinariesDisclosure,
}

#[derive(Clone, Debug, Serialize)]
pub struct MinimalSsaAstTier {
    pub path: String,
    pub role: String,
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
    pub reduction_vs_ssa_full_crate_x: f64,
    pub live_rust_loc_dropped_vs_full_ssa: isize,
}

#[derive(Clone, Debug, Serialize)]
pub struct MinimalLeanBaseTier {
    pub path: String,
    pub role: String,
    pub file_count: usize,
    pub total_loc: usize,
    pub modules: Vec<LeanModuleLoc>,
    pub reduction_vs_core7_lean_x: f64,
    pub reduction_vs_full_transitive_lean_x: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct LiveCutoverReduction {
    pub ssa_and_lean_before_full_loc: usize,
    pub ssa_and_lean_after_loc: usize,
    pub ssa_and_lean_reduction_vs_full_x: f64,
    pub live_rust_tcb_prod_loc: usize,
    pub pre_cutover_rust_with_full_ssa_prod_loc: usize,
    pub live_rust_reduction_vs_full_ssa_loc: isize,
    pub live_rust_reduction_vs_full_ssa_pct: f64,
    pub total_receipt_dependency_minimal_lean_loc: usize,
    pub total_reduction_vs_pre_cutover_full_loc: isize,
    pub total_reduction_vs_pre_cutover_full_pct: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct MinimalDefinitionTcbTier {
    pub cutover_status: String,
    pub role: String,
    pub noble_ssa_ast: MinimalSsaAstTier,
    pub lean_minimal_base_defs: MinimalLeanBaseTier,
    pub live_cutover_reduction: LiveCutoverReduction,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum VerusTcbCategory {
    ElfAndMemoryGeometry,
    NpkgV3AndDeltaBinding,
    CryptoBlake3AndLms,
    CicProofCheckerKernel,
    AdmissionAndStatementBinding,
    CliAndReportOrchestration,
    SandboxStagingAndToolchain,
    RolesRecipesAndPromotion,
    WasmAndPilotPorts,
}

impl VerusTcbCategory {
    pub const ALL: [Self; 9] = [
        Self::ElfAndMemoryGeometry,
        Self::NpkgV3AndDeltaBinding,
        Self::CryptoBlake3AndLms,
        Self::CicProofCheckerKernel,
        Self::AdmissionAndStatementBinding,
        Self::CliAndReportOrchestration,
        Self::SandboxStagingAndToolchain,
        Self::RolesRecipesAndPromotion,
        Self::WasmAndPilotPorts,
    ];

    pub const fn id(self) -> &'static str {
        match self {
            Self::ElfAndMemoryGeometry => "elf_and_memory_geometry",
            Self::NpkgV3AndDeltaBinding => "npkg_v3_and_delta_binding",
            Self::CryptoBlake3AndLms => "crypto_blake3_and_lms",
            Self::CicProofCheckerKernel => "cic_proof_checker_kernel",
            Self::AdmissionAndStatementBinding => "admission_and_statement_binding",
            Self::CliAndReportOrchestration => "cli_and_report_orchestration",
            Self::SandboxStagingAndToolchain => "sandbox_staging_and_toolchain",
            Self::RolesRecipesAndPromotion => "roles_recipes_and_promotion",
            Self::WasmAndPilotPorts => "wasm_and_pilot_ports",
        }
    }

    pub const fn is_minimal_bedrock(self) -> bool {
        match self {
            Self::ElfAndMemoryGeometry
            | Self::NpkgV3AndDeltaBinding
            | Self::CryptoBlake3AndLms
            | Self::CicProofCheckerKernel
            | Self::AdmissionAndStatementBinding => true,
            Self::CliAndReportOrchestration
            | Self::SandboxStagingAndToolchain
            | Self::RolesRecipesAndPromotion
            | Self::WasmAndPilotPorts => false,
        }
    }

    pub const fn tier_label(self) -> &'static str {
        if self.is_minimal_bedrock() {
            "minimal_admission_bedrock"
        } else {
            "orchestration_and_cli_verus"
        }
    }
}

/// Classify every Rust source file under `crates/noble-pcc-elf-core/src/` into an exhaustive
/// Verus TCB category (fail-closed on any unrecognized file so burn-down accounting never drifts).
pub fn classify_pcc_elf_core_file(rel_under_src: &str) -> Result<VerusTcbCategory, String> {
    match rel_under_src {
        "lib.rs"
        | "tcb_parsers/mod.rs"
        | "elf64_loader.rs"
        | "elf64_loader/riscv64.rs"
        | "extent_math.rs"
        | "interval_math.rs"
        | "wx_hotswap_core.rs"
        | "npkg_v3_seal_core.rs"
        | "tcb_parsers/elf_so_audit_core.rs"
        | "tcb_parsers/elf_view_core.rs"
        | "tcb_parsers/stage1_boot_core.rs"
        | "tcb_parsers/cap_trampoline_core.rs" => Ok(VerusTcbCategory::ElfAndMemoryGeometry),

        "binary_delta_core.rs"
        | "nld1_nfat_core.rs"
        | "npkg_header_core.rs"
        | "npkg_header_core/v3.rs"
        | "npkg_v3_manifest_core.rs"
        | "ouroboros_binding_core.rs"
        | "store_link_core.rs"
        | "tcb_parsers/binary_delta_table_core.rs"
        | "tcb_parsers/bytearray_reflect_core.rs"
        | "tcb_parsers/npkg_v3_parse_core.rs"
        | "tcb_parsers/v3_delta_ev_core.rs"
        | "tcb_parsers/store_lms_delta_core.rs" => Ok(VerusTcbCategory::NpkgV3AndDeltaBinding),

        "blake3_core.rs" | "pqc_lms_core.rs" => Ok(VerusTcbCategory::CryptoBlake3AndLms),

        "dag_scc_core.rs"
        | "lean_kernel_arena_core.rs"
        | "lean_kernel_driver_core.rs"
        | "lean_kernel_ind_core.rs"
        | "lean_kernel_level_core.rs"
        | "lean_kernel_whnf_core.rs"
        | "vc_cert_checker_core.rs"
        | "tcb_parsers/export_dag_parse_core.rs"
        | "tcb_parsers/lean_kernel_policy_core.rs"
        | "tcb_parsers/cic_ev_wc_core.rs"
        | "tcb_parsers/cic_kernel_exec_core.rs"
        | "tcb_parsers/cic_soundness_core.rs"
        | "tcb_parsers/cic_typecheck_core.rs"
        | "tcb_parsers/dag_cic_env_core.rs"
        | "tcb_parsers/dag_cic_link_core.rs"
        | "tcb_parsers/pcc_self_cic_core.rs" => Ok(VerusTcbCategory::CicProofCheckerKernel),

        "admission_core.rs"
        | "bound_dominance_core.rs"
        | "linked_window_core.rs"
        | "nssa_merkle_core.rs"
        | "optb_stmt_core.rs"
        | "receipt_admit_core.rs"
        | "ssa_definit_core.rs"
        | "text_early_cutoff.rs"
        | "tcb_parsers/evidence_admit_core.rs"
        | "tcb_parsers/linked_admission_core.rs"
        | "tcb_parsers/optb_dag_env_core.rs"
        | "tcb_parsers/option_b_dag_core.rs"
        | "tcb_parsers/stmt_stage_core.rs"
        | "tcb_parsers/nssa_parser_core.rs"
        | "tcb_parsers/strict_json_core.rs" => Ok(VerusTcbCategory::AdmissionAndStatementBinding),

        "meta_audit_core.rs"
        | "option_b_receipt_core.rs"
        | "tcb_parsers/npkg_res_cli_core.rs"
        | "tcb_parsers/option_b_custody_core.rs"
        | "tcb_parsers/pcc_claim_spec_core.rs"
        | "tcb_parsers/pcc_elf_cli_core.rs"
        | "tcb_parsers/pcc_receipt_ledger_core.rs"
        | "tcb_parsers/pcc_report_custody_core.rs"
        | "tcb_parsers/release_checker_core.rs"
        | "tcb_parsers/witness_backstop_core.rs"
        | "tcb_parsers/witness_verify_core.rs" => Ok(VerusTcbCategory::CliAndReportOrchestration),

        "option_b_base_stage_core.rs"
        | "option_b_ndjson_core.rs"
        | "option_b_sandbox_policy_core.rs"
        | "tcb_parsers/base_olean_stage_core.rs"
        | "tcb_parsers/sandbox_preflight_core.rs"
        | "tcb_parsers/seccomp_cbpf_core.rs"
        | "tcb_parsers/toolchain_loader_core.rs" => {
            Ok(VerusTcbCategory::SandboxStagingAndToolchain)
        }

        "tcb_parsers/reflective_promotion_core.rs"
        | "tcb_parsers/roles_ast_wc_core.rs"
        | "tcb_parsers/ssa_ast_recipe_core.rs"
        | "tcb_parsers/ssa_merkle_roles_core.rs"
        | "tcb_parsers/wc_pin_ssa_core.rs" => Ok(VerusTcbCategory::RolesRecipesAndPromotion),

        "tcb_parsers/pilot_port_res_core.rs"
        | "tcb_parsers/wasm_interp_core.rs"
        | "tcb_parsers/wasm_t2_admit_core.rs" => Ok(VerusTcbCategory::WasmAndPilotPorts),

        other => Err(format!(
            "E_TCB_FOOTPRINT_UNCATEGORIZED_VERUS_FILE: `crates/noble-pcc-elf-core/src/{other}` is not classified in VerusTcbCategory"
        )),
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct VerusTcbCategorySummary {
    pub category: String,
    pub tier: String,
    pub is_minimal_bedrock: bool,
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
    pub tcb_parsers_file_count: usize,
    pub tcb_parsers_prod_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct VerusTcbFileEntry {
    pub path: String,
    pub category: String,
    pub tier: String,
    pub is_minimal_bedrock: bool,
    pub prod_loc: usize,
    pub total_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct TcbParsersBreakdown {
    pub file_count: usize,
    pub prod_loc: usize,
    pub total_loc: usize,
    pub bedrock_file_count: usize,
    pub bedrock_prod_loc: usize,
    pub orchestration_and_cli_file_count: usize,
    pub orchestration_and_cli_prod_loc: usize,
    pub files: Vec<VerusTcbFileEntry>,
}

/// Closed 3-way disjoint partition of every file in `crates/noble-pcc-elf-core/src/`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MicrokernelPartitionTier {
    StandaloneAdmissionMicrokernel,
    ExtendedAdmissionBedrock,
    OrchestrationAndCliVerus,
}

impl MicrokernelPartitionTier {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StandaloneAdmissionMicrokernel => "standalone_admission_microkernel",
            Self::ExtendedAdmissionBedrock => "extended_admission_bedrock",
            Self::OrchestrationAndCliVerus => "orchestration_and_cli_verus",
        }
    }
}

/// Exact list of standalone Verus admission micro-kernel files under
/// `crates/noble-pcc-elf-core/src/` (zero overlap with orchestration/CLI or extended bedrock).
pub const STANDALONE_ADMISSION_MICROKERNEL_FILES: &[&str] = &[
    "blake3_core.rs",
    "pqc_lms_core.rs",
    "elf64_loader.rs",
    "elf64_loader/riscv64.rs",
    "npkg_header_core.rs",
    "npkg_header_core/v3.rs",
    "nld1_nfat_core.rs",
    "npkg_v3_seal_core.rs",
    "wx_hotswap_core.rs",
    "lean_kernel_arena_core.rs",
    "lean_kernel_level_core.rs",
    "lean_kernel_whnf_core.rs",
    "lean_kernel_ind_core.rs",
    "lean_kernel_driver_core.rs",
    "tcb_parsers/npkg_v3_parse_core.rs",
    "tcb_parsers/bytearray_reflect_core.rs",
    "tcb_parsers/cic_soundness_core.rs",
    "tcb_parsers/pcc_self_cic_core.rs",
];

/// Classify any file under `crates/noble-pcc-elf-core/src/` into its exact disjoint micro-kernel
/// partition tier (fail-closed via [`classify_pcc_elf_core_file`]).
pub fn classify_microkernel_partition(
    rel_under_src: &str,
) -> Result<MicrokernelPartitionTier, String> {
    let cat = classify_pcc_elf_core_file(rel_under_src)?;
    if STANDALONE_ADMISSION_MICROKERNEL_FILES.contains(&rel_under_src) {
        if !cat.is_minimal_bedrock() {
            return Err(format!(
                "E_TCB_MICROKERNEL_TIER_CONFLICT: `{rel_under_src}` is listed in STANDALONE_ADMISSION_MICROKERNEL_FILES but belongs to non-bedrock category `{}`",
                cat.id()
            ));
        }
        return Ok(MicrokernelPartitionTier::StandaloneAdmissionMicrokernel);
    }
    if cat.is_minimal_bedrock() {
        Ok(MicrokernelPartitionTier::ExtendedAdmissionBedrock)
    } else {
        Ok(MicrokernelPartitionTier::OrchestrationAndCliVerus)
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct MicrokernelFileEntry {
    pub path: String,
    pub rel_under_src: String,
    pub category: String,
    pub partition_tier: String,
    pub prod_loc: usize,
    pub total_loc: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct MinimalAdmissionMicrokernelProfile {
    pub role: String,
    pub standalone_microkernel_file_count: usize,
    pub standalone_microkernel_prod_loc: usize,
    pub standalone_microkernel_total_loc: usize,
    pub extended_bedrock_file_count: usize,
    pub extended_bedrock_prod_loc: usize,
    pub orchestration_and_cli_verus_file_count: usize,
    pub orchestration_and_cli_verus_loc: usize,
    pub total_userland_verus_file_count: usize,
    pub total_userland_verus_prod_loc: usize,
    pub unverified_tcb_prod_loc: usize,
    pub overlap_count: usize,
    pub partition_sum_ok: bool,
    pub microkernel_files: Vec<MicrokernelFileEntry>,
    pub extended_bedrock_files: Vec<MicrokernelFileEntry>,
    pub orchestration_and_cli_files: Vec<MicrokernelFileEntry>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CanonicalLeanBaseClosure {
    pub seed_module: String,
    pub role: String,
    pub canonical_isa_base_closure: LeanGroupFootprint,
    pub legacy_full_transitive_module_count: usize,
    pub legacy_full_transitive_closure_loc: usize,
    pub loc_saved_vs_legacy_transitive: isize,
    pub reduction_vs_legacy_transitive_x: f64,
    pub reduction_vs_legacy_transitive_pct: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanBaseClosureLoc {
    pub minimal_base_defs_loc: usize,
    pub canonical_isa_base_closure_loc: usize,
    pub canonical_isa_base_module_count: usize,
    pub core_7_modules_loc: usize,
    pub full_transitive_closure_loc: usize,
    pub canonical_x86_sem_loc: Option<usize>,
    pub canonical_isa_base_reduction_vs_legacy_transitive_x: f64,
    pub canonical_isa_base_reduction_vs_legacy_transitive_pct: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct HonestTcbCompressionBreakdown {
    pub total_verus_tcb_loc: usize,
    pub userland_verus_tcb_loc: usize,
    pub pvh_os_verus_tcb_loc: usize,
    pub minimal_admission_bedrock_loc: usize,
    pub orchestration_and_cli_verus_loc: usize,
    pub effective_minimal_admission_tcb_loc: usize,
    pub lean_base_closure_loc: LeanBaseClosureLoc,
    pub noble_pcc_elf_core_categories: Vec<VerusTcbCategorySummary>,
    pub tcb_parsers_breakdown: TcbParsersBreakdown,
    pub accounting_invariants_ok: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct TcbFootprintReport {
    pub schema: String,
    pub accounting_policy: String,
    pub option_b_receipt_dependencies: OptionBReceiptDependencies,
    pub separate_disclosure_outside_option_b_admission: SeparateDisclosure,
    pub minimal_definition_tcb_tier: MinimalDefinitionTcbTier,
    pub minimal_admission_microkernel: MinimalAdmissionMicrokernelProfile,
    pub canonical_lean_base_closure: CanonicalLeanBaseClosure,
    pub honest_tcb_compression_breakdown: HonestTcbCompressionBreakdown,
}

fn summarize_rust_crate(repo_root: &Path, dir_rel: &str) -> Result<CrateSummary, String> {
    let rel_paths = walk_files(repo_root, dir_rel, ".rs")?;
    summarize_rust_files(repo_root, &rel_paths)
}

/// Build the full `noble-tcb-footprint-report/v2` report.
pub fn build_tcb_footprint_report(repo_root: &Path) -> Result<TcbFootprintReport, String> {
    let pcc_elf_core = summarize_rust_crate(repo_root, "crates/noble-pcc-elf-core/src")?;
    let pcc_core = summarize_rust_crate(repo_root, "crates/noble-pcc-core/src")?;
    let witness_check = summarize_rust_crate(repo_root, "crates/noble-witness-check/src")?;
    let pcc = summarize_rust_crate(repo_root, "crates/noble-pcc/src")?;
    let ssa_ast = summarize_rust_crate(repo_root, "crates/noble-ssa-ast/src")?;
    let verify_core = summarize_rust_crate(repo_root, "crates/noble-verify-core/src")?;
    let ssa_full = summarize_rust_crate(repo_root, "crates/noble-ssa/src")?;

    let pcc_depends_on_noble_ssa =
        manifest_has_normal_dep(repo_root, "crates/noble-pcc/Cargo.toml", "noble-ssa")?;
    let witness_depends_on_noble_ssa = manifest_has_normal_dep(
        repo_root,
        "crates/noble-witness-check/Cargo.toml",
        "noble-ssa",
    )?;
    let witness_depends_on_full_pcc_core = manifest_has_normal_dep(
        repo_root,
        "crates/noble-witness-check/Cargo.toml",
        "noble-pcc-core",
    )?;

    if pcc_depends_on_noble_ssa || witness_depends_on_noble_ssa {
        return Err(format!(
            "TCB cutover regression: noble-ssa re-introduced into Option B dependencies (pcc={pcc_depends_on_noble_ssa}, witness-check={witness_depends_on_noble_ssa})"
        ));
    }
    if witness_depends_on_full_pcc_core {
        return Err(
            "TCB split regression: full PVH/OS noble-pcc-core re-introduced into noble-witness-check dependencies (must depend on noble-pcc-elf-core only)"
                .to_string(),
        );
    }

    let core_lean_seed_modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "X86_64RegAllocSuperoptSem",
    ];
    let mut lean_core_seed_entries = Vec::with_capacity(core_lean_seed_modules.len());
    for mod_name in core_lean_seed_modules {
        let rel = format!("verification/gpu-lower/proofs/{mod_name}.lean");
        let info = count_lean_file(repo_root, &rel)?;
        lean_core_seed_entries.push(LeanModuleLoc {
            module: mod_name.to_string(),
            path: info.path,
            loc: info.loc,
        });
    }
    let lean_core_seed_total: usize = lean_core_seed_entries.iter().map(|e| e.loc).sum();
    let lean_transitive_closure = collect_lean_closure(repo_root, &core_lean_seed_modules)?;
    let lean_minimal_base = collect_lean_closure(repo_root, &["NobleBaseDefs"])?;
    if lean_minimal_base.modules.is_empty() {
        return Err("missing required Lean minimal base module verification/gpu-lower/proofs/NobleBaseDefs.lean".to_string());
    }
    let lean_canonical_isa_base = collect_lean_closure(repo_root, &["NobleCanonicalIsaBase"])?;
    if lean_canonical_isa_base.modules.is_empty() {
        return Err("missing required canonical multi-ISA Lean base module verification/gpu-lower/proofs/NobleCanonicalIsaBase.lean".to_string());
    }

    let live_rust_tcb_prod_loc = pcc_elf_core.prod_loc
        + ssa_ast.prod_loc
        + verify_core.prod_loc
        + witness_check.prod_loc
        + pcc.prod_loc;
    let zero_posix_nostd_userland_prod_loc =
        pcc_elf_core.prod_loc + ssa_ast.prod_loc + verify_core.prod_loc;
    let full_rust_including_pvh_os_prod_loc = live_rust_tcb_prod_loc + pcc_core.prod_loc;
    let pre_cutover_rust_with_full_ssa = pcc_elf_core.prod_loc
        + pcc_core.prod_loc
        + verify_core.prod_loc
        + witness_check.prod_loc
        + pcc.prod_loc
        + ssa_full.prod_loc;

    let combined_ssa_lean_before_full = ssa_full.prod_loc + lean_transitive_closure.total_loc;
    let combined_ssa_lean_after = ssa_ast.prod_loc + lean_minimal_base.total_loc;
    let total_live_rust_and_minimal_lean = live_rust_tcb_prod_loc + lean_minimal_base.total_loc;
    let total_live_rust_and_canonical_isa_lean =
        live_rust_tcb_prod_loc + lean_canonical_isa_base.total_loc;
    let total_live_rust_and_core7_lean = live_rust_tcb_prod_loc + lean_core_seed_total;
    let total_live_rust_and_transitive_lean =
        live_rust_tcb_prod_loc + lean_transitive_closure.total_loc;
    let pre_cutover_total_full = pre_cutover_rust_with_full_ssa + lean_transitive_closure.total_loc;

    let pcc_elf_core_paths = walk_files(repo_root, "crates/noble-pcc-elf-core/src", ".rs")?;
    let mut category_accum: std::collections::BTreeMap<
        VerusTcbCategory,
        (usize, usize, usize, usize, usize),
    > = std::collections::BTreeMap::new();
    for cat in VerusTcbCategory::ALL {
        category_accum.insert(cat, (0, 0, 0, 0, 0));
    }
    let mut tcb_parser_files = Vec::new();
    let mut tcb_parsers_prod_loc = 0usize;
    let mut tcb_parsers_total_loc = 0usize;
    let mut tcb_parsers_bedrock_files = 0usize;
    let mut tcb_parsers_bedrock_prod_loc = 0usize;
    let mut tcb_parsers_orch_files = 0usize;
    let mut tcb_parsers_orch_prod_loc = 0usize;

    let mut microkernel_files = Vec::new();
    let mut extended_bedrock_files = Vec::new();
    let mut orchestration_and_cli_files = Vec::new();
    let mut microkernel_set = BTreeSet::new();
    let mut extended_bedrock_set = BTreeSet::new();
    let mut orchestration_set = BTreeSet::new();
    let mut standalone_microkernel_prod_loc = 0usize;
    let mut standalone_microkernel_total_loc = 0usize;
    let mut extended_bedrock_prod_loc = 0usize;
    let mut microkernel_orch_prod_loc = 0usize;
    let mut unverified_tcb_prod_loc = 0usize;

    for rel in &pcc_elf_core_paths {
        let rel_under_src = rel
            .strip_prefix("crates/noble-pcc-elf-core/src/")
            .ok_or_else(|| format!("unexpected noble-pcc-elf-core path `{rel}`"))?;
        let cat = classify_pcc_elf_core_file(rel_under_src)?;
        let part_tier = classify_microkernel_partition(rel_under_src)?;
        let abs = repo_root.join(rel);
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("failed reading {}: {e}", abs.display()))?;
        let counts = count_rust_loc(&src);
        if has_rust_fn_definition(&src) && !has_verus_markers(&src) {
            unverified_tcb_prod_loc += counts.prod_loc;
        }
        let mk_entry = MicrokernelFileEntry {
            path: rel.clone(),
            rel_under_src: rel_under_src.to_string(),
            category: cat.id().to_string(),
            partition_tier: part_tier.label().to_string(),
            prod_loc: counts.prod_loc,
            total_loc: counts.total_loc,
        };
        match part_tier {
            MicrokernelPartitionTier::StandaloneAdmissionMicrokernel => {
                microkernel_set.insert(rel_under_src.to_string());
                standalone_microkernel_prod_loc += counts.prod_loc;
                standalone_microkernel_total_loc += counts.total_loc;
                microkernel_files.push(mk_entry);
            }
            MicrokernelPartitionTier::ExtendedAdmissionBedrock => {
                extended_bedrock_set.insert(rel_under_src.to_string());
                extended_bedrock_prod_loc += counts.prod_loc;
                extended_bedrock_files.push(mk_entry);
            }
            MicrokernelPartitionTier::OrchestrationAndCliVerus => {
                orchestration_set.insert(rel_under_src.to_string());
                microkernel_orch_prod_loc += counts.prod_loc;
                orchestration_and_cli_files.push(mk_entry);
            }
        }
        let is_parser = rel_under_src.starts_with("tcb_parsers/");
        if let Some(acc) = category_accum.get_mut(&cat) {
            acc.0 += 1;
            acc.1 += counts.prod_loc;
            acc.2 += counts.total_loc;
            if is_parser {
                acc.3 += 1;
                acc.4 += counts.prod_loc;
            }
        }
        if is_parser {
            tcb_parsers_prod_loc += counts.prod_loc;
            tcb_parsers_total_loc += counts.total_loc;
            if cat.is_minimal_bedrock() {
                tcb_parsers_bedrock_files += 1;
                tcb_parsers_bedrock_prod_loc += counts.prod_loc;
            } else {
                tcb_parsers_orch_files += 1;
                tcb_parsers_orch_prod_loc += counts.prod_loc;
            }
            tcb_parser_files.push(VerusTcbFileEntry {
                path: rel.clone(),
                category: cat.id().to_string(),
                tier: cat.tier_label().to_string(),
                is_minimal_bedrock: cat.is_minimal_bedrock(),
                prod_loc: counts.prod_loc,
                total_loc: counts.total_loc,
            });
        }
    }

    // Scan the remaining 4 Option B Rust TCB crates so `unverified_tcb_prod_loc` covers ALL 5
    // Option B TCB crates (noble-pcc-elf-core, noble-ssa-ast, noble-verify-core,
    // noble-witness-check, noble-pcc). Files with zero `fn ` definitions in masked prod code
    // (pure `pub mod` / `pub use` index files) are exempt; any file defining a `fn ` without
    // real masked Verus markers adds its full `prod_loc` to `unverified_tcb_prod_loc`.
    for other_tcb_dir in [
        "crates/noble-ssa-ast/src",
        "crates/noble-verify-core/src",
        "crates/noble-witness-check/src",
        "crates/noble-pcc/src",
    ] {
        let other_paths = walk_files(repo_root, other_tcb_dir, ".rs")?;
        for rel in &other_paths {
            let abs = repo_root.join(rel);
            let src = fs::read_to_string(&abs)
                .map_err(|e| format!("failed reading {}: {e}", abs.display()))?;
            if has_rust_fn_definition(&src) && !has_verus_markers(&src) {
                unverified_tcb_prod_loc += count_rust_loc(&src).prod_loc;
            }
        }
    }

    for &required_mk in STANDALONE_ADMISSION_MICROKERNEL_FILES {
        if !microkernel_set.contains(required_mk) {
            return Err(format!(
                "E_TCB_MICROKERNEL_MISSING_FILE: required standalone micro-kernel file `crates/noble-pcc-elf-core/src/{required_mk}` is missing"
            ));
        }
    }
    let overlap_mk_ext = microkernel_set.intersection(&extended_bedrock_set).count();
    let overlap_mk_orch = microkernel_set.intersection(&orchestration_set).count();
    let overlap_ext_orch = extended_bedrock_set
        .intersection(&orchestration_set)
        .count();
    let microkernel_overlap_count = overlap_mk_ext + overlap_mk_orch + overlap_ext_orch;

    let mut noble_pcc_elf_core_categories = Vec::with_capacity(VerusTcbCategory::ALL.len());
    let mut minimal_admission_bedrock_loc = 0usize;
    let mut orchestration_and_cli_verus_loc = 0usize;
    for cat in VerusTcbCategory::ALL {
        let (fc, pl, tl, pfc, ppl) = category_accum.get(&cat).copied().unwrap_or((0, 0, 0, 0, 0));
        if cat.is_minimal_bedrock() {
            minimal_admission_bedrock_loc += pl;
        } else {
            orchestration_and_cli_verus_loc += pl;
        }
        noble_pcc_elf_core_categories.push(VerusTcbCategorySummary {
            category: cat.id().to_string(),
            tier: cat.tier_label().to_string(),
            is_minimal_bedrock: cat.is_minimal_bedrock(),
            file_count: fc,
            prod_loc: pl,
            total_loc: tl,
            tcb_parsers_file_count: pfc,
            tcb_parsers_prod_loc: ppl,
        });
    }

    let total_verus_tcb_loc = pcc_elf_core.prod_loc + pcc_core.prod_loc;
    let effective_minimal_admission_tcb_loc = minimal_admission_bedrock_loc
        + ssa_ast.prod_loc
        + verify_core.prod_loc
        + witness_check.prod_loc
        + lean_minimal_base.total_loc;
    let canonical_x86_sem_rel = "verification/gpu-lower/proofs/NobleCanonicalX86Sem.lean";
    let canonical_x86_sem_loc = if repo_root.join(canonical_x86_sem_rel).is_file() {
        Some(count_lean_file(repo_root, canonical_x86_sem_rel)?.loc)
    } else {
        None
    };

    let cat_sum_loc: usize = noble_pcc_elf_core_categories
        .iter()
        .map(|c| c.prod_loc)
        .sum();
    let microkernel_partition_sum_ok = microkernel_overlap_count == 0
        && microkernel_orch_prod_loc == orchestration_and_cli_verus_loc
        && standalone_microkernel_prod_loc + extended_bedrock_prod_loc
            == minimal_admission_bedrock_loc
        && standalone_microkernel_prod_loc
            + extended_bedrock_prod_loc
            + orchestration_and_cli_verus_loc
            == pcc_elf_core.prod_loc
        && microkernel_files.len()
            + extended_bedrock_files.len()
            + orchestration_and_cli_files.len()
            == pcc_elf_core.file_count;
    let accounting_invariants_ok = minimal_admission_bedrock_loc + orchestration_and_cli_verus_loc
        == pcc_elf_core.prod_loc
        && cat_sum_loc == pcc_elf_core.prod_loc
        && tcb_parsers_bedrock_prod_loc + tcb_parsers_orch_prod_loc == tcb_parsers_prod_loc
        && pcc_elf_core.prod_loc + pcc_core.prod_loc == total_verus_tcb_loc
        && microkernel_partition_sum_ok;
    if !accounting_invariants_ok {
        return Err(
            "E_TCB_FOOTPRINT_ACCOUNTING_INVARIANT: Verus TCB category or micro-kernel partition breakdown does not sum to crate total"
                .to_string(),
        );
    }

    let canonical_isa_reduction_x = safe_ratio(
        lean_transitive_closure.total_loc,
        lean_canonical_isa_base.total_loc,
    );
    let canonical_isa_reduction_pct = safe_pct_drop(
        lean_transitive_closure.total_loc,
        lean_canonical_isa_base.total_loc,
    );
    let canonical_isa_loc_saved =
        (lean_transitive_closure.total_loc as isize) - (lean_canonical_isa_base.total_loc as isize);

    Ok(TcbFootprintReport {
        schema: "noble-tcb-footprint-report/v2".to_string(),
        accounting_policy: "Counts production Rust in noble-pcc-elf-core, noble-ssa-ast, noble-verify-core, noble-witness-check and noble-pcc, plus the stated Lean base. Optional PVH/OS code and full noble-ssa are separate (legacy Option A reflective crate archived on origin/legacy). Source line counts measure neither proof coverage nor solver use.".to_string(),
        option_b_receipt_dependencies: OptionBReceiptDependencies {
            rust_crates: RustCratesFootprint {
                noble_pcc_elf_core: CrateFootprintEntry {
                    path: "crates/noble-pcc-elf-core/src".to_string(),
                    role: "#![no_std] userland ELF64/interval/extent TCB core (0 external deps)".to_string(),
                    file_count: pcc_elf_core.file_count,
                    prod_loc: pcc_elf_core.prod_loc,
                    total_loc: pcc_elf_core.total_loc,
                },
                noble_ssa_ast: CrateFootprintEntry {
                    path: "crates/noble-ssa-ast/src".to_string(),
                    role: "Live #![no_std] zero-POSIX StoreWorld AST, deterministic parser, alpha-normalized BLAKE3 Merkle hasher, and portable SwImportId roles (single external dep: blake3 pure; replaces noble-ssa in TCB)".to_string(),
                    file_count: ssa_ast.file_count,
                    prod_loc: ssa_ast.prod_loc,
                    total_loc: ssa_ast.total_loc,
                },
                noble_verify_core: CrateFootprintEntry {
                    path: "crates/noble-verify-core/src".to_string(),
                    role: "Live #![no_std] zero-POSIX FIPS 202 / SP 800-208 LMS-HSS & .npkg v1/v2 binary container verifier (blake3 pure + noble-pcc-elf-core only; verified on x86_64-unknown-none & aarch64-unknown-none)".to_string(),
                    file_count: verify_core.file_count,
                    prod_loc: verify_core.prod_loc,
                    total_loc: verify_core.total_loc,
                },
                noble_witness_check: CrateFootprintEntry {
                    path: "crates/noble-witness-check/src".to_string(),
                    role: "Standalone Option B / .npkg witness verifier CLI (zero compiler/legacy/noble-ssa/PVH-OS deps)".to_string(),
                    file_count: witness_check.file_count,
                    prod_loc: witness_check.prod_loc,
                    total_loc: witness_check.total_loc,
                },
                noble_pcc: CrateFootprintEntry {
                    path: "crates/noble-pcc/src".to_string(),
                    role: "Option-B-only TCB consumer (FCIS modular ELF/PVH loader view, sandbox, ExportDag AST verifier, LMS verifier, triple-kernel runner; zero noble-ssa dep; PVH audit gated behind optional `pvh-audit` feature)".to_string(),
                    file_count: pcc.file_count,
                    prod_loc: pcc.prod_loc,
                    total_loc: pcc.total_loc,
                },
            },
            lean_pinned_base_closure: LeanPinnedBaseClosure {
                path: "verification/gpu-lower/proofs/".to_string(),
                role: "Pinned Lean 4.35 formal semantics base closure trusted by Option B receipts".to_string(),
                minimal_base_defs: lean_minimal_base.clone(),
                canonical_isa_base_closure: lean_canonical_isa_base.clone(),
                core_7_modules: LeanGroupFootprint {
                    file_count: lean_core_seed_entries.len(),
                    total_loc: lean_core_seed_total,
                    modules: lean_core_seed_entries,
                },
                full_transitive_import_closure: lean_transitive_closure.clone(),
            },
            totals: OptionBTotals {
                option_b_live_rust_tcb_prod_loc: live_rust_tcb_prod_loc,
                option_b_zero_posix_nostd_userland_prod_loc: zero_posix_nostd_userland_prod_loc,
                option_b_full_including_pvh_os_rust_tcb_prod_loc: full_rust_including_pvh_os_prod_loc,
                option_b_pvh_os_extension_prod_loc: pcc_core.prod_loc,
                option_b_lean_minimal_base_defs_loc: lean_minimal_base.total_loc,
                option_b_lean_canonical_isa_base_loc: lean_canonical_isa_base.total_loc,
                option_b_lean_base_core7_loc: lean_core_seed_total,
                option_b_lean_base_transitive_loc: lean_transitive_closure.total_loc,
                option_b_total_live_rust_and_minimal_lean_loc: total_live_rust_and_minimal_lean,
                option_b_total_live_rust_and_canonical_isa_lean_loc:
                    total_live_rust_and_canonical_isa_lean,
                option_b_total_live_rust_and_core7_lean_loc: total_live_rust_and_core7_lean,
                option_b_total_live_rust_and_transitive_lean_loc: total_live_rust_and_transitive_lean,
                noble_pcc_depends_on_noble_ssa: pcc_depends_on_noble_ssa,
                noble_witness_check_depends_on_noble_ssa: witness_depends_on_noble_ssa,
                noble_witness_check_depends_on_full_pcc_core: witness_depends_on_full_pcc_core,
            },
        },
        separate_disclosure_outside_option_b_admission: SeparateDisclosure {
            noble_pcc_core_pvh_os: ExcludedPvhOsEntry {
                path: "crates/noble-pcc-core/src".to_string(),
                role: "Verus-verified #![no_std] static-PVH 4-level page-table audit + OS capability/ring/CAFS/SIP/mesh core; gated behind optional `pvh-audit` feature of noble-pcc and strictly outside userland Option B / .npkg admission (`noble-witness-check`)".to_string(),
                in_option_b_userland_admission_path: false,
                file_count: pcc_core.file_count,
                prod_loc: pcc_core.prod_loc,
                total_loc: pcc_core.total_loc,
            },
            noble_ssa: ExcludedCrateEntry {
                path: "crates/noble-ssa/src".to_string(),
                role: "Outside Option B admission path (replaced by noble-ssa-ast in Wave 18); used ONLY by untrusted noble-lower and noble-research".to_string(),
                in_option_b_admission_path: false,
                file_count: ssa_full.file_count,
                prod_loc: ssa_full.prod_loc,
                total_loc: ssa_full.total_loc,
            },
            external_pinned_verifier_binaries: ExternalBinariesDisclosure {
                role: "External BLAKE3/SHA-256-pinned proof checkers & Lean runtime outside repo LOC (pinned in crates/noble-pcc/src/pcc_elf/toolchain.rs and flake.nix)".to_string(),
                binaries: vec![
                    "lean 4.35.0 (+ libleanshared.so, libInit_shared.so)".to_string(),
                    "leanexport".to_string(),
                    "nanoda_bin (strict 8 MiB stack)".to_string(),
                    "con-ron (--verified --jobs=1)".to_string(),
                    "leanchecker-paranoid (--fresh --from-export)".to_string(),
                ],
            },
        },
        minimal_definition_tcb_tier: MinimalDefinitionTcbTier {
            cutover_status: "rust_live_cutover_and_elf_core_split_complete".to_string(),
            role: "Wave 18+21 live TCB cutover to minimal zero-codegen noble-ssa-ast + Verus/Vermilion userland noble-pcc-elf-core + pure definition-only NobleBaseDefs.lean".to_string(),
            noble_ssa_ast: MinimalSsaAstTier {
                path: "crates/noble-ssa-ast/src".to_string(),
                role: "LIVE TCB dependency replacing noble-ssa (single dep: blake3; bit-for-bit parity across 46/46 crypto+OS kernels)".to_string(),
                file_count: ssa_ast.file_count,
                prod_loc: ssa_ast.prod_loc,
                total_loc: ssa_ast.total_loc,
                reduction_vs_ssa_full_crate_x: safe_ratio(ssa_full.prod_loc, ssa_ast.prod_loc),
                live_rust_loc_dropped_vs_full_ssa: (ssa_full.prod_loc as isize) - (ssa_ast.prod_loc as isize),
            },
            lean_minimal_base_defs: MinimalLeanBaseTier {
                path: "verification/gpu-lower/proofs/NobleBaseDefs.lean".to_string(),
                role: "Pure definition-only Lean 4.35 base semantics (0 local imports, 0 tactics, 0 helper theorems; triple-kernel verified under lean 4.35 + nanoda_bin 8 MiB + con-ron --verified + leanchecker-paranoid --fresh)".to_string(),
                file_count: lean_minimal_base.file_count,
                total_loc: lean_minimal_base.total_loc,
                modules: lean_minimal_base.modules,
                reduction_vs_core7_lean_x: safe_ratio(lean_core_seed_total, lean_minimal_base.total_loc),
                reduction_vs_full_transitive_lean_x: safe_ratio(
                    lean_transitive_closure.total_loc,
                    lean_minimal_base.total_loc,
                ),
            },
            live_cutover_reduction: LiveCutoverReduction {
                ssa_and_lean_before_full_loc: combined_ssa_lean_before_full,
                ssa_and_lean_after_loc: combined_ssa_lean_after,
                ssa_and_lean_reduction_vs_full_x: safe_ratio(
                    combined_ssa_lean_before_full,
                    combined_ssa_lean_after,
                ),
                live_rust_tcb_prod_loc,
                pre_cutover_rust_with_full_ssa_prod_loc: pre_cutover_rust_with_full_ssa,
                live_rust_reduction_vs_full_ssa_loc: (pre_cutover_rust_with_full_ssa as isize)
                    - (live_rust_tcb_prod_loc as isize),
                live_rust_reduction_vs_full_ssa_pct: safe_pct_drop(
                    pre_cutover_rust_with_full_ssa,
                    live_rust_tcb_prod_loc,
                ),
                total_receipt_dependency_minimal_lean_loc: total_live_rust_and_minimal_lean,
                total_reduction_vs_pre_cutover_full_loc: (pre_cutover_total_full as isize)
                    - (total_live_rust_and_minimal_lean as isize),
                total_reduction_vs_pre_cutover_full_pct: safe_pct_drop(
                    pre_cutover_total_full,
                    total_live_rust_and_minimal_lean,
                ),
            },
        },
        minimal_admission_microkernel: MinimalAdmissionMicrokernelProfile {
            role: "Exact disjoint Verus-verified standalone admission micro-kernel partition inside noble-pcc-elf-core (.npkg v3 parse/seal, ByteArrayRef, CIC soundness/kernel, BLAKE3/LMS, W^X) vs extended bedrock and orchestration/CLI cores".to_string(),
            standalone_microkernel_file_count: microkernel_files.len(),
            standalone_microkernel_prod_loc,
            standalone_microkernel_total_loc,
            extended_bedrock_file_count: extended_bedrock_files.len(),
            extended_bedrock_prod_loc,
            orchestration_and_cli_verus_file_count: orchestration_and_cli_files.len(),
            orchestration_and_cli_verus_loc,
            total_userland_verus_file_count: pcc_elf_core.file_count,
            total_userland_verus_prod_loc: pcc_elf_core.prod_loc,
            unverified_tcb_prod_loc,
            overlap_count: microkernel_overlap_count,
            partition_sum_ok: microkernel_partition_sum_ok,
            microkernel_files,
            extended_bedrock_files,
            orchestration_and_cli_files,
        },
        canonical_lean_base_closure: CanonicalLeanBaseClosure {
            seed_module: "NobleCanonicalIsaBase".to_string(),
            role: "Compact canonical multi-ISA (x86_64/aarch64/riscv64) Lean 4.35 base closure anchored on NobleCanonicalIsaBase.lean, contrasted directly against the legacy 13-module transitive closure".to_string(),
            canonical_isa_base_closure: lean_canonical_isa_base.clone(),
            legacy_full_transitive_module_count: lean_transitive_closure.file_count,
            legacy_full_transitive_closure_loc: lean_transitive_closure.total_loc,
            loc_saved_vs_legacy_transitive: canonical_isa_loc_saved,
            reduction_vs_legacy_transitive_x: canonical_isa_reduction_x,
            reduction_vs_legacy_transitive_pct: canonical_isa_reduction_pct,
        },
        honest_tcb_compression_breakdown: HonestTcbCompressionBreakdown {
            total_verus_tcb_loc,
            userland_verus_tcb_loc: pcc_elf_core.prod_loc,
            pvh_os_verus_tcb_loc: pcc_core.prod_loc,
            minimal_admission_bedrock_loc,
            orchestration_and_cli_verus_loc,
            effective_minimal_admission_tcb_loc,
            lean_base_closure_loc: LeanBaseClosureLoc {
                minimal_base_defs_loc: lean_minimal_base.total_loc,
                canonical_isa_base_closure_loc: lean_canonical_isa_base.total_loc,
                canonical_isa_base_module_count: lean_canonical_isa_base.file_count,
                core_7_modules_loc: lean_core_seed_total,
                full_transitive_closure_loc: lean_transitive_closure.total_loc,
                canonical_x86_sem_loc,
                canonical_isa_base_reduction_vs_legacy_transitive_x: canonical_isa_reduction_x,
                canonical_isa_base_reduction_vs_legacy_transitive_pct: canonical_isa_reduction_pct,
            },
            noble_pcc_elf_core_categories,
            tcb_parsers_breakdown: TcbParsersBreakdown {
                file_count: tcb_parser_files.len(),
                prod_loc: tcb_parsers_prod_loc,
                total_loc: tcb_parsers_total_loc,
                bedrock_file_count: tcb_parsers_bedrock_files,
                bedrock_prod_loc: tcb_parsers_bedrock_prod_loc,
                orchestration_and_cli_file_count: tcb_parsers_orch_files,
                orchestration_and_cli_prod_loc: tcb_parsers_orch_prod_loc,
                files: tcb_parser_files,
            },
            accounting_invariants_ok,
        },
    })
}

/// Format the Markdown summary matching `scripts/tcb-footprint-report.mjs --markdown`.
pub fn format_tcb_footprint_markdown(report: &TcbFootprintReport) -> String {
    let rc = &report.option_b_receipt_dependencies.rust_crates;
    let lc = &report
        .option_b_receipt_dependencies
        .lean_pinned_base_closure;
    let tot = &report.option_b_receipt_dependencies.totals;
    let pvh_out = &report
        .separate_disclosure_outside_option_b_admission
        .noble_pcc_core_pvh_os;
    let ssa_out = &report
        .separate_disclosure_outside_option_b_admission
        .noble_ssa;
    let tier = &report.minimal_definition_tcb_tier;

    let minimal_path = lc
        .minimal_base_defs
        .modules
        .first()
        .map(|m| m.path.as_str())
        .unwrap_or("verification/gpu-lower/proofs/NobleBaseDefs.lean");

    let mut lines = vec![
        "# Noble Total Option B Receipt-Dependency TCB Footprint (`H3` — Wave 21 Userland ELF-Core Split)".to_string(),
        String::new(),
        "| Component | Path | Files | Prod LOC | Total LOC | Trust Role |".to_string(),
        "|---|---|---:|---:|---:|---|".to_string(),
        format!(
            "| `noble-pcc-elf-core` | `{}` | {} | {} | {} | {} |",
            rc.noble_pcc_elf_core.path,
            rc.noble_pcc_elf_core.file_count,
            format_commas(rc.noble_pcc_elf_core.prod_loc),
            format_commas(rc.noble_pcc_elf_core.total_loc),
            rc.noble_pcc_elf_core.role
        ),
        format!(
            "| `noble-ssa-ast` | `{}` | {} | {} | {} | LIVE `#![no_std]` zero-POSIX AST/parser/Merkle/roles (`blake3` pure; replaces `noble-ssa`) |",
            rc.noble_ssa_ast.path,
            rc.noble_ssa_ast.file_count,
            format_commas(rc.noble_ssa_ast.prod_loc),
            format_commas(rc.noble_ssa_ast.total_loc)
        ),
        format!(
            "| `noble-verify-core` | `{}` | {} | {} | {} | LIVE `#![no_std]` zero-POSIX SP 800-208 LMS/HSS + `.npkg` v1/v2 binary verifier (`x86_64/aarch64-unknown-none`) |",
            rc.noble_verify_core.path,
            rc.noble_verify_core.file_count,
            format_commas(rc.noble_verify_core.prod_loc),
            format_commas(rc.noble_verify_core.total_loc)
        ),
        format!(
            "| `noble-witness-check` | `{}` | {} | {} | {} | Standalone Option B / `.npkg` witness verifier (zero `noble-ssa` & zero PVH-OS dep) |",
            rc.noble_witness_check.path,
            rc.noble_witness_check.file_count,
            format_commas(rc.noble_witness_check.prod_loc),
            format_commas(rc.noble_witness_check.total_loc)
        ),
        format!(
            "| `noble-pcc` | `{}` | {} | {} | {} | Option-B-only TCB consumer (hygiene ratchet crate; PVH audit optional behind `pvh-audit`) |",
            rc.noble_pcc.path,
            rc.noble_pcc.file_count,
            format_commas(rc.noble_pcc.prod_loc),
            format_commas(rc.noble_pcc.total_loc)
        ),
        format!(
            "| Lean minimal base (`NobleBaseDefs.lean`) | `{}` | {} | {} | {} | Pure definition-only Lean 4.35 base semantics (0 local imports) |",
            minimal_path,
            lc.minimal_base_defs.file_count,
            format_commas(lc.minimal_base_defs.total_loc),
            format_commas(lc.minimal_base_defs.total_loc)
        ),
        format!(
            "| Lean canonical multi-ISA base (`NobleCanonicalIsaBase`) | `{}` | {} | {} | {} | Compact multi-ISA (`x86_64`/`aarch64`/`riscv64`) transitive base closure (**{}x / -{}%** vs legacy 13-module closure) |",
            lc.path,
            lc.canonical_isa_base_closure.file_count,
            format_commas(lc.canonical_isa_base_closure.total_loc),
            format_commas(lc.canonical_isa_base_closure.total_loc),
            format_js_float(report.canonical_lean_base_closure.reduction_vs_legacy_transitive_x),
            format_js_float(report.canonical_lean_base_closure.reduction_vs_legacy_transitive_pct)
        ),
        format!(
            "| Lean base (7 core modules) | `{}` | {} | {} | {} | Full `NobleMemSem`..`X86_64RegAllocSuperoptSem` |",
            lc.path,
            lc.core_7_modules.file_count,
            format_commas(lc.core_7_modules.total_loc),
            format_commas(lc.core_7_modules.total_loc)
        ),
        format!(
            "| Lean base (full transitive closure) | `{}` | {} | {} | {} | Full transitive Lean 4.35 base import closure |",
            lc.path,
            lc.full_transitive_import_closure.file_count,
            format_commas(lc.full_transitive_import_closure.total_loc),
            format_commas(lc.full_transitive_import_closure.total_loc)
        ),
        format!(
            "| **Zero-POSIX `#![no_std]` Userland Core** | — | — | **{}** | — | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` (compiles offline on `x86_64-unknown-none` & `aarch64-unknown-none`) |",
            format_commas(tot.option_b_zero_posix_nostd_userland_prod_loc)
        ),
        format!(
            "| **Total LIVE Userland Option B / `.npkg` Rust TCB** | — | — | **{}** | — | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` + `noble-witness-check` + `noble-pcc` (**-{} LOC / -{}%** vs pre-cutover full `noble-ssa` + full `noble-pcc-core`) |",
            format_commas(tot.option_b_live_rust_tcb_prod_loc),
            format_commas_isize(tier.live_cutover_reduction.live_rust_reduction_vs_full_ssa_loc),
            format_js_float(tier.live_cutover_reduction.live_rust_reduction_vs_full_ssa_pct)
        ),
        format!(
            "| **Total Rust TCB + Optional PVH/OS Extension** | — | — | **{}** | — | Userland Option B Rust TCB + optional `noble-pcc-core` PVH/OS extension (`+{}` LOC) |",
            format_commas(tot.option_b_full_including_pvh_os_rust_tcb_prod_loc),
            format_commas(tot.option_b_pvh_os_extension_prod_loc)
        ),
        format!(
            "| **Total Option B Receipt Dependency (LIVE Rust + `NobleBaseDefs.lean`)** | — | — | **{}** | — | **-{}%** vs pre-cutover full Rust + transitive Lean |",
            format_commas(tot.option_b_total_live_rust_and_minimal_lean_loc),
            format_js_float(tier.live_cutover_reduction.total_reduction_vs_pre_cutover_full_pct)
        ),
        format!(
            "| **Total Option B Receipt Dependency (LIVE Rust + 7-mod Lean)** | — | — | **{}** | — | Live Userland Rust TCB + 7 core Lean semantics modules |",
            format_commas(tot.option_b_total_live_rust_and_core7_lean_loc)
        ),
        format!(
            "| **Total Option B Receipt Dependency (LIVE Rust + transitive Lean)** | — | — | **{}** | — | Live Userland Rust TCB + full transitive Lean base closure |",
            format_commas(tot.option_b_total_live_rust_and_transitive_lean_loc)
        ),
        String::new(),
        "## Separate Disclosure (Outside Userland Option B / `.npkg` Admission Path)".to_string(),
        String::new(),
        format!(
            "- `noble-pcc-core` PVH/OS extension (`{}`, {} files): **{} prod LOC** ({} total LOC) — Verus-verified static-PVH 4-level page-table audit + OS capability/ring/CAFS/SIP/mesh modules; optional `pvh-audit` feature of `noble-pcc`, strictly outside userland Option B / `.npkg` admission (`noble-witness-check`).",
            pvh_out.path,
            pvh_out.file_count,
            format_commas(pvh_out.prod_loc),
            format_commas(pvh_out.total_loc)
        ),
        format!(
            "- `noble-ssa` (`{}`, {} files): **{} prod LOC** ({} total LOC) — strictly outside the Option B admission path after Wave 18 cutover to `noble-ssa-ast`.",
            ssa_out.path,
            ssa_out.file_count,
            format_commas(ssa_out.prod_loc),
            format_commas(ssa_out.total_loc)
        ),
        "- External BLAKE3/SHA-256-pinned verifier binaries (outside repo LOC): `lean 4.35.0` (+ `libleanshared.so`, `libInit_shared.so`), `leanexport`, `nanoda_bin` (8 MiB stack), `con-ron` (`--verified --jobs=1`), and `leanchecker-paranoid` (`--fresh --from-export`).".to_string(),
        String::new(),
        "### Pinned Lean Base Modules (Full Transitive Closure)".to_string(),
        String::new(),
    ];

    for m in &lc.full_transitive_import_closure.modules {
        lines.push(format!(
            "- `{}` (`{}`): {} LOC",
            m.module,
            m.path,
            format_commas(m.loc)
        ));
    }

    lines.push(String::new());
    lines.push("## Minimal-Definition TCB Tier (`W18` Live Cutover)".to_string());
    lines.push(String::new());
    lines.push("| Component | Path | Files | Prod LOC | Reduction | Status |".to_string());
    lines.push("|---|---|---:|---:|---:|---|".to_string());
    lines.push(format!(
        "| `noble-ssa-ast` | `{}` | {} | {} | **{}x** vs full `noble-ssa` (**-{} LOC**) | LIVE Option B TCB dependency (46/46 kernel parity) |",
        tier.noble_ssa_ast.path,
        tier.noble_ssa_ast.file_count,
        format_commas(tier.noble_ssa_ast.prod_loc),
        format_js_float(tier.noble_ssa_ast.reduction_vs_ssa_full_crate_x),
        format_commas_isize(tier.noble_ssa_ast.live_rust_loc_dropped_vs_full_ssa)
    ));
    lines.push(format!(
        "| `NobleBaseDefs.lean` | `{}` | {} | {} | **{}x** vs core-7 (**{}x** vs transitive) | Pure definition-only Lean 4.35 (triple-kernel verified) |",
        tier.lean_minimal_base_defs.path,
        tier.lean_minimal_base_defs.file_count,
        format_commas(tier.lean_minimal_base_defs.total_loc),
        format_js_float(tier.lean_minimal_base_defs.reduction_vs_core7_lean_x),
        format_js_float(tier.lean_minimal_base_defs.reduction_vs_full_transitive_lean_x)
    ));
    lines.push(format!(
        "| **Combined Minimal SSA + Lean Tier** | — | {} | **{}** | **{}x** vs full `noble-ssa` + transitive Lean | Rust live cutover complete |",
        tier.noble_ssa_ast.file_count + tier.lean_minimal_base_defs.file_count,
        format_commas(tier.live_cutover_reduction.ssa_and_lean_after_loc),
        format_js_float(tier.live_cutover_reduction.ssa_and_lean_reduction_vs_full_x)
    ));

    let br = &report.honest_tcb_compression_breakdown;
    lines.push(String::new());
    lines.push("## Honest Total TCB & Semantic Closure Breakdown".to_string());
    lines.push(String::new());
    lines.push("| Metric | Prod LOC | Notes |".to_string());
    lines.push("|---|---:|---|".to_string());
    lines.push(format!(
        "| `total_verus_tcb_loc` | **{}** | `noble-pcc-elf-core` ({}) + `noble-pcc-core` PVH/OS ({}) |",
        format_commas(br.total_verus_tcb_loc),
        format_commas(br.userland_verus_tcb_loc),
        format_commas(br.pvh_os_verus_tcb_loc)
    ));
    lines.push(format!(
        "| `minimal_admission_bedrock_loc` | **{}** | ELF / `.npkg` v3 / BLAKE3 / LMS / CIC / DeltaCodeBinding / W^X inside `noble-pcc-elf-core` |",
        format_commas(br.minimal_admission_bedrock_loc)
    ));
    lines.push(format!(
        "| `orchestration_and_cli_verus_loc` | **{}** | CLI / report / custody / roles / recipes / sandbox / WASM cores in `noble-pcc-elf-core` (subtractive burn-down targets) |",
        format_commas(br.orchestration_and_cli_verus_loc)
    ));
    lines.push(format!(
        "| `effective_minimal_admission_tcb_loc` | **{}** | Minimal bedrock + `noble-ssa-ast` + `noble-verify-core` + `noble-witness-check` + `NobleBaseDefs.lean` |",
        format_commas(br.effective_minimal_admission_tcb_loc)
    ));
    lines.push(format!(
        "| `lean_base_closure_loc` | **{}** / **{}** / **{}** | `NobleBaseDefs.lean` / core-7 / full transitive closure (canonical x86 sem: {}) |",
        format_commas(br.lean_base_closure_loc.minimal_base_defs_loc),
        format_commas(br.lean_base_closure_loc.core_7_modules_loc),
        format_commas(br.lean_base_closure_loc.full_transitive_closure_loc),
        br.lean_base_closure_loc
            .canonical_x86_sem_loc
            .map(format_commas)
            .unwrap_or_else(|| "absent".to_string())
    ));
    lines.push(String::new());
    lines.push(format!(
        "### `noble-pcc-elf-core` Category Breakdown (`tcb_parsers/*`: {} files, {} prod LOC)",
        br.tcb_parsers_breakdown.file_count,
        format_commas(br.tcb_parsers_breakdown.prod_loc)
    ));
    lines.push(String::new());
    lines.push(
        "| Category | Tier | Files | Prod LOC | `tcb_parsers` Files | `tcb_parsers` Prod LOC |"
            .to_string(),
    );
    lines.push("|---|---|---:|---:|---:|---:|".to_string());
    for cat in &br.noble_pcc_elf_core_categories {
        lines.push(format!(
            "| `{}` | `{}` | {} | {} | {} | {} |",
            cat.category,
            cat.tier,
            cat.file_count,
            format_commas(cat.prod_loc),
            cat.tcb_parsers_file_count,
            format_commas(cat.tcb_parsers_prod_loc)
        ));
    }

    let mk = &report.minimal_admission_microkernel;
    let can = &report.canonical_lean_base_closure;
    lines.push(String::new());
    lines.push("## Minimal Admission Micro-Kernel Profile (`noble-pcc-elf-core`)".to_string());
    lines.push(String::new());
    lines.push("| Partition Tier | Files | Prod LOC | Notes |".to_string());
    lines.push("|---|---:|---:|---|".to_string());
    lines.push(format!(
        "| `standalone_admission_microkernel` | {} | **{}** | `.npkg` v3 parse/seal + `ByteArrayRef` + `cic_soundness_core` + `pcc_self_cic_core` + BLAKE3/LMS + W^X |",
        mk.standalone_microkernel_file_count,
        format_commas(mk.standalone_microkernel_prod_loc)
    ));
    lines.push(format!(
        "| `extended_admission_bedrock` | {} | **{}** | Remaining bedrock geometry, Merkle, statement, and CIC typecheck cores |",
        mk.extended_bedrock_file_count,
        format_commas(mk.extended_bedrock_prod_loc)
    ));
    lines.push(format!(
        "| `orchestration_and_cli_verus` | {} | **{}** | CLI / report / custody / roles / sandbox / WASM Verus cores |",
        mk.orchestration_and_cli_verus_file_count,
        format_commas(mk.orchestration_and_cli_verus_loc)
    ));
    lines.push(format!(
        "| **Total `noble-pcc-elf-core` (0 overlap, `unverified_tcb_prod_loc = {}`)** | **{}** | **{}** | Exact disjoint partition (`partition_sum_ok = {}`) |",
        mk.unverified_tcb_prod_loc,
        mk.total_userland_verus_file_count,
        format_commas(mk.total_userland_verus_prod_loc),
        mk.partition_sum_ok
    ));
    lines.push(String::new());
    lines.push("## Canonical Multi-ISA Lean Base Closure (`NobleCanonicalIsaBase`)".to_string());
    lines.push(String::new());
    lines.push(
        "| Lean Base Closure | Modules | Total LOC | Reduction vs Legacy 13-Module Closure |"
            .to_string(),
    );
    lines.push("|---|---:|---:|---|".to_string());
    lines.push(format!(
        "| `NobleCanonicalIsaBase` (canonical multi-ISA closure) | {} | **{}** | **{}x** (**-{} LOC / -{}%**) |",
        can.canonical_isa_base_closure.file_count,
        format_commas(can.canonical_isa_base_closure.total_loc),
        format_js_float(can.reduction_vs_legacy_transitive_x),
        format_commas_isize(can.loc_saved_vs_legacy_transitive),
        format_js_float(can.reduction_vs_legacy_transitive_pct)
    ));
    lines.push(format!(
        "| Legacy `full_transitive_import_closure` | {} | **{}** | baseline (`1x`) |",
        can.legacy_full_transitive_module_count,
        format_commas(can.legacy_full_transitive_closure_loc)
    ));
    lines.push(String::new());
    for m in &can.canonical_isa_base_closure.modules {
        lines.push(format!(
            "- `{}` (`{}`): {} LOC",
            m.module,
            m.path,
            format_commas(m.loc)
        ));
    }

    lines.join("\n")
}

/// Compute the real count of failed TCB footprint, partition, verification-coverage, and
/// dependency-cutover accounting invariants on `report` (wired into Verus
/// `check_tcb_footprint_and_ledger_ratchet` with zero hardcoded `0`).
pub fn count_tcb_footprint_gate_failures(report: &TcbFootprintReport) -> u32 {
    let tot = &report.option_b_receipt_dependencies.totals;
    let mk = &report.minimal_admission_microkernel;
    let br = &report.honest_tcb_compression_breakdown;
    let mut failures = 0u32;
    if !br.accounting_invariants_ok {
        failures = failures.saturating_add(1);
    }
    if !mk.partition_sum_ok {
        failures = failures.saturating_add(1);
    }
    if mk.overlap_count > 0 {
        failures = failures.saturating_add(1);
    }
    if mk.unverified_tcb_prod_loc > 0 {
        failures = failures.saturating_add(1);
    }
    if tot.noble_pcc_depends_on_noble_ssa {
        failures = failures.saturating_add(1);
    }
    if tot.noble_witness_check_depends_on_noble_ssa {
        failures = failures.saturating_add(1);
    }
    if tot.noble_witness_check_depends_on_full_pcc_core {
        failures = failures.saturating_add(1);
    }
    failures
}

/// Execute `noble-ci-gates tcb-footprint-report`.
pub fn run_tcb_footprint_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut json_only = false;
    let mut markdown_only = false;
    let mut effective_root = repo_root.to_path_buf();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                json_only = true;
                i += 1;
            }
            "--markdown" => {
                markdown_only = true;
                i += 1;
            }
            "--repo-root" => effective_root = crate::take_cli_path_arg(args, &mut i)?,
            other => {
                return Err(format!("unknown argument `{other}`"));
            }
        }
    }

    let report = build_tcb_footprint_report(&effective_root)?;
    let live_loc = report
        .option_b_receipt_dependencies
        .totals
        .option_b_live_rust_tcb_prod_loc as u64;
    let full_loc = report
        .option_b_receipt_dependencies
        .totals
        .option_b_full_including_pvh_os_rust_tcb_prod_loc as u64;
    let gate_failures = count_tcb_footprint_gate_failures(&report);
    noble_verified_cores::ci_gates_core::check_tcb_footprint_and_ledger_ratchet(
        live_loc,
        full_loc,
        gate_failures,
        live_loc > 0
            && report
                .honest_tcb_compression_breakdown
                .accounting_invariants_ok,
    )
    .map_err(|e| format!("TCB footprint Verus invariant failed: {e:?}"))?;
    let pretty_json = serde_json::to_string_pretty(&report)
        .map_err(|e| format!("failed serializing TCB footprint report: {e}"))?;

    if json_only {
        println!("{pretty_json}");
    } else if markdown_only {
        println!("{}", format_tcb_footprint_markdown(&report));
    } else {
        println!("{}", format_tcb_footprint_markdown(&report));
        println!("\n## Machine-Readable JSON\n");
        println!("```json");
        println!("{pretty_json}");
        println!("```");
    }
    Ok(())
}
