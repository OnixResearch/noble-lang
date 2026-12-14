#![forbid(unsafe_code)]
//! Machine-verified total receipt-dependency TCB footprint report (`tcb-footprint-report`).
//!
//! Direct Rust port of `scripts/tcb-footprint-report.mjs` (`noble-tcb-footprint-report/v2`).
//! Counts Rust production LOC (excluding `#[cfg(test)]` via Rust-aware comment/string/raw-string
//! lexing matching `scripts/check-tcb-hygiene.sh`) alongside total Rust LOC and pinned Lean 4.35
//! base-closure LOC.

use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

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
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut code_chars = chars.clone();
    let mut i = 0;

    let is_alnum_or_underscore = |ch: char| ch.is_ascii_alphanumeric() || ch == '_';

    while i < n {
        let ch = chars[i];
        if ch == '/' && i + 1 < n && chars[i + 1] == '/' {
            while i < n && chars[i] != '\n' {
                code_chars[i] = ' ';
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && chars[i + 1] == '*' {
            let mut depth = 1usize;
            code_chars[i] = ' ';
            code_chars[i + 1] = ' ';
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '*' {
                    depth += 1;
                    code_chars[i] = ' ';
                    code_chars[i + 1] = ' ';
                    i += 2;
                } else if chars[i] == '*' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    code_chars[i] = ' ';
                    code_chars[i + 1] = ' ';
                    i += 2;
                } else {
                    if chars[i] != '\n' {
                        code_chars[i] = ' ';
                    }
                    i += 1;
                }
            }
            continue;
        }
        if ch == 'r' || (ch == 'b' && i + 1 < n && chars[i + 1] == 'r') {
            let mut j = i + if ch == 'b' { 2 } else { 1 };
            let mut hashes = 0usize;
            while j < n && chars[j] == '#' {
                hashes += 1;
                j += 1;
            }
            if j < n && chars[j] == '"' {
                let prev_ok = i == 0 || !is_alnum_or_underscore(chars[i - 1]);
                if prev_ok {
                    for slot in &mut code_chars[i..=j] {
                        *slot = ' ';
                    }
                    i = j + 1;
                    let mut stop = n;
                    let mut k = i;
                    while k < n {
                        if chars[k] == '"' {
                            let mut matched = 0usize;
                            while matched < hashes
                                && k + 1 + matched < n
                                && chars[k + 1 + matched] == '#'
                            {
                                matched += 1;
                            }
                            if matched == hashes {
                                stop = k + 1 + hashes;
                                break;
                            }
                        }
                        k += 1;
                    }
                    for idx in i..stop {
                        if chars[idx] != '\n' {
                            code_chars[idx] = ' ';
                        }
                    }
                    i = stop;
                    continue;
                }
            }
        }
        if ch == '"' {
            code_chars[i] = ' ';
            i += 1;
            while i < n {
                let c = chars[i];
                if c == '\\' && i + 1 < n {
                    if chars[i] != '\n' {
                        code_chars[i] = ' ';
                    }
                    if chars[i + 1] != '\n' {
                        code_chars[i + 1] = ' ';
                    }
                    i += 2;
                } else if c == '"' {
                    code_chars[i] = ' ';
                    i += 1;
                    break;
                } else {
                    if c != '\n' {
                        code_chars[i] = ' ';
                    }
                    i += 1;
                }
            }
            continue;
        }
        if ch == '\'' && i + 2 < n {
            if chars[i + 1] == '\\' {
                let mut k = i + 2;
                while k < n && chars[k] != '\n' && chars[k] != '\'' {
                    k += 1;
                }
                if k < n && chars[k] == '\'' {
                    for slot in &mut code_chars[i..=k] {
                        *slot = ' ';
                    }
                    i = k + 1;
                    continue;
                }
            } else if chars[i + 2] == '\'' {
                code_chars[i] = ' ';
                code_chars[i + 1] = ' ';
                code_chars[i + 2] = ' ';
                i += 3;
                continue;
            }
        }
        i += 1;
    }

    let cleaned: String = code_chars.into_iter().collect();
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

fn count_lean_file(repo_root: &Path, rel_path: &str) -> Result<LeanFileInfo, String> {
    let abs = repo_root.join(rel_path);
    let src = fs::read_to_string(&abs)
        .map_err(|e| format!("failed reading Lean module {}: {e}", abs.display()))?;
    let lines = split_lines_exact(&src);
    let mut imports = Vec::new();
    for line in &lines {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("import") {
            if rest.starts_with(char::is_whitespace) {
                let ident: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                    .collect();
                if !ident.is_empty() {
                    imports.push(ident);
                }
            }
        }
    }
    Ok(LeanFileInfo {
        path: rel_path.to_string(),
        loc: lines.len(),
        imports,
    })
}

struct LeanClosureSummary {
    file_count: usize,
    total_loc: usize,
    modules: Vec<LeanModuleLoc>,
}

fn collect_lean_closure(repo_root: &Path, seed_modules: &[&str]) -> Result<LeanClosureSummary, String> {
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
    Ok(LeanClosureSummary {
        file_count: entries.len(),
        total_loc,
        modules: entries,
    })
}

fn manifest_has_normal_dep(repo_root: &Path, rel_path: &str, dep_name: &str) -> Result<bool, String> {
    let abs = repo_root.join(rel_path);
    let src = fs::read_to_string(&abs)
        .map_err(|e| format!("failed reading Cargo manifest {}: {e}", abs.display()))?;
    let mut in_normal_deps = false;
    for raw_line in src.lines() {
        let trimmed = raw_line.trim();
        if trimmed.starts_with('[') {
            in_normal_deps = trimmed == "[dependencies]"
                || trimmed == "[build-dependencies]"
                || (trimmed.starts_with("[target.")
                    && (trimmed.ends_with(".dependencies]")
                        || trimmed.ends_with(".build-dependencies]")));
            continue;
        }
        if !in_normal_deps || trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let key = trimmed
            .split(['=', '.'])
            .next()
            .unwrap_or("")
            .trim();
        if key == dep_name {
            return Ok(true);
        }
    }
    Ok(false)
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
    pub option_b_lean_base_core7_loc: usize,
    pub option_b_lean_base_transitive_loc: usize,
    pub option_b_total_live_rust_and_minimal_lean_loc: usize,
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
    pub noble_pcc_legacy: ExcludedCrateEntry,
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

#[derive(Clone, Debug, Serialize)]
pub struct TcbFootprintReport {
    pub schema: String,
    pub accounting_policy: String,
    pub option_b_receipt_dependencies: OptionBReceiptDependencies,
    pub separate_disclosure_outside_option_b_admission: SeparateDisclosure,
    pub minimal_definition_tcb_tier: MinimalDefinitionTcbTier,
}

/// Build the full `noble-tcb-footprint-report/v2` report.
pub fn build_tcb_footprint_report(repo_root: &Path) -> Result<TcbFootprintReport, String> {
    let pcc_elf_core =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-pcc-elf-core/src", ".rs")?)?;
    let pcc_core =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-pcc-core/src", ".rs")?)?;
    let witness_check =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-witness-check/src", ".rs")?)?;
    let pcc =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-pcc/src", ".rs")?)?;
    let ssa_ast =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-ssa-ast/src", ".rs")?)?;
    let verify_core =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-verify-core/src", ".rs")?)?;
    let ssa_full =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-ssa/src", ".rs")?)?;
    let legacy =
        summarize_rust_files(repo_root, &walk_files(repo_root, "crates/noble-pcc-legacy/src", ".rs")?)?;

    let pcc_depends_on_noble_ssa =
        manifest_has_normal_dep(repo_root, "crates/noble-pcc/Cargo.toml", "noble-ssa")?;
    let witness_depends_on_noble_ssa =
        manifest_has_normal_dep(repo_root, "crates/noble-witness-check/Cargo.toml", "noble-ssa")?;
    let witness_depends_on_full_pcc_core =
        manifest_has_normal_dep(repo_root, "crates/noble-witness-check/Cargo.toml", "noble-pcc-core")?;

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
    let total_live_rust_and_core7_lean = live_rust_tcb_prod_loc + lean_core_seed_total;
    let total_live_rust_and_transitive_lean =
        live_rust_tcb_prod_loc + lean_transitive_closure.total_loc;
    let pre_cutover_total_full =
        pre_cutover_rust_with_full_ssa + lean_transitive_closure.total_loc;

    Ok(TcbFootprintReport {
        schema: "noble-tcb-footprint-report/v2".to_string(),
        accounting_policy: "Counts production Rust in noble-pcc-elf-core, noble-ssa-ast, noble-verify-core, noble-witness-check and noble-pcc, plus the stated Lean base. Optional PVH/OS code, full noble-ssa and noble-pcc-legacy are separate. Source line counts measure neither proof coverage nor solver use.".to_string(),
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
                minimal_base_defs: LeanGroupFootprint {
                    file_count: lean_minimal_base.file_count,
                    total_loc: lean_minimal_base.total_loc,
                    modules: lean_minimal_base.modules.clone(),
                },
                core_7_modules: LeanGroupFootprint {
                    file_count: lean_core_seed_entries.len(),
                    total_loc: lean_core_seed_total,
                    modules: lean_core_seed_entries,
                },
                full_transitive_import_closure: LeanGroupFootprint {
                    file_count: lean_transitive_closure.file_count,
                    total_loc: lean_transitive_closure.total_loc,
                    modules: lean_transitive_closure.modules,
                },
            },
            totals: OptionBTotals {
                option_b_live_rust_tcb_prod_loc: live_rust_tcb_prod_loc,
                option_b_zero_posix_nostd_userland_prod_loc: zero_posix_nostd_userland_prod_loc,
                option_b_full_including_pvh_os_rust_tcb_prod_loc: full_rust_including_pvh_os_prod_loc,
                option_b_pvh_os_extension_prod_loc: pcc_core.prod_loc,
                option_b_lean_minimal_base_defs_loc: lean_minimal_base.total_loc,
                option_b_lean_base_core7_loc: lean_core_seed_total,
                option_b_lean_base_transitive_loc: lean_transitive_closure.total_loc,
                option_b_total_live_rust_and_minimal_lean_loc: total_live_rust_and_minimal_lean,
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
                role: "Outside Option B admission path (replaced by noble-ssa-ast in Wave 18); used ONLY by untrusted noble-lower, noble-research, and noble-pcc-legacy".to_string(),
                in_option_b_admission_path: false,
                file_count: ssa_full.file_count,
                prod_loc: ssa_full.prod_loc,
                total_loc: ssa_full.total_loc,
            },
            noble_pcc_legacy: ExcludedCrateEntry {
                path: "crates/noble-pcc-legacy/src".to_string(),
                role: "Outside Option B admission path; required ONLY for legacy Option A reflective CLIs (leaf/linked/StoreWorld/regalloc reflective verifiers, linkset checker, Alive2 refinement store)".to_string(),
                in_option_b_admission_path: false,
                file_count: legacy.file_count,
                prod_loc: legacy.prod_loc,
                total_loc: legacy.total_loc,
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
    })
}

/// Format the Markdown summary matching `scripts/tcb-footprint-report.mjs --markdown`.
pub fn format_tcb_footprint_markdown(report: &TcbFootprintReport) -> String {
    let rc = &report.option_b_receipt_dependencies.rust_crates;
    let lc = &report.option_b_receipt_dependencies.lean_pinned_base_closure;
    let tot = &report.option_b_receipt_dependencies.totals;
    let pvh_out = &report
        .separate_disclosure_outside_option_b_admission
        .noble_pcc_core_pvh_os;
    let ssa_out = &report
        .separate_disclosure_outside_option_b_admission
        .noble_ssa;
    let leg = &report
        .separate_disclosure_outside_option_b_admission
        .noble_pcc_legacy;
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
        format!(
            "- `noble-pcc-legacy` (`{}`, {} files): **{} prod LOC** ({} total LOC) — strictly outside the Option B admission path; required **only** for legacy Option A reflective CLIs.",
            leg.path,
            leg.file_count,
            format_commas(leg.prod_loc),
            format_commas(leg.total_loc)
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

    lines.join("\n")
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
            "--repo-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--repo-root requires a path".to_string())?;
                effective_root = PathBuf::from(val);
                i += 2;
            }
            other => {
                return Err(format!("unknown argument `{other}`"));
            }
        }
    }

    let report = build_tcb_footprint_report(&effective_root)?;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_loc_counter_excludes_cfg_test_and_handles_strings_and_comments() {
        let src = r##"
fn prod_a() {
    let _s = "#[cfg(test)] mod fake { fn f() {} }";
    /* nested /* comment */ still comment */
    let _r = r#"
#[cfg(test)]
mod fake2 {}
"#;
}

#[cfg(test)]
mod tests {
    #[test]
    fn t() {
        let _x = "{";
    }
}
"##;
        let counts = count_rust_loc(src);
        assert_eq!(counts.total_loc, 17);
        assert_eq!(counts.prod_loc, 10);
    }
}
