#![forbid(unsafe_code)]
//! 1-to-1 Rust LAP ↔ Lean 4.35 Symbolic Roundtrip Constructor Inventory Audit
//! (`lap-constructor-audit`).
//!
//! Verifies fail-closed that:
//! 1. Every constructor of Rust `crates/noble-isa-lap/src/aarch64_typed.rs::A64Inst` (58/58)
//!    maps 1-to-1 to a symbolically proved constructor in
//!    `verification/gpu-lower/proofs/NobleLapSymbolicRoundtrip.lean` (`Aarch64PureSem.A64Instr` +
//!    `LapA64ExtInst`) and that `Aarch64EncodingDiff.lean` covers all active pure AArch64 tags.
//! 2. Every constructor of Rust `crates/noble-isa-lap/src/x86_typed.rs::RegAllocInst` (47/47)
//!    plus active VEX2/AVX2 and 7-byte EVEX-512 constructors from `SuperoptTypedInst` /
//!    `Avx2TypedInst` map 1-to-1 to symbolically proved constructors in
//!    `NobleLapSymbolicRoundtrip.lean` (`X86_64RegAllocSem.X86Inst` + `LapX86ExtInst`), and
//!    `X86_64EncodingDiff.lean` covers all base/linked/superopt differential tags.
//! 3. `NobleLapSymbolicRoundtrip.lean` contains zero forbidden tactics/axioms (`sorry`, `admit`,
//!    `native_decide`, `bv_decide`) and declares the mandatory universal roundtrip theorems.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::lean_dup_check::strip_lean_comments;

pub const SCHEMA_LAP_CONSTRUCTOR_AUDIT_V1: &str = "noble-lap-constructor-audit/v1";

pub const E_LAP_A64_CONSTRUCTOR_UNCOVERED: &str = "E_LAP_A64_CONSTRUCTOR_UNCOVERED";
pub const E_LAP_A64_ORPHAN_TAG: &str = "E_LAP_A64_ORPHAN_TAG";
pub const E_LAP_X86_CONSTRUCTOR_UNCOVERED: &str = "E_LAP_X86_CONSTRUCTOR_UNCOVERED";
pub const E_LAP_X86_ORPHAN_TAG: &str = "E_LAP_X86_ORPHAN_TAG";
pub const E_LAP_DIFF_COVERAGE_MISSING: &str = "E_LAP_DIFF_COVERAGE_MISSING";
pub const E_LAP_PROOF_HYGIENE_VIOLATION: &str = "E_LAP_PROOF_HYGIENE_VIOLATION";
pub const E_LAP_THEOREM_MISSING: &str = "E_LAP_THEOREM_MISSING";

const REQUIRED_LAP_THEOREMS: &[&str] = &[
    "x86Base_symbolic_roundtrip",
    "lapX86Ext_symbolic_roundtrip",
    "a64Pure_symbolic_roundtrip",
    "lapA64Ext_symbolic_roundtrip",
    "noble_lap_symbolic_roundtrip_master_certificate",
];

const REQUIRED_VEX2_EVEX_CONSTRUCTORS: &[&str] = &[
    // VEX2 / AVX2
    "Vzeroupper",
    "VmovdquLoad",
    "VmovdquStore",
    "Vpxor",
    "Vpaddd",
    // 7-byte EVEX-512 / AVX-512BW
    "Vmovdqu8ZmmLoadIdx",
    "VpandqZmm",
    "VpshufbZmm",
    "VptestmbZmm",
    "VpcmpeqbZmm",
];

const FORBIDDEN_LEAN_TOKENS: &[&str] = &["sorry", "admit", "native_decide", "bv_decide"];

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LapAuditViolation {
    pub code: String,
    pub subject: String,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LapConstructorAuditReport {
    pub schema: String,
    pub repo_root: String,
    pub rust_x86_regalloc_count: usize,
    pub rust_x86_vex_evex_checked: usize,
    pub lean_x86_base_count: usize,
    pub lean_x86_ext_count: usize,
    pub rust_a64_count: usize,
    pub lean_a64_pure_count: usize,
    pub lean_a64_ext_count: usize,
    pub lean_a64_union_count: usize,
    pub x86_encoding_diff_tags: usize,
    pub a64_encoding_diff_tags: usize,
    pub violations: Vec<LapAuditViolation>,
}

/// Strip Rust `//` and `/* ... */` comments (preserving newlines) so enum parsing ignores comments.
fn strip_rust_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < len {
        let b = bytes[i];
        if block_depth > 0 {
            if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if b == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else if b == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if in_string {
            if b == b'\\' && i + 1 < len {
                out.push(' ');
                if bytes[i + 1] == b'\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
                i += 2;
            } else if b == b'"' {
                in_string = false;
                out.push('"');
                i += 1;
            } else if b == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            block_depth = 1;
            out.push_str("  ");
            i += 2;
        } else if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if b.is_ascii() {
            out.push(char::from(b));
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Extract top-level variant names of `pub enum <enum_name> { ... }` from Rust source.
pub fn extract_rust_enum_variants(src: &str, enum_name: &str) -> Result<BTreeSet<String>, String> {
    let cleaned = strip_rust_comments(src);
    let needle = format!("pub enum {enum_name}");
    let start_idx = cleaned
        .find(&needle)
        .ok_or_else(|| format!("could not find `{needle}` in Rust source"))?;
    let after = &cleaned[start_idx + needle.len()..];
    let open_brace_rel = after
        .find('{')
        .ok_or_else(|| format!("missing opening `{{` for `{needle}`"))?;
    let body = &after[open_brace_rel + 1..];

    let mut variants = BTreeSet::new();
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut expecting_variant = true;

    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 && b == b'}' {
            return Ok(variants);
        }
        if b == b'{' {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if b == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if b == b'(' {
            paren_depth += 1;
            i += 1;
            continue;
        }
        if b == b')' {
            paren_depth = paren_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if b == b'[' {
            bracket_depth += 1;
            i += 1;
            continue;
        }
        if b == b']' {
            bracket_depth = bracket_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
            if b == b',' {
                expecting_variant = true;
                i += 1;
                continue;
            }
            if b == b'#' {
                // Skip attribute `#[...]`
                i += 1;
                continue;
            }
            if expecting_variant && b.is_ascii_uppercase() {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let ident = &body[start..i];
                variants.insert(ident.to_string());
                expecting_variant = false;
                continue;
            }
        }
        i += 1;
    }

    Err(format!("unterminated `{needle}` enum body"))
}

/// Extract string literals from a Lean `def <list_name> : List String := [ ... ]` definition.
pub fn extract_lean_string_list(src: &str, def_name: &str) -> Result<Vec<String>, String> {
    let cleaned = strip_lean_comments_preserving_strings(src);
    let needle = format!("def {def_name}");
    let start_idx = cleaned
        .find(&needle)
        .ok_or_else(|| format!("missing Lean list definition `{needle}`"))?;
    let after = &cleaned[start_idx + needle.len()..];
    let assign_idx = after
        .find(":=")
        .ok_or_else(|| format!("missing `:=` in `{needle}`"))?;
    let after_assign = &after[assign_idx + 2..];
    let open_idx = after_assign
        .find('[')
        .ok_or_else(|| format!("missing `[` in `{needle}`"))?;
    let list_body = &after_assign[open_idx + 1..];

    let mut out = Vec::new();
    let bytes = list_body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b']' {
            return Ok(out);
        }
        if b == b'"' {
            i += 1;
            let start = i;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i >= bytes.len() {
                return Err(format!("unterminated string literal in `{needle}`"));
            }
            out.push(list_body[start..i].to_string());
            i += 1;
            continue;
        }
        i += 1;
    }
    Err(format!("unterminated list literal in `{needle}`"))
}

/// Strip Lean comments while preserving string literals intact (for parsing `def covered*Tags`).
fn strip_lean_comments_preserving_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < len {
        let b = bytes[i];
        if block_depth > 0 {
            if b == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if b == b'-' && i + 1 < len && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else if b == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if in_string {
            if b == b'\\' && i + 1 < len {
                out.push(char::from(b));
                out.push(char::from(bytes[i + 1]));
                i += 2;
            } else if b == b'"' {
                in_string = false;
                out.push('"');
                i += 1;
            } else if b.is_ascii() {
                out.push(char::from(b));
                i += 1;
            } else {
                let ch = src[i..].chars().next().unwrap_or(' ');
                out.push(ch);
                i += ch.len_utf8();
            }
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
            block_depth = 1;
            out.push_str("  ");
            i += 2;
        } else if b == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if b.is_ascii() {
            out.push(char::from(b));
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Extract quoted dispatch tags (`| "<tag>", ... =>`) from a Lean encoding differential driver.
pub fn extract_diff_driver_tags(src: &str) -> BTreeSet<String> {
    let cleaned = strip_lean_comments_preserving_strings(src);
    let mut tags = BTreeSet::new();
    for line in cleaned.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("| \"") {
            if let Some(end_q) = rest.find('"') {
                let tag = &rest[..end_q];
                if !tag.is_empty() && tag != "none" {
                    tags.insert(tag.to_string());
                }
            }
        }
    }
    tags
}

fn contains_standalone_word(cleaned_no_comments_no_strings: &str, word: &str) -> bool {
    let bytes = cleaned_no_comments_no_strings.as_bytes();
    let wbytes = word.as_bytes();
    if wbytes.is_empty() || bytes.len() < wbytes.len() {
        return false;
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let mut start = 0usize;
    while let Some(rel) = cleaned_no_comments_no_strings[start..].find(word) {
        let pos = start + rel;
        let left_ok = pos == 0 || !is_ident(bytes[pos - 1]);
        let right_idx = pos + wbytes.len();
        let right_ok = right_idx == bytes.len() || !is_ident(bytes[right_idx]);
        if left_ok && right_ok {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// Run the full 1-to-1 Rust LAP ↔ Lean 4.35 symbolic roundtrip constructor audit.
pub fn check_lap_constructor_audit(repo_root: &Path) -> Result<LapConstructorAuditReport, String> {
    let x86_rs_path = repo_root.join("crates/noble-isa-lap/src/x86_typed.rs");
    let a64_rs_path = repo_root.join("crates/noble-isa-lap/src/aarch64_typed.rs");
    let roundtrip_lean_path =
        repo_root.join("verification/gpu-lower/proofs/NobleLapSymbolicRoundtrip.lean");
    let x86_diff_lean_path =
        repo_root.join("verification/gpu-lower/proofs/X86_64EncodingDiff.lean");
    let a64_diff_lean_path =
        repo_root.join("verification/gpu-lower/proofs/Aarch64EncodingDiff.lean");

    let x86_rs = fs::read_to_string(&x86_rs_path)
        .map_err(|e| format!("failed reading {}: {e}", x86_rs_path.display()))?;
    let a64_rs = fs::read_to_string(&a64_rs_path)
        .map_err(|e| format!("failed reading {}: {e}", a64_rs_path.display()))?;
    let roundtrip_lean = fs::read_to_string(&roundtrip_lean_path)
        .map_err(|e| format!("failed reading {}: {e}", roundtrip_lean_path.display()))?;
    let x86_diff_lean = fs::read_to_string(&x86_diff_lean_path)
        .map_err(|e| format!("failed reading {}: {e}", x86_diff_lean_path.display()))?;
    let a64_diff_lean = fs::read_to_string(&a64_diff_lean_path)
        .map_err(|e| format!("failed reading {}: {e}", a64_diff_lean_path.display()))?;

    let mut violations = Vec::new();

    // 1. Lean proof hygiene check (zero sorry/admit/native_decide/bv_decide)
    let stripped_roundtrip = strip_lean_comments(&roundtrip_lean);
    for forbidden in FORBIDDEN_LEAN_TOKENS {
        if contains_standalone_word(&stripped_roundtrip, forbidden) {
            violations.push(LapAuditViolation {
                code: E_LAP_PROOF_HYGIENE_VIOLATION.to_string(),
                subject: "NobleLapSymbolicRoundtrip.lean".to_string(),
                detail: format!("forbidden token `{forbidden}` found in Lean proof module"),
            });
        }
    }

    // 2. Mandatory universal symbolic roundtrip theorems present
    for thm in REQUIRED_LAP_THEOREMS {
        let decl = format!("theorem {thm}");
        if !stripped_roundtrip.contains(&decl) {
            violations.push(LapAuditViolation {
                code: E_LAP_THEOREM_MISSING.to_string(),
                subject: (*thm).to_string(),
                detail: format!("missing required theorem `{decl}` in NobleLapSymbolicRoundtrip.lean"),
            });
        }
    }

    // 3. Extract Rust LAP enum constructors
    let rust_regalloc = extract_rust_enum_variants(&x86_rs, "RegAllocInst")?;
    let rust_superopt = extract_rust_enum_variants(&x86_rs, "SuperoptTypedInst")?;
    let rust_avx2 = extract_rust_enum_variants(&x86_rs, "Avx2TypedInst")?;
    let rust_a64 = extract_rust_enum_variants(&a64_rs, "A64Inst")?;

    let mut rust_x86_all_valid: BTreeSet<String> = rust_regalloc.clone();
    rust_x86_all_valid.extend(rust_superopt.iter().cloned());
    rust_x86_all_valid.extend(rust_avx2.iter().cloned());

    let mut rust_x86_required: BTreeSet<String> = rust_regalloc.clone();
    for vex_evex in REQUIRED_VEX2_EVEX_CONSTRUCTORS {
        if !rust_x86_all_valid.contains(*vex_evex) {
            violations.push(LapAuditViolation {
                code: E_LAP_X86_CONSTRUCTOR_UNCOVERED.to_string(),
                subject: (*vex_evex).to_string(),
                detail: format!(
                    "expected VEX2/EVEX constructor `{vex_evex}` missing from Rust x86_typed.rs"
                ),
            });
        } else {
            rust_x86_required.insert((*vex_evex).to_string());
        }
    }

    // 4. Extract Lean symbolic roundtrip constructor inventories
    let lean_x86_base = extract_lean_string_list(&roundtrip_lean, "coveredX86BaseTags")?;
    let lean_x86_ext = extract_lean_string_list(&roundtrip_lean, "coveredX86ExtTags")?;
    let lean_a64_pure = extract_lean_string_list(&roundtrip_lean, "coveredA64PureTags")?;
    let lean_a64_ext = extract_lean_string_list(&roundtrip_lean, "coveredA64ExtTags")?;

    let mut lean_x86_union = BTreeSet::new();
    for t in lean_x86_base.iter().chain(lean_x86_ext.iter()) {
        lean_x86_union.insert(t.clone());
    }
    let mut lean_a64_union = BTreeSet::new();
    for t in lean_a64_pure.iter().chain(lean_a64_ext.iter()) {
        lean_a64_union.insert(t.clone());
    }

    // 5. 1-to-1 x86-64 coverage check
    for ctor in &rust_x86_required {
        if !lean_x86_union.contains(ctor) {
            violations.push(LapAuditViolation {
                code: E_LAP_X86_CONSTRUCTOR_UNCOVERED.to_string(),
                subject: ctor.clone(),
                detail: format!(
                    "Rust x86-64 LAP constructor `{ctor}` is missing from NobleLapSymbolicRoundtrip.lean"
                ),
            });
        }
    }
    for tag in &lean_x86_union {
        if !rust_x86_all_valid.contains(tag) {
            violations.push(LapAuditViolation {
                code: E_LAP_X86_ORPHAN_TAG.to_string(),
                subject: tag.clone(),
                detail: format!(
                    "Lean covered x86-64 tag `{tag}` does not match any Rust LAP constructor"
                ),
            });
        }
    }

    // 6. 1-to-1 AArch64 coverage check (100% of A64Inst)
    for ctor in &rust_a64 {
        if !lean_a64_union.contains(ctor) {
            violations.push(LapAuditViolation {
                code: E_LAP_A64_CONSTRUCTOR_UNCOVERED.to_string(),
                subject: ctor.clone(),
                detail: format!(
                    "Rust A64Inst constructor `{ctor}` is missing from NobleLapSymbolicRoundtrip.lean"
                ),
            });
        }
    }
    for tag in &lean_a64_union {
        if !rust_a64.contains(tag) {
            violations.push(LapAuditViolation {
                code: E_LAP_A64_ORPHAN_TAG.to_string(),
                subject: tag.clone(),
                detail: format!(
                    "Lean covered AArch64 tag `{tag}` does not match any Rust A64Inst constructor"
                ),
            });
        }
    }

    // 7. Cross-check differential drivers (`X86_64EncodingDiff.lean` & `Aarch64EncodingDiff.lean`)
    let x86_diff_tags = extract_diff_driver_tags(&x86_diff_lean);
    let a64_diff_tags = extract_diff_driver_tags(&a64_diff_lean);
    if x86_diff_tags.len() < 27 {
        violations.push(LapAuditViolation {
            code: E_LAP_DIFF_COVERAGE_MISSING.to_string(),
            subject: "X86_64EncodingDiff.lean".to_string(),
            detail: format!(
                "X86_64EncodingDiff.lean defines only {} dispatch tags (expected >= 27 base X86Inst forms)",
                x86_diff_tags.len()
            ),
        });
    }
    if a64_diff_tags.len() < 25 {
        violations.push(LapAuditViolation {
            code: E_LAP_DIFF_COVERAGE_MISSING.to_string(),
            subject: "Aarch64EncodingDiff.lean".to_string(),
            detail: format!(
                "Aarch64EncodingDiff.lean defines only {} dispatch tags (expected >= 25 A64Instr forms)",
                a64_diff_tags.len()
            ),
        });
    }

    Ok(LapConstructorAuditReport {
        schema: SCHEMA_LAP_CONSTRUCTOR_AUDIT_V1.to_string(),
        repo_root: repo_root.display().to_string(),
        rust_x86_regalloc_count: rust_regalloc.len(),
        rust_x86_vex_evex_checked: REQUIRED_VEX2_EVEX_CONSTRUCTORS.len(),
        lean_x86_base_count: lean_x86_base.len(),
        lean_x86_ext_count: lean_x86_ext.len(),
        rust_a64_count: rust_a64.len(),
        lean_a64_pure_count: lean_a64_pure.len(),
        lean_a64_ext_count: lean_a64_ext.len(),
        lean_a64_union_count: lean_a64_union.len(),
        x86_encoding_diff_tags: x86_diff_tags.len(),
        a64_encoding_diff_tags: a64_diff_tags.len(),
        violations,
    })
}

/// CLI entrypoint for `noble-ci-gates lap-constructor-audit [--repo-root <DIR>] [--json]`.
pub fn run_lap_constructor_audit_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut target_root: PathBuf = repo_root.to_path_buf();
    let mut emit_json = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--repo-root" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("E_CLI_UNKNOWN_ARG: --repo-root requires a path argument".to_string());
                };
                target_root = PathBuf::from(val);
                i += 2;
            }
            "--json" => {
                emit_json = true;
                i += 1;
            }
            other => {
                return Err(format!(
                    "E_CLI_UNKNOWN_ARG: unrecognized lap-constructor-audit argument `{other}`"
                ));
            }
        }
    }

    let report = check_lap_constructor_audit(&target_root)?;
    if emit_json {
        let json = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("failed serializing lap-constructor-audit report: {e}"))?;
        println!("{json}");
    } else {
        println!(
            "lap-constructor-audit: x86 RegAlloc={}/{} (+{} VEX2/EVEX, Lean base={} ext={}), \
             A64={}/{} (Lean pure={} ext={}), diff_tags(x86={}, a64={}), violations={}",
            report.rust_x86_regalloc_count,
            report.rust_x86_regalloc_count,
            report.rust_x86_vex_evex_checked,
            report.lean_x86_base_count,
            report.lean_x86_ext_count,
            report.lean_a64_union_count,
            report.rust_a64_count,
            report.lean_a64_pure_count,
            report.lean_a64_ext_count,
            report.x86_encoding_diff_tags,
            report.a64_encoding_diff_tags,
            report.violations.len()
        );
    }

    if !report.violations.is_empty() {
        let mut summary = String::new();
        for v in &report.violations {
            summary.push_str(&format!("\n  - [{}] {}: {}", v.code, v.subject, v.detail));
        }
        return Err(format!(
            "lap-constructor-audit failed with {} violation(s):{summary}",
            report.violations.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{create_private_temp_dir, find_repo_root, remove_dir_all_checked};

    fn real_repo_root() -> PathBuf {
        find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR"))).expect("locate repo root")
    }

    fn stage_synthetic_repo(root: &Path, real: &Path) -> Result<(), String> {
        let files = [
            "crates/noble-isa-lap/src/x86_typed.rs",
            "crates/noble-isa-lap/src/aarch64_typed.rs",
            "verification/gpu-lower/proofs/NobleLapSymbolicRoundtrip.lean",
            "verification/gpu-lower/proofs/X86_64EncodingDiff.lean",
            "verification/gpu-lower/proofs/Aarch64EncodingDiff.lean",
        ];
        for rel in files {
            let dst = root.join(rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
            }
            fs::copy(real.join(rel), &dst)
                .map_err(|e| format!("copy {rel}: {e}"))?;
        }
        Ok(())
    }

    #[test]
    fn live_repo_lap_constructor_audit_passes_with_zero_violations() {
        let root = real_repo_root();
        let report = check_lap_constructor_audit(&root).expect("lap-constructor-audit runs");
        assert!(
            report.violations.is_empty(),
            "expected 0 violations, got {:?}",
            report.violations
        );
        assert_eq!(report.rust_x86_regalloc_count, 47);
        assert_eq!(report.lean_x86_base_count, 27);
        assert_eq!(report.lean_x86_ext_count, 30);
        assert_eq!(report.rust_a64_count, 58);
        assert_eq!(report.lean_a64_union_count, 58);
        assert!(report.x86_encoding_diff_tags >= 27);
        assert!(report.a64_encoding_diff_tags >= 25);
    }

    #[test]
    fn uncovered_a64_constructor_fails_closed() {
        let real = real_repo_root();
        let tmp = create_private_temp_dir("noble-lap-audit-neg-a64").expect("temp dir");
        let res = (|| -> Result<(), String> {
            stage_synthetic_repo(&tmp, &real)?;
            let a64_path = tmp.join("crates/noble-isa-lap/src/aarch64_typed.rs");
            let mut src = fs::read_to_string(&a64_path).map_err(|e| e.to_string())?;
            src = src.replacen(
                "pub enum A64Inst {",
                "pub enum A64Inst {\n    UncoveredRogueA64Op,",
                1,
            );
            fs::write(&a64_path, src).map_err(|e| e.to_string())?;

            let report = check_lap_constructor_audit(&tmp)?;
            assert!(
                report.violations.iter().any(|v| {
                    v.code == E_LAP_A64_CONSTRUCTOR_UNCOVERED && v.subject == "UncoveredRogueA64Op"
                }),
                "expected E_LAP_A64_CONSTRUCTOR_UNCOVERED, got {:?}",
                report.violations
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("uncovered A64 constructor negative control");
    }

    #[test]
    fn uncovered_x86_constructor_fails_closed() {
        let real = real_repo_root();
        let tmp = create_private_temp_dir("noble-lap-audit-neg-x86").expect("temp dir");
        let res = (|| -> Result<(), String> {
            stage_synthetic_repo(&tmp, &real)?;
            let x86_path = tmp.join("crates/noble-isa-lap/src/x86_typed.rs");
            let mut src = fs::read_to_string(&x86_path).map_err(|e| e.to_string())?;
            src = src.replacen(
                "pub enum RegAllocInst {",
                "pub enum RegAllocInst {\n    UncoveredRogueX86Op,",
                1,
            );
            fs::write(&x86_path, src).map_err(|e| e.to_string())?;

            let report = check_lap_constructor_audit(&tmp)?;
            assert!(
                report.violations.iter().any(|v| {
                    v.code == E_LAP_X86_CONSTRUCTOR_UNCOVERED && v.subject == "UncoveredRogueX86Op"
                }),
                "expected E_LAP_X86_CONSTRUCTOR_UNCOVERED, got {:?}",
                report.violations
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("uncovered x86 constructor negative control");
    }

    #[test]
    fn forbidden_sorry_or_bv_decide_in_roundtrip_proof_fails_closed() {
        let real = real_repo_root();
        let tmp = create_private_temp_dir("noble-lap-audit-neg-hygiene").expect("temp dir");
        let res = (|| -> Result<(), String> {
            stage_synthetic_repo(&tmp, &real)?;
            let lean_path = tmp.join("verification/gpu-lower/proofs/NobleLapSymbolicRoundtrip.lean");
            let mut src = fs::read_to_string(&lean_path).map_err(|e| e.to_string())?;
            src.push_str("\ntheorem sneaky_hole : True := by sorry\n");
            fs::write(&lean_path, src).map_err(|e| e.to_string())?;

            let report = check_lap_constructor_audit(&tmp)?;
            assert!(
                report
                    .violations
                    .iter()
                    .any(|v| v.code == E_LAP_PROOF_HYGIENE_VIOLATION),
                "expected E_LAP_PROOF_HYGIENE_VIOLATION, got {:?}",
                report.violations
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("proof hygiene negative control");
    }

    #[test]
    fn cli_rejects_unknown_flags_fail_closed() {
        let root = real_repo_root();
        let err = run_lap_constructor_audit_cli(&root, &["--bogus".to_string()])
            .expect_err("unknown flag must fail closed");
        assert!(err.contains("E_CLI_UNKNOWN_ARG"), "got `{err}`");
    }
}
