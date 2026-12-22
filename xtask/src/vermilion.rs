#![forbid(unsafe_code)]
//! Honest Live Vermilion -> Lean 4 Verification Runner & Schema v3 Report Builder
//! for `crates/noble-pcc-core` and `crates/noble-pcc-elf-core`.
//!
//! Pure-Rust port of `scripts/verify-vermilion-core.sh` and
//! `scripts/lib/vermilion_core_report.py` (zero Python/bash dependencies).
//!
//! Drives the real 5-stage Vermilion pipeline (strictly read-only against Vermilion):
//!   1. Pinned Verus front end (`rust_verify --no-verify`, `VERUS_VIR_EXPORT`)
//!   2. Direct SST lowering (`vermilion_direct --module <mod>`)
//!   3. Lean VC generation (`vrml_gen`)
//!   4. Lean kernel obligation discharge (`vrml_check`)
//!   5. Independent axiom & zero-sorry twin audit (`vrml_sync` + `vrml_check --twin-check`,
//!      running `#vrml_audit` enforcing strictly ["propext", "Classical.choice", "Quot.sound"])

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

use serde_json::{json, Map, Value};

use crate::util;
use crate::verus_pins::is_ident_cont;

pub const SCHEMA_V3: &str = "noble-vermilion-core-probe/v3";
pub const EXPECTED_VERMILION_REV: &str = "e73578c7cc307cfd333f506ac2b0ab063e3bdd3a";

/// Complete 48-module userland Verus TCB roster across `crates/noble-pcc-elf-core`
/// (including `tcb_parsers::*`, `meta_audit_core`, `vc_cert_checker_core`,
/// `elf64_loader::riscv64`, `lean_kernel_driver_core`, `npkg_header_core::v3`) and
/// `crates/noble-pcc-core` (including `boot_attest_core`, `daemon_shell_trace_core`).
pub const DEFAULT_MODULES: &[&str] = &[
    // crates/noble-pcc-elf-core (33 modules)
    "admission_core",
    "blake3_core",
    "bound_dominance_core",
    "dag_scc_core",
    "elf64_loader",
    "elf64_loader::riscv64",
    "extent_math",
    "interval_math",
    "lean_kernel_arena_core",
    "lean_kernel_driver_core",
    "lean_kernel_ind_core",
    "lean_kernel_level_core",
    "lean_kernel_whnf_core",
    "linked_window_core",
    "meta_audit_core",
    "nld1_nfat_core",
    "npkg_header_core",
    "npkg_header_core::v3",
    "nssa_merkle_core",
    "optb_stmt_core",
    "pqc_lms_core",
    "receipt_admit_core",
    "store_link_core",
    "tcb_parsers::base_olean_stage_core",
    "tcb_parsers::export_dag_parse_core",
    "tcb_parsers::nssa_parser_core",
    "tcb_parsers::release_checker_core",
    "tcb_parsers::seccomp_cbpf_core",
    "tcb_parsers::strict_json_core",
    "tcb_parsers::wasm_interp_core",
    "text_early_cutoff",
    "vc_cert_checker_core",
    "wx_hotswap_core",
    // crates/noble-pcc-core userland (15 modules)
    "boot_attest_core",
    "ca_fs",
    "canonical_encode_core",
    "cap_arena",
    "ceremony_journal_core",
    "daemon_shell_trace_core",
    "dossier_gate_core",
    "egress_core",
    "execd_slot_core",
    "firewall_http_core",
    "gossip_peer_core",
    "hss_state_core",
    "linear_ring",
    "mesh_proto",
    "sip_loader",
];

/// Complete 49-module Verus TCB roster (all 48 userland modules + `pvh_pt_audit`).
pub const ALL_CORE_MODULES: &[&str] = &[
    // crates/noble-pcc-elf-core (33 modules)
    "admission_core",
    "blake3_core",
    "bound_dominance_core",
    "dag_scc_core",
    "elf64_loader",
    "elf64_loader::riscv64",
    "extent_math",
    "interval_math",
    "lean_kernel_arena_core",
    "lean_kernel_driver_core",
    "lean_kernel_ind_core",
    "lean_kernel_level_core",
    "lean_kernel_whnf_core",
    "linked_window_core",
    "meta_audit_core",
    "nld1_nfat_core",
    "npkg_header_core",
    "npkg_header_core::v3",
    "nssa_merkle_core",
    "optb_stmt_core",
    "pqc_lms_core",
    "receipt_admit_core",
    "store_link_core",
    "tcb_parsers::base_olean_stage_core",
    "tcb_parsers::export_dag_parse_core",
    "tcb_parsers::nssa_parser_core",
    "tcb_parsers::release_checker_core",
    "tcb_parsers::seccomp_cbpf_core",
    "tcb_parsers::strict_json_core",
    "tcb_parsers::wasm_interp_core",
    "text_early_cutoff",
    "vc_cert_checker_core",
    "wx_hotswap_core",
    // crates/noble-pcc-core (16 modules, including pvh_pt_audit)
    "boot_attest_core",
    "ca_fs",
    "canonical_encode_core",
    "cap_arena",
    "ceremony_journal_core",
    "daemon_shell_trace_core",
    "dossier_gate_core",
    "egress_core",
    "execd_slot_core",
    "firewall_http_core",
    "gossip_peer_core",
    "hss_state_core",
    "linear_ring",
    "mesh_proto",
    "pvh_pt_audit",
    "sip_loader",
];

pub const DEFAULT_MODULES_CSV: &str = "\
admission_core,blake3_core,bound_dominance_core,dag_scc_core,elf64_loader,elf64_loader::riscv64,\
extent_math,interval_math,lean_kernel_arena_core,lean_kernel_driver_core,lean_kernel_ind_core,\
lean_kernel_level_core,lean_kernel_whnf_core,linked_window_core,meta_audit_core,nld1_nfat_core,\
npkg_header_core,npkg_header_core::v3,nssa_merkle_core,optb_stmt_core,pqc_lms_core,\
receipt_admit_core,store_link_core,tcb_parsers::base_olean_stage_core,\
tcb_parsers::export_dag_parse_core,tcb_parsers::nssa_parser_core,tcb_parsers::release_checker_core,\
tcb_parsers::seccomp_cbpf_core,tcb_parsers::strict_json_core,tcb_parsers::wasm_interp_core,\
text_early_cutoff,vc_cert_checker_core,wx_hotswap_core,boot_attest_core,ca_fs,\
canonical_encode_core,cap_arena,ceremony_journal_core,daemon_shell_trace_core,dossier_gate_core,\
egress_core,execd_slot_core,firewall_http_core,gossip_peer_core,hss_state_core,linear_ring,\
mesh_proto,sip_loader";

pub const ALL_CORE_MODULES_CSV: &str = "\
admission_core,blake3_core,bound_dominance_core,dag_scc_core,elf64_loader,elf64_loader::riscv64,\
extent_math,interval_math,lean_kernel_arena_core,lean_kernel_driver_core,lean_kernel_ind_core,\
lean_kernel_level_core,lean_kernel_whnf_core,linked_window_core,meta_audit_core,nld1_nfat_core,\
npkg_header_core,npkg_header_core::v3,nssa_merkle_core,optb_stmt_core,pqc_lms_core,\
receipt_admit_core,store_link_core,tcb_parsers::base_olean_stage_core,\
tcb_parsers::export_dag_parse_core,tcb_parsers::nssa_parser_core,tcb_parsers::release_checker_core,\
tcb_parsers::seccomp_cbpf_core,tcb_parsers::strict_json_core,tcb_parsers::wasm_interp_core,\
text_early_cutoff,vc_cert_checker_core,wx_hotswap_core,boot_attest_core,ca_fs,\
canonical_encode_core,cap_arena,ceremony_journal_core,daemon_shell_trace_core,dossier_gate_core,\
egress_core,execd_slot_core,firewall_http_core,gossip_peer_core,hss_state_core,linear_ring,\
mesh_proto,pvh_pt_audit,sip_loader";

pub const PROVENANCE_KNOWN_STATUSES: &[&str] = &[
    "measured_no_smt_discharge",
    "measured_smt_discharge",
    "unknown",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModuleCrateOwner {
    ElfCore,
    PccCore,
}

impl ModuleCrateOwner {
    pub const fn crate_src_dir(self) -> &'static str {
        match self {
            Self::ElfCore => "crates/noble-pcc-elf-core/src",
            Self::PccCore => "crates/noble-pcc-core/src",
        }
    }

    pub const fn lib_rs_rel(self) -> &'static str {
        match self {
            Self::ElfCore => "crates/noble-pcc-elf-core/src/lib.rs",
            Self::PccCore => "crates/noble-pcc-core/src/lib.rs",
        }
    }

    pub const fn vir_filename(self) -> &'static str {
        match self {
            Self::ElfCore => "noble-pcc-elf-core.vir.bin",
            Self::PccCore => "noble-pcc-core.vir.bin",
        }
    }
}

/// Canonicalize a Vermilion module selector (`foo`, `tcb_parsers::strict_json_core`, or
/// `tcb_parsers/strict_json_core`) into `(canonical_mod_path, relative_rs_path)`.
/// Fails closed on empty segments, path traversal, or non-identifier characters.
pub fn canonicalize_module_name(raw: &str) -> Result<(String, String), String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("ERROR: empty Vermilion module selector".to_string());
    }
    let normalized = trimmed.replace('/', "::");
    let mut segments = Vec::new();
    for seg in normalized.split("::") {
        if seg.is_empty() {
            return Err(format!(
                "ERROR: invalid Vermilion module selector `{raw}` (empty segment)"
            ));
        }
        let mut chars = seg.chars();
        let Some(first) = chars.next() else {
            return Err(format!(
                "ERROR: invalid Vermilion module selector `{raw}` (empty segment)"
            ));
        };
        if !(first.is_ascii_alphabetic() || first == '_')
            || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Err(format!(
                "ERROR: invalid Vermilion module segment `{seg}` in `{raw}`"
            ));
        }
        segments.push(seg);
    }
    let canonical = segments.join("::");
    let rel_rs = format!("{}.rs", segments.join("/"));
    Ok((canonical, rel_rs))
}

/// Flatten a canonical module selector (`tcb_parsers::strict_json_core`) into a
/// filename-safe artifact stem (`tcb_parsers__strict_json_core`). Single-segment
/// names are returned unchanged.
pub fn module_artifact_stem(module: &str) -> String {
    module.replace("::", "__").replace('/', "__")
}

/// Resolve a Vermilion module selector to its owning crate and repo-relative `.rs` path.
pub fn resolve_module_source(
    repo_root: &Path,
    raw_module: &str,
) -> Result<(String, ModuleCrateOwner, String), String> {
    let (canonical, rel_rs) = canonicalize_module_name(raw_module)?;
    let elf_rel = format!("{}/{rel_rs}", ModuleCrateOwner::ElfCore.crate_src_dir());
    if repo_root.join(&elf_rel).is_file() {
        return Ok((canonical, ModuleCrateOwner::ElfCore, elf_rel));
    }
    let core_rel = format!("{}/{rel_rs}", ModuleCrateOwner::PccCore.crate_src_dir());
    if repo_root.join(&core_rel).is_file() {
        return Ok((canonical, ModuleCrateOwner::PccCore, core_rel));
    }
    Err(format!(
        "ERROR: missing target source file in crates/noble-pcc-elf-core/src/ or crates/noble-pcc-core/src/: {rel_rs}"
    ))
}

#[derive(Debug, Clone)]
pub struct VermilionBudgets {
    pub rung_budget: u64,
    pub saturate_budget: u64,
    pub smt_budget: u64,
    pub smt_timeout_secs: u64,
}

impl Default for VermilionBudgets {
    fn default() -> Self {
        Self {
            rung_budget: 5000,
            saturate_budget: 160_000,
            smt_budget: 2000,
            smt_timeout_secs: 2,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ToolchainInfo {
    pub ready: bool,
    pub layout: String,
    pub expected_rev: String,
    pub observed_rev: Option<String>,
    pub revision_verified: bool,
    pub allow_unpinned: bool,
    pub budgets: Option<VermilionBudgets>,
}

#[derive(Debug, Clone)]
struct RungHintsMeasurement {
    state: &'static str,
    counts: BTreeMap<String, usize>,
    smt_winner_count: usize,
}

#[derive(Debug, Clone)]
pub struct CheckJsonSummary {
    pub complete: bool,
    pub failed_obligations: BTreeSet<String>,
    pub failed_ns_reasons: BTreeMap<String, Vec<String>>,
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn read_text_lossy(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

fn opt_int(value: Option<&Value>) -> Option<i64> {
    let v = value?;
    if v.is_null() {
        return None;
    }
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    if let Some(s) = v.as_str() {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return None;
        }
        return trimmed.parse::<i64>().ok();
    }
    None
}

// ---------------------------------------------------------------------------
// Source & IR Pattern Scanners (pure Rust, zero regex crate)
// ---------------------------------------------------------------------------

fn strip_simple_c_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < n {
                i += 2;
            } else {
                i = n;
            }
            continue;
        }
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn match_word_at(chars: &[char], pos: usize, word: &str) -> Option<usize> {
    if pos > 0 && is_ident_cont(chars[pos - 1]) {
        return None;
    }
    let mut i = pos;
    for expected in word.chars() {
        if i >= chars.len() || chars[i] != expected {
            return None;
        }
        i += 1;
    }
    if i < chars.len() && is_ident_cont(chars[i]) {
        return None;
    }
    Some(i)
}

fn skip_ws(chars: &[char], mut pos: usize) -> usize {
    while pos < chars.len() && chars[pos].is_whitespace() {
        pos += 1;
    }
    pos
}

/// Return `const` item names declared in Rust source (excluding comments).
pub fn declared_const_names(src: &str) -> BTreeSet<String> {
    let cleaned = strip_simple_c_comments(src);
    let mut names = BTreeSet::new();
    for line in cleaned.lines() {
        let chars: Vec<char> = line.chars().collect();
        let n = chars.len();
        let mut i = skip_ws(&chars, 0);
        // Optional `pub(?:\([^)]*\))?\s+`
        if let Some(mut after_pub) = match_word_at(&chars, i, "pub") {
            if after_pub < n && chars[after_pub] == '(' {
                after_pub += 1;
                while after_pub < n && chars[after_pub] != ')' {
                    after_pub += 1;
                }
                if after_pub >= n {
                    continue;
                }
                after_pub += 1;
            }
            let after_ws = skip_ws(&chars, after_pub);
            if after_ws > after_pub {
                i = after_ws;
            } else {
                continue;
            }
        }
        let Some(after_const) = match_word_at(&chars, i, "const") else {
            continue;
        };
        let name_start = skip_ws(&chars, after_const);
        if name_start == after_const {
            continue;
        }
        let mut name_end = name_start;
        while name_end < n && is_ident_cont(chars[name_end]) {
            name_end += 1;
        }
        if name_end == name_start {
            continue;
        }
        let colon = skip_ws(&chars, name_end);
        if colon < n && chars[colon] == ':' {
            let name: String = chars[name_start..name_end].iter().collect();
            names.insert(name);
        }
    }
    names
}

fn count_spec_fns(src: &str) -> usize {
    // `\b(?:pub\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+([A-Za-z0-9_]+)`
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut count = 0usize;
    let mut i = 0usize;
    while i < n {
        if let Some(after_spec) = match_word_at(&chars, i, "spec") {
            let p = skip_ws(&chars, after_spec);
            if p > after_spec {
                if let Some(after_fn) = match_word_at(&chars, p, "fn") {
                    let ns = skip_ws(&chars, after_fn);
                    if ns > after_fn && ns < n && is_ident_cont(chars[ns]) {
                        let mut ne = ns;
                        while ne < n && is_ident_cont(chars[ne]) {
                            ne += 1;
                        }
                        count += 1;
                        i = ne;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    count
}

fn count_proof_fns(src: &str) -> usize {
    // `\b(?:pub\s+)?proof\s+fn\s+([A-Za-z0-9_]+)`
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut count = 0usize;
    let mut i = 0usize;
    while i < n {
        if let Some(after_proof) = match_word_at(&chars, i, "proof") {
            let p = skip_ws(&chars, after_proof);
            if p > after_proof {
                if let Some(after_fn) = match_word_at(&chars, p, "fn") {
                    let ns = skip_ws(&chars, after_fn);
                    if ns > after_fn && ns < n && is_ident_cont(chars[ns]) {
                        let mut ne = ns;
                        while ne < n && is_ident_cont(chars[ne]) {
                            ne += 1;
                        }
                        count += 1;
                        i = ne;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    count
}

fn count_exec_fns(src: &str) -> usize {
    // `(?m)^(?:pub\s+)?fn\s+([A-Za-z0-9_]+)`
    let mut count = 0usize;
    for line in src.lines() {
        let chars: Vec<char> = line.chars().collect();
        let n = chars.len();
        let mut i = 0usize;
        if let Some(after_pub) = match_word_at(&chars, i, "pub") {
            let p = skip_ws(&chars, after_pub);
            if p > after_pub {
                i = p;
            }
        }
        if let Some(after_fn) = match_word_at(&chars, i, "fn") {
            let ns = skip_ws(&chars, after_fn);
            if ns > after_fn && ns < n && is_ident_cont(chars[ns]) {
                count += 1;
            }
        }
    }
    count
}

fn match_lit_str(s: &str, pos: usize, lit: &str) -> Option<usize> {
    if s[pos..].starts_with(lit) {
        Some(pos + lit.len())
    } else {
        None
    }
}

fn skip_ws_byte(s: &str, mut pos: usize) -> usize {
    for (off, ch) in s[pos..].char_indices() {
        if !ch.is_whitespace() {
            return pos + off;
        }
    }
    pos = s.len();
    pos
}

/// Match `\(function \(id "[^"]+" \([^)]*\) "([^"]+)"\)\s*\(typarams\)\s*\(binders\)\s*\(requires\)\s*\(body\s*\)\)`
fn find_empty_body_ir_fns(ir_text: &str) -> Vec<String> {
    let mut results = Vec::new();
    let needle = "(function (id \"";
    let mut search_from = 0usize;
    while let Some(rel) = ir_text[search_from..].find(needle) {
        let start = search_from + rel;
        let mut p = start + needle.len();
        // Match `[^"]+` then `"`
        let Some(q1_rel) = ir_text[p..].find('"') else {
            break;
        };
        if q1_rel == 0 {
            search_from = start + 1;
            continue;
        }
        p += q1_rel + 1;
        // Match ` (` then `[^)]*` then `) "`
        let Some(p2) = match_lit_str(ir_text, p, " (") else {
            search_from = start + 1;
            continue;
        };
        let Some(close_paren_rel) = ir_text[p2..].find(')') else {
            search_from = start + 1;
            continue;
        };
        let Some(p3) = match_lit_str(ir_text, p2 + close_paren_rel, ") \"") else {
            search_from = start + 1;
            continue;
        };
        let Some(q2_rel) = ir_text[p3..].find('"') else {
            search_from = start + 1;
            continue;
        };
        if q2_rel == 0 {
            search_from = start + 1;
            continue;
        }
        let fn_name = &ir_text[p3..p3 + q2_rel];
        let Some(p4) = match_lit_str(ir_text, p3 + q2_rel, "\")") else {
            search_from = start + 1;
            continue;
        };
        let p5 = skip_ws_byte(ir_text, p4);
        let Some(p6) = match_lit_str(ir_text, p5, "(typarams)") else {
            search_from = start + 1;
            continue;
        };
        let p7 = skip_ws_byte(ir_text, p6);
        let Some(p8) = match_lit_str(ir_text, p7, "(binders)") else {
            search_from = start + 1;
            continue;
        };
        let p9 = skip_ws_byte(ir_text, p8);
        let Some(p10) = match_lit_str(ir_text, p9, "(requires)") else {
            search_from = start + 1;
            continue;
        };
        let p11 = skip_ws_byte(ir_text, p10);
        let Some(p12) = match_lit_str(ir_text, p11, "(body") else {
            search_from = start + 1;
            continue;
        };
        let p13 = skip_ws_byte(ir_text, p12);
        let Some(p14) = match_lit_str(ir_text, p13, "))") else {
            search_from = start + 1;
            continue;
        };
        results.push(fn_name.to_string());
        search_from = p14;
    }
    results
}

// ---------------------------------------------------------------------------
// Check JSON & Rung Hints Parsers
// ---------------------------------------------------------------------------

pub fn parse_check_json(path: &Path) -> CheckJsonSummary {
    let mut failed_obls = BTreeSet::new();
    let mut failed_ns_reasons: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut complete = false;
    if !path.is_file() {
        return CheckJsonSummary {
            complete,
            failed_obligations: failed_obls,
            failed_ns_reasons,
        };
    }
    let Ok(text) = read_text_lossy(path) else {
        return CheckJsonSummary {
            complete: false,
            failed_obligations: failed_obls,
            failed_ns_reasons,
        };
    };
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let Ok(record) = serde_json::from_str::<Value>(line) else {
            return CheckJsonSummary {
                complete: false,
                failed_obligations: failed_obls,
                failed_ns_reasons,
            };
        };
        let Some(obj) = record.as_object() else {
            return CheckJsonSummary {
                complete: false,
                failed_obligations: failed_obls,
                failed_ns_reasons,
            };
        };
        if complete {
            return CheckJsonSummary {
                complete: false,
                failed_obligations: failed_obls,
                failed_ns_reasons,
            };
        }
        if obj.get("$message_type").and_then(Value::as_str) == Some("vrml_check_complete") {
            complete = true;
            continue;
        }
        if obj.get("level").and_then(Value::as_str) == Some("error") {
            let vermilion = obj.get("vermilion").and_then(Value::as_object);
            let obl = vermilion
                .and_then(|v| v.get("obligation"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());
            let Some(obl_name) = obl else {
                return CheckJsonSummary {
                    complete: false,
                    failed_obligations: failed_obls,
                    failed_ns_reasons,
                };
            };
            failed_obls.insert(obl_name.to_string());
            let namespace = vermilion
                .and_then(|v| v.get("namespace"))
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let message = obj
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("obligation failed")
                .to_string();
            let entry = failed_ns_reasons.entry(namespace).or_default();
            if !entry.contains(&message) {
                entry.push(message);
            }
        }
    }
    CheckJsonSummary {
        complete,
        failed_obligations: failed_obls,
        failed_ns_reasons,
    }
}

fn collect_audited_functions_for_twin_check(
    manifest_path: &Path,
    check_json_path: &Path,
) -> Vec<String> {
    let Ok(manifest_text) = fs::read_to_string(manifest_path) else {
        return Vec::new();
    };
    let Ok(manifest) = serde_json::from_str::<Value>(&manifest_text) else {
        return Vec::new();
    };
    let Ok(check_text) = read_text_lossy(check_json_path) else {
        return Vec::new();
    };

    let mut failed_ns: BTreeSet<String> = BTreeSet::new();
    let mut complete = false;
    for raw_line in check_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let Ok(d) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if d.get("$message_type").and_then(Value::as_str) == Some("vrml_check_complete") {
            complete = true;
            continue;
        }
        if d.get("level").and_then(Value::as_str) == Some("error") {
            if let Some(v) = d.get("vermilion").and_then(Value::as_object) {
                if let Some(ns) = v
                    .get("namespace")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    failed_ns.insert(ns.to_string());
                } else if let Some(fn_name) = v
                    .get("function")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    failed_ns.insert(fn_name.to_string());
                }
            }
        }
    }
    if !complete {
        return Vec::new();
    }
    let mut fns = BTreeSet::new();
    if let Some(obls) = manifest.get("obligations").and_then(Value::as_array) {
        for o in obls {
            if let Some(ns) = o.get("namespace").and_then(Value::as_str) {
                if !failed_ns.contains(ns) {
                    fns.insert(ns.to_string());
                }
            }
        }
    }
    fns.into_iter().collect()
}

fn read_rung_hints(mod_dir: &Path, obligations: &[Value]) -> RungHintsMeasurement {
    let path = mod_dir.join(".vermilion").join("rung-hints.json");
    if !path.is_file() {
        return RungHintsMeasurement {
            state: "absent",
            counts: BTreeMap::new(),
            smt_winner_count: 0,
        };
    }
    let Ok(raw) = fs::read_to_string(&path) else {
        return RungHintsMeasurement {
            state: "invalid",
            counts: BTreeMap::new(),
            smt_winner_count: 0,
        };
    };
    let Ok(val) = serde_json::from_str::<Value>(&raw) else {
        return RungHintsMeasurement {
            state: "invalid",
            counts: BTreeMap::new(),
            smt_winner_count: 0,
        };
    };
    let Some(obj) = val.as_object() else {
        return RungHintsMeasurement {
            state: "invalid",
            counts: BTreeMap::new(),
            smt_winner_count: 0,
        };
    };
    if !obj.values().all(Value::is_string) {
        return RungHintsMeasurement {
            state: "invalid",
            counts: BTreeMap::new(),
            smt_winner_count: 0,
        };
    }

    let hashes: Vec<Option<&str>> = obligations
        .iter()
        .map(|o| o.get("statement_hash").and_then(Value::as_str))
        .collect();
    let valid_hashes = !hashes.is_empty() && hashes.iter().all(|h| h.is_some_and(|s| !s.is_empty()));
    let hash_set: BTreeSet<&str> = if valid_hashes {
        hashes.iter().filter_map(|&h| h).collect()
    } else {
        BTreeSet::new()
    };

    let mut in_scope_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (h, rung_val) in obj {
        if let Some(rung) = rung_val.as_str() {
            let trimmed = rung.trim();
            if hash_set.contains(h.as_str()) && !trimmed.is_empty() {
                *in_scope_counts.entry(trimmed.to_string()).or_insert(0) += 1;
            }
        }
    }

    let data_keys: BTreeSet<&str> = obj.keys().map(String::as_str).collect();
    let any_blank_rung = obj
        .values()
        .any(|v| v.as_str().map_or(true, |s| s.trim().is_empty()));

    if !valid_hashes
        || hash_set != data_keys
        || hash_set.len() != hashes.len()
        || any_blank_rung
    {
        let smt_count = *in_scope_counts.get("smt").unwrap_or(&0);
        return RungHintsMeasurement {
            state: "incomplete",
            counts: in_scope_counts,
            smt_winner_count: smt_count,
        };
    }

    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for rung_val in obj.values() {
        if let Some(rung) = rung_val.as_str() {
            *counts.entry(rung.to_string()).or_insert(0) += 1;
        }
    }
    let smt_count = *counts.get("smt").unwrap_or(&0);
    RungHintsMeasurement {
        state: "readable",
        counts,
        smt_winner_count: smt_count,
    }
}

// ---------------------------------------------------------------------------
// Schema v3 Report Builder (`noble-vermilion-core-probe/v3`)
// ---------------------------------------------------------------------------

pub fn module_entry(repo_root: &Path, results_dir: &Path, module: &str) -> Value {
    let (canonical, rel) = match resolve_module_source(repo_root, module) {
        Ok((canon, _owner, rel_path)) => (canon, rel_path),
        Err(_) => match canonicalize_module_name(module) {
            Ok((canon, rel_rs)) => (canon, format!("crates/noble-pcc-core/src/{rel_rs}")),
            Err(_) => (
                module.to_string(),
                format!("crates/noble-pcc-core/src/{module}.rs"),
            ),
        },
    };
    let stem = module_artifact_stem(&canonical);
    let src_path = repo_root.join(&rel);
    let src = if src_path.is_file() {
        fs::read_to_string(&src_path).unwrap_or_default()
    } else {
        String::new()
    };
    let spec_fns_count = count_spec_fns(&src);
    let proof_fns_count = count_proof_fns(&src);
    let exec_fns_count = count_exec_fns(&src);
    let const_names = declared_const_names(&src);

    let meta_path = results_dir.join(format!("{stem}.meta.json"));
    let artifacts_present = meta_path.is_file();

    let mut lowering_exit_code: Option<i64> = None;
    let mut gen_exit_code: Option<i64> = None;
    let mut check_exit_code: Option<i64> = None;
    let mut audit_exit_code: Option<i64> = None;
    let mut lowered_functions: usize = 0;
    let mut zero_obligation_consts: usize = 0;
    let mut obligation_bearing_functions: usize = 0;
    let mut refused_functions: usize = 0;
    let mut total_obligations: usize = 0;
    let mut passed_obligations: usize = 0;
    let mut failed_obligations: usize = 0;
    let mut audited_verified_functions_count: usize = 0;
    let mut audited_verified_obligations_count: usize = 0;
    let mut functions_with_obligations: usize = 0;
    let mut audit_passed = false;
    let mut check_complete = false;
    let mut rung_hints_state = "absent";
    let mut smt_rung_winner_obligations: usize = 0;
    let mut rung_winner_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut verified_functions: Vec<Value> = Vec::new();
    let mut unverified_functions: Vec<Value> = Vec::new();
    let mut refusals: Vec<Value> = Vec::new();
    let mut coverage_failures: Vec<String> = Vec::new();

    let build_entry = |coverage_ok: bool,
                       coverage_failures: Vec<String>,
                       lowering_exit_code: Option<i64>,
                       gen_exit_code: Option<i64>,
                       check_exit_code: Option<i64>,
                       audit_exit_code: Option<i64>,
                       lowered_functions: usize,
                       zero_obligation_consts: usize,
                       obligation_bearing_functions: usize,
                       refused_functions: usize,
                       total_obligations: usize,
                       passed_obligations: usize,
                       failed_obligations: usize,
                       audited_verified_functions_count: usize,
                       audited_verified_obligations_count: usize,
                       functions_with_obligations: usize,
                       audit_passed: bool,
                       check_complete: bool,
                       rung_hints_state: &str,
                       smt_rung_winner_obligations: usize,
                       rung_winner_counts: BTreeMap<String, usize>,
                       verified_functions: Vec<Value>,
                       unverified_functions: Vec<Value>,
                       refusals: Vec<Value>| {
        json!({
            "module": canonical,
            "module_path": rel,
            "artifacts_present": artifacts_present,
            "source_counts": {
                "spec_fns": spec_fns_count,
                "proof_fns": proof_fns_count,
                "exec_fns": exec_fns_count,
            },
            "lowering_exit_code": lowering_exit_code,
            "gen_exit_code": gen_exit_code,
            "check_exit_code": check_exit_code,
            "audit_exit_code": audit_exit_code,
            "lowered_functions": lowered_functions,
            "zero_obligation_consts": zero_obligation_consts,
            "obligation_bearing_functions": obligation_bearing_functions,
            "refused_functions": refused_functions,
            "total_obligations": total_obligations,
            "passed_obligations": passed_obligations,
            "failed_obligations": failed_obligations,
            "audited_verified_functions_count": audited_verified_functions_count,
            "audited_verified_obligations_count": audited_verified_obligations_count,
            "functions_with_obligations": functions_with_obligations,
            "audit_passed": audit_passed,
            "check_complete": check_complete,
            "rung_hints_state": rung_hints_state,
            "smt_rung_winner_obligations": smt_rung_winner_obligations,
            "rung_winner_counts": rung_winner_counts,
            "verified_functions": verified_functions,
            "unverified_functions": unverified_functions,
            "refusals": refusals,
            "coverage_ok": coverage_ok,
            "coverage_failures": coverage_failures,
        })
    };

    if !artifacts_present {
        coverage_failures.push("missing_module_artifacts".to_string());
        return build_entry(
            false,
            coverage_failures,
            lowering_exit_code,
            gen_exit_code,
            check_exit_code,
            audit_exit_code,
            lowered_functions,
            zero_obligation_consts,
            obligation_bearing_functions,
            refused_functions,
            total_obligations,
            passed_obligations,
            failed_obligations,
            audited_verified_functions_count,
            audited_verified_obligations_count,
            functions_with_obligations,
            audit_passed,
            check_complete,
            rung_hints_state,
            smt_rung_winner_obligations,
            rung_winner_counts,
            verified_functions,
            unverified_functions,
            refusals,
        );
    }

    let meta_val = fs::read_to_string(&meta_path)
        .ok()
        .and_then(|s| serde_json::from_str::<Value>(&s).ok());
    let Some(meta_obj) = meta_val.as_ref().and_then(Value::as_object) else {
        coverage_failures.push("invalid_module_metadata".to_string());
        return build_entry(
            false,
            coverage_failures,
            lowering_exit_code,
            gen_exit_code,
            check_exit_code,
            audit_exit_code,
            lowered_functions,
            zero_obligation_consts,
            obligation_bearing_functions,
            refused_functions,
            total_obligations,
            passed_obligations,
            failed_obligations,
            audited_verified_functions_count,
            audited_verified_obligations_count,
            functions_with_obligations,
            audit_passed,
            check_complete,
            rung_hints_state,
            smt_rung_winner_obligations,
            rung_winner_counts,
            verified_functions,
            unverified_functions,
            refusals,
        );
    };
    let Some(mod_dir_str) = meta_obj.get("mod_dir").and_then(Value::as_str) else {
        coverage_failures.push("invalid_module_metadata".to_string());
        return build_entry(
            false,
            coverage_failures,
            lowering_exit_code,
            gen_exit_code,
            check_exit_code,
            audit_exit_code,
            lowered_functions,
            zero_obligation_consts,
            obligation_bearing_functions,
            refused_functions,
            total_obligations,
            passed_obligations,
            failed_obligations,
            audited_verified_functions_count,
            audited_verified_obligations_count,
            functions_with_obligations,
            audit_passed,
            check_complete,
            rung_hints_state,
            smt_rung_winner_obligations,
            rung_winner_counts,
            verified_functions,
            unverified_functions,
            refusals,
        );
    };
    let mod_dir = PathBuf::from(mod_dir_str);

    if meta_obj.get("module").and_then(Value::as_str) != Some(canonical.as_str()) {
        coverage_failures.push("module_identity_mismatch".to_string());
    }
    lowering_exit_code = opt_int(meta_obj.get("lowering_exit"));
    gen_exit_code = opt_int(meta_obj.get("gen_exit"));
    check_exit_code = opt_int(meta_obj.get("check_exit"));
    audit_exit_code = opt_int(meta_obj.get("audit_exit"));

    let mod_ir = mod_dir.join(format!("{stem}.ir.sexp"));
    if mod_ir.is_file() {
        if let Ok(ir_text) = read_text_lossy(&mod_ir) {
            lowered_functions = ir_text.matches("(function (id ").count();
            let empty_consts: Vec<String> = find_empty_body_ir_fns(&ir_text)
                .into_iter()
                .filter(|name| const_names.contains(name))
                .collect();
            zero_obligation_consts = empty_consts.len();
            obligation_bearing_functions = lowered_functions.saturating_sub(zero_obligation_consts);
            refused_functions = ir_text.matches("(refused (id ").count();
        }
    }

    let manifest_path = mod_dir.join("gen").join(format!("{stem}.json"));
    let check_path = mod_dir.join("check.json");
    let mut obligations: Vec<Value> = Vec::new();
    if manifest_path.is_file() && check_path.is_file() {
        if let Ok(manifest_text) = fs::read_to_string(&manifest_path) {
            if let Ok(manifest) = serde_json::from_str::<Value>(&manifest_text) {
                if let Some(arr) = manifest.get("obligations").and_then(Value::as_array) {
                    obligations = arr.clone();
                }
                if let Some(refused_arr) = manifest.get("refused").and_then(Value::as_array) {
                    refusals = refused_arr
                        .iter()
                        .map(|r| {
                            json!({
                                "function": r.get("function").cloned().unwrap_or(Value::Null),
                                "reason": r.get("reason").cloned().unwrap_or(Value::Null),
                            })
                        })
                        .collect();
                }

                let check_summary = parse_check_json(&check_path);
                let mut chk_ok = check_summary.complete;
                let mut names = BTreeSet::new();
                let mut all_valid_names = true;
                for o in &obligations {
                    match o.get("name").and_then(Value::as_str) {
                        Some(n) if !n.trim().is_empty() => {
                            names.insert(n.to_string());
                        }
                        _ => {
                            all_valid_names = false;
                        }
                    }
                }
                if !check_summary.failed_obligations.is_subset(&names)
                    || names.len() != obligations.len()
                    || !all_valid_names
                {
                    chk_ok = false;
                }
                check_complete = chk_ok;

                let mut by_fn: BTreeMap<String, (usize, usize)> = BTreeMap::new();
                for o in &obligations {
                    let ns = o
                        .get("namespace")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    let name = o.get("name").and_then(Value::as_str).unwrap_or("");
                    let counts = by_fn.entry(ns).or_insert((0, 0));
                    counts.0 += 1;
                    if !check_complete || check_summary.failed_obligations.contains(name) {
                        counts.1 += 1;
                    }
                }

                total_obligations = obligations.len();
                functions_with_obligations = by_fn.len();
                if check_complete {
                    failed_obligations = check_summary.failed_obligations.len();
                    passed_obligations = total_obligations.saturating_sub(failed_obligations);
                } else {
                    failed_obligations = total_obligations;
                    passed_obligations = 0;
                }

                let mut verified_fns_raw: Vec<(String, usize)> = Vec::new();
                let mut unverified_fns_raw: Vec<(String, Value)> = Vec::new();
                let mut verified_obls_sum = 0usize;
                for (fn_name, (total, failed)) in &by_fn {
                    if *failed == 0 {
                        verified_fns_raw.push((fn_name.clone(), *total));
                        verified_obls_sum += *total;
                    } else {
                        let reasons = check_summary
                            .failed_ns_reasons
                            .get(fn_name)
                            .cloned()
                            .unwrap_or_else(|| vec!["check incomplete".to_string()]);
                        unverified_fns_raw.push((
                            fn_name.clone(),
                            json!({
                                "function": fn_name,
                                "passed_obligations": total - failed,
                                "total_obligations": total,
                                "failed_obligations": failed,
                                "reasons": reasons,
                            }),
                        ));
                    }
                }

                let audit_ok = !verified_fns_raw.is_empty() && audit_exit_code == Some(0);
                audit_passed = audit_ok;
                if audit_ok {
                    audited_verified_functions_count = verified_fns_raw.len();
                    audited_verified_obligations_count = verified_obls_sum;
                    verified_functions = verified_fns_raw
                        .into_iter()
                        .map(|(f, obls)| json!({ "function": f, "obligations": obls }))
                        .collect();
                } else {
                    for (f, obls) in verified_fns_raw {
                        unverified_fns_raw.push((
                            f.clone(),
                            json!({
                                "function": f,
                                "passed_obligations": obls,
                                "total_obligations": obls,
                                "failed_obligations": 0,
                                "reasons": ["#vrml_audit (--twin-check) failed"],
                            }),
                        ));
                    }
                }
                unverified_fns_raw.sort_by(|a, b| a.0.cmp(&b.0));
                unverified_functions = unverified_fns_raw.into_iter().map(|(_, v)| v).collect();
            }
        }
    }

    let hints = read_rung_hints(&mod_dir, &obligations);
    rung_hints_state = hints.state;
    smt_rung_winner_obligations = hints.smt_winner_count;
    rung_winner_counts = hints.counts;

    if lowering_exit_code != Some(0) {
        coverage_failures.push("lowering_failed".to_string());
    }
    if lowered_functions == 0 {
        coverage_failures.push("no_lowered_functions".to_string());
    }
    if gen_exit_code != Some(0) {
        coverage_failures.push("vc_generation_failed".to_string());
    }
    if check_exit_code != Some(0) {
        coverage_failures.push("kernel_check_failed".to_string());
    }
    if !check_complete {
        coverage_failures.push("kernel_check_incomplete".to_string());
    }
    if audit_exit_code != Some(0) {
        coverage_failures.push("twin_audit_failed".to_string());
    }
    if total_obligations == 0 {
        coverage_failures.push("empty_obligation_coverage".to_string());
    }
    if failed_obligations > 0 {
        coverage_failures.push("failed_obligations".to_string());
    }
    if audited_verified_functions_count == 0 {
        coverage_failures.push("no_audited_functions".to_string());
    }
    if obligation_bearing_functions != functions_with_obligations {
        coverage_failures.push("incomplete_function_coverage".to_string());
    }
    if audited_verified_obligations_count != total_obligations {
        coverage_failures.push("unaudited_obligations".to_string());
    }
    if refused_functions > 0 || !refusals.is_empty() {
        coverage_failures.push("refused_functions".to_string());
    }
    let coverage_ok = coverage_failures.is_empty();

    build_entry(
        coverage_ok,
        coverage_failures,
        lowering_exit_code,
        gen_exit_code,
        check_exit_code,
        audit_exit_code,
        lowered_functions,
        zero_obligation_consts,
        obligation_bearing_functions,
        refused_functions,
        total_obligations,
        passed_obligations,
        failed_obligations,
        audited_verified_functions_count,
        audited_verified_obligations_count,
        functions_with_obligations,
        audit_passed,
        check_complete,
        rung_hints_state,
        smt_rung_winner_obligations,
        rung_winner_counts,
        verified_functions,
        unverified_functions,
        refusals,
    )
}

pub fn build_report(
    repo_root: &Path,
    results_dir: &Path,
    raw_target_modules: &[String],
    toolchain: &ToolchainInfo,
    frontend_exit: Option<i64>,
    whole_lowering_exit: Option<i64>,
    whole_ir_path: &Path,
) -> Value {
    let target_modules: Vec<String> = raw_target_modules
        .iter()
        .filter(|m| !m.is_empty())
        .map(|m| {
            canonicalize_module_name(m)
                .map(|(canon, _)| canon)
                .unwrap_or_else(|_| m.clone())
        })
        .collect();
    let entries: Vec<Value> = target_modules
        .iter()
        .map(|m| module_entry(repo_root, results_dir, m))
        .collect();

    let reported: Vec<String> = entries
        .iter()
        .filter(|e| e["artifacts_present"].as_bool() == Some(true))
        .filter_map(|e| e["module"].as_str().map(String::from))
        .collect();
    let missing: Vec<String> = target_modules
        .iter()
        .filter(|m| !reported.contains(m))
        .cloned()
        .collect();

    let expected_stems: BTreeSet<String> = target_modules
        .iter()
        .map(|m| module_artifact_stem(m))
        .collect();
    let mut unexpected_set = BTreeSet::new();
    if let Ok(rd) = fs::read_dir(results_dir) {
        for dir_ent in rd.flatten() {
            if let Some(name) = dir_ent.file_name().to_str() {
                if let Some(stem) = name.strip_suffix(".meta.json") {
                    if !expected_stems.contains(stem) {
                        let reported_mod = fs::read_to_string(dir_ent.path())
                            .ok()
                            .and_then(|s| serde_json::from_str::<Value>(&s).ok())
                            .and_then(|v| v.get("module").and_then(Value::as_str).map(String::from))
                            .unwrap_or_else(|| stem.to_string());
                        unexpected_set.insert(reported_mod);
                    }
                }
            }
        }
    }
    let unexpected: Vec<String> = unexpected_set.into_iter().collect();

    let mut seen = BTreeSet::new();
    let mut dup_set = BTreeSet::new();
    for m in &target_modules {
        if !seen.insert(m.as_str()) {
            dup_set.insert(m.clone());
        }
    }
    let duplicates: Vec<String> = dup_set.into_iter().collect();
    let roster_complete = missing.is_empty() && unexpected.is_empty() && duplicates.is_empty();

    let mut whole_lowered = 0usize;
    let mut whole_refused = 0usize;
    if whole_ir_path.is_file() {
        if let Ok(ir_src) = read_text_lossy(whole_ir_path) {
            whole_lowered = ir_src.matches("(function (id ").count();
            whole_refused = ir_src.matches("(refused (id ").count();
        }
    }

    let coverage_modules: Vec<String> = entries
        .iter()
        .filter(|e| e["coverage_ok"].as_bool() == Some(true))
        .filter_map(|e| e["module"].as_str().map(String::from))
        .collect();
    let failed_modules: Vec<String> = entries
        .iter()
        .filter(|e| e["coverage_ok"].as_bool() != Some(true))
        .filter_map(|e| e["module"].as_str().map(String::from))
        .collect();
    let measured_modules: Vec<String> = entries
        .iter()
        .filter(|e| {
            e["coverage_ok"].as_bool() == Some(true)
                && e["rung_hints_state"].as_str() == Some("readable")
        })
        .filter_map(|e| e["module"].as_str().map(String::from))
        .collect();
    let unmeasured_modules: Vec<String> = entries
        .iter()
        .filter(|e| {
            e["coverage_ok"].as_bool() == Some(true)
                && e["rung_hints_state"].as_str() != Some("readable")
        })
        .filter_map(|e| e["module"].as_str().map(String::from))
        .collect();

    let mut smt_winners = 0usize;
    let mut rung_counts: BTreeMap<String, usize> = BTreeMap::new();
    for e in &entries {
        if e["coverage_ok"].as_bool() == Some(true) {
            smt_winners += e["smt_rung_winner_obligations"].as_u64().unwrap_or(0) as usize;
            if let Some(obj) = e["rung_winner_counts"].as_object() {
                for (k, v) in obj {
                    *rung_counts.entry(k.clone()).or_insert(0) += v.as_u64().unwrap_or(0) as usize;
                }
            }
        }
    }

    let (provenance_status, z3_used): (&str, Value) = if smt_winners > 0 {
        ("measured_smt_discharge", Value::Bool(true))
    } else if roster_complete
        && !coverage_modules.is_empty()
        && coverage_modules.len() == entries.len()
        && unmeasured_modules.is_empty()
        && !measured_modules.is_empty()
    {
        ("measured_no_smt_discharge", Value::Null)
    } else {
        ("unknown", Value::Null)
    };

    let sum_u64 = |key: &str| -> u64 {
        entries
            .iter()
            .map(|e| e[key].as_u64().unwrap_or(0))
            .sum()
    };

    let total_obligations = sum_u64("total_obligations");
    let passed_obligations = sum_u64("passed_obligations");
    let failed_obligations = sum_u64("failed_obligations");
    let audited_functions = sum_u64("audited_verified_functions_count");
    let audited_obligations = sum_u64("audited_verified_obligations_count");
    let all_audit_passed = entries.iter().all(|e| e["audit_passed"].as_bool() == Some(true));

    let frontend_ok = frontend_exit == Some(0);
    let whole_ok = whole_lowering_exit == Some(0) && whole_lowered > 0 && whole_refused == 0;
    let all_modules_ok = !entries.is_empty() && failed_modules.is_empty();
    let all_target_verified = toolchain.ready
        && frontend_ok
        && whole_ok
        && roster_complete
        && all_modules_ok
        && total_obligations > 0
        && failed_obligations == 0
        && audited_obligations == total_obligations
        && all_audit_passed;

    let status = if !toolchain.ready {
        "blocked_toolchain_unbuilt"
    } else if !frontend_ok {
        "frontend_failed"
    } else if !roster_complete {
        "module_roster_mismatch"
    } else if !whole_ok {
        "whole_crate_lowering_failed"
    } else if !all_modules_ok {
        "module_coverage_failed"
    } else if all_target_verified {
        "fully_verified_lean4_kernel_checked"
    } else if audited_functions > 0 && all_audit_passed {
        "partial_verified_lean4_kernel_checked"
    } else {
        "check_or_audit_failed"
    };

    let budgets_val = match &toolchain.budgets {
        Some(b) => json!({
            "rung_budget": b.rung_budget,
            "saturate_budget": b.saturate_budget,
            "smt_budget": b.smt_budget,
            "smt_timeout_secs": b.smt_timeout_secs,
        }),
        None => json!({}),
    };

    let mut tc_obj = Map::new();
    tc_obj.insert("discovered_layout".to_string(), json!(toolchain.layout));
    tc_obj.insert("toolchain_ready".to_string(), json!(toolchain.ready));
    tc_obj.insert(
        "expected_vermilion_rev".to_string(),
        json!(toolchain.expected_rev),
    );
    tc_obj.insert(
        "observed_vermilion_rev".to_string(),
        match &toolchain.observed_rev {
            Some(s) if !s.is_empty() => json!(s),
            _ => Value::Null,
        },
    );
    tc_obj.insert(
        "revision_verified".to_string(),
        json!(toolchain.revision_verified),
    );
    tc_obj.insert(
        "allow_unpinned_vermilion".to_string(),
        json!(toolchain.allow_unpinned),
    );
    tc_obj.insert("budgets".to_string(), budgets_val);
    if !toolchain.ready {
        tc_obj.insert(
            "note".to_string(),
            json!(
                "Build `nix build .#vermilion` in brittonr/vermilion or pass \
                 --vermilion-root <dir> to run live VIR -> S-expr -> Lean 4 + #vrml_audit discharge."
            ),
        );
    }

    json!({
        "schema": SCHEMA_V3,
        "status": status,
        "all_target_modules_fully_verified": all_target_verified,
        "module_roster": {
            "expected": target_modules,
            "reported": reported,
            "missing": missing,
            "unexpected": unexpected,
            "duplicates": duplicates,
            "complete": roster_complete,
        },
        "audit_passed": audited_functions > 0 && all_audit_passed,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "z3_used_for_lean_verified_obligations": z3_used,
        "lean_verified_obligation_solver_provenance": {
            "status": provenance_status,
            "allowed_statuses": PROVENANCE_KNOWN_STATUSES,
            "measurement": "vermilion.vrml_check.rung_hints",
            "measurement_path": ".vermilion/rung-hints.json",
            "smt_rung_winner_obligations": smt_winners,
            "rung_winner_counts": rung_counts,
            "modules_measured": measured_modules,
            "modules_unmeasured": unmeasured_modules,
            "limitations": "vrml_check records only the rung that discharged each verified obligation. A non-winning smt attempt is not observed, so this report never claims that Z3/cvc5 was unused; `smt (trust := false)` proofs are kernel-rechecked and no solver-trust claim is made.",
        },
        "vermilion_toolchain": Value::Object(tc_obj),
        "whole_crate_lowering": {
            "frontend_exit_code": frontend_exit,
            "lowering_exit_code": whole_lowering_exit,
            "lowered_functions": whole_lowered,
            "refused_functions": whole_refused,
        },
        "target_summary": {
            "target_modules": entries.len(),
            "modules_coverage_ok": coverage_modules.len(),
            "modules_coverage_failed": failed_modules.len(),
            "lowered_functions": sum_u64("lowered_functions"),
            "zero_obligation_consts": sum_u64("zero_obligation_consts"),
            "obligation_bearing_functions": sum_u64("obligation_bearing_functions"),
            "refused_functions": sum_u64("refused_functions"),
            "functions_with_obligations": sum_u64("functions_with_obligations"),
            "total_obligations": total_obligations,
            "passed_obligations": passed_obligations,
            "failed_obligations": failed_obligations,
            "audited_verified_functions_count": audited_functions,
            "audited_verified_obligations_count": audited_obligations,
        },
        "modules": entries,
    })
}

// ---------------------------------------------------------------------------
// Vermilion Read-Only Discovery & 5-Stage Pipeline Runner
// ---------------------------------------------------------------------------

struct DiscoveredVermilion {
    installed_home: PathBuf,
    git_root: Option<PathBuf>,
    layout: String,
}

fn is_valid_vermilion_home(candidate: &Path) -> bool {
    let bin = candidate.join("bin");
    bin.is_dir()
        && is_executable_file(&bin.join("rust_verify"))
        && is_executable_file(&bin.join("vermilion_direct"))
        && is_executable_file(&bin.join("vrml_gen"))
        && is_executable_file(&bin.join("vrml_check"))
        && is_executable_file(&bin.join("vrml_sync"))
}

fn git_toplevel_if_repo(dir: &Path) -> Option<PathBuf> {
    let ok = Command::new("git")
        .args(["-C"])
        .arg(dir)
        .args(["rev-parse", "--is-inside-work-tree"])
        .output()
        .ok()
        .is_some_and(|o| o.status.success());
    if !ok {
        return None;
    }
    let out = Command::new("git")
        .args(["-C"])
        .arg(dir)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (!s.is_empty()).then(|| PathBuf::from(s))
}

fn try_vermilion_root(root: &Path, label: &str) -> Option<DiscoveredVermilion> {
    if !root.is_dir() {
        return None;
    }
    let candidates = [
        root.to_path_buf(),
        root.join("share").join("vermilion"),
        root.join("result").join("share").join("vermilion"),
    ];
    for cand in candidates {
        if is_valid_vermilion_home(&cand) {
            let resolved = fs::canonicalize(&cand).unwrap_or(cand);
            return Some(DiscoveredVermilion {
                installed_home: resolved,
                git_root: git_toplevel_if_repo(root),
                layout: label.to_string(),
            });
        }
    }
    None
}

fn discover_vermilion(
    repo_root: &Path,
    vermilion_root_arg: Option<&Path>,
) -> Option<DiscoveredVermilion> {
    if let Some(root) = vermilion_root_arg {
        if let Some(found) = try_vermilion_root(root, "explicit-root") {
            return Some(found);
        }
    }
    for rel in [
        "../vermilion",
        "../brittonr/vermilion",
        "../../brittonr/vermilion",
        "../../../brittonr/vermilion",
    ] {
        let cand = repo_root.join(rel);
        if let Some(found) = try_vermilion_root(&cand, "sibling-result") {
            return Some(found);
        }
    }

    // Scan `/nix/store/*-vermilion*/share/vermilion` sorted newest mtime first
    let nix_store = Path::new("/nix/store");
    let Ok(rd) = fs::read_dir(nix_store) else {
        return None;
    };
    let mut store_candidates: Vec<(SystemTime, PathBuf)> = Vec::new();
    for ent in rd.flatten() {
        let name = ent.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str.contains("-vermilion-") || name_str.ends_with("-vermilion") {
            let share = ent.path().join("share").join("vermilion");
            if is_executable_file(&share.join("bin").join("vermilion_direct")) {
                let mtime = fs::metadata(&share)
                    .and_then(|m| m.modified())
                    .unwrap_or(SystemTime::UNIX_EPOCH);
                store_candidates.push((mtime, share));
            }
        }
    }
    store_candidates.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, cand) in &store_candidates {
        if let Ok(out) = Command::new(cand.join("bin").join("vermilion_direct")).output() {
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            if combined.contains("--module") && is_valid_vermilion_home(cand) {
                let resolved = fs::canonicalize(cand).unwrap_or_else(|_| cand.clone());
                return Some(DiscoveredVermilion {
                    installed_home: resolved,
                    git_root: None,
                    layout: "nix-store".to_string(),
                });
            }
        }
    }
    if let Some((_, first)) = store_candidates.first() {
        if is_valid_vermilion_home(first) {
            let resolved = fs::canonicalize(first).unwrap_or_else(|_| first.clone());
            return Some(DiscoveredVermilion {
                installed_home: resolved,
                git_root: None,
                layout: "nix-store".to_string(),
            });
        }
    }
    None
}

#[derive(Debug, Clone)]
pub struct RunVermilionOptions {
    pub repo_root: PathBuf,
    pub vermilion_root: Option<PathBuf>,
    pub allow_unpinned_vermilion: bool,
    pub strict_solver_provenance: bool,
    pub modules: Vec<String>,
    pub budgets: VermilionBudgets,
    pub extra_env: BTreeMap<String, String>,
}

fn exit_code_i64(status: std::process::ExitStatus) -> i64 {
    status.code().map_or(1, i64::from)
}

pub fn run_vermilion_probe(opts: &RunVermilionOptions) -> Result<Value, String> {
    let mut resolved_modules: Vec<(String, ModuleCrateOwner)> =
        Vec::with_capacity(opts.modules.len());
    let mut has_elf_core = false;
    let mut has_pcc_core = false;
    for raw_module in &opts.modules {
        let (canonical, owner, _rel) = resolve_module_source(&opts.repo_root, raw_module)?;
        match owner {
            ModuleCrateOwner::ElfCore => has_elf_core = true,
            ModuleCrateOwner::PccCore => has_pcc_core = true,
        }
        resolved_modules.push((canonical, owner));
    }
    let mut required_crates: Vec<ModuleCrateOwner> = Vec::new();
    if has_elf_core {
        required_crates.push(ModuleCrateOwner::ElfCore);
    }
    if has_pcc_core || required_crates.is_empty() {
        required_crates.push(ModuleCrateOwner::PccCore);
    }

    let discovered = discover_vermilion(&opts.repo_root, opts.vermilion_root.as_deref());
    let mut observed_rev: Option<String> = None;
    let mut revision_verified = false;
    let toolchain_ready = discovered.is_some();
    let discovered_layout = discovered
        .as_ref()
        .map_or_else(|| "none".to_string(), |d| d.layout.clone());

    if let Some(ref disc) = discovered {
        if let Some(ref git_root) = disc.git_root {
            if let Ok(out) = Command::new("git")
                .args(["-C"])
                .arg(git_root)
                .args(["rev-parse", "HEAD"])
                .output()
            {
                if out.status.success() {
                    let rev = String::from_utf8_lossy(&out.stdout).trim().to_string();
                    if !rev.is_empty() {
                        observed_rev = Some(rev);
                    }
                }
            }
        }
        if observed_rev.as_deref() == Some(EXPECTED_VERMILION_REV) {
            revision_verified = true;
        } else if !opts.allow_unpinned_vermilion {
            let obs_display = observed_rev
                .as_deref()
                .map(String::from)
                .unwrap_or_else(|| format!("<unverifiable: non-git path / {discovered_layout}>"));
            return Err(format!(
                "ERROR [E_VERMILION_REVISION_MISMATCH]: brittonr/vermilion provenance check failed.\n  \
                 expected rev : {EXPECTED_VERMILION_REV}\n  \
                 observed rev : {obs_display}\n  \
                 Pass a brittonr/vermilion git checkout at {EXPECTED_VERMILION_REV} via --vermilion-root <dir>, or pass --allow-unpinned-vermilion for dev only."
            ));
        }
    }

    let tmp_guard = util::TempDirGuard::new("noble-vermilion-work")?;
    let tmp_work = tmp_guard.path();
    let whole_ir_path = tmp_work.join("whole.ir.sexp");
    let results_dir = tmp_work.join("results");
    fs::create_dir_all(&results_dir)
        .map_err(|e| format!("failed to create {}: {e}", results_dir.display()))?;

    let mut frontend_exit: Option<i64> = None;
    let mut whole_lowering_exit: Option<i64> = None;

    if let Some(ref disc) = discovered {
        let bin_dir = disc.installed_home.join("bin");
        let existing_path = env::var("PATH").unwrap_or_default();
        let child_path = format!("{}:{existing_path}", bin_dir.display());

        let mut vir_by_owner: Vec<(ModuleCrateOwner, PathBuf)> = Vec::new();
        let mut combined_whole_ir = String::new();
        let mut all_frontends_ok = true;
        let mut all_whole_ok = true;

        for owner in &required_crates {
            let target_crate_root = opts.repo_root.join(owner.lib_rs_rel());
            let vir_path = tmp_work.join(owner.vir_filename());
            let owner_tag = match owner {
                ModuleCrateOwner::ElfCore => "elf-core",
                ModuleCrateOwner::PccCore => "pcc-core",
            };

            let mut fe_cmd = Command::new(bin_dir.join("rust_verify"));
            fe_cmd
                .arg(&target_crate_root)
                .args(["--crate-type=lib", "--no-verify", "--cfg", "verus_keep_ghost"])
                .env("PATH", &child_path)
                .env("VERMILION_HOME", &disc.installed_home)
                .env("VERUS_VIR_EXPORT", &vir_path);
            for (k, v) in &opts.extra_env {
                fe_cmd.env(k, v);
            }
            let fe_out = fe_cmd
                .output()
                .map_err(|e| format!("failed to spawn rust_verify ({owner_tag}): {e}"))?;
            let _ = fs::write(
                tmp_work.join(format!("frontend-{owner_tag}.log")),
                [&fe_out.stdout[..], &fe_out.stderr[..]].concat(),
            );
            let fe_code = exit_code_i64(fe_out.status);
            let vir_nonempty = fs::metadata(&vir_path).map_or(false, |m| m.len() > 0);
            if fe_code != 0 || !vir_nonempty {
                all_frontends_ok = false;
                if frontend_exit.is_none() || frontend_exit == Some(0) {
                    frontend_exit = Some(if fe_code != 0 { fe_code } else { 1 });
                }
                continue;
            }
            if frontend_exit.is_none() {
                frontend_exit = Some(0);
            }
            vir_by_owner.push((*owner, vir_path.clone()));

            let crate_whole_ir = tmp_work.join(format!("whole-{owner_tag}.ir.sexp"));
            let mut wl_cmd = Command::new(bin_dir.join("vermilion_direct"));
            wl_cmd
                .arg(&vir_path)
                .arg("--out")
                .arg(&crate_whole_ir)
                .env("PATH", &child_path)
                .env("VERMILION_HOME", &disc.installed_home);
            for (k, v) in &opts.extra_env {
                wl_cmd.env(k, v);
            }
            let wl_out = wl_cmd
                .output()
                .map_err(|e| format!("failed to spawn vermilion_direct (whole {owner_tag}): {e}"))?;
            let _ = fs::write(
                tmp_work.join(format!("whole-lowering-{owner_tag}.log")),
                [&wl_out.stdout[..], &wl_out.stderr[..]].concat(),
            );
            let wl_code = exit_code_i64(wl_out.status);
            if wl_code != 0 {
                all_whole_ok = false;
                if whole_lowering_exit.is_none() || whole_lowering_exit == Some(0) {
                    whole_lowering_exit = Some(wl_code);
                }
            } else if whole_lowering_exit.is_none() {
                whole_lowering_exit = Some(0);
            }
            if let Ok(ir_chunk) = read_text_lossy(&crate_whole_ir) {
                combined_whole_ir.push_str(&ir_chunk);
                if !combined_whole_ir.ends_with('\n') {
                    combined_whole_ir.push('\n');
                }
            }
        }

        if !combined_whole_ir.is_empty() {
            fs::write(&whole_ir_path, &combined_whole_ir)
                .map_err(|e| format!("write {} failed: {e}", whole_ir_path.display()))?;
        }

        if all_frontends_ok && !vir_by_owner.is_empty() {
            let _ = all_whole_ok;
            for (module, owner) in &resolved_modules {
                let Some((_, vir_path)) = vir_by_owner.iter().find(|(o, _)| o == owner) else {
                    continue;
                };
                let stem = module_artifact_stem(module);
                let mod_dir = tmp_work.join(format!("mod_{stem}"));
                fs::create_dir_all(mod_dir.join("gen"))
                    .map_err(|e| format!("mkdir gen failed: {e}"))?;
                fs::create_dir_all(mod_dir.join("work").join("generated"))
                    .map_err(|e| format!("mkdir work/generated failed: {e}"))?;

                let mod_ir = mod_dir.join(format!("{stem}.ir.sexp"));
                let mod_chk_json = mod_dir.join("check.json");
                let mod_chk_human = mod_dir.join("check.human");

                let mut ml_cmd = Command::new(bin_dir.join("vermilion_direct"));
                ml_cmd
                    .arg(vir_path)
                    .args(["--module", module, "--out"])
                    .arg(&mod_ir)
                    .env("PATH", &child_path)
                    .env("VERMILION_HOME", &disc.installed_home);
                for (k, v) in &opts.extra_env {
                    ml_cmd.env(k, v);
                }
                let ml_out = ml_cmd
                    .output()
                    .map_err(|e| format!("failed to spawn vermilion_direct ({module}): {e}"))?;
                let _ = fs::write(
                    mod_dir.join("lowering.log"),
                    [&ml_out.stdout[..], &ml_out.stderr[..]].concat(),
                );
                let mod_lower_exit = exit_code_i64(ml_out.status);

                let mut mod_gen_exit: Option<i64> = None;
                let mut mod_chk_exit: Option<i64> = None;
                let mut mod_audit_exit: Option<i64> = None;

                let ir_nonempty = fs::metadata(&mod_ir).map_or(false, |m| m.len() > 0);
                if mod_lower_exit == 0 && ir_nonempty {
                    let mut gen_cmd = Command::new(bin_dir.join("vrml_gen"));
                    gen_cmd
                        .current_dir(&mod_dir)
                        .args(["--generated-root", "work/generated"])
                        .arg(&mod_ir)
                        .env("PATH", &child_path)
                        .env("VERMILION_HOME", &disc.installed_home);
                    for (k, v) in &opts.extra_env {
                        gen_cmd.env(k, v);
                    }
                    let gen_out = gen_cmd
                        .output()
                        .map_err(|e| format!("failed to spawn vrml_gen ({module}): {e}"))?;
                    let _ = fs::write(
                        mod_dir.join("gen.log"),
                        [&gen_out.stdout[..], &gen_out.stderr[..]].concat(),
                    );
                    mod_gen_exit = Some(exit_code_i64(gen_out.status));
                }

                let mut manifest_rel = format!("work/generated/{stem}.json");
                let work_manifest = mod_dir.join(&manifest_rel);
                let gen_manifest = mod_dir.join("gen").join(format!("{stem}.json"));
                if work_manifest.is_file() {
                    fs::copy(&work_manifest, &gen_manifest)
                        .map_err(|e| format!("copy manifest failed: {e}"))?;
                } else if gen_manifest.is_file() {
                    manifest_rel = format!("gen/{stem}.json");
                }
                let manifest_path = mod_dir.join(&manifest_rel);

                if mod_gen_exit == Some(0) && manifest_path.is_file() {
                    let mut chk_cmd = Command::new(bin_dir.join("vrml_check"));
                    chk_cmd
                        .current_dir(&mod_dir)
                        .arg(&manifest_rel)
                        .args([
                            "--rung-budget",
                            &opts.budgets.rung_budget.to_string(),
                            "--saturate-budget",
                            &opts.budgets.saturate_budget.to_string(),
                            "--smt-budget",
                            &opts.budgets.smt_budget.to_string(),
                            "--smt-timeout",
                            &opts.budgets.smt_timeout_secs.to_string(),
                        ])
                        .env("PATH", &child_path)
                        .env("VERMILION_HOME", &disc.installed_home);
                    for (k, v) in &opts.extra_env {
                        chk_cmd.env(k, v);
                    }
                    let chk_out = chk_cmd
                        .output()
                        .map_err(|e| format!("failed to spawn vrml_check ({module}): {e}"))?;
                    fs::write(&mod_chk_json, &chk_out.stdout)
                        .map_err(|e| format!("write check.json failed: {e}"))?;
                    let _ = fs::write(&mod_chk_human, &chk_out.stderr);
                    mod_chk_exit = Some(exit_code_i64(chk_out.status));

                    let audited_fns =
                        collect_audited_functions_for_twin_check(&manifest_path, &mod_chk_json);
                    if !audited_fns.is_empty() {
                        let mut sync_cmd = Command::new(bin_dir.join("vrml_sync"));
                        sync_cmd
                            .current_dir(&mod_dir)
                            .arg(&manifest_rel)
                            .arg("--failures")
                            .arg(&mod_chk_json)
                            .env("PATH", &child_path)
                            .env("VERMILION_HOME", &disc.installed_home);
                        for (k, v) in &opts.extra_env {
                            sync_cmd.env(k, v);
                        }
                        let sync_out = sync_cmd
                            .output()
                            .map_err(|e| format!("failed to spawn vrml_sync ({module}): {e}"))?;
                        let _ = fs::write(
                            mod_dir.join("sync.log"),
                            [&sync_out.stdout[..], &sync_out.stderr[..]].concat(),
                        );
                        if !sync_out.status.success() {
                            mod_audit_exit = Some(exit_code_i64(sync_out.status));
                        } else {
                            let mut audit_cmd = Command::new(bin_dir.join("vrml_check"));
                            audit_cmd
                                .current_dir(&mod_dir)
                                .arg(&manifest_rel)
                                .arg("--twin-check")
                                .env("PATH", &child_path)
                                .env("VERMILION_HOME", &disc.installed_home);
                            for fn_name in &audited_fns {
                                audit_cmd.args(["--only", fn_name]);
                            }
                            for (k, v) in &opts.extra_env {
                                audit_cmd.env(k, v);
                            }
                            let audit_out = audit_cmd.output().map_err(|e| {
                                format!("failed to spawn vrml_check --twin-check ({module}): {e}")
                            })?;
                            let _ = fs::write(
                                mod_dir.join("audit.log"),
                                [&audit_out.stdout[..], &audit_out.stderr[..]].concat(),
                            );
                            mod_audit_exit = Some(exit_code_i64(audit_out.status));
                        }
                    }
                }

                let meta_json = json!({
                    "module": module,
                    "mod_dir": mod_dir.to_string_lossy(),
                    "lowering_exit": mod_lower_exit.to_string(),
                    "gen_exit": mod_gen_exit.map_or_else(String::new, |c| c.to_string()),
                    "check_exit": mod_chk_exit.map_or_else(String::new, |c| c.to_string()),
                    "audit_exit": mod_audit_exit.map_or_else(String::new, |c| c.to_string()),
                });
                let meta_path = results_dir.join(format!("{stem}.meta.json"));
                fs::write(
                    &meta_path,
                    serde_json::to_string_pretty(&meta_json)
                        .map_err(|e| format!("serialize meta failed: {e}"))?,
                )
                .map_err(|e| format!("write {} failed: {e}", meta_path.display()))?;
            }
        }
    }

    let toolchain = ToolchainInfo {
        ready: toolchain_ready,
        layout: discovered_layout,
        expected_rev: EXPECTED_VERMILION_REV.to_string(),
        observed_rev,
        revision_verified,
        allow_unpinned: opts.allow_unpinned_vermilion,
        budgets: Some(opts.budgets.clone()),
    };

    let canonical_target_modules: Vec<String> =
        resolved_modules.into_iter().map(|(m, _)| m).collect();

    Ok(build_report(
        &opts.repo_root,
        &results_dir,
        &canonical_target_modules,
        &toolchain,
        frontend_exit,
        whole_lowering_exit,
        &whole_ir_path,
    ))
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask verify-vermilion-core [options]

Options:
  --vermilion-root <dir> | --vermilion-home <dir>
                                 Path to Vermilion checkout or installed home
  --allow-unpinned-vermilion     Allow non-pinned Vermilion revision (dev only)
  --modules <m1,m2,...>          Comma-separated target module list (default: all 48 userland Verus TCB modules)
  --all-modules                  Verify all 49 core modules (including pvh_pt_audit)
  --rung-budget <N>              Ladder rung budget (default: $VRML_RUNG_BUDGET or 5000)
  --saturate-budget <N>          Saturate budget (default: $VRML_SATURATE_BUDGET or 160000)
  --smt-budget <N>               SMT budget (default: $VRML_SMT_BUDGET or 2000)
  --smt-timeout <SECS>           SMT timeout seconds (default: $VRML_SMT_TIMEOUT or 2)
  --strict-solver-provenance     Fail closed unless all modules verified with `measured_no_smt_discharge`
  --repo-root <dir>              Repository root (default: auto-detected)
  -h, --help                     Show this help message
"
}

fn parse_env_u64(var: &str, default: u64) -> Result<u64, String> {
    match env::var(var) {
        Ok(val) if !val.trim().is_empty() => val
            .trim()
            .parse::<u64>()
            .map_err(|e| format!("invalid integer in {var}=`{val}`: {e}")),
        _ => Ok(default),
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut vermilion_root: Option<PathBuf> = env::var("VERMILION_ROOT")
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| env::var("VERMILION_HOME").ok().filter(|s| !s.is_empty()))
        .map(PathBuf::from);
    let mut allow_unpinned_vermilion = false;
    let mut strict_solver_provenance = false;
    let mut modules_csv = DEFAULT_MODULES_CSV.to_string();
    let mut budgets = VermilionBudgets {
        rung_budget: parse_env_u64("VRML_RUNG_BUDGET", 5000)?,
        saturate_budget: parse_env_u64("VRML_SATURATE_BUDGET", 160_000)?,
        smt_budget: parse_env_u64("VRML_SMT_BUDGET", 2000)?,
        smt_timeout_secs: parse_env_u64("VRML_SMT_TIMEOUT", 2)?,
    };
    let mut repo_root_arg: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            "--vermilion-home" | "--vermilion-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| format!("ERROR: {} requires a path argument", args[i]))?;
                vermilion_root = Some(PathBuf::from(val));
                i += 2;
            }
            "--allow-unpinned-vermilion" => {
                allow_unpinned_vermilion = true;
                i += 1;
            }
            "--strict-solver-provenance" => {
                strict_solver_provenance = true;
                i += 1;
            }
            "--modules" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --modules requires a comma-separated list".to_string())?;
                modules_csv = val.clone();
                i += 2;
            }
            "--all-modules" => {
                modules_csv = ALL_CORE_MODULES_CSV.to_string();
                i += 1;
            }
            "--rung-budget" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --rung-budget requires an integer".to_string())?;
                budgets.rung_budget = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --rung-budget `{val}`: {e}"))?;
                i += 2;
            }
            "--saturate-budget" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --saturate-budget requires an integer".to_string())?;
                budgets.saturate_budget = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --saturate-budget `{val}`: {e}"))?;
                i += 2;
            }
            "--smt-budget" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --smt-budget requires an integer".to_string())?;
                budgets.smt_budget = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --smt-budget `{val}`: {e}"))?;
                i += 2;
            }
            "--smt-timeout" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --smt-timeout requires an integer".to_string())?;
                budgets.smt_timeout_secs = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --smt-timeout `{val}`: {e}"))?;
                i += 2;
            }
            "--repo-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "ERROR: --repo-root requires a path".to_string())?;
                repo_root_arg = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!("ERROR: unknown argument '{other}'"));
            }
        }
    }

    let repo_root = match repo_root_arg {
        Some(p) => p,
        None => util::repo_root()?,
    };
    let modules: Vec<String> = modules_csv
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();

    let report = run_vermilion_probe(&RunVermilionOptions {
        repo_root,
        vermilion_root,
        allow_unpinned_vermilion,
        strict_solver_provenance,
        modules,
        budgets,
        extra_env: BTreeMap::new(),
    })?;

    let rendered = serde_json::to_string_pretty(&report)
        .map_err(|e| format!("failed to serialize Vermilion report: {e}"))?;
    println!("{rendered}");

    if strict_solver_provenance {
        let verified = report["all_target_modules_fully_verified"].as_bool() == Some(true);
        let prov_status = report["lean_verified_obligation_solver_provenance"]["status"]
            .as_str()
            .unwrap_or("unknown");
        if !verified || prov_status != "measured_no_smt_discharge" {
            return Err(format!(
                "ERROR [E_VERMILION_STRICT_PROVENANCE_FAILED]: all_target_modules_fully_verified={verified}, solver_provenance={prov_status}"
            ));
        }
    }

    Ok(())
}

