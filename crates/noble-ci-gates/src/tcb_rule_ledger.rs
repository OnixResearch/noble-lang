#![forbid(unsafe_code)]
//! Machine-verified TCB Rule Ledger, Bedrock LOC Firewall & Declared `tcb.lock` Gate
//! (`check-tcb-rule-ledger`).
//!
//! Direct Rust port of `scripts/check-tcb-rule-ledger.mjs`.
//! Fail-closed on any missing symbol/test, LOC ratchet regression, `Cargo.lock`/`Cargo.toml` drift,
//! forbidden TCB dependency, pinned toolchain drift, or host-local path leak.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs;
use std::path::{Component, Path, PathBuf};

use serde::Serialize;
use serde_json::Value;

use crate::tcb_footprint::{count_rust_loc, split_lines_exact};

const LEDGER_REL: &str = "docs/tcb-rule-ledger.json";
const LOCK_REL: &str = "docs/tcb.lock";
const CARGO_LOCK_REL: &str = "Cargo.lock";

const VALID_SEVERITIES: [&str; 3] = ["P0_SOUNDNESS", "P1_ISOLATION", "P2_HYGIENE"];

fn host_local_path_patterns() -> [String; 3] {
    [
        format!("{}{}", "/", "home/"),
        format!("{}{}", "/", "Users/"),
        format!("{}{}", "/", "tmp/"),
    ]
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn contains_word_boundary(text: &str, word: &str) -> bool {
    if word.is_empty() {
        return false;
    }
    let bytes = text.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = text[start..].find(word) {
        let abs = start + pos;
        let end = abs + word.len();
        let prev_ok = abs == 0 || !is_ident_char(char::from(bytes[abs - 1]));
        let next_ok = end == bytes.len() || !is_ident_char(char::from(bytes[end]));
        if prev_ok && next_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn strip_lean_attr_prefixes(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim_start();
        if let Some(after_at) = trimmed.strip_prefix("@[") {
            if let Some(close) = after_at.find(']') {
                s = &after_at[close + 1..];
                continue;
            }
        }
        return trimmed;
    }
}

fn strip_optional_qualified_prefix<'a>(s: &'a str, target: &str) -> Option<&'a str> {
    if let Some(rest) = s.strip_prefix(target) {
        let boundary_ok = rest.chars().next().is_none_or(|c| !is_ident_char(c));
        if boundary_ok {
            return Some(rest);
        }
    }
    let dot_idx = s.find('.')?;
    let prefix = &s[..dot_idx];
    if !prefix.is_empty() && prefix.chars().all(is_ident_char) {
        let after_dot = &s[dot_idx + 1..];
        if let Some(rest) = after_dot.strip_prefix(target) {
            let boundary_ok = rest.chars().next().is_none_or(|c| !is_ident_char(c));
            if boundary_ok {
                return Some(rest);
            }
        }
    }
    None
}

fn strip_rust_vis_prefix(mut s: &str) -> &str {
    s = s.trim_start();
    if let Some(after_pub) = s.strip_prefix("pub") {
        let after_ws = after_pub.trim_start();
        if let Some(after_paren) = after_ws.strip_prefix('(') {
            if let Some(close) = after_paren.find(')') {
                let after_vis = &after_paren[close + 1..];
                if after_vis.starts_with(char::is_whitespace) {
                    return after_vis.trim_start();
                }
            }
        } else if after_pub.starts_with(char::is_whitespace) {
            return after_pub.trim_start();
        }
    }
    s
}

/// Check whether `symbol` is declared in `content` (exact parity with `check-tcb-rule-ledger.mjs`).
pub fn symbol_exists_in_file(rel_path: &str, content: &str, symbol: &str) -> bool {
    if rel_path.ends_with(".rs") {
        let keywords = [
            "fn", "struct", "enum", "const", "type", "trait", "mod", "static",
        ];
        let match_rust_kw = |s: &str| -> bool {
            for kw in keywords {
                if let Some(after_kw) = s.strip_prefix(kw) {
                    if after_kw.starts_with(char::is_whitespace) {
                        let name_part = after_kw.trim_start();
                        if let Some(rest) = name_part.strip_prefix(symbol) {
                            if rest.chars().next().is_none_or(|c| !is_ident_char(c)) {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        };
        for line in content.lines() {
            let s = strip_rust_vis_prefix(line);
            if match_rust_kw(s) {
                return true;
            }
            for qual in [
                "const",
                "async",
                "unsafe",
                "proof",
                "exec",
                "spec",
                "open spec",
                "closed spec",
                "broadcast proof",
            ] {
                if let Some(after) = s.strip_prefix(qual) {
                    if after.starts_with(char::is_whitespace) && match_rust_kw(after.trim_start()) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    if rel_path.ends_with(".lean") {
        let keywords = [
            "def",
            "theorem",
            "lemma",
            "structure",
            "inductive",
            "abbrev",
            "axiom",
            "opaque",
        ];
        for line in content.lines() {
            let mut s = strip_lean_attr_prefixes(line);
            for qual in ["private", "protected", "noncomputable"] {
                if let Some(after) = s.strip_prefix(qual) {
                    if after.starts_with(char::is_whitespace) {
                        s = after.trim_start();
                        break;
                    }
                }
            }
            for kw in keywords {
                if let Some(after_kw) = s.strip_prefix(kw) {
                    if after_kw.starts_with(char::is_whitespace) {
                        let name_part = after_kw.trim_start();
                        if strip_optional_qualified_prefix(name_part, symbol).is_some() {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    contains_word_boundary(content, symbol)
}

/// Check whether `test_name` exists in `content` as EITHER a `#[test]` function
/// OR a verified Verus `proof fn` / `#[cfg(verus_keep_ghost)]` witness function
/// (verified via `symbol_exists_in_file` + AST zero-bypass & non-vacuity check).
pub fn test_exists_in_file(rel_path: &str, content: &str, test_name: &str) -> bool {
    if rel_path.ends_with(".rs") {
        if content.contains("#[test]") {
            for line in content.lines() {
                let mut s = line.trim_start();
                if let Some(after_async) = s.strip_prefix("async") {
                    if after_async.starts_with(char::is_whitespace) {
                        s = after_async.trim_start();
                    }
                }
                if let Some(after_fn) = s.strip_prefix("fn") {
                    if after_fn.starts_with(char::is_whitespace) {
                        let name_part = after_fn.trim_start();
                        if let Some(after_name) = name_part.strip_prefix(test_name) {
                            if after_name.trim_start().starts_with('(') {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        if symbol_exists_in_file(rel_path, content, test_name)
            && crate::proof_attachment_gate::is_verified_verus_witness_in_file(
                rel_path, content, test_name,
            )
        {
            return true;
        }
        return false;
    }

    if rel_path.ends_with(".lean") {
        let keywords = ["theorem", "lemma", "def"];
        for line in content.lines() {
            let mut s = strip_lean_attr_prefixes(line);
            for qual in ["private", "protected"] {
                if let Some(after) = s.strip_prefix(qual) {
                    if after.starts_with(char::is_whitespace) {
                        s = after.trim_start();
                        break;
                    }
                }
            }
            for kw in keywords {
                if let Some(after_kw) = s.strip_prefix(kw) {
                    if after_kw.starts_with(char::is_whitespace) {
                        let name_part = after_kw.trim_start();
                        if strip_optional_qualified_prefix(name_part, test_name).is_some() {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    contains_word_boundary(content, test_name)
}

fn parse_cargo_deps_with_dev(toml_text: &str, include_dev: bool) -> Vec<String> {
    let mut in_deps = false;
    let mut deps = Vec::new();
    for raw_line in toml_text.lines() {
        let trimmed = raw_line.trim();
        if trimmed.starts_with('[') {
            in_deps = trimmed == "[dependencies]"
                || trimmed == "[build-dependencies]"
                || (include_dev && trimmed == "[dev-dependencies]")
                || (trimmed.starts_with("[target.")
                    && (trimmed.ends_with(".dependencies]")
                        || trimmed.ends_with(".build-dependencies]")
                        || (include_dev && trimmed.ends_with(".dev-dependencies]"))));
            continue;
        }
        if !in_deps || trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let dep_name = trimmed.split(['=', '.']).next().unwrap_or("").trim();
        if !dep_name.is_empty() {
            deps.push(dep_name.to_string());
        }
    }
    deps
}

#[derive(Clone, Debug)]
struct LockDep {
    name: String,
    version: Option<String>,
}

#[derive(Clone, Debug)]
struct LockPkg {
    name: String,
    version: String,
    checksum: Option<String>,
    dependencies: Vec<LockDep>,
}

fn extract_toml_string_field(block: &str, field: &str) -> Option<String> {
    for line in block.lines() {
        let trimmed = line.trim();
        if let Some(after_field) = trimmed.strip_prefix(field) {
            let after_ws = after_field.trim_start();
            if let Some(after_eq) = after_ws.strip_prefix('=') {
                let val_part = after_eq.trim_start();
                if let Some(after_q) = val_part.strip_prefix('"') {
                    if let Some(end_q) = after_q.find('"') {
                        return Some(after_q[..end_q].to_string());
                    }
                }
            }
        }
    }
    None
}

fn parse_cargo_lock_packages(lock_text: &str) -> Vec<LockPkg> {
    let mut blocks: Vec<String> = Vec::new();
    let mut current: Option<String> = None;
    for line in lock_text.lines() {
        if line.trim() == "[[package]]" {
            if let Some(b) = current.take() {
                blocks.push(b);
            }
            current = Some(String::new());
        } else if let Some(buf) = current.as_mut() {
            buf.push_str(line);
            buf.push('\n');
        }
    }
    if let Some(b) = current {
        blocks.push(b);
    }

    let mut packages = Vec::new();
    for block in blocks {
        let Some(name) = extract_toml_string_field(&block, "name") else {
            continue;
        };
        let Some(version) = extract_toml_string_field(&block, "version") else {
            continue;
        };
        let checksum = extract_toml_string_field(&block, "checksum");
        let mut dependencies = Vec::new();
        let mut in_deps = false;
        let mut deps_buf = String::new();
        for line in block.lines() {
            let trimmed = line.trim();
            if !in_deps {
                if let Some(after_key) = trimmed.strip_prefix("dependencies") {
                    let after_ws = after_key.trim_start();
                    if let Some(after_eq) = after_ws.strip_prefix('=') {
                        let after_eq = after_eq.trim_start();
                        if let Some(after_br) = after_eq.strip_prefix('[') {
                            if let Some(close) = after_br.find(']') {
                                deps_buf.push_str(&after_br[..close]);
                                break;
                            } else {
                                deps_buf.push_str(after_br);
                                deps_buf.push('\n');
                                in_deps = true;
                            }
                        }
                    }
                }
            } else if let Some(close) = trimmed.find(']') {
                deps_buf.push_str(&trimmed[..close]);
                break;
            } else {
                deps_buf.push_str(trimmed);
                deps_buf.push('\n');
            }
        }
        let mut rest = deps_buf.as_str();
        while let Some(open_q) = rest.find('"') {
            let after_open = &rest[open_q + 1..];
            let Some(close_q) = after_open.find('"') else {
                break;
            };
            let entry = &after_open[..close_q];
            let mut parts = entry.split_whitespace();
            if let Some(dep_name) = parts.next() {
                dependencies.push(LockDep {
                    name: dep_name.to_string(),
                    version: parts.next().map(ToOwned::to_owned),
                });
            }
            rest = &after_open[close_q + 1..];
        }

        packages.push(LockPkg {
            name,
            version,
            checksum,
            dependencies,
        });
    }
    packages
}

fn extract_rust_const_string(src: &str, const_name: &str) -> Option<String> {
    let mut offset = 0usize;
    while let Some(pos) = src[offset..].find("pub") {
        let abs = offset + pos;
        offset = abs + 3;
        if abs > 0 && is_ident_char(char::from(src.as_bytes()[abs - 1])) {
            continue;
        }
        let after_pub = &src[abs + 3..];
        if !after_pub.starts_with(char::is_whitespace) {
            continue;
        }
        let Some(after_const) = after_pub.trim_start().strip_prefix("const") else {
            continue;
        };
        if !after_const.starts_with(char::is_whitespace) {
            continue;
        }
        let Some(after_name) = after_const.trim_start().strip_prefix(const_name) else {
            continue;
        };
        if after_name.chars().next().is_some_and(is_ident_char) {
            continue;
        }
        let Some(after_colon) = after_name.trim_start().strip_prefix(':') else {
            continue;
        };
        let trimmed_ty = after_colon.trim_start();
        let Some(after_type) = trimmed_ty
            .strip_prefix("&'static str")
            .or_else(|| trimmed_ty.strip_prefix("&str"))
        else {
            continue;
        };
        let Some(after_eq) = after_type.trim_start().strip_prefix('=') else {
            continue;
        };
        let val_part = after_eq.trim_start();
        let Some(after_open) = val_part.strip_prefix('"') else {
            continue;
        };
        let Some(close_q) = after_open.find('"') else {
            continue;
        };
        let trailing = after_open[close_q + 1..].trim_start();
        if trailing.starts_with(';') {
            return Some(after_open[..close_q].to_string());
        }
    }
    None
}

fn extract_rust_const_int(src: &str, const_name: &str) -> Option<u64> {
    let mut offset = 0usize;
    while let Some(pos) = src[offset..].find("pub") {
        let abs = offset + pos;
        offset = abs + 3;
        if abs > 0 && is_ident_char(char::from(src.as_bytes()[abs - 1])) {
            continue;
        }
        let after_pub = &src[abs + 3..];
        if !after_pub.starts_with(char::is_whitespace) {
            continue;
        }
        let Some(after_const) = after_pub.trim_start().strip_prefix("const") else {
            continue;
        };
        if !after_const.starts_with(char::is_whitespace) {
            continue;
        }
        let Some(after_name) = after_const.trim_start().strip_prefix(const_name) else {
            continue;
        };
        if after_name.chars().next().is_some_and(is_ident_char) {
            continue;
        }
        let Some(after_colon) = after_name.trim_start().strip_prefix(':') else {
            continue;
        };
        let ty_part = after_colon.trim_start();
        let after_ty = if let Some(r) = ty_part.strip_prefix("u32") {
            r
        } else if let Some(r) = ty_part.strip_prefix("u64") {
            r
        } else if let Some(r) = ty_part.strip_prefix("usize") {
            r
        } else {
            continue;
        };
        let Some(after_eq) = after_ty.trim_start().strip_prefix('=') else {
            continue;
        };
        let Some(semi) = after_eq.find(';') else {
            continue;
        };
        let raw = after_eq[..semi].trim().replace('_', "");
        if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
            return u64::from_str_radix(hex, 16).ok();
        }
        return raw.parse::<u64>().ok();
    }
    None
}

fn contains_axiom_pin_pair(src: &str, axiom: &str, pin: &str) -> bool {
    let quoted_axiom = format!("\"{axiom}\"");
    let quoted_pin = format!("\"{pin}\"");
    let mut start = 0usize;
    while let Some(pos) = src[start..].find('(') {
        let after_open = src[start + pos + 1..].trim_start();
        if let Some(after_axiom) = after_open.strip_prefix(&quoted_axiom) {
            if let Some(after_comma) = after_axiom.trim_start().strip_prefix(',') {
                if let Some(after_pin) = after_comma.trim_start().strip_prefix(&quoted_pin) {
                    let tail = after_pin.trim_start();
                    let after_opt_comma = tail.strip_prefix(',').map_or(tail, str::trim_start);
                    if after_opt_comma.starts_with(')') {
                        return true;
                    }
                }
            }
        }
        start += pos + 1;
    }
    false
}

struct RepoReader<'a> {
    repo_root: &'a Path,
    cache: HashMap<String, Option<String>>,
}

impl<'a> RepoReader<'a> {
    fn new(repo_root: &'a Path) -> Self {
        Self {
            repo_root,
            cache: HashMap::new(),
        }
    }

    fn resolve_repo_file(&self, rel_path: &str) -> Option<PathBuf> {
        if rel_path.is_empty() {
            return None;
        }
        let p = Path::new(rel_path);
        if p.is_absolute() {
            return None;
        }
        for comp in p.components() {
            match comp {
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
                Component::Normal(_) | Component::CurDir => {}
            }
        }
        Some(self.repo_root.join(p))
    }

    fn read_repo_file(&mut self, rel_path: &str) -> Option<String> {
        if let Some(cached) = self.cache.get(rel_path) {
            return cached.clone();
        }
        let abs = self.resolve_repo_file(rel_path)?;
        let res = if abs.is_file() {
            fs::read_to_string(&abs).ok()
        } else {
            None
        };
        self.cache.insert(rel_path.to_string(), res.clone());
        res
    }
}

/// Passing summary returned by `verify_tcb_rule_ledger`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TcbRuleLedgerPassSummary {
    pub status: String,
    pub rules_verified: usize,
    pub symbols_verified: usize,
    pub tests_verified: usize,
    pub bedrock_files_checked: usize,
    pub bedrock_total_prod_loc: usize,
    pub lean_minimal_defs_checked: usize,
    pub lean_minimal_defs_total_loc: usize,
    pub tcb_lock_verified: bool,
}

/// Failing summary returned by `verify_tcb_rule_ledger`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TcbRuleLedgerFailSummary {
    pub status: String,
    pub error_count: usize,
    pub errors: Vec<String>,
}

/// Evaluate `docs/tcb-rule-ledger.json` and `docs/tcb.lock` under `repo_root`.
pub fn verify_tcb_rule_ledger(
    repo_root: &Path,
) -> Result<TcbRuleLedgerPassSummary, TcbRuleLedgerFailSummary> {
    let mut errors: Vec<String> = Vec::new();
    let mut reader = RepoReader::new(repo_root);
    let host_patterns = host_local_path_patterns();

    let check_no_host_paths = |rel_path: &str, raw_text: &str, errs: &mut Vec<String>| {
        for pat in &host_patterns {
            if raw_text.contains(pat.as_str()) {
                errs.push(format!(
                    "{rel_path}: contains forbidden host-local path substring \"{pat}\""
                ));
            }
        }
    };

    // 1. Load & check host-local path hygiene
    let ledger_raw = reader.read_repo_file(LEDGER_REL);
    if let Some(ref text) = ledger_raw {
        check_no_host_paths(LEDGER_REL, text, &mut errors);
    } else {
        errors.push(format!("missing required file {LEDGER_REL}"));
    }

    let lock_raw = reader.read_repo_file(LOCK_REL);
    if let Some(ref text) = lock_raw {
        check_no_host_paths(LOCK_REL, text, &mut errors);
    } else {
        errors.push(format!("missing required file {LOCK_REL}"));
    }

    let ledger: Option<Value> = match ledger_raw {
        Some(ref raw) => match serde_json::from_str(raw) {
            Ok(v) => Some(v),
            Err(e) => {
                errors.push(format!("{LEDGER_REL}: invalid JSON: {e}"));
                None
            }
        },
        None => None,
    };

    let tcb_lock: Option<Value> = match lock_raw {
        Some(ref raw) => match serde_json::from_str(raw) {
            Ok(v) => Some(v),
            Err(e) => {
                errors.push(format!("{LOCK_REL}: invalid JSON: {e}"));
                None
            }
        },
        None => None,
    };

    // 2. Verify docs/tcb-rule-ledger.json rules & bedrock LOC firewalls
    let mut rules_verified = 0usize;
    let mut symbols_verified = 0usize;
    let mut tests_verified = 0usize;
    let mut bedrock_files_checked = 0usize;
    let mut bedrock_total_prod_loc = 0usize;
    let mut lean_minimal_defs_checked = 0usize;
    let mut lean_minimal_defs_total_loc = 0usize;

    if let Some(ref ledger_val) = ledger {
        let schema = ledger_val.get("schema");
        if schema.and_then(Value::as_str) != Some("noble-tcb-rule-ledger/v1") {
            errors.push(format!(
                "{LEDGER_REL}: expected schema \"noble-tcb-rule-ledger/v1\", got {}",
                schema
                    .map(Value::to_string)
                    .unwrap_or_else(|| "undefined".to_string())
            ));
        }

        match ledger_val.get("rules").and_then(Value::as_array) {
            Some(rules) if rules.len() == 31 => {
                let mut seen_rule_ids = BTreeSet::new();
                for rule in rules {
                    let Some(rule_id) = rule.get("rule_id").and_then(Value::as_str) else {
                        errors.push(format!("{LEDGER_REL}: rule missing valid string rule_id"));
                        continue;
                    };
                    if rule_id.is_empty() {
                        errors.push(format!("{LEDGER_REL}: rule missing valid string rule_id"));
                        continue;
                    }
                    if !seen_rule_ids.insert(rule_id.to_string()) {
                        errors.push(format!("{LEDGER_REL}: duplicate rule_id \"{rule_id}\""));
                    }
                    match rule.get("title").and_then(Value::as_str) {
                        Some(t) if !t.trim().is_empty() => {}
                        _ => errors.push(format!(
                            "{LEDGER_REL}: rule {rule_id} missing non-empty title"
                        )),
                    }
                    match rule.get("severity").and_then(Value::as_str) {
                        Some(sev) if VALID_SEVERITIES.contains(&sev) => {}
                        other => errors.push(format!(
                            "{LEDGER_REL}: rule {rule_id} has invalid severity \"{}\"",
                            other.unwrap_or("undefined")
                        )),
                    }

                    match rule.get("enforced_in").and_then(Value::as_array) {
                        Some(arr) if !arr.is_empty() => {
                            for entry in arr {
                                let entry_path = entry.get("path").and_then(Value::as_str);
                                let Some(path_str) = entry_path else {
                                    errors.push(format!(
                                        "{LEDGER_REL}: rule {rule_id} enforced_in missing file \"undefined\""
                                    ));
                                    continue;
                                };
                                let Some(text) = reader.read_repo_file(path_str) else {
                                    errors.push(format!(
                                        "{LEDGER_REL}: rule {rule_id} enforced_in missing file \"{path_str}\""
                                    ));
                                    continue;
                                };
                                match entry.get("symbol").and_then(Value::as_str) {
                                    Some(sym) if symbol_exists_in_file(path_str, &text, sym) => {
                                        symbols_verified += 1;
                                    }
                                    other => errors.push(format!(
                                        "{LEDGER_REL}: rule {rule_id} symbol \"{}\" not found in \"{path_str}\"",
                                        other.unwrap_or("undefined")
                                    )),
                                }
                            }
                        }
                        _ => errors.push(format!(
                            "{LEDGER_REL}: rule {rule_id} must declare non-empty enforced_in"
                        )),
                    }

                    for field in ["positive_tests", "negative_exploit_tests"] {
                        match rule.get(field).and_then(Value::as_array) {
                            Some(arr) if !arr.is_empty() => {
                                for entry in arr {
                                    let entry_path = entry.get("path").and_then(Value::as_str);
                                    let Some(path_str) = entry_path else {
                                        errors.push(format!(
                                            "{LEDGER_REL}: rule {rule_id} {field} missing file \"undefined\""
                                        ));
                                        continue;
                                    };
                                    let Some(text) = reader.read_repo_file(path_str) else {
                                        errors.push(format!(
                                            "{LEDGER_REL}: rule {rule_id} {field} missing file \"{path_str}\""
                                        ));
                                        continue;
                                    };
                                    match entry.get("test_name").and_then(Value::as_str) {
                                        Some(tn) if test_exists_in_file(path_str, &text, tn) => {
                                            tests_verified += 1;
                                        }
                                        other => errors.push(format!(
                                            "{LEDGER_REL}: rule {rule_id} {field} test_name \"{}\" not found in \"{path_str}\"",
                                            other.unwrap_or("undefined")
                                        )),
                                    }
                                }
                            }
                            _ => errors.push(format!(
                                "{LEDGER_REL}: rule {rule_id} must declare non-empty {field}"
                            )),
                        }
                    }

                    rules_verified += 1;
                }
            }
            Some(rules) => {
                errors.push(format!(
                    "{LEDGER_REL}: expected exactly 31 rules, got {}",
                    rules.len()
                ));
            }
            None => {
                errors.push(format!(
                    "{LEDGER_REL}: expected exactly 31 rules, got non-array"
                ));
            }
        }

        match ledger_val
            .get("bedrock_loc_firewalls")
            .and_then(Value::as_array)
        {
            Some(fws) if !fws.is_empty() => {
                let mut seen_paths = BTreeSet::new();
                for fw in fws {
                    let path_opt = fw.get("path").and_then(Value::as_str);
                    let max_opt = fw.get("max_prod_loc").and_then(Value::as_u64);
                    let (Some(fw_path), Some(max_prod_loc)) = (path_opt, max_opt) else {
                        errors.push(format!(
                            "{LEDGER_REL}: invalid bedrock_loc_firewalls entry {fw}"
                        ));
                        continue;
                    };
                    if max_prod_loc == 0 {
                        errors.push(format!(
                            "{LEDGER_REL}: invalid bedrock_loc_firewalls entry {fw}"
                        ));
                        continue;
                    }
                    if !seen_paths.insert(fw_path.to_string()) {
                        errors.push(format!(
                            "{LEDGER_REL}: duplicate bedrock_loc_firewalls path \"{fw_path}\""
                        ));
                    }
                    let Some(text) = reader.read_repo_file(fw_path) else {
                        errors.push(format!(
                            "{LEDGER_REL}: bedrock firewall file missing: \"{fw_path}\""
                        ));
                        continue;
                    };
                    let prod = count_rust_loc(&text).prod_loc;
                    bedrock_total_prod_loc += prod;
                    if (prod as u64) > max_prod_loc {
                        errors.push(format!(
                            "{LEDGER_REL}: bedrock LOC firewall breached for {fw_path}: prod_loc={prod} > max_prod_loc={max_prod_loc}"
                        ));
                    } else {
                        bedrock_files_checked += 1;
                    }
                }
            }
            _ => errors.push(format!(
                "{LEDGER_REL}: missing non-empty bedrock_loc_firewalls array"
            )),
        }

        if let Some(lfws) = ledger_val
            .get("lean_minimal_defs_firewalls")
            .and_then(Value::as_array)
        {
            for lfw in lfws {
                let path_opt = lfw.get("path").and_then(Value::as_str);
                let max_opt = lfw.get("max_loc").and_then(Value::as_u64);
                let (Some(lfw_path), Some(max_loc)) = (path_opt, max_opt) else {
                    errors.push(format!(
                        "{LEDGER_REL}: invalid lean_minimal_defs_firewalls entry {lfw}"
                    ));
                    continue;
                };
                if max_loc == 0 {
                    errors.push(format!(
                        "{LEDGER_REL}: invalid lean_minimal_defs_firewalls entry {lfw}"
                    ));
                    continue;
                }
                let Some(text) = reader.read_repo_file(lfw_path) else {
                    errors.push(format!(
                        "{LEDGER_REL}: lean minimal defs firewall file missing: \"{lfw_path}\""
                    ));
                    continue;
                };
                let lines = split_lines_exact(&text);
                let loc = lines.len();
                lean_minimal_defs_total_loc += loc;
                if (loc as u64) > max_loc {
                    errors.push(format!(
                        "{LEDGER_REL}: lean minimal defs LOC firewall breached for {lfw_path}: loc={loc} > max_loc={max_loc}"
                    ));
                } else {
                    lean_minimal_defs_checked += 1;
                }
                if lfw.get("zero_local_imports").and_then(Value::as_bool) == Some(true) {
                    for line in lines {
                        let trimmed = line.trim();
                        if let Some(after) = trimmed.strip_prefix("import") {
                            if after.starts_with(char::is_whitespace) {
                                errors.push(format!(
                                    "{LEDGER_REL}: {lfw_path} declares forbidden import \"{trimmed}\" (zero_local_imports=true)"
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Verify docs/tcb.lock against Cargo.lock, Cargo.toml & pinned constants
    let mut tcb_lock_verified = false;
    let tcb_lock_errors_before = errors.len();

    if let Some(ref lock_val) = tcb_lock {
        let schema = lock_val.get("schema");
        if schema.and_then(Value::as_str) != Some("noble-tcb-lock/v1") {
            errors.push(format!(
                "{LOCK_REL}: expected schema \"noble-tcb-lock/v1\", got {}",
                schema
                    .map(Value::to_string)
                    .unwrap_or_else(|| "undefined".to_string())
            ));
        }

        let mut forbidden_deps = BTreeSet::new();
        if let Some(arr) = lock_val
            .get("forbidden_transitive_deps")
            .and_then(Value::as_array)
        {
            for item in arr {
                if let Some(s) = item.as_str() {
                    forbidden_deps.insert(s.to_string());
                }
            }
        }
        if forbidden_deps.is_empty() {
            errors.push(format!(
                "{LOCK_REL}: forbidden_transitive_deps must be non-empty"
            ));
        }

        let mut workspace_crates = BTreeSet::new();
        match lock_val
            .get("workspace_tcb_crates")
            .and_then(Value::as_array)
        {
            Some(wcs) if !wcs.is_empty() => {
                for wc in wcs {
                    let name = wc.get("name").and_then(Value::as_str).unwrap_or("");
                    if !name.is_empty() {
                        workspace_crates.insert(name.to_string());
                    }
                    let manifest_path = wc
                        .get("manifest_path")
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    match reader.read_repo_file(manifest_path) {
                        None => errors.push(format!(
                            "{LOCK_REL}: missing workspace manifest {manifest_path}"
                        )),
                        Some(manifest_text) => {
                            let all_manifest_deps = parse_cargo_deps_with_dev(&manifest_text, true);
                            for forb in &forbidden_deps {
                                let under = forb.replace('-', "_");
                                if all_manifest_deps.iter().any(|d| d == forb || d == &under) {
                                    errors.push(format!(
                                        "{LOCK_REL}: forbidden dependency \"{forb}\" found in {manifest_path}"
                                    ));
                                }
                            }
                            let actual_deps = parse_cargo_deps_with_dev(&manifest_text, false);
                            let mut expected_deps = BTreeSet::new();
                            for field in ["direct_workspace_deps", "direct_external_deps"] {
                                if let Some(arr) = wc.get(field).and_then(Value::as_array) {
                                    for item in arr {
                                        if let Some(s) = item.as_str() {
                                            expected_deps.insert(s.to_string());
                                        }
                                    }
                                }
                            }
                            for dep in &actual_deps {
                                if !expected_deps.contains(dep) {
                                    errors.push(format!(
                                        "{LOCK_REL}: undeclared dependency \"{dep}\" in {manifest_path}"
                                    ));
                                }
                            }
                            for exp in &expected_deps {
                                if !actual_deps.contains(exp) {
                                    errors.push(format!(
                                        "{LOCK_REL}: declared dependency \"{exp}\" missing from {manifest_path}"
                                    ));
                                }
                            }
                        }
                    }

                    if wc.get("forbid_unsafe_code").and_then(Value::as_bool) != Some(true) {
                        errors.push(format!(
                            "{LOCK_REL}: workspace TCB crate \"{name}\" must enforce forbid_unsafe_code: true"
                        ));
                    }

                    if let Some(root_files) = wc.get("root_files").and_then(Value::as_array) {
                        for rf in root_files {
                            let rf_str = rf.as_str().unwrap_or("");
                            match reader.read_repo_file(rf_str) {
                                None => errors
                                    .push(format!("{LOCK_REL}: missing crate root file {rf_str}")),
                                Some(root_text) => {
                                    if !root_text.contains("#![forbid(unsafe_code)]") {
                                        errors.push(format!(
                                            "{LOCK_REL}: missing #![forbid(unsafe_code)] in {rf_str}"
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => errors.push(format!(
                "{LOCK_REL}: workspace_tcb_crates must be non-empty"
            )),
        }

        match reader.read_repo_file(CARGO_LOCK_REL) {
            None => errors.push(format!("missing {CARGO_LOCK_REL}")),
            Some(cargo_lock_text) => {
                let lock_pkgs = parse_cargo_lock_packages(&cargo_lock_text);
                let mut by_name: BTreeMap<String, Vec<LockPkg>> = BTreeMap::new();
                for pkg in lock_pkgs {
                    by_name.entry(pkg.name.clone()).or_default().push(pkg);
                }

                let mut allowed_external: BTreeMap<String, String> = BTreeMap::new();
                match lock_val
                    .get("allowed_external_crates")
                    .and_then(Value::as_array)
                {
                    Some(exts) if !exts.is_empty() => {
                        for ext in exts {
                            let ext_name = ext.get("name").and_then(Value::as_str).unwrap_or("");
                            let ext_ver = ext.get("version").and_then(Value::as_str).unwrap_or("");
                            let ext_checksum = ext.get("checksum").and_then(Value::as_str);
                            allowed_external.insert(ext_name.to_string(), ext_ver.to_string());

                            let matches = by_name.get(ext_name);
                            let matched =
                                matches.and_then(|list| list.iter().find(|p| p.version == ext_ver));
                            match matched {
                                None => {
                                    let found_vers = matches
                                        .map(|list| {
                                            list.iter()
                                                .map(|p| p.version.as_str())
                                                .collect::<Vec<_>>()
                                                .join(", ")
                                        })
                                        .filter(|s| !s.is_empty())
                                        .unwrap_or_else(|| "none".to_string());
                                    errors.push(format!(
                                        "{LOCK_REL}: external crate \"{ext_name}@{ext_ver}\" drifted from {CARGO_LOCK_REL} (found: {found_vers})"
                                    ));
                                }
                                Some(pkg) => {
                                    if let Some(exp_cs) = ext_checksum {
                                        if pkg.checksum.as_deref() != Some(exp_cs) {
                                            errors.push(format!(
                                                "{LOCK_REL}: external crate \"{ext_name}@{ext_ver}\" checksum drifted from {CARGO_LOCK_REL}"
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => errors.push(format!(
                        "{LOCK_REL}: allowed_external_crates must be non-empty"
                    )),
                }

                let mut queue: VecDeque<(String, Option<String>)> = VecDeque::from([
                    ("noble-pcc".to_string(), None),
                    ("noble-witness-check".to_string(), None),
                ]);
                let mut visited = BTreeSet::new();
                while let Some((cur_name, cur_ver)) = queue.pop_front() {
                    let Some(candidates) = by_name.get(&cur_name) else {
                        errors.push(format!(
                            "{CARGO_LOCK_REL}: package \"{cur_name}\" not found during transitive closure walk"
                        ));
                        continue;
                    };
                    let pkg = if let Some(ref v) = cur_ver {
                        match candidates.iter().find(|p| &p.version == v) {
                            Some(p) => p,
                            None => {
                                errors.push(format!(
                                    "{CARGO_LOCK_REL}: package \"{cur_name}@{v}\" not found during transitive closure walk"
                                ));
                                continue;
                            }
                        }
                    } else if candidates.len() == 1 {
                        &candidates[0]
                    } else if let Some(expected_ver) = allowed_external.get(&cur_name) {
                        match candidates.iter().find(|p| &p.version == expected_ver) {
                            Some(p) => p,
                            None => {
                                errors.push(format!(
                                    "{CARGO_LOCK_REL}: package \"{cur_name}@{expected_ver}\" not found among multiple candidates"
                                ));
                                continue;
                            }
                        }
                    } else {
                        errors.push(format!(
                            "{CARGO_LOCK_REL}: ambiguous multiple versions for \"{cur_name}\" without explicit version"
                        ));
                        continue;
                    };

                    let visit_key = format!("{}@{}", pkg.name, pkg.version);
                    if !visited.insert(visit_key.clone()) {
                        continue;
                    }
                    for dep in &pkg.dependencies {
                        if forbidden_deps.contains(&dep.name) {
                            errors.push(format!(
                                "{LOCK_REL}: forbidden transitive dependency \"{}\" reachable from \"{visit_key}\" in {CARGO_LOCK_REL}",
                                dep.name
                            ));
                            continue;
                        }
                        if workspace_crates.contains(&dep.name) {
                            queue.push_back((dep.name.clone(), dep.version.clone()));
                            continue;
                        }
                        let Some(decl_ver) = allowed_external.get(&dep.name) else {
                            errors.push(format!(
                                "{LOCK_REL}: undeclared transitive external crate \"{}\" reachable from \"{visit_key}\" in {CARGO_LOCK_REL}",
                                dep.name
                            ));
                            continue;
                        };
                        if let Some(ref dv) = dep.version {
                            if dv != decl_ver {
                                errors.push(format!(
                                    "{LOCK_REL}: transitive dep \"{}\" version \"{dv}\" disagrees with declared \"{decl_ver}\"",
                                    dep.name
                                ));
                            }
                        }
                        queue.push_back((
                            dep.name.clone(),
                            dep.version.clone().or_else(|| Some(decl_ver.clone())),
                        ));
                    }
                }
            }
        }

        // Verify pinned toolchain constants directly against single-source `pins/verifier-toolchain.json`
        // AND confirm `crates/noble-pcc/src/pcc_elf/{toolchain,verifier_pins}.rs` injects pins via build.rs `cargo:rustc-env`.
        let tc = lock_val.get("pinned_toolchain");
        let pcc_elf_src = reader.read_repo_file("crates/noble-pcc/src/pcc_elf/toolchain.rs");
        let verifier_pins_src =
            reader.read_repo_file("crates/noble-pcc/src/pcc_elf/verifier_pins.rs");
        let pins_json_src = reader.read_repo_file("pins/verifier-toolchain.json");
        let custody_src = reader.read_repo_file("crates/noble-pcc/src/release/custody.rs");
        let optb_src = reader.read_repo_file("crates/noble-pcc/src/release/option_b_sandbox.rs");
        let lms_src = reader.read_repo_file("crates/noble-verify-core/src/pqc_lms.rs");
        let pcc_lms_reexport_src = reader.read_repo_file("crates/noble-pcc/src/pqc_lms.rs");

        match (
            tc,
            pcc_elf_src,
            pins_json_src,
            custody_src,
            optb_src,
            lms_src,
        ) {
            (
                Some(tc_val),
                Some(pcc_elf_text),
                Some(pins_json_text),
                Some(custody_text),
                Some(optb_text),
                Some(lms_text),
            ) => {
                let has_env_pins = pcc_elf_text.contains("pub use super::verifier_pins::*;")
                    && verifier_pins_src
                        .as_deref()
                        .is_some_and(|s| s.contains("env!(\"NOBLE_PIN_DEFAULT_LEAN_BIN\")"));
                if !has_env_pins {
                    errors.push(format!(
                        "{LOCK_REL}: crates/noble-pcc/src/pcc_elf/toolchain.rs must re-export build.rs env-injected verifier_pins.rs"
                    ));
                }
                match serde_json::from_str::<Value>(&pins_json_text) {
                    Ok(pins_val) => {
                        let pin_checks: [(&str, Option<&str>); 8] = [
                            (
                                "PINNED_LEAN_435_STORE_PREFIX",
                                pins_val.get("nix_store_prefix").and_then(Value::as_str),
                            ),
                            (
                                "PINNED_LEAN_435_BINARY_SHA256",
                                pins_val
                                    .pointer("/binaries/lean/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_LIBLEANSHARED_435_SHA256",
                                pins_val
                                    .pointer("/binaries/libleanshared/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_LIBINIT_SHARED_435_SHA256",
                                pins_val
                                    .pointer("/binaries/libInit_shared/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_LEANEXPORT_435_SHA256",
                                pins_val
                                    .pointer("/binaries/leanexport/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_NANODA_435_SHA256",
                                pins_val
                                    .pointer("/binaries/nanoda_bin/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_CON_RON_435_SHA256",
                                pins_val
                                    .pointer("/binaries/con_ron/sha256")
                                    .and_then(Value::as_str),
                            ),
                            (
                                "PINNED_LEANCHECKER_PARANOID_435_SHA256",
                                pins_val
                                    .pointer("/binaries/leanchecker_paranoid/sha256")
                                    .and_then(Value::as_str),
                            ),
                        ];
                        for (c_name, actual) in pin_checks {
                            let expected = tc_val.get(c_name).and_then(Value::as_str);
                            if actual.is_none() || actual != expected {
                                errors.push(format!(
                                    "{LOCK_REL}: pinned_toolchain.{c_name} drifted from pins/verifier-toolchain.json"
                                ));
                            }
                        }
                    }
                    Err(err) => {
                        errors.push(format!(
                            "{LOCK_REL}: failed to parse pins/verifier-toolchain.json: {err}"
                        ));
                    }
                }

                let actual_stack =
                    extract_rust_const_int(&custody_text, "RELEASE_NANODA_STACK_BYTES");
                let expected_stack = tc_val
                    .get("STRICT_NANODA_STACK_BYTES")
                    .and_then(Value::as_u64);
                if actual_stack != Some(8_388_608) || expected_stack != actual_stack {
                    errors.push(format!(
                        "{LOCK_REL}: STRICT_NANODA_STACK_BYTES drifted from RELEASE_NANODA_STACK_BYTES ({actual_stack:?})"
                    ));
                }

                let actual_trust_model =
                    extract_rust_const_string(&custody_text, "RELEASE_TRUST_MODEL");
                let expected_trust_model =
                    tc_val.get("RELEASE_TRUST_MODEL").and_then(Value::as_str);
                if actual_trust_model.is_none()
                    || actual_trust_model.as_deref() != expected_trust_model
                {
                    errors.push(format!(
                        "{LOCK_REL}: RELEASE_TRUST_MODEL drifted from crates/noble-pcc/src/release/custody.rs"
                    ));
                }

                let actual_lms_label = extract_rust_const_string(&lms_text, "LMS_ALGORITHM_LABEL");
                let expected_lms_label = tc_val.get("LMS_ALGORITHM_LABEL").and_then(Value::as_str);
                if actual_lms_label.is_none() || actual_lms_label.as_deref() != expected_lms_label {
                    errors.push(format!(
                        "{LOCK_REL}: LMS_ALGORITHM_LABEL drifted from crates/noble-verify-core/src/pqc_lms.rs"
                    ));
                }

                for int_const in [
                    "LMS_SHAKE_M32_H5",
                    "LMOTS_SHAKE_N32_W8",
                    "LMS_PUBKEY_BYTES",
                    "LMS_SIGNATURE_BYTES",
                ] {
                    let actual_int = extract_rust_const_int(&lms_text, int_const);
                    let expected_int = tc_val.get(int_const).and_then(Value::as_u64);
                    if actual_int.is_none() || expected_int != actual_int {
                        errors.push(format!(
                            "{LOCK_REL}: pinned_toolchain.{int_const} drifted from crates/noble-verify-core/src/pqc_lms.rs ({actual_int:?})"
                        ));
                    }
                }
                if !pcc_lms_reexport_src
                    .as_deref()
                    .is_some_and(|s| s.contains("noble_verify_core::pqc_lms"))
                {
                    errors.push(format!(
                        "{LOCK_REL}: crates/noble-pcc/src/pqc_lms.rs must delegate canonical SP 800-208 LMS constants to noble_verify_core::pqc_lms"
                    ));
                }

                match tc_val.get("permitted_axioms").and_then(Value::as_array) {
                    Some(axioms) if axioms.len() == 3 => {
                        let expected_order = ["propext", "Classical.choice", "Quot.sound"];
                        for (idx, expected_name) in expected_order.iter().enumerate() {
                            let entry = &axioms[idx];
                            let got_name = entry.get("axiom").and_then(Value::as_str);
                            if got_name != Some(*expected_name) {
                                errors.push(format!(
                                    "{LOCK_REL}: permitted_axioms[{idx}] expected \"{expected_name}\", got {got_name:?}"
                                ));
                                continue;
                            }
                            let pin = entry
                                .get("merkle_pin_blake3")
                                .and_then(Value::as_str)
                                .unwrap_or("");
                            if !contains_axiom_pin_pair(&optb_text, expected_name, pin) {
                                errors.push(format!(
                                    "{LOCK_REL}: permitted axiom pin (\"{expected_name}\", \"{pin}\") not found in crates/noble-pcc/src/release/option_b_sandbox.rs"
                                ));
                            }
                        }
                    }
                    _ => errors.push(format!(
                        "{LOCK_REL}: pinned_toolchain.permitted_axioms must list exactly 3 axioms"
                    )),
                }
            }
            _ => errors.push(format!(
                "{LOCK_REL}: missing pinned_toolchain section or TCB Rust source files"
            )),
        }

        tcb_lock_verified = errors.len() == tcb_lock_errors_before;
    }

    let rules_failed_u32 = u32::try_from(errors.len()).unwrap_or(u32::MAX);
    if noble_verified_cores::ci_gates_core::check_tcb_footprint_and_ledger_ratchet(
        bedrock_total_prod_loc as u64,
        u64::MAX,
        rules_failed_u32,
        tcb_lock_verified,
    )
    .is_err()
    {
        return Err(TcbRuleLedgerFailSummary {
            status: "failed".to_string(),
            error_count: errors.len(),
            errors,
        });
    }

    Ok(TcbRuleLedgerPassSummary {
        status: "passed".to_string(),
        rules_verified,
        symbols_verified,
        tests_verified,
        bedrock_files_checked,
        bedrock_total_prod_loc,
        lean_minimal_defs_checked,
        lean_minimal_defs_total_loc,
        tcb_lock_verified,
    })
}

/// Execute `noble-ci-gates check-tcb-rule-ledger`.
pub fn run_tcb_rule_ledger_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut effective_root = repo_root.to_path_buf();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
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

    match verify_tcb_rule_ledger(&effective_root) {
        Ok(summary) => {
            let line = serde_json::to_string(&summary)
                .map_err(|e| format!("failed serializing pass summary: {e}"))?;
            println!("{line}");
            Ok(())
        }
        Err(fail_summary) => {
            let pretty = serde_json::to_string_pretty(&fail_summary)
                .unwrap_or_else(|_| "{\"status\":\"failed\"}".to_string());
            eprintln!("{pretty}");
            Err(format!(
                "TCB rule ledger failed with {} error(s)",
                fail_summary.error_count
            ))
        }
    }
}
