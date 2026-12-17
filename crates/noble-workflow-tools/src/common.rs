#![forbid(unsafe_code)]
//! Shared utilities for `noble-workflow-tools`:
//! - Strict CLI flag parsing
//! - BLAKE3 hashing & domain-separated hashing
//! - Comment-aware Lean 4 `List (List UInt8)` / `List (List Nat)` / `List UInt8` byte extractor
//! - Lean static stack bound extractor
//! - Minimal W^X-clean, 0-DT_NEEDED, PT_DYNAMIC-mapped-equal ELF64 `ET_DYN` shared object builder
//! - Deterministic NIST SP 800-208 `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) test signer (outside TCB)
//! - Boundary package envelope v2 builder (`noble-lms-boundary-package-envelope/v2`)

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_verify_core::pqc_lms::{
    encode_hex, shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_PUBKEY_BYTES,
    LMS_SHAKE_M32_H5, LMS_SIGNATURE_BYTES, LMS_TREE_HEIGHT,
};
use serde_json::{json, Value};

pub const AUTHENTICATED_BYTES_TIER: &str = "AUTHENTICATED_BYTES";
pub const BOUNDARY_ENVELOPE_SCHEMA_V2: &str = "noble-lms-boundary-package-envelope/v2";
pub const BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

#[derive(Clone, Debug, Default)]
pub struct ParsedArgs {
    pub positionals: Vec<String>,
    pub flags: BTreeMap<String, Option<String>>,
}

impl ParsedArgs {
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let mut parsed = Self::default();
        let mut i = 0usize;
        while i < args.len() {
            let tok = &args[i];
            if let Some(rest) = tok.strip_prefix("--") {
                if rest.is_empty() {
                    return Err("empty `--` flag not supported".to_string());
                }
                if let Some((k, v)) = rest.split_once('=') {
                    parsed.flags.insert(k.to_string(), Some(v.to_string()));
                    i += 1;
                } else if i + 1 < args.len() && !args[i + 1].starts_with("--") {
                    parsed
                        .flags
                        .insert(rest.to_string(), Some(args[i + 1].clone()));
                    i += 2;
                } else {
                    parsed.flags.insert(rest.to_string(), None);
                    i += 1;
                }
            } else {
                parsed.positionals.push(tok.clone());
                i += 1;
            }
        }
        Ok(parsed)
    }

    pub fn get(&self, key: &str) -> Option<&str> {
        self.flags.get(key).and_then(|v| v.as_deref())
    }

    pub fn has_flag(&self, key: &str) -> bool {
        self.flags.contains_key(key)
    }

    pub fn get_usize(&self, key: &str) -> Result<Option<usize>, String> {
        match self.get(key) {
            Some(raw) => raw
                .parse::<usize>()
                .map(Some)
                .map_err(|_| format!("invalid integer for --{key}: '{raw}'")),
            None => Ok(None),
        }
    }

    pub fn get_u64(&self, key: &str) -> Result<Option<u64>, String> {
        match self.get(key) {
            Some(raw) => raw
                .parse::<u64>()
                .map(Some)
                .map_err(|_| format!("invalid u64 for --{key}: '{raw}'")),
            None => Ok(None),
        }
    }
}

pub fn blake3_hex(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

pub fn blake3_domain_hex(domain: &str, payload: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload.as_bytes());
    hasher.finalize().to_hex().to_string()
}

pub fn repo_root_default() -> PathBuf {
    if let Ok(root) = env::var("NOBLE_REPO_ROOT") {
        let p = PathBuf::from(root);
        if p.exists() {
            return p;
        }
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

pub fn resolve_repo_path(repo_root: &Path, rel: &str) -> PathBuf {
    let p = Path::new(rel);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        repo_root.join(p)
    }
}

pub fn to_repo_relative_or_basename(repo_root: &Path, abs_path: &Path) -> String {
    if let Ok(rel) = abs_path.strip_prefix(repo_root) {
        let s = rel.to_string_lossy().replace('\\', "/");
        if !s.is_empty() {
            return s;
        }
    }
    abs_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| abs_path.to_string_lossy().into_owned())
}

pub fn current_git_commit(repo_root: &Path) -> String {
    let out = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(repo_root)
        .output();
    match out {
        Ok(res) if res.status.success() => String::from_utf8_lossy(&res.stdout).trim().to_string(),
        _ => "unknown".to_string(),
    }
}

pub fn resolve_binary(env_key: &str, name: &str, repo_root: &Path, fallbacks: &[&str]) -> Option<PathBuf> {
    if let Ok(v) = env::var(env_key) {
        let p = PathBuf::from(v);
        if p.exists() {
            return Some(p);
        }
    }
    if let Ok(target_dir) = env::var("CARGO_TARGET_DIR") {
        for profile in ["release", "debug"] {
            let p = PathBuf::from(&target_dir).join(profile).join(name);
            if p.exists() {
                return Some(p);
            }
        }
    }
    for profile in ["release", "debug"] {
        let p = repo_root.join("target").join(profile).join(name);
        if p.exists() {
            return Some(p);
        }
    }
    if let Ok(home) = env::var("HOME") {
        for profile in ["release", "debug"] {
            let p = PathBuf::from(&home).join(".cargo-target").join(profile).join(name);
            if p.exists() {
                return Some(p);
            }
        }
    }
    for fb in fallbacks {
        let p = PathBuf::from(fb);
        if p.exists() {
            return Some(p);
        }
    }
    if let Some(found) = find_on_path(name) {
        return Some(found);
    }
    None
}

/// Pure-Rust `PATH` executable lookup (zero subprocesses, pure-sandbox safe).
pub fn find_on_path(bin_name: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let cand = dir.join(bin_name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Read a pinned binary or shared-library field from `pins/fpga-toolchain.json` without
/// hardcoding any host store paths in Rust source.
///
/// Checks `flake_equiv_profile` first (synthesizing `path` from `nix_store_prefix` + `rel_path`
/// when `field == "path"`), then falls back to `binaries`.
pub fn read_fpga_pin_field(repo_root: &Path, tool_key: &str, field: &str) -> Option<String> {
    let pin_path = repo_root.join("pins/fpga-toolchain.json");
    let raw = fs::read_to_string(pin_path).ok()?;
    let val: Value = serde_json::from_str(&raw).ok()?;
    if field == "path" {
        for section in ["flake_equiv_profile", "binaries"] {
            if let Some(p) = val
                .pointer(&format!("/{section}/{tool_key}/path"))
                .and_then(Value::as_str)
            {
                if Path::new(p).exists() {
                    return Some(p.to_string());
                }
            }
            if let (Some(prefix), Some(rel)) = (
                val.pointer(&format!("/{section}/{tool_key}/nix_store_prefix"))
                    .and_then(Value::as_str),
                val.pointer(&format!("/{section}/{tool_key}/rel_path"))
                    .and_then(Value::as_str),
            ) {
                let joined = format!("{}{}", prefix.trim_end_matches('/'), format!("/{}", rel.trim_start_matches('/')));
                if Path::new(&joined).exists() {
                    return Some(joined);
                }
            }
        }
        // Fallback: return declared path even if not materialized on this host.
        return val
            .pointer(&format!("/flake_equiv_profile/{tool_key}/nix_store_prefix"))
            .and_then(Value::as_str)
            .zip(
                val.pointer(&format!("/flake_equiv_profile/{tool_key}/rel_path"))
                    .and_then(Value::as_str),
            )
            .map(|(prefix, rel)| {
                format!(
                    "{}/{}",
                    prefix.trim_end_matches('/'),
                    rel.trim_start_matches('/')
                )
            })
            .or_else(|| {
                val.pointer(&format!("/binaries/{tool_key}/path"))
                    .and_then(Value::as_str)
                    .map(str::to_string)
            });
    }
    val.pointer(&format!("/flake_equiv_profile/{tool_key}/{field}"))
        .or_else(|| val.pointer(&format!("/binaries/{tool_key}/{field}")))
        .and_then(Value::as_str)
        .map(str::to_string)
}

/// Collect all pinned BLAKE3 digests for `tool_key` across `flake_equiv_profile` and `binaries`.
fn read_fpga_pin_blake3_candidates(repo_root: &Path, tool_key: &str) -> Vec<String> {
    let pin_path = repo_root.join("pins/fpga-toolchain.json");
    let Ok(raw) = fs::read_to_string(pin_path) else {
        return Vec::new();
    };
    let Ok(val) = serde_json::from_str::<Value>(&raw) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for section in ["flake_equiv_profile", "binaries"] {
        if let Some(b3) = val
            .pointer(&format!("/{section}/{tool_key}/blake3"))
            .and_then(Value::as_str)
        {
            if !out.iter().any(|s| s == b3) {
                out.push(b3.to_string());
            }
        }
    }
    out
}

/// Resolve an FPGA tool or library cleanly for pure-sandbox + live execution:
///   1. Explicit env override (`env_key`)
///   2. Executable lookup on `PATH` (`bin_name`, if non-empty)
///   3. Materialized path from `pins/fpga-toolchain.json` (if present on disk)
pub fn resolve_fpga_tool_opt(
    env_key: &str,
    pin_key: &str,
    bin_name: &str,
    repo_root: &Path,
) -> Option<PathBuf> {
    if let Ok(v) = env::var(env_key) {
        if !v.trim().is_empty() {
            let p = PathBuf::from(v.trim());
            if p.exists() {
                return Some(p);
            }
        }
    }
    if !bin_name.is_empty() {
        if let Some(p) = find_on_path(bin_name) {
            return Some(p);
        }
    }
    if !pin_key.is_empty() {
        if let Some(pin_p) = read_fpga_pin_field(repo_root, pin_key, "path") {
            let p = PathBuf::from(pin_p);
            if p.exists() {
                return Some(p);
            }
        }
    }
    None
}

/// Resolve an FPGA tool/library to a string command path, falling back to `bin_name`
/// (pure-sandbox friendly; zero hardcoded store paths).
pub fn resolve_fpga_tool(
    env_key: &str,
    pin_key: &str,
    bin_name: &str,
    repo_root: &Path,
) -> String {
    if let Some(p) = resolve_fpga_tool_opt(env_key, pin_key, bin_name, repo_root) {
        return p.to_string_lossy().into_owned();
    }
    bin_name.to_string()
}

/// Check resolved FPGA tool BLAKE3 against `pins/fpga-toolchain.json` (`flake_equiv_profile` or `binaries`).
pub fn check_fpga_tool_provenance(
    repo_root: &Path,
    pin_key: &str,
    resolved_path: &str,
) -> Value {
    let candidates = read_fpga_pin_blake3_candidates(repo_root, pin_key);
    let expected = candidates.first().cloned();
    let version = read_fpga_pin_field(repo_root, pin_key, "version").unwrap_or_default();
    let p = Path::new(resolved_path);
    let actual = fs::read(p).ok().map(|b| blake3_hex(&b));
    let pin_match = match &actual {
        Some(a) => candidates.iter().any(|e| e == a),
        None => false,
    };
    json!({
        "tool": pin_key,
        "version_pinned": version,
        "expected_blake3": expected,
        "actual_blake3": actual,
        "pin_blake3_match": pin_match,
    })
}

/// Content-addressed BLAKE3 digest of `pins/fpga-toolchain.json`.
pub fn fpga_toolchain_pins_blake3(repo_root: &Path) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-ecp5-tool-pins/v2\0");
    if let Ok(bytes) = fs::read(repo_root.join("pins/fpga-toolchain.json")) {
        h.update(&bytes);
    }
    h.finalize().to_hex().to_string()
}

/// Resolve the Lean 4 binary cleanly via env -> PATH -> `pins/verifier-toolchain.json` -> `"lean"`.
pub fn resolve_lean_bin(repo_root: &Path) -> PathBuf {
    if let Ok(v) = env::var("NOBLE_LEAN_BIN") {
        let p = PathBuf::from(v.trim());
        if p.exists() {
            return p;
        }
    }
    if let Some(p) = find_on_path("lean") {
        return p;
    }
    if let Ok(raw) = fs::read_to_string(repo_root.join("pins/verifier-toolchain.json")) {
        if let Ok(val) = serde_json::from_str::<Value>(&raw) {
            if let Some(p) = val.get("default_lean_bin").and_then(Value::as_str) {
                let pb = PathBuf::from(p);
                if pb.exists() {
                    return pb;
                }
            }
        }
    }
    PathBuf::from("lean")
}

/// Strip nested Lean block comments (`/- ... -/`) and line comments (`-- ...`)
/// while respecting double-quoted strings. Returns an error on unterminated block comments.
pub fn strip_lean_comments(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < bytes.len() {
        let ch = bytes[i];
        let next = bytes.get(i + 1).copied();
        if block_depth > 0 {
            if ch == b'/' && next == Some(b'-') {
                block_depth += 1;
                i += 2;
            } else if ch == b'-' && next == Some(b'/') {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_string {
            let s = &src[i..];
            let mut chars = s.chars();
            let c = chars.next().ok_or_else(|| "UTF-8 decode error".to_string())?;
            out.push(c);
            i += c.len_utf8();
            if c == '\\' && i < bytes.len() {
                let c2 = src[i..].chars().next().ok_or_else(|| "UTF-8 decode error".to_string())?;
                out.push(c2);
                i += c2.len_utf8();
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        if ch == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        if ch == b'/' && next == Some(b'-') {
            block_depth = 1;
            i += 2;
            continue;
        }
        if ch == b'-' && next == Some(b'-') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let c = src[i..].chars().next().ok_or_else(|| "UTF-8 decode error".to_string())?;
        out.push(c);
        i += c.len_utf8();
    }

    if block_depth != 0 {
        return Err("Unterminated Lean block comment in source".to_string());
    }
    Ok(out)
}

/// Strip Lean comments while preserving exact newline layout (useful for line-numbered diagnostics).
pub fn strip_lean_comments_preserve_lines(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if block_depth > 0 {
            if ch == '/' && next == Some('-') {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if ch == '-' && next == Some('/') {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else {
                out.push(if ch == '\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if in_string {
            if ch == '\\' && i + 1 < chars.len() {
                out.push(' ');
                out.push(if chars[i + 1] == '\n' { '\n' } else { ' ' });
                i += 2;
            } else if ch == '"' {
                in_string = false;
                out.push(' ');
                i += 1;
            } else {
                out.push(if ch == '\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if ch == '/' && next == Some('-') {
            block_depth = 1;
            out.push_str("  ");
            i += 2;
            continue;
        }
        if ch == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if ch == '"' {
            in_string = true;
            out.push(' ');
            i += 1;
            continue;
        }
        out.push(ch);
        i += 1;
    }
    out
}

fn parse_u8_hex_strict(tok: &str) -> Result<u8, String> {
    let hex = tok
        .strip_prefix("0x")
        .or_else(|| tok.strip_prefix("0X"))
        .ok_or_else(|| format!("Malformed UInt8 hex literal '{tok}'"))?;
    if hex.is_empty() || hex.len() > 2 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("Malformed UInt8 hex literal '{tok}'"));
    }
    u8::from_str_radix(hex, 16).map_err(|_| format!("Out-of-range UInt8 literal '{tok}'"))
}

fn parse_u8_hex_or_dec(tok: &str) -> Result<u8, String> {
    if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
        if hex.is_empty() || hex.len() > 2 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("Invalid byte literal '{tok}'"));
        }
        u8::from_str_radix(hex, 16).map_err(|_| format!("Byte literal out of range: '{tok}'"))
    } else if !tok.is_empty() && tok.bytes().all(|b| b.is_ascii_digit()) {
        tok.parse::<u8>()
            .map_err(|_| format!("Byte literal out of range: '{tok}'"))
    } else {
        Err(format!("Invalid byte literal '{tok}'"))
    }
}

fn find_balanced(s: &str, open: char, close: char) -> Result<usize, String> {
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        if ch == open {
            depth += 1;
        } else if ch == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Ok(idx);
            }
        }
    }
    Err(format!("Unclosed '{open}' delimiter"))
}

fn extract_lean_chunks_clean(
    clean_src: &str,
    def_name: &str,
    source_label: &str,
    allow_decimal: bool,
    visited: &mut BTreeSet<String>,
) -> Result<Vec<u8>, String> {
    if !visited.insert(def_name.to_string()) {
        return Err(format!(
            "Cyclic List (List UInt8) definition '{def_name}' in {source_label}"
        ));
    }

    // Support `def <name> : List (List UInt8) :=`, `List (List Nat)`, and `List UInt8`.
    let flat_marker = format!("def {def_name} : List UInt8 :=");
    if let Some(start) = clean_src.find(&flat_marker) {
        let tail = clean_src[start + flat_marker.len()..].trim_start();
        if !tail.starts_with('[') {
            return Err(format!("Missing '[' after '{flat_marker}' in {source_label}"));
        }
        let end = find_balanced(tail, '[', ']')?;
        let inner = tail[1..end].trim();
        let mut out = Vec::new();
        for raw_tok in inner.split(',') {
            let tok = raw_tok.trim();
            if tok.is_empty() {
                continue;
            }
            out.push(parse_u8_hex_or_dec(tok)?);
        }
        if out.is_empty() {
            return Err(format!("Zero bytes extracted for '{def_name}' in {source_label}"));
        }
        return Ok(out);
    }

    let markers = [
        format!("def {def_name} : List (List UInt8) :="),
        format!("def {def_name} : List (List Nat) :="),
    ];
    let mut found: Option<(&str, usize)> = None;
    for m in &markers {
        if let Some(pos) = clean_src.find(m.as_str()) {
            if clean_src[pos + m.len()..].contains(m.as_str()) {
                return Err(format!("Duplicate definition '{m}' in {source_label}"));
            }
            found = Some((m.as_str(), pos));
            break;
        }
    }
    let (marker, start) = found.ok_or_else(|| {
        format!("Could not find 'def {def_name} : List (List UInt8) :=' in {source_label}")
    })?;
    let is_nat_list = marker.contains("List Nat");
    let rest = clean_src[start + marker.len()..].trim_start();
    let first_ch = rest
        .chars()
        .next()
        .ok_or_else(|| format!("Unexpected EOF after '{marker}' in {source_label}"))?;

    // Support named concatenation: `def foo : List (List UInt8) := sub0 ++ sub1 ++ ...`
    if first_ch.is_ascii_alphabetic() || first_ch == '_' {
        let first_line = rest.lines().next().unwrap_or("").trim();
        let mut combined = Vec::new();
        for part in first_line.split("++").map(str::trim).filter(|s| !s.is_empty()) {
            if !part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                return Err(format!(
                    "Unexpected chunk reference '{part}' in '{def_name}' ({source_label})"
                ));
            }
            let sub = extract_lean_chunks_clean(clean_src, part, source_label, allow_decimal, visited)?;
            combined.extend_from_slice(&sub);
        }
        if combined.is_empty() {
            return Err(format!("Zero bytes extracted for '{def_name}' in {source_label}"));
        }
        return Ok(combined);
    }

    let close_ch = match first_ch {
        '(' => ')',
        '[' => ']',
        other => {
            return Err(format!(
                "Expected '(' or '[' for '{def_name}' in {source_label}, got '{other}'"
            ));
        }
    };
    let end_idx = find_balanced(rest, first_ch, close_ch)?;
    let expr = rest[..=end_idx].trim();
    let segments: Vec<&str> = if first_ch == '(' {
        expr[1..expr.len() - 1]
            .split("++")
            .map(str::trim)
            .collect()
    } else {
        vec![expr]
    };

    let mut out_bytes = Vec::new();
    let mut chunk_count = 0usize;
    for seg in segments {
        if !seg.starts_with('[') || !seg.ends_with(']') {
            return Err(format!(
                "Malformed outer list segment in '{def_name}' ({source_label})"
            ));
        }
        let inner = seg[1..seg.len() - 1].trim();
        let inner_bytes = inner.as_bytes();
        let mut pos = 0usize;
        while pos < inner_bytes.len() {
            while pos < inner_bytes.len()
                && (inner_bytes[pos].is_ascii_whitespace() || inner_bytes[pos] == b',')
            {
                pos += 1;
            }
            if pos >= inner_bytes.len() {
                break;
            }
            if inner_bytes[pos] != b'[' {
                return Err(format!(
                    "Expected inner chunk '[' at offset {pos} in '{def_name}' ({source_label})"
                ));
            }
            let close = inner[pos + 1..]
                .find(']')
                .map(|off| pos + 1 + off)
                .ok_or_else(|| {
                    format!(
                        "Unclosed inner chunk '[' at offset {pos} in '{def_name}' ({source_label})"
                    )
                })?;
            let chunk_body = inner[pos + 1..close].trim();
            if chunk_body.contains('[') {
                return Err(format!(
                    "Unexpected nested '[' inside chunk {chunk_count} of '{def_name}'"
                ));
            }
            if !chunk_body.is_empty() {
                for raw_tok in chunk_body.split(',') {
                    let tok = raw_tok.trim();
                    let val = if allow_decimal || is_nat_list {
                        parse_u8_hex_or_dec(tok)?
                    } else {
                        parse_u8_hex_strict(tok)?
                    };
                    out_bytes.push(val);
                }
            }
            chunk_count += 1;
            pos = close + 1;
        }
    }

    if chunk_count == 0 || out_bytes.is_empty() {
        return Err(format!("Zero bytes extracted for '{def_name}' in {source_label}"));
    }
    Ok(out_bytes)
}

pub fn extract_lean_chunks_from_source(
    src: &str,
    def_name: &str,
    source_label: &str,
    allow_decimal: bool,
) -> Result<Vec<u8>, String> {
    let clean = strip_lean_comments(src)?;
    let mut visited = BTreeSet::new();
    extract_lean_chunks_clean(&clean, def_name, source_label, allow_decimal, &mut visited)
}

pub fn extract_lean_chunks_from_file(
    lean_path: &Path,
    def_name: &str,
    allow_decimal: bool,
) -> Result<Vec<u8>, String> {
    let src = fs::read_to_string(lean_path)
        .map_err(|e| format!("Failed to read {}: {e}", lean_path.display()))?;
    extract_lean_chunks_from_source(&src, def_name, &lean_path.display().to_string(), allow_decimal)
}

fn tokenize_lean_ws(s: &str) -> Vec<&str> {
    s.split_whitespace().collect()
}

/// Extract exact Lean-proved static stack bound matching:
/// - `raStaticStackBound <plan> <prog> [] = N := rfl`
/// - `swStaticStackBound <prog> [] = N := rfl`
/// - `def <prog> : Nat := N`
pub fn extract_lean_static_stack_bound(
    clean_src: &str,
    prog_name: &str,
    plan_name: Option<&str>,
    source_label: &str,
) -> Result<u64, String> {
    let tokens = tokenize_lean_ws(clean_src);
    let mut matches: Vec<u64> = Vec::new();
    let expected_label: String;

    if let Some(plan) = plan_name {
        expected_label = format!("raStaticStackBound {plan} {prog_name} [] = N := rfl");
        for w in tokens.windows(7) {
            if w[0] == "raStaticStackBound"
                && w[1] == plan
                && w[2] == prog_name
                && w[3] == "[]"
                && w[4] == "="
                && w[6] == ":="
            {
                if let Ok(n) = w[5].parse::<u64>() {
                    matches.push(n);
                }
            }
        }
    } else {
        let mut sw_matches = Vec::new();
        for w in tokens.windows(6) {
            if w[0] == "swStaticStackBound"
                && w[1] == prog_name
                && w[2] == "[]"
                && w[3] == "="
                && w[5] == ":="
            {
                if let Ok(n) = w[4].parse::<u64>() {
                    sw_matches.push(n);
                }
            }
        }
        if !sw_matches.is_empty() {
            expected_label = format!("swStaticStackBound {prog_name} [] = N := rfl");
            matches = sw_matches;
        } else {
            expected_label = format!("def {prog_name} : Nat := N");
            for w in tokens.windows(6) {
                if w[0] == "def"
                    && w[1] == prog_name
                    && w[2] == ":"
                    && w[3] == "Nat"
                    && w[4] == ":="
                {
                    if let Ok(n) = w[5].parse::<u64>() {
                        matches.push(n);
                    }
                }
            }
        }
    }

    if matches.len() != 1 {
        return Err(format!(
            "Expected exactly 1 '{expected_label}' in {source_label}, found {}",
            matches.len()
        ));
    }
    let bound = matches[0];
    if bound == 0 {
        return Err(format!("Invalid static stack bound 0 for '{prog_name}'"));
    }
    Ok(bound)
}

// ============================================================================
// Minimal W^X-Clean ELF64 ET_DYN Shared Object Builder
// ============================================================================

#[derive(Clone, Debug)]
pub struct ElfKernelInput {
    pub symbol: String,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct ElfSymbolLayout {
    pub symbol: String,
    pub text_offset: usize,
    pub vaddr: u64,
    pub size: usize,
}

#[derive(Clone, Debug)]
pub struct BuiltElf64So {
    pub elf: Vec<u8>,
    pub text_bytes: Vec<u8>,
    pub layout: Vec<ElfSymbolLayout>,
}

fn elf_sysv_hash(name: &str) -> u32 {
    let mut h: u32 = 0;
    for b in name.as_bytes() {
        h = (h << 4).wrapping_add(u32::from(*b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

const fn align_up(val: usize, align: usize) -> usize {
    (val + (align - 1)) & !(align - 1)
}

pub fn build_elf64_shared_object(kernels: &[ElfKernelInput]) -> Result<BuiltElf64So, String> {
    if kernels.is_empty() {
        return Err("build_elf64_shared_object requires at least 1 kernel".to_string());
    }
    let mut seen = BTreeSet::new();
    for k in kernels {
        if k.symbol.is_empty() {
            return Err("Kernel missing valid symbol name".to_string());
        }
        if !seen.insert(k.symbol.clone()) {
            return Err(format!("Duplicate exported symbol '{}'", k.symbol));
        }
        if k.bytes.is_empty() {
            return Err(format!("Kernel '{}' has empty machine bytes", k.symbol));
        }
    }

    const PAGE_SIZE: usize = 0x1000;
    const EHDR_SIZE: usize = 64;
    const PHENT_SIZE: usize = 56;
    const PHNUM: usize = 4;
    const SHENT_SIZE: usize = 64;
    const SHNUM: usize = 3;

    let mut layout = Vec::with_capacity(kernels.len());
    let mut text_bytes = Vec::new();
    for k in kernels {
        let off = text_bytes.len();
        layout.push(ElfSymbolLayout {
            symbol: k.symbol.clone(),
            text_offset: off,
            vaddr: (PAGE_SIZE + off) as u64,
            size: k.bytes.len(),
        });
        text_bytes.extend_from_slice(&k.bytes);
    }

    let mut dynstr = vec![0u8];
    let mut str_offsets = Vec::with_capacity(layout.len());
    for sym in &layout {
        str_offsets.push(dynstr.len() as u32);
        dynstr.extend_from_slice(sym.symbol.as_bytes());
        dynstr.push(0);
    }

    let nsyms = 1 + layout.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (i, sym) in layout.iter().enumerate() {
        let base = (i + 1) * 24;
        dynsym[base..base + 4].copy_from_slice(&str_offsets[i].to_le_bytes());
        dynsym[base + 4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[base + 5] = 0; // STV_DEFAULT
        dynsym[base + 6..base + 8].copy_from_slice(&1u16.to_le_bytes()); // st_shndx = 1 (.text)
        dynsym[base + 8..base + 16].copy_from_slice(&sym.vaddr.to_le_bytes());
        dynsym[base + 16..base + 24].copy_from_slice(&(sym.size as u64).to_le_bytes());
    }

    let nbucket = 17usize;
    let nchain = nsyms;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nchain];
    for (i, sym) in layout.iter().enumerate() {
        let sym_idx = (i + 1) as u32;
        let b = (elf_sysv_hash(&sym.symbol) as usize) % nbucket;
        chains[sym_idx as usize] = buckets[b];
        buckets[b] = sym_idx;
    }
    let mut hash_buf = Vec::with_capacity((2 + nbucket + nchain) * 4);
    hash_buf.extend_from_slice(&(nbucket as u32).to_le_bytes());
    hash_buf.extend_from_slice(&(nchain as u32).to_le_bytes());
    for b in buckets {
        hash_buf.extend_from_slice(&b.to_le_bytes());
    }
    for c in chains {
        hash_buf.extend_from_slice(&c.to_le_bytes());
    }

    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";

    let phdr_off = EHDR_SIZE;
    let hash_off = align_up(phdr_off + PHNUM * PHENT_SIZE, 8);
    let dynsym_off = align_up(hash_off + hash_buf.len(), 8);
    let dynstr_off = align_up(dynsym_off + dynsym.len(), 8);
    let dynamic_off = align_up(dynstr_off + dynstr.len(), 8);

    let dyn_entries: [(u64, u64); 6] = [
        (4, hash_off as u64),            // DT_HASH
        (5, dynstr_off as u64),          // DT_STRTAB
        (6, dynsym_off as u64),          // DT_SYMTAB
        (10, dynstr.len() as u64),       // DT_STRSZ
        (11, 24),                        // DT_SYMENT
        (0, 0),                          // DT_NULL
    ];
    let dynamic_size = dyn_entries.len() * 16;
    let shstrtab_off = align_up(dynamic_off + dynamic_size, 8);
    let shdr_off = align_up(shstrtab_off + shstrtab.len(), 8);
    let ro_size = shdr_off + SHNUM * SHENT_SIZE;
    if ro_size > PAGE_SIZE {
        return Err(format!("RO metadata ({ro_size} B) exceeded 4096 B page"));
    }

    let mut elf = vec![0u8; PAGE_SIZE + text_bytes.len()];
    elf[0..8].copy_from_slice(&[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]);
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[32..40].copy_from_slice(&(phdr_off as u64).to_le_bytes());
    elf[40..48].copy_from_slice(&(shdr_off as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_SIZE as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(PHNUM as u16).to_le_bytes());
    elf[58..60].copy_from_slice(&(SHENT_SIZE as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&(SHNUM as u16).to_le_bytes());
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // .shstrtab index

    let write_phdr = |buf: &mut [u8],
                      idx: usize,
                      p_type: u32,
                      p_flags: u32,
                      p_off: u64,
                      p_vaddr: u64,
                      p_filesz: u64,
                      p_memsz: u64,
                      p_align: u64| {
        let base = phdr_off + idx * PHENT_SIZE;
        buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&p_off.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
        buf[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&p_align.to_le_bytes());
    };

    write_phdr(&mut elf, 0, 1, 0x4, 0, 0, ro_size as u64, ro_size as u64, PAGE_SIZE as u64);
    write_phdr(
        &mut elf,
        1,
        1,
        0x5,
        PAGE_SIZE as u64,
        PAGE_SIZE as u64,
        text_bytes.len() as u64,
        text_bytes.len() as u64,
        PAGE_SIZE as u64,
    );
    write_phdr(
        &mut elf,
        2,
        2,
        0x4,
        dynamic_off as u64,
        dynamic_off as u64,
        dynamic_size as u64,
        dynamic_size as u64,
        8,
    );
    write_phdr(&mut elf, 3, 0x6474_e551, 0x6, 0, 0, 0, 0, 16);

    let write_shdr = |buf: &mut [u8],
                      idx: usize,
                      sh_name: u32,
                      sh_type: u32,
                      sh_flags: u64,
                      sh_addr: u64,
                      sh_off: u64,
                      sh_size: u64,
                      sh_align: u64| {
        let base = shdr_off + idx * SHENT_SIZE;
        buf[base..base + 4].copy_from_slice(&sh_name.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&sh_type.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&sh_flags.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&sh_addr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&sh_off.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&sh_size.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&sh_align.to_le_bytes());
    };

    write_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0);
    write_shdr(
        &mut elf,
        1,
        1,
        1,
        0x6,
        PAGE_SIZE as u64,
        PAGE_SIZE as u64,
        text_bytes.len() as u64,
        16,
    );
    write_shdr(
        &mut elf,
        2,
        7,
        3,
        0,
        0,
        shstrtab_off as u64,
        shstrtab.len() as u64,
        1,
    );

    elf[hash_off..hash_off + hash_buf.len()].copy_from_slice(&hash_buf);
    elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let off = dynamic_off + i * 16;
        elf[off..off + 8].copy_from_slice(&tag.to_le_bytes());
        elf[off + 8..off + 16].copy_from_slice(&val.to_le_bytes());
    }
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    elf[PAGE_SIZE..PAGE_SIZE + text_bytes.len()].copy_from_slice(&text_bytes);

    Ok(BuiltElf64So {
        elf,
        text_bytes,
        layout,
    })
}

// ============================================================================
// NIST SP 800-208 `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) Test/Dev Signer
// (Strictly outside TCB; matches `noble_verify_core::pqc_lms::verify_lms_signature`)
// ============================================================================

#[derive(Clone, Debug)]
pub struct LmsH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
    public_key: [u8; LMS_PUBKEY_BYTES],
    used_leaves: BTreeSet<u32>,
}

fn lmots_chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(tmp);
    shake256_32(&buf)
}

fn lmots_ots_secret(tree_i: &[u8; 16], seed: &[u8; 32], q: u32, i: u16) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&q.to_be_bytes());
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = 0xff;
    buf[23..55].copy_from_slice(seed);
    shake256_32(&buf)
}

fn lmots_q_with_checksum(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for b in q_hash {
        sum = sum.wrapping_add(u16::from(255u8 - *b));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

fn lms_leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 54];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
    buf[20..22].copy_from_slice(&LMS_D_LEAF);
    buf[22..54].copy_from_slice(kc);
    shake256_32(&buf)
}

fn lms_internal_hash(tree_i: &[u8; 16], node_num: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 86];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&node_num.to_be_bytes());
    buf[20..22].copy_from_slice(&LMS_D_INTR);
    buf[22..54].copy_from_slice(left);
    buf[54..86].copy_from_slice(right);
    shake256_32(&buf)
}

impl LmsH5Signer {
    pub fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let max_leaves = LMS_MAX_LEAVES as usize;
        let mut nodes = vec![[0u8; 32]; 2 * max_leaves];
        for q in 0..max_leaves {
            let q_u32 = q as u32;
            let q_be = q_u32.to_be_bytes();
            let mut kc_buf = vec![0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = lmots_ots_secret(&tree_i, &seed, q_u32, i as u16);
                for j in 0u8..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc_buf[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            nodes[max_leaves + q] = lms_leaf_hash(&tree_i, q_u32, &kc);
        }
        for r in (1..max_leaves).rev() {
            nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }

        let mut public_key = [0u8; LMS_PUBKEY_BYTES];
        public_key[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        public_key[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        public_key[8..24].copy_from_slice(&tree_i);
        public_key[24..56].copy_from_slice(&nodes[1]);

        Self {
            tree_i,
            seed,
            nodes,
            public_key,
            used_leaves: BTreeSet::new(),
        }
    }

    pub fn deterministic_factory_signer() -> Self {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = (0x31u8).wrapping_add(i as u8);
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = (0x77u8).wrapping_add((i as u8).wrapping_mul(3));
        }
        Self::from_seed(tree_i, seed)
    }

    pub fn public_key_bytes(&self) -> &[u8; LMS_PUBKEY_BYTES] {
        &self.public_key
    }

    pub fn public_key_hex(&self) -> String {
        encode_hex(&self.public_key)
    }

    pub fn sign(&mut self, q: u32, msg: &[u8]) -> Result<[u8; LMS_SIGNATURE_BYTES], String> {
        if q >= LMS_MAX_LEAVES {
            return Err(format!("E_SHIP_LMS_KEY_EXHAUSTED: leaf {q} >= {LMS_MAX_LEAVES}"));
        }
        if !self.used_leaves.insert(q) {
            return Err(format!("E_SHIP_LMS_KEY_EXHAUSTED: leaf {q} already used"));
        }

        // Deterministic per-leaf C derived from seed + q + msg hash (never zero, pure Rust).
        let mut c_in = Vec::with_capacity(16 + 32 + 4 + 32);
        c_in.extend_from_slice(&self.tree_i);
        c_in.extend_from_slice(&self.seed);
        c_in.extend_from_slice(&q.to_be_bytes());
        c_in.extend_from_slice(blake3::hash(msg).as_bytes());
        let c_rand = shake256_32(&c_in);

        let q_be = q.to_be_bytes();
        let mut q_buf = Vec::with_capacity(54 + msg.len());
        q_buf.extend_from_slice(&self.tree_i);
        q_buf.extend_from_slice(&q_be);
        q_buf.extend_from_slice(&LMS_D_MESG);
        q_buf.extend_from_slice(&c_rand);
        q_buf.extend_from_slice(msg);
        let q_hash = shake256_32(&q_buf);
        let q_bytes = lmots_q_with_checksum(&q_hash);

        let mut sig = [0u8; LMS_SIGNATURE_BYTES];
        sig[0..4].copy_from_slice(&q_be);
        sig[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig[8..40].copy_from_slice(&c_rand);
        let mut cursor = 40usize;
        for (i, &steps) in q_bytes.iter().enumerate() {
            let mut tmp = lmots_ots_secret(&self.tree_i, &self.seed, q, i as u16);
            for j in 0..steps {
                tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig[cursor..cursor + 32].copy_from_slice(&tmp);
            cursor += 32;
        }
        sig[cursor..cursor + 4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        cursor += 4;
        let mut node_num = (LMS_MAX_LEAVES as usize) + (q as usize);
        for _ in 0..LMS_TREE_HEIGHT {
            let sibling = node_num ^ 1;
            sig[cursor..cursor + 32].copy_from_slice(&self.nodes[sibling]);
            cursor += 32;
            node_num >>= 1;
        }
        Ok(sig)
    }
}

fn push_tagged_digest(out: &mut Vec<u8>, hex_opt: Option<&str>) -> Result<(), String> {
    match hex_opt {
        None => {
            out.push(0);
            Ok(())
        }
        Some(hex) => {
            if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!("Expected 64-char hex digest, got '{hex}'"));
            }
            out.push(1);
            for idx in (0..64).step_by(2) {
                let b = u8::from_str_radix(&hex[idx..idx + 2], 16)
                    .map_err(|_| format!("Invalid hex byte in '{hex}'"))?;
                out.push(b);
            }
            Ok(())
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BoundaryEnvelopeV2Input<'a> {
    pub leaf_q: u32,
    pub spec_id: &'a str,
    pub contract_id: &'a str,
    pub abi_id: &'a str,
    pub so_blake3: &'a str,
    pub text_blake3: &'a str,
    pub max_stack_bound_bytes: u64,
}

pub fn build_boundary_package_envelope_v2(
    signer: &mut LmsH5Signer,
    input: BoundaryEnvelopeV2Input<'_>,
) -> Result<Value, String> {
    let BoundaryEnvelopeV2Input {
        leaf_q,
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        text_blake3,
        max_stack_bound_bytes,
    } = input;
    let mut msg = Vec::new();
    msg.extend_from_slice(BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2.as_bytes());
    push_tagged_digest(&mut msg, Some(spec_id))?;
    push_tagged_digest(&mut msg, Some(contract_id))?;
    push_tagged_digest(&mut msg, Some(abi_id))?;
    push_tagged_digest(&mut msg, None)?; // dossier_blake3 absent
    push_tagged_digest(&mut msg, Some(so_blake3))?;
    push_tagged_digest(&mut msg, None)?; // impl_cert_blake3 absent
    push_tagged_digest(&mut msg, None)?; // merkle_v2_blake3 absent
    msg.push(0u8);
    msg.extend_from_slice(&max_stack_bound_bytes.to_le_bytes());
    push_tagged_digest(&mut msg, None)?; // receipt_blake3 absent
    push_tagged_digest(&mut msg, Some(text_blake3))?;
    push_tagged_digest(&mut msg, None)?; // claim_id absent

    let sig = signer.sign(leaf_q, &msg)?;
    Ok(json!({
        "schema": BOUNDARY_ENVELOPE_SCHEMA_V2,
        "signing_domain": BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2,
        "evidence_scope": "authenticated_bytes_no_consumer_certification",
        "semantic_admission": false,
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "dossier_blake3": Value::Null,
        "so_blake3": so_blake3,
        "impl_cert_blake3": Value::Null,
        "merkle_v2_blake3": Value::Null,
        "static_stack_bound_bytes": max_stack_bound_bytes,
        "receipt_blake3": Value::Null,
        "symbol_text_blake3": text_blake3,
        "claim_id": Value::Null,
        "lms_pubkey_hex": signer.public_key_hex(),
        "lms_signature_hex": encode_hex(&sig),
    }))
}

pub const E_YOSYS_INVALID_IDENT: &str = "E_YOSYS_INVALID_IDENT";
pub const E_YOSYS_INVALID_PATH: &str = "E_YOSYS_INVALID_PATH";

/// Validates a Verilog / Yosys module identifier strictly against `^[A-Za-z_][A-Za-z0-9_]*$`
/// (max 256 bytes) to eliminate Yosys script/command injection.
pub fn validate_yosys_ident<'a>(ident: &'a str, label: &str) -> Result<&'a str, String> {
    if ident.is_empty() || ident.len() > 256 {
        return Err(format!(
            "{E_YOSYS_INVALID_IDENT}: invalid {label} identifier length ({})",
            ident.len()
        ));
    }
    let bytes = ident.as_bytes();
    let first_ok = bytes[0].is_ascii_alphabetic() || bytes[0] == b'_';
    let rest_ok = bytes[1..]
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'_');
    if !first_ok || !rest_ok {
        return Err(format!(
            "{E_YOSYS_INVALID_IDENT}: {label} `{ident}` must match ^[A-Za-z_][A-Za-z0-9_]*$"
        ));
    }
    Ok(ident)
}

/// Validates a file path for safe inclusion in a Yosys `.ys` script using a strict character
/// allowlist (`[A-Za-z0-9/._+-]`, non-empty, no leading `-`) that forbids whitespace, quotes,
/// semicolons, newlines, backticks, `$`, `!`, `#`, and all shell/Yosys metacharacters.
pub fn validate_yosys_path<'a>(path: &'a Path, label: &str) -> Result<&'a str, String> {
    let s = path
        .to_str()
        .ok_or_else(|| format!("{E_YOSYS_INVALID_PATH}: non-UTF8 {label} path"))?;
    if s.is_empty() || s.starts_with('-') {
        return Err(format!(
            "{E_YOSYS_INVALID_PATH}: invalid {label} path `{s}`"
        ));
    }
    if !s
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '/' | '.' | '_' | '-' | '+'))
    {
        return Err(format!(
            "{E_YOSYS_INVALID_PATH}: {label} path `{s}` contains forbidden characters"
        ));
    }
    Ok(s)
}

static WORKFLOW_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Creates a unique private `0o700` temporary directory via atomic `mkdir` (`O_EXCL` semantics).
pub fn create_private_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = WORKFLOW_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        let nonce = &h.finalize().to_hex()[..16];
        let dir = env::temp_dir().join(format!("{prefix}-{pid}-{seq}-{nonce}"));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "E_PRIVATE_TMPDIR: failed creating {}: {e}",
                    dir.display()
                ));
            }
        }
    }
    Err("E_PRIVATE_TMPDIR: exhausted retries creating private temp dir".to_string())
}

/// RAII private `0o700` directory holding a single Yosys `.ys` script file.
pub struct PrivateYosysScript {
    dir: PathBuf,
    pub script_path: PathBuf,
}

impl PrivateYosysScript {
    pub fn write(prefix: &str, script_body: &str) -> Result<Self, String> {
        let dir = create_private_temp_dir(prefix)?;
        let script_path = dir.join("run.ys");
        fs::write(&script_path, script_body)
            .map_err(|e| format!("E_YOSYS_SCRIPT_WRITE: {e}"))?;
        Ok(Self { dir, script_path })
    }
}

impl Drop for PrivateYosysScript {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}
