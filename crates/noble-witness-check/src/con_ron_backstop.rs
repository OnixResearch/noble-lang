#![forbid(unsafe_code)]
//! Online Aeneas-proved `con-ron --verified --jobs=1` backstop for `.npkg` v3 admission.
//!
//! Pairs `#![no_std]` `NoStdLeanKernel` admission (`verify_npkg_v3_and_admit`) with live replay of
//! every symbol's embedded `NLD1` proof delta through pinned `con-ron --verified --jobs=1`.
//! [`ConRonVerifiedAdmitted`] has private fields and ZERO `Deserialize`/`Default`.

use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use noble_pcc::pcc_elf::{
    create_unique_private_sandbox_root, hash_file_sha256_hex, set_mode_checked,
    verify_nix_store_anchored_path, PINNED_CON_RON_435_SHA256, PINNED_LEAN_435_STORE_PREFIX,
};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export, DeltaDeclDetail, DeltaExpr, DeltaLevel, DeltaNameEntry,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ExportDag, QuotKind, ReducibilityHint};
use serde_json::{json, Value};

use crate::npkg_v3::map_v3_err;
use crate::{werr, WitnessCheckError};

pub const E_CON_RON_BACKSTOP_NOT_FOUND: &str = "E_CON_RON_BACKSTOP_NOT_FOUND";
pub const E_CON_RON_BACKSTOP_REJECTED: &str = "E_CON_RON_BACKSTOP_REJECTED";
pub const E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED: &str = "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED";
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000;
const MAX_BASE_NDJSON_RECONSTRUCT_BYTES: usize = 64 * 1024 * 1024;
const MAX_DIAG_BYTES: usize = 256 * 1024;

/// Sealed online `.npkg` v3 admission token backed by BOTH `#![no_std]` `NoStdLeanKernel`
/// (`NpkgV3Admitted`) AND live pinned Aeneas-verified `con-ron --verified --jobs=1`.
#[derive(Debug)]
pub struct ConRonVerifiedAdmitted<'a> {
    admitted: NpkgV3Admitted<'a>,
    con_ron_sha256: String,
    symbol_con_ron_decls: Vec<(String, usize)>,
}

impl<'a> ConRonVerifiedAdmitted<'a> {
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> { &self.admitted }
    pub fn into_admitted(self) -> NpkgV3Admitted<'a> { self.admitted }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 }
    pub fn symbol_con_ron_decls(&self) -> &[(String, usize)] { &self.symbol_con_ron_decls }
}

struct PrivateSandboxDir {
    path: PathBuf,
}

impl PrivateSandboxDir {
    fn create(prefix: &str) -> Result<Self, WitnessCheckError> {
        let path = create_unique_private_sandbox_root(Path::new("/tmp"), prefix)
            .map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("private sandbox creation failed: {e}")))?;
        Ok(Self { path })
    }
}

impl Drop for PrivateSandboxDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct CmdOutcome {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn read_bounded<R: std::io::Read>(mut r: R, limit: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    if (&mut r).take(limit as u64).read_to_end(&mut buf).is_err() { return buf; }
    let mut drain = [0u8; 4096];
    while r.read(&mut drain).ok().filter(|&n| n > 0).is_some() {}
    buf
}

fn run_pinned_subprocess(mut cmd: Command, timeout_ms: u64, label: &str) -> Result<CmdOutcome, WitnessCheckError> {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("spawn {label}: {e}")))?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label}: missing stdout")))?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label}: missing stderr")))?;
    let t_out = std::thread::spawn(move || read_bounded(stdout_pipe, MAX_DIAG_BYTES));
    let t_err = std::thread::spawn(move || read_bounded(stderr_pipe, MAX_DIAG_BYTES));
    let (budget_ms, mut elapsed_ms) = (timeout_ms.max(1_000), 0u64);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if elapsed_ms >= budget_ms => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label} timed out after {timeout_ms} ms")));
            }
            Ok(None) => { std::thread::sleep(Duration::from_millis(5)); elapsed_ms = elapsed_ms.saturating_add(5); }
            Err(e) => { let _ = child.kill(); return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label} wait: {e}"))); }
        }
    };
    Ok(CmdOutcome {
        exit_code: status.code(),
        stdout: String::from_utf8_lossy(&t_out.join().unwrap_or_default()).into_owned(),
        stderr: String::from_utf8_lossy(&t_err.join().unwrap_or_default()).into_owned(),
    })
}

fn verify_explicit_kernel_bin(path: &Path, expected_sha256: &str, label: &str) -> Result<PathBuf, WitnessCheckError> {
    let anchored = verify_nix_store_anchored_path(path, PINNED_LEAN_435_STORE_PREFIX, label)
        .map_err(|e| werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} rejected: {e}")))?;
    let meta = fs::metadata(&anchored)
        .map_err(|e| werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} metadata `{}`: {e}", anchored.display())))?;
    if !meta.is_file() {
        return Err(werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} `{}` is not a regular file", anchored.display())));
    }
    let actual = hash_file_sha256_hex(&anchored)
        .map_err(|e| werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} SHA-256 failed: {e}")))?;
    if actual != expected_sha256 {
        return Err(werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} SHA-256 `{actual}` != pinned `{expected_sha256}`")));
    }
    Ok(anchored)
}

fn parse_con_ron_count(stdout: &str, stderr: &str) -> Result<usize, WitnessCheckError> {
    if !stderr.is_empty() {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron --verified emitted non-empty stderr: {stderr:?}")));
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron expected 1 line, got {}", lines.len())));
    }
    let rest = lines[0]
        .strip_prefix("con-ron: accepted ")
        .and_then(|s| s.strip_suffix(" declarations (--verified)"))
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("unexpected con-ron verdict line `{}`", lines[0])))?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) || rest.starts_with('0') {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid con-ron declaration count `{rest}`")));
    }
    rest.parse::<usize>().map_err(|_| werr("E_WITNESS_LIVE_REPLAY_FAILED", "con-ron count overflow"))
}

fn resolve_con_ron_binary(explicit: Option<&Path>) -> Result<PathBuf, WitnessCheckError> {
    if let Some(p) = explicit { return verify_explicit_kernel_bin(p, PINNED_CON_RON_435_SHA256, "con-ron"); }
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(d) = std::env::var_os("NOBLE_LEAN_BIN_DIR").filter(|v| !v.is_empty()) { dirs.push(PathBuf::from(d)); }
    if let Some(d) = std::env::var_os("NOBLE_TOOLCHAIN_DIR").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(d);
        dirs.push(p.join("bin"));
        dirs.push(p);
    }
    if let Some(paths) = std::env::var_os("PATH") {
        dirs.extend(std::env::split_paths(&paths).filter(|p| !p.as_os_str().is_empty()));
    }
    for dir in dirs {
        let candidate = dir.join("con-ron");
        if candidate.is_file() { return verify_explicit_kernel_bin(&candidate, PINNED_CON_RON_435_SHA256, "con-ron"); }
    }
    Err(werr(E_CON_RON_BACKSTOP_NOT_FOUND, "pinned `con-ron` binary not found in explicit override, NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, or PATH"))
}

fn scan_base_ndjson_max_ids(base_ndjson: &[u8]) -> Result<(u64, u64, u64, usize), WitnessCheckError> {
    let text = std::str::from_utf8(base_ndjson)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, format!("base NDJSON UTF-8 error: {e}")))?;
    let (mut max_in, mut max_il, mut max_ie, mut base_top_decls) = (0u64, 0u64, 0u64, 0usize);
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() { continue; }
        let v: Value = serde_json::from_str(t)
            .map_err(|e| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, format!("base NDJSON parse error: {e}")))?;
        if let Some(obj) = v.as_object() {
            if let Some(id) = obj.get("in").and_then(Value::as_u64) { max_in = max_in.max(id); }
            else if let Some(id) = obj.get("il").and_then(Value::as_u64) { max_il = max_il.max(id); }
            else if let Some(id) = obj.get("ie").and_then(Value::as_u64) { max_ie = max_ie.max(id); }
            else if obj.contains_key("axiom") || obj.contains_key("def") || obj.contains_key("thm")
                || obj.contains_key("opaque") || obj.contains_key("quot") || obj.contains_key("inductive")
            { base_top_decls = base_top_decls.saturating_add(1); }
        }
    }
    Ok((max_in, max_il, max_ie, base_top_decls))
}

fn binder_info_str(code: u8) -> &'static str {
    match code { 1 => "implicit", 2 => "strictImplicit", 3 => "instImplicit", _ => "default" }
}
fn hints_json(hints: ReducibilityHint) -> Value {
    match hints { ReducibilityHint::Opaque => json!("opaque"), ReducibilityHint::Abbrev => json!("abbrev"), ReducibilityHint::Regular(h) => json!({ "regular": h }) }
}
fn quot_kind_str(kind: QuotKind) -> &'static str {
    match kind { QuotKind::Type => "type", QuotKind::Ctor => "ctor", QuotKind::Lift => "lift", QuotKind::Ind => "ind" }
}

/// Reconstruct a standalone `lean4export` 3.1.0 NDJSON stream from a verified base NDJSON
/// closure plus an `NLD1` binary Merkle-delta export, returning `(ndjson_bytes, top_level_decls)`.
pub fn reconstruct_ndjson_from_base_and_nld1(
    base_ndjson: &[u8],
    nld1_bytes: &[u8],
) -> Result<(Vec<u8>, usize), WitnessCheckError> {
    let _base_dag = ExportDag::parse_ndjson(base_ndjson, MAX_BASE_NDJSON_RECONSTRUCT_BYTES)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, format!("invalid base NDJSON: {e}")))?;
    let delta = decode_binary_delta_export(nld1_bytes)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, format!("invalid NLD1 delta: {e}")))?;
    let (max_in, max_il, max_ie, base_top_decls) = scan_base_ndjson_max_ids(base_ndjson)?;

    let mut out = Vec::with_capacity(base_ndjson.len().saturating_add(nld1_bytes.len().saturating_mul(4)));
    out.extend_from_slice(base_ndjson);
    if !out.ends_with(b"\n") { out.push(b'\n'); }

    let push_json = |buf: &mut Vec<u8>, val: Value| -> Result<(), WitnessCheckError> {
        serde_json::to_writer(&mut *buf, &val)
            .map_err(|e| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, format!("JSON encode error: {e}")))?;
        buf.push(b'\n');
        Ok(())
    };

    let mut name_ids: Vec<u64> = Vec::with_capacity(delta.names().len().saturating_add(1));
    name_ids.push(0);
    let mut next_in = max_in.saturating_add(1);
    for entry in delta.names() {
        let id = next_in;
        next_in = next_in.saturating_add(1);
        match *entry {
            DeltaNameEntry::Str { parent, str_idx } => {
                let pre = *name_ids.get(parent as usize).ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 name parent OOB"))?;
                let s = delta.strings().get(str_idx as usize).ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 string OOB"))?;
                push_json(&mut out, json!({ "in": id, "str": { "pre": pre, "str": s } }))?;
            }
            DeltaNameEntry::Num { parent, val } => {
                let pre = *name_ids.get(parent as usize).ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 num parent OOB"))?;
                push_json(&mut out, json!({ "in": id, "num": { "pre": pre, "i": val } }))?;
            }
        }
        name_ids.push(id);
    }

    let mut level_ids: Vec<u64> = Vec::with_capacity(delta.levels().len().saturating_add(1));
    level_ids.push(0);
    let mut next_il = max_il.saturating_add(1);
    for lv in delta.levels() {
        let id = next_il;
        next_il = next_il.saturating_add(1);
        let get_l = |idx: u32| -> Result<u64, WitnessCheckError> {
            level_ids.get(idx as usize).copied().ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 level OOB"))
        };
        let rec = match *lv {
            DeltaLevel::Succ(a) => json!({ "il": id, "succ": get_l(a)? }),
            DeltaLevel::Max(a, b) => json!({ "il": id, "max": [get_l(a)?, get_l(b)?] }),
            DeltaLevel::IMax(a, b) => json!({ "il": id, "imax": [get_l(a)?, get_l(b)?] }),
            DeltaLevel::Param(n) => {
                let nid = *name_ids.get(n as usize).ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 level param OOB"))?;
                json!({ "il": id, "param": nid })
            }
        };
        push_json(&mut out, rec)?;
        level_ids.push(id);
    }

    let mut expr_ids: Vec<u64> = Vec::with_capacity(delta.exprs().len());
    let mut next_ie = max_ie.saturating_add(1);
    for ex in delta.exprs() {
        let id = next_ie;
        next_ie = next_ie.saturating_add(1);
        let rec = match ex {
            DeltaExpr::BVar(v) => json!({ "ie": id, "bvar": v }),
            DeltaExpr::Sort(l) => json!({ "ie": id, "sort": level_ids[*l as usize] }),
            DeltaExpr::Const { name, us } => {
                let ul: Vec<u64> = us.iter().map(|&u| level_ids[u as usize]).collect();
                json!({ "ie": id, "const": { "name": name_ids[*name as usize], "us": ul } })
            }
            DeltaExpr::App { fn_expr, arg_expr } => json!({ "ie": id, "app": { "fn": expr_ids[*fn_expr as usize], "arg": expr_ids[*arg_expr as usize] } }),
            DeltaExpr::Lam { binder_name, binder_info, ty, body } => json!({ "ie": id, "lam": { "name": name_ids[*binder_name as usize], "type": expr_ids[*ty as usize], "body": expr_ids[*body as usize], "binderInfo": binder_info_str(*binder_info) } }),
            DeltaExpr::ForallE { binder_name, binder_info, ty, body } => json!({ "ie": id, "forallE": { "name": name_ids[*binder_name as usize], "type": expr_ids[*ty as usize], "body": expr_ids[*body as usize], "binderInfo": binder_info_str(*binder_info) } }),
            DeltaExpr::LetE { decl_name, ty, val, body, nondep } => json!({ "ie": id, "letE": { "name": name_ids[*decl_name as usize], "type": expr_ids[*ty as usize], "value": expr_ids[*val as usize], "body": expr_ids[*body as usize], "nondep": nondep } }),
            DeltaExpr::NatLit(s) => json!({ "ie": id, "natVal": delta.strings()[*s as usize] }),
            DeltaExpr::StrLit(s) => json!({ "ie": id, "strVal": delta.strings()[*s as usize] }),
            DeltaExpr::Proj { type_name, idx, struct_expr } => json!({ "ie": id, "proj": { "typeName": name_ids[*type_name as usize], "idx": idx, "struct": expr_ids[*struct_expr as usize] } }),
        };
        push_json(&mut out, rec)?;
        expr_ids.push(id);
    }

    let mut delta_top_decls = 0usize;
    let decls = delta.decls();
    let mut emitted = vec![false; decls.len()];
    for (idx, decl) in decls.iter().enumerate() {
        if emitted[idx] { continue; }
        let nm = name_ids[decl.name as usize];
        let lps: Vec<u64> = decl.level_params.iter().map(|&p| name_ids[p as usize]).collect();
        let ty = expr_ids[decl.type_expr as usize];
        let rec = match &decl.detail {
            DeltaDeclDetail::Axiom => { emitted[idx] = true; delta_top_decls = delta_top_decls.saturating_add(1); json!({ "axiom": { "name": nm, "levelParams": lps, "type": ty } }) }
            DeltaDeclDetail::Def { hints } => {
                emitted[idx] = true; delta_top_decls = delta_top_decls.saturating_add(1);
                let val = expr_ids[decl.value_expr.ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 def missing value"))? as usize];
                json!({ "def": { "name": nm, "levelParams": lps, "type": ty, "value": val, "hints": hints_json(*hints), "safety": "safe", "all": [nm] } })
            }
            DeltaDeclDetail::Thm => {
                emitted[idx] = true; delta_top_decls = delta_top_decls.saturating_add(1);
                let val = expr_ids[decl.value_expr.ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 thm missing value"))? as usize];
                json!({ "thm": { "name": nm, "levelParams": lps, "type": ty, "value": val, "all": [nm] } })
            }
            DeltaDeclDetail::Opaque => {
                emitted[idx] = true; delta_top_decls = delta_top_decls.saturating_add(1);
                let val = expr_ids[decl.value_expr.ok_or_else(|| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "NLD1 opaque missing value"))? as usize];
                json!({ "opaque": { "name": nm, "levelParams": lps, "type": ty, "value": val, "isUnsafe": false, "all": [nm] } })
            }
            DeltaDeclDetail::Quot { quot_kind } => { emitted[idx] = true; delta_top_decls = delta_top_decls.saturating_add(1); json!({ "quot": { "name": nm, "levelParams": lps, "type": ty, "kind": quot_kind_str(*quot_kind) } }) }
            DeltaDeclDetail::Ind { all, .. } => {
                let (mut group_types, mut group_ctors, mut group_recs) = (Vec::new(), Vec::new(), Vec::new());
                for (j, other) in decls.iter().enumerate() {
                    if emitted[j] { continue; }
                    let o_nm = name_ids[other.name as usize];
                    let o_lps: Vec<u64> = other.level_params.iter().map(|&p| name_ids[p as usize]).collect();
                    let o_ty = expr_ids[other.type_expr as usize];
                    match &other.detail {
                        DeltaDeclDetail::Ind { num_params, num_indices, all: o_all, ctors, is_rec, is_reflexive, num_nested } if all.contains(&other.name) => {
                            emitted[j] = true;
                            let all_ids: Vec<u64> = o_all.iter().map(|&n| name_ids[n as usize]).collect();
                            let ctor_ids: Vec<u64> = ctors.iter().map(|&n| name_ids[n as usize]).collect();
                            group_types.push(json!({ "name": o_nm, "levelParams": o_lps, "type": o_ty, "numParams": num_params, "numIndices": num_indices, "all": all_ids, "ctors": ctor_ids, "numNested": num_nested, "isRec": is_rec, "isUnsafe": false, "isReflexive": is_reflexive }));
                        }
                        DeltaDeclDetail::Ctor { induct, cidx, num_params, num_fields } if all.contains(induct) => {
                            emitted[j] = true;
                            group_ctors.push(json!({ "name": o_nm, "levelParams": o_lps, "type": o_ty, "induct": name_ids[*induct as usize], "cidx": cidx, "numParams": num_params, "numFields": num_fields, "isUnsafe": false }));
                        }
                        DeltaDeclDetail::Rec { all: r_all, num_params, num_indices, num_motives, num_minors, rules, k } if r_all == all => {
                            emitted[j] = true;
                            let r_all_ids: Vec<u64> = r_all.iter().map(|&n| name_ids[n as usize]).collect();
                            let rules_json: Vec<Value> = rules.iter().map(|r| json!({ "ctor": name_ids[r.ctor as usize], "nfields": r.nfields, "rhs": expr_ids[r.rhs as usize] })).collect();
                            group_recs.push(json!({ "name": o_nm, "levelParams": o_lps, "type": o_ty, "all": r_all_ids, "numParams": num_params, "numIndices": num_indices, "numMotives": num_motives, "numMinors": num_minors, "rules": rules_json, "k": k, "isUnsafe": false }));
                        }
                        _ => {}
                    }
                }
                if group_types.is_empty() || group_recs.is_empty() {
                    return Err(werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "incomplete delta inductive group (missing Ind or Rec)"));
                }
                delta_top_decls = delta_top_decls.saturating_add(1);
                json!({ "inductive": { "types": group_types, "ctors": group_ctors, "recs": group_recs } })
            }
            DeltaDeclDetail::Ctor { .. } | DeltaDeclDetail::Rec { .. } => {
                return Err(werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "orphan delta Ctor/Rec outside inductive group"));
            }
        };
        push_json(&mut out, rec)?;
    }
    Ok((out, base_top_decls.saturating_add(delta_top_decls)))
}

/// Run pinned `con-ron --verified --jobs=1` over raw `lean4export` NDJSON bytes in a private sandbox.
pub fn replay_ndjson_with_pinned_con_ron(
    raw_ndjson: &[u8],
    expected_top_level_decls: usize,
    con_ron_bin_override: Option<&Path>,
    timeout_ms: u64,
    label: &str,
) -> Result<(usize, String), WitnessCheckError> {
    let con_ron_bin = resolve_con_ron_binary(con_ron_bin_override)?;
    let sandbox = PrivateSandboxDir::create("npkgv3-con-ron")?;
    let export_path = sandbox.path.join("export.ndjson");
    fs::write(&export_path, raw_ndjson)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, format!("failed writing sealed NDJSON for `{label}`: {e}")))?;
    set_mode_checked(&export_path, 0o400)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, e.to_string()))?;

    let mut cmd = Command::new(&con_ron_bin);
    cmd.args(["--verified", "--jobs=1"]).arg(&export_path);
    cmd.env_clear();
    let out = run_pinned_subprocess(cmd, timeout_ms, "con-ron --verified --jobs=1")?;
    if out.exit_code != Some(0) {
        return Err(werr(
            E_CON_RON_BACKSTOP_REJECTED,
            format!("Aeneas con-ron --verified rejected `{label}` (exit {:?}): {} {}", out.exit_code, out.stdout, out.stderr),
        ));
    }
    let checked = parse_con_ron_count(&out.stdout, &out.stderr)
        .map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, e.message))?;
    if checked != expected_top_level_decls {
        return Err(werr(
            E_CON_RON_BACKSTOP_REJECTED,
            format!("con-ron --verified checked {checked} declarations != expected {expected_top_level_decls} for `{label}`"),
        ));
    }
    Ok((checked, PINNED_CON_RON_435_SHA256.to_owned()))
}

/// Online `.npkg` v3 admission requiring BOTH `#![no_std]` `NoStdLeanKernel` (`verify_npkg_v3_and_admit`,
/// including consumer statements, `DeltaCodeBinding`, and authentication) AND live pinned Aeneas-verified
/// `con-ron --verified --jobs=1` acceptance of EVERY embedded symbol proof.
pub fn verify_npkg_v3_with_con_ron_backstop<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
    base_ndjson: &[u8],
    con_ron_bin_override: Option<&Path>,
    timeout_ms: u64,
) -> Result<ConRonVerifiedAdmitted<'a>, WitnessCheckError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_err)?;
    let structural = admitted.view().structure();
    let mut symbol_con_ron_decls = Vec::with_capacity(structural.proof_entries().len());
    let mut con_ron_sha = String::new();

    for (sym, entry) in structural.symbols().iter().zip(structural.proof_entries().iter()) {
        let label = format!("{}@{}", sym.name(), sym.isa());
        let (full_ndjson, expected_decls) = reconstruct_ndjson_from_base_and_nld1(base_ndjson, entry.nld1_slice())?;
        let (checked, sha) = replay_ndjson_with_pinned_con_ron(
            &full_ndjson, expected_decls, con_ron_bin_override, timeout_ms, &label,
        )?;
        con_ron_sha = sha;
        symbol_con_ron_decls.push((label, checked));
    }
    if symbol_con_ron_decls.is_empty() {
        return Err(werr(E_CON_RON_BACKSTOP_REJECTED, "zero symbol proofs verified by con-ron backstop"));
    }
    Ok(ConRonVerifiedAdmitted { admitted, con_ron_sha256: con_ron_sha, symbol_con_ron_decls })
}
