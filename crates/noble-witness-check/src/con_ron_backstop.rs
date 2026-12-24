#![forbid(unsafe_code)]
//! Online Aeneas-proved `con-ron --verified --jobs=1` backstop for `.npkg` v3 admission.
use std::{fs, io::Read as _, path::{Path, PathBuf}, process::{Command, Stdio}, time::Duration};
use noble_pcc::pcc_elf::{create_unique_private_sandbox_root, hash_file_sha256_hex, set_mode_checked, verify_nix_store_anchored_path, PINNED_CON_RON_435_SHA256, PINNED_LEAN_435_STORE_PREFIX};
use noble_verify_core::{binary_delta_export::{decode_binary_delta_export, DeltaDeclDetail, DeltaExpr, DeltaLevel, DeltaNameEntry}, npkg_v3_core::{verify_npkg_v3_and_admit, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth}, option_b_dag::{ExportDag, QuotKind, ReducibilityHint}};
use serde_json::{json, Value};
use crate::{npkg_v3::map_v3_err, req_wc, werr, WitnessCheckError};

pub const E_CON_RON_BACKSTOP_NOT_FOUND: &str = "E_CON_RON_BACKSTOP_NOT_FOUND";
pub const E_CON_RON_BACKSTOP_REJECTED: &str = "E_CON_RON_BACKSTOP_REJECTED";
pub const E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED: &str = "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED";
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000;
const MAX_BASE_NDJSON_RECONSTRUCT_BYTES: usize = 64 << 20; const MAX_DIAG_BYTES: usize = 256 << 10;

#[derive(Debug)] pub struct ConRonVerifiedAdmitted<'a> { admitted: NpkgV3Admitted<'a>, con_ron_sha256: String, symbol_con_ron_decls: Vec<(String, usize)> }
impl<'a> ConRonVerifiedAdmitted<'a> {
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> { &self.admitted } pub fn into_admitted(self) -> NpkgV3Admitted<'a> { self.admitted }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 } pub fn symbol_con_ron_decls(&self) -> &[(String, usize)] { &self.symbol_con_ron_decls }
}

struct PrivateSandboxDir(PathBuf);
impl Drop for PrivateSandboxDir { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

fn read_bounded<R: std::io::Read>(mut r: R, limit: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    if (&mut r).take(limit as u64).read_to_end(&mut buf).is_ok() { let mut drain = [0u8; 4096]; while r.read(&mut drain).ok().filter(|&n| n > 0).is_some() {} }
    buf
}
fn run_pinned_subprocess(mut cmd: Command, timeout_ms: u64, label: &str) -> Result<(Option<i32>, String, String), WitnessCheckError> {
    let err = |m: String| werr("E_WITNESS_LIVE_REPLAY_FAILED", m);
    let mut child = cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| err(format!("spawn {label}: {e}")))?;
    let (so, se) = (child.stdout.take().ok_or_else(|| err(format!("{label}: missing stdout")))?, child.stderr.take().ok_or_else(|| err(format!("{label}: missing stderr")))?);
    let (t_out, t_err) = (std::thread::spawn(move || read_bounded(so, MAX_DIAG_BYTES)), std::thread::spawn(move || read_bounded(se, MAX_DIAG_BYTES)));
    let (budget_ms, mut elapsed_ms) = (timeout_ms.max(1_000), 0u64);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if elapsed_ms >= budget_ms => { let _ = child.kill(); let _ = child.wait(); return Err(err(format!("{label} timed out after {timeout_ms} ms"))); }
            Ok(None) => { std::thread::sleep(Duration::from_millis(5)); elapsed_ms = elapsed_ms.saturating_add(5); }
            Err(e) => { let _ = child.kill(); return Err(err(format!("{label} wait: {e}"))); }
        }
    };
    Ok((status.code(), String::from_utf8_lossy(&t_out.join().unwrap_or_default()).into_owned(), String::from_utf8_lossy(&t_err.join().unwrap_or_default()).into_owned()))
}
fn verify_con_ron_bin(path: &Path) -> Result<PathBuf, WitnessCheckError> {
    let ue = |m: String| werr("E_WITNESS_UNPINNED_KERNEL", m);
    let anchored = verify_nix_store_anchored_path(path, PINNED_LEAN_435_STORE_PREFIX, "con-ron").map_err(|e| ue(format!("con-ron rejected: {e}")))?;
    req_wc!(fs::metadata(&anchored).map_err(|e| ue(format!("con-ron metadata: {e}")))?.is_file(), "E_WITNESS_UNPINNED_KERNEL", format!("con-ron `{}` is not a regular file", anchored.display()));
    let actual = hash_file_sha256_hex(&anchored).map_err(|e| ue(format!("con-ron SHA-256 failed: {e}")))?;
    req_wc!(actual == PINNED_CON_RON_435_SHA256, "E_WITNESS_UNPINNED_KERNEL", format!("con-ron SHA-256 `{actual}` != pinned `{PINNED_CON_RON_435_SHA256}`"));
    Ok(anchored)
}
fn resolve_con_ron_binary(explicit: Option<&Path>) -> Result<PathBuf, WitnessCheckError> {
    if let Some(p) = explicit { return verify_con_ron_bin(p); }
    let mut dirs = Vec::new();
    if let Some(d) = std::env::var_os("NOBLE_LEAN_BIN_DIR").filter(|v| !v.is_empty()) { dirs.push(PathBuf::from(d)); }
    if let Some(d) = std::env::var_os("NOBLE_TOOLCHAIN_DIR").filter(|v| !v.is_empty()) { let p = PathBuf::from(d); dirs.extend([p.join("bin"), p]); }
    if let Some(paths) = std::env::var_os("PATH") { dirs.extend(std::env::split_paths(&paths).filter(|p| !p.as_os_str().is_empty())); }
    dirs.into_iter().map(|d| d.join("con-ron")).find(|c| c.is_file()).ok_or_else(|| werr(E_CON_RON_BACKSTOP_NOT_FOUND, "pinned `con-ron` binary not found")).and_then(|c| verify_con_ron_bin(&c))
}
fn parse_con_ron_count(stdout: &str, stderr: &str) -> Result<usize, WitnessCheckError> {
    let err = |m: String| werr("E_WITNESS_LIVE_REPLAY_FAILED", m);
    req_wc!(stderr.is_empty(), "E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron --verified emitted non-empty stderr: {stderr:?}"));
    let lines: Vec<_> = stdout.lines().collect();
    req_wc!(lines.len() == 1, "E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron expected 1 line, got {}", lines.len()));
    let rest = lines[0].strip_prefix("con-ron: accepted ").and_then(|s| s.strip_suffix(" declarations (--verified)")).ok_or_else(|| err(format!("unexpected con-ron verdict line `{}`", lines[0])))?;
    req_wc!(!rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) && !rest.starts_with('0'), "E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid con-ron declaration count `{rest}`"));
    rest.parse().map_err(|_| err("con-ron count overflow".into()))
}

pub fn reconstruct_ndjson_from_base_and_nld1(base_ndjson: &[u8], nld1_bytes: &[u8]) -> Result<(Vec<u8>, usize), WitnessCheckError> {
    let rerr = |m: String| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m);
    let _ = ExportDag::parse_ndjson(base_ndjson, MAX_BASE_NDJSON_RECONSTRUCT_BYTES).map_err(|e| rerr(format!("invalid base NDJSON: {e}")))?;
    let delta = decode_binary_delta_export(nld1_bytes).map_err(|e| rerr(format!("invalid NLD1 delta: {e}")))?;
    let (mut max_in, mut max_il, mut max_ie, mut base_top) = (0u64, 0u64, 0u64, 0usize);
    for t in std::str::from_utf8(base_ndjson).map_err(|e| rerr(format!("base NDJSON UTF-8 error: {e}")))?.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if let Some(o) = serde_json::from_str::<Value>(t).map_err(|e| rerr(format!("base NDJSON parse error: {e}")))?.as_object() {
            if let Some(id) = o.get("in").and_then(Value::as_u64) { max_in = max_in.max(id); }
            else if let Some(id) = o.get("il").and_then(Value::as_u64) { max_il = max_il.max(id); }
            else if let Some(id) = o.get("ie").and_then(Value::as_u64) { max_ie = max_ie.max(id); }
            else if ["axiom", "def", "thm", "opaque", "quot", "inductive"].iter().any(|k| o.contains_key(*k)) { base_top = base_top.saturating_add(1); }
        }
    }
    let mut out = Vec::with_capacity(base_ndjson.len().saturating_add(nld1_bytes.len().saturating_mul(4)));
    out.extend_from_slice(base_ndjson);
    if !out.ends_with(b"\n") { out.push(b'\n'); }
    let push = |buf: &mut Vec<u8>, val: Value| -> Result<(), WitnessCheckError> { serde_json::to_writer(&mut *buf, &val).map_err(|e| rerr(format!("JSON encode error: {e}")))?; buf.push(b'\n'); Ok(()) };

    let (mut name_ids, mut next_in) = (vec![0u64], max_in.saturating_add(1));
    for &e in delta.names() {
        let id = next_in; next_in = next_in.saturating_add(1);
        let rec = match e {
            DeltaNameEntry::Str { parent, str_idx } => json!({"in": id, "str": {"pre": *name_ids.get(parent as usize).ok_or_else(|| rerr("NLD1 name parent OOB".into()))?, "str": delta.strings().get(str_idx as usize).ok_or_else(|| rerr("NLD1 string OOB".into()))?}}),
            DeltaNameEntry::Num { parent, val } => json!({"in": id, "num": {"pre": *name_ids.get(parent as usize).ok_or_else(|| rerr("NLD1 num parent OOB".into()))?, "i": val}}),
        };
        push(&mut out, rec)?; name_ids.push(id);
    }
    let (mut level_ids, mut next_il) = (vec![0u64], max_il.saturating_add(1));
    for &lv in delta.levels() {
        let id = next_il; next_il = next_il.saturating_add(1);
        let gl = |i: u32| level_ids.get(i as usize).copied().ok_or_else(|| rerr("NLD1 level OOB".into()));
        let rec = match lv {
            DeltaLevel::Succ(a) => json!({"il": id, "succ": gl(a)?}), DeltaLevel::Max(a, b) => json!({"il": id, "max": [gl(a)?, gl(b)?]}),
            DeltaLevel::IMax(a, b) => json!({"il": id, "imax": [gl(a)?, gl(b)?]}), DeltaLevel::Param(n) => json!({"il": id, "param": *name_ids.get(n as usize).ok_or_else(|| rerr("NLD1 level param OOB".into()))?}),
        };
        push(&mut out, rec)?; level_ids.push(id);
    }
    let binfo = |c: u8| match c { 1 => "implicit", 2 => "strictImplicit", 3 => "instImplicit", _ => "default" };
    let (mut expr_ids, mut next_ie) = (Vec::with_capacity(delta.exprs().len()), max_ie.saturating_add(1));
    for ex in delta.exprs() {
        let id = next_ie; next_ie = next_ie.saturating_add(1);
        let rec = match ex {
            DeltaExpr::BVar(v) => json!({"ie": id, "bvar": v}), DeltaExpr::Sort(l) => json!({"ie": id, "sort": level_ids[*l as usize]}),
            DeltaExpr::Const { name, us } => json!({"ie": id, "const": {"name": name_ids[*name as usize], "us": us.iter().map(|&u| level_ids[u as usize]).collect::<Vec<_>>()}}),
            DeltaExpr::App { fn_expr, arg_expr } => json!({"ie": id, "app": {"fn": expr_ids[*fn_expr as usize], "arg": expr_ids[*arg_expr as usize]}}),
            DeltaExpr::Lam { binder_name, binder_info, ty, body } => json!({"ie": id, "lam": {"name": name_ids[*binder_name as usize], "type": expr_ids[*ty as usize], "body": expr_ids[*body as usize], "binderInfo": binfo(*binder_info)}}),
            DeltaExpr::ForallE { binder_name, binder_info, ty, body } => json!({"ie": id, "forallE": {"name": name_ids[*binder_name as usize], "type": expr_ids[*ty as usize], "body": expr_ids[*body as usize], "binderInfo": binfo(*binder_info)}}),
            DeltaExpr::LetE { decl_name, ty, val, body, nondep } => json!({"ie": id, "letE": {"name": name_ids[*decl_name as usize], "type": expr_ids[*ty as usize], "value": expr_ids[*val as usize], "body": expr_ids[*body as usize], "nondep": nondep}}),
            DeltaExpr::NatLit(s) => json!({"ie": id, "natVal": delta.strings()[*s as usize]}), DeltaExpr::StrLit(s) => json!({"ie": id, "strVal": delta.strings()[*s as usize]}),
            DeltaExpr::Proj { type_name, idx, struct_expr } => json!({"ie": id, "proj": {"typeName": name_ids[*type_name as usize], "idx": idx, "struct": expr_ids[*struct_expr as usize]}}),
        };
        push(&mut out, rec)?; expr_ids.push(id);
    }
    let map_names = |xs: &[u32]| xs.iter().map(|&p| name_ids[p as usize]).collect::<Vec<u64>>();
    let (decls, mut delta_top, mut emitted) = (delta.decls(), 0usize, vec![false; delta.decls().len()]);
    for (idx, decl) in decls.iter().enumerate() {
        if emitted[idx] { continue; }
        let (nm, lps, ty) = (name_ids[decl.name as usize], map_names(&decl.level_params), expr_ids[decl.type_expr as usize]);
        let val_of = |lbl: &str| decl.value_expr.map(|v| expr_ids[v as usize]).ok_or_else(|| rerr(format!("NLD1 {lbl} missing value")));
        let rec = match &decl.detail {
            DeltaDeclDetail::Axiom => json!({"axiom": {"name": nm, "levelParams": lps, "type": ty}}),
            DeltaDeclDetail::Def { hints } => json!({"def": {"name": nm, "levelParams": lps, "type": ty, "value": val_of("def")?, "hints": match hints { ReducibilityHint::Opaque => json!("opaque"), ReducibilityHint::Abbrev => json!("abbrev"), ReducibilityHint::Regular(h) => json!({"regular": h}) }, "safety": "safe", "all": [nm]}}),
            DeltaDeclDetail::Thm => json!({"thm": {"name": nm, "levelParams": lps, "type": ty, "value": val_of("thm")?, "all": [nm]}}),
            DeltaDeclDetail::Opaque => json!({"opaque": {"name": nm, "levelParams": lps, "type": ty, "value": val_of("opaque")?, "isUnsafe": false, "all": [nm]}}),
            DeltaDeclDetail::Quot { quot_kind } => json!({"quot": {"name": nm, "levelParams": lps, "type": ty, "kind": match quot_kind { QuotKind::Type => "type", QuotKind::Ctor => "ctor", QuotKind::Lift => "lift", QuotKind::Ind => "ind" }}}),
            DeltaDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => {
                let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
                for (j, o) in decls.iter().enumerate() {
                    if emitted[j] { continue; }
                    let (onm, olps, oty) = (name_ids[o.name as usize], map_names(&o.level_params), expr_ids[o.type_expr as usize]);
                    match &o.detail {
                        DeltaDeclDetail::Ind { num_params, num_indices, all: oa, ctors: oc, is_rec, is_reflexive, num_nested } if all.contains(&o.name) => { emitted[j] = true; types.push(json!({"name": onm, "levelParams": olps, "type": oty, "numParams": num_params, "numIndices": num_indices, "all": map_names(oa), "ctors": map_names(oc), "numNested": num_nested, "isRec": is_rec, "isUnsafe": false, "isReflexive": is_reflexive})); }
                        DeltaDeclDetail::Ctor { induct, cidx, num_params, num_fields } if all.contains(induct) => { emitted[j] = true; ctors.push(json!({"name": onm, "levelParams": olps, "type": oty, "induct": name_ids[*induct as usize], "cidx": cidx, "numParams": num_params, "numFields": num_fields, "isUnsafe": false})); }
                        DeltaDeclDetail::Rec { all: ra, num_params, num_indices, num_motives, num_minors, rules, k } if ra == all => { emitted[j] = true; let rj: Vec<_> = rules.iter().map(|r| json!({"ctor": name_ids[r.ctor as usize], "nfields": r.nfields, "rhs": expr_ids[r.rhs as usize]})).collect(); recs.push(json!({"name": onm, "levelParams": olps, "type": oty, "all": map_names(ra), "numParams": num_params, "numIndices": num_indices, "numMotives": num_motives, "numMinors": num_minors, "rules": rj, "k": k, "isUnsafe": false})); }
                        _ => {}
                    }
                }
                req_wc!(!types.is_empty() && !recs.is_empty(), E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, "incomplete delta inductive group (missing Ind or Rec)");
                json!({"inductive": {"types": types, "ctors": ctors, "recs": recs}})
            }
            DeltaDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: _ } | DeltaDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => return Err(rerr("orphan delta Ctor/Rec outside inductive group".into())),
        };
        emitted[idx] = true; delta_top = delta_top.saturating_add(1); push(&mut out, rec)?;
    }
    Ok((out, base_top.saturating_add(delta_top)))
}

pub fn replay_ndjson_with_pinned_con_ron(raw_ndjson: &[u8], expected_decls: usize, con_ron_override: Option<&Path>, timeout_ms: u64, label: &str) -> Result<(usize, String), WitnessCheckError> {
    let bin = resolve_con_ron_binary(con_ron_override)?;
    let sandbox = PrivateSandboxDir(create_unique_private_sandbox_root(Path::new("/tmp"), "npkgv3-con-ron").map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("private sandbox creation failed: {e}")))?);
    let export_path = sandbox.0.join("export.ndjson");
    fs::write(&export_path, raw_ndjson).map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, format!("failed writing sealed NDJSON for `{label}`: {e}")))?;
    set_mode_checked(&export_path, 0o400).map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, e.to_string()))?;
    let mut cmd = Command::new(&bin); cmd.args(["--verified", "--jobs=1"]).arg(&export_path).env_clear();
    let (ec, stdout, stderr) = run_pinned_subprocess(cmd, timeout_ms, "con-ron --verified --jobs=1")?;
    req_wc!(ec == Some(0), E_CON_RON_BACKSTOP_REJECTED, format!("Aeneas con-ron --verified rejected `{label}` (exit {ec:?}): {stdout} {stderr}"));
    let checked = parse_con_ron_count(&stdout, &stderr).map_err(|e| werr(E_CON_RON_BACKSTOP_REJECTED, e.message))?;
    req_wc!(checked == expected_decls, E_CON_RON_BACKSTOP_REJECTED, format!("con-ron --verified checked {checked} declarations != expected {expected_decls} for `{label}`"));
    Ok((checked, PINNED_CON_RON_435_SHA256.into()))
}

pub fn verify_npkg_v3_with_con_ron_backstop<'a>(npkg_bytes: &'a [u8], auth: &NpkgV3Auth<'_>, policy: &NpkgV3AdmissionPolicy<'_>, base_ndjson: &[u8], con_ron_override: Option<&Path>, timeout_ms: u64) -> Result<ConRonVerifiedAdmitted<'a>, WitnessCheckError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_err)?;
    let s = admitted.view().structure();
    let (mut decls, mut sha) = (Vec::with_capacity(s.proof_entries().len()), String::new());
    for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
        let label = format!("{}@{}", sym.name(), sym.isa());
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base_ndjson, entry.nld1_slice())?;
        let (checked, h) = replay_ndjson_with_pinned_con_ron(&full, exp, con_ron_override, timeout_ms, &label)?;
        sha = h; decls.push((label, checked));
    }
    req_wc!(!decls.is_empty(), E_CON_RON_BACKSTOP_REJECTED, "zero symbol proofs verified by con-ron backstop");
    Ok(ConRonVerifiedAdmitted { admitted, con_ron_sha256: sha, symbol_con_ron_decls: decls })
}
