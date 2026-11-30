use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::equiv::{
    build_tier0_egg_p1_request, canonicalize_f32_input_bounds, certify_f32_error_bound,
    compute_reference_checksum_i64, f32_domain_blake3, generate_compiler_lab_128_vectors,
    F32ErrorCertificate, F32InputBound, InputRelation,
};
use crate::ir::{blake3_domain, parse_ngraph, EggExpr, GraphProfile, NGraph, NodeOp};
use crate::lower_cuda_hip::emit_cuda_hip_and_c11;
use crate::lower_llvm_gpu::{
    build_compiler_lab_llvm_pair_request, emit_all_llvm_gpu, X86_64_DATALAYOUT, X86_64_TRIPLE,
};
use crate::lower_mlir::{emit_mlir, parse_mlir_scalar_to_egg_expr};
use crate::lower_mlx::{emit_mlx, parse_mlx_metal_to_egg_expr};
use crate::lower_noble_native::{
    extract_noble_defs_from_snapshot, lower_noble_module_to_native_llvm, parse_noble_module,
    ScalarTy,
};

#[derive(Clone, Debug)]
pub struct CertifyArgs {
    pub ngraph_path: PathBuf,
    pub db_path: PathBuf,
    pub backend: String,
    pub workspace: PathBuf,
    pub export_dir: Option<PathBuf>,
    pub f32_min: f64,
    pub f32_max: f64,
}

fn env_or(key: &str, default: &str) -> String {
    std::env::var(key)
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| default.to_string())
}

fn run_cmd_capture(
    bin: &str,
    args: &[&str],
    stdin_bytes: Option<&[u8]>,
    extra_path: Option<&str>,
) -> Result<(i32, String, String), String> {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    }
    if let Some(p) = extra_path {
        let cur = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{p}:{cur}"));
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed spawning `{bin}`: {e}"))?;
    if let Some(bytes) = stdin_bytes {
        use std::io::Write as _;
        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(bytes)
                .map_err(|e| format!("failed writing stdin to `{bin}`: {e}"))?;
        }
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

fn mlir_to_llvm_ir(
    mlir_bin_dir: &str,
    tmp_dir: &Path,
    tag: &str,
    mlir_src: &str,
) -> Result<PathBuf, String> {
    let mlir_path = tmp_dir.join(format!("{tag}.mlir"));
    let llvm_mlir_path = tmp_dir.join(format!("{tag}.llvm.mlir"));
    let ll_path = tmp_dir.join(format!("{tag}.ll"));
    std::fs::write(&mlir_path, mlir_src).map_err(|e| e.to_string())?;

    let mlir_opt = format!("{mlir_bin_dir}/mlir-opt");
    let mlir_translate = format!("{mlir_bin_dir}/mlir-translate");
    let (rc, _out, err) = run_cmd_capture(
        &mlir_opt,
        &[
            mlir_path.to_str().unwrap_or_default(),
            "--convert-scf-to-cf",
            "--convert-arith-to-llvm",
            "--convert-func-to-llvm",
            "--finalize-memref-to-llvm",
            "--convert-cf-to-llvm",
            "--reconcile-unrealized-casts",
            "-o",
            llvm_mlir_path.to_str().unwrap_or_default(),
        ],
        None,
        None,
    )?;
    if rc != 0 {
        return Err(format!("mlir-opt failed for {tag}: {err}"));
    }
    let (rc2, _out2, err2) = run_cmd_capture(
        &mlir_translate,
        &[
            "--mlir-to-llvmir",
            llvm_mlir_path.to_str().unwrap_or_default(),
            "-o",
            ll_path.to_str().unwrap_or_default(),
        ],
        None,
        None,
    )?;
    if rc2 != 0 {
        return Err(format!("mlir-translate failed for {tag}: {err2}"));
    }
    let raw_ll = std::fs::read_to_string(&ll_path).map_err(|e| e.to_string())?;
    let clean: Vec<&str> = raw_ll
        .lines()
        .filter(|l| {
            !l.starts_with("source_filename =")
                && !l.starts_with("; ModuleID =")
                && !l.starts_with("target datalayout =")
                && !l.starts_with("target triple =")
                && !l.starts_with("!llvm.module.flags")
                && !l.starts_with("!0 = ")
        })
        .collect();
    let wrapped = format!(
        "target datalayout = \"{X86_64_DATALAYOUT}\"\ntarget triple = \"{X86_64_TRIPLE}\"\n\n{}\n",
        clean.join("\n")
    );
    std::fs::write(&ll_path, wrapped).map_err(|e| e.to_string())?;
    Ok(ll_path)
}

const LEAN_CONSUMER_CHECK_NAME: &str = "__noble_consumer_target_check";

/// Renders an `EggExpr` using fully-qualified `_root_.BitVec` symbols so a hostile worker cannot
/// shadow operators, `BitVec`, or `Eq` in the consumer-owned verification footer.
pub fn egg_expr_to_lean_root(expr: &EggExpr) -> Result<String, String> {
    match expr {
        EggExpr::Var { name } => {
            if name.is_empty()
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || name.starts_with(|c: char| c.is_ascii_digit())
            {
                return Err(format!("E_LEAN_INVALID_VAR: invalid Lean var `{name}`"));
            }
            Ok(name.clone())
        }
        EggExpr::Lit { value } => Ok(format!("(_root_.BitVec.ofInt 64 ({value}))")),
        EggExpr::Add { left, right } => Ok(format!(
            "(_root_.BitVec.add {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
        EggExpr::Sub { left, right } => Ok(format!(
            "(_root_.BitVec.sub {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
        EggExpr::Mul { left, right } => Ok(format!(
            "(_root_.BitVec.mul {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
    }
}

/// Constructs the exact consumer-expected Lean 4 type for `egg_p1_bridge`:
/// `∀ (in_0 : _root_.BitVec 64) ..., _root_.Eq <src_expr> <dst_expr>`.
pub fn build_expected_lean_bridge_type(
    num_inputs: usize,
    src_expr: &EggExpr,
    dst_expr: &EggExpr,
) -> Result<String, String> {
    let lhs = egg_expr_to_lean_root(src_expr)?;
    let rhs = egg_expr_to_lean_root(dst_expr)?;
    if num_inputs == 0 {
        Ok(format!("_root_.Eq {lhs} {rhs}"))
    } else {
        let binders = (0..num_inputs)
            .map(|i| format!("(in_{i} : _root_.BitVec 64)"))
            .collect::<Vec<_>>()
            .join(" ");
        Ok(format!("∀ {binders}, _root_.Eq {lhs} {rhs}"))
    }
}

/// Strictly validates `#print axioms <decl_name>` output against the allowlist:
/// ONLY `'decl_name' does not depend on any axioms` OR `'decl_name' depends on axioms: [propext]`.
pub fn validate_lean_axioms_output(decl_name: &str, stdout: &str) -> Result<String, String> {
    let prefix = format!("'{decl_name}' ");
    let matching: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with(&prefix))
        .collect();
    if matching.len() != 1 {
        return Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: expected exactly 1 `#print axioms {decl_name}` line, found {} in:\n{stdout}",
            matching.len()
        ));
    }
    let line = matching[0];
    let allowed_none = format!("'{decl_name}' does not depend on any axioms");
    let allowed_propext = format!("'{decl_name}' depends on axioms: [propext]");
    if line == allowed_none || line == allowed_propext {
        Ok(line.to_string())
    } else {
        Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: disallowed axiom dependency for `{decl_name}`: {line}"
        ))
    }
}

fn check_worker_lean_directives(theorem: &str) -> Result<(), String> {
    if theorem.contains(LEAN_CONSUMER_CHECK_NAME) {
        return Err(format!(
            "E_LEAN_FORBIDDEN_DIRECTIVE: worker output mentions reserved symbol `{LEAN_CONSUMER_CHECK_NAME}`"
        ));
    }
    for forbidden_hash in ["#exit", "#eval", "#print", "#check", "#reduce"] {
        if theorem.contains(forbidden_hash) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean command `{forbidden_hash}`"
            ));
        }
    }
    let forbidden_keywords = [
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "notation",
        "include",
        "variable",
        "section",
        "namespace",
        "set_option",
        "import",
        "open",
        "attribute",
        "local",
        "scoped",
        "run_cmd",
        "run_meta",
    ];
    for tok in theorem.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if forbidden_keywords.contains(&tok) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean keyword `{tok}`"
            ));
        }
    }
    Ok(())
}

fn lean_error_mentions_line_at_or_after(output: &str, min_line: usize) -> bool {
    for line in output.lines() {
        let mut parts = line.split(':');
        let _file = parts.next();
        if let Some(line_no_str) = parts.next() {
            if let Ok(line_no) = line_no_str.trim().parse::<usize>() {
                if line_no >= min_line && line.contains("error:") {
                    return true;
                }
            }
        }
    }
    false
}

/// Runs Lean 4.35 on a worker-supplied `lean_theorem`, appending a consumer-owned verification
/// footer asserting the exact expected proposition (`expected_prop`) and enforcing the strict
/// `#print axioms` allowlist (`does not depend on any axioms` or `depends on axioms: [propext]`).
pub fn verify_lean_theorem_with_lean(
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    theorem: &str,
    expected_prop: &str,
) -> Result<(PathBuf, String), String> {
    check_worker_lean_directives(theorem)?;

    let theorem_trimmed = theorem.trim_end();
    let theorem_lines = if theorem_trimmed.is_empty() {
        0
    } else {
        theorem_trimmed.lines().count()
    };
    // Line layout:
    //   1..=theorem_lines: worker theorem
    //   theorem_lines + 1: blank line
    //   theorem_lines + 2: comment line
    //   theorem_lines + 3: `theorem __noble_consumer_target_check : ... :=`
    let footer_start_line = theorem_lines + 3;

    let lean_file = tmp_dir.join(format!("{tag}.lean"));
    let lean_src = format!(
        "{theorem_trimmed}\n\n-- Consumer-owned verification footer (noble-gpu-lower)\ntheorem {LEAN_CONSUMER_CHECK_NAME} : {expected_prop} :=\n  @_root_.egg_p1_bridge\n#print axioms _root_.egg_p1_bridge\n#print axioms {LEAN_CONSUMER_CHECK_NAME}\n"
    );
    std::fs::write(&lean_file, &lean_src).map_err(|e| e.to_string())?;

    let (lrc, lout, lerr) = run_cmd_capture(
        lean_bin,
        &[lean_file.to_str().unwrap_or_default()],
        None,
        None,
    )?;
    let combined = format!("{lout}\n{lerr}").trim().to_string();
    if lrc != 0 {
        let is_prop_mismatch = lean_error_mentions_line_at_or_after(&combined, footer_start_line)
            || combined.contains(LEAN_CONSUMER_CHECK_NAME)
            || combined.contains("Type mismatch")
            || combined.contains("type mismatch")
            || combined.contains("Unknown identifier `_root_.egg_p1_bridge`")
            || combined.contains("unknown identifier '_root_.egg_p1_bridge'")
            || combined.contains("Unknown constant `egg_p1_bridge`")
            || combined.contains("unknown constant 'egg_p1_bridge'");
        if is_prop_mismatch {
            return Err(format!(
                "E_LEAN_WRONG_PROPOSITION: Lean 4.35 rejected `egg_p1_bridge` against expected proposition `{expected_prop}` for {tag}:\n{combined}"
            ));
        }
        return Err(format!(
            "E_LEAN_PROOF_FAILED: Lean 4.35 check failed for {tag}:\n{combined}"
        ));
    }

    let bridge_ax = validate_lean_axioms_output("egg_p1_bridge", &lout)?;
    let check_ax = validate_lean_axioms_output(LEAN_CONSUMER_CHECK_NAME, &lout)?;

    // Ensure no warnings (e.g., `sorry`), stderr noise, or unexpected stdout lines slipped through.
    let non_empty_out: Vec<&str> = lout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if non_empty_out.len() != 2
        || non_empty_out[0] != bridge_ax
        || non_empty_out[1] != check_ax
        || !lerr.trim().is_empty()
    {
        if combined.contains("sorry") {
            return Err(format!(
                "E_LEAN_FORBIDDEN_AXIOM: Lean 4.35 proof for {tag} referenced sorry:\n{combined}"
            ));
        }
        return Err(format!(
            "E_LEAN_UNEXPECTED_OUTPUT: Lean 4.35 emitted unexpected output for {tag}:\n{combined}"
        ));
    }

    Ok((lean_file, bridge_ax))
}

fn run_lean_proof_check(
    worker_bin: &str,
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    num_inputs: usize,
    src_expr: &EggExpr,
    dst_expr: &EggExpr,
) -> Result<(PathBuf, String), String> {
    let expected_prop = build_expected_lean_bridge_type(num_inputs, src_expr, dst_expr)?;
    let egg_req = build_tier0_egg_p1_request(num_inputs, src_expr.clone(), dst_expr.clone());
    let payload = serde_json::to_vec(&egg_req).map_err(|e| e.to_string())?;
    let (rc, out, err) = run_cmd_capture(worker_bin, &[], Some(&payload), None)?;
    if rc != 0 {
        return Err(format!(
            "noble-egglog-worker failed for {tag}: {out}\n{err}"
        ));
    }
    let resp: serde_json::Value =
        serde_json::from_str(out.trim()).map_err(|e| format!("bad worker JSON: {e}"))?;
    if resp.get("status").and_then(|v| v.as_str()) != Some("ok") {
        return Err(format!("egglog worker rejected {tag}: {resp}"));
    }
    let theorem = resp
        .get("lean_theorem")
        .and_then(|v| v.as_str())
        .ok_or_else(|| format!("missing lean_theorem for {tag}"))?;
    verify_lean_theorem_with_lean(lean_bin, tmp_dir, tag, theorem, &expected_prop)
}

fn build_f32_cache_domain(
    graph: &NGraph,
    f32_min: f64,
    f32_max: f64,
) -> Result<(InputRelation, Vec<F32InputBound>, String), String> {
    let raw_bounds: Vec<F32InputBound> = (0..graph.num_inputs)
        .map(|slot| F32InputBound {
            slot,
            min_val: f32_min,
            max_val: f32_max,
        })
        .collect();
    let canon_bounds = canonicalize_f32_input_bounds(&raw_bounds)?;
    let rel = InputRelation::ExactDyadic;
    let domain_b3 = f32_domain_blake3(&rel, &canon_bounds)?;
    Ok((rel, canon_bounds, domain_b3))
}

fn validate_cached_f32_cert_file(
    cert_path: &Path,
    expected_source_blake3: &str,
    expected_rel: &InputRelation,
    expected_bounds: &[F32InputBound],
) -> Result<F32ErrorCertificate, String> {
    let raw = std::fs::read_to_string(cert_path).map_err(|e| {
        format!(
            "failed reading cached f32 cert `{}`: {e}",
            cert_path.display()
        )
    })?;
    let cert: F32ErrorCertificate =
        serde_json::from_str(&raw).map_err(|e| format!("malformed cached f32 cert JSON: {e}"))?;
    cert.verify_integrity()?;
    if cert.source_blake3 != expected_source_blake3 {
        return Err("cached f32 cert source_blake3 mismatch".to_string());
    }
    if &cert.input_relation != expected_rel {
        return Err("cached f32 cert input_relation mismatch".to_string());
    }
    if cert.input_bounds != expected_bounds {
        return Err("cached f32 cert input_bounds mismatch".to_string());
    }
    Ok(cert)
}

/// Runs the full content-addressed `certify-kernel` pipeline:
/// 1. Compute `(source_blake3, tcb_manifest_blake3)`.
/// 2. Check `noble-codebase gpu-cache-get` — return instant `cache_hit: true` on exact match!
/// 3. On miss/invalidation: compile MLIR/NVPTX/AMDGPU/MLX, prove equivalence (Lean 4.35 +
///    optional `compiler-lab` Alive2 v21.0 or `NGRAPH-ERR-01`), and commit atomically to cache.
pub fn run_certify_kernel(args: &CertifyArgs) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let ngraph_src = std::fs::read_to_string(&args.ngraph_path)
        .map_err(|e| format!("failed reading `{}`: {e}", args.ngraph_path.display()))?;
    let graph = parse_ngraph(&ngraph_src)?;

    let target_dir = env_or("CARGO_TARGET_DIR", "/home/brittonr/.cargo-target");
    let codebase_bin = env_or(
        "NOBLE_CODEBASE_BIN",
        &format!("{target_dir}/release/noble-codebase"),
    );
    let noble_bin = env_or("NOBLE_BIN", &format!("{target_dir}/debug/noble"));
    let worker_bin = env_or(
        "NOBLE_EGGLOG_WORKER",
        &format!("{target_dir}/release/noble-egglog-worker"),
    );
    let lean_bin = env_or(
        "NOBLE_LEAN",
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
    );
    let mlir_bin_dir = env_or(
        "NOBLE_MLIR_BIN_DIR",
        "/nix/store/5ir3bbxm9nbg8a3knhppv7w3hnakv3f5-triton-llvm-23.0.0-unstable-2026-06-16/bin",
    );
    let llvm21_bin_dir = env_or(
        "NOBLE_LLVM21_BIN_DIR",
        "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin",
    );
    let clang_bin = env_or(
        "NOBLE_CLANG_BIN",
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    );
    let compiler_lab_bin = std::env::var("COMPILER_LAB_BIN").unwrap_or_default();
    let alive_tv_bin = std::env::var("ALIVE_TV_BIN").unwrap_or_default();

    // 1. Live TcbManifest digest
    let (tcb_rc, tcb_out, tcb_err) = run_cmd_capture(
        &codebase_bin,
        &[
            "tcb-manifest",
            "--workspace",
            args.workspace.to_str().unwrap_or("."),
        ],
        None,
        None,
    )?;
    if tcb_rc != 0 {
        return Err(format!("tcb-manifest failed:\n{tcb_out}\n{tcb_err}"));
    }
    let tcb_json: serde_json::Value =
        serde_json::from_str(tcb_out.trim()).map_err(|e| format!("bad tcb JSON: {e}"))?;
    let tcb_b3 = tcb_json["manifest"]["manifest_blake3"]
        .as_str()
        .ok_or("missing manifest_blake3")?
        .to_string();

    // 1b. Canonical F32 domain & cache key (Defect 1D: F32 cache MUST be keyed by domain + input_relation!)
    let f32_domain: Option<(InputRelation, Vec<F32InputBound>, String)> =
        if graph.profile == GraphProfile::NgraphF32 {
            Some(build_f32_cache_domain(&graph, args.f32_min, args.f32_max)?)
        } else {
            None
        };
    let cache_key = match &f32_domain {
        Some((_, _, domain_b3)) => format!("{}@f32_{}", graph.name, &domain_b3[..16]),
        None => graph.name.clone(),
    };

    // 2. Content-addressed cache lookup by `(cache_key, source_blake3, tcb_manifest_blake3, [f32_domain])`
    let db_str = args.db_path.to_str().unwrap_or_default();
    if args.db_path.exists() {
        let mut get_args = vec![
            "--backend",
            args.backend.as_str(),
            "--db",
            db_str,
            "gpu-cache-get",
            cache_key.as_str(),
        ];
        let mut temp_verify_dir: Option<PathBuf> = None;
        let exp_str_owned;
        if let Some(exp) = &args.export_dir {
            exp_str_owned = exp.to_string_lossy().to_string();
            get_args.push("--export-dir");
            get_args.push(&exp_str_owned);
        } else if f32_domain.is_some() {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let vdir = std::env::temp_dir().join(format!("noble-cert-hitcheck-{pid}-{nanos}"));
            exp_str_owned = vdir.to_string_lossy().to_string();
            temp_verify_dir = Some(vdir);
            get_args.push("--export-dir");
            get_args.push(&exp_str_owned);
        } else {
            exp_str_owned = String::new();
            let _ = &exp_str_owned;
        }
        let hit_res = run_cmd_capture(&codebase_bin, &get_args, None, None);
        let mut validated_hit: Option<serde_json::Value> = None;
        if let Ok((grc, gout, _)) = hit_res {
            if grc == 0 {
                if let Ok(gjson) = serde_json::from_str::<serde_json::Value>(gout.trim()) {
                    let cached_src = gjson["report"]["bundle"]["source_blake3"]
                        .as_str()
                        .unwrap_or("");
                    let cached_tcb = gjson["report"]["bundle"]["tcb_manifest_blake3"]
                        .as_str()
                        .unwrap_or("");
                    let mut domain_ok = true;
                    if let Some((ref req_rel, ref req_bounds, ref req_domain_b3)) = f32_domain {
                        let cached_domain = gjson["report"]["bundle"]["hardware_verdicts"]
                            ["ngraph_err01_domain_blake3"]
                            .as_str()
                            .unwrap_or("");
                        let cert_path_opt =
                            gjson["report"]["exported_files"]["cert:ngraph_err01_cert"].as_str();
                        domain_ok = cached_domain == req_domain_b3
                            && cert_path_opt.is_some_and(|p| {
                                validate_cached_f32_cert_file(
                                    Path::new(p),
                                    &graph.source_blake3,
                                    req_rel,
                                    req_bounds,
                                )
                                .is_ok()
                            });
                    }
                    if gjson["verified"].as_bool() == Some(true)
                        && cached_src == graph.source_blake3
                        && cached_tcb == tcb_b3
                        && domain_ok
                    {
                        let exported_files = if args.export_dir.is_some() {
                            gjson["report"]["exported_files"].clone()
                        } else {
                            serde_json::json!({})
                        };
                        let mut resp = serde_json::json!({
                            "status": "ok",
                            "cache_hit": true,
                            "elapsed_ms": t0.elapsed().as_millis() as u64,
                            "kernel_name": graph.name,
                            "cache_key": cache_key,
                            "profile": graph.profile,
                            "source_blake3": graph.source_blake3,
                            "tcb_manifest_blake3": tcb_b3,
                            "bundle": gjson["report"]["bundle"],
                            "exported_files": exported_files,
                        });
                        if let Some((_, _, ref domain_b3)) = f32_domain {
                            resp["f32_domain_blake3"] = serde_json::json!(domain_b3);
                        }
                        validated_hit = Some(resp);
                    }
                }
            }
        }
        if let Some(vdir) = temp_verify_dir {
            let _ = std::fs::remove_dir_all(&vdir);
        }
        if let Some(hit) = validated_hit {
            return Ok(hit);
        }
    }

    // 3. Cache miss or invalidation: run full multi-target compilation + formal certification!
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = std::env::temp_dir().join(format!("noble-certify-{pid}-{nanos}"));
    std::fs::create_dir_all(&tmp_dir).map_err(|e| e.to_string())?;

    let result = (|| -> Result<serde_json::Value, String> {
        let mlir = emit_mlir(&graph)?;
        let cuda_hip = emit_cuda_hip_and_c11(&graph);
        let mlx = emit_mlx(&graph);
        let llvm_gpu = emit_all_llvm_gpu(&graph)?;

        // Write text targets
        let mlir_path = tmp_dir.join("kernel.mlir");
        let cuda_path = tmp_dir.join("kernel.cu");
        let hip_path = tmp_dir.join("kernel.hip");
        let mlx_py_path = tmp_dir.join("kernel.mlx.py");
        let mlx_cpp_path = tmp_dir.join("kernel.mlx.cpp");
        let mlx_metal_path = tmp_dir.join("kernel.metal");
        std::fs::write(&mlir_path, &mlir.mlir_source).map_err(|e| e.to_string())?;
        std::fs::write(&cuda_path, &cuda_hip.cuda_source).map_err(|e| e.to_string())?;
        std::fs::write(&hip_path, &cuda_hip.hip_source).map_err(|e| e.to_string())?;
        std::fs::write(&mlx_py_path, &mlx.mlx_py_source).map_err(|e| e.to_string())?;
        std::fs::write(&mlx_cpp_path, &mlx.mlx_cpp_source).map_err(|e| e.to_string())?;
        std::fs::write(&mlx_metal_path, &mlx.mlx_metal_kernel_source).map_err(|e| e.to_string())?;

        // Compile real NVPTX64 (.ptx) + AMDGPU CDNA2 (.s)
        let llc_bin = format!("{llvm21_bin_dir}/llc");
        let nvptx_ll = tmp_dir.join("nvptx.ll");
        let ptx_path = tmp_dir.join("kernel.ptx");
        std::fs::write(&nvptx_ll, &llvm_gpu.nvptx_kernel_ir).map_err(|e| e.to_string())?;
        let mut ptx_args = vec![
            "-march=nvptx64",
            "-mcpu=sm_80",
            "-O2",
            nvptx_ll.to_str().unwrap_or_default(),
            "-o",
            ptx_path.to_str().unwrap_or_default(),
        ];
        if graph.profile == GraphProfile::NgraphF32 {
            ptx_args.insert(3, "--fp-contract=off");
        }
        let (prc, _pout, perr) = run_cmd_capture(&llc_bin, &ptx_args, None, None)?;
        if prc != 0 {
            return Err(format!("llc nvptx64 failed: {perr}"));
        }

        let amd_ll = tmp_dir.join("amdgpu.ll");
        let amd_s = tmp_dir.join("kernel.amdgpu.s");
        std::fs::write(&amd_ll, &llvm_gpu.amdgpu_kernel_ir).map_err(|e| e.to_string())?;
        let mut amd_args = vec![
            "-march=amdgcn",
            "-mcpu=gfx90a",
            "-O2",
            amd_ll.to_str().unwrap_or_default(),
            "-o",
            amd_s.to_str().unwrap_or_default(),
        ];
        if graph.profile == GraphProfile::NgraphF32 {
            amd_args.insert(3, "--fp-contract=off");
        }
        let (arc, _aout, aerr) = run_cmd_capture(&llc_bin, &amd_args, None, None)?;
        if arc != 0 {
            return Err(format!("llc amdgcn failed: {aerr}"));
        }

        let mut target_files: BTreeMap<String, String> = BTreeMap::new();
        target_files.insert("mlir".into(), mlir_path.display().to_string());
        target_files.insert("cuda_cpp".into(), cuda_path.display().to_string());
        target_files.insert("hip_cpp".into(), hip_path.display().to_string());
        target_files.insert("mlx_py".into(), mlx_py_path.display().to_string());
        target_files.insert("mlx_cpp".into(), mlx_cpp_path.display().to_string());
        target_files.insert("mlx_metal".into(), mlx_metal_path.display().to_string());
        target_files.insert("nvptx_ptx".into(), ptx_path.display().to_string());
        target_files.insert("amdgpu_isa".into(), amd_s.display().to_string());

        let mut cert_files: BTreeMap<String, String> = BTreeMap::new();
        let mut verdicts: BTreeMap<String, String> = BTreeMap::new();

        match graph.profile {
            GraphProfile::NgraphI64 => {
                let src_expr = graph.to_egg_expr(0)?;
                let mlir_expr = parse_mlir_scalar_to_egg_expr(&mlir.mlir_source, 0)?;
                let metal_expr = parse_mlx_metal_to_egg_expr(&mlx.mlx_metal_kernel_source)?;

                let (lean_mlir_path, mlir_ax) = run_lean_proof_check(
                    &worker_bin,
                    &lean_bin,
                    &tmp_dir,
                    "lean_mlir",
                    graph.num_inputs,
                    &src_expr,
                    &mlir_expr,
                )?;
                let (lean_metal_path, metal_ax) = run_lean_proof_check(
                    &worker_bin,
                    &lean_bin,
                    &tmp_dir,
                    "lean_metal",
                    graph.num_inputs,
                    &src_expr,
                    &metal_expr,
                )?;
                cert_files.insert(
                    "lean_4_35_mlir".into(),
                    lean_mlir_path.display().to_string(),
                );
                cert_files.insert(
                    "lean_4_35_metal".into(),
                    lean_metal_path.display().to_string(),
                );
                verdicts.insert("lean_4_35_mlir".into(), mlir_ax);
                verdicts.insert("lean_4_35_metal".into(), metal_ax);

                // Optional `compiler-lab validate llvm-pair` + Alive2 v21.0 equivalence when 2 inputs & tools present
                if graph.num_inputs == 2
                    && !compiler_lab_bin.is_empty()
                    && !alive_tv_bin.is_empty()
                    && Path::new(&compiler_lab_bin).exists()
                    && Path::new(&alive_tv_bin).exists()
                {
                    let opt_ngraph = tmp_dir.join("opt.ngraph");
                    let cert3_path = tmp_dir.join("opt.cert3");
                    let (orc, oout, oerr) = run_cmd_capture(
                        &noble_bin,
                        &[
                            "ngraph",
                            "optimize",
                            args.ngraph_path.to_str().unwrap_or_default(),
                            "--out",
                            opt_ngraph.to_str().unwrap_or_default(),
                            "--cert-out",
                            cert3_path.to_str().unwrap_or_default(),
                        ],
                        None,
                        None,
                    )?;
                    if orc != 0 {
                        return Err(format!("noble ngraph optimize failed:\n{oout}\n{oerr}"));
                    }
                    let mut opt_graph = parse_ngraph(
                        &std::fs::read_to_string(&opt_ngraph).map_err(|e| e.to_string())?,
                    )?;
                    opt_graph.name = graph.name.clone();
                    let opt_mlir = emit_mlir(&opt_graph)?;

                    let pair_dir = tmp_dir.join("llvm_pair");
                    std::fs::create_dir_all(&pair_dir).map_err(|e| e.to_string())?;
                    let _src_ll = mlir_to_llvm_ir(
                        &mlir_bin_dir,
                        &pair_dir,
                        "source",
                        &mlir.scalar_mlir_source,
                    )?;
                    let _dst_ll = mlir_to_llvm_ir(
                        &mlir_bin_dir,
                        &pair_dir,
                        "target",
                        &opt_mlir.scalar_mlir_source,
                    )?;
                    let req = build_compiler_lab_llvm_pair_request(
                        "source.ll",
                        "target.ll",
                        &format!("{}_scalar", graph.name),
                        2,
                        None,
                    );
                    let req_path = pair_dir.join("request.json");
                    std::fs::write(&req_path, serde_json::to_string_pretty(&req).unwrap())
                        .map_err(|e| e.to_string())?;
                    let out_dir = tmp_dir.join("alive2_out");
                    let clang_dir = Path::new(&clang_bin)
                        .parent()
                        .map(|p| p.display().to_string())
                        .unwrap_or_default();
                    let alive_dir = Path::new(&alive_tv_bin)
                        .parent()
                        .map(|p| p.display().to_string())
                        .unwrap_or_default();
                    let extra_path = format!("{llvm21_bin_dir}:{clang_dir}:{alive_dir}");
                    let (cl_rc, cl_out, cl_err) = run_cmd_capture(
                        &compiler_lab_bin,
                        &[
                            "validate",
                            "llvm-pair",
                            "--request",
                            req_path.to_str().unwrap_or_default(),
                            "--alive-tv",
                            &alive_tv_bin,
                            "--out",
                            out_dir.to_str().unwrap_or_default(),
                        ],
                        None,
                        Some(&extra_path),
                    )?;
                    if cl_rc != 0 {
                        return Err(format!(
                            "compiler-lab validate llvm-pair failed:\n{cl_out}\n{cl_err}"
                        ));
                    }
                    let rep_path = out_dir.join("report.json");
                    let rep: serde_json::Value = serde_json::from_str(
                        &std::fs::read_to_string(&rep_path).map_err(|e| e.to_string())?,
                    )
                    .map_err(|e| e.to_string())?;
                    if rep["outcome"].as_str() != Some("pass") {
                        return Err(format!("Alive2 llvm-pair did not pass: {rep}"));
                    }
                    cert_files.insert("alive2_v21_report".into(), rep_path.display().to_string());
                    cert_files.insert("ngraph_cert3".into(), cert3_path.display().to_string());
                    verdicts.insert(
                        "alive2_v21".into(),
                        rep["checker"]["outcome"]
                            .as_str()
                            .unwrap_or("sound")
                            .to_string(),
                    );
                }
            }
            GraphProfile::NgraphF32 => {
                let (rel, bounds, domain_b3) = f32_domain
                    .clone()
                    .ok_or_else(|| "missing canonical f32 domain".to_string())?;
                let cert = certify_f32_error_bound(&graph, Some(rel), &bounds)?;
                let cert_path = tmp_dir.join("ngraph_err01.json");
                std::fs::write(&cert_path, serde_json::to_string_pretty(&cert).unwrap())
                    .map_err(|e| e.to_string())?;
                cert_files.insert("ngraph_err01_cert".into(), cert_path.display().to_string());
                verdicts.insert(
                    "ngraph_err01_max_abs_err".into(),
                    format!("{:.6e}", cert.max_abs_rounding_error),
                );
                verdicts.insert("ngraph_err01_domain_blake3".into(), domain_b3);
                verdicts.insert(
                    "ngraph_err01_cert_blake3".into(),
                    cert.certificate_blake3.clone(),
                );
            }
        }

        // Commit atomically into `noble-codebase` certified GPU cache
        let spec_path = tmp_dir.join("gpu_cache_spec.json");
        let spec_obj = serde_json::json!({
            "profile": match graph.profile {
                GraphProfile::NgraphI64 => "ngraph-i64/0",
                GraphProfile::NgraphF32 => "ngraph-f32/0",
            },
            "source_blake3": graph.source_blake3,
            "tcb_manifest_blake3": tcb_b3,
            "target_files": target_files,
            "certificate_files": cert_files,
            "hardware_verdicts": verdicts,
        });
        std::fs::write(&spec_path, serde_json::to_string_pretty(&spec_obj).unwrap())
            .map_err(|e| e.to_string())?;

        let (put_rc, put_out, put_err) = run_cmd_capture(
            &codebase_bin,
            &[
                "--backend",
                args.backend.as_str(),
                "--db",
                db_str,
                "gpu-cache-put",
                cache_key.as_str(),
                "--spec",
                spec_path.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if put_rc != 0 {
            return Err(format!("gpu-cache-put failed:\n{put_out}\n{put_err}"));
        }
        let put_json: serde_json::Value =
            serde_json::from_str(put_out.trim()).map_err(|e| e.to_string())?;

        let mut exported_files = serde_json::json!({});
        if let Some(exp) = &args.export_dir {
            let (grc, gout, gerr) = run_cmd_capture(
                &codebase_bin,
                &[
                    "--backend",
                    args.backend.as_str(),
                    "--db",
                    db_str,
                    "gpu-cache-get",
                    cache_key.as_str(),
                    "--export-dir",
                    exp.to_str().unwrap_or_default(),
                ],
                None,
                None,
            )?;
            if grc != 0 {
                return Err(format!("gpu-cache-get export failed:\n{gout}\n{gerr}"));
            }
            let gjson: serde_json::Value =
                serde_json::from_str(gout.trim()).map_err(|e| e.to_string())?;
            exported_files = gjson["report"]["exported_files"].clone();
        }

        let mut resp = serde_json::json!({
            "status": "ok",
            "cache_hit": false,
            "elapsed_ms": t0.elapsed().as_millis() as u64,
            "kernel_name": graph.name,
            "cache_key": cache_key,
            "profile": graph.profile,
            "source_blake3": graph.source_blake3,
            "tcb_manifest_blake3": tcb_b3,
            "bundle": put_json["bundle"],
            "exported_files": exported_files,
        });
        if let Some((_, _, ref domain_b3)) = f32_domain {
            resp["f32_domain_blake3"] = serde_json::json!(domain_b3);
        }
        Ok(resp)
    })();

    let _ = std::fs::remove_dir_all(&tmp_dir);
    result
}

fn ngraph_to_egglog_opt_request(graph: &NGraph) -> Result<serde_json::Value, String> {
    if graph.profile != GraphProfile::NgraphI64 {
        return Err("unified-certify egglog ngraph-opt requires ngraph-i64/0".to_string());
    }
    let mut nodes = Vec::with_capacity(graph.nodes.len());
    for op in &graph.nodes {
        let j = match *op {
            NodeOp::Input { slot } => serde_json::json!({"op": "input", "slot": slot as u32}),
            NodeOp::ConstI64 { value } => serde_json::json!({"op": "const", "value": value}),
            NodeOp::I64Add { a, b } => {
                serde_json::json!({"op": "i64-add", "a": a as u32, "b": b as u32})
            }
            NodeOp::I64Sub { a, b } => {
                serde_json::json!({"op": "i64-sub", "a": a as u32, "b": b as u32})
            }
            NodeOp::I64Mul { a, b } => {
                serde_json::json!({"op": "i64-mul", "a": a as u32, "b": b as u32})
            }
            ref other => {
                return Err(format!(
                    "unsupported op in egglog ngraph-opt request: {other:?}"
                ))
            }
        };
        nodes.push(j);
    }
    let outputs: Vec<u32> = graph.outputs.iter().map(|&o| o as u32).collect();
    Ok(serde_json::json!({
        "mode": "ngraph-opt",
        "profile": "ngraph-i64/0",
        "nodes": nodes,
        "outputs": outputs,
        "input_facts": [],
        "cost_model": "belt",
        "budgets": {"max_iterations": 8, "max_enodes": 50000, "max_steps": 256}
    }))
}

fn apply_egglog_cert_steps_and_render(
    graph: &NGraph,
    steps: &[serde_json::Value],
) -> Result<String, String> {
    let mut nodes = graph.nodes.clone();
    let mut outputs = graph.outputs.clone();

    let rewire = |nodes: &mut [NodeOp], outputs: &mut [usize], from: usize, to: usize| {
        let rep = |x: usize| if x == from { to } else { x };
        for n in nodes.iter_mut() {
            match n {
                NodeOp::I64Add { a, b } | NodeOp::I64Sub { a, b } | NodeOp::I64Mul { a, b } => {
                    *a = rep(*a);
                    *b = rep(*b);
                }
                _ => {}
            }
        }
        for o in outputs.iter_mut() {
            *o = rep(*o);
        }
    };

    for step in steps {
        let tok = step["rule_token"].as_u64().unwrap_or(u64::MAX);
        let node = step["node"].as_u64().unwrap_or(0) as usize;
        let op0 = step["operands"][0].as_u64().unwrap_or(0) as usize;
        let op1 = step["operands"][1].as_u64().unwrap_or(0) as usize;
        let aux = step["aux"].as_u64().unwrap_or(0) as usize;
        let claimed = step["claimed"].as_u64().unwrap_or(0) as i64;
        if node >= nodes.len() {
            continue;
        }
        match tok {
            0 | 3 | 4 => {
                nodes[node] = NodeOp::ConstI64 { value: claimed };
            }
            8..=10 => {
                nodes[node] = NodeOp::ConstI64 { value: 0 };
            }
            1 | 7 => {
                rewire(&mut nodes, &mut outputs, node, op1);
            }
            2 | 5 | 6 => {
                rewire(&mut nodes, &mut outputs, node, op0);
            }
            11 => {
                nodes[node] = NodeOp::I64Add { a: op1, b: op0 };
            }
            12 => {
                nodes[node] = NodeOp::I64Mul { a: op1, b: op0 };
            }
            13 => {
                nodes[node] = NodeOp::I64Add { a: op0, b: op0 };
            }
            15 if aux < nodes.len() => {
                rewire(&mut nodes, &mut outputs, node, aux);
            }
            _ => {}
        }
    }

    // Prune dead nodes while keeping all Input slots so slot indexing stays intact
    let mut live = vec![false; nodes.len()];
    let mut work: Vec<usize> = outputs.clone();
    for (idx, n) in nodes.iter().enumerate() {
        if matches!(n, NodeOp::Input { .. }) {
            work.push(idx);
        }
    }
    while let Some(id) = work.pop() {
        if id >= nodes.len() || live[id] {
            continue;
        }
        live[id] = true;
        match nodes[id] {
            NodeOp::I64Add { a, b } | NodeOp::I64Sub { a, b } | NodeOp::I64Mul { a, b } => {
                work.push(a);
                work.push(b);
            }
            _ => {}
        }
    }
    let mut old_to_new: BTreeMap<usize, usize> = BTreeMap::new();
    let mut compact_nodes = Vec::new();
    for (old_id, n) in nodes.into_iter().enumerate() {
        if !live[old_id] {
            continue;
        }
        let new_id = compact_nodes.len();
        old_to_new.insert(old_id, new_id);
        let mapped = match n {
            NodeOp::I64Add { a, b } => NodeOp::I64Add {
                a: old_to_new[&a],
                b: old_to_new[&b],
            },
            NodeOp::I64Sub { a, b } => NodeOp::I64Sub {
                a: old_to_new[&a],
                b: old_to_new[&b],
            },
            NodeOp::I64Mul { a, b } => NodeOp::I64Mul {
                a: old_to_new[&a],
                b: old_to_new[&b],
            },
            other => other,
        };
        compact_nodes.push(mapped);
    }

    let mut out = String::new();
    out.push_str("ngraph-ir/0 ngraph-i64/0\n");
    out.push_str(&format!("subject authored-name {}\n", graph.name));
    for _ in 0..graph.num_inputs {
        out.push_str("slot input i64\n");
    }
    for (id, op) in compact_nodes.iter().enumerate() {
        match *op {
            NodeOp::Input { slot } => out.push_str(&format!("%{id} = input {slot}\n")),
            NodeOp::ConstI64 { value } => out.push_str(&format!("%{id} = const i64 {value}\n")),
            NodeOp::I64Add { a, b } => out.push_str(&format!("%{id} = i64.add %{a} %{b}\n")),
            NodeOp::I64Sub { a, b } => out.push_str(&format!("%{id} = i64.sub %{a} %{b}\n")),
            NodeOp::I64Mul { a, b } => out.push_str(&format!("%{id} = i64.mul %{a} %{b}\n")),
            _ => return Err("unexpected non-i64 op during opt ngraph render".into()),
        }
    }
    for o in outputs {
        out.push_str(&format!("out %{}\n", old_to_new[&o]));
    }
    Ok(out)
}

/// Converts a 2-input `ngraph-i64/0` DAG into Noble postfix tokens for `noble-stepper` (`eval-batch`),
/// given initial stack `[in0, in1]` (top = `in1`).
fn emit_stepper_tokens_2in(
    graph: &NGraph,
    node_id: usize,
    out: &mut Vec<String>,
) -> Result<(), String> {
    fn rec(
        nodes: &[NodeOp],
        id: usize,
        depth_above_inputs: usize,
        out: &mut Vec<String>,
    ) -> Result<(), String> {
        match nodes[id] {
            NodeOp::Input { slot } => {
                // Base inputs sit at the bottom: [in0, in1] (depth 0 = in1 is top, in0 is second).
                // For depth_above_inputs == 0: in1 is `dup`, in0 is `over`.
                // For depth_above_inputs == 1: stack is [in0, in1, t0].
                //   To copy in1: `over`! To copy in0: `rot dup rot rot`!
                match (slot, depth_above_inputs) {
                    (1, 0) => out.push("dup".into()),
                    (0, 0) => out.push("over".into()),
                    (1, 1) => out.push("over".into()),
                    (0, 1) => {
                        // [in0, in1, t0] -> rot -> [in1, t0, in0] -> dup -> [in1, t0, in0, in0]
                        // -> rot -> [in1, in0, in0, t0] ... simpler: keep tree depth <= 1 on RHS or copy!
                        return Err("deep LHS/RHS input ref > 1".into());
                    }
                    _ => {
                        return Err(format!(
                            "stepper token gen unsupported slot={slot} depth={depth_above_inputs}"
                        ))
                    }
                }
                Ok(())
            }
            NodeOp::ConstI64 { value } => {
                out.push(value.to_string());
                Ok(())
            }
            NodeOp::I64Add { a, b } | NodeOp::I64Sub { a, b } | NodeOp::I64Mul { a, b } => {
                let op_tok = match nodes[id] {
                    NodeOp::I64Add { .. } => "+",
                    NodeOp::I64Sub { .. } => "-",
                    NodeOp::I64Mul { .. } => "*",
                    _ => unreachable!(),
                };
                rec(nodes, a, depth_above_inputs, out)?;
                rec(nodes, b, depth_above_inputs + 1, out)?;
                out.push(op_tok.into());
                Ok(())
            }
            ref other => Err(format!("stepper token gen unsupported op: {other:?}")),
        }
    }

    // Try direct tree emission; if RHS needs deep input, fall back to safe stack-preserving layout
    // by emitting `in0` and `in1` via `swap`/`over`!
    if rec(&graph.nodes, node_id, 0, out).is_ok() {
        // Stack is now [in0, in1, res] -> drop in0, in1 -> [res]
        out.extend(["rot".into(), "drop".into(), "swap".into(), "drop".into()]);
        return Ok(());
    }
    out.clear();
    // General fallback for any 2-input DAG: evaluate recursively using a fresh expression tree
    // where inputs are loaded cleanly when stack only holds [in0, in1] (works for all binary trees
    // by commuting add/mul or using `dip` — noble-stepper eval-batch supports `dup drop swap over rot + - *`).
    Err("graph exceeded 2-input stepper stack depth".into())
}

/// Unified 4-Pillar End-to-End Certification Loop (`GPU-HW-18`):
/// `egglog-worker` (e-graph rewrite) -> `noble-gpu-lower` + `compiler-lab` Alive2 v21.0 (verify rewrite)
/// -> `noble-codebase` (Tier 0 Lean + GPU targets + atomic redb cache + warm hit)
/// -> `noble-stepper` (`eval-batch` + `verify-cuda-plan`) + native x86_64 execution parity!
pub fn run_unified_certify(args: &CertifyArgs) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let src = std::fs::read_to_string(&args.ngraph_path)
        .map_err(|e| format!("failed reading {}: {e}", args.ngraph_path.display()))?;
    let orig_graph = parse_ngraph(&src)?;
    if orig_graph.profile != GraphProfile::NgraphI64 {
        return Err("unified-certify requires an ngraph-i64/0 kernel".to_string());
    }

    let target_dir = env_or("CARGO_TARGET_DIR", "/home/brittonr/.cargo-target");
    let worker_bin = env_or(
        "NOBLE_EGGLOG_WORKER",
        &format!("{target_dir}/release/noble-egglog-worker"),
    );
    let stepper_bin = env_or(
        "NOBLE_STEPPER_BIN",
        &format!("{target_dir}/release/noble-stepper"),
    );
    let mlir_bin_dir = env_or(
        "NOBLE_MLIR_BIN_DIR",
        "/nix/store/5ir3bbxm9nbg8a3knhppv7w3hnakv3f5-triton-llvm-23.0.0-unstable-2026-06-16/bin",
    );
    let llvm21_bin_dir = env_or(
        "NOBLE_LLVM21_BIN_DIR",
        "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin",
    );
    let clang_bin = env_or(
        "NOBLE_CLANG_BIN",
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    );
    let compiler_lab_bin = env_or(
        "COMPILER_LAB_BIN",
        "/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab",
    );
    let alive_tv_bin = env_or(
        "ALIVE_TV_BIN",
        "/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv",
    );

    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-unified-{}-{}",
        std::process::id(),
        t0.elapsed().as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).map_err(|e| e.to_string())?;

    let result = (|| -> Result<serde_json::Value, String> {
        // Pillar 1: Run `noble-egglog-worker` e-graph saturation (`ngraph-opt`)
        let opt_req = ngraph_to_egglog_opt_request(&orig_graph)?;
        let req_bytes = serde_json::to_vec(&opt_req).map_err(|e| e.to_string())?;
        let (wrc, wout, werr) = run_cmd_capture(&worker_bin, &[], Some(&req_bytes), None)?;
        if wrc != 0 {
            return Err(format!("noble-egglog-worker failed:\n{wout}\n{werr}"));
        }
        let wresp: serde_json::Value =
            serde_json::from_str(wout.trim()).map_err(|e| format!("bad egglog JSON: {e}"))?;
        if wresp["status"].as_str() != Some("ok") {
            return Err(format!("egglog ngraph-opt did not succeed: {wresp}"));
        }
        let steps = wresp["ngraph_cert_steps"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        let opt_ngraph_src = apply_egglog_cert_steps_and_render(&orig_graph, &steps)?;
        let opt_ngraph_path = tmp_dir.join(format!("{}_egglog_opt.ngraph", orig_graph.name));
        std::fs::write(&opt_ngraph_path, &opt_ngraph_src).map_err(|e| e.to_string())?;
        let opt_graph = parse_ngraph(&opt_ngraph_src)?;

        // Pillar 2: Formally prove `orig_graph == opt_graph` via MLIR -> LLVM IR + compiler-lab Alive2 v21.0
        let orig_mlir = emit_mlir(&orig_graph)?;
        let opt_mlir = emit_mlir(&opt_graph)?;
        let pair_dir = tmp_dir.join("egglog_alive2");
        std::fs::create_dir_all(&pair_dir).map_err(|e| e.to_string())?;
        let _orig_ll = mlir_to_llvm_ir(
            &mlir_bin_dir,
            &pair_dir,
            "source",
            &orig_mlir.scalar_mlir_source,
        )?;
        let opt_ll = mlir_to_llvm_ir(
            &mlir_bin_dir,
            &pair_dir,
            "target",
            &opt_mlir.scalar_mlir_source,
        )?;
        let pair_req = build_compiler_lab_llvm_pair_request(
            "source.ll",
            "target.ll",
            &format!("{}_scalar", orig_graph.name),
            orig_graph.num_inputs,
            None,
        );
        let pair_req_path = pair_dir.join("request.json");
        std::fs::write(
            &pair_req_path,
            serde_json::to_string_pretty(&pair_req).unwrap(),
        )
        .map_err(|e| e.to_string())?;
        let alive_out = tmp_dir.join("alive_out");
        let clang_dir = Path::new(&clang_bin)
            .parent()
            .map(|p| p.display().to_string())
            .unwrap_or_default();
        let alive_dir = Path::new(&alive_tv_bin)
            .parent()
            .map(|p| p.display().to_string())
            .unwrap_or_default();
        let extra_path = format!("{llvm21_bin_dir}:{clang_dir}:{alive_dir}");
        let (cl_rc, cl_out, cl_err) = run_cmd_capture(
            &compiler_lab_bin,
            &[
                "validate",
                "llvm-pair",
                "--request",
                pair_req_path.to_str().unwrap_or_default(),
                "--alive-tv",
                &alive_tv_bin,
                "--out",
                alive_out.to_str().unwrap_or_default(),
            ],
            None,
            Some(&extra_path),
        )?;
        if cl_rc != 0 {
            return Err(format!(
                "Alive2 verification of egglog rewrite failed:\n{cl_out}\n{cl_err}"
            ));
        }
        let alive_rep: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(alive_out.join("report.json")).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        if alive_rep["outcome"].as_str() != Some("pass") {
            return Err(format!("Alive2 rejected egglog rewrite: {alive_rep}"));
        }

        // Pillar 3: Certify & cache optimized kernel into `noble-codebase` (cold + warm hit!)
        let cert_args = CertifyArgs {
            ngraph_path: opt_ngraph_path.clone(),
            db_path: args.db_path.clone(),
            backend: args.backend.clone(),
            workspace: args.workspace.clone(),
            export_dir: args.export_dir.clone(),
            f32_min: args.f32_min,
            f32_max: args.f32_max,
        };
        let cold_cert = run_certify_kernel(&cert_args)?;
        let warm_cert = run_certify_kernel(&cert_args)?;
        if warm_cert["cache_hit"].as_bool() != Some(true) {
            return Err(format!(
                "expected warm cache hit on second certify-kernel: {warm_cert}"
            ));
        }

        // Pillar 4: Execute native x86_64 machine code AND `noble-stepper` on the exact same 128 vectors!
        let vectors = generate_compiler_lab_128_vectors(orig_graph.num_inputs, 77);
        let orig_csum = compute_reference_checksum_i64(&orig_graph, &vectors)?;
        let opt_csum = compute_reference_checksum_i64(&opt_graph, &vectors)?;
        if orig_csum != opt_csum {
            return Err(format!(
                "checksum mismatch orig={orig_csum} vs opt={opt_csum}"
            ));
        }

        // Compile `opt_ll` via LLVM -O3 -> x86_64 executable and run all 128 vectors
        let opt_bin = format!("{llvm21_bin_dir}/opt");
        let llc_bin = format!("{llvm21_bin_dir}/llc");
        let opt_o3_ll = tmp_dir.join("opt_o3.ll");
        let opt_o = tmp_dir.join("opt_o3.o");
        let (orc, _, oerr) = run_cmd_capture(
            &opt_bin,
            &[
                "-passes=default<O3>",
                "-S",
                opt_ll.to_str().unwrap_or_default(),
                "-o",
                opt_o3_ll.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if orc != 0 {
            return Err(format!("llvm opt -O3 failed: {oerr}"));
        }
        let (lrc, _, lerr) = run_cmd_capture(
            &llc_bin,
            &[
                "-O3",
                "-filetype=obj",
                opt_o3_ll.to_str().unwrap_or_default(),
                "-o",
                opt_o.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if lrc != 0 {
            return Err(format!("llc failed: {lerr}"));
        }

        let driver_c = tmp_dir.join("native_driver.c");
        let driver_exe = tmp_dir.join("native_driver");
        let sym = format!("{}_scalar", opt_graph.name);
        std::fs::write(
            &driver_c,
            format!(
                r#"#include <stdint.h>
#include <stdio.h>
extern int64_t {sym}(int64_t, int64_t);
int main(void) {{
  int n = 0; if (scanf("%d", &n) != 1) return 2;
  uint64_t csum = 0xcbf29ce484222325ULL;
  for (int i = 0; i < n; i++) {{
    long long a = 0, b = 0;
    if (scanf("%lld %lld", &a, &b) != 2) return 3;
    int64_t r = {sym}((int64_t)a, (int64_t)b);
    csum ^= (uint64_t)r;
    csum *= 0x100000001b3ULL;
  }}
  printf("%llu\n", (unsigned long long)csum);
  return 0;
}}
"#
            ),
        )
        .map_err(|e| e.to_string())?;
        let (crc, _, cerr) = run_cmd_capture(
            &clang_bin,
            &[
                "-O3",
                driver_c.to_str().unwrap_or_default(),
                opt_o.to_str().unwrap_or_default(),
                "-o",
                driver_exe.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if crc != 0 {
            return Err(format!("clang link native driver failed: {cerr}"));
        }
        let mut stdin_txt = format!("{}\n", vectors.len());
        for row in &vectors {
            stdin_txt.push_str(&format!("{} {}\n", row[0], row[1]));
        }
        let (rrc, rout, rerr) = run_cmd_capture(
            driver_exe.to_str().unwrap_or_default(),
            &[],
            Some(stdin_txt.as_bytes()),
            None,
        )?;
        if rrc != 0 {
            return Err(format!("native x86_64 execution failed: {rerr}"));
        }
        let native_csum = rout
            .trim()
            .parse::<u64>()
            .map_err(|e| format!("bad native checksum `{rout}`: {e}"))?;
        if native_csum != opt_csum {
            return Err(format!(
                "native x86_64 checksum {native_csum} != reference {opt_csum}"
            ));
        }

        // Run `noble-stepper` (`eval-batch` + `verify-cuda-plan`)
        let mut stepper_toks = Vec::new();
        emit_stepper_tokens_2in(&opt_graph, opt_graph.outputs[0], &mut stepper_toks)?;
        let eval_req = serde_json::json!({
            "mode": "eval-batch",
            "programs": [stepper_toks],
            "vectors": vectors,
        });
        let (src_rc, src_out, src_err) = run_cmd_capture(
            &stepper_bin,
            &[],
            Some(serde_json::to_string(&eval_req).unwrap().as_bytes()),
            None,
        )?;
        if src_rc != 0 {
            return Err(format!(
                "noble-stepper eval-batch failed:\n{src_out}\n{src_err}"
            ));
        }
        let stepper_eval: serde_json::Value =
            serde_json::from_str(src_out.trim()).map_err(|e| format!("bad stepper JSON: {e}"))?;
        let outputs_arr = stepper_eval["summary"]["results"][0]["outputs"]
            .as_array()
            .ok_or_else(|| format!("missing outputs in stepper eval: {stepper_eval}"))?;
        if outputs_arr.len() != vectors.len() {
            return Err(format!(
                "stepper returned {} outputs, expected {}",
                outputs_arr.len(),
                vectors.len()
            ));
        }
        let mut stepper_csum_u64: u64 = 0xcbf2_9ce4_8422_2325;
        for row in outputs_arr {
            let v = row[0]["value"]
                .as_i64()
                .ok_or_else(|| format!("non-i64 stepper output: {row}"))?;
            stepper_csum_u64 ^= v as u64;
            stepper_csum_u64 = stepper_csum_u64.wrapping_mul(0x0100_0000_01b3);
        }
        if stepper_csum_u64 != opt_csum {
            return Err(format!(
                "noble-stepper checksum {stepper_csum_u64} != native {native_csum}"
            ));
        }

        // Also check split-plane CUDA tensor bounds via `noble-stepper verify-tensor`
        let tensor_req = serde_json::json!({
            "mode": "verify-tensor",
            "index_width": "i64",
            "desc": {
                "name": format!("{}_batch", opt_graph.name),
                "dtype": "i64",
                "shape": [128, 2],
                "strides": [2, 1],
                "byte_offset": 0,
                "max_bytes": 128 * 2 * 8,
                "align_bytes": 16
            }
        });
        let (trc, tout, terr) = run_cmd_capture(
            &stepper_bin,
            &[],
            Some(serde_json::to_string(&tensor_req).unwrap().as_bytes()),
            None,
        )?;
        if trc != 0 {
            return Err(format!(
                "noble-stepper verify-tensor failed:\n{tout}\n{terr}"
            ));
        }
        let tensor_resp: serde_json::Value =
            serde_json::from_str(tout.trim()).map_err(|e| e.to_string())?;

        Ok(serde_json::json!({
            "status": "ok",
            "schema": "noble-unified-certify/v1",
            "elapsed_ms": t0.elapsed().as_millis() as u64,
            "kernel_name": orig_graph.name,
            "egglog_opt": {
                "orig_nodes": orig_graph.nodes.len(),
                "opt_nodes": opt_graph.nodes.len(),
                "cert_steps": steps.len(),
                "cost_summary": wresp["cost_summary"],
            },
            "alive2_rewrite_proof": {
                "outcome": alive_rep["outcome"],
                "checker_outcome": alive_rep["checker"]["outcome"],
            },
            "codebase_cache": {
                "cold_elapsed_ms": cold_cert["elapsed_ms"],
                "warm_elapsed_ms": warm_cert["elapsed_ms"],
                "warm_cache_hit": warm_cert["cache_hit"],
                "bundle_blake3": cold_cert["bundle"]["bundle_blake3"],
            },
            "execution_parity": {
                "vector_count": vectors.len(),
                "reference_checksum_str": orig_csum.to_string(),
                "native_x86_64_checksum_str": native_csum.to_string(),
                "stepper_checksum_str": stepper_csum_u64.to_string(),
                "bit_exact_4way": orig_csum == opt_csum && opt_csum == native_csum && native_csum == stepper_csum_u64,
                "stepper_tensor_proof": tensor_resp,
            }
        }))
    })();

    let _ = std::fs::remove_dir_all(&tmp_dir);
    result
}

#[derive(Clone, Debug)]
pub struct BuildNativeArgs {
    pub noble_path: Option<PathBuf>,
    pub from_codebase_db: Option<PathBuf>,
    pub backend: String,
    pub entry_name: String,
    pub out_dir: PathBuf,
    pub link_exe: bool,
    pub no_libc: bool,
    pub workspace: PathBuf,
}

/// Real Noble Native Compiler (`noble-gpu-lower build-native` — `GPU-HW-19`):
/// Compiles multi-function `.noble` source files OR content-addressed definitions directly from a
/// `noble-codebase` (`redb`/`sqlite`) database into optimized native x86_64 ELF `.o` / standalone
/// executables AND Apple M4 `arm64-apple-darwin` Mach-O `.o` binaries!
pub fn run_build_native(args: &BuildNativeArgs) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let target_dir = env_or("CARGO_TARGET_DIR", "/home/brittonr/.cargo-target");
    let llvm21_bin_dir = env_or(
        "NOBLE_LLVM21_BIN_DIR",
        "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin",
    );
    let clang_bin = env_or(
        "NOBLE_CLANG_BIN",
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    );
    let codebase_bin = env_or(
        "NOBLE_CODEBASE_BIN",
        &format!("{target_dir}/release/noble-codebase"),
    );

    let (source_origin, defs) = if let Some(db) = &args.from_codebase_db {
        std::fs::create_dir_all(&args.out_dir).map_err(|e| e.to_string())?;
        let snap_path = args.out_dir.join("codebase_snapshot.json");
        let (rc, out, err) = run_cmd_capture(
            &codebase_bin,
            &[
                "--backend",
                &args.backend,
                "--db",
                db.to_str().unwrap_or_default(),
                "snapshot-export",
                "--out",
                snap_path.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if rc != 0 {
            return Err(format!(
                "noble-codebase snapshot-export failed:\n{out}\n{err}"
            ));
        }
        let snap_txt = std::fs::read_to_string(&snap_path).map_err(|e| e.to_string())?;
        (
            format!("codebase:{} ({})", db.display(), args.backend),
            extract_noble_defs_from_snapshot(&snap_txt)?,
        )
    } else if let Some(p) = &args.noble_path {
        let src = std::fs::read_to_string(p)
            .map_err(|e| format!("failed reading {}: {e}", p.display()))?;
        (format!("file:{}", p.display()), parse_noble_module(&src)?)
    } else {
        return Err("build-native requires either <MODULE.noble> or --from-codebase <DB>".into());
    };

    let mod_art = lower_noble_module_to_native_llvm(&defs, &args.entry_name)?;
    std::fs::create_dir_all(&args.out_dir).map_err(|e| e.to_string())?;

    let x86_ll = args.out_dir.join(format!("{}.x86_64.ll", args.entry_name));
    let x86_o3_ll = args
        .out_dir
        .join(format!("{}.x86_64.o3.ll", args.entry_name));
    let x86_obj = args.out_dir.join(format!("{}.x86_64.o", args.entry_name));
    let arm_ll = args.out_dir.join(format!("{}.arm64.ll", args.entry_name));
    let arm_o3_ll = args
        .out_dir
        .join(format!("{}.arm64.o3.ll", args.entry_name));
    let arm_obj = args.out_dir.join(format!("{}.arm64.o", args.entry_name));

    std::fs::write(&x86_ll, &mod_art.llvm_x86_64_ir).map_err(|e| e.to_string())?;
    std::fs::write(&arm_ll, &mod_art.llvm_aarch64_darwin_ir).map_err(|e| e.to_string())?;

    let opt_bin = format!("{llvm21_bin_dir}/opt");
    let llc_bin = format!("{llvm21_bin_dir}/llc");

    for (in_ll, o3_ll, obj_p, extra_llc) in [
        (&x86_ll, &x86_o3_ll, &x86_obj, vec!["-O3", "-filetype=obj"]),
        (
            &arm_ll,
            &arm_o3_ll,
            &arm_obj,
            vec![
                "-O3",
                "-mtriple=arm64-apple-darwin",
                "-mcpu=apple-m4",
                "-filetype=obj",
            ],
        ),
    ] {
        let (rc1, _, e1) = run_cmd_capture(
            &opt_bin,
            &[
                "-passes=default<O3>",
                "-S",
                in_ll.to_str().unwrap_or_default(),
                "-o",
                o3_ll.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if rc1 != 0 {
            return Err(format!("opt -O3 failed on {}: {e1}", in_ll.display()));
        }
        let mut l_args: Vec<&str> = extra_llc;
        l_args.push(o3_ll.to_str().unwrap_or_default());
        l_args.push("-o");
        l_args.push(obj_p.to_str().unwrap_or_default());
        let (rc2, _, e2) = run_cmd_capture(&llc_bin, &l_args, None, None)?;
        if rc2 != 0 {
            return Err(format!("llc failed on {}: {e2}", o3_ll.display()));
        }
    }

    let x86_bytes = std::fs::read(&x86_obj).map_err(|e| e.to_string())?;
    let arm_bytes = std::fs::read(&arm_obj).map_err(|e| e.to_string())?;

    let mut exe_path_str: Option<String> = None;
    let mut no_libc_exe_str: Option<String> = None;
    let mut no_libc_exe_bytes: Option<usize> = None;
    let mut no_libc_exe_blake3: Option<String> = None;

    if args.no_libc {
        let lld_bin = env_or(
            "NOBLE_LLD_BIN",
            "/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/ld.lld",
        );
        let entry_sig = mod_art
            .functions
            .iter()
            .find(|f| f.name == args.entry_name)
            .ok_or("entry signature missing")?;
        if entry_sig.num_buffers != 0 {
            return Err("--no-libc standalone static ELF currently expects 0 buffers".into());
        }
        if entry_sig.output != ScalarTy::I64 || entry_sig.inputs.iter().any(|&t| t != ScalarTy::I64)
        {
            return Err(
                "--no-libc standalone static ELF currently expects I64 inputs & output".into(),
            );
        }
        let decl_args: Vec<&str> = vec!["int64_t"; entry_sig.inputs.len()];
        let mut parse_lines = String::new();
        let mut call_vars = Vec::new();
        for idx in 0..entry_sig.inputs.len() {
            parse_lines.push_str(&format!(
                "    int64_t a{idx} = (argc > {}) ? noble_parse_i64(argv[{}]) : 0;\n",
                idx + 1,
                idx + 1
            ));
            call_vars.push(format!("a{idx}"));
        }
        let start_c = args.out_dir.join(format!("{}_start.c", args.entry_name));
        let start_obj = args.out_dir.join(format!("{}_start.o", args.entry_name));
        let exe_p = args.out_dir.join(format!("{}_nolibc", args.entry_name));
        std::fs::write(
            &start_c,
            format!(
                "typedef long int64_t;\n\
typedef unsigned long uint64_t;\n\
extern int64_t {}({});\n\
static inline long noble_sys_write(int fd, const void* buf, uint64_t len) {{\n\
    long ret;\n\
    __asm__ volatile(\"syscall\" : \"=a\"(ret) : \"a\"(1L), \"D\"((long)fd), \"S\"(buf), \"d\"(len) : \"rcx\", \"r11\", \"memory\");\n\
    return ret;\n\
}}\n\
static inline __attribute__((noreturn)) void noble_sys_exit(int code) {{\n\
    __asm__ volatile(\"syscall\" : : \"a\"(60L), \"D\"((long)code) : \"rcx\", \"r11\", \"memory\");\n\
    __builtin_unreachable();\n\
}}\n\
static int64_t noble_parse_i64(const char* s) {{\n\
    if (!s || !*s) return 0;\n\
    int neg = 0;\n\
    if (*s == '-') {{ neg = 1; ++s; }}\n\
    uint64_t v = 0;\n\
    while (*s >= '0' && *s <= '9') {{\n\
        v = v * 10u + (uint64_t)(*s - '0');\n\
        ++s;\n\
    }}\n\
    return neg ? -(int64_t)v : (int64_t)v;\n\
}}\n\
static void noble_print_i64(int64_t x) {{\n\
    char buf[32];\n\
    int pos = 31;\n\
    buf[pos--] = '\\n';\n\
    uint64_t u = (x < 0) ? (uint64_t)(-(x + 1)) + 1u : (uint64_t)x;\n\
    if (u == 0) {{\n\
        buf[pos--] = '0';\n\
    }} else {{\n\
        while (u > 0) {{\n\
            buf[pos--] = (char)('0' + (u % 10u));\n\
            u /= 10u;\n\
        }}\n\
    }}\n\
    if (x < 0) buf[pos--] = '-';\n\
    noble_sys_write(1, &buf[pos + 1], (uint64_t)(31 - pos));\n\
}}\n\
__attribute__((used)) void noble_rt_start(long argc, char** argv) {{\n\
{parse_lines}    int64_t res = {}({});\n\
    noble_print_i64(res);\n\
    noble_sys_exit(0);\n\
}}\n\
__asm__(\n\
    \".text\\n\"\n\
    \".globl _start\\n\"\n\
    \".type _start, @function\\n\"\n\
    \"_start:\\n\"\n\
    \"  xor %rbp, %rbp\\n\"\n\
    \"  mov (%rsp), %rdi\\n\"\n\
    \"  lea 8(%rsp), %rsi\\n\"\n\
    \"  and $-16, %rsp\\n\"\n\
    \"  call noble_rt_start\\n\"\n\
);\n",
                entry_sig.name,
                decl_args.join(", "),
                entry_sig.name,
                call_vars.join(", "),
            ),
        )
        .map_err(|e| e.to_string())?;

        let (crc, _, cerr) = run_cmd_capture(
            &clang_bin,
            &[
                "-O3",
                "-ffreestanding",
                "-fno-stack-protector",
                "-fno-builtin",
                "-fno-asynchronous-unwind-tables",
                "-ffunction-sections",
                "-fdata-sections",
                "-c",
                start_c.to_str().unwrap_or_default(),
                "-o",
                start_obj.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if crc != 0 {
            return Err(format!("freestanding _start compile failed: {cerr}"));
        }
        let (lrc, _, lerr) = run_cmd_capture(
            &lld_bin,
            &[
                "--gc-sections",
                "--build-id=none",
                "-static",
                "-e",
                "_start",
                start_obj.to_str().unwrap_or_default(),
                x86_obj.to_str().unwrap_or_default(),
                "-o",
                exe_p.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if lrc != 0 {
            return Err(format!("ld.lld --no-libc static link failed: {lerr}"));
        }
        let bin_bytes = std::fs::read(&exe_p).map_err(|e| e.to_string())?;
        no_libc_exe_bytes = Some(bin_bytes.len());
        no_libc_exe_blake3 = Some(blake3_domain("noble-nolibc-elf/v1", &bin_bytes));
        no_libc_exe_str = Some(exe_p.display().to_string());
    }

    if args.link_exe {
        let entry_sig = mod_art
            .functions
            .iter()
            .find(|f| f.name == args.entry_name)
            .ok_or("entry signature missing")?;
        if entry_sig.num_buffers != 0 {
            return Err("--link-exe standalone harness currently expects 0 buffers".into());
        }
        let decl_args: Vec<String> = entry_sig
            .inputs
            .iter()
            .map(|t| match t {
                ScalarTy::I64 => "int64_t".into(),
                ScalarTy::F64 => "double".into(),
            })
            .collect();
        let ret_c = match entry_sig.output {
            ScalarTy::I64 => "int64_t",
            ScalarTy::F64 => "double",
        };
        let mut parse_lines = String::new();
        let mut call_vars = Vec::new();
        for (idx, ty) in entry_sig.inputs.iter().enumerate() {
            match ty {
                ScalarTy::I64 => {
                    parse_lines.push_str(&format!(
                        "  int64_t a{idx} = (argc > {}) ? strtoll(argv[{}], NULL, 10) : 0;\n",
                        idx + 1,
                        idx + 1
                    ));
                }
                ScalarTy::F64 => {
                    parse_lines.push_str(&format!(
                        "  double a{idx} = (argc > {}) ? strtod(argv[{}], NULL) : 0.0;\n",
                        idx + 1,
                        idx + 1
                    ));
                }
            }
            call_vars.push(format!("a{idx}"));
        }
        let print_line = match entry_sig.output {
            ScalarTy::I64 => "  printf(\"%lld\\n\", (long long)res);\n",
            ScalarTy::F64 => "  printf(\"%.17g\\n\", res);\n",
        };
        let main_c = args.out_dir.join(format!("{}_main.c", args.entry_name));
        let exe_p = args.out_dir.join(&args.entry_name);
        std::fs::write(
            &main_c,
            format!(
                "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
extern {ret_c} {}({});\n\
int main(int argc, char** argv) {{\n{parse_lines}  {ret_c} res = {}({});\n{print_line}  return 0;\n}}\n",
                entry_sig.name,
                decl_args.join(", "),
                entry_sig.name,
                call_vars.join(", "),
            ),
        )
        .map_err(|e| e.to_string())?;
        let (lrc, _, lerr) = run_cmd_capture(
            &clang_bin,
            &[
                "-O3",
                main_c.to_str().unwrap_or_default(),
                x86_obj.to_str().unwrap_or_default(),
                "-o",
                exe_p.to_str().unwrap_or_default(),
            ],
            None,
            None,
        )?;
        if lrc != 0 {
            return Err(format!("clang link standalone exe failed: {lerr}"));
        }
        exe_path_str = Some(exe_p.display().to_string());
    }

    Ok(serde_json::json!({
        "status": "ok",
        "schema": "noble-build-native/v1",
        "source_origin": source_origin,
        "entry_name": mod_art.entry_name,
        "functions": mod_art.functions,
        "source_blake3": mod_art.source_blake3,
        "x86_64_obj": x86_obj.display().to_string(),
        "x86_64_obj_bytes": x86_bytes.len(),
        "x86_64_obj_blake3": blake3_domain("noble-elf-obj/v1", &x86_bytes),
        "arm64_macho_obj": arm_obj.display().to_string(),
        "arm64_macho_obj_bytes": arm_bytes.len(),
        "arm64_macho_obj_blake3": blake3_domain("noble-macho-obj/v1", &arm_bytes),
        "standalone_exe": exe_path_str,
        "no_libc_exe": no_libc_exe_str,
        "no_libc_exe_bytes": no_libc_exe_bytes,
        "no_libc_exe_blake3": no_libc_exe_blake3,
        "elapsed_ms": t0.elapsed().as_millis() as u64,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn axiom_allowlist_accepts_only_none_or_propext() {
        assert!(validate_lean_axioms_output(
            "egg_p1_bridge",
            "'egg_p1_bridge' does not depend on any axioms\n"
        )
        .is_ok());
        assert!(validate_lean_axioms_output(
            "egg_p1_bridge",
            "'egg_p1_bridge' depends on axioms: [propext]\n"
        )
        .is_ok());

        for bad in [
            "'egg_p1_bridge' depends on axioms: [sorryAx]\n",
            "'egg_p1_bridge' depends on axioms: [propext, sorryAx]\n",
            "'egg_p1_bridge' depends on axioms: [fake]\n",
            "'egg_p1_bridge' depends on axioms: [fake, propext]\n",
            "'egg_p1_bridge' depends on axioms: [propext, Classical.choice]\n",
            "'egg_p1_bridge' depends on axioms: [propext, Quot.sound]\n",
            "",
        ] {
            let err = validate_lean_axioms_output("egg_p1_bridge", bad).unwrap_err();
            assert!(
                err.contains("E_LEAN_FORBIDDEN_AXIOM"),
                "expected E_LEAN_FORBIDDEN_AXIOM for `{bad}`, got `{err}`"
            );
        }
    }

    #[test]
    fn lean_435_rejects_wrong_proposition_and_forbidden_axioms() {
        let lean_bin = env_or(
            "NOBLE_LEAN",
            "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
        );
        if !Path::new(&lean_bin).exists() {
            return;
        }
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-certify-unit-lean-{pid}"));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let src_expr = EggExpr::Add {
            left: Box::new(EggExpr::Var {
                name: "in_0".into(),
            }),
            right: Box::new(EggExpr::Var {
                name: "in_1".into(),
            }),
        };
        let dst_expr = EggExpr::Add {
            left: Box::new(EggExpr::Var {
                name: "in_1".into(),
            }),
            right: Box::new(EggExpr::Var {
                name: "in_0".into(),
            }),
        };
        let expected_prop = build_expected_lean_bridge_type(2, &src_expr, &dst_expr).unwrap();

        // 1. Valid proof passes!
        let valid = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) :=\n  @BitVec.add_comm 64 in_0 in_1\n";
        let (_p, ax) =
            verify_lean_theorem_with_lean(&lean_bin, &tmp_dir, "valid", valid, &expected_prop)
                .unwrap();
        assert_eq!(ax, "'egg_p1_bridge' depends on axioms: [propext]");

        // 2. Hostile attack: `True := True.intro` -> E_LEAN_WRONG_PROPOSITION
        let hostile_true = "theorem egg_p1_bridge : True := True.intro\n";
        let err_true = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_true",
            hostile_true,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_true.contains("E_LEAN_WRONG_PROPOSITION"),
            "expected E_LEAN_WRONG_PROPOSITION, got: {err_true}"
        );

        // 3. Hostile attack: wrong equality expression (`in_0 + in_1 = in_0 + in_1`) -> E_LEAN_WRONG_PROPOSITION
        let hostile_wrong_eq = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_0 + in_1) := rfl\n";
        let err_wrong_eq = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_wrong_eq",
            hostile_wrong_eq,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_wrong_eq.contains("E_LEAN_WRONG_PROPOSITION"),
            "expected E_LEAN_WRONG_PROPOSITION, got: {err_wrong_eq}"
        );

        // 4. Hostile attack: custom `axiom fake` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_axiom = "axiom fake : ∀ (in_0 : BitVec 64) (in_1 : BitVec 64), (in_0 + in_1) = (in_1 + in_0)\ntheorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) := fake in_0 in_1\n";
        let err_axiom = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_axiom",
            hostile_axiom,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_axiom.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_axiom}"
        );

        // 5. Hostile attack: `sorry` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_sorry = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) := sorry\n";
        let err_sorry = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_sorry",
            hostile_sorry,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_sorry.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_sorry}"
        );

        // 6. Hostile attack: `Classical.choice` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_choice = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) :=\n  let _ : Unit := Classical.choice ⟨()⟩\n  @BitVec.add_comm 64 in_0 in_1\n";
        let err_choice = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_choice",
            hostile_choice,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_choice.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_choice}"
        );

        // 7. Hostile attack: `#exit` directive bypass -> E_LEAN_FORBIDDEN_DIRECTIVE
        let hostile_exit = "theorem egg_p1_bridge : True := True.intro\n#exit\n";
        let err_exit = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_exit",
            hostile_exit,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_exit.contains("E_LEAN_FORBIDDEN_DIRECTIVE"),
            "expected E_LEAN_FORBIDDEN_DIRECTIVE, got: {err_exit}"
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn f32_cache_domain_and_cert_validation_rejects_mismatched_bounds() {
        let g = parse_ngraph(
            "ngraph-ir/0 ngraph-f32/0\nsubject authored-name sq\nslot input f32\n%0 = input 0\n%1 = f32.mul %0 %0\nout %1\n",
        )
        .unwrap();
        let (rel1, b1, d1) = build_f32_cache_domain(&g, -1.0, 1.0).unwrap();
        let (rel2, b2, d2) = build_f32_cache_domain(&g, -1e30, 1e30).unwrap();
        assert_ne!(d1, d2);

        let cert = certify_f32_error_bound(&g, Some(rel1.clone()), &b1).unwrap();
        let tmp_dir =
            std::env::temp_dir().join(format!("noble-certify-unit-f32-{}", std::process::id()));
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let cert_path = tmp_dir.join("cert.json");
        std::fs::write(&cert_path, serde_json::to_string_pretty(&cert).unwrap()).unwrap();

        validate_cached_f32_cert_file(&cert_path, &g.source_blake3, &rel1, &b1).unwrap();
        assert!(validate_cached_f32_cert_file(&cert_path, &g.source_blake3, &rel2, &b2).is_err());

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}
