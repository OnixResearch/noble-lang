use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::equiv::{
    build_tier0_egg_p1_request, certify_f32_error_bound, F32InputBound, InputRelation,
};
use crate::ir::{parse_ngraph, GraphProfile};
use crate::lower_cuda_hip::emit_cuda_hip_and_c11;
use crate::lower_llvm_gpu::{
    build_compiler_lab_llvm_pair_request, emit_all_llvm_gpu, X86_64_DATALAYOUT, X86_64_TRIPLE,
};
use crate::lower_mlir::{emit_mlir, parse_mlir_scalar_to_egg_expr};
use crate::lower_mlx::{emit_mlx, parse_mlx_metal_to_egg_expr};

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

fn run_lean_proof_check(
    worker_bin: &str,
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    egg_req: &serde_json::Value,
) -> Result<(PathBuf, String), String> {
    let payload = serde_json::to_vec(egg_req).map_err(|e| e.to_string())?;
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
    let lean_file = tmp_dir.join(format!("{tag}.lean"));
    let lean_src = format!("{theorem}\n#print axioms egg_p1_bridge\n");
    std::fs::write(&lean_file, &lean_src).map_err(|e| e.to_string())?;

    let (lrc, lout, lerr) = run_cmd_capture(
        lean_bin,
        &[lean_file.to_str().unwrap_or_default()],
        None,
        None,
    )?;
    if lrc != 0 {
        return Err(format!("Lean 4.35 check failed for {tag}:\n{lout}\n{lerr}"));
    }
    let combined = format!("{lout}\n{lerr}").trim().to_string();
    if combined.contains("sorryAx") {
        return Err(format!("Lean 4.35 proof for {tag} used sorryAx!"));
    }
    Ok((lean_file, combined))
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

    // 2. Content-addressed cache lookup by `(kernel_name, source_blake3, tcb_manifest_blake3)`
    let db_str = args.db_path.to_str().unwrap_or_default();
    if args.db_path.exists() {
        let mut get_args = vec![
            "--backend",
            args.backend.as_str(),
            "--db",
            db_str,
            "gpu-cache-get",
            graph.name.as_str(),
        ];
        let exp_str_owned;
        if let Some(exp) = &args.export_dir {
            exp_str_owned = exp.to_string_lossy().to_string();
            get_args.push("--export-dir");
            get_args.push(&exp_str_owned);
        }
        if let Ok((grc, gout, _)) = run_cmd_capture(&codebase_bin, &get_args, None, None) {
            if grc == 0 {
                if let Ok(gjson) = serde_json::from_str::<serde_json::Value>(gout.trim()) {
                    let cached_src = gjson["report"]["bundle"]["source_blake3"]
                        .as_str()
                        .unwrap_or("");
                    let cached_tcb = gjson["report"]["bundle"]["tcb_manifest_blake3"]
                        .as_str()
                        .unwrap_or("");
                    if gjson["verified"].as_bool() == Some(true)
                        && cached_src == graph.source_blake3
                        && cached_tcb == tcb_b3
                    {
                        return Ok(serde_json::json!({
                            "status": "ok",
                            "cache_hit": true,
                            "elapsed_ms": t0.elapsed().as_millis() as u64,
                            "kernel_name": graph.name,
                            "profile": graph.profile,
                            "source_blake3": graph.source_blake3,
                            "tcb_manifest_blake3": tcb_b3,
                            "bundle": gjson["report"]["bundle"],
                            "exported_files": gjson["report"]["exported_files"],
                        }));
                    }
                }
            }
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
                let mlir_req =
                    build_tier0_egg_p1_request(graph.num_inputs, src_expr.clone(), mlir_expr);
                let metal_req = build_tier0_egg_p1_request(graph.num_inputs, src_expr, metal_expr);

                let (lean_mlir_path, mlir_ax) =
                    run_lean_proof_check(&worker_bin, &lean_bin, &tmp_dir, "lean_mlir", &mlir_req)?;
                let (lean_metal_path, metal_ax) = run_lean_proof_check(
                    &worker_bin,
                    &lean_bin,
                    &tmp_dir,
                    "lean_metal",
                    &metal_req,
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
                let bounds: Vec<F32InputBound> = (0..graph.num_inputs)
                    .map(|slot| F32InputBound {
                        slot,
                        min_val: args.f32_min,
                        max_val: args.f32_max,
                    })
                    .collect();
                let cert =
                    certify_f32_error_bound(&graph, Some(InputRelation::ExactDyadic), &bounds)?;
                let cert_path = tmp_dir.join("ngraph_err01.json");
                std::fs::write(&cert_path, serde_json::to_string_pretty(&cert).unwrap())
                    .map_err(|e| e.to_string())?;
                cert_files.insert("ngraph_err01_cert".into(), cert_path.display().to_string());
                verdicts.insert(
                    "ngraph_err01_max_abs_err".into(),
                    format!("{:.6e}", cert.max_abs_rounding_error),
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
                graph.name.as_str(),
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
                    graph.name.as_str(),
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

        Ok(serde_json::json!({
            "status": "ok",
            "cache_hit": false,
            "elapsed_ms": t0.elapsed().as_millis() as u64,
            "kernel_name": graph.name,
            "profile": graph.profile,
            "source_blake3": graph.source_blake3,
            "tcb_manifest_blake3": tcb_b3,
            "bundle": put_json["bundle"],
            "exported_files": exported_files,
        }))
    })();

    let _ = std::fs::remove_dir_all(&tmp_dir);
    result
}
