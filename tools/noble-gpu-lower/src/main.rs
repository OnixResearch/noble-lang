#![forbid(unsafe_code)]

use std::io::Read as _;
use std::path::PathBuf;

use noble_gpu_lower::affine_check::{
    audit_lowered_llvm_provenance, check_noble_buffer_linearity, AffineProofCertificate,
};
use noble_gpu_lower::avx2_emit::{
    run_emit_avx2_pcc, run_emit_avx512_pcc, run_emit_resp_index_pcc, EmitAvx2PccArgs,
    EmitAvx512PccArgs, EmitRespIndexPccArgs,
};
use noble_gpu_lower::build_ffi::{run_build_ffi, BuildFfiArgs};
use noble_gpu_lower::certify::{
    run_build_native, run_certify_kernel, run_unified_certify, BuildNativeArgs, CertifyArgs,
};
use noble_gpu_lower::crossover_search::{
    default_budget_ms, default_fn_name, default_max_depth, default_max_heap, default_max_nodes,
    default_ops, run_crossover_search, CrossoverSearchRequest, SearchMode, SearchPrior,
};
use noble_gpu_lower::equiv::{
    build_f32_hardware_case, build_tier0_egg_p1_request, certify_f32_error_bound,
    compute_reference_checksum_i64, generate_compiler_lab_128_vectors, CompilerLabCaseBundle,
    F32InputBound, InputRelation,
};
use noble_gpu_lower::ir::{blake3_domain, parse_ngraph, sanitize_ident, GraphProfile};
use noble_gpu_lower::lower_cuda_hip::{emit_cuda_hip_and_c11, parse_cuda_hip_scalar_to_egg_expr};
use noble_gpu_lower::lower_gemm_tiled::emit_tiled_gemm_bundle;
use noble_gpu_lower::lower_llvm_gpu::{
    build_compiler_lab_llvm_pair_request, emit_all_llvm_gpu, X86_64_TRIPLE,
};
use noble_gpu_lower::lower_mlir::{emit_mlir, parse_mlir_scalar_to_egg_expr};
use noble_gpu_lower::lower_mlx::{emit_mlx, parse_mlx_metal_to_egg_expr, parse_mlx_py_to_egg_expr};
use noble_gpu_lower::lower_noble_native::{
    lower_noble_module_to_native_llvm, lower_noble_to_native_llvm_with_buffers, parse_noble_module,
};
use noble_gpu_lower::lower_rwkv7_1b5::build_rwkv7_1b5_artifact;
use noble_gpu_lower::lower_rwkv7_1b5_fast::build_rwkv7_1b5_fast_artifact;
use noble_gpu_lower::lower_rwkv7_layer::{emit_rwkv7_layer_bundle, Rwkv7LayerConfig};
use noble_gpu_lower::lower_rwkv7_scaled::{build_rwkv7_scaled_artifact, Rwkv7ModelConfig};
use noble_gpu_lower::lower_wkv7_scan::{emit_wkv7_scan_bundle, Wkv7ScanBounds};
use noble_gpu_lower::lsp_server::{run_check_cli, run_lsp_stdio, CheckCliArgs};
use noble_gpu_lower::nssa_merkle::hash_nssa_source;
use noble_gpu_lower::nssa_module::{lower_nssa_module_to_llvm, run_build_nssa, BuildNssaArgs};
use noble_gpu_lower::pcc_elf::{
    parse_expected_olean_blake3_csv, run_prove_elf_btv, run_verify_elf_pcc, LeanTrustOptions,
    PccElfError, ProveElfBtvArgs, VerifyElfPccArgs, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR,
};
use noble_gpu_lower::pcc_mem::{
    parse_bounds_csv, run_prove_mem_btv, run_verify_mem_pcc, run_verify_nanoda_export, ProofMode,
    ProveMemBtvArgs, VerifyMemPccArgs, DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS, DEFAULT_MEM_FUEL,
    DEFAULT_MEM_LEAN_TIMEOUT_MS, DEFAULT_MEM_UNROLL,
};
use noble_gpu_lower::refinement_store::{
    parse_u64_dec_or_hex, resolve_and_check_call, run_propagate_hash, run_register_refinement,
    run_resolve_pinned, ProofScope, PropagateHashArgs, RegisterRefinementArgs,
    ResolveAndCheckCallArgs, ResolvePinnedArgs, DEFAULT_CALL_STACK_BYTES, DEFAULT_TARGET_CPU,
};
use noble_gpu_lower::rwkv7_constrained_decode::build_rwkv7_constrained_artifact;
use noble_gpu_lower::rwkv7_tensor_superopt::build_rwkv7_tensor_superopt_artifact;
use noble_gpu_lower::ssa_surface::lower_noble_ssa_to_native_llvm;
use noble_gpu_lower::unikernel::{
    parse_ipv4_octets, run_build_unikernel, BuildUnikernelArgs, UnikernelDiagnosticMode,
    UnikernelMode, DEFAULT_CLANG_BIN, DEFAULT_GATEWAY_IP, DEFAULT_GUEST_IP, DEFAULT_K1_FN,
    DEFAULT_K5_FN, DEFAULT_LLD_BIN, DEFAULT_RESP_INDEX_FN,
};
use noble_gpu_lower::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};
use serde::Deserialize;

#[derive(Deserialize)]
struct CrossoverSearchPayload {
    #[serde(default)]
    request: Option<CrossoverSearchRequest>,
    #[serde(default = "default_fn_name")]
    fn_name: String,
    #[serde(default)]
    param_names: Vec<String>,
    #[serde(default)]
    test_inputs: Vec<Vec<i64>>,
    #[serde(default)]
    expected_outputs: Vec<i64>,
    #[serde(default)]
    constants: Vec<i64>,
    #[serde(default)]
    ops: Option<Vec<String>>,
    #[serde(default)]
    search_mode: Option<SearchMode>,
    #[serde(default)]
    budget_ms: Option<u64>,
    #[serde(default)]
    max_nodes: Option<usize>,
    #[serde(default)]
    max_depth: Option<usize>,
    #[serde(default)]
    max_heap: Option<usize>,
    #[serde(default)]
    prior: Option<SearchPrior>,
}

#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case")]
enum LowerRequest {
    LowerAll {
        ngraph_source: String,
        #[serde(default = "default_seed")]
        seed: u64,
        #[serde(default)]
        name_override: Option<String>,
        #[serde(default)]
        f32_input_bounds: Option<Vec<F32InputBound>>,
    },
    VerifyF32Cert {
        ngraph_source: String,
        input_relation: Option<InputRelation>,
        input_bounds: Vec<F32InputBound>,
    },
    LowerWkv7Scan {
        batch_lanes: usize,
        steps: usize,
        #[serde(default = "default_seed")]
        seed: u64,
        input_relation: Option<InputRelation>,
        bounds: Wkv7ScanBounds,
    },
    LowerNobleNative {
        fn_name: String,
        #[serde(default)]
        num_buffers: usize,
        num_inputs: usize,
        noble_source: String,
    },
    LowerTiledGemm {
        m: usize,
        k: usize,
        n: usize,
        #[serde(default = "default_seed")]
        seed: u64,
        input_relation: Option<InputRelation>,
        max_abs_a: f64,
        max_abs_b: f64,
    },
    LowerRwkv7Layer {
        config: Rwkv7LayerConfig,
        #[serde(default = "default_seed")]
        seed: u64,
        input_relation: Option<InputRelation>,
    },
    LowerNobleModule {
        entry_name: String,
        noble_source: String,
    },
    LowerNobleSsa {
        ssa_source: String,
    },
    LowerNssaModule {
        nssa_source: String,
        entry_name: String,
        #[serde(default = "default_nssa_filename")]
        source_filename: String,
        #[serde(default = "default_nssa_dir")]
        source_dir: String,
        #[serde(default)]
        debug_dwarf: bool,
    },
    MerkleHash {
        nssa_source: String,
    },
    CheckAffineLinearity {
        fn_name: String,
        num_buffers: usize,
        num_inputs: usize,
        noble_source: String,
    },
    AuditLlvmProvenance {
        llvm_ir: String,
        #[serde(default)]
        upstream_cert: Option<AffineProofCertificate>,
    },
    LowerRwkv71b5,
    EmitRwkv7Constrained,
    LowerRwkv71b5Fast,
    VerifyElf {
        path: String,
        #[serde(default)]
        expected_cert: Option<String>,
        #[serde(default)]
        expected_exec_hash: Option<String>,
    },
    EmitRwkv7TensorSuperopt,
    EmitRwkv7Scaled {
        #[serde(default)]
        preset: Option<String>,
        #[serde(default)]
        hf_config_json: Option<String>,
        #[serde(default)]
        config: Option<Rwkv7ModelConfig>,
    },
    CrossoverSearch(Box<CrossoverSearchPayload>),
}

const fn default_seed() -> u64 {
    1
}

fn default_nssa_filename() -> String {
    "module.nssa".to_string()
}

fn default_nssa_dir() -> String {
    ".".to_string()
}

fn dispatch(req: LowerRequest) -> Result<serde_json::Value, String> {
    match req {
        LowerRequest::LowerAll {
            ngraph_source,
            seed,
            name_override,
            f32_input_bounds,
        } => {
            let mut graph = parse_ngraph(&ngraph_source)?;
            if let Some(ov) = name_override {
                if !ov.trim().is_empty() {
                    graph.name = sanitize_ident(ov.trim());
                }
            }
            let mlir = emit_mlir(&graph)?;
            let cuda_hip = emit_cuda_hip_and_c11(&graph);
            let mlx = emit_mlx(&graph);

            let (tier0_requests, compiler_lab_case) = if graph.profile == GraphProfile::NgraphI64 {
                let src_expr = graph.to_egg_expr(0)?;
                let mlir_expr = parse_mlir_scalar_to_egg_expr(&mlir.mlir_source, 0)?;
                let cuda_expr = parse_cuda_hip_scalar_to_egg_expr(&cuda_hip.cuda_source)?;
                let hip_expr = parse_cuda_hip_scalar_to_egg_expr(&cuda_hip.hip_source)?;
                let mlx_expr = parse_mlx_py_to_egg_expr(&mlx.mlx_py_source)?;
                let mlx_metal_expr = parse_mlx_metal_to_egg_expr(&mlx.mlx_metal_kernel_source)?;

                let t0 = serde_json::json!({
                    "mlir": build_tier0_egg_p1_request(graph.num_inputs, src_expr.clone(), mlir_expr),
                    "cuda": build_tier0_egg_p1_request(graph.num_inputs, src_expr.clone(), cuda_expr),
                    "hip": build_tier0_egg_p1_request(graph.num_inputs, src_expr.clone(), hip_expr),
                    "mlx": build_tier0_egg_p1_request(graph.num_inputs, src_expr.clone(), mlx_expr),
                    "mlx_metal": build_tier0_egg_p1_request(graph.num_inputs, src_expr, mlx_metal_expr),
                });

                let vectors = generate_compiler_lab_128_vectors(graph.num_inputs, seed);
                let ref_checksum = compute_reference_checksum_i64(&graph, &vectors)?;
                let artifact_digests = serde_json::json!({
                    "mlir_blake3": mlir.artifact_blake3,
                    "cuda_blake3": cuda_hip.cuda_blake3,
                    "hip_blake3": cuda_hip.hip_blake3,
                    "mlx_cpp_blake3": mlx.mlx_cpp_blake3,
                    "mlx_py_blake3": mlx.mlx_py_blake3,
                    "mlx_metal_blake3": mlx.mlx_metal_kernel_blake3,
                    "c11_diff_blake3": cuda_hip.c11_diff_blake3,
                });
                let bundle_seed = format!(
                    "{}|{}|{}|{}",
                    graph.name, graph.source_blake3, ref_checksum, artifact_digests
                );
                let vectors_str: Vec<Vec<String>> = vectors
                    .iter()
                    .map(|row| row.iter().map(ToString::to_string).collect())
                    .collect();
                let case = CompilerLabCaseBundle {
                    schema: "noble-compiler-lab-case/v1".to_string(),
                    graph_name: graph.name.clone(),
                    source_blake3: graph.source_blake3.clone(),
                    seed,
                    vector_count: vectors.len(),
                    num_inputs: graph.num_inputs,
                    reference_checksum_u64: ref_checksum,
                    reference_checksum_str: ref_checksum.to_string(),
                    vectors,
                    vectors_str,
                    artifact_digests,
                    bundle_blake3: blake3_domain(
                        "noble-compiler-lab-case/v1",
                        bundle_seed.as_bytes(),
                    ),
                };
                (Some(t0), Some(case))
            } else {
                (None, None)
            };

            let llvm_gpu = if graph.outputs.len() == 1 {
                emit_all_llvm_gpu(&graph).ok()
            } else {
                None
            };
            let f32_case = if graph.profile == GraphProfile::NgraphF32 && graph.outputs.len() == 1 {
                let bounds = f32_input_bounds.unwrap_or_default();
                Some(build_f32_hardware_case(&graph, &bounds, seed)?)
            } else {
                None
            };
            let llvm_pair_template =
                if graph.profile == GraphProfile::NgraphI64 && graph.outputs.len() == 1 {
                    Some(build_compiler_lab_llvm_pair_request(
                        "source.ll",
                        "target.ll",
                        &format!("{}_scalar", graph.name),
                        graph.num_inputs,
                        None,
                    ))
                } else {
                    None
                };

            Ok(serde_json::json!({
                "status": "ok",
                "graph_name": graph.name,
                "profile": graph.profile,
                "source_blake3": graph.source_blake3,
                "mlir": mlir,
                "cuda_hip": cuda_hip,
                "mlx": mlx,
                "llvm_gpu": llvm_gpu,
                "llvm_pair_template": llvm_pair_template,
                "tier0_egg_p1_requests": tier0_requests,
                "compiler_lab_case": compiler_lab_case,
                "f32_case": f32_case,
            }))
        }
        LowerRequest::VerifyF32Cert {
            ngraph_source,
            input_relation,
            input_bounds,
        } => {
            let graph = parse_ngraph(&ngraph_source)?;
            match certify_f32_error_bound(&graph, input_relation, &input_bounds) {
                Ok(cert) => Ok(serde_json::json!({
                    "status": "ok",
                    "certified": true,
                    "certificate": cert,
                })),
                Err(err) => Ok(serde_json::json!({
                    "status": "rejected",
                    "certified": false,
                    "error": err,
                })),
            }
        }
        LowerRequest::LowerWkv7Scan {
            batch_lanes,
            steps,
            seed,
            input_relation,
            bounds,
        } => {
            let bundle = emit_wkv7_scan_bundle(batch_lanes, steps, seed, input_relation, &bounds)?;
            serde_json::to_value(bundle).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNobleNative {
            fn_name,
            num_buffers,
            num_inputs,
            noble_source,
        } => {
            let art = lower_noble_to_native_llvm_with_buffers(
                &fn_name,
                num_buffers,
                num_inputs,
                &noble_source,
            )?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerTiledGemm {
            m,
            k,
            n,
            seed,
            input_relation,
            max_abs_a,
            max_abs_b,
        } => {
            let bundle =
                emit_tiled_gemm_bundle(m, k, n, seed, input_relation, max_abs_a, max_abs_b)?;
            serde_json::to_value(bundle).map_err(|e| e.to_string())
        }
        LowerRequest::LowerRwkv7Layer {
            config,
            seed,
            input_relation,
        } => {
            let bundle = emit_rwkv7_layer_bundle(config, seed, input_relation)?;
            serde_json::to_value(bundle).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNobleModule {
            entry_name,
            noble_source,
        } => {
            let defs = parse_noble_module(&noble_source)?;
            let art = lower_noble_module_to_native_llvm(&defs, &entry_name)?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNobleSsa { ssa_source } => {
            let art = lower_noble_ssa_to_native_llvm(&ssa_source)?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNssaModule {
            nssa_source,
            entry_name,
            source_filename,
            source_dir,
            debug_dwarf,
        } => {
            let art = lower_nssa_module_to_llvm(
                &nssa_source,
                &entry_name,
                &source_filename,
                &source_dir,
                debug_dwarf,
            )?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::MerkleHash { nssa_source } => {
            let report = hash_nssa_source(&nssa_source)?;
            serde_json::to_value(report).map_err(|e| e.to_string())
        }
        LowerRequest::CheckAffineLinearity {
            fn_name,
            num_buffers,
            num_inputs,
            noble_source,
        } => {
            let cert =
                check_noble_buffer_linearity(&fn_name, num_buffers, num_inputs, &noble_source)?;
            serde_json::to_value(cert).map_err(|e| e.to_string())
        }
        LowerRequest::AuditLlvmProvenance {
            llvm_ir,
            upstream_cert,
        } => {
            let audit = audit_lowered_llvm_provenance(&llvm_ir, upstream_cert.as_ref())?;
            serde_json::to_value(audit).map_err(|e| e.to_string())
        }
        LowerRequest::LowerRwkv71b5 => {
            let art = build_rwkv7_1b5_artifact();
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::EmitRwkv7Constrained => {
            let art = build_rwkv7_constrained_artifact();
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerRwkv71b5Fast => {
            let art = build_rwkv7_1b5_fast_artifact();
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::VerifyElf {
            path,
            expected_cert,
            expected_exec_hash,
        } => {
            let expectations = VerifyElfExpectations {
                expected_cert_blake3: expected_cert,
                expected_exec_sections_blake3: expected_exec_hash,
            };
            match verify_elf_file_with_expectations(std::path::Path::new(&path), &expectations) {
                Ok(report) => serde_json::to_value(report).map_err(|e| e.to_string()),
                Err(err) => Ok(err.to_json(Some(&path))),
            }
        }
        LowerRequest::EmitRwkv7TensorSuperopt => {
            let art = build_rwkv7_tensor_superopt_artifact();
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::EmitRwkv7Scaled {
            preset,
            hf_config_json,
            config,
        } => {
            let cfg = if let Some(c) = config {
                c
            } else if let Some(js) = hf_config_json {
                Rwkv7ModelConfig::from_hf_config_json(&js, None)?
            } else if let Some(p) = preset {
                Rwkv7ModelConfig::from_preset(&p)?
            } else {
                Rwkv7ModelConfig::preset_1b5()
            };
            let art = build_rwkv7_scaled_artifact(cfg)?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::CrossoverSearch(payload) => {
            let CrossoverSearchPayload {
                request,
                fn_name,
                param_names,
                test_inputs,
                expected_outputs,
                constants,
                ops,
                search_mode,
                budget_ms,
                max_nodes,
                max_depth,
                max_heap,
                prior,
            } = *payload;
            let req = request.unwrap_or_else(|| CrossoverSearchRequest {
                fn_name,
                param_names,
                test_inputs,
                expected_outputs,
                constants,
                ops: ops.unwrap_or_else(default_ops),
                mode: search_mode.unwrap_or(SearchMode::Unguided),
                budget_ms: budget_ms.unwrap_or_else(default_budget_ms),
                max_nodes: max_nodes.unwrap_or_else(default_max_nodes),
                max_depth: max_depth.unwrap_or_else(default_max_depth),
                max_heap: max_heap.unwrap_or_else(default_max_heap),
                prior,
            });
            let res = run_crossover_search(&req)?;
            serde_json::to_value(res).map_err(|e| e.to_string())
        }
    }
}

fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn cli_has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn parse_lean_trust_options(args: &[String]) -> Result<LeanTrustOptions, PccElfError> {
    let expected_lean_sha256 = cli_arg_val(args, "--expected-lean-sha256");
    let expected_libleanshared_sha256 = cli_arg_val(args, "--expected-libleanshared-sha256");
    let allow_unpinned_lean = cli_has_flag(args, "--allow-unpinned-lean");
    let expected_source_closure = cli_arg_val(args, "--expected-source-closure");
    let expected_olean_blake3 = match cli_arg_val(args, "--expected-olean-blake3") {
        Some(raw) => parse_expected_olean_blake3_csv(&raw)?,
        None => std::collections::BTreeMap::new(),
    };
    let require_pinned_oleans = cli_has_flag(args, "--require-pinned-oleans");
    Ok(LeanTrustOptions {
        expected_lean_sha256,
        expected_libleanshared_sha256,
        allow_unpinned_lean,
        expected_source_closure,
        expected_olean_blake3,
        require_pinned_oleans,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-gpu-lower 0.1.0");
        return;
    }
    if matches!(
        args.get(1).map(String::as_str),
        Some("certify-kernel" | "unified-certify")
    ) {
        let is_unified = args[1] == "unified-certify";
        let rest = &args[2..];
        let ngraph_path = match rest.first() {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error": format!("{} requires <KERNEL.ngraph>", args[1])})
                );
                std::process::exit(2);
            }
        };
        let db_path = match cli_arg_val(rest, "--db") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error": format!("{} requires --db <PATH>", args[1])})
                );
                std::process::exit(2);
            }
        };
        let backend = cli_arg_val(rest, "--backend").unwrap_or_else(|| "redb".to_string());
        let workspace =
            PathBuf::from(cli_arg_val(rest, "--workspace").unwrap_or_else(|| ".".to_string()));
        let export_dir = cli_arg_val(rest, "--export-dir").map(PathBuf::from);
        let (f32_min, f32_max) = match cli_arg_val(rest, "--f32-bound") {
            Some(s) => match s.split_once(':') {
                Some((lo, hi)) => (
                    lo.parse::<f64>().unwrap_or(-4.0),
                    hi.parse::<f64>().unwrap_or(4.0),
                ),
                None => (-4.0, 4.0),
            },
            None => (-4.0, 4.0),
        };
        let cargs = CertifyArgs {
            ngraph_path,
            db_path,
            backend,
            workspace,
            export_dir,
            f32_min,
            f32_max,
        };
        let res = if is_unified {
            run_unified_certify(&cargs)
        } else {
            run_certify_kernel(&cargs)
        };
        match res {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("build-native") {
        let rest = &args[2..];
        let from_codebase_db = cli_arg_val(rest, "--from-codebase").map(PathBuf::from);
        let noble_path = if from_codebase_db.is_none() {
            rest.first()
                .filter(|s| !s.starts_with("--"))
                .map(PathBuf::from)
        } else {
            None
        };
        let entry_name = cli_arg_val(rest, "--entry").unwrap_or_else(|| "noble_main".to_string());
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-native requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        let backend = cli_arg_val(rest, "--backend").unwrap_or_else(|| "redb".to_string());
        let workspace =
            PathBuf::from(cli_arg_val(rest, "--workspace").unwrap_or_else(|| ".".to_string()));
        let link_exe = cli_has_flag(rest, "--link-exe");
        let no_libc = cli_has_flag(rest, "--no-libc");
        let bargs = BuildNativeArgs {
            noble_path,
            from_codebase_db,
            backend,
            entry_name,
            out_dir,
            link_exe,
            no_libc,
            workspace,
        };
        match run_build_native(&bargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("build-ffi") {
        let rest = &args[2..];
        let nssa_path = match rest.first().filter(|s| !s.starts_with("--")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-ffi requires <INPUT.nssa>"})
                );
                std::process::exit(2);
            }
        };
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-ffi requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        let lib_name = cli_arg_val(rest, "--lib-name");
        let fargs = BuildFfiArgs {
            nssa_path,
            out_dir,
            lib_name,
        };
        match run_build_ffi(&fargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-elf") {
        let rest = &args[2..];
        let elf_path = match rest.first().filter(|s| !s.starts_with("--")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf requires <PATH_TO_SO_OR_ELF> [--expected-cert <CERT_BLAKE3>] [--expected-exec-hash <EXEC_BLAKE3>]"})
                );
                std::process::exit(2);
            }
        };
        let expected_cert = cli_arg_val(rest, "--expected-cert");
        if cli_has_flag(rest, "--expected-cert")
            && expected_cert
                .as_deref()
                .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf --expected-cert requires <CERT_BLAKE3>"})
            );
            std::process::exit(2);
        }
        let expected_exec_hash = cli_arg_val(rest, "--expected-exec-hash");
        if cli_has_flag(rest, "--expected-exec-hash")
            && expected_exec_hash
                .as_deref()
                .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf --expected-exec-hash requires <EXEC_BLAKE3>"})
            );
            std::process::exit(2);
        }
        let expectations = VerifyElfExpectations {
            expected_cert_blake3: expected_cert,
            expected_exec_sections_blake3: expected_exec_hash,
        };
        let path_str = elf_path.display().to_string();
        match verify_elf_file_with_expectations(&elf_path, &expectations) {
            Ok(report) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&err.to_json(Some(&path_str))).unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("merkle-hash") {
        let rest = &args[2..];
        let nssa_path = match rest.first().filter(|s| !s.starts_with("--")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"merkle-hash requires <FILE.nssa>"})
                );
                std::process::exit(2);
            }
        };
        let src = match std::fs::read_to_string(&nssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error": format!("failed reading {}: {e}", nssa_path.display())})
                );
                std::process::exit(1);
            }
        };
        match hash_nssa_source(&src) {
            Ok(report) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
            }
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("build-nssa") {
        let rest = &args[2..];
        let nssa_path = match rest.first().filter(|s| !s.starts_with("--")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-nssa requires <FILE.nssa>"})
                );
                std::process::exit(2);
            }
        };
        let entry_name = match cli_arg_val(rest, "--entry") {
            Some(e) => e,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-nssa requires --entry <FN>"})
                );
                std::process::exit(2);
            }
        };
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"build-nssa requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        let no_libc = cli_has_flag(rest, "--no-libc");
        let stream_io = cli_has_flag(rest, "--stream-io");
        let debug_dwarf = cli_has_flag(rest, "--debug-dwarf");
        let nargs = BuildNssaArgs {
            nssa_path,
            entry_name,
            out_dir,
            no_libc,
            stream_io,
            debug_dwarf,
        };
        match run_build_nssa(&nargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("lsp") {
        match run_lsp_stdio() {
            Ok(code) => std::process::exit(code),
            Err(e) => {
                eprintln!("noble-lsp error: {e}");
                std::process::exit(1);
            }
        }
    }
    if args.get(1).map(String::as_str) == Some("check") {
        let rest = &args[2..];
        let nssa_path = match rest.first().filter(|s| !s.starts_with("--")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"check requires <FILE.nssa> [--verify-alive2]"})
                );
                std::process::exit(2);
            }
        };
        let verify_alive2 = cli_has_flag(rest, "--verify-alive2");
        let fn_filter = cli_arg_val(rest, "--fn");
        let cargs = CheckCliArgs {
            nssa_path,
            verify_alive2,
            fn_filter,
        };
        match run_check_cli(&cargs) {
            Ok((val, ok)) => {
                println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
                if !ok {
                    std::process::exit(1);
                }
            }
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("lower-rwkv7-1b5") {
        let rest = &args[2..];
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"lower-rwkv7-1b5 requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        if let Err(e) = std::fs::create_dir_all(&out_dir) {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        let art = build_rwkv7_1b5_artifact();
        let ptx_path = out_dir.join("rwkv7_1b5_noble.ptx");
        let runner_path = out_dir.join("rwkv7_1b5_runner.c");
        let plan_path = out_dir.join("rwkv7_1b5_async_plan.json");
        if let Err(e) = std::fs::write(&ptx_path, &art.ptx_source)
            .and_then(|()| std::fs::write(&runner_path, &art.runner_c_source))
            .and_then(|()| std::fs::write(&plan_path, &art.async_plan_json))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "model_name": art.model_name,
                "num_layers": art.num_layers,
                "hidden_size": art.hidden_size,
                "num_heads": art.num_heads,
                "head_dim": art.head_dim,
                "ffn_size": art.ffn_size,
                "vocab_size": art.vocab_size,
                "ptx_path": ptx_path.display().to_string(),
                "runner_c_path": runner_path.display().to_string(),
                "async_plan_path": plan_path.display().to_string(),
                "ptx_blake3": art.ptx_blake3,
                "kernel_names": art.kernel_names,
            }))
            .unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-rwkv7-constrained") {
        let rest = &args[2..];
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"emit-rwkv7-constrained requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        if let Err(e) = std::fs::create_dir_all(&out_dir) {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        let art = build_rwkv7_constrained_artifact();
        let ptx_path = out_dir.join("rwkv7_constrained_noble.ptx");
        let runner_path = out_dir.join("rwkv7_constrained_runner.c");
        if let Err(e) = std::fs::write(&ptx_path, &art.ptx_source)
            .and_then(|()| std::fs::write(&runner_path, &art.runner_c_source))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "schema": art.schema,
                "model_name": art.model_name,
                "num_layers": art.num_layers,
                "hidden_size": art.hidden_size,
                "num_heads": art.num_heads,
                "head_dim": art.head_dim,
                "ffn_size": art.ffn_size,
                "vocab_size": art.vocab_size,
                "mask_words_u32": art.mask_words_u32,
                "ptx_path": ptx_path.display().to_string(),
                "runner_c_path": runner_path.display().to_string(),
                "ptx_blake3": art.ptx_blake3,
                "runner_c_blake3": art.runner_c_blake3,
                "kernel_names": art.kernel_names,
            }))
            .unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("lower-rwkv7-1b5-fast") {
        let rest = &args[2..];
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"lower-rwkv7-1b5-fast requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        if let Err(e) = std::fs::create_dir_all(&out_dir) {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        let art = build_rwkv7_1b5_fast_artifact();
        let ptx_path = out_dir.join("rwkv7_1b5_fast_noble.ptx");
        let runner_path = out_dir.join("rwkv7_1b5_fast_runner.c");
        let metal_kernel_path = out_dir.join("rwkv7_1b5_kernels.metal");
        let metal_py_path = out_dir.join("rwkv7_1b5_metal.py");
        if let Err(e) = std::fs::write(&ptx_path, &art.ptx_source)
            .and_then(|()| std::fs::write(&runner_path, &art.runner_c_source))
            .and_then(|()| std::fs::write(&metal_kernel_path, &art.metal_kernel_source))
            .and_then(|()| std::fs::write(&metal_py_path, &art.metal_py_source))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "model_name": art.model_name,
                "num_layers": art.num_layers,
                "hidden_size": art.hidden_size,
                "num_heads": art.num_heads,
                "head_dim": art.head_dim,
                "ffn_size": art.ffn_size,
                "vocab_size": art.vocab_size,
                "ptx_path": ptx_path.display().to_string(),
                "runner_c_path": runner_path.display().to_string(),
                "metal_kernel_path": metal_kernel_path.display().to_string(),
                "metal_py_path": metal_py_path.display().to_string(),
                "ptx_blake3": art.ptx_blake3,
                "metal_blake3": art.metal_blake3,
                "kernel_names": art.kernel_names,
                "metal_kernel_names": art.metal_kernel_names,
            }))
            .unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-rwkv7-tensor-superopt") {
        let rest = &args[2..];
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"emit-rwkv7-tensor-superopt requires --out-dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        if let Err(e) = std::fs::create_dir_all(&out_dir) {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        let art = build_rwkv7_tensor_superopt_artifact();
        let ptx_path = out_dir.join("rwkv7_tensor_superopt_noble.ptx");
        let runner_path = out_dir.join("rwkv7_tensor_superopt_runner.c");
        if let Err(e) = std::fs::write(&ptx_path, &art.ptx_source)
            .and_then(|()| std::fs::write(&runner_path, &art.runner_c_source))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "schema": art.schema,
                "model_name": art.model_name,
                "num_layers": art.num_layers,
                "hidden_size": art.hidden_size,
                "num_heads": art.num_heads,
                "head_dim": art.head_dim,
                "ffn_size": art.ffn_size,
                "vocab_size": art.vocab_size,
                "mask_words_u32": art.mask_words_u32,
                "ptx_path": ptx_path.display().to_string(),
                "runner_c_path": runner_path.display().to_string(),
                "ptx_blake3": art.ptx_blake3,
                "runner_c_blake3": art.runner_c_blake3,
                "kernel_names": art.kernel_names,
            }))
            .unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-rwkv7-scaled") {
        let rest = &args[2..];
        let out_dir = match cli_arg_val(rest, "--out-dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"emit-rwkv7-scaled requires --out-dir <DIR> [--preset <1.5b|2.9b|7.2b|13.3b>] [--config <CONFIG.json>]"})
                );
                std::process::exit(2);
            }
        };
        let cfg = if let Some(cfg_path) = cli_arg_val(rest, "--config") {
            let raw = match std::fs::read_to_string(&cfg_path) {
                Ok(s) => s,
                Err(e) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","error": format!("failed reading {cfg_path}: {e}")})
                    );
                    std::process::exit(1);
                }
            };
            let name_ov = cli_arg_val(rest, "--model-name");
            match Rwkv7ModelConfig::from_hf_config_json(&raw, name_ov.as_deref()) {
                Ok(c) => c,
                Err(e) => {
                    println!("{}", serde_json::json!({"status":"error","error": e}));
                    std::process::exit(1);
                }
            }
        } else if let Some(preset) = cli_arg_val(rest, "--preset") {
            match Rwkv7ModelConfig::from_preset(&preset) {
                Ok(c) => c,
                Err(e) => {
                    println!("{}", serde_json::json!({"status":"error","error": e}));
                    std::process::exit(2);
                }
            }
        } else {
            Rwkv7ModelConfig::preset_1b5()
        };
        if let Err(e) = std::fs::create_dir_all(&out_dir) {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        let art = match build_rwkv7_scaled_artifact(cfg) {
            Ok(a) => a,
            Err(e) => {
                println!("{}", serde_json::json!({"status":"error","error": e}));
                std::process::exit(1);
            }
        };
        let ptx_path = out_dir.join("rwkv7_scaled_noble.ptx");
        let runner_path = out_dir.join("rwkv7_scaled_runner.c");
        let config_path = out_dir.join("rwkv7_scaled_config.json");
        if let Err(e) = std::fs::write(&ptx_path, &art.ptx_source)
            .and_then(|()| std::fs::write(&runner_path, &art.runner_c_source))
            .and_then(|()| std::fs::write(&config_path, &art.config_json))
        {
            println!(
                "{}",
                serde_json::json!({"status":"error","error": e.to_string()})
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "schema": art.schema,
                "config": art.config,
                "estimated_params": art.estimated_params,
                "ptx_path": ptx_path.display().to_string(),
                "runner_c_path": runner_path.display().to_string(),
                "config_path": config_path.display().to_string(),
                "ptx_blake3": art.ptx_blake3,
                "runner_c_blake3": art.runner_c_blake3,
                "kernel_names": art.kernel_names,
            }))
            .unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("register-refinement") {
        let rest = &args[2..];
        let store_path = match cli_arg_val(rest, "--store") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --store <STORE.json>"})
                );
                std::process::exit(2);
            }
        };
        let ref_path = match cli_arg_val(rest, "--ref") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --ref <REF.nssa>"})
                );
                std::process::exit(2);
            }
        };
        let impl_path = match cli_arg_val(rest, "--impl") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --impl <FAST.nssa>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(n) => n,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --fn <NAME>"})
                );
                std::process::exit(2);
            }
        };
        let target_cpu =
            cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
        let target_triple =
            cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
        let unroll = cli_arg_val(rest, "--unroll").and_then(|s| s.parse::<u32>().ok());
        let assurance_tier = cli_arg_val(rest, "--assurance-tier");
        let pcc_proof_cache_key = cli_arg_val(rest, "--pcc-cache-key");
        let stmt_blake3 = cli_arg_val(rest, "--stmt-blake3");
        let required_out_bytes = match cli_arg_val(rest, "--required-out-bytes") {
            Some(raw) => match parse_u64_dec_or_hex(&raw, "--required-out-bytes") {
                Ok(n) => Some(n),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let proof_scope = match cli_arg_val(rest, "--proof-scope") {
            Some(raw) => match ProofScope::parse_cli(&raw) {
                Ok(s) => Some(s),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let requires_avx2_popcnt = if cli_has_flag(rest, "--requires-avx2-popcnt") {
            Some(true)
        } else {
            None
        };
        let requires_avx512bw = if cli_has_flag(rest, "--requires-avx512bw") {
            Some(true)
        } else {
            None
        };
        let rargs = RegisterRefinementArgs {
            store_path,
            ref_path,
            impl_path,
            fn_name,
            target_cpu,
            target_triple,
            unroll,
            assurance_tier,
            pcc_proof_cache_key,
            proof_scope,
            stmt_blake3,
            required_out_bytes,
            requires_avx2_popcnt,
            requires_avx512bw,
        };
        match run_register_refinement(&rargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("resolve-pinned") {
        let rest = &args[2..];
        let store_path = match cli_arg_val(rest, "--store") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-pinned requires --store <STORE.json>"})
                );
                std::process::exit(2);
            }
        };
        let ref_hash = match cli_arg_val(rest, "--ref-hash") {
            Some(h) => h,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-pinned requires --ref-hash <H_REF>"})
                );
                std::process::exit(2);
            }
        };
        let pin = cli_arg_val(rest, "--pin");
        let target_cpu =
            cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
        let target_triple =
            cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
        let call_len = match cli_arg_val(rest, "--call-len") {
            Some(raw) => match raw.trim().parse::<u64>() {
                Ok(n) => Some(n),
                Err(_) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":format!("invalid --call-len `{raw}` (expected non-negative u64)")})
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let pargs = ResolvePinnedArgs {
            store_path,
            ref_hash,
            pin,
            target_cpu,
            target_triple,
            call_len,
        };
        match run_resolve_pinned(&pargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("resolve-and-check-call") {
        let rest = &args[2..];
        let store_path = match cli_arg_val(rest, "--store") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-and-check-call requires --store <STORE.json>"})
                );
                std::process::exit(2);
            }
        };
        let target_hash = match cli_arg_val(rest, "--target-hash")
            .or_else(|| cli_arg_val(rest, "--ref-hash"))
        {
            Some(h) => h,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-and-check-call requires --target-hash <H_REF>"})
                );
                std::process::exit(2);
            }
        };
        let parse_req_u64 = |flag: &str| -> u64 {
            match cli_arg_val(rest, flag) {
                Some(raw) => match parse_u64_dec_or_hex(&raw, flag) {
                    Ok(v) => v,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                        );
                        std::process::exit(2);
                    }
                },
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":format!("resolve-and-check-call requires {flag} <u64>")})
                    );
                    std::process::exit(2);
                }
            }
        };
        let rdi = parse_req_u64("--rdi");
        let rsi = parse_req_u64("--rsi");
        let rdx_len = parse_req_u64("--rdx-len");
        let out_bytes = parse_req_u64("--out-bytes");
        let rsp = parse_req_u64("--rsp");
        let stack_bytes = match cli_arg_val(rest, "--stack-bytes") {
            Some(raw) => match parse_u64_dec_or_hex(&raw, "--stack-bytes") {
                Ok(v) => v,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(2);
                }
            },
            None => DEFAULT_CALL_STACK_BYTES,
        };
        let required_out_bytes = match cli_arg_val(rest, "--required-out-bytes") {
            Some(raw) => match parse_u64_dec_or_hex(&raw, "--required-out-bytes") {
                Ok(v) => Some(v),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let pin = cli_arg_val(rest, "--pin");
        let target_cpu =
            cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
        let target_triple =
            cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
        let expected_stmt_blake3 = cli_arg_val(rest, "--expected-stmt-blake3");
        let expected_store_blake3 = cli_arg_val(rest, "--expected-store-blake3");
        let cargs = ResolveAndCheckCallArgs {
            store_path,
            target_hash,
            pin,
            target_cpu,
            target_triple,
            rdi,
            rsi,
            rdx_len,
            out_bytes,
            required_out_bytes,
            rsp,
            stack_bytes,
            expected_stmt_blake3,
            expected_store_blake3,
        };
        match resolve_and_check_call(&cargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("propagate-hash") {
        let rest = &args[2..];
        let ns_path = match cli_arg_val(rest, "--ns") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --ns <NS.json>"})
                );
                std::process::exit(2);
            }
        };
        let from_hash = match cli_arg_val(rest, "--from") {
            Some(h) => h,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --from <H_OLD>"})
                );
                std::process::exit(2);
            }
        };
        let to_hash = match cli_arg_val(rest, "--to") {
            Some(h) => h,
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --to <H_NEW>"})
                );
                std::process::exit(2);
            }
        };
        let dir_path = match cli_arg_val(rest, "--dir") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --dir <DIR>"})
                );
                std::process::exit(2);
            }
        };
        let apply = cli_has_flag(rest, "--apply");
        let pargs = PropagateHashArgs {
            ns_path,
            from_hash,
            to_hash,
            dir_path,
            apply,
        };
        match run_propagate_hash(&pargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("crossover-search") {
        let rest = &args[2..];
        let input = if let Some(req_path) = cli_arg_val(rest, "--request") {
            match std::fs::read_to_string(&req_path) {
                Ok(s) => s,
                Err(e) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "error": format!("failed reading {req_path}: {e}")})
                    );
                    std::process::exit(2);
                }
            }
        } else if cli_has_flag(rest, "--request") {
            println!(
                "{}",
                serde_json::json!({"status": "error", "error": "crossover-search --request requires <REQ.json>"})
            );
            std::process::exit(2);
        } else {
            let mut buf = String::new();
            if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "error": e.to_string()})
                );
                std::process::exit(2);
            }
            buf
        };
        let req: CrossoverSearchRequest = match serde_json::from_str(&input) {
            Ok(r) => r,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "error": format!("invalid crossover-search request: {e}")})
                );
                std::process::exit(2);
            }
        };
        match run_crossover_search(&req) {
            Ok(res) => println!("{}", serde_json::to_string(&res).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("prove-elf-btv") {
        let rest = &args[2..];
        let elf_path = match cli_arg_val(rest, "--elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --elf <PATH> --ssa <PATH> --fn <FN_NAME> [--proof-dir <DIR>] [--lean-bin <PATH>] [--out-elf <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --ssa <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let proof_dir = PathBuf::from(
            cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        );
        let lean_bin = PathBuf::from(
            cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        );
        let out_elf_path = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let trust = match parse_lean_trust_options(rest) {
            Ok(t) => t,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        };
        let pargs = ProveElfBtvArgs {
            elf_path,
            ssa_path,
            fn_name,
            proof_dir,
            lean_bin,
            out_elf_path,
            trust,
        };
        match run_prove_elf_btv(&pargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "proved": false,
                        "error_code": err.code,
                        "error": err.message,
                        "lean_ms": err.lean_ms.unwrap_or(0),
                        "axioms": err.axioms,
                        "lean_output": err.lean_output,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-elf-pcc") {
        let rest = &args[2..];
        let elf_path = match cli_arg_val(rest, "--elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-elf-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--proof-dir <DIR>] [--lean-bin <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let expected_ssa_path = match cli_arg_val(rest, "--expected-ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":"E_PCC_MISSING_EXPECTED_SSA","error":"verify-elf-pcc requires non-empty --expected-ssa <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-elf-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let proof_dir = PathBuf::from(
            cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        );
        let lean_bin = PathBuf::from(
            cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        );
        let trust = match parse_lean_trust_options(rest) {
            Ok(t) => t,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        };
        let vargs = VerifyElfPccArgs {
            elf_path,
            expected_ssa_path,
            fn_name: fn_name.clone(),
            proof_dir,
            lean_bin,
            trust,
        };
        match run_verify_elf_pcc(&vargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(fail) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&fail.error.to_verify_json(
                        &fn_name,
                        fail.text_blake3.as_deref(),
                        fail.ssa_blake3.as_deref(),
                    ))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-avx2-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx2-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx2-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx2-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let eargs = EmitAvx2PccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        };
        match run_emit_avx2_pcc(&eargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "compiled": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-resp-index-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-resp-index-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-resp-index-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-resp-index-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let eargs = EmitRespIndexPccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        };
        match run_emit_resp_index_pcc(&eargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "compiled": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("emit-avx512-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx512-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx512-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-avx512-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let eargs = EmitAvx512PccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        };
        match run_emit_avx512_pcc(&eargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "compiled": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("prove-mem-btv") {
        let rest = &args[2..];
        let elf_path = match cli_arg_val(rest, "--elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --elf <PATH> --ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--out-elf <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --ssa <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let bounded_lengths = match cli_arg_val(rest, "--bounds") {
            Some(raw) => match parse_bounds_csv(&raw) {
                Ok(v) => v,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => Vec::new(),
        };
        let max_unroll = cli_arg_val(rest, "--max-unroll")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(DEFAULT_MEM_UNROLL);
        let fuel = cli_arg_val(rest, "--fuel")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(DEFAULT_MEM_FUEL);
        let timeout_ms = cli_arg_val(rest, "--timeout-ms")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
        let proof_dir = PathBuf::from(
            cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        );
        let lean_bin = PathBuf::from(
            cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        );
        let out_elf_path = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let proof_mode = match cli_arg_val(rest, "--proof-mode") {
            Some(raw) => match ProofMode::parse_cli(&raw) {
                Ok(m) => m,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => ProofMode::Bounded,
        };
        let cold_verify =
            cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
        let trust = match parse_lean_trust_options(rest) {
            Ok(t) => t,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        };
        let pargs = ProveMemBtvArgs {
            elf_path,
            ssa_path,
            fn_name,
            proof_dir,
            lean_bin,
            out_elf_path,
            bounded_lengths,
            max_unroll,
            fuel,
            timeout_ms,
            proof_mode,
            cold_verify,
            trust,
        };
        match run_prove_mem_btv(&pargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "proved": false,
                        "error_code": err.code,
                        "error": err.message,
                        "lean_ms": err.lean_ms.unwrap_or(0),
                        "axioms": err.axioms,
                        "lean_output": err.lean_output,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-mem-pcc") {
        let rest = &args[2..];
        let elf_path = match cli_arg_val(rest, "--elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-mem-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let expected_ssa_path = match cli_arg_val(rest, "--expected-ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":"E_PCC_MISSING_EXPECTED_SSA","error":"verify-mem-pcc requires non-empty --expected-ssa <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-mem-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let bounded_lengths = match cli_arg_val(rest, "--bounds") {
            Some(raw) => match parse_bounds_csv(&raw) {
                Ok(v) => Some(v),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let max_unroll = cli_arg_val(rest, "--max-unroll").and_then(|s| s.parse::<usize>().ok());
        let fuel = cli_arg_val(rest, "--fuel").and_then(|s| s.parse::<usize>().ok());
        let timeout_ms = cli_arg_val(rest, "--timeout-ms")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
        let proof_dir = PathBuf::from(
            cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        );
        let lean_bin = PathBuf::from(
            cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        );
        let proof_mode = match cli_arg_val(rest, "--proof-mode") {
            Some(raw) => match ProofMode::parse_cli(&raw) {
                Ok(m) => Some(m),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let cold_verify =
            cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
        let independent_kernel = cli_has_flag(rest, "--independent-kernel");
        let trust = match parse_lean_trust_options(rest) {
            Ok(t) => t,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        };
        let vargs = VerifyMemPccArgs {
            elf_path,
            expected_ssa_path,
            fn_name: fn_name.clone(),
            proof_dir,
            lean_bin,
            bounded_lengths,
            max_unroll,
            fuel,
            timeout_ms,
            proof_mode,
            cold_verify,
            independent_kernel,
            trust,
        };
        match run_verify_mem_pcc(&vargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(fail) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&fail.error.to_verify_json(
                        &fn_name,
                        fail.text_blake3.as_deref(),
                        fail.ssa_blake3.as_deref(),
                    ))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-nanoda-export") {
        let rest = &args[2..];
        let export_path = match cli_arg_val(rest, "--export") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-nanoda-export requires --export <PATH> [--theorem <NAME>] [--lean-bin <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let theorem_name =
            cli_arg_val(rest, "--theorem").unwrap_or_else(|| "noble_mem_btv_sound".to_string());
        let lean_bin = PathBuf::from(
            cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        );
        let timeout_ms = cli_arg_val(rest, "--timeout-ms")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS);
        let trust = match parse_lean_trust_options(rest) {
            Ok(t) => t,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        };
        match run_verify_nanoda_export(&export_path, &theorem_name, &lean_bin, timeout_ms, &trust) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                        "lean_ms": err.lean_ms.unwrap_or(0),
                        "lean_output": err.lean_output,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("build-unikernel") {
        let rest = &args[2..];
        let k1_pcc_path = match cli_arg_val(rest, "--k1-pcc") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k1-pcc <PATH> --k1-expected-blake3 <HEX> --k5-pcc <PATH> --k5-expected-blake3 <HEX> --output <PATH> [--mode <selftest|resp-server>] [--diagnostic-mode <normal|wx-write-fault|guard-read-fault|tamper-rx-hash>] [--clang <PATH>] [--lld <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let k1_expected_blake3 = match cli_arg_val(rest, "--k1-expected-blake3") {
            Some(h) if !h.trim().is_empty() && !h.starts_with("--") => h,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k1-expected-blake3 <HEX>"})
                );
                std::process::exit(2);
            }
        };
        let k5_pcc_path = match cli_arg_val(rest, "--k5-pcc") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k5-pcc <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let k5_expected_blake3 = match cli_arg_val(rest, "--k5-expected-blake3") {
            Some(h) if !h.trim().is_empty() && !h.starts_with("--") => h,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k5-expected-blake3 <HEX>"})
                );
                std::process::exit(2);
            }
        };
        let output_path = match cli_arg_val(rest, "--output") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --output <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let k1_fn_name =
            cli_arg_val(rest, "--k1-fn").unwrap_or_else(|| DEFAULT_K1_FN.to_string());
        let k5_fn_name =
            cli_arg_val(rest, "--k5-fn").unwrap_or_else(|| DEFAULT_K5_FN.to_string());
        let resp_index_pcc_path = cli_arg_val(rest, "--resp-index-pcc").map(PathBuf::from);
        let resp_index_expected_blake3 = cli_arg_val(rest, "--resp-index-expected-blake3");
        let resp_index_fn_name = cli_arg_val(rest, "--resp-index-fn")
            .unwrap_or_else(|| DEFAULT_RESP_INDEX_FN.to_string());
        let guest_ip = match cli_arg_val(rest, "--guest-ip") {
            Some(raw) => match parse_ipv4_octets(&raw) {
                Ok(ip) => ip,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => DEFAULT_GUEST_IP,
        };
        let gateway_ip = match cli_arg_val(rest, "--gateway-ip") {
            Some(raw) => match parse_ipv4_octets(&raw) {
                Ok(ip) => ip,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => DEFAULT_GATEWAY_IP,
        };
        let mode = match cli_arg_val(rest, "--mode") {
            Some(raw) => match UnikernelMode::parse_cli(&raw) {
                Ok(m) => m,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => UnikernelMode::SelfTest,
        };
        let diagnostic_mode = match cli_arg_val(rest, "--diagnostic-mode") {
            Some(raw) => match UnikernelDiagnosticMode::parse_cli(&raw) {
                Ok(m) => m,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => UnikernelDiagnosticMode::Normal,
        };
        let clang_bin = PathBuf::from(
            cli_arg_val(rest, "--clang")
                .or_else(|| std::env::var("NOBLE_CLANG_BIN").ok())
                .unwrap_or_else(|| DEFAULT_CLANG_BIN.to_string()),
        );
        let lld_bin = PathBuf::from(
            cli_arg_val(rest, "--lld")
                .or_else(|| std::env::var("NOBLE_LLD_BIN").ok())
                .unwrap_or_else(|| DEFAULT_LLD_BIN.to_string()),
        );
        let uargs = BuildUnikernelArgs {
            k1_pcc_path,
            k1_expected_blake3,
            k1_fn_name,
            k5_pcc_path,
            k5_expected_blake3,
            k5_fn_name,
            resp_index_pcc_path,
            resp_index_expected_blake3,
            resp_index_fn_name,
            guest_ip,
            gateway_ip,
            output_path,
            mode,
            diagnostic_mode,
            clang_bin,
            lld_bin,
        };
        match run_build_unikernel(&uargs) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "built": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }
    let input = if args.len() == 3 && args[1] == "--request" {
        match std::fs::read_to_string(&args[2]) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "error": e.to_string()})
                );
                std::process::exit(2);
            }
        }
    } else {
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
            println!(
                "{}",
                serde_json::json!({"status": "error", "error": e.to_string()})
            );
            std::process::exit(2);
        }
        buf
    };

    let req: LowerRequest = match serde_json::from_str(&input) {
        Ok(r) => r,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({"status": "error", "error": format!("invalid request: {e}")})
            );
            std::process::exit(2);
        }
    };

    match dispatch(req) {
        Ok(val) => println!("{}", serde_json::to_string(&val).unwrap_or_default()),
        Err(e) => {
            println!("{}", serde_json::json!({"status": "error", "error": e}));
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_i64_all_four_backends_and_f32_err01_controls() {
        let src = "\
ngraph-ir/0 ngraph-i64/0
subject authored-name rwkv7_offset
slot input i64
slot input i64
%0 = input 0
%1 = input 1
%2 = const i64 26
%3 = i64.mul %1 %2
%4 = i64.add %0 %3
%5 = const i64 65536
%6 = i64.mul %4 %5
out %6
";
        let g = parse_ngraph(src).unwrap();
        let mlir = emit_mlir(&g).unwrap();
        let ch = emit_cuda_hip_and_c11(&g);
        let mlx = emit_mlx(&g);

        let e_src = g.to_egg_expr(0).unwrap();
        assert_eq!(
            e_src,
            parse_mlir_scalar_to_egg_expr(&mlir.mlir_source, 0).unwrap()
        );
        assert_eq!(
            e_src,
            parse_cuda_hip_scalar_to_egg_expr(&ch.cuda_source).unwrap()
        );
        assert_eq!(
            e_src,
            parse_cuda_hip_scalar_to_egg_expr(&ch.hip_source).unwrap()
        );
        assert_eq!(e_src, parse_mlx_py_to_egg_expr(&mlx.mlx_py_source).unwrap());
        assert_eq!(
            e_src,
            parse_mlx_metal_to_egg_expr(&mlx.mlx_metal_kernel_source).unwrap()
        );

        // F32 NGRAPH-ERR-01 positive & negative controls
        let f32_ok = "\
ngraph-ir/0 ngraph-f32/0
subject authored-name affine_step
slot input f32
slot input f32
%0 = input 0
%1 = input 1
%2 = const f32 0.25
%3 = f32.mul %0 %2
%4 = f32.add %3 %1
out %4
";
        let gf = parse_ngraph(f32_ok).unwrap();
        // Omitting input_relation MUST fail closed!
        assert!(certify_f32_error_bound(&gf, None, &[]).is_err());
        let cert = certify_f32_error_bound(
            &gf,
            Some(InputRelation::ExactDyadic),
            &[
                F32InputBound {
                    slot: 0,
                    min_val: -10.0,
                    max_val: 10.0,
                },
                F32InputBound {
                    slot: 1,
                    min_val: -10.0,
                    max_val: 10.0,
                },
            ],
        )
        .unwrap();
        assert!(cert.max_abs_rounding_error < 1e-5);

        // Unsupported piecewise relu MUST fail closed under NGRAPH-ERR-01
        let f32_relu = "\
ngraph-ir/0 ngraph-f32/0
subject authored-name bad_relu
slot input f32
%0 = input 0
%1 = f32.relu %0
out %1
";
        let gr = parse_ngraph(f32_relu).unwrap();
        assert!(certify_f32_error_bound(
            &gr,
            Some(InputRelation::ExactDyadic),
            &[F32InputBound {
                slot: 0,
                min_val: -1.0,
                max_val: 1.0
            }]
        )
        .is_err());
    }

    #[test]
    fn dispatch_crossover_search_json_mode_works() {
        let req_json = serde_json::json!({
            "mode": "crossover-search",
            "request": {
                "fn_name": "add_ab",
                "param_names": ["%a", "%b"],
                "test_inputs": [[0, 0], [1, 2], [-3, 5], [7, -4]],
                "expected_outputs": [0, 3, 2, 3],
                "constants": [0, 1],
                "ops": ["i64.add", "i64.sub", "i64.mul"],
                "mode": "unguided",
                "budget_ms": 1000,
                "max_nodes": 5000,
                "max_depth": 4
            }
        });
        let req: LowerRequest = serde_json::from_value(req_json).unwrap();
        let val = dispatch(req).unwrap();
        assert_eq!(val["status"], "ok");
        assert_eq!(val["solved"], true);
        let ssa = val["ssa_source"].as_str().unwrap();
        lower_noble_ssa_to_native_llvm(ssa).unwrap();
    }
}
