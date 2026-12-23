#![forbid(unsafe_code)]

#[path = "bin/noble_synth_check.rs"]
mod noble_synth_check;

use std::io::Read as _;
use std::path::PathBuf;

use noble_lower::aarch64_lower::{
    emit_builtin_aarch64_kernel, lower_nssa_to_aarch64, BuiltinAarch64Kernel,
};
use noble_lower::affine_check::{
    audit_lowered_llvm_provenance, check_noble_buffer_linearity, AffineProofCertificate,
};
use noble_lower::avx2_emit::{
    run_emit_avx2_pcc, run_emit_avx512_pcc, run_emit_resp_index_pcc, EmitAvx2PccArgs,
    EmitAvx512PccArgs, EmitRespIndexPccArgs,
};
use noble_lower::build_ffi::{run_build_ffi, BuildFfiArgs};
use noble_lower::literal_find_avx2::{run_emit_literal_find_avx2, EmitLiteralFindAvx2Args};
use noble_lower::certify_pipeline::{
    run_build_native, run_certify_kernel, run_unified_certify, BuildNativeArgs,
};
use noble_research::certify::CertifyArgs;
use noble_pcc::cli::{cli_has_flag, try_dispatch_pcc_cli};

fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).cloned();
        }
        i += 1;
    }
    None
}
use noble_lower::emit_kernels::{
    run_emit_bytes_eq_pcc, run_emit_fnv1a_pcc, run_emit_rfc1071_cksum_pcc,
    EmitBytesEqPccArgs, EmitFnv1aPccArgs, EmitRfc1071CksumPccArgs,
};
use noble_lower::crossover_search::{
    default_budget_ms, default_fn_name, default_max_depth, default_max_heap, default_max_nodes,
    default_ops, run_crossover_search, CrossoverSearchRequest, SearchMode, SearchPrior,
};
use noble_lower::equiv::{
    build_f32_hardware_case, build_tier0_egg_p1_request, certify_f32_error_bound,
    compute_reference_checksum_i64, generate_compiler_lab_128_vectors, CompilerLabCaseBundle,
    F32InputBound, InputRelation,
};
use noble_lower::ir::{blake3_domain, parse_ngraph, sanitize_ident, GraphProfile};
use noble_lower::lower_cuda_hip::{emit_cuda_hip_and_c11, parse_cuda_hip_scalar_to_egg_expr};
use noble_lower::lower_gemm_tiled::emit_tiled_gemm_bundle;
use noble_lower::lower_llvm_gpu::{build_compiler_lab_llvm_pair_request, emit_all_llvm_gpu};
use noble_lower::lower_mlir::{emit_mlir, parse_mlir_scalar_to_egg_expr};
use noble_lower::lower_mlx::{emit_mlx, parse_mlx_metal_to_egg_expr, parse_mlx_py_to_egg_expr};
use noble_lower::lower_noble_native::{
    lower_noble_module_to_native_llvm, lower_noble_to_native_llvm_with_buffers, parse_noble_module,
    run_build_nssa, BuildNssaArgs,
};
use noble_lower::lower_rwkv7_1b5::build_rwkv7_1b5_artifact;
use noble_lower::lower_rwkv7_1b5_fast::build_rwkv7_1b5_fast_artifact;
use noble_lower::lower_rwkv7_layer::{emit_rwkv7_layer_bundle, Rwkv7LayerConfig};
use noble_lower::lower_rwkv7_scaled::{build_rwkv7_scaled_artifact, Rwkv7ModelConfig};
use noble_lower::lower_wkv7_scan::{emit_wkv7_scan_bundle, Wkv7ScanBounds};
use noble_lower::lsp_server::{run_check_cli, run_lsp_stdio, CheckCliArgs};
use noble_lower::nssa_call_emit::{compile_and_link_scalar_call, linked_text_hex_diagnostic};
use noble_lower::nssa_call_ir::{
    eval_scalar_call_fn, hex_to_bytes, parse_nssa_call_fn_with_contract_impls, CalleeRegistry,
};
use noble_lower::nssa_merkle::hash_nssa_source;
use noble_lower::nssa_module::lower_nssa_module_to_llvm;
use noble_lower::pure_noble_os::{
    run_build_pure_noble_os, run_build_pure_noble_os_r5_composed, run_build_pure_noble_os_r5_hw,
    BuildPureNobleOsArgs,
};
use noble_lower::rwkv7_constrained_decode::build_rwkv7_constrained_artifact;
use noble_lower::rwkv7_tensor_superopt::build_rwkv7_tensor_superopt_artifact;
use noble_lower::ssa_surface::lower_noble_ssa_to_native_llvm;
use noble_lower::store_world_emit::{
    compile_store_world_program, compile_store_world_ssa_to_linked_elf,
    compile_store_world_ssa_with_link_inputs, compile_store_world_ssa_with_sw_store,
    store_world_text_hex_diagnostic, StoreWorldCalleeStore, StoreWorldProgramKind,
};
use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_lower::multi_target_npkg::{
    assemble_nfat_v3_slices, lower_nssa_to_multi_target_npkg_v3, verify_multi_target_bundle,
    MultiTargetNpkgBundle, MultiTargetSlice, MultiTargetSliceKind, RtlVerilogMetadata,
    MULTI_TARGET_NFAT_VERSION,
};
use noble_lower::nssa_fast_codegen::compile_store_world_fast_with_tv;
use noble_lower::opt_path_groupoid::{
    HomotopyPathArchive, OptNodeId, OptPath, OptPathGroupoidReceipt, OptStepKind, PathCost,
    VerifiedOptEdge,
};
use noble_lower::rep_transport_rsi::{
    compile_and_verify_rep_transport_pair, run_all_rep_transport_rsi_pairs, RepEquivWitness,
    RepKind,
};
use noble_lower::self_evolving_passes::{
    load_default_evolution_corpus, run_self_evolving_pass_campaign,
    validate_candidate_with_self_tv, validate_fast_tv_bundle_with_self_tv, CompilerPassCandidate,
    CompilerPassSpec, PeepholePassRule, RegAllocStrategy, SelfTvValidatorSuite,
};
use noble_lower::store_world_regalloc::{
    build_regalloc_cli_output, build_regalloc_linked_cli_output, compile_store_world_regalloc,
    compile_store_world_regalloc_ssa_with_link_table, compile_store_world_regalloc_ssa_with_store,
    compile_store_world_ssa_regalloc, load_sw_link_input_table_from_path,
    optimize_regalloc_text_with_rewrite_trace, RegallocCalleeAbiKind, RegallocCliOutputs,
    RegallocEmitMode,
};
use noble_lower::store_world_superopt::{
    build_superopt_cli_output, compile_store_world_ssa_superopt, compile_store_world_superopt,
    SuperoptCliOutputs,
};
use noble_ssa::identity::VerificationTier;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_lower::unikernel::{
    parse_ipv4_octets, run_build_noble_os, run_build_unikernel, BuildNobleOsArgs,
    BuildUnikernelArgs, NobleOsVmmTarget, UnikernelDiagnosticMode, UnikernelMode,
    DEFAULT_BYTES_EQ_FN, DEFAULT_CKSUM_FN, DEFAULT_CLANG_BIN, DEFAULT_FNV1A_FN, DEFAULT_GATEWAY_IP,
    DEFAULT_GUEST_IP, DEFAULT_K1_FN, DEFAULT_K5_FN, DEFAULT_LLD_BIN, DEFAULT_RESP_CMD_ROUTER_FN,
    DEFAULT_RESP_INDEX_FN, DEFAULT_VIRTIO_CONSUME_FN, DEFAULT_VIRTIO_RECYCLE_FN,
    DEFAULT_VIRTIO_TX_RECLAIM_FN, DEFAULT_VIRTIO_TX_SUBMIT_FN,
};
use noble_lower::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};
use serde::{Deserialize, Serialize};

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

fn parse_contract_impl_flags(
    rest: &[String],
) -> Result<std::collections::BTreeMap<String, String>, String> {
    let mut map = std::collections::BTreeMap::new();
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        let spec_opt = if arg == "--contract-impl" {
            let val = rest
                .get(i + 1)
                .ok_or_else(|| "--contract-impl requires <contract>=<impl>".to_string())?;
            i += 2;
            Some(val.as_str())
        } else if let Some(val) = arg.strip_prefix("--contract-impl=") {
            i += 1;
            Some(val)
        } else {
            i += 1;
            None
        };
        if let Some(spec) = spec_opt {
            let (contract_key, impl_val) = spec.split_once('=').ok_or_else(|| {
                format!("invalid --contract-impl `{spec}` (expected <contract_name_or_blake3>=<impl_name_or_blake3>)")
            })?;
            if contract_key.trim().is_empty() || impl_val.trim().is_empty() {
                return Err(format!(
                    "invalid --contract-impl `{spec}`: both contract and impl must be non-empty"
                ));
            }
            map.insert(contract_key.trim().to_string(), impl_val.trim().to_string());
        }
    }
    Ok(map)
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

const DEFAULT_MULTI_TARGET_NSSA_FALLBACK: &str =
    include_str!("../../../kernels/fleet/rising_tide_promotion_gate.nssa");

#[derive(Serialize)]
struct PackMultiTargetSliceSummary {
    target: MultiTargetSliceKind,
    target_tag: String,
    abi_name: String,
    spec_id: String,
    fn_name: String,
    verification_tier: VerificationTier,
    residual_assumptions: Vec<String>,
    payload_len: usize,
    payload_blake3: String,
    slice_blake3: String,
    static_stack_bound_bytes: usize,
    instruction_or_op_count: usize,
    lap_roundtrip_verified: bool,
    rtl_metadata: Option<RtlVerilogMetadata>,
}

#[derive(Serialize)]
struct PackMultiTargetCliReport {
    schema: String,
    compiler_trust_role: String,
    independent_kernel_verified: bool,
    execution_admitted: bool,
    fn_name: String,
    arity: usize,
    spec_id: String,
    spec_sem_id: String,
    nssa_source_blake3: String,
    slice_count: usize,
    targets: Vec<String>,
    nfat_magic: String,
    nfat_version: u16,
    nfat_bytes_len: usize,
    nfat_blake3: String,
    bundle_blake3: String,
    slices: Vec<PackMultiTargetSliceSummary>,
}

fn noble_lower_usage_text() -> &'static str {
    "noble-lower 0.1.0 — Untrusted Noble SSA compiler, superoptimizer, RSI/HoTT & multi-ISA CLI

USAGE:
  noble-lower <SUBCOMMAND> [OPTIONS]
  noble-lower --help | -h | --version

RSI, HoTT & MULTI-ISA SUBCOMMANDS:
  evolve-passes [--repo-root <DIR>] [--json] [--out <FILE>]
      Run RSI Loop #2 self-evolving compiler pass campaign gated by self-hosted
      kernels/verify/tv_*.nssa validators over the real Noble corpus
      (emits noble.self-evolving-passes.v1, execution_admitted: false).

  rep-transport-rsi [--json] [--out <FILE>]
      Run HoTT Idea #1 representation-changing RSI across all 3 bijective .nssa
      pairs (AosToSoaPair64, Unpacked2xU32ToPackedU64, PlainToXorMasked64),
      verifying >= 1,024 bijectivity vectors each and StoreWorld SSA univalent
      commutation (emits noble.rep-transport-rsi.v1, execution_admitted: false).

  opt-path-groupoid [--repo-root <DIR>] [--json] [--out <FILE>]
      Run HoTT Idea #2 proof-relevant OptPath groupoid over real tv_*.nssa and
      RepEquivWitness trajectories, deduplicating homotopic paths to Pareto
      winners (emits noble.opt-path-groupoid.v1, execution_admitted: false).

  pack-multi-target [--ssa <FILE.nssa>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]
  publish-store --store-dir <DIR> --npkg <FILE> [--verify-roundtrip] [--json]
      Lower a canonical .nssa kernel across x86_64, aarch64, riscv64, wasm32,
      and clocked RTL Verilog under one shared spec_id, verify the multi-target
      bundle, and assemble NFAT v3 slices (execution_admitted: false).

CORE LOWERING & BUILD SUBCOMMANDS:
  compile-store-world | compile-store-world-regalloc | compile-store-world-superopt
  compile-aarch64 | compile-wasm | build-native | build-ffi | build-nssa
  build-unikernel | build-noble-os | build-pure-noble-os | propagate-hash
  merkle-hash | check | lsp | synth-check-nvme | crossover-search
  --request <JSON_FILE> (or JSON request on stdin)"
}

fn emit_subcmd_error(code: &str, error: &str, exit_code: i32) -> ! {
    eprintln!(
        "{}",
        serde_json::json!({
            "status": "error",
            "code": code,
            "error": error,
        })
    );
    std::process::exit(exit_code);
}

fn parse_flag_value_strict(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    let raw = args
        .get(*idx)
        .ok_or_else(|| format!("{flag} missing argument"))?;
    let val = if raw == flag {
        let next = args
            .get(*idx + 1)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        *idx += 2;
        next.as_str()
    } else if let Some(stripped) = raw.strip_prefix(&format!("{flag}=")) {
        *idx += 1;
        stripped
    } else {
        return Err(format!("unexpected flag `{raw}` while parsing `{flag}`"));
    };
    if val.trim().is_empty() || val.starts_with('-') {
        return Err(format!(
            "invalid value `{val}` for {flag}: expected a non-empty non-flag argument"
        ));
    }
    Ok(val.to_string())
}

fn write_out_file_strict(path: &std::path::Path, bytes: &[u8]) -> Result<(), String> {
    if path.as_os_str().is_empty() {
        return Err("output path must not be empty".to_string());
    }
    if path.is_dir() {
        return Err(format!(
            "output path `{}` is a directory, not a file",
            path.display()
        ));
    }
    std::fs::write(path, bytes)
        .map_err(|e| format!("failed writing `{}`: {e}", path.display()))
}

fn has_tv_suite_root(dir: &std::path::Path) -> bool {
    dir.join("kernels/verify/tv_peephole_equiv.nssa").is_file()
        && dir.join("kernels/verify/tv_cfg_regalloc.nssa").is_file()
}

fn resolve_repo_root_for_cli(explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    if let Some(dir) = explicit {
        if !dir.is_dir() {
            return Err(format!(
                "--repo-root `{}` is not an existing directory",
                dir.display()
            ));
        }
        return Ok(dir);
    }
    if let Ok(cwd) = std::env::current_dir() {
        for anc in cwd.ancestors() {
            if has_tv_suite_root(anc) {
                return Ok(anc.to_path_buf());
            }
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        for anc in exe.ancestors() {
            if has_tv_suite_root(anc) {
                return Ok(anc.to_path_buf());
            }
        }
    }
    if let Some(manifest_root) = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(std::path::Path::parent)
    {
        if has_tv_suite_root(manifest_root) {
            return Ok(manifest_root.to_path_buf());
        }
    }
    Err("unable to locate Noble repository root containing kernels/verify/tv_*.nssa; pass --repo-root <DIR>".to_string())
}

fn count_decoded_x86_insts(bytes: &[u8]) -> usize {
    decode_stream_regalloc(bytes)
        .map(|v| v.len())
        .unwrap_or_else(|_| (bytes.len() / 4).max(1))
}

fn run_evolve_passes_cli(rest: &[String]) {
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!("Usage: noble-lower evolve-passes [--repo-root <DIR>] [--json] [--out <FILE>]");
            return;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if arg == "--repo-root" || arg.starts_with("--repo-root=") {
            match parse_flag_value_strict(rest, &mut i, "--repo-root") {
                Ok(v) => repo_root_arg = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else if arg == "--out" || arg.starts_with("--out=") {
            match parse_flag_value_strict(rest, &mut i, "--out") {
                Ok(v) => out_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!(
                    "unknown argument `{arg}` for evolve-passes (expected [--repo-root <DIR>] [--json] [--out <FILE>])"
                ),
                2,
            );
        }
    }

    let repo_root = match resolve_repo_root_for_cli(repo_root_arg) {
        Ok(r) => r,
        Err(e) => emit_subcmd_error("E_EVOLVE_REPO_ROOT", &e, 1),
    };
    let suite = match SelfTvValidatorSuite::load_from_repo_root(&repo_root) {
        Ok(s) => s,
        Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
    };
    let corpus = match load_default_evolution_corpus(&repo_root) {
        Ok(c) => c,
        Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
    };
    let output = match run_self_evolving_pass_campaign(&suite, &corpus) {
        Ok(o) => o,
        Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
    };
    if let Err(e) = output.receipt.verify_receipt_blake3() {
        emit_subcmd_error(e.code, &e.to_string(), 1);
    }

    let pretty = match serde_json::to_string_pretty(&output.receipt) {
        Ok(s) => s,
        Err(e) => emit_subcmd_error("E_SERIALIZE", &e.to_string(), 1),
    };
    if let Some(ref p) = out_path {
        if let Err(e) = write_out_file_strict(p, pretty.as_bytes()) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }
    if as_json {
        println!("{pretty}");
    } else {
        let r = &output.receipt;
        println!(
            "evolve-passes (schema={}, trust_role={}, execution_admitted={})\n  corpus_kernels: {}\n  text_bytes: {}B -> {}B (saved {:+}B / {:.2}%)\n  inst_count: {} -> {} (saved {:+})\n  mutants_killed: {}/{} ({:.1}%)\n  pareto_entries: {}\n  receipt_blake3: {}",
            r.schema,
            r.trust_role,
            r.execution_admitted,
            r.corpus_count,
            r.baseline_total_text_bytes,
            r.evolved_total_text_bytes,
            r.total_text_bytes_saved,
            r.total_text_reduction_pct,
            r.baseline_total_insts,
            r.evolved_total_insts,
            r.total_insts_saved,
            r.mutants_killed,
            r.mutants_tested,
            r.mutant_kill_rate_pct,
            r.pareto_archive.entries().len(),
            r.receipt_blake3,
        );
    }
}

fn run_rep_transport_rsi_cli(rest: &[String]) {
    let mut out_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!("Usage: noble-lower rep-transport-rsi [--json] [--out <FILE>]");
            return;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if arg == "--out" || arg.starts_with("--out=") {
            match parse_flag_value_strict(rest, &mut i, "--out") {
                Ok(v) => out_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!(
                    "unknown argument `{arg}` for rep-transport-rsi (expected [--json] [--out <FILE>])"
                ),
                2,
            );
        }
    }

    let (receipt, _compiled_pairs) =
        match run_all_rep_transport_rsi_pairs(2_048, 128, 0x517C_C1B7_2722_0A95) {
            Ok(res) => res,
            Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
        };
    if let Err(e) = receipt.verify_receipt_blake3() {
        emit_subcmd_error(e.code, &e.to_string(), 1);
    }

    let pretty = match serde_json::to_string_pretty(&receipt) {
        Ok(s) => s,
        Err(e) => emit_subcmd_error("E_SERIALIZE", &e.to_string(), 1),
    };
    if let Some(ref p) = out_path {
        if let Err(e) = write_out_file_strict(p, pretty.as_bytes()) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }
    if as_json {
        println!("{pretty}");
    } else {
        println!(
            "rep-transport-rsi (schema={}, trust_role={}, execution_admitted={})\n  pairs: {}\n  code_bytes: {}B -> {}B (saved {:+}B)\n  insn_count: {} -> {} (saved {:+})\n  bijectivity_vectors_checked: {}\n  ssa_commutation_vectors_checked: {}\n  receipt_blake3: {}",
            receipt.schema,
            receipt.trust_role,
            receipt.execution_admitted,
            receipt.pairs.len(),
            receipt.total_baseline_code_bytes,
            receipt.total_transformed_code_bytes,
            receipt.total_code_bytes_saved,
            receipt.total_baseline_insn_count,
            receipt.total_transformed_insn_count,
            receipt.total_insn_count_saved,
            receipt.total_bijectivity_vectors_checked,
            receipt.total_ssa_commutation_vectors_checked,
            receipt.receipt_blake3,
        );
        for pair in &receipt.pairs {
            println!(
                "  - {}: {}B/{}i -> {}B/{}i (saved {:+}B/{:+}i)",
                pair.rep_kind.as_str(),
                pair.baseline_code_bytes,
                pair.baseline_insn_count,
                pair.transformed_code_bytes,
                pair.transformed_insn_count,
                pair.code_bytes_saved,
                pair.insn_count_saved,
            );
        }
    }
}

fn build_opt_path_groupoid_receipt(
    repo_root: &std::path::Path,
) -> Result<OptPathGroupoidReceipt, (String, String)> {
    let suite = SelfTvValidatorSuite::load_from_repo_root(repo_root)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let cand_ra_lin = CompilerPassCandidate::new(
        "hott_ra_linear",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::LinearScanCallerFirst),
        "9-GPR linear scan regalloc",
    );
    let verdict_ra_lin = validate_candidate_with_self_tv(&suite, &cand_ra_lin)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let cand_ra_sup = CompilerPassCandidate::new(
        "hott_ra_superopt",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::SuperoptPool11Gpr),
        "11-GPR leaf superopt pool",
    );
    let verdict_ra_sup = validate_candidate_with_self_tv(&suite, &cand_ra_sup)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let cand_peep = CompilerPassCandidate::new(
        "hott_peep_alg",
        1,
        None,
        CompilerPassSpec::Peephole(PeepholePassRule::AlgebraicIdentityAndStrengthReduce),
        "LAP peephole rewrite trace",
    );
    let verdict_peep = validate_candidate_with_self_tv(&suite, &cand_peep)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    // Homotopy Class 1: real `kernels/nssa2/kv_slot_commit.nssa` across 3 parallel routes.
    let kv_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
    let kv_src = std::fs::read_to_string(&kv_path).map_err(|e| {
        (
            "E_OPT_PATH_IO".to_string(),
            format!("failed reading {}: {e}", kv_path.display()),
        )
    })?;
    let kv_prog = parse_store_world_ssa(&kv_src, &reg)
        .map_err(|e| ("E_OPT_PATH_PARSE".to_string(), e.to_string()))?;
    let kv_spec_id = format!("spec:kv_slot_commit:{}", kv_prog.ssa_blake3());

    let kv_ra = compile_store_world_regalloc(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_COMPILE".to_string(), e.to_string()))?;
    let kv_ra_insts = count_decoded_x86_insts(&kv_ra.text_bytes);
    let kv_peep = optimize_regalloc_text_with_rewrite_trace(&kv_ra.text_bytes, None)
        .map_err(|e| ("E_OPT_PATH_PEEPHOLE".to_string(), e.to_string()))?;
    let kv_peep_blake3 = blake3::hash(&kv_peep.bytes).to_hex().to_string();
    let kv_sup = compile_store_world_superopt(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_SUPEROPT".to_string(), e.to_string()))?;
    let kv_sup_insts = count_decoded_x86_insts(&kv_sup.text_bytes);
    let (kv_fast, kv_fast_bundle) = compile_store_world_fast_with_tv(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_FAST_TV".to_string(), e.to_string()))?;
    let kv_fast_insts = count_decoded_x86_insts(&kv_fast.text_bytes);
    let kv_fast_verdict =
        validate_fast_tv_bundle_with_self_tv(&suite, &kv_fast_bundle, &kv_fast.text_bytes)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let kv_node_canon = OptNodeId::new(&kv_spec_id, "canonical_ssa", kv_prog.ssa_blake3());
    let kv_cost_canon = PathCost::new(
        kv_ra.text_len.saturating_add(32),
        kv_ra.static_stack_bound_bytes.saturating_add(16),
        kv_ra_insts.saturating_add(8),
        true,
    );
    let kv_node_ra = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_ra.text_blake3);
    let kv_cost_ra = PathCost::new(
        kv_ra.text_len,
        kv_ra.static_stack_bound_bytes,
        kv_ra_insts,
        true,
    );
    let kv_node_peep = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_peep_blake3);
    let kv_cost_peep = PathCost::new(
        kv_peep.bytes.len(),
        kv_ra.static_stack_bound_bytes,
        kv_peep.insts.len(),
        true,
    );
    let kv_node_sup = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_sup.text_blake3);
    let kv_cost_sup = PathCost::new(
        kv_sup.text_len,
        kv_sup.static_stack_bound_bytes,
        kv_sup_insts,
        true,
    );
    let kv_node_fast = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_fast.text_blake3);
    let kv_cost_fast = PathCost::new(
        kv_fast.text_len,
        kv_fast.static_stack_bound_bytes,
        kv_fast_insts,
        true,
    );

    let e_kv_ra = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:regalloc_linear",
        kv_node_canon.clone(),
        kv_node_ra.clone(),
        kv_cost_canon,
        kv_cost_ra,
        &verdict_ra_lin,
    )
    .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let e_kv_peep = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:peephole_trace",
        kv_node_ra,
        kv_node_peep,
        kv_cost_ra,
        kv_cost_peep,
        &verdict_peep,
    )
    .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let path_kv_1a = OptPath::from_edge(e_kv_ra)
        .compose(&OptPath::from_edge(e_kv_peep))
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let path_kv_1b = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "kv:superopt_11gpr",
            kv_node_canon.clone(),
            kv_node_sup,
            kv_cost_canon,
            kv_cost_sup,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    let path_kv_1c = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_bundle_verdict(
            "kv:fast_codegen_tv",
            OptStepKind::RegAllocHeuristic,
            kv_node_canon,
            kv_node_fast,
            kv_cost_canon,
            kv_cost_fast,
            &kv_fast_verdict,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    // Homotopy Class 2: `Unpacked2xU32ToPackedU64` crossing a representation boundary via RepEquivWitness.
    let rep_kind = RepKind::Unpacked2xU32ToPackedU64;
    let rep_witness = RepEquivWitness::verify_bijection(rep_kind, 1_024, 0xCAFE_BABE_1234_5678)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let rep_pair =
        compile_and_verify_rep_transport_pair(rep_kind, &rep_witness, 64, 0xCAFE_BABE_1234_5678)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let rep_spec = rep_kind.spec_id();

    let unpacked_prog = parse_store_world_ssa(rep_kind.source_nssa(), &reg)
        .map_err(|e| ("E_OPT_PATH_PARSE".to_string(), e.to_string()))?;
    let unpacked_sup = compile_store_world_superopt(&unpacked_prog)
        .map_err(|e| ("E_OPT_PATH_SUPEROPT".to_string(), e.to_string()))?;
    let unpacked_sup_insts = count_decoded_x86_insts(&unpacked_sup.text_bytes);
    let unpacked_peep =
        optimize_regalloc_text_with_rewrite_trace(&rep_pair.baseline_text_bytes, None)
            .map_err(|e| ("E_OPT_PATH_PEEPHOLE".to_string(), e.to_string()))?;
    let unpacked_peep_blake3 = blake3::hash(&unpacked_peep.bytes).to_hex().to_string();

    let rep_node_src = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.source_ssa_blake3,
    );
    let rep_cost_src = PathCost::new(
        rep_pair.summary.baseline_code_bytes.saturating_add(48),
        rep_pair.summary.baseline_stack_bytes.saturating_add(16),
        rep_pair.summary.baseline_insn_count.saturating_add(10),
        true,
    );
    let rep_node_ra = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.baseline_text_blake3,
    );
    let rep_cost_ra = PathCost::new(
        rep_pair.summary.baseline_code_bytes,
        rep_pair.summary.baseline_stack_bytes,
        rep_pair.summary.baseline_insn_count,
        true,
    );
    let rep_node_peep = OptNodeId::new(rep_spec, rep_kind.source_repr_tag(), &unpacked_peep_blake3);
    let rep_cost_peep = PathCost::new(
        unpacked_peep.bytes.len(),
        rep_pair.summary.baseline_stack_bytes,
        unpacked_peep.insts.len(),
        true,
    );
    let rep_node_sup = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &unpacked_sup.text_blake3,
    );
    let rep_cost_sup = PathCost::new(
        unpacked_sup.text_len,
        unpacked_sup.static_stack_bound_bytes,
        unpacked_sup_insts,
        true,
    );
    let rep_node_packed_ssa = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.target_ssa_blake3,
    );
    let rep_cost_packed_ssa = PathCost::new(
        rep_pair.summary.transformed_regalloc_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_regalloc_insn_count,
        true,
    );
    let rep_node_packed_opt = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.transformed_text_blake3,
    );
    let rep_cost_packed_opt = PathCost::new(
        rep_pair.summary.transformed_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_insn_count,
        true,
    );

    let path_rep_2a = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_regalloc",
            rep_node_src.clone(),
            rep_node_ra.clone(),
            rep_cost_src,
            rep_cost_ra,
            &verdict_ra_lin,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_peephole",
            rep_node_ra,
            rep_node_peep,
            rep_cost_ra,
            rep_cost_peep,
            &verdict_peep,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    ))
    .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let path_rep_2b = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_superopt",
            rep_node_src.clone(),
            rep_node_sup,
            rep_cost_src,
            rep_cost_sup,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    let path_rep_2c = OptPath::from_edge(
        VerifiedOptEdge::from_rep_equiv_witness(
            "rep:unpacked2xu32_to_packed_u64",
            rep_node_src,
            rep_node_packed_ssa.clone(),
            rep_cost_src,
            rep_cost_packed_ssa,
            &rep_witness,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:packed_superopt",
            rep_node_packed_ssa,
            rep_node_packed_opt,
            rep_cost_packed_ssa,
            rep_cost_packed_opt,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    ))
    .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let mut archive = HomotopyPathArchive::new();
    for path in [
        path_kv_1a,
        path_kv_1b,
        path_kv_1c,
        path_rep_2a,
        path_rep_2b,
        path_rep_2c,
    ] {
        archive
            .ingest_path(path)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;
    }

    let receipt = archive
        .emit_receipt()
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    receipt
        .verify_receipt_blake3()
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    Ok(receipt)
}

fn run_opt_path_groupoid_cli(rest: &[String]) {
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!(
                "Usage: noble-lower opt-path-groupoid [--repo-root <DIR>] [--json] [--out <FILE>]"
            );
            return;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if arg == "--repo-root" || arg.starts_with("--repo-root=") {
            match parse_flag_value_strict(rest, &mut i, "--repo-root") {
                Ok(v) => repo_root_arg = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else if arg == "--out" || arg.starts_with("--out=") {
            match parse_flag_value_strict(rest, &mut i, "--out") {
                Ok(v) => out_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!(
                    "unknown argument `{arg}` for opt-path-groupoid (expected [--repo-root <DIR>] [--json] [--out <FILE>])"
                ),
                2,
            );
        }
    }

    let repo_root = match resolve_repo_root_for_cli(repo_root_arg) {
        Ok(r) => r,
        Err(e) => emit_subcmd_error("E_OPT_PATH_REPO_ROOT", &e, 1),
    };
    let receipt = match build_opt_path_groupoid_receipt(&repo_root) {
        Ok(r) => r,
        Err((code, detail)) => emit_subcmd_error(&code, &detail, 1),
    };

    let pretty = match serde_json::to_string_pretty(&receipt) {
        Ok(s) => s,
        Err(e) => emit_subcmd_error("E_SERIALIZE", &e.to_string(), 1),
    };
    if let Some(ref p) = out_path {
        if let Err(e) = write_out_file_strict(p, pretty.as_bytes()) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }
    if as_json {
        println!("{pretty}");
    } else {
        println!(
            "opt-path-groupoid (schema={}, trust_role={}, execution_admitted={})\n  homotopy_classes: {}\n  paths_ingested: {} (unique={}, homotopic_dedup={})\n  receipt_blake3: {}",
            receipt.schema,
            receipt.trust_role,
            receipt.execution_admitted,
            receipt.homotopy_class_count,
            receipt.total_paths_ingested,
            receipt.unique_canonical_paths,
            receipt.homotopic_paths_deduplicated,
            receipt.receipt_blake3,
        );
        for class in &receipt.classes {
            println!(
                "  - spec={} trajectories={} dedup={} winner_repr={} cost={}B/{}i/stack={}B",
                class.spec_id,
                class.trajectory_count,
                class.homotopic_dedup_count,
                class.winner.dst_repr_tag,
                class.winner.cost.code_bytes,
                class.winner.cost.insn_count,
                class.winner.cost.stack_bytes,
            );
        }
    }
}

fn run_pack_multi_target_cli(rest: &[String]) {
    let mut ssa_path: Option<PathBuf> = None;
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut out_nfat_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!("Usage: noble-lower pack-multi-target [--ssa <FILE.nssa>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]");
            return;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if arg == "--ssa" || arg.starts_with("--ssa=") {
            match parse_flag_value_strict(rest, &mut i, "--ssa") {
                Ok(v) => ssa_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else if arg == "--repo-root" || arg.starts_with("--repo-root=") {
            match parse_flag_value_strict(rest, &mut i, "--repo-root") {
                Ok(v) => repo_root_arg = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else if arg == "--out" || arg.starts_with("--out=") {
            match parse_flag_value_strict(rest, &mut i, "--out") {
                Ok(v) => out_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else if arg == "--out-nfat" || arg.starts_with("--out-nfat=") {
            match parse_flag_value_strict(rest, &mut i, "--out-nfat") {
                Ok(v) => out_nfat_path = Some(PathBuf::from(v)),
                Err(e) => emit_subcmd_error("E_USAGE", &e, 2),
            }
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!(
                    "unknown argument `{arg}` for pack-multi-target (expected [--ssa <FILE.nssa>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>])"
                ),
                2,
            );
        }
    }

    let nssa_src = if let Some(ref p) = ssa_path {
        match std::fs::read_to_string(p) {
            Ok(s) => s,
            Err(e) => emit_subcmd_error(
                "E_MULTI_TARGET_IO",
                &format!("failed reading `{}`: {e}", p.display()),
                1,
            ),
        }
    } else if let Some(ref root) = repo_root_arg {
        let default_kernel = root.join("kernels/fleet/rising_tide_promotion_gate.nssa");
        match std::fs::read_to_string(&default_kernel) {
            Ok(s) => s,
            Err(e) => emit_subcmd_error(
                "E_MULTI_TARGET_IO",
                &format!("failed reading `{}`: {e}", default_kernel.display()),
                1,
            ),
        }
    } else if let Ok(root) = resolve_repo_root_for_cli(None) {
        let default_kernel = root.join("kernels/fleet/rising_tide_promotion_gate.nssa");
        match std::fs::read_to_string(&default_kernel) {
            Ok(s) => s,
            Err(_) => DEFAULT_MULTI_TARGET_NSSA_FALLBACK.to_string(),
        }
    } else {
        DEFAULT_MULTI_TARGET_NSSA_FALLBACK.to_string()
    };

    let bundle = match lower_nssa_to_multi_target_npkg_v3(&nssa_src) {
        Ok(b) => b,
        Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
    };
    if let Err(e) = verify_multi_target_bundle(&bundle) {
        emit_subcmd_error(e.code, &e.to_string(), 1);
    }
    let nfat_bytes = match assemble_nfat_v3_slices(&bundle) {
        Ok(b) => b,
        Err(e) => emit_subcmd_error(e.code, &e.to_string(), 1),
    };
    if let Some(ref p) = out_nfat_path {
        if let Err(e) = write_out_file_strict(p, &nfat_bytes) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }

    let MultiTargetNpkgBundle {
        schema,
        compiler_trust_role,
        independent_kernel_verified,
        execution_admitted,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slices,
        bundle_blake3,
    } = bundle;

    if independent_kernel_verified || execution_admitted {
        emit_subcmd_error(
            "E_MULTI_TARGET_DISHONEST_TRUST_ROLE",
            "untrusted noble-lower multi-target bundle must never claim verification or admission",
            1,
        );
    }

    let targets: Vec<String> = slices.iter().map(|s| s.target_tag.clone()).collect();
    let slice_summaries: Vec<PackMultiTargetSliceSummary> = slices
        .into_iter()
        .map(|slice| {
            let MultiTargetSlice {
                target,
                target_tag,
                abi_name,
                spec_id,
                fn_name,
                verification_tier,
                residual_assumptions,
                payload_bytes: _,
                payload_len,
                payload_blake3,
                slice_blake3,
                static_stack_bound_bytes,
                instruction_or_op_count,
                lap_roundtrip_verified,
                rtl_metadata,
            } = slice;
            PackMultiTargetSliceSummary {
                target,
                target_tag,
                abi_name,
                spec_id,
                fn_name,
                verification_tier,
                residual_assumptions,
                payload_len,
                payload_blake3,
                slice_blake3,
                static_stack_bound_bytes,
                instruction_or_op_count,
                lap_roundtrip_verified,
                rtl_metadata,
            }
        })
        .collect();

    let report = PackMultiTargetCliReport {
        schema,
        compiler_trust_role,
        independent_kernel_verified: false,
        execution_admitted: false,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slice_count: slice_summaries.len(),
        targets,
        nfat_magic: "NFAT".to_string(),
        nfat_version: MULTI_TARGET_NFAT_VERSION,
        nfat_bytes_len: nfat_bytes.len(),
        nfat_blake3: blake3::hash(&nfat_bytes).to_hex().to_string(),
        bundle_blake3,
        slices: slice_summaries,
    };

    let pretty = match serde_json::to_string_pretty(&report) {
        Ok(s) => s,
        Err(e) => emit_subcmd_error("E_SERIALIZE", &e.to_string(), 1),
    };
    if let Some(ref p) = out_path {
        if let Err(e) = write_out_file_strict(p, pretty.as_bytes()) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }
    if as_json {
        println!("{pretty}");
    } else {
        println!(
            "pack-multi-target (schema={}, trust_role={}, execution_admitted={})\n  fn_name: {} (arity={})\n  spec_id: {}\n  slices: {} ({})\n  nfat_v{}: {}B (blake3={})\n  bundle_blake3: {}",
            report.schema,
            report.compiler_trust_role,
            report.execution_admitted,
            report.fn_name,
            report.arity,
            report.spec_id,
            report.slice_count,
            report.targets.join(", "),
            report.nfat_version,
            report.nfat_bytes_len,
            report.nfat_blake3,
            report.bundle_blake3,
        );
        for s in &report.slices {
            println!(
                "  - {:<8} tier={} payload={}B ops={} stack={}B abi={}",
                s.target_tag,
                s.verification_tier.canonical_name(),
                s.payload_len,
                s.instruction_or_op_count,
                s.static_stack_bound_bytes,
                s.abi_name,
            );
        }
    }
}

fn run_publish_store_cli(args: &[String]) {
    let mut store_dir: Option<PathBuf> = None;
    let mut npkg_path: Option<PathBuf> = None;
    let mut verify_roundtrip = false;
    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--store-dir" => {
                i += 1;
                store_dir = args.get(i).map(PathBuf::from);
            }
            "--npkg" => {
                i += 1;
                npkg_path = args.get(i).map(PathBuf::from);
            }
            "--verify-roundtrip" => verify_roundtrip = true,
            "--json" => json_mode = true,
            "-h" | "--help" => {
                println!(
                    "Usage: noble-lower publish-store --store-dir <DIR> --npkg <FILE> [--verify-roundtrip] [--json]"
                );
                return;
            }
            other => {
                eprintln!("publish-store: unknown argument `{other}`");
                std::process::exit(2);
            }
        }
        i += 1;
    }
    let (Some(store_dir), Some(npkg_path)) = (store_dir, npkg_path) else {
        eprintln!("publish-store: requires --store-dir <DIR> and --npkg <FILE>");
        std::process::exit(2);
    };
    let npkg_bytes = match std::fs::read(&npkg_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("publish-store: failed to read `{}`: {e}", npkg_path.display());
            std::process::exit(1);
        }
    };
    let payload = noble_lower::noble_store_publish::UniversalGpuNobleStorePayload {
        npkg_v3_bytes: &npkg_bytes,
        spirv_nfat_v3_bytes: b"nfat-spirv-placeholder",
        metal_nfat_v3_bytes: b"nfat-metal-placeholder",
        ptx_nfat_v3_bytes: b"nfat-ptx-placeholder",
        base_checkpoint_bytes: b"base-checkpoint-placeholder",
        lms_pubkey_bytes: b"lms-pubkey-placeholder",
        lms_sig_bytes: b"lms-sig-placeholder",
        lut_meaning_pin_bytes: b"lut-pin-placeholder",
        xnor_meaning_pin_bytes: b"xnor-pin-placeholder",
        gpu_vcgen_lean_cert_bytes: b"gpu-vcgen-placeholder",
        spirv_slice_count: 1,
        metal_slice_count: 1,
        ptx_slice_count: 1,
        fn_inputs: Vec::new(),
    };
    let report = match noble_lower::noble_store_publish::publish_universal_gpu_to_noble_store(
        &store_dir, &payload,
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("publish-store: publish failed: {e}");
            std::process::exit(1);
        }
    };
    if verify_roundtrip {
        if let Err(e) =
            noble_lower::noble_store_publish::verify_noble_store_hostile_roundtrip(&store_dir)
        {
            eprintln!("publish-store: hostile roundtrip verification failed: {e}");
            std::process::exit(1);
        }
    }
    if json_mode {
        match serde_json::to_string_pretty(&report.manifest) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("publish-store: json serialize failed: {e}");
                std::process::exit(1);
            }
        }
    } else {
        println!(
            "publish-store PASS: manifest_blake3={} logical_bytes={} chunks_total={} roundtrip={}",
            report.manifest.manifest_blake3,
            report.total_logical_bytes,
            report.base_checkpoint_chunks_total,
            verify_roundtrip
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-lower 0.1.0");
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h" | "help") {
        println!("{}", noble_lower_usage_text());
        return;
    }
    if args.get(1).map(String::as_str) == Some("evolve-passes") {
        run_evolve_passes_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("rep-transport-rsi") {
        run_rep_transport_rsi_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("opt-path-groupoid") {
        run_opt_path_groupoid_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("pack-multi-target") {
        run_pack_multi_target_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("publish-store") {
        run_publish_store_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("synth-check-nvme") {
        noble_synth_check::main();
        return;
    }
    if args.get(1).map(String::as_str) == Some("propagate-hash") {
        noble_lower::propagate_hash::run_propagate_hash_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("refinement-store")
        && args.get(2).map(String::as_str) == Some("propagate-hash")
    {
        noble_lower::propagate_hash::run_propagate_hash_cli(&args[3..]);
        return;
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    if args.get(1).map(String::as_str) == Some("compile-store-world-superopt") {
        let rest = &args[2..];
        let ssa_path = cli_arg_val(rest, "--ssa")
            .or_else(|| cli_arg_val(rest, "--nssa"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let Some(ssa_path) = ssa_path else {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-store-world-superopt requires --ssa <FILE.nssa> [--out-elf <OUT.so>] [--out-bin <RAW.bin>] [--out-witness <WITNESS.json>] [--out-locations <LOCATIONS.json>] [--out-json <RECEIPT.json>] [--fn-name <SYM>]"
                })
            );
            std::process::exit(2);
        };
        let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
        let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
        let out_locations = cli_arg_val(rest, "--out-locations").map(PathBuf::from);
        let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
        let fn_name_override = cli_arg_val(rest, "--fn-name");

        let ssa_src = match std::fs::read_to_string(&ssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed reading {}: {e}", ssa_path.display())
                    })
                );
                std::process::exit(1);
            }
        };

        let artifact = match compile_store_world_ssa_superopt(&ssa_src, fn_name_override.as_deref())
        {
            Ok(a) => a,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                );
                std::process::exit(1);
            }
        };
        let baseline =
            match compile_store_world_ssa_to_linked_elf(&ssa_src, fn_name_override.as_deref()) {
                Ok(b) => b,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(1);
                }
            };

        if let Some(ref p) = out_elf {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.elf_bytes) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_bin {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.text_bytes) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_witness {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let witness_json = serde_json::to_string_pretty(&artifact.witness).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &witness_json) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_locations {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let locations_json = serde_json::to_string(&artifact.locations).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &locations_json) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }

        let cli_out = build_superopt_cli_output(
            &artifact,
            baseline.caller_len,
            baseline.frame_bytes,
            SuperoptCliOutputs {
                elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
                bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
                witness_path: out_witness.as_ref().map(|p| p.display().to_string()),
                locations_path: out_locations.as_ref().map(|p| p.display().to_string()),
            },
        );
        let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
        if let Some(ref p) = out_json {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &out_str) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_SUPEROPT_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        println!("{out_str}");
        return;
    }
    if args.get(1).map(String::as_str) == Some("compile-wasm") {
        let rest = &args[2..];
        let ssa_path = cli_arg_val(rest, "--ssa")
            .or_else(|| cli_arg_val(rest, "--nssa"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let out_wasm = cli_arg_val(rest, "--out")
            .or_else(|| cli_arg_val(rest, "--out-wasm"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let Some(ssa_path) = ssa_path else {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-wasm requires --ssa <FILE.nssa> --out <OUT.wasm> [--min-pages N] [--max-pages N]"
                })
            );
            std::process::exit(2);
        };
        let Some(out_wasm) = out_wasm else {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-wasm requires --out <OUT.wasm>"
                })
            );
            std::process::exit(2);
        };
        let min_pages: u32 = match cli_arg_val(rest, "--min-pages") {
            Some(raw) => match raw.parse::<u32>() {
                Ok(v) => v,
                Err(e) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_USAGE",
                            "error": format!("invalid --min-pages `{raw}`: {e}")
                        })
                    );
                    std::process::exit(2);
                }
            },
            None => 1,
        };
        let max_pages: Option<u32> = match cli_arg_val(rest, "--max-pages") {
            Some(raw) => match raw.parse::<u32>() {
                Ok(v) => Some(v),
                Err(e) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_USAGE",
                            "error": format!("invalid --max-pages `{raw}`: {e}")
                        })
                    );
                    std::process::exit(2);
                }
            },
            None => Some(4),
        };
        let src = match std::fs::read_to_string(&ssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_IO",
                        "error": format!("read {}: {e}", ssa_path.display())
                    })
                );
                std::process::exit(1);
            }
        };
        let opts = match noble_lower::wasm_emit::WasmEmitOptions::defined_memory(min_pages, max_pages) {
            Ok(o) => o,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": e.code,
                        "error": e.message
                    })
                );
                std::process::exit(1);
            }
        };
        let art = match noble_lower::wasm_emit::lower_store_world_source_to_wasm(&src, &opts) {
            Ok(a) => a,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": e.code,
                        "error": e.message
                    })
                );
                std::process::exit(1);
            }
        };
        if let Err(e) = noble_lower::wasm_emit::validate_wasm_module_bytes(
            &art.wasm_bytes,
            &noble_lower::wasm_emit::WasmImportPolicy::deny_all(),
        ) {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": e.code,
                    "error": e.message
                })
            );
            std::process::exit(1);
        }
        if let Some(parent) = out_wasm.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = std::fs::create_dir_all(parent);
            }
        }
        if let Err(e) = std::fs::write(&out_wasm, &art.wasm_bytes) {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_IO",
                    "error": format!("write {}: {e}", out_wasm.display())
                })
            );
            std::process::exit(1);
        }
        println!(
            "{}",
            serde_json::json!({
                "status": "ok",
                "fn_name": art.metadata.fn_name,
                "ssa_blake3": art.metadata.ssa_blake3,
                "out_wasm": out_wasm.display().to_string(),
                "wasm_bytes": art.wasm_bytes.len(),
                "wasm_raw_blake3": art.metadata.wasm_raw_blake3,
                "wasm_artifact_blake3": art.metadata.wasm_artifact_blake3,
                "verification_tier": art.metadata.verification_tier.canonical_name(),
                "host_wasm_jit_outside_lean_tcb": art.metadata.host_wasm_jit_outside_lean_tcb
            })
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("compile-store-world-regalloc") {
        let rest = &args[2..];
        let ssa_path = cli_arg_val(rest, "--ssa")
            .or_else(|| cli_arg_val(rest, "--nssa"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let Some(ssa_path) = ssa_path else {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-store-world-regalloc requires --ssa <FILE.nssa> [--canonical-linked-pcc] [--callee-link-table <TABLE.json>] [--callee-store <STORE.json>] [--out-elf <OUT.so>] [--out-bin <RAW.bin>] [--out-alloc-map <MAP.json>] [--out-locations <LOCATIONS.json>] [--out-json <RECEIPT.json>] [--fn-name <SYM>]"
                })
            );
            std::process::exit(2);
        };
        let canonical_linked_pcc = rest.iter().any(|a| a == "--canonical-linked-pcc");
        let callee_link_table_path = cli_arg_val(rest, "--callee-link-table")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let callee_store_path = cli_arg_val(rest, "--callee-store")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        if callee_link_table_path.is_some() && callee_store_path.is_some() {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-store-world-regalloc accepts at most one of --callee-link-table or --callee-store"
                })
            );
            std::process::exit(2);
        }
        let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
        let out_alloc_map = cli_arg_val(rest, "--out-alloc-map").map(PathBuf::from);
        let out_locations = cli_arg_val(rest, "--out-locations").map(PathBuf::from);
        let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
        let fn_name_override = cli_arg_val(rest, "--fn-name");

        let ssa_src = match std::fs::read_to_string(&ssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed reading {}: {e}", ssa_path.display())
                    })
                );
                std::process::exit(1);
            }
        };

        if canonical_linked_pcc || callee_link_table_path.is_some() || callee_store_path.is_some() {
            if out_locations.is_some() {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_USAGE",
                        "error": "compile-store-world-regalloc --out-locations supports leaf builds only (no --canonical-linked-pcc, --callee-link-table or --callee-store)"
                    })
                );
                std::process::exit(2);
            }
            let emit_mode = if canonical_linked_pcc {
                RegallocEmitMode::CanonicalLinkedPcc
            } else {
                RegallocEmitMode::OptimizedLeaf
            };
            let (artifact, baseline_caller_len, baseline_linked_text_len, baseline_frame_bytes) =
                if let Some(ref table_path) = callee_link_table_path {
                    let link_table = match load_sw_link_input_table_from_path(table_path) {
                        Ok(t) => t,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    let art = match compile_store_world_regalloc_ssa_with_link_table(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        &link_table,
                        RegallocCalleeAbiKind::StackStoreWorld,
                        emit_mode,
                    ) {
                        Ok(a) => a,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    let baseline = match compile_store_world_ssa_with_link_inputs(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        &link_table,
                    ) {
                        Ok(b) => b,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    (
                        art,
                        baseline.caller_len,
                        baseline.linked_text_len,
                        baseline.frame_bytes,
                    )
                } else if let Some(ref store_path) = callee_store_path {
                    let sw_store = match StoreWorldCalleeStore::load_from_path(store_path) {
                        Ok(s) => s,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    let art = match compile_store_world_regalloc_ssa_with_store(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        Some(&sw_store),
                        emit_mode,
                    ) {
                        Ok(a) => a,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    let baseline = match compile_store_world_ssa_with_sw_store(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        Some(&sw_store),
                    ) {
                        Ok(b) => b,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    (
                        art,
                        baseline.caller_len,
                        baseline.linked_text_len,
                        baseline.frame_bytes,
                    )
                } else {
                    let art = match compile_store_world_regalloc_ssa_with_store(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        None,
                        emit_mode,
                    ) {
                        Ok(a) => a,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    let baseline = match compile_store_world_ssa_to_linked_elf(
                        &ssa_src,
                        fn_name_override.as_deref(),
                    ) {
                        Ok(b) => b,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                            );
                            std::process::exit(1);
                        }
                    };
                    (
                        art,
                        baseline.caller_len,
                        baseline.linked_text_len,
                        baseline.frame_bytes,
                    )
                };

            if let Some(ref p) = out_elf {
                if let Some(parent) = p.parent() {
                    if !parent.as_os_str().is_empty() {
                        let _ = std::fs::create_dir_all(parent);
                    }
                }
                if let Err(e) = std::fs::write(p, &artifact.elf_bytes) {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_REGALLOC_IO",
                            "error": format!("failed writing {}: {e}", p.display())
                        })
                    );
                    std::process::exit(1);
                }
            }
            if let Some(ref p) = out_bin {
                if let Some(parent) = p.parent() {
                    if !parent.as_os_str().is_empty() {
                        let _ = std::fs::create_dir_all(parent);
                    }
                }
                if let Err(e) = std::fs::write(p, &artifact.linked_text_bytes) {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_REGALLOC_IO",
                            "error": format!("failed writing {}: {e}", p.display())
                        })
                    );
                    std::process::exit(1);
                }
            }
            if let Some(ref p) = out_alloc_map {
                if let Some(parent) = p.parent() {
                    if !parent.as_os_str().is_empty() {
                        let _ = std::fs::create_dir_all(parent);
                    }
                }
                let map_json = if let Some(ref linked_map) = artifact.linked_alloc_map {
                    serde_json::to_string_pretty(linked_map).unwrap_or_default()
                } else {
                    serde_json::to_string_pretty(&artifact.alloc_map).unwrap_or_default()
                };
                if let Err(e) = std::fs::write(p, &map_json) {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_REGALLOC_IO",
                            "error": format!("failed writing {}: {e}", p.display())
                        })
                    );
                    std::process::exit(1);
                }
            }

            let cli_out = build_regalloc_linked_cli_output(
                &artifact,
                baseline_caller_len,
                baseline_linked_text_len,
                baseline_frame_bytes,
                RegallocCliOutputs {
                    elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
                    bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
                    alloc_map_path: out_alloc_map.as_ref().map(|p| p.display().to_string()),
                    locations_path: None,
                },
            );
            let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
            if let Some(ref p) = out_json {
                if let Some(parent) = p.parent() {
                    if !parent.as_os_str().is_empty() {
                        let _ = std::fs::create_dir_all(parent);
                    }
                }
                if let Err(e) = std::fs::write(p, &out_str) {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "code": "E_REGALLOC_IO",
                            "error": format!("failed writing {}: {e}", p.display())
                        })
                    );
                    std::process::exit(1);
                }
            }
            println!("{out_str}");
            return;
        }

        let artifact = match compile_store_world_ssa_regalloc(&ssa_src, fn_name_override.as_deref())
        {
            Ok(a) => a,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                );
                std::process::exit(1);
            }
        };
        let baseline =
            match compile_store_world_ssa_to_linked_elf(&ssa_src, fn_name_override.as_deref()) {
                Ok(b) => b,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(1);
                }
            };

        if let Some(ref p) = out_elf {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.elf_bytes) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_bin {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.text_bytes) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_alloc_map {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let map_json = serde_json::to_string_pretty(&artifact.alloc_map).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &map_json) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_locations {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let locations_json = serde_json::to_string(&artifact.locations).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &locations_json) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }

        let cli_out = build_regalloc_cli_output(
            &artifact,
            baseline.caller_len,
            baseline.frame_bytes,
            RegallocCliOutputs {
                elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
                bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
                alloc_map_path: out_alloc_map.as_ref().map(|p| p.display().to_string()),
                locations_path: out_locations.as_ref().map(|p| p.display().to_string()),
            },
        );
        let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
        if let Some(ref p) = out_json {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &out_str) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "code": "E_REGALLOC_IO",
                        "error": format!("failed writing {}: {e}", p.display())
                    })
                );
                std::process::exit(1);
            }
        }
        println!("{out_str}");
        return;
    }
    if args.get(1).map(String::as_str) == Some("compile-store-world") {
        let rest = &args[2..];
        let ssa_path = cli_arg_val(rest, "--ssa")
            .or_else(|| cli_arg_val(rest, "--nssa"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let program_raw = cli_arg_val(rest, "--program")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"));
        if ssa_path.is_some() == program_raw.is_some() {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "code": "E_USAGE",
                    "error": "compile-store-world requires exactly one of --ssa <FILE.nssa> or --program <wire_echo_be|kv_wire_tx> [--callee-store <DIR_OR_JSON>] [--out-elf <OUT.so>] [--out-witness <WITNESS.json>] [--out-bin <RAW.bin>] [--out-json <RECEIPT.json>] [--fn-name <SYM>]"
                })
            );
            std::process::exit(2);
        }
        let callee_store_path = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
        let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
        let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
        let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
        let fn_name_override = cli_arg_val(rest, "--fn-name");

        let sw_store = match callee_store_path {
            Some(ref p) => match StoreWorldCalleeStore::load_from_path(p) {
                Ok(s) => Some(s),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(1);
                }
            },
            None => None,
        };

        let artifact = if let Some(ref sp) = ssa_path {
            let ssa_src = match std::fs::read_to_string(sp) {
                Ok(s) => s,
                Err(e) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": "E_STORE_WORLD_IO", "error": format!("failed reading {}: {e}", sp.display())})
                    );
                    std::process::exit(1);
                }
            };
            match compile_store_world_ssa_with_sw_store(
                &ssa_src,
                fn_name_override.as_deref(),
                sw_store.as_ref(),
            ) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(1);
                }
            }
        } else {
            let kind = match StoreWorldProgramKind::parse_cli(program_raw.as_deref().unwrap_or("")) {
                Ok(k) => k,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(2);
                }
            };
            match compile_store_world_program(kind, fn_name_override.as_deref()) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status": "error", "code": err.code, "error": err.message})
                    );
                    std::process::exit(1);
                }
            }
        };
        if let Some(ref p) = out_elf {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.elf_bytes) {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": "E_STORE_WORLD_IO", "error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_bin {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.linked_text_bytes) {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": "E_STORE_WORLD_IO", "error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_witness {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let wjson = serde_json::to_string_pretty(&artifact.witness).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &wjson) {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": "E_STORE_WORLD_IO", "error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        let receipt = serde_json::json!({
            "schema": "noble-lower-compile-store-world/v1",
            "status": "ok",
            "trust_role": "untrusted_compiler_zero_lean_emission",
            "artifact": artifact,
            "diagnostic_linked_text_hex": store_world_text_hex_diagnostic(&artifact),
            "outputs": {
                "elf_path": out_elf.as_ref().map(|p| p.display().to_string()),
                "bin_path": out_bin.as_ref().map(|p| p.display().to_string()),
                "witness_path": out_witness.as_ref().map(|p| p.display().to_string()),
            }
        });
        let receipt_str = serde_json::to_string_pretty(&receipt).unwrap_or_default();
        if let Some(ref p) = out_json {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &receipt_str) {
                println!(
                    "{}",
                    serde_json::json!({"status": "error", "code": "E_STORE_WORLD_IO", "error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        println!("{receipt_str}");
        return;
    }
    if matches!(
        args.get(1).map(String::as_str),
        Some("compile-linked-call") | Some("lower-call")
    ) {
        let rest = &args[2..];
        let nssa_path = match cli_arg_val(rest, "--nssa").or_else(|| cli_arg_val(rest, "--ssa")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_USAGE","error":"compile-linked-call requires --nssa <FILE.nssa> --out-elf <OUT.so> --out-witness <WITNESS.json> [--contract-impl <CONTRACT>=<IMPL>] [--callee-store <STORE.json>] [--out-json <RECEIPT.json>]"})
                );
                std::process::exit(2);
            }
        };
        let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
        let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
        let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
        let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
        let contract_impls = match parse_contract_impl_flags(rest) {
            Ok(m) => m,
            Err(msg) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_USAGE","error":msg})
                );
                std::process::exit(2);
            }
        };

        let source = match std::fs::read_to_string(&nssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_CALL_IO","error": format!("failed reading {}: {e}", nssa_path.display())})
                );
                std::process::exit(1);
            }
        };
        let reg = match CalleeRegistry::with_builtin_and_store(callee_store.as_deref()) {
            Ok(r) => r,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        let parsed = match parse_nssa_call_fn_with_contract_impls(&source, &reg, &contract_impls) {
            Ok(p) => p,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        let artifact = match compile_and_link_scalar_call(&parsed) {
            Ok(a) => a,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        if let Some(ref p) = out_elf {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            if let Err(e) = std::fs::write(p, &artifact.elf_bytes) {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_CALL_IO","error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        if let Some(ref p) = out_witness {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
            let wjson = serde_json::to_string_pretty(&artifact.witness).unwrap_or_default();
            if let Err(e) = std::fs::write(p, &wjson) {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_CALL_IO","error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        let receipt = serde_json::json!({
            "schema": "noble-lower-compile-linked-call/v1",
            "status": "ok",
            "trust_role": "untrusted_compiler_zero_lean_emission",
            "source_path": nssa_path.display().to_string(),
            "artifact": artifact,
            "diagnostic_linked_text_hex": linked_text_hex_diagnostic(&artifact),
            "outputs": {
                "elf_path": out_elf.as_ref().map(|p| p.display().to_string()),
                "witness_path": out_witness.as_ref().map(|p| p.display().to_string()),
            }
        });
        let receipt_str = serde_json::to_string_pretty(&receipt).unwrap_or_default();
        if let Some(ref p) = out_json {
            if let Err(e) = std::fs::write(p, &receipt_str) {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_CALL_IO","error": format!("failed writing {}: {e}", p.display())})
                );
                std::process::exit(1);
            }
        }
        println!("{receipt_str}");
        return;
    }
    if args.get(1).map(String::as_str) == Some("eval-linked-call") {
        let rest = &args[2..];
        let nssa_path = match cli_arg_val(rest, "--nssa").or_else(|| cli_arg_val(rest, "--ssa")) {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_USAGE","error":"eval-linked-call requires --nssa <FILE.nssa> --mem-hex <HEX> --args <a0,a1,a2,a3> [--callee-store <STORE.json>]"})
                );
                std::process::exit(2);
            }
        };
        let mem_hex = cli_arg_val(rest, "--mem-hex").unwrap_or_default();
        let args_raw = cli_arg_val(rest, "--args").unwrap_or_default();
        let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
        let contract_impls = match parse_contract_impl_flags(rest) {
            Ok(m) => m,
            Err(msg) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_USAGE","error":msg})
                );
                std::process::exit(2);
            }
        };
        let mut call_args = [0u64; 4];
        for (idx, tok) in args_raw.split(',').enumerate() {
            if idx >= 4 {
                break;
            }
            let t = tok.trim();
            if !t.is_empty() {
                let parsed_u64 = if let Some(h) = t.strip_prefix("0x") {
                    u64::from_str_radix(h, 16)
                } else {
                    t.parse::<u64>()
                };
                match parsed_u64 {
                    Ok(v) => call_args[idx] = v,
                    Err(_) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","code":"E_CALL_CLI","error": format!("invalid arg `{t}`")})
                        );
                        std::process::exit(2);
                    }
                }
            }
        }
        let source = match std::fs::read_to_string(&nssa_path) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":"E_CALL_IO","error": format!("failed reading {}: {e}", nssa_path.display())})
                );
                std::process::exit(1);
            }
        };
        let mut mem = match hex_to_bytes(&mem_hex) {
            Ok(m) => m,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        let reg = match CalleeRegistry::with_builtin_and_store(callee_store.as_deref()) {
            Ok(r) => r,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        let parsed = match parse_nssa_call_fn_with_contract_impls(&source, &reg, &contract_impls) {
            Ok(p) => p,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        match eval_scalar_call_fn(&parsed, call_args, &mut mem) {
            Ok(ret) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "ok",
                        "fn_name": parsed.fn_name,
                        "depth": parsed.depth,
                        "ret_u64": ret,
                        "ret_u64_str": ret.to_string(),
                        "ret_hex": format!("0x{ret:016x}"),
                    }))
                    .unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        }
        return;
    }
    if args.get(1).map(String::as_str) == Some("linked-callee-registry") {
        let rest = &args[2..];
        let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
        let reg = match CalleeRegistry::with_builtin_and_store(callee_store.as_deref()) {
            Ok(r) => r,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","code":err.code,"error":err.message})
                );
                std::process::exit(1);
            }
        };
        let entries: Vec<_> = reg
            .all()
            .iter()
            .map(|r| {
                serde_json::json!({
                    "canonical_name": r.canonical_name,
                    "depth": r.depth,
                    "lean_contract_ident": r.lean_contract_ident,
                    "ssa_blake3": r.ssa_blake3,
                    "raw_text_blake3": r.raw_text_blake3,
                    "text_blake3": r.text_blake3,
                    "byte_len": r.text_bytes.len(),
                    "arity": r.arity,
                    "static_stack_bytes": r.static_stack_bytes,
                    "memory_effect": r.memory_effect,
                })
            })
            .collect();
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "schema": "noble-nssa1-callee-registry/v1",
                "count": entries.len(),
                "callees": entries,
            }))
            .unwrap_or_default()
        );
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
    if args.get(1).map(String::as_str) == Some("emit-literal-find-avx2") {
        let rest = &args[2..];
        let flag = |name: &str| {
            cli_arg_val(rest, name).filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
        };
        let Some(ssa_path) = flag("--ssa").map(PathBuf::from) else {
            println!(
                "{}",
                serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-literal-find-avx2 requires --ssa <FILE.nssa> [--fn-name <SYM>] [--out-elf <OUT.so>] [--out-bin <RAW.bin>]"})
            );
            std::process::exit(2);
        };
        let eargs = EmitLiteralFindAvx2Args {
            ssa_path,
            fn_name: flag("--fn-name"),
            out_elf: flag("--out-elf").map(PathBuf::from),
            out_bin: flag("--out-bin").map(PathBuf::from),
        };
        match run_emit_literal_find_avx2(&eargs) {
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
    if args.get(1).map(String::as_str) == Some("emit-fnv1a-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-fnv1a-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-fnv1a-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-fnv1a-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        match run_emit_fnv1a_pcc(&EmitFnv1aPccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        }) {
            Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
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
    if args.get(1).map(String::as_str) == Some("emit-rfc1071-cksum-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-rfc1071-cksum-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-rfc1071-cksum-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-rfc1071-cksum-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        match run_emit_rfc1071_cksum_pcc(&EmitRfc1071CksumPccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        }) {
            Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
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
    if args.get(1).map(String::as_str) == Some("emit-bytes-eq-pcc") {
        let rest = &args[2..];
        let ssa_path = match cli_arg_val(rest, "--ssa") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-bytes-eq-pcc requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        let fn_name = match cli_arg_val(rest, "--fn") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-bytes-eq-pcc requires --fn <FN_NAME>"})
                );
                std::process::exit(2);
            }
        };
        let out_elf_path = match cli_arg_val(rest, "--out-elf") {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","compiled":false,"error_code":"E_USAGE","error":"emit-bytes-eq-pcc requires --out-elf <PATH>"})
                );
                std::process::exit(2);
            }
        };
        match run_emit_bytes_eq_pcc(&EmitBytesEqPccArgs {
            ssa_path,
            fn_name,
            out_elf_path,
        }) {
            Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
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
    if matches!(
        args.get(1).map(String::as_str),
        Some("build-unikernel" | "build-pvh-unikernel")
    ) {
        let rest = &args[2..];
        let fnv1a_pcc_path = cli_arg_val(rest, "--fnv1a-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let fnv1a_expected_blake3 = cli_arg_val(rest, "--fnv1a-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let fnv1a_fn_name =
            cli_arg_val(rest, "--fnv1a-fn").unwrap_or_else(|| DEFAULT_FNV1A_FN.to_string());
        let bytes_eq_pcc_path = cli_arg_val(rest, "--bytes-eq-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let bytes_eq_expected_blake3 = cli_arg_val(rest, "--bytes-eq-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let bytes_eq_fn_name =
            cli_arg_val(rest, "--bytes-eq-fn").unwrap_or_else(|| DEFAULT_BYTES_EQ_FN.to_string());
        let cksum_pcc_path = cli_arg_val(rest, "--cksum-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let cksum_expected_blake3 = cli_arg_val(rest, "--cksum-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let cksum_fn_name =
            cli_arg_val(rest, "--cksum-fn").unwrap_or_else(|| DEFAULT_CKSUM_FN.to_string());
        let virtio_consume_pcc_path = cli_arg_val(rest, "--virtio-consume-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let virtio_consume_expected_blake3 = cli_arg_val(rest, "--virtio-consume-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let virtio_consume_fn_name = cli_arg_val(rest, "--virtio-consume-fn")
            .unwrap_or_else(|| DEFAULT_VIRTIO_CONSUME_FN.to_string());
        let virtio_recycle_pcc_path = cli_arg_val(rest, "--virtio-recycle-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let virtio_recycle_expected_blake3 = cli_arg_val(rest, "--virtio-recycle-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let virtio_recycle_fn_name = cli_arg_val(rest, "--virtio-recycle-fn")
            .unwrap_or_else(|| DEFAULT_VIRTIO_RECYCLE_FN.to_string());
        let virtio_tx_reclaim_pcc_path = cli_arg_val(rest, "--virtio-tx-reclaim-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let virtio_tx_reclaim_expected_blake3 =
            cli_arg_val(rest, "--virtio-tx-reclaim-expected-blake3")
                .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let virtio_tx_reclaim_fn_name = cli_arg_val(rest, "--virtio-tx-reclaim-fn")
            .unwrap_or_else(|| DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string());
        let virtio_tx_submit_pcc_path = cli_arg_val(rest, "--virtio-tx-submit-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let virtio_tx_submit_expected_blake3 =
            cli_arg_val(rest, "--virtio-tx-submit-expected-blake3")
                .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let virtio_tx_submit_fn_name = cli_arg_val(rest, "--virtio-tx-submit-fn")
            .unwrap_or_else(|| DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string());
        let resp_cmd_router_pcc_path = cli_arg_val(rest, "--resp-cmd-router-elf")
            .or_else(|| cli_arg_val(rest, "--resp-cmd-router-pcc"))
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let resp_cmd_router_expected_blake3 = cli_arg_val(rest, "--resp-cmd-router-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let resp_cmd_router_fn_name = cli_arg_val(rest, "--resp-cmd-router-fn")
            .unwrap_or_else(|| DEFAULT_RESP_CMD_ROUTER_FN.to_string());
        let is_4kernel_cli = fnv1a_pcc_path.is_some()
            || bytes_eq_pcc_path.is_some()
            || cksum_pcc_path.is_some()
            || virtio_consume_pcc_path.is_some()
            || virtio_recycle_pcc_path.is_some()
            || virtio_tx_reclaim_pcc_path.is_some()
            || virtio_tx_submit_pcc_path.is_some()
            || resp_cmd_router_pcc_path.is_some();

        let k1_pcc_path = cli_arg_val(rest, "--k1-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let k1_expected_blake3 = cli_arg_val(rest, "--k1-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));
        let k5_pcc_path = cli_arg_val(rest, "--k5-pcc")
            .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
            .map(PathBuf::from);
        let k5_expected_blake3 = cli_arg_val(rest, "--k5-expected-blake3")
            .filter(|h| !h.trim().is_empty() && !h.starts_with("--"));

        if !is_4kernel_cli {
            if k1_pcc_path.is_none() {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k1-pcc <PATH> --k1-expected-blake3 <HEX> --k5-pcc <PATH> --k5-expected-blake3 <HEX> --output <PATH> [--mode <selftest|resp-server>] [--diagnostic-mode <normal|wx-write-fault|wx-write-fault-page1|guard-read-fault|tamper-rx-hash|stub-indexer|stub-cksum|stub-virtio-consume|stub-cmd-router|tamper-resp-cmd-router>] [--clang <PATH>] [--lld <PATH>]"})
                );
                std::process::exit(2);
            }
            if k1_expected_blake3.is_none() {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k1-expected-blake3 <HEX>"})
                );
                std::process::exit(2);
            }
            if k5_pcc_path.is_none() {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k5-pcc <PATH>"})
                );
                std::process::exit(2);
            }
            if k5_expected_blake3.is_none() {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-unikernel requires --k5-expected-blake3 <HEX>"})
                );
                std::process::exit(2);
            }
        }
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
        let diagnostic_mode = match cli_arg_val(rest, "--diagnostic-mode")
            .or_else(|| cli_arg_val(rest, "--diagnostic"))
        {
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
            fnv1a_pcc_path,
            fnv1a_expected_blake3,
            fnv1a_fn_name,
            bytes_eq_pcc_path,
            bytes_eq_expected_blake3,
            bytes_eq_fn_name,
            cksum_pcc_path,
            cksum_expected_blake3,
            cksum_fn_name,
            virtio_consume_pcc_path,
            virtio_consume_expected_blake3,
            virtio_consume_fn_name,
            virtio_recycle_pcc_path,
            virtio_recycle_expected_blake3,
            virtio_recycle_fn_name,
            virtio_tx_reclaim_pcc_path,
            virtio_tx_reclaim_expected_blake3,
            virtio_tx_reclaim_fn_name,
            virtio_tx_submit_pcc_path,
            virtio_tx_submit_expected_blake3,
            virtio_tx_submit_fn_name,
            resp_cmd_router_pcc_path,
            resp_cmd_router_expected_blake3,
            resp_cmd_router_fn_name,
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
    if args.get(1).map(String::as_str) == Some("build-noble-os") {
        let rest = &args[2..];
        let output_path = match cli_arg_val(rest, "--out").or_else(|| cli_arg_val(rest, "--output"))
        {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_UNIKERNEL_USAGE","error":"build-noble-os requires --out <ELF> [--vmm cloud-hypervisor|qemu] [--ip <A.B.C.D>] [--gateway <A.B.C.D>] [--resp-cmd-router-pcc <PATH> | --resp-cmd-router-elf <PATH> | --cmd-router-elf <PATH>] [--diagnostic-mode <MODE>] [--clang <PATH>] [--lld <PATH>]"})
                );
                std::process::exit(2);
            }
        };
        let vmm = match cli_arg_val(rest, "--vmm") {
            Some(raw) => match NobleOsVmmTarget::parse_cli(&raw) {
                Ok(v) => v,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => NobleOsVmmTarget::CloudHypervisor,
        };
        let guest_ip = match cli_arg_val(rest, "--ip").or_else(|| cli_arg_val(rest, "--guest-ip")) {
            Some(raw) => match parse_ipv4_octets(&raw) {
                Ok(ip) => Some(ip),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            },
            None => None,
        };
        let gateway_ip =
            match cli_arg_val(rest, "--gateway").or_else(|| cli_arg_val(rest, "--gateway-ip")) {
                Some(raw) => match parse_ipv4_octets(&raw) {
                    Ok(ip) => Some(ip),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"rejected","built":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
        let diagnostic_mode = match cli_arg_val(rest, "--diagnostic-mode")
            .or_else(|| cli_arg_val(rest, "--diagnostic"))
        {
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
        let opt_path = |flag: &str| {
            cli_arg_val(rest, flag)
                .filter(|p| !p.trim().is_empty() && !p.starts_with("--"))
                .map(PathBuf::from)
        };
        let opt_hex = |flag: &str| {
            cli_arg_val(rest, flag).filter(|h| !h.trim().is_empty() && !h.starts_with("--"))
        };
        let resp_cmd_router_pcc_path = opt_path("--resp-cmd-router-pcc")
            .or_else(|| opt_path("--resp-cmd-router-elf"))
            .or_else(|| opt_path("--cmd-router-elf"));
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
        let os_args = BuildNobleOsArgs {
            output_path,
            vmm,
            guest_ip,
            gateway_ip,
            resp_index_pcc_path: opt_path("--resp-index-pcc"),
            resp_index_expected_blake3: opt_hex("--resp-index-expected-blake3"),
            fnv1a_pcc_path: opt_path("--fnv1a-pcc"),
            fnv1a_expected_blake3: opt_hex("--fnv1a-expected-blake3"),
            bytes_eq_pcc_path: opt_path("--bytes-eq-pcc"),
            bytes_eq_expected_blake3: opt_hex("--bytes-eq-expected-blake3"),
            cksum_pcc_path: opt_path("--cksum-pcc"),
            cksum_expected_blake3: opt_hex("--cksum-expected-blake3"),
            virtio_consume_pcc_path: opt_path("--virtio-consume-pcc"),
            virtio_consume_expected_blake3: opt_hex("--virtio-consume-expected-blake3"),
            virtio_recycle_pcc_path: opt_path("--virtio-recycle-pcc"),
            virtio_recycle_expected_blake3: opt_hex("--virtio-recycle-expected-blake3"),
            virtio_tx_reclaim_pcc_path: opt_path("--virtio-tx-reclaim-pcc"),
            virtio_tx_reclaim_expected_blake3: opt_hex("--virtio-tx-reclaim-expected-blake3"),
            virtio_tx_submit_pcc_path: opt_path("--virtio-tx-submit-pcc"),
            virtio_tx_submit_expected_blake3: opt_hex("--virtio-tx-submit-expected-blake3"),
            resp_cmd_router_pcc_path,
            resp_cmd_router_expected_blake3: opt_hex("--resp-cmd-router-expected-blake3"),
            diagnostic_mode,
            clang_bin,
            lld_bin,
        };
        match run_build_noble_os(&os_args) {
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
    if args.get(1).map(String::as_str) == Some("build-pure-noble-os") {
        let rest = &args[2..];
        let output_path = match cli_arg_val(rest, "--out").or_else(|| cli_arg_val(rest, "--output"))
        {
            Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
            _ => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","built":false,"error_code":"E_PURE_OS_USAGE","error":"build-pure-noble-os requires --out <ELF>"})
                );
                std::process::exit(2);
            }
        };
        let has_nvme_ssa_flag = rest
            .iter()
            .any(|a| a == "--nvme-queue-ssa" || a.starts_with("--nvme-queue-ssa="));
        let nvme_queue_ssa = if has_nvme_ssa_flag {
            match cli_arg_val(rest, "--nvme-queue-ssa") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => Some(PathBuf::from(p)),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","built":false,"error_code":"E_PURE_OS_USAGE","error":"--nvme-queue-ssa requires <PATH.nssa>"})
                    );
                    std::process::exit(2);
                }
            }
        } else {
            None
        };
        let is_r5_hw_composed = cli_has_flag(rest, "--r5-hw-composed");
        if nvme_queue_ssa.is_some() && !is_r5_hw_composed {
            println!(
                "{}",
                serde_json::json!({"status":"error","built":false,"error_code":"E_PURE_OS_USAGE","error":"--nvme-queue-ssa is only supported with --r5-hw-composed"})
            );
            std::process::exit(2);
        }
        let pure_args = BuildPureNobleOsArgs {
            output_path,
            nvme_queue_ssa,
        };
        if is_r5_hw_composed {
            match run_build_pure_noble_os_r5_composed(&pure_args) {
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
        let res = if cli_has_flag(rest, "--r5-hw") {
            run_build_pure_noble_os_r5_hw(&pure_args)
        } else {
            run_build_pure_noble_os(&pure_args)
        };
        match res {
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
    if args.get(1).map(String::as_str) == Some("compile-aarch64") {
        let rest = &args[2..];
        let kernel_arg = cli_arg_val(rest, "--kernel")
            .filter(|v| !v.trim().is_empty() && !v.starts_with("--"));
        let ssa_arg = cli_arg_val(rest, "--ssa")
            .filter(|v| !v.trim().is_empty() && !v.starts_with("--"));
        let out_bin = cli_arg_val(rest, "--out-bin")
            .filter(|v| !v.trim().is_empty() && !v.starts_with("--"))
            .map(PathBuf::from);
        let out_json = cli_arg_val(rest, "--out-json")
            .filter(|v| !v.trim().is_empty() && !v.starts_with("--"))
            .map(PathBuf::from);

        let lowered = match (kernel_arg, ssa_arg) {
            (Some(kname), None) => match BuiltinAarch64Kernel::parse_strict(&kname)
                .and_then(emit_builtin_aarch64_kernel)
            {
                Ok(k) => k,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "rejected",
                            "compiler_trust_role": "untrusted",
                            "error_code": err.code(),
                            "error": err.to_string(),
                        })
                    );
                    std::process::exit(1);
                }
            },
            (None, Some(ssa_path)) => {
                let ssa_src = match std::fs::read_to_string(&ssa_path) {
                    Ok(s) => s,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "error",
                                "compiler_trust_role": "untrusted",
                                "error_code": "E_A64_LOWER_IO",
                                "error": format!("failed to read `{ssa_path}`: {err}"),
                            })
                        );
                        std::process::exit(1);
                    }
                };
                let reg = CalleeRegistry::with_builtin_proved_kernels();
                let prog = match noble_ssa::nssa_store_world_ir::parse_store_world_ssa(&ssa_src, &reg)
                {
                    Ok(p) => p,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "rejected",
                                "compiler_trust_role": "untrusted",
                                "error_code": "E_A64_LOWER_PARSE",
                                "error": err.to_string(),
                            })
                        );
                        std::process::exit(1);
                    }
                };
                match lower_nssa_to_aarch64(&prog) {
                    Ok(k) => k,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "rejected",
                                "compiler_trust_role": "untrusted",
                                "error_code": err.code(),
                                "error": err.to_string(),
                            })
                        );
                        std::process::exit(1);
                    }
                }
            }
            _ => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "compiler_trust_role": "untrusted",
                        "error_code": "E_A64_LOWER_USAGE",
                        "error": "compile-aarch64 requires exactly one of --kernel <name> or --ssa <file.nssa> [--out-bin <path>] [--out-json <path>]",
                    })
                );
                std::process::exit(2);
            }
        };

        if let Some(bin_path) = out_bin {
            if let Err(err) = std::fs::write(&bin_path, &lowered.bytes) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "compiler_trust_role": "untrusted",
                        "error_code": "E_A64_LOWER_IO",
                        "error": format!("failed to write `{}`: {err}", bin_path.display()),
                    })
                );
                std::process::exit(1);
            }
        }
        let report = lowered.to_compile_report();
        let pretty = serde_json::to_string_pretty(&report).unwrap_or_default();
        if let Some(json_path) = out_json {
            if let Err(err) = std::fs::write(&json_path, &pretty) {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "compiler_trust_role": "untrusted",
                        "error_code": "E_A64_LOWER_IO",
                        "error": format!("failed to write `{}`: {err}", json_path.display()),
                    })
                );
                std::process::exit(1);
            }
        }
        println!("{pretty}");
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

