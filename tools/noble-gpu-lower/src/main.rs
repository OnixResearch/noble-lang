#![forbid(unsafe_code)]

use std::io::Read as _;
use std::path::PathBuf;

use noble_gpu_lower::certify::{run_certify_kernel, CertifyArgs};
use noble_gpu_lower::equiv::{
    build_f32_hardware_case, build_tier0_egg_p1_request, certify_f32_error_bound,
    compute_reference_checksum_i64, generate_compiler_lab_128_vectors, CompilerLabCaseBundle,
    F32InputBound, InputRelation,
};
use noble_gpu_lower::ir::{blake3_domain, parse_ngraph, sanitize_ident, GraphProfile};
use noble_gpu_lower::lower_cuda_hip::{emit_cuda_hip_and_c11, parse_cuda_hip_scalar_to_egg_expr};
use noble_gpu_lower::lower_gemm_tiled::emit_tiled_gemm_bundle;
use noble_gpu_lower::lower_llvm_gpu::{build_compiler_lab_llvm_pair_request, emit_all_llvm_gpu};
use noble_gpu_lower::lower_mlir::{emit_mlir, parse_mlir_scalar_to_egg_expr};
use noble_gpu_lower::lower_mlx::{emit_mlx, parse_mlx_metal_to_egg_expr, parse_mlx_py_to_egg_expr};
use noble_gpu_lower::lower_noble_native::lower_noble_to_native_llvm_with_buffers;
use noble_gpu_lower::lower_wkv7_scan::{emit_wkv7_scan_bundle, Wkv7ScanBounds};
use serde::Deserialize;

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
}

const fn default_seed() -> u64 {
    1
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
    }
}

fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-gpu-lower 0.1.0");
        return;
    }
    if args.get(1).map(String::as_str) == Some("certify-kernel") {
        let rest = &args[2..];
        let ngraph_path = match rest.first() {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"certify-kernel requires <KERNEL.ngraph>"})
                );
                std::process::exit(2);
            }
        };
        let db_path = match cli_arg_val(rest, "--db") {
            Some(p) => PathBuf::from(p),
            None => {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error":"certify-kernel requires --db <PATH>"})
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
        match run_certify_kernel(&cargs) {
            Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
            Err(e) => {
                println!("{}", serde_json::json!({"status": "error", "error": e}));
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
}
