#![forbid(unsafe_code)]
//! End-to-end tests for the real Noble SSA GPU (`.nssa.gpu`) compiler:
//! 1. Parses and compiles all 9 production `.nssa.gpu` kernels (`arch_id = 13, 14, 19, 23, 37, 49..=52`)
//!    to BOTH Vulkan 1.3 SPIR-V 1.5 (validated via Khronos `spirv-val`) AND NVIDIA PTX 8.5 `sm_121a`.
//! 2. Runs differential translation validation on the deterministic workgroup CPU interpreter
//!    (`eval_nssa_gpu`) for all 9 kernels against independent pure-Rust mathematical specifications.
//! 3. Verifies fail-closed static & dynamic negative controls (duplicate SSA, type mismatch,
//!    OOB push constant, duplicate binding, barrier divergence).

use std::path::PathBuf;
use std::process::Command;

use noble_lower::nssa_gpu_eval::{eval_nssa_gpu, GpuEvalBuffer};
use noble_lower::nssa_gpu_ir::{instantiate_nssa_gpu_template, parse_nssa_gpu};
use noble_lower::nssa_gpu_msl::compile_nssa_gpu_source_to_msl;
use noble_lower::nssa_gpu_ptx::{
    compile_nssa_gpu_source_to_ptx_sm121a, emit_ptx_sm121a_mma_bf16_gemm,
};
use noble_lower::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15;

const KERNEL_SOURCES: [(&str, u32, &str); 18] = [
    ("noble_swiglu", 13, include_str!("../../../kernels/gpu/noble_swiglu.nssa.gpu")),
    ("noble_embed_q4", 14, include_str!("../../../kernels/gpu/noble_embed_q4.nssa.gpu")),
    (
        "noble_q4_gemv_uvec4_16lane_bf16",
        16,
        include_str!("../../../kernels/gpu/noble_q4_gemv_uvec4_16lane_bf16.nssa.gpu"),
    ),
    (
        "noble_rmsnorm_vec4_bf16",
        19,
        include_str!("../../../kernels/gpu/noble_rmsnorm_vec4_bf16.nssa.gpu"),
    ),
    (
        "noble_argmax_vec4_f32",
        23,
        include_str!("../../../kernels/gpu/noble_argmax_vec4_f32.nssa.gpu"),
    ),
    (
        "noble_moe_topk_router_f32",
        31,
        include_str!("../../../kernels/gpu/noble_moe_topk_router_f32.nssa.gpu"),
    ),
    (
        "noble_kv_quant_q4_write",
        37,
        include_str!("../../../kernels/gpu/noble_kv_quant_q4_write.nssa.gpu"),
    ),
    (
        "noble_spec_verify_argmax_batch4_f32",
        39,
        include_str!("../../../kernels/gpu/noble_spec_verify_argmax_batch4_f32.nssa.gpu"),
    ),
    (
        "noble_rmsnorm_batch_vec4_bf16",
        44,
        include_str!("../../../kernels/gpu/noble_rmsnorm_batch_vec4_bf16.nssa.gpu"),
    ),
    ("noble_bf16_gemv_vec4", 49, include_str!("../../../kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu")),
    (
        "noble_mla_qk_rope_d192_kv_pack",
        50,
        include_str!("../../../kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu"),
    ),
    (
        "noble_mla_attn_flash8_d192_v128",
        51,
        include_str!("../../../kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu"),
    ),
    (
        "noble_mla_attn_flash8_q4kv_batch_d192_v128",
        52,
        include_str!("../../../kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu"),
    ),
    (
        "noble_mla_kv_norm_rope_latent_write",
        54,
        include_str!("../../../kernels/gpu/noble_mla_kv_norm_rope_latent_write.nssa.gpu"),
    ),
    (
        "noble_mla_q_absorb_rope_d576",
        55,
        include_str!("../../../kernels/gpu/noble_mla_q_absorb_rope_d576.nssa.gpu"),
    ),
    (
        "noble_mla_latent_attn_flash8_d576",
        56,
        include_str!("../../../kernels/gpu/noble_mla_latent_attn_flash8_d576.nssa.gpu"),
    ),
    (
        "noble_mla_v_absorb_bf16",
        57,
        include_str!("../../../kernels/gpu/noble_mla_v_absorb_bf16.nssa.gpu"),
    ),
    (
        "noble_residual_rmsnorm_vec4_bf16",
        58,
        include_str!("../../../kernels/gpu/noble_residual_rmsnorm_vec4_bf16.nssa.gpu"),
    ),
];

fn find_spirv_val() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("SPIRV_VAL_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if let Ok(out) = Command::new("which").arg("spirv-val").output() {
        if out.status.success() {
            let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if !s.is_empty() {
                return Some(PathBuf::from(s));
            }
        }
    }
    None
}

fn bf16_trunc(x: f32) -> u16 {
    (x.to_bits() >> 16) as u16
}

fn bf16_to_f32(b: u16) -> f32 {
    f32::from_bits(u32::from(b) << 16)
}

fn pack_bf16_pair(lo: f32, hi: f32) -> u32 {
    u32::from(bf16_trunc(lo)) | (u32::from(bf16_trunc(hi)) << 16)
}

#[test]
fn compile_all_18_nssa_gpu_kernels_to_spirv15_msl31_and_ptx_sm121a() {
    let spirv_val = find_spirv_val();
    let export_ptx_dir = std::env::var("NOBLE_EXPORT_NSSA_PTX_DIR").ok().map(PathBuf::from);
    if let Some(ref dir) = export_ptx_dir {
        std::fs::create_dir_all(dir).expect("create ptx export dir");
    }

    for (name, arch_id, src) in KERNEL_SOURCES {
        let spv = compile_nssa_gpu_source_to_spirv15(src)
            .unwrap_or_else(|e| panic!("SPIR-V compile failed for {name} (arch_id={arch_id}): {e}"));
        assert_eq!(spv.entry_name, name);
        assert!(!spv.binary_bytes.is_empty());

        if let Some(ref val_bin) = spirv_val {
            let tmp = std::env::temp_dir().join(format!("nssa_gpu_{name}_{arch_id}.spv"));
            std::fs::write(&tmp, &spv.binary_bytes).expect("write temp spv");
            let out = Command::new(val_bin)
                .arg("--target-env")
                .arg("vulkan1.3")
                .arg(&tmp)
                .output()
                .expect("run spirv-val");
            let _ = std::fs::remove_file(&tmp);
            assert!(
                out.status.success(),
                "Khronos spirv-val FAILED for {name} (arch_id={arch_id}): {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let msl = compile_nssa_gpu_source_to_msl(src)
            .unwrap_or_else(|e| panic!("MSL compile failed for {name} (arch_id={arch_id}): {e}"));
        assert_eq!(msl.entry_name, name);
        assert_eq!(msl.msl_version, "3.1");
        assert!(msl.msl_source.contains("#include <metal_stdlib>"));
        assert!(msl.msl_source.contains(&format!("kernel void {name}(")));
        assert_eq!(
            msl.msl_source.matches('{').count(),
            msl.msl_source.matches('}').count(),
            "unbalanced braces in MSL for {name}"
        );

        let ptx = compile_nssa_gpu_source_to_ptx_sm121a(src)
            .unwrap_or_else(|e| panic!("PTX compile failed for {name} (arch_id={arch_id}): {e}"));
        assert_eq!(ptx.entry_name, name);
        assert_eq!(ptx.target_arch, "sm_121a");
        assert!(ptx.ptx_source.contains(".version 8.8"));
        assert!(ptx.ptx_source.contains(".target sm_121a"));
        assert!(ptx.ptx_source.contains(&format!(".visible .entry {name}(")));

        if let Some(ref dir) = export_ptx_dir {
            std::fs::write(dir.join(format!("{name}.ptx")), &ptx.ptx_source)
                .expect("write exported ptx");
        }
    }

    // Also validate native Blackwell sm_121a Tensor Core MMA BF16 GEMM artifact
    let mma = emit_ptx_sm121a_mma_bf16_gemm();
    assert!(mma.ptx_source.contains("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32"));
    if let Some(ref dir) = export_ptx_dir {
        std::fs::write(dir.join(format!("{}.ptx", mma.entry_name)), &mma.ptx_source)
            .expect("write mma ptx");
    }

    // Template instantiation smoke test
    let tpl = "gpu_kernel @tpl_test local_size({{LX}}, 1, 1) { %c = const.u32 {{VAL}} }";
    let inst = instantiate_nssa_gpu_template(tpl, &[("LX", "64"), ("VAL", "7")]);
    let prog = parse_nssa_gpu(&inst).expect("parse instantiated template");
    assert_eq!(prog.local_size, [64, 1, 1]);
}

fn kernel_src(name: &str) -> &'static str {
    KERNEL_SOURCES
        .iter()
        .find(|(n, _, _)| *n == name)
        .map(|(_, _, s)| *s)
        .expect("kernel source present")
}

#[test]
fn tv_swiglu_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_swiglu")).expect("parse swiglu");
    let n = 300usize;
    let gate: Vec<f32> = (0..n).map(|i| ((i as f32) - 150.0) * 0.03).collect();
    let up: Vec<f32> = (0..n).map(|i| ((i as f32) * 0.17).sin()).collect();
    let mut bufs = vec![
        GpuEvalBuffer::from_f32(&gate),
        GpuEvalBuffer::from_f32(&up),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog, [(n as u32).div_ceil(256), 1, 1], [n as u32, 0, 0, 0], &mut bufs)
        .expect("eval swiglu");
    let out = bufs[2].to_f32();
    for i in 0..n {
        let expected = (gate[i] / (1.0 + (-gate[i]).exp())) * up[i];
        assert!((out[i] - expected).abs() < 1e-6, "swiglu[{i}]: got {} vs {expected}", out[i]);
    }
}

#[test]
fn tv_embed_q4_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_embed_q4")).expect("parse embed_q4");
    let vocab = 4usize;
    let k = 256usize;
    let tok_id = 2usize;
    let k_words = k / 8;
    let k_groups = k / 64;

    let mut w = vec![0u32; vocab * k_words];
    let mut s_f32 = vec![0.0_f32; vocab * k_groups];
    let mut b_f32 = vec![0.0_f32; vocab * k_groups];
    for r in 0..vocab {
        for g in 0..k_groups {
            s_f32[r * k_groups + g] = 0.05 + 0.02 * ((r + g) as f32);
            b_f32[r * k_groups + g] = -0.3 + 0.1 * (g as f32);
        }
        for wi in 0..k_words {
            let mut word = 0u32;
            for j in 0..8 {
                let nib = ((r * 7 + wi * 3 + j) & 15) as u32;
                word |= nib << (j * 4);
            }
            w[r * k_words + wi] = word;
        }
    }
    let s_packed: Vec<u32> = s_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let b_packed: Vec<u32> = b_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    let mut bufs = vec![
        GpuEvalBuffer::from_u32(&w),
        GpuEvalBuffer::from_u32(&s_packed),
        GpuEvalBuffer::from_u32(&b_packed),
        GpuEvalBuffer::zeroed_words(k),
    ];
    eval_nssa_gpu(&prog, [(k_words / 32) as u32, 1, 1], [tok_id as u32, k as u32, 0, 0], &mut bufs)
        .expect("eval embed_q4");
    let out = bufs[3].to_f32();
    for i in 0..k {
        let g = i / 64;
        let wi = i / 8;
        let nib = (w[tok_id * k_words + wi] >> ((i % 8) * 4)) & 15;
        let sc = bf16_to_f32(bf16_trunc(s_f32[tok_id * k_groups + g]));
        let bi = bf16_to_f32(bf16_trunc(b_f32[tok_id * k_groups + g]));
        let expected = (nib as f32) * sc + bi;
        assert!((out[i] - expected).abs() < 1e-6, "embed_q4[{i}]: got {} vs {expected}", out[i]);
    }
}

#[test]
fn tv_rmsnorm_vec4_bf16_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_rmsnorm_vec4_bf16")).expect("parse rmsnorm");
    let n = 2048usize;
    let eps = 1e-6_f32;
    let x: Vec<f32> = (0..n).map(|i| ((i as f32) * 0.013).sin() * 2.0).collect();
    let w_raw: Vec<f32> = (0..n).map(|i| 0.5 + 0.25 * ((i as f32) * 0.07).cos()).collect();
    let w_packed: Vec<u32> = w_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    let mut bufs = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_packed),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog, [1, 1, 1], [n as u32, eps.to_bits(), 0, 0], &mut bufs)
        .expect("eval rmsnorm");
    let out = bufs[2].to_f32();
    let mean_sq: f32 = x.iter().map(|&v| v * v).sum::<f32>() / (n as f32);
    let inv_rms = 1.0_f32 / (mean_sq + eps).sqrt();
    for i in 0..n {
        let wf = bf16_to_f32(bf16_trunc(w_raw[i]));
        let expected = x[i] * inv_rms * wf;
        assert!((out[i] - expected).abs() < 1e-5, "rmsnorm[{i}]: got {} vs {expected}", out[i]);
    }
}

#[test]
fn tv_argmax_vec4_f32_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_argmax_vec4_f32")).expect("parse argmax");
    let n = 4096usize;
    let mut logits: Vec<f32> = (0..n).map(|i| ((i as f32) * 0.11).sin() * 5.0).collect();
    let target_idx = 2917usize;
    logits[target_idx] = 19.75;

    let mut bufs = vec![GpuEvalBuffer::from_f32(&logits), GpuEvalBuffer::zeroed_words(1)];
    eval_nssa_gpu(&prog, [1, 1, 1], [n as u32, 0, 0, 0], &mut bufs).expect("eval argmax");
    assert_eq!(bufs[1].to_u32()[0], target_idx as u32);
}

#[test]
fn tv_bf16_gemv_vec4_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_bf16_gemv_vec4")).expect("parse bf16_gemv");
    let n = 7usize; // Non-multiple of 4 exercises partial half-warp row_ok guard!
    let k = 128usize;
    let dst_off = 3usize;
    let x: Vec<f32> = (0..k).map(|i| ((i as f32) * 0.05).cos()).collect();
    let w_raw: Vec<f32> =
        (0..n * k).map(|i| (((i * 13) % 97) as f32 - 48.0) * 0.02).collect();
    let w_packed: Vec<u32> = w_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    // Test both overwrite (add_res=0) and residual add (add_res=1)
    let mut y_init = vec![1.5_f32; dst_off + n];
    let mut bufs = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_packed),
        GpuEvalBuffer::from_f32(&y_init),
    ];
    eval_nssa_gpu(
        &prog,
        [1, (n as u32).div_ceil(4), 1],
        [n as u32, k as u32, 0, dst_off as u32],
        &mut bufs,
    )
    .expect("eval bf16_gemv overwrite");
    let out0 = bufs[2].to_f32();
    for r in 0..n {
        let expected: f32 = (0..k)
            .map(|c| x[c] * bf16_to_f32(bf16_trunc(w_raw[r * k + c])))
            .sum();
        assert!(
            (out0[dst_off + r] - expected).abs() < 1e-4,
            "bf16_gemv ow row {r}: {} vs {expected}",
            out0[dst_off + r]
        );
    }

    // Residual mode (add_res = 1)
    y_init = vec![2.25_f32; dst_off + n];
    bufs[2] = GpuEvalBuffer::from_f32(&y_init);
    eval_nssa_gpu(
        &prog,
        [1, (n as u32).div_ceil(4), 1],
        [n as u32, k as u32, 1, dst_off as u32],
        &mut bufs,
    )
    .expect("eval bf16_gemv residual");
    let out1 = bufs[2].to_f32();
    for r in 0..n {
        let expected: f32 = 2.25
            + (0..k).map(|c| x[c] * bf16_to_f32(bf16_trunc(w_raw[r * k + c]))).sum::<f32>();
        assert!(
            (out1[dst_off + r] - expected).abs() < 1e-4,
            "bf16_gemv res row {r}: {} vs {expected}",
            out1[dst_off + r]
        );
    }
}

#[test]
fn tv_mla_qk_rope_d192_kv_pack_nssa_gpu() {
    let prog =
        parse_nssa_gpu(kernel_src("noble_mla_qk_rope_d192_kv_pack")).expect("parse mla_qk_rope");
    let num_heads = 2usize;
    let rope_pos = 17u32;
    let kv_pos = 3usize;
    let kpe_off = 64usize;

    let q_orig: Vec<f32> = (0..num_heads * 192).map(|i| ((i as f32) * 0.03).sin()).collect();
    let knv: Vec<f32> = (0..num_heads * 256).map(|i| ((i as f32) * 0.04).cos()).collect();
    let kpe: Vec<f32> = (0..kpe_off + 64).map(|i| ((i as f32) * 0.07).sin()).collect();
    let invf: Vec<f32> = (0..32).map(|i| 10000.0_f32.powf(-(i as f32) / 32.0)).collect();

    let mut bufs = vec![
        GpuEvalBuffer::from_f32(&q_orig),
        GpuEvalBuffer::from_f32(&knv),
        GpuEvalBuffer::from_f32(&kpe),
        GpuEvalBuffer::from_f32(&invf),
        GpuEvalBuffer::zeroed_words((kv_pos + 1) * num_heads * 192),
        GpuEvalBuffer::zeroed_words((kv_pos + 1) * num_heads * 128),
    ];
    eval_nssa_gpu(
        &prog,
        [num_heads as u32, 1, 1],
        [rope_pos, num_heads as u32, kv_pos as u32, kpe_off as u32],
        &mut bufs,
    )
    .expect("eval mla_qk_rope");

    let q_out = bufs[0].to_f32();
    let kc_out = bufs[4].to_f32();
    let vc_out = bufs[5].to_f32();
    for h in 0..num_heads {
        let flat_h = kv_pos * num_heads + h;
        for d in 0..128 {
            assert!((kc_out[flat_h * 192 + d] - knv[h * 256 + d]).abs() < 1e-6);
            assert!((vc_out[flat_h * 128 + d] - knv[h * 256 + 128 + d]).abs() < 1e-6);
            assert!((q_out[h * 192 + d] - q_orig[h * 192 + d]).abs() < 1e-6);
        }
        for p in 0..32 {
            let ang = (rope_pos as f32) * invf[p];
            let (s, c) = ang.sin_cos();
            let q0 = q_orig[h * 192 + 128 + 2 * p];
            let q1 = q_orig[h * 192 + 128 + 2 * p + 1];
            assert!((q_out[h * 192 + 128 + 2 * p] - (q0 * c - q1 * s)).abs() < 1e-5);
            assert!((q_out[h * 192 + 128 + 2 * p + 1] - (q0 * s + q1 * c)).abs() < 1e-5);
            let k0 = kpe[kpe_off + 2 * p];
            let k1 = kpe[kpe_off + 2 * p + 1];
            assert!((kc_out[flat_h * 192 + 128 + 2 * p] - (k0 * c - k1 * s)).abs() < 1e-5);
            assert!((kc_out[flat_h * 192 + 128 + 2 * p + 1] - (k0 * s + k1 * c)).abs() < 1e-5);
        }
    }
}

#[test]
fn tv_mla_attn_flash8_fp32_and_q4kv_end_to_end_nssa_gpu() {
    let prog_fp32 =
        parse_nssa_gpu(kernel_src("noble_mla_attn_flash8_d192_v128")).expect("parse mla_attn_fp32");
    let prog_q4w =
        parse_nssa_gpu(kernel_src("noble_kv_quant_q4_write")).expect("parse kv_quant_q4_write");
    let prog_q4attn = parse_nssa_gpu(kernel_src("noble_mla_attn_flash8_q4kv_batch_d192_v128"))
        .expect("parse mla_attn_q4kv_batch");

    let num_heads = 2usize;
    let seq_len = 13usize; // Non-multiple of 8 exercises asymmetric SIMDgroup loop counts!
    let scale = 1.0_f32 / (192.0_f32).sqrt();

    let q: Vec<f32> = (0..num_heads * 192).map(|i| ((i as f32) * 0.05).sin() * 0.5).collect();
    let kc: Vec<f32> =
        (0..seq_len * num_heads * 192).map(|i| ((i as f32) * 0.03).cos() * 0.6).collect();
    let vc: Vec<f32> =
        (0..seq_len * num_heads * 128).map(|i| ((i as f32) * 0.07).sin() * 0.8).collect();

    // 1. Validate arch_id=51 FP32 Flash8 MLA Attention
    let mut bufs_fp32 = vec![
        GpuEvalBuffer::from_f32(&q),
        GpuEvalBuffer::from_f32(&kc),
        GpuEvalBuffer::from_f32(&vc),
        GpuEvalBuffer::zeroed_words(num_heads * 128),
    ];
    eval_nssa_gpu(
        &prog_fp32,
        [num_heads as u32, 1, 1],
        [seq_len as u32, num_heads as u32, 0, scale.to_bits()],
        &mut bufs_fp32,
    )
    .expect("eval mla_attn_fp32");
    let out_fp32 = bufs_fp32[3].to_f32();
    for h in 0..num_heads {
        let mut scores = Vec::with_capacity(seq_len);
        for t in 0..seq_len {
            let dot: f32 = (0..192)
                .map(|d| q[h * 192 + d] * kc[(t * num_heads + h) * 192 + d])
                .sum();
            scores.push(dot * scale);
        }
        let m = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exps: Vec<f32> = scores.iter().map(|&s| (s - m).exp()).collect();
        let sum_e: f32 = exps.iter().sum();
        for d in 0..128 {
            let expected: f32 = (0..seq_len)
                .map(|t| (exps[t] / sum_e) * vc[(t * num_heads + h) * 128 + d])
                .sum();
            assert!(
                (out_fp32[h * 128 + d] - expected).abs() < 1e-5,
                "mla_fp32 h={h} d={d}: {} vs {expected}",
                out_fp32[h * 128 + d]
            );
        }
    }

    // 2. End-to-end composition: arch_id=37 (kv_quant_q4_write) -> arch_id=52 (mla_attn_q4kv_batch)
    let k_blks_total = seq_len * num_heads * 6;
    let v_blks_total = seq_len * num_heads * 4;
    let mut kq_bufs = vec![
        GpuEvalBuffer::from_f32(&kc),
        GpuEvalBuffer::zeroed_words(k_blks_total * 4),
        GpuEvalBuffer::zeroed_words(k_blks_total * 2),
    ];
    eval_nssa_gpu(&prog_q4w, [k_blks_total as u32, 1, 1], [0, 0, 0, 0], &mut kq_bufs)
        .expect("eval kv_quant_q4_write K");
    let mut vq_bufs = vec![
        GpuEvalBuffer::from_f32(&vc),
        GpuEvalBuffer::zeroed_words(v_blks_total * 4),
        GpuEvalBuffer::zeroed_words(v_blks_total * 2),
    ];
    eval_nssa_gpu(&prog_q4w, [v_blks_total as u32, 1, 1], [0, 0, 0, 0], &mut vq_bufs)
        .expect("eval kv_quant_q4_write V");

    // Batch B = 2: slot 0 attends to [0..8), slot 1 attends to [8..13)
    let mut q_batch = Vec::with_capacity(2 * num_heads * 192);
    q_batch.extend_from_slice(&q);
    q_batch.extend_from_slice(&q);
    let slot_meta: Vec<u32> = vec![8, 0, 5, 8];

    let mut bufs_q4 = vec![
        GpuEvalBuffer::from_f32(&q_batch),
        kq_bufs[1].clone(),
        kq_bufs[2].clone(),
        vq_bufs[1].clone(),
        vq_bufs[2].clone(),
        GpuEvalBuffer::zeroed_words(2 * num_heads * 128),
        GpuEvalBuffer::from_u32(&slot_meta),
    ];
    eval_nssa_gpu(
        &prog_q4attn,
        [num_heads as u32, 1, 2],
        [num_heads as u32, 0, 0, scale.to_bits()],
        &mut bufs_q4,
    )
    .expect("eval mla_attn_q4kv_batch");
    let out_q4 = bufs_q4[5].to_f32();

    // Independent pure-Rust dequantize + attention reference for both batch slots
    let kq_u = kq_bufs[1].to_u32();
    let km_f = kq_bufs[2].to_f32();
    let vq_u = vq_bufs[1].to_u32();
    let vm_f = vq_bufs[2].to_f32();
    let dequant = |qu: &[u32], mf: &[f32], blk: usize, off: usize| -> f32 {
        let word = qu[blk * 4 + off / 8];
        let nib = (word >> ((off % 8) * 4)) & 15;
        (nib as f32) * mf[blk * 2] + mf[blk * 2 + 1]
    };

    for (b, &(slen, kv_base)) in [(8usize, 0usize), (5usize, 8usize)].iter().enumerate() {
        for h in 0..num_heads {
            let mut scores = Vec::with_capacity(slen);
            for t in 0..slen {
                let pos = kv_base + t;
                let mut dot = 0.0_f32;
                for d in 0..192 {
                    let blk = (pos * num_heads + h) * 6 + d / 32;
                    dot += q_batch[(b * num_heads + h) * 192 + d] * dequant(&kq_u, &km_f, blk, d % 32);
                }
                scores.push(dot * scale);
            }
            let m = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let exps: Vec<f32> = scores.iter().map(|&s| (s - m).exp()).collect();
            let sum_e: f32 = exps.iter().sum();
            for d in 0..128 {
                let mut expected = 0.0_f32;
                for t in 0..slen {
                    let pos = kv_base + t;
                    let blk = (pos * num_heads + h) * 4 + d / 32;
                    expected += (exps[t] / sum_e) * dequant(&vq_u, &vm_f, blk, d % 32);
                }
                let got = out_q4[(b * num_heads + h) * 128 + d];
                assert!(
                    (got - expected).abs() < 1e-5,
                    "mla_q4_batch b={b} h={h} d={d}: {got} vs {expected}"
                );
            }
        }
    }
}

#[test]
fn fail_closed_negative_controls_nssa_gpu() {
    // 1. Duplicate SSA definition
    let dup_ssa = r#"
gpu_kernel @bad_dup local_size(32, 1, 1) {
    %x = const.u32 1
    %x = const.u32 2
}
"#;
    assert!(parse_nssa_gpu(dup_ssa).is_err());

    // 2. Type mismatch (u32.add on f32)
    let bad_ty = r#"
gpu_kernel @bad_ty local_size(32, 1, 1) {
    %a = const.f32 1.0
    %b = const.u32 2
    %c = u32.add %a, %b
}
"#;
    assert!(parse_nssa_gpu(bad_ty).is_err());

    // 3. Out-of-bounds push constant slot
    let bad_pc = r#"
gpu_kernel @bad_pc local_size(32, 1, 1) {
    %a = pc.u32 4
}
"#;
    assert!(parse_nssa_gpu(bad_pc).is_err());

    // 4. Duplicate buffer binding
    let dup_bind = r#"
gpu_kernel @bad_bind local_size(32, 1, 1) {
    @buf(0) %a : buf<f32>
    @buf(0) %b : buf<f32>
    %c = const.u32 0
}
"#;
    assert!(parse_nssa_gpu(dup_bind).is_err());

    // 5. Dynamic workgroup barrier divergence detected fail-closed by CPU evaluator
    let div_bar = r#"
gpu_kernel @bad_bar local_size(32, 1, 1) {
    %lid = gpu.lid.x
    %c16 = const.u32 16
    %half = u32.ult %lid, %c16
    if %half {
        gpu.barrier.wg
    }
}
"#;
    let prog = parse_nssa_gpu(div_bar).expect("parses syntactically");
    let mut bufs: Vec<GpuEvalBuffer> = vec![];
    assert!(eval_nssa_gpu(&prog, [1, 1, 1], [0, 0, 0, 0], &mut bufs).is_err());
}

#[test]
fn tv_q4_gemv_uvec4_16lane_bf16_nssa_gpu() {
    let prog = parse_nssa_gpu(kernel_src("noble_q4_gemv_uvec4_16lane_bf16")).expect("parse q4");
    let n = 6usize;
    let k = 128usize; // 4 uvec4s, 2 groups of 64
    let k_u32 = k / 8;
    let k_groups = k / 64;

    let x: Vec<f32> = (0..k).map(|i| ((i as f32) * 0.09).sin()).collect();
    let mut w_u32 = vec![0u32; n * k_u32];
    let mut s_f32 = vec![0.0_f32; n * k_groups];
    let mut b_f32 = vec![0.0_f32; n * k_groups];
    for r in 0..n {
        for g in 0..k_groups {
            s_f32[r * k_groups + g] = 0.03 + 0.01 * ((r + g) as f32);
            b_f32[r * k_groups + g] = -0.2 + 0.05 * (r as f32);
        }
        for wi in 0..k_u32 {
            let mut word = 0u32;
            for j in 0..8 {
                word |= (((r * 5 + wi * 3 + j) & 15) as u32) << (j * 4);
            }
            w_u32[r * k_u32 + wi] = word;
        }
    }
    let s_p: Vec<u32> = s_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let b_p: Vec<u32> = b_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    let mut bufs = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_u32),
        GpuEvalBuffer::from_u32(&s_p),
        GpuEvalBuffer::from_u32(&b_p),
        GpuEvalBuffer::from_f32(&vec![1.0_f32; n + 2]),
    ];
    eval_nssa_gpu(
        &prog,
        [1, (n as u32).div_ceil(4), 1],
        [n as u32, k as u32, 1, 2],
        &mut bufs,
    )
    .expect("eval q4_gemv_uvec4");
    let out = bufs[4].to_f32();
    for r in 0..n {
        let mut expected = 1.0_f32;
        for c in 0..k {
            let g = c / 64;
            let wi = c / 8;
            let nib = (w_u32[r * k_u32 + wi] >> ((c % 8) * 4)) & 15;
            let sc = bf16_to_f32(bf16_trunc(s_f32[r * k_groups + g]));
            let bi = bf16_to_f32(bf16_trunc(b_f32[r * k_groups + g]));
            expected += x[c] * ((nib as f32) * sc + bi);
        }
        assert!((out[2 + r] - expected).abs() < 1e-4, "q4_gemv row {r}: {} vs {expected}", out[2 + r]);
    }
}

#[test]
fn tv_moe_topk_router_and_spec_verify_argmax_nssa_gpu() {
    // 1. arch_id = 31: MoE Top-K router
    let prog_rt = parse_nssa_gpu(kernel_src("noble_moe_topk_router_f32")).expect("parse router");
    let num_e = 64usize;
    let top_k = 6usize;
    let logits: Vec<f32> = (0..num_e).map(|i| ((i as f32) * 0.37).sin() * 3.0).collect();
    let mut bufs_rt = vec![
        GpuEvalBuffer::from_f32(&logits),
        GpuEvalBuffer::zeroed_words(top_k),
        GpuEvalBuffer::zeroed_words(top_k),
    ];
    eval_nssa_gpu(&prog_rt, [1, 1, 1], [num_e as u32, top_k as u32, 1, 0], &mut bufs_rt)
        .expect("eval router");
    let ids = bufs_rt[1].to_u32();
    let wts = bufs_rt[2].to_f32();
    let mut ranked: Vec<(usize, f32)> = logits.iter().copied().enumerate().collect();
    ranked.sort_by(|a, b| b.1.total_cmp(&a.1));
    for k in 0..top_k {
        assert_eq!(ids[k] as usize, ranked[k].0, "top-k expert mismatch at rank {k}");
    }
    let wsum: f32 = wts.iter().sum();
    assert!((wsum - 1.0).abs() < 1e-5, "renormalized top-k sum {wsum} != 1.0");

    // 2. arch_id = 39: Batched speculative verify argmax (B = 4)
    let prog_sv =
        parse_nssa_gpu(kernel_src("noble_spec_verify_argmax_batch4_f32")).expect("parse spec");
    let vocab = 1024usize;
    let batch_n = 4usize;
    let mut blogits = vec![0.0_f32; batch_n * vocab];
    let expected_toks = [17u32, 511, 777, 1023];
    for b in 0..batch_n {
        for v in 0..vocab {
            blogits[b * vocab + v] = (((b * 13 + v) as f32) * 0.07).sin();
        }
        blogits[b * vocab + expected_toks[b] as usize] = 42.0;
    }
    let mut bufs_sv =
        vec![GpuEvalBuffer::from_f32(&blogits), GpuEvalBuffer::zeroed_words(batch_n)];
    eval_nssa_gpu(
        &prog_sv,
        [1, batch_n as u32, 1],
        [vocab as u32, batch_n as u32, 0, 0],
        &mut bufs_sv,
    )
    .expect("eval spec_verify_argmax");
    assert_eq!(bufs_sv[1].to_u32(), expected_toks);
}

#[test]
fn tv_rmsnorm_batch_and_residual_rmsnorm_nssa_gpu() {
    let prog_b =
        parse_nssa_gpu(kernel_src("noble_rmsnorm_batch_vec4_bf16")).expect("parse rms_batch");
    let prog_r =
        parse_nssa_gpu(kernel_src("noble_residual_rmsnorm_vec4_bf16")).expect("parse res_rms");
    let batch = 2usize;
    let n = 1024usize;
    let eps = 1e-6_f32;
    let x: Vec<f32> = (0..batch * n).map(|i| ((i as f32) * 0.021).sin()).collect();
    let res: Vec<f32> = (0..batch * n).map(|i| ((i as f32) * 0.013).cos() * 0.5).collect();
    let w_raw: Vec<f32> = (0..n).map(|i| 0.7 + 0.2 * ((i as f32) * 0.05).sin()).collect();
    let w_p: Vec<u32> = w_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    // Test arch_id = 44
    let mut bufs_b = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_p),
        GpuEvalBuffer::zeroed_words(batch * n),
    ];
    eval_nssa_gpu(&prog_b, [1, 1, batch as u32], [n as u32, eps.to_bits(), 0, 0], &mut bufs_b)
        .expect("eval rmsnorm_batch");
    let out_b = bufs_b[2].to_f32();
    for b in 0..batch {
        let slice = &x[b * n..(b + 1) * n];
        let inv = 1.0_f32 / (slice.iter().map(|&v| v * v).sum::<f32>() / (n as f32) + eps).sqrt();
        for i in 0..n {
            let exp = slice[i] * inv * bf16_to_f32(bf16_trunc(w_raw[i]));
            assert!((out_b[b * n + i] - exp).abs() < 1e-5);
        }
    }

    // Test arch_id = 58 (fused x += res + rmsnorm)
    let mut bufs_r = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_f32(&res),
        GpuEvalBuffer::from_u32(&w_p),
        GpuEvalBuffer::zeroed_words(batch * n),
    ];
    eval_nssa_gpu(&prog_r, [1, 1, batch as u32], [n as u32, eps.to_bits(), 0, 0], &mut bufs_r)
        .expect("eval residual_rmsnorm");
    let x_upd = bufs_r[0].to_f32();
    let out_r = bufs_r[3].to_f32();
    for b in 0..batch {
        let sum_v: Vec<f32> = (0..n).map(|i| x[b * n + i] + res[b * n + i]).collect();
        let inv = 1.0_f32 / (sum_v.iter().map(|&v| v * v).sum::<f32>() / (n as f32) + eps).sqrt();
        for i in 0..n {
            assert!((x_upd[b * n + i] - sum_v[i]).abs() < 1e-6);
            let exp = sum_v[i] * inv * bf16_to_f32(bf16_trunc(w_raw[i]));
            assert!((out_r[b * n + i] - exp).abs() < 1e-5);
        }
    }
}

#[test]
fn tv_wave9_true_mla_latent_absorption_end_to_end_nssa_gpu() {
    // Proves end-to-end mathematical identity of Wave 9 True MLA Latent Weight Absorption
    // (arch_id = 54 + 55 + 56 + 57, all compiled from .nssa.gpu) vs full unabsorbed MLA!
    let prog_54 = parse_nssa_gpu(kernel_src("noble_mla_kv_norm_rope_latent_write"))
        .expect("parse arch54");
    let prog_55 = parse_nssa_gpu(kernel_src("noble_mla_q_absorb_rope_d576")).expect("parse arch55");
    let prog_56 =
        parse_nssa_gpu(kernel_src("noble_mla_latent_attn_flash8_d576")).expect("parse arch56");
    let prog_57 = parse_nssa_gpu(kernel_src("noble_mla_v_absorb_bf16")).expect("parse arch57");

    let num_heads = 2usize;
    let seq_len = 9usize; // Asymmetric across 8 SIMDgroups
    let eps = 1e-6_f32;
    let scale = 1.0_f32 / (192.0_f32).sqrt();

    let w_norm_raw: Vec<f32> = (0..512).map(|i| 0.8 + 0.15 * ((i as f32) * 0.05).cos()).collect();
    let w_norm_p: Vec<u32> =
        w_norm_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let invf: Vec<f32> = (0..32).map(|i| 10000.0_f32.powf(-(i as f32) / 32.0)).collect();

    // W_UK[h, d_nope=128, r=512] and W_UV[h, d_v=128, r=512] quantized to exact BF16
    let mut w_uk_bf16 = vec![0.0_f32; num_heads * 128 * 512];
    let mut w_uv_bf16 = vec![0.0_f32; num_heads * 128 * 512];
    for h in 0..num_heads {
        for d in 0..128 {
            for r in 0..512 {
                let raw_k = (((h * 7 + d * 13 + r * 3) as f32) * 0.017).sin() * 0.08;
                let raw_v = (((h * 11 + d * 5 + r * 7) as f32) * 0.019).cos() * 0.08;
                w_uk_bf16[(h * 128 + d) * 512 + r] = bf16_to_f32(bf16_trunc(raw_k));
                w_uv_bf16[(h * 128 + d) * 512 + r] = bf16_to_f32(bf16_trunc(raw_v));
            }
        }
    }
    // Pack W_UK_T[h, r=512, d=128] and W_UV[h, d=128, r=512] as BF16 pairs
    let mut w_uk_t_flat = vec![0.0_f32; num_heads * 512 * 128];
    for h in 0..num_heads {
        for r in 0..512 {
            for d in 0..128 {
                w_uk_t_flat[(h * 512 + r) * 128 + d] = w_uk_bf16[(h * 128 + d) * 512 + r];
            }
        }
    }
    let w_uk_t_p: Vec<u32> =
        w_uk_t_flat.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let w_uv_p: Vec<u32> = w_uv_bf16.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    // Populate latent KV cache for tokens t = 0..seq_len using arch_id = 54
    let kva_all: Vec<f32> = (0..seq_len * 576).map(|i| ((i as f32) * 0.023).sin() * 0.7).collect();
    let mut latent_kv_buf = GpuEvalBuffer::zeroed_words(seq_len * 576);
    let slot_meta_fill: Vec<u32> = (0..seq_len as u32).flat_map(|t| [t, t]).collect();
    let mut bufs_54 = vec![
        GpuEvalBuffer::from_f32(&kva_all),
        GpuEvalBuffer::from_u32(&w_norm_p),
        GpuEvalBuffer::from_f32(&invf),
        latent_kv_buf,
        GpuEvalBuffer::from_u32(&slot_meta_fill),
    ];
    eval_nssa_gpu(&prog_54, [1, 1, seq_len as u32], [eps.to_bits(), 0, 0, 0], &mut bufs_54)
        .expect("eval arch54");
    latent_kv_buf = bufs_54.remove(3);

    // Run arch_id = 55 (Q absorb + q_pe RoPE) for batch B = 2 (positions 8 and 4)
    let batch = 2usize;
    let q_in: Vec<f32> =
        (0..batch * num_heads * 192).map(|i| ((i as f32) * 0.031).cos() * 0.5).collect();
    let q_pos = [8u32, 4u32];
    let meta_q: Vec<u32> = vec![q_pos[0], q_pos[0], q_pos[1], q_pos[1]];
    let mut bufs_55 = vec![
        GpuEvalBuffer::from_f32(&q_in),
        GpuEvalBuffer::from_u32(&w_uk_t_p),
        GpuEvalBuffer::from_f32(&invf),
        GpuEvalBuffer::zeroed_words(batch * num_heads * 576),
        GpuEvalBuffer::from_u32(&meta_q),
    ];
    eval_nssa_gpu(&prog_55, [num_heads as u32, 128, batch as u32], [num_heads as u32, 0, 0, 0], &mut bufs_55)
        .expect("eval arch55");
    let q_abs_buf = bufs_55.remove(3);

    // Run arch_id = 56 (Latent Flash8 Attention over shared [576] latent KV cache)
    let attn_meta: Vec<u32> = vec![9, 0, 5, 0]; // slot 0 attends to [0..9), slot 1 attends to [0..5)
    let mut bufs_56 = vec![
        q_abs_buf,
        latent_kv_buf.clone(),
        GpuEvalBuffer::zeroed_words(batch * num_heads * 512),
        GpuEvalBuffer::from_u32(&attn_meta),
    ];
    eval_nssa_gpu(
        &prog_56,
        [num_heads as u32, 1, batch as u32],
        [num_heads as u32, 0, 0, scale.to_bits()],
        &mut bufs_56,
    )
    .expect("eval arch56");
    let attn_lat_buf = bufs_56.remove(2);

    // Run arch_id = 57 (V absorb: W_UV @ attn_lat -> attn_out[B, H, 128])
    let mut bufs_57 = vec![
        attn_lat_buf,
        GpuEvalBuffer::from_u32(&w_uv_p),
        GpuEvalBuffer::zeroed_words(batch * num_heads * 128),
    ];
    eval_nssa_gpu(&prog_57, [num_heads as u32, 32, batch as u32], [num_heads as u32, 0, 0, 0], &mut bufs_57)
        .expect("eval arch57");
    let out_absorbed = bufs_57[2].to_f32();

    // Independent unabsorbed full-materialization MLA reference (explicit K_nope = W_UK @ c_kv, V = W_UV @ c_kv!)
    let mut c_kv_ref = vec![0.0_f32; seq_len * 512];
    let mut k_pe_ref = vec![0.0_f32; seq_len * 64];
    for t in 0..seq_len {
        let raw_c = &kva_all[t * 576..t * 576 + 512];
        let inv = 1.0_f32 / (raw_c.iter().map(|&v| v * v).sum::<f32>() / 512.0 + eps).sqrt();
        for r in 0..512 {
            c_kv_ref[t * 512 + r] = raw_c[r] * inv * bf16_to_f32(bf16_trunc(w_norm_raw[r]));
        }
        for p in 0..32 {
            let (s, c) = ((t as f32) * invf[p]).sin_cos();
            let k0 = kva_all[t * 576 + 512 + 2 * p];
            let k1 = kva_all[t * 576 + 512 + 2 * p + 1];
            k_pe_ref[t * 64 + 2 * p] = k0 * c - k1 * s;
            k_pe_ref[t * 64 + 2 * p + 1] = k0 * s + k1 * c;
        }
    }

    for (b, &(slen, rpos)) in [(9usize, q_pos[0]), (5usize, q_pos[1])].iter().enumerate() {
        for h in 0..num_heads {
            let q_slice = &q_in[(b * num_heads + h) * 192..(b * num_heads + h + 1) * 192];
            let mut q_pe_rot = [0.0_f32; 64];
            for p in 0..32 {
                let (s, c) = ((rpos as f32) * invf[p]).sin_cos();
                let q0 = q_slice[128 + 2 * p];
                let q1 = q_slice[128 + 2 * p + 1];
                q_pe_rot[2 * p] = q0 * c - q1 * s;
                q_pe_rot[2 * p + 1] = q0 * s + q1 * c;
            }
            let mut scores = Vec::with_capacity(slen);
            let mut v_mat = vec![vec![0.0_f32; 128]; slen];
            for t in 0..slen {
                let mut dot = 0.0_f32;
                for d in 0..128 {
                    let mut kn_d = 0.0_f32;
                    let mut v_d = 0.0_f32;
                    for r in 0..512 {
                        kn_d += w_uk_bf16[(h * 128 + d) * 512 + r] * c_kv_ref[t * 512 + r];
                        v_d += w_uv_bf16[(h * 128 + d) * 512 + r] * c_kv_ref[t * 512 + r];
                    }
                    dot += q_slice[d] * kn_d;
                    v_mat[t][d] = v_d;
                }
                for p in 0..64 {
                    dot += q_pe_rot[p] * k_pe_ref[t * 64 + p];
                }
                scores.push(dot * scale);
            }
            let m = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let exps: Vec<f32> = scores.iter().map(|&s| (s - m).exp()).collect();
            let sum_e: f32 = exps.iter().sum();
            for d in 0..128 {
                let expected: f32 = (0..slen).map(|t| (exps[t] / sum_e) * v_mat[t][d]).sum();
                let got = out_absorbed[(b * num_heads + h) * 128 + d];
                assert!(
                    (got - expected).abs() < 1e-4,
                    "wave9 MLA absorbed mismatch b={b} h={h} d={d}: got {got} vs unabsorbed {expected}"
                );
            }
        }
    }
}
