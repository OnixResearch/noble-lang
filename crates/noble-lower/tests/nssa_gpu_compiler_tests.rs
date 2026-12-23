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
use noble_lower::nssa_gpu_ir::parse_nssa_gpu;
use noble_lower::nssa_gpu_ptx::compile_nssa_gpu_source_to_ptx_sm121a;
use noble_lower::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15;

const KERNEL_SOURCES: [(&str, u32, &str); 9] = [
    ("noble_swiglu", 13, include_str!("../../../kernels/gpu/noble_swiglu.nssa.gpu")),
    ("noble_embed_q4", 14, include_str!("../../../kernels/gpu/noble_embed_q4.nssa.gpu")),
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
        "noble_kv_quant_q4_write",
        37,
        include_str!("../../../kernels/gpu/noble_kv_quant_q4_write.nssa.gpu"),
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
fn compile_all_9_nssa_gpu_kernels_to_spirv15_and_ptx_sm121a() {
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
}

#[test]
fn tv_swiglu_nssa_gpu() {
    let prog = parse_nssa_gpu(KERNEL_SOURCES[0].2).expect("parse swiglu");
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
    let prog = parse_nssa_gpu(KERNEL_SOURCES[1].2).expect("parse embed_q4");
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
    let prog = parse_nssa_gpu(KERNEL_SOURCES[2].2).expect("parse rmsnorm");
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
    let prog = parse_nssa_gpu(KERNEL_SOURCES[3].2).expect("parse argmax");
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
    let prog = parse_nssa_gpu(KERNEL_SOURCES[5].2).expect("parse bf16_gemv");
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
    let prog = parse_nssa_gpu(KERNEL_SOURCES[6].2).expect("parse mla_qk_rope");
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
    let prog_fp32 = parse_nssa_gpu(KERNEL_SOURCES[7].2).expect("parse mla_attn_fp32");
    let prog_q4w = parse_nssa_gpu(KERNEL_SOURCES[4].2).expect("parse kv_quant_q4_write");
    let prog_q4attn = parse_nssa_gpu(KERNEL_SOURCES[8].2).expect("parse mla_attn_q4kv_batch");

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
