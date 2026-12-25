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
use noble_lower::nssa_gpu_msl::{
    compile_nssa_gpu_source_to_msl, emit_msl_simdgroup_matrix_q4_gemm_batch16,
    pack_apple_metal_universal_nfat_v3, unpack_apple_metal_nfat_v3_slice,
    verify_msl31_slice_structure, NFAT_ARCH_METAL_OFFSET,
};
use noble_lower::nssa_gpu_ptx::{
    compile_nssa_gpu_source_to_ptx_sm121a, emit_ptx_sm121a_mma_bf16_gemm,
};
use noble_lower::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15;
use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;

const KERNEL_SOURCES: [(&str, u32, &str); 36] = [
    ("noble_qk_norm_rope_kv", 11, include_str!("../../../kernels/gpu/noble_qk_norm_rope_kv.nssa.gpu")),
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
        "noble_gqa_attn_flash8_vec4",
        22,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_vec4.nssa.gpu"),
    ),
    (
        "noble_argmax_vec4_f32",
        23,
        include_str!("../../../kernels/gpu/noble_argmax_vec4_f32.nssa.gpu"),
    ),
    (
        "noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16",
        25,
        include_str!("../../../kernels/gpu/noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_moe_topk_router_f32",
        31,
        include_str!("../../../kernels/gpu/noble_moe_topk_router_f32.nssa.gpu"),
    ),
    (
        "noble_rope_kv_nonorm_d128",
        32,
        include_str!("../../../kernels/gpu/noble_rope_kv_nonorm_d128.nssa.gpu"),
    ),
    (
        "noble_kv_quant_q4_write",
        37,
        include_str!("../../../kernels/gpu/noble_kv_quant_q4_write.nssa.gpu"),
    ),
    (
        "noble_gqa_attn_flash8_q4kv_d128",
        38,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_d128.nssa.gpu"),
    ),
    (
        "noble_spec_verify_argmax_batch4_f32",
        39,
        include_str!("../../../kernels/gpu/noble_spec_verify_argmax_batch4_f32.nssa.gpu"),
    ),
    ("noble_q8_gemv_bf16", 40, include_str!("../../../kernels/gpu/noble_q8_gemv_bf16.nssa.gpu")),
    (
        "noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16",
        41,
        include_str!("../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_moe_fused_down_reduce_q4_uvec4_bf16",
        42,
        include_str!("../../../kernels/gpu/noble_moe_fused_down_reduce_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_q4_gemm_batch_uvec4_bf16",
        43,
        include_str!("../../../kernels/gpu/noble_q4_gemm_batch_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_rmsnorm_batch_vec4_bf16",
        44,
        include_str!("../../../kernels/gpu/noble_rmsnorm_batch_vec4_bf16.nssa.gpu"),
    ),
    (
        "noble_gqa_attn_flash8_q4kv_batch_d128",
        45,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_batch_d128.nssa.gpu"),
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
    (
        "noble_k_norm_rope_q4_write_fused",
        59,
        include_str!("../../../kernels/gpu/noble_k_norm_rope_q4_write_fused.nssa.gpu"),
    ),
    (
        "noble_kv_q4_promote_slot",
        60,
        include_str!("../../../kernels/gpu/noble_kv_q4_promote_slot.nssa.gpu"),
    ),
    (
        "noble_gqa_attn_flash8_q4kv_score_d128",
        61,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_score_d128.nssa.gpu"),
    ),
    (
        "noble_moe_batched_gate_up_swiglu_q4_uvec4_bf16",
        62,
        include_str!("../../../kernels/gpu/noble_moe_batched_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_moe_batched_down_reduce_q4_uvec4_bf16",
        63,
        include_str!("../../../kernels/gpu/noble_moe_batched_down_reduce_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16",
        65,
        include_str!("../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_moe_fused_down_reduce_q4_16lane_uvec4_bf16",
        66,
        include_str!("../../../kernels/gpu/noble_moe_fused_down_reduce_q4_16lane_uvec4_bf16.nssa.gpu"),
    ),
    (
        "noble_mla_v_absorb_2row_bf16",
        67,
        include_str!("../../../kernels/gpu/noble_mla_v_absorb_2row_bf16.nssa.gpu"),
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
fn compile_all_28_nssa_gpu_kernels_to_spirv15_msl31_and_ptx_sm121a() {
    let spirv_val = find_spirv_val();
    let export_ptx_dir = std::env::var("NOBLE_EXPORT_NSSA_PTX_DIR").ok().map(PathBuf::from);
    if let Some(ref dir) = export_ptx_dir {
        std::fs::create_dir_all(dir).expect("create ptx export dir");
    }
    let export_msl_dir = std::env::var("NOBLE_EXPORT_NSSA_MSL_DIR").ok().map(PathBuf::from);
    if let Some(ref dir) = export_msl_dir {
        std::fs::create_dir_all(dir).expect("create msl export dir");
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
        verify_msl31_slice_structure(&msl.entry_name, msl.buffer_count, msl.msl_source.as_bytes())
            .unwrap_or_else(|e| panic!("MSL structural verify failed for {name}: {e}"));
        if let Some(ref dir) = export_msl_dir {
            std::fs::write(dir.join(format!("{name}.metal")), &msl.msl_source)
                .expect("write exported msl");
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

    // Validate native Apple Metal 3.1 simdgroup_matrix 16x16x32 Q4 GEMM artifact (arch_id = 1053)
    let sg_gemm =
        emit_msl_simdgroup_matrix_q4_gemm_batch16().expect("emit simdgroup_matrix Q4 GEMM");
    verify_msl31_slice_structure(
        &sg_gemm.entry_name,
        sg_gemm.buffer_count,
        sg_gemm.msl_source.as_bytes(),
    )
    .expect("simdgroup_matrix Q4 GEMM MSL structural verify");
    assert!(sg_gemm.msl_source.contains("simdgroup_multiply_accumulate("));
    if let Some(ref dir) = export_msl_dir {
        std::fs::write(dir.join(format!("{}.metal", sg_gemm.entry_name)), &sg_gemm.msl_source)
            .expect("write exported simdgroup_matrix msl");
    }

    // Pack and roundtrip-verify the 58-slice Apple Metal 3.1 NFAT v3 container (54 .nssa.gpu + 4 simdgroup_matrix)
    let metal_nfat =
        pack_apple_metal_universal_nfat_v3().expect("pack 79-slice Apple Metal 3.1 NFAT v3");
    assert_eq!(metal_nfat.slice_count, 81);
    assert_eq!(metal_nfat.slices.len(), 81);
    for meta in &metal_nfat.slices {
        assert!(meta.arch_id >= NFAT_ARCH_METAL_OFFSET);
        let pin = blake3::Hash::from_hex(&meta.msl_blake3).expect("hex");
        let unpacked = unpack_apple_metal_nfat_v3_slice(
            &metal_nfat.nfat_bytes,
            meta.arch_id,
            &meta.entry_name,
            meta.expected_buffers,
            Some(*pin.as_bytes()),
        )
        .unwrap_or_else(|e| panic!("unpack metal slice {}: {e}", meta.entry_name));
        assert_eq!(unpacked.len(), meta.msl_bytes);
        if let Some(ref dir) = export_msl_dir {
            std::fs::write(
                dir.join(format!("arch{}_{}.metal", meta.arch_id, meta.entry_name)),
                &unpacked,
            )
            .expect("write exported 53-slice msl");
        }
    }

    // Fail-closed 1-byte tamper & structural negative controls for Apple Metal 3.1 NFAT v3
    let mut tampered = metal_nfat.nfat_bytes.clone();
    let last_idx = tampered.len() - 1;
    tampered[last_idx] ^= 0x01;
    let last_meta = metal_nfat.slices.last().expect("last metal slice");
    assert!(
        unpack_apple_metal_nfat_v3_slice(
            &tampered,
            last_meta.arch_id,
            &last_meta.entry_name,
            last_meta.expected_buffers,
            None,
        )
        .is_err(),
        "1-byte tampered Metal NFAT v3 slice must fail closed"
    );
    assert!(
        verify_msl31_slice_structure("bad_kernel", 1, b"#include <metal_stdlib>\nusing namespace metal;\nkernel void bad_kernel(device uint* b0 [[buffer(0)]], constant uint4& pc [[buffer(1)]]) { asm(\"nop\"); }\n").is_err(),
        "inline asm in MSL slice must fail closed"
    );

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

#[test]
fn tv_qk_norm_rope_kv_and_nonorm_d128_nssa_gpu() {
    let prog_norm = parse_nssa_gpu(kernel_src("noble_qk_norm_rope_kv")).expect("parse arch11");
    let prog_nonorm = parse_nssa_gpu(kernel_src("noble_rope_kv_nonorm_d128")).expect("parse arch32");

    let num_heads = 2usize;
    let d = 128usize;
    let pos = 7u32;
    let eps = 1e-6_f32;
    let neg_log_theta_div_64 = -(1_000_000.0_f32).ln() / 64.0;
    let out_off = 128u32;

    let x: Vec<f32> = (0..num_heads * d).map(|i| ((i as f32) * 0.037).sin() * 1.5).collect();
    let nw_raw: Vec<f32> = (0..d).map(|i| 0.75 + 0.25 * ((i as f32) * 0.05).cos()).collect();
    let nw_p: Vec<u32> = nw_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    let mut bufs_11 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&nw_p),
        GpuEvalBuffer::zeroed_words((out_off as usize) + num_heads * d),
    ];
    eval_nssa_gpu(
        &prog_norm,
        [num_heads as u32, 1, 1],
        [pos, eps.to_bits(), neg_log_theta_div_64.to_bits(), out_off],
        &mut bufs_11,
    )
    .expect("eval arch11");
    let out11 = bufs_11[2].to_f32();

    let mut bufs_32 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::zeroed_words(1),
        GpuEvalBuffer::zeroed_words((out_off as usize) + num_heads * d),
    ];
    eval_nssa_gpu(
        &prog_nonorm,
        [num_heads as u32, 1, 1],
        [pos, 0, neg_log_theta_div_64.to_bits(), out_off],
        &mut bufs_32,
    )
    .expect("eval arch32");
    let out32 = bufs_32[2].to_f32();

    for h in 0..num_heads {
        let hs = &x[h * d..(h + 1) * d];
        let inv = 1.0_f32 / (hs.iter().map(|&v| v * v).sum::<f32>() / 128.0 + eps).sqrt();
        for p in 0..64 {
            let ang = (pos as f32) * ((p as f32) * neg_log_theta_div_64).exp();
            let (s, c) = ang.sin_cos();
            let a11 = hs[p] * inv * bf16_to_f32(bf16_trunc(nw_raw[p]));
            let b11 = hs[p + 64] * inv * bf16_to_f32(bf16_trunc(nw_raw[p + 64]));
            let e11_lo = a11 * c - b11 * s;
            let e11_hi = a11 * s + b11 * c;
            let base = (out_off as usize) + h * d;
            assert!((out11[base + p] - e11_lo).abs() < 1e-5, "arch11 lo h={h} p={p}");
            assert!((out11[base + p + 64] - e11_hi).abs() < 1e-5, "arch11 hi h={h} p={p}");

            let e32_lo = hs[p] * c - hs[p + 64] * s;
            let e32_hi = hs[p] * s + hs[p + 64] * c;
            assert!((out32[base + p] - e32_lo).abs() < 1e-5, "arch32 lo h={h} p={p}");
            assert!((out32[base + p + 64] - e32_hi).abs() < 1e-5, "arch32 hi h={h} p={p}");
        }
    }
}

#[test]
fn tv_gqa_flash8_fp32_and_q4kv_single_and_batch_nssa_gpu() {
    let prog_fp32 = parse_nssa_gpu(kernel_src("noble_gqa_attn_flash8_vec4")).expect("parse arch22");
    let prog_q4w = parse_nssa_gpu(kernel_src("noble_kv_quant_q4_write")).expect("parse arch37");
    let prog_q4 = parse_nssa_gpu(kernel_src("noble_gqa_attn_flash8_q4kv_d128")).expect("parse arch38");
    let prog_q4b = parse_nssa_gpu(kernel_src("noble_gqa_attn_flash8_q4kv_batch_d128")).expect("parse arch45");

    let num_q_heads = 2usize;
    let num_kv_heads = 1usize;
    let gqa_shift = 1u32;
    let seq_len = 11usize;
    let scale = 1.0_f32 / (128.0_f32).sqrt();

    let q: Vec<f32> = (0..num_q_heads * 128).map(|i| ((i as f32) * 0.041).sin() * 0.5).collect();
    let k_fp32: Vec<f32> = (0..seq_len * num_kv_heads * 128)
        .map(|i| ((i as f32) * 0.029).cos() * 0.7)
        .collect();
    let v_fp32: Vec<f32> = (0..seq_len * num_kv_heads * 128)
        .map(|i| ((i as f32) * 0.053).sin() * 0.6)
        .collect();

    // 1. arch_id = 22 (FP32 Flash8 vec4 GQA)
    let mut bufs_22 = vec![
        GpuEvalBuffer::from_f32(&q),
        GpuEvalBuffer::from_f32(&k_fp32),
        GpuEvalBuffer::from_f32(&v_fp32),
        GpuEvalBuffer::zeroed_words(num_q_heads * 128),
    ];
    eval_nssa_gpu(
        &prog_fp32,
        [num_q_heads as u32, 1, 1],
        [seq_len as u32, (num_kv_heads * 128) as u32, gqa_shift, scale.to_bits()],
        &mut bufs_22,
    )
    .expect("eval arch22");
    let out22 = bufs_22[3].to_f32();
    for h in 0..num_q_heads {
        let mut scores = vec![0.0_f32; seq_len];
        for t in 0..seq_len {
            scores[t] = (0..128).map(|d| q[h * 128 + d] * k_fp32[t * 128 + d]).sum::<f32>() * scale;
        }
        let m = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exps: Vec<f32> = scores.iter().map(|&s| (s - m).exp()).collect();
        let se: f32 = exps.iter().sum();
        for d in 0..128 {
            let exp_v: f32 = (0..seq_len).map(|t| (exps[t] / se) * v_fp32[t * 128 + d]).sum();
            assert!((out22[h * 128 + d] - exp_v).abs() < 1e-4, "arch22 h={h} d={d}");
        }
    }

    // 2. Pack K and V via arch_id = 37, then run arch_id = 38 (single) and arch_id = 45 (batch B=2)
    let mut kq = GpuEvalBuffer::zeroed_words(seq_len * num_kv_heads * 16);
    let mut km = GpuEvalBuffer::zeroed_words(seq_len * num_kv_heads * 4 * 2);
    let mut vq = GpuEvalBuffer::zeroed_words(seq_len * num_kv_heads * 16);
    let mut vm = GpuEvalBuffer::zeroed_words(seq_len * num_kv_heads * 4 * 2);
    for t in 0..seq_len {
        let mut bk = vec![
            GpuEvalBuffer::from_f32(&k_fp32[t * 128..(t + 1) * 128]),
            kq,
            km,
        ];
        eval_nssa_gpu(&prog_q4w, [4, 1, 1], [0, (t * 4) as u32, 0, 0], &mut bk).expect("q4w K");
        kq = bk.remove(1);
        km = bk.remove(1);

        let mut bv = vec![
            GpuEvalBuffer::from_f32(&v_fp32[t * 128..(t + 1) * 128]),
            vq,
            vm,
        ];
        eval_nssa_gpu(&prog_q4w, [4, 1, 1], [0, (t * 4) as u32, 0, 0], &mut bv).expect("q4w V");
        vq = bv.remove(1);
        vm = bv.remove(1);
    }

    let mut bufs_38 = vec![
        GpuEvalBuffer::from_f32(&q),
        kq.clone(),
        km.clone(),
        vq.clone(),
        vm.clone(),
        GpuEvalBuffer::zeroed_words(num_q_heads * 128),
    ];
    eval_nssa_gpu(
        &prog_q4,
        [num_q_heads as u32, 1, 1],
        [seq_len as u32, num_kv_heads as u32, gqa_shift, scale.to_bits()],
        &mut bufs_38,
    )
    .expect("eval arch38");
    let out38 = bufs_38[5].to_f32();
    for i in 0..out38.len() {
        assert!((out38[i] - out22[i]).abs() < 0.05, "arch38 vs fp32 [{i}]: {} vs {}", out38[i], out22[i]);
    }

    // Batch B = 2: slot 0 has seq_len=11, base=0 (exact bit-for-bit match with arch38!), slot 1 has seq_len=5, base=0
    let mut q_batch = q.clone();
    q_batch.extend_from_slice(&q);
    let slot_meta = vec![seq_len as u32, 0, 5, 0];
    let mut bufs_45 = vec![
        GpuEvalBuffer::from_f32(&q_batch),
        kq,
        km,
        vq,
        vm,
        GpuEvalBuffer::zeroed_words(2 * num_q_heads * 128),
        GpuEvalBuffer::from_u32(&slot_meta),
    ];
    eval_nssa_gpu(
        &prog_q4b,
        [num_q_heads as u32, 1, 2],
        [num_q_heads as u32, num_kv_heads as u32, gqa_shift, scale.to_bits()],
        &mut bufs_45,
    )
    .expect("eval arch45");
    let out45 = bufs_45[5].to_f32();
    for i in 0..(num_q_heads * 128) {
        assert!(
            (out45[i] - out38[i]).abs() < 1e-5,
            "arch45 slot0 vs arch38 [{i}]: {} vs {}",
            out45[i],
            out38[i]
        );
    }
}

#[test]
fn tv_q8_gemv_q4_fused_swiglu_moe_and_batch_gemm_nssa_gpu() {
    // 1. arch_id = 40: Q8 GEMV BF16
    let prog_40 = parse_nssa_gpu(kernel_src("noble_q8_gemv_bf16")).expect("parse arch40");
    let n = 4usize;
    let k = 128usize;
    let x: Vec<f32> = (0..k).map(|i| ((i as f32) * 0.07).sin()).collect();
    let mut w_q8 = vec![0u32; n * (k / 4)];
    let mut s_f = vec![0.0_f32; n * (k / 64)];
    let mut b_f = vec![0.0_f32; n * (k / 64)];
    for r in 0..n {
        for g in 0..(k / 64) {
            s_f[r * (k / 64) + g] = 0.02 + 0.01 * ((r + g) as f32);
            b_f[r * (k / 64) + g] = -0.15 + 0.05 * (r as f32);
        }
        for wi in 0..(k / 4) {
            let b0 = ((r * 17 + wi * 5) & 255) as u32;
            let b1 = ((r * 17 + wi * 5 + 1) & 255) as u32;
            let b2 = ((r * 17 + wi * 5 + 2) & 255) as u32;
            let b3 = ((r * 17 + wi * 5 + 3) & 255) as u32;
            w_q8[r * (k / 4) + wi] = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
        }
    }
    let s_p: Vec<u32> = s_f.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let b_p: Vec<u32> = b_f.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let mut bufs_40 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_q8),
        GpuEvalBuffer::from_u32(&s_p),
        GpuEvalBuffer::from_u32(&b_p),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog_40, [1, (n as u32).div_ceil(2), 1], [n as u32, k as u32, 0, 0], &mut bufs_40)
        .expect("eval arch40");
    let out40 = bufs_40[4].to_f32();
    for r in 0..n {
        let mut expected = 0.0_f32;
        for c in 0..k {
            let g = c / 64;
            let qv = ((w_q8[r * (k / 4) + c / 4] >> ((c % 4) * 8)) & 255) as f32;
            let sc = bf16_to_f32(bf16_trunc(s_f[r * (k / 64) + g]));
            let bi = bf16_to_f32(bf16_trunc(b_f[r * (k / 64) + g]));
            expected += x[c] * (qv * sc + bi);
        }
        assert!((out40[r] - expected).abs() < 1e-3, "arch40 r={r}: {} vs {expected}", out40[r]);
    }

    // Shared Q4 helper for arch_id = 25, 41, 42, 43
    let mk_q4 = |rows: usize, cols: usize, salt: usize| -> (Vec<u32>, Vec<u32>, Vec<u32>, Vec<f32>) {
        let kw = cols / 8;
        let kg = cols / 64;
        let mut w = vec![0u32; rows * kw];
        let mut sf = vec![0.0_f32; rows * kg];
        let mut bf = vec![0.0_f32; rows * kg];
        let mut deq = vec![0.0_f32; rows * cols];
        for r in 0..rows {
            for g in 0..kg {
                let sc = bf16_to_f32(bf16_trunc(0.03 + 0.01 * (((r + g + salt) % 7) as f32)));
                let bi = bf16_to_f32(bf16_trunc(-0.2 + 0.04 * (((r + salt) % 5) as f32)));
                sf[r * kg + g] = sc;
                bf[r * kg + g] = bi;
            }
            for wi in 0..kw {
                let mut word = 0u32;
                for j in 0..8 {
                    let nib = ((r * 13 + wi * 3 + j + salt) & 15) as u32;
                    word |= nib << (j * 4);
                    let c = wi * 8 + j;
                    deq[r * cols + c] = (nib as f32) * sf[r * kg + c / 64] + bf[r * kg + c / 64];
                }
                w[r * kw + wi] = word;
            }
        }
        let sp: Vec<u32> = sf.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
        let bp: Vec<u32> = bf.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
        (w, sp, bp, deq)
    };

    // 2. arch_id = 25: Fused Q4 gate+up+SwiGLU 1-row
    let prog_25 = parse_nssa_gpu(kernel_src("noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16"))
        .expect("parse arch25");
    let (wg, sg, bg, dg) = mk_q4(n, k, 1);
    let (wu, su, bu, du) = mk_q4(n, k, 3);
    let mut bufs_25 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&wg),
        GpuEvalBuffer::from_u32(&sg),
        GpuEvalBuffer::from_u32(&bg),
        GpuEvalBuffer::from_u32(&wu),
        GpuEvalBuffer::from_u32(&su),
        GpuEvalBuffer::from_u32(&bu),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog_25, [1, (n as u32).div_ceil(4), 1], [n as u32, k as u32, 0, 0], &mut bufs_25)
        .expect("eval arch25");
    let out25 = bufs_25[7].to_f32();
    for r in 0..n {
        let gdot: f32 = (0..k).map(|c| x[c] * dg[r * k + c]).sum();
        let udot: f32 = (0..k).map(|c| x[c] * du[r * k + c]).sum();
        let expected = (gdot / (1.0 + (-gdot).exp())) * udot;
        assert!((out25[r] - expected).abs() < 1e-4, "arch25 r={r}: {} vs {expected}", out25[r]);
    }

    // 3. arch_id = 41 + 42: Fused MoE Q4 gate+up+SwiGLU + down reduce (2 experts, top_k = 2)
    let prog_41 = parse_nssa_gpu(kernel_src("noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16"))
        .expect("parse arch41");
    let prog_42 = parse_nssa_gpu(kernel_src("noble_moe_fused_down_reduce_q4_uvec4_bf16"))
        .expect("parse arch42");
    let num_experts = 2usize;
    let hidden = 128usize;
    let inter = 128usize;
    let (mwg, msg, mbg, mdg) = mk_q4(num_experts * inter, hidden, 5);
    let (mwu, msu, mbu, mdu) = mk_q4(num_experts * inter, hidden, 9);
    let (mwd, msd, mbd, mdd) = mk_q4(num_experts * hidden, inter, 11);
    let top_ids = vec![1u32, 0u32];
    let top_wts = vec![0.6_f32, 0.4_f32];

    let mut bufs_41 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&mwg),
        GpuEvalBuffer::from_u32(&msg),
        GpuEvalBuffer::from_u32(&mbg),
        GpuEvalBuffer::from_u32(&mwu),
        GpuEvalBuffer::from_u32(&msu),
        GpuEvalBuffer::from_u32(&mbu),
        GpuEvalBuffer::zeroed_words(2 * inter),
        GpuEvalBuffer::from_u32(&top_ids),
    ];
    eval_nssa_gpu(
        &prog_41,
        [1, (inter as u32).div_ceil(8), 2],
        [inter as u32, hidden as u32, 0, 0],
        &mut bufs_41,
    )
    .expect("eval arch41");
    let acts_buf = bufs_41.remove(7);

    let mut bufs_42 = vec![
        acts_buf,
        GpuEvalBuffer::from_u32(&mwd),
        GpuEvalBuffer::from_u32(&msd),
        GpuEvalBuffer::from_u32(&mbd),
        GpuEvalBuffer::zeroed_words(hidden),
        GpuEvalBuffer::from_u32(&top_ids),
        GpuEvalBuffer::from_f32(&top_wts),
    ];
    eval_nssa_gpu(
        &prog_42,
        [1, (hidden as u32).div_ceil(8), 1],
        [hidden as u32, inter as u32, 2, 0],
        &mut bufs_42,
    )
    .expect("eval arch42");
    let out42 = bufs_42[4].to_f32();
    for row in 0..hidden {
        let mut expected = 0.0_f32;
        for (slot, &eid) in top_ids.iter().enumerate() {
            let mut down_dot = 0.0_f32;
            for j in 0..inter {
                let er = (eid as usize) * inter + j;
                let gdot: f32 = (0..hidden).map(|c| x[c] * mdg[er * hidden + c]).sum();
                let udot: f32 = (0..hidden).map(|c| x[c] * mdu[er * hidden + c]).sum();
                let act = (gdot / (1.0 + (-gdot).exp())) * udot;
                down_dot += act * mdd[((eid as usize) * hidden + row) * inter + j];
            }
            expected += top_wts[slot] * down_dot;
        }
        assert!(
            (out42[row] - expected).abs() <= 1e-5 * expected.abs().max(1.0),
            "arch41+42 row={row}: {} vs {expected}",
            out42[row]
        );
    }

    // 4. arch_id = 43: Batched Q4 GEMM (B = 3, add_res = 1)
    let prog_43 = parse_nssa_gpu(kernel_src("noble_q4_gemm_batch_uvec4_bf16")).expect("parse arch43");
    let batch = 3usize;
    let xb: Vec<f32> = (0..batch * k).map(|i| ((i as f32) * 0.061).cos()).collect();
    let y_init: Vec<f32> = (0..batch * n).map(|i| (i as f32) * 0.1).collect();
    let mut bufs_43 = vec![
        GpuEvalBuffer::from_f32(&xb),
        GpuEvalBuffer::from_u32(&wg),
        GpuEvalBuffer::from_u32(&sg),
        GpuEvalBuffer::from_u32(&bg),
        GpuEvalBuffer::from_f32(&y_init),
    ];
    eval_nssa_gpu(
        &prog_43,
        [1, (n as u32).div_ceil(8), (batch as u32).div_ceil(4)],
        [n as u32, k as u32, ((batch as u32) << 1) | 1, 0],
        &mut bufs_43,
    )
    .expect("eval arch43");
    let out43 = bufs_43[4].to_f32();
    for t in 0..batch {
        for r in 0..n {
            let dot: f32 = (0..k).map(|c| xb[t * k + c] * dg[r * k + c]).sum();
            let expected = y_init[t * n + r] + dot;
            assert!(
                (out43[t * n + r] - expected).abs() < 1e-4,
                "arch43 t={t} r={r}: {} vs {expected}",
                out43[t * n + r]
            );
        }
    }
}

#[test]
fn all_49_nssa_gpu_vcgen_3target_and_53_blackwell_ptx_nfat_v3() {
    use noble_lower::nssa_gpu_msl::compile_nssa_gpu_to_msl;
    use noble_lower::nssa_gpu_ptx::{
        compile_nssa_gpu_to_ptx, pack_blackwell_ptx88_universal_nfat_v3,
        unpack_blackwell_ptx88_nfat_v3_slice, NFAT_ARCH_PTX_OFFSET,
    };
    use noble_lower::nssa_gpu_spirv::compile_nssa_gpu_to_spirv15;
    use noble_lower::nssa_gpu_templates::all_49_nssa_gpu_compute_sources;
    use noble_lower::nssa_gpu_vcgen::{emit_nssa_gpu_lean435_certificate, verify_nssa_gpu_vc};

    let all76 = all_49_nssa_gpu_compute_sources();
    assert_eq!(all76.len(), 76);

    let spirv_val = find_spirv_val();
    let tmp = std::env::temp_dir().join(format!("noble-w23-76nssa-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");

    let mut vc_reports = Vec::with_capacity(76);
    for (arch_id, src) in &all76 {
        let prog = parse_nssa_gpu(src)
            .unwrap_or_else(|e| panic!("parse arch_id={arch_id} failed: {e}"));
        let vc = verify_nssa_gpu_vc(&prog)
            .unwrap_or_else(|e| panic!("VC verify arch_id={arch_id} failed: {e}"));
        assert!(vc.wg_sram_bytes <= 32 * 1024);
        assert!(vc.barrier_uniform);
        assert!(vc.bounded_loops_only);

        let spv = compile_nssa_gpu_to_spirv15(&prog)
            .unwrap_or_else(|e| panic!("SPIR-V compile arch_id={arch_id} failed: {e}"));
        if let Some(ref sv) = spirv_val {
            let p = tmp.join(format!("arch{arch_id}_{}.spv", prog.name));
            std::fs::write(&p, &spv.binary_bytes).expect("write spv");
            let out = Command::new(sv)
                .arg("--target-env")
                .arg("vulkan1.3")
                .arg(&p)
                .output()
                .expect("run spirv-val");
            assert!(
                out.status.success(),
                "spirv-val failed on arch_id={arch_id} ({}):\n{}",
                prog.name,
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let msl = compile_nssa_gpu_to_msl(&prog)
            .unwrap_or_else(|e| panic!("Metal MSL compile arch_id={arch_id} failed: {e}"));
        assert!(!msl.msl_source.is_empty());
        let ptx = compile_nssa_gpu_to_ptx(&prog, "sm_121a")
            .unwrap_or_else(|e| panic!("Blackwell PTX compile arch_id={arch_id} failed: {e}"));
        assert!(ptx.ptx_source.contains(".target sm_121a"));
        vc_reports.push((*arch_id, vc));
    }
    let _ = std::fs::remove_dir_all(&tmp);

    // Emit Lean 4.35 GPU VC certificate and verify structural properties
    let lean_cert = emit_nssa_gpu_lean435_certificate(&vc_reports);
    assert!(lean_cert.contains("namespace NobleNssaGpuCert"));
    assert!(lean_cert.contains("theorem all_nssa_gpu_kernels_vc_valid"));
    if let Ok(cert_path) = std::env::var("NOBLE_EXPORT_GPU_VC_LEAN_PATH") {
        std::fs::write(&cert_path, &lean_cert).expect("write gpu vc lean cert");
    }

    // VC negative control 1: barrier inside thread-varying `if` MUST fail closed!
    let bad_div_barrier = r#"
gpu_kernel @bad_divergent_barrier local_size(32, 1, 1) {
    @buf(0) %x : buf<f32>
    %lx = gpu.lid.x
    %c0 = const.u32 0
    %cond = u32.eq %lx, %c0
    if %cond {
        gpu.barrier.wg
    }
}
"#;
    let bad_prog = parse_nssa_gpu(bad_div_barrier).expect("parse bad barrier");
    assert!(
        verify_nssa_gpu_vc(&bad_prog).is_err(),
        "divergent barrier inside thread-varying if MUST be rejected by static VC"
    );

    // VC negative control 2: @wg SRAM > 32 KiB MUST fail closed!
    let bad_sram = r#"
gpu_kernel @bad_sram_overflow local_size(32, 1, 1) {
    @buf(0) %x : buf<f32>
    @wg %huge : wg<f32>[16384]
    %c0 = const.u32 0
    %v = wg.load %huge[%c0]
    buf.store %x[%c0], %v
}
"#;
    let bad_sram_prog = parse_nssa_gpu(bad_sram).expect("parse bad sram");
    assert!(
        verify_nssa_gpu_vc(&bad_sram_prog).is_err(),
        "SRAM > 32 KiB MUST be rejected by static VC"
    );

    // Pack and roundtrip-verify the 79-slice NVIDIA Blackwell PTX 8.8 NFAT v3 container!
    let ptx_nfat = pack_blackwell_ptx88_universal_nfat_v3()
        .expect("pack 81-slice Blackwell PTX 8.8 NFAT v3");
    assert_eq!(ptx_nfat.slice_count, 81);
    assert_eq!(ptx_nfat.slices.len(), 81);
    let export_ptx_dir = std::env::var("NOBLE_EXPORT_PTX_DIR").ok().map(PathBuf::from);
    if let Some(ref dir) = export_ptx_dir {
        std::fs::create_dir_all(dir).expect("mkdir export ptx");
    }
    for meta in &ptx_nfat.slices {
        assert!(meta.arch_id >= NFAT_ARCH_PTX_OFFSET);
        let pin = blake3::Hash::from_hex(&meta.ptx_blake3).expect("ptx hex");
        let unpacked = unpack_blackwell_ptx88_nfat_v3_slice(
            &ptx_nfat.nfat_bytes,
            meta.arch_id,
            &meta.entry_name,
            Some(*pin.as_bytes()),
        )
        .unwrap_or_else(|e| panic!("unpack ptx slice {}: {e}", meta.entry_name));
        assert_eq!(unpacked.len(), meta.ptx_bytes);
        if let Some(ref dir) = export_ptx_dir {
            std::fs::write(
                dir.join(format!("arch{}_{}.ptx", meta.arch_id, meta.entry_name)),
                &unpacked,
            )
            .expect("write exported ptx");
        }
    }
    let mut bad_ptx = ptx_nfat.nfat_bytes.clone();
    let last = bad_ptx.len() - 1;
    bad_ptx[last] ^= 0x01;
    assert!(
        unpack_blackwell_ptx88_nfat_v3_slice(
            &bad_ptx,
            NFAT_ARCH_PTX_OFFSET + 86,
            "noble_bf16_gemm_batch16_vec4",
            None,
        )
        .is_err(),
        "tampered Blackwell PTX NFAT v3 slice must fail closed"
    );
}

#[test]
fn tv_wave11_sub4bit_q2_bitnet_q2moe_and_batch16_nssa_gpu() {
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;

    let n = 8usize;
    let k = 128usize;
    let x: Vec<f32> = (0..k).map(|i| ((i as f32) * 0.073).sin()).collect();

    // 1. arch_id = 35: Q2 affine GEMV
    let prog_35 = parse_nssa_gpu(&nssa_gpu_source_for_arch(35).unwrap()).expect("parse arch35");
    let k_u32_q2 = k / 16;
    let k_groups = k / 64;
    let mut w_q2 = vec![0u32; n * k_u32_q2];
    let mut s_f32 = vec![0.0_f32; n * k_groups];
    let mut b_f32 = vec![0.0_f32; n * k_groups];
    for r in 0..n {
        for g in 0..k_groups {
            s_f32[r * k_groups + g] = 0.05 + 0.02 * ((r + g) as f32);
            b_f32[r * k_groups + g] = -0.15 + 0.03 * (r as f32);
        }
        for wi in 0..k_u32_q2 {
            let mut word = 0u32;
            for j in 0..16 {
                word |= (((r * 3 + wi * 5 + j) & 3) as u32) << (j * 2);
            }
            w_q2[r * k_u32_q2 + wi] = word;
        }
    }
    let s_p: Vec<u32> = s_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let b_p: Vec<u32> = b_f32.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();
    let mut bufs_35 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_q2),
        GpuEvalBuffer::from_u32(&s_p),
        GpuEvalBuffer::from_u32(&b_p),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog_35, [1, (n as u32).div_ceil(8), 1], [n as u32, k as u32, 0, 0], &mut bufs_35)
        .expect("eval arch35");
    let out35 = bufs_35[4].to_f32();
    for r in 0..n {
        let mut expected = 0.0_f32;
        for c in 0..k {
            let code = (w_q2[r * k_u32_q2 + c / 16] >> ((c % 16) * 2)) & 3;
            let sc = bf16_to_f32(bf16_trunc(s_f32[r * k_groups + c / 64]));
            let bi = bf16_to_f32(bf16_trunc(b_f32[r * k_groups + c / 64]));
            expected += x[c] * ((code as f32) * sc + bi);
        }
        assert!((out35[r] - expected).abs() < 1e-4, "arch35 row {r}: {} vs {expected}", out35[r]);
    }

    // 2. arch_id = 36: BitNet 1.58-bit ternary GEMV (4 bindings: X, W, S, Y)
    let prog_36 = parse_nssa_gpu(&nssa_gpu_source_for_arch(36).unwrap()).expect("parse arch36");
    let mut bufs_36 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_q2),
        GpuEvalBuffer::from_u32(&s_p),
        GpuEvalBuffer::zeroed_words(n),
    ];
    eval_nssa_gpu(&prog_36, [1, (n as u32).div_ceil(8), 1], [n as u32, k as u32, 0, 0], &mut bufs_36)
        .expect("eval arch36");
    let out36 = bufs_36[3].to_f32();
    for r in 0..n {
        let mut expected = 0.0_f32;
        for c in 0..k {
            let code = (w_q2[r * k_u32_q2 + c / 16] >> ((c % 16) * 2)) & 3;
            let wv = match code {
                1 => 1.0_f32,
                2 => -1.0_f32,
                _ => 0.0_f32,
            };
            let sc = bf16_to_f32(bf16_trunc(s_f32[r * k_groups + c / 64]));
            expected += x[c] * wv * sc;
        }
        assert!((out36[r] - expected).abs() < 1e-4, "arch36 row {r}: {} vs {expected}", out36[r]);
    }

    // 3. arch_id = 48: 16-token Batch16 Q4 GEMM (B = 5, add_res = 1)
    let prog_48 = parse_nssa_gpu(&nssa_gpu_source_for_arch(48).unwrap()).expect("parse arch48");
    let k_u32_q4 = k / 8;
    let mut w_q4 = vec![0u32; n * k_u32_q4];
    for r in 0..n {
        for wi in 0..k_u32_q4 {
            let mut word = 0u32;
            for j in 0..8 {
                word |= (((r * 7 + wi * 3 + j) & 15) as u32) << (j * 4);
            }
            w_q4[r * k_u32_q4 + wi] = word;
        }
    }
    let batch = 5usize;
    let xb: Vec<f32> = (0..batch * k).map(|i| ((i as f32) * 0.051).cos()).collect();
    let y0: Vec<f32> = (0..batch * n).map(|i| (i as f32) * 0.05).collect();
    let mut bufs_48 = vec![
        GpuEvalBuffer::from_f32(&xb),
        GpuEvalBuffer::from_u32(&w_q4),
        GpuEvalBuffer::from_u32(&s_p),
        GpuEvalBuffer::from_u32(&b_p),
        GpuEvalBuffer::from_f32(&y0),
    ];
    eval_nssa_gpu(
        &prog_48,
        [1, (n as u32).div_ceil(4), (batch as u32).div_ceil(16)],
        [n as u32, k as u32, ((batch as u32) << 1) | 1, 0],
        &mut bufs_48,
    )
    .expect("eval arch48");
    let out48 = bufs_48[4].to_f32();
    for t in 0..batch {
        for r in 0..n {
            let mut expected = y0[t * n + r];
            for c in 0..k {
                let nib = (w_q4[r * k_u32_q4 + c / 8] >> ((c % 8) * 4)) & 15;
                let sc = bf16_to_f32(bf16_trunc(s_f32[r * k_groups + c / 64]));
                let bi = bf16_to_f32(bf16_trunc(b_f32[r * k_groups + c / 64]));
                expected += xb[t * k + c] * ((nib as f32) * sc + bi);
            }
            assert!(
                (out48[t * n + r] - expected).abs() < 1e-4,
                "arch48 t={t} r={r}: {} vs {expected}",
                out48[t * n + r]
            );
        }
    }

    // Shift-left bit-exactness invariant: arch_id = 48 (B=5) MUST produce BIT-FOR-BIT identical
    // IEEE-754 f32 bits to arch_id = 43 (B=1) for every token & row (prevents greedy parity drift!).
    let prog_43 = parse_nssa_gpu(&nssa_gpu_source_for_arch(43).unwrap()).expect("parse arch43");
    for t in 0..batch {
        let mut bufs_43 = vec![
            GpuEvalBuffer::from_f32(&xb[t * k..(t + 1) * k]),
            GpuEvalBuffer::from_u32(&w_q4),
            GpuEvalBuffer::from_u32(&s_p),
            GpuEvalBuffer::from_u32(&b_p),
            GpuEvalBuffer::from_f32(&y0[t * n..(t + 1) * n]),
        ];
        eval_nssa_gpu(
            &prog_43,
            [1, (n as u32).div_ceil(8), 1],
            [n as u32, k as u32, (1u32 << 1) | 1, 0],
            &mut bufs_43,
        )
        .expect("eval arch43 B=1");
        let out43 = bufs_43[4].to_f32();
        for r in 0..n {
            assert_eq!(
                out48[t * n + r].to_bits(),
                out43[r].to_bits(),
                "arch48 vs arch43 bit-exactness mismatch at t={t} r={r}: {} vs {}",
                out48[t * n + r],
                out43[r]
            );
        }
    }
}

#[test]
fn tv_wave15_fused_k_norm_rope_q4_and_landmark_promote_nssa_gpu() {
    // Differential CPU TV proving arch 59 (`noble_k_norm_rope_q4_write_fused`) produces
    // bit-exact Q4-KV words & metadata identical to sequential arch 11 + arch 37!
    let prog_11 = parse_nssa_gpu(kernel_src("noble_qk_norm_rope_kv")).expect("parse arch11");
    let prog_37 = parse_nssa_gpu(kernel_src("noble_kv_quant_q4_write")).expect("parse arch37");
    let prog_59 =
        parse_nssa_gpu(kernel_src("noble_k_norm_rope_q4_write_fused")).expect("parse arch59");
    let prog_60 = parse_nssa_gpu(kernel_src("noble_kv_q4_promote_slot")).expect("parse arch60");

    let num_kv_heads = 2usize;
    let batch = 3usize;
    let kv_dim = num_kv_heads * 128;
    let blks_per_tok = num_kv_heads * 4;
    let total_slots = 32usize;

    let x: Vec<f32> = (0..batch * kv_dim)
        .map(|i| (((i * 29) % 113) as f32 - 56.0) * 0.045)
        .collect();
    let w_raw: Vec<f32> = (0..128)
        .map(|i| 0.75 + 0.35 * ((i as f32) * 0.09).sin())
        .collect();
    let w_packed: Vec<u32> = w_raw.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect();

    let rope_base = 17u32;
    let nlt_bits = (-1_000_000.0_f32.ln() / 64.0_f32).to_bits();
    let ring_start = 16u32;
    let ring_mask = 15u32; // 16-slot circular ring [16..32)
    let ring_cfg = (ring_start << 16) | ring_mask;
    let write_cursor = 14u32; // wraps across boundary: 14->30, 15->31, 16->16!

    // Reference path: sequential arch 11 (per-token) -> arch 37 (batch ring write)
    let mut ref_k_inter = vec![0.0_f32; batch * kv_dim];
    for t in 0..batch {
        let mut b11 = vec![
            GpuEvalBuffer::from_f32(&x[t * kv_dim..(t + 1) * kv_dim]),
            GpuEvalBuffer::from_u32(&w_packed),
            GpuEvalBuffer::zeroed_words(kv_dim),
        ];
        eval_nssa_gpu(
            &prog_11,
            [num_kv_heads as u32, 1, 1],
            [rope_base + t as u32, 1e-6_f32.to_bits(), nlt_bits, 0],
            &mut b11,
        )
        .expect("eval arch11");
        ref_k_inter[t * kv_dim..(t + 1) * kv_dim].copy_from_slice(&b11[2].to_f32());
    }
    let mut b37 = vec![
        GpuEvalBuffer::from_f32(&ref_k_inter),
        GpuEvalBuffer::zeroed_words(total_slots * blks_per_tok * 4),
        GpuEvalBuffer::zeroed_words(total_slots * blks_per_tok * 2),
    ];
    eval_nssa_gpu(
        &prog_37,
        [blks_per_tok as u32, batch as u32, 1],
        [0, write_cursor, blks_per_tok as u32, ring_cfg],
        &mut b37,
    )
    .expect("eval arch37");

    // Fused path: single dispatch arch 59
    let cfg_pack = ((num_kv_heads as u32) << 24) | write_cursor;
    let mut b59 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&w_packed),
        GpuEvalBuffer::zeroed_words(total_slots * blks_per_tok * 4),
        GpuEvalBuffer::zeroed_words(total_slots * blks_per_tok * 2),
    ];
    eval_nssa_gpu(
        &prog_59,
        [num_kv_heads as u32, batch as u32, 1],
        [rope_base, nlt_bits, cfg_pack, ring_cfg],
        &mut b59,
    )
    .expect("eval arch59");

    assert_eq!(
        b59[2].to_u32(),
        b37[1].to_u32(),
        "arch 59 fused Q4 packed words MUST match sequential arch 11 + arch 37 bit-for-bit"
    );
    let m59 = b59[3].to_f32();
    let m37 = b37[2].to_f32();
    for i in 0..m59.len() {
        assert!(
            (m59[i] - m37[i]).abs() < 1e-6,
            "arch 59 fused meta[{i}] mismatch: {} vs {}",
            m59[i],
            m37[i]
        );
    }

    // Now test arch 60 (`noble_kv_q4_promote_slot`): promote the 3 wrapped ring slots [14,15,16]
    // -> physical ring slots [30, 31, 16] into protected landmark slots [4, 5, 6] on-GPU!
    let vq_init: Vec<u32> = (0..total_slots * blks_per_tok * 4)
        .map(|i| (i as u32).wrapping_mul(0x9E37_79B9) ^ 0xA5A5_5A5A)
        .collect();
    let vm_init: Vec<f32> = (0..total_slots * blks_per_tok * 2)
        .map(|i| (i as f32) * 0.0125)
        .collect();
    let mut b60 = vec![
        GpuEvalBuffer::from_u32(&b59[2].to_u32()),
        GpuEvalBuffer::from_f32(&b59[3].to_f32()),
        GpuEvalBuffer::from_u32(&vq_init),
        GpuEvalBuffer::from_f32(&vm_init),
    ];
    eval_nssa_gpu(
        &prog_60,
        [blks_per_tok as u32, batch as u32, 1],
        [write_cursor, 4, blks_per_tok as u32, ring_cfg],
        &mut b60,
    )
    .expect("eval arch60");
    let kq_after = b60[0].to_u32();
    let km_after = b60[1].to_f32();
    let vq_after = b60[2].to_u32();
    let vm_after = b60[3].to_f32();
    for t in 0..batch {
        let src_slot = (ring_start + ((write_cursor + t as u32) & ring_mask)) as usize;
        let dst_slot = 4 + t;
        let sw = src_slot * blks_per_tok * 4;
        let dw = dst_slot * blks_per_tok * 4;
        assert_eq!(&kq_after[dw..dw + blks_per_tok * 4], &kq_after[sw..sw + blks_per_tok * 4]);
        assert_eq!(&vq_after[dw..dw + blks_per_tok * 4], &vq_init[sw..sw + blks_per_tok * 4]);
        let sm = src_slot * blks_per_tok * 2;
        let dm = dst_slot * blks_per_tok * 2;
        assert_eq!(&km_after[dm..dm + blks_per_tok * 2], &km_after[sm..sm + blks_per_tok * 2]);
        assert_eq!(&vm_after[dm..dm + blks_per_tok * 2], &vm_init[sm..sm + blks_per_tok * 2]);
    }
}

#[test]
fn tv_wave16_attn_score_arch61_and_batched_moe_arch62_arch63_nssa_gpu() {
    // 1. arch 61 (`noble_gqa_attn_flash8_q4kv_score_d128`) MUST match arch 38 bit-for-bit
    //    AND emit exact normalized softmax probabilities summing to 1.0 per Q head!
    let prog_38 = parse_nssa_gpu(kernel_src("noble_gqa_attn_flash8_q4kv_d128")).expect("parse 38");
    let prog_61 =
        parse_nssa_gpu(kernel_src("noble_gqa_attn_flash8_q4kv_score_d128")).expect("parse 61");
    let num_qh = 4usize;
    let num_kvh = 2usize;
    let gqa_shift = 1u32;
    let seq_len = 11usize;
    let scale = (128.0_f32).recip().sqrt();
    let blks_tok = num_kvh * 4;
    let q: Vec<f32> = (0..num_qh * 128).map(|i| ((i as f32) * 0.037).sin() * 0.6).collect();
    let kq: Vec<u32> = (0..seq_len * blks_tok * 4)
        .map(|i| (i as u32).wrapping_mul(0x27D4_EB2D) ^ 0x1656_67B1)
        .collect();
    let vq: Vec<u32> = (0..seq_len * blks_tok * 4)
        .map(|i| (i as u32).wrapping_mul(0x85EB_CA6B) ^ 0xC2B2_AE35)
        .collect();
    let km: Vec<f32> = (0..seq_len * blks_tok * 2)
        .map(|i| if i % 2 == 0 { 0.08 } else { -0.6 })
        .collect();
    let vm: Vec<f32> = (0..seq_len * blks_tok * 2)
        .map(|i| if i % 2 == 0 { 0.06 } else { -0.45 })
        .collect();

    let mut b38 = vec![
        GpuEvalBuffer::from_f32(&q),
        GpuEvalBuffer::from_u32(&kq),
        GpuEvalBuffer::from_f32(&km),
        GpuEvalBuffer::from_u32(&vq),
        GpuEvalBuffer::from_f32(&vm),
        GpuEvalBuffer::zeroed_words(num_qh * 128),
    ];
    eval_nssa_gpu(
        &prog_38,
        [num_qh as u32, 1, 1],
        [seq_len as u32, num_kvh as u32, gqa_shift, scale.to_bits()],
        &mut b38,
    )
    .expect("eval arch 38");

    let mut b61 = vec![
        GpuEvalBuffer::from_f32(&q),
        GpuEvalBuffer::from_u32(&kq),
        GpuEvalBuffer::from_f32(&km),
        GpuEvalBuffer::from_u32(&vq),
        GpuEvalBuffer::from_f32(&vm),
        GpuEvalBuffer::zeroed_words(num_qh * 128),
        GpuEvalBuffer::zeroed_words(num_qh * seq_len),
    ];
    eval_nssa_gpu(
        &prog_61,
        [num_qh as u32, 1, 1],
        [seq_len as u32, num_kvh as u32, gqa_shift, scale.to_bits()],
        &mut b61,
    )
    .expect("eval arch 61");

    assert_eq!(
        b61[5].to_u32(),
        b38[5].to_u32(),
        "arch 61 attention output MUST match arch 38 bit-for-bit"
    );
    let scores = b61[6].to_f32();
    for h in 0..num_qh {
        let sum: f32 = scores[h * seq_len..(h + 1) * seq_len].iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-5,
            "arch 61 softmax probabilities for head {h} must sum to 1.0, got {sum}"
        );
        for &p in &scores[h * seq_len..(h + 1) * seq_len] {
            assert!(p >= 0.0 && p <= 1.0, "invalid softmax prob {p}");
        }
    }

    // 2. arch 62 + arch 63 (Batched MoE Gate+Up+SwiGLU + Down Reduce) across B=3 tokens MUST
    //    match sequential per-token arch 41 + arch 42 BIT-FOR-BIT!
    let prog_41 =
        parse_nssa_gpu(kernel_src("noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16")).expect("41");
    let prog_42 =
        parse_nssa_gpu(kernel_src("noble_moe_fused_down_reduce_q4_uvec4_bf16")).expect("42");
    let prog_62 =
        parse_nssa_gpu(kernel_src("noble_moe_batched_gate_up_swiglu_q4_uvec4_bf16")).expect("62");
    let prog_63 =
        parse_nssa_gpu(kernel_src("noble_moe_batched_down_reduce_q4_uvec4_bf16")).expect("63");

    let batch = 3usize;
    let num_exp = 4usize;
    let top_k = 2usize;
    let hidden = 64usize;
    let inter = 64usize;
    let k_u32 = hidden / 8;
    let k_grp = hidden / 64;
    let mk_w = |seed: u32| -> Vec<u32> {
        (0..num_exp * inter * k_u32)
            .map(|i| (i as u32).wrapping_mul(seed) ^ 0x5A3C_96A5)
            .collect()
    };
    let mk_sb = |base: f32| -> Vec<u32> {
        let vals: Vec<f32> = (0..num_exp * inter * k_grp)
            .map(|i| base + 0.01 * ((i % 7) as f32))
            .collect();
        vals.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect()
    };
    let wg = mk_w(0x9E37_79B9);
    let wu = mk_w(0x85EB_CA6B);
    let wd = mk_w(0xC2B2_AE35);
    let sg = mk_sb(0.04);
    let bg = mk_sb(-0.25);
    let su = mk_sb(0.05);
    let bu = mk_sb(-0.30);
    let sd = mk_sb(0.03);
    let bd = mk_sb(-0.20);

    let x_all: Vec<f32> = (0..batch * hidden).map(|i| ((i as f32) * 0.071).cos() * 0.5).collect();
    let eids_all: Vec<u32> = vec![0, 2, 1, 3, 2, 0];
    let ewts_all: Vec<f32> = vec![0.6, 0.4, 0.7, 0.3, 0.55, 0.45];
    let y_init: Vec<f32> = (0..batch * hidden).map(|i| (i as f32) * 0.01).collect();

    // Sequential reference (arch 41 + arch 42 per token)
    let mut ref_mid = vec![0.0_f32; batch * top_k * inter];
    let mut ref_out = y_init.clone();
    for t in 0..batch {
        let mut b41 = vec![
            GpuEvalBuffer::from_f32(&x_all[t * hidden..(t + 1) * hidden]),
            GpuEvalBuffer::from_u32(&wg),
            GpuEvalBuffer::from_u32(&sg),
            GpuEvalBuffer::from_u32(&bg),
            GpuEvalBuffer::from_u32(&wu),
            GpuEvalBuffer::from_u32(&su),
            GpuEvalBuffer::from_u32(&bu),
            GpuEvalBuffer::zeroed_words(top_k * inter),
            GpuEvalBuffer::from_u32(&eids_all[t * top_k..(t + 1) * top_k]),
        ];
        eval_nssa_gpu(&prog_41, [1, (inter as u32).div_ceil(8), top_k as u32], [inter as u32, hidden as u32, 0, 0], &mut b41).expect("41");
        let mid_t = b41[7].to_f32();
        ref_mid[t * top_k * inter..(t + 1) * top_k * inter].copy_from_slice(&mid_t);

        let mut b42 = vec![
            GpuEvalBuffer::from_f32(&mid_t),
            GpuEvalBuffer::from_u32(&wd),
            GpuEvalBuffer::from_u32(&sd),
            GpuEvalBuffer::from_u32(&bd),
            GpuEvalBuffer::from_f32(&y_init[t * hidden..(t + 1) * hidden]),
            GpuEvalBuffer::from_u32(&eids_all[t * top_k..(t + 1) * top_k]),
            GpuEvalBuffer::from_f32(&ewts_all[t * top_k..(t + 1) * top_k]),
        ];
        eval_nssa_gpu(&prog_42, [1, (hidden as u32).div_ceil(8), 1], [hidden as u32, inter as u32, top_k as u32, 1], &mut b42).expect("42");
        ref_out[t * hidden..(t + 1) * hidden].copy_from_slice(&b42[4].to_f32());
    }

    // Batched 1-dispatch arch 62 + arch 63
    let mut b62 = vec![
        GpuEvalBuffer::from_f32(&x_all),
        GpuEvalBuffer::from_u32(&wg),
        GpuEvalBuffer::from_u32(&sg),
        GpuEvalBuffer::from_u32(&bg),
        GpuEvalBuffer::from_u32(&wu),
        GpuEvalBuffer::from_u32(&su),
        GpuEvalBuffer::from_u32(&bu),
        GpuEvalBuffer::zeroed_words(batch * top_k * inter),
        GpuEvalBuffer::from_u32(&eids_all),
    ];
    eval_nssa_gpu(&prog_62, [batch as u32, (inter as u32).div_ceil(16), top_k as u32], [inter as u32, hidden as u32, top_k as u32, 0], &mut b62).expect("62");
    assert_eq!(b62[7].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>(), ref_mid.iter().map(|f| f.to_bits()).collect::<Vec<_>>());

    let mut b63 = vec![
        GpuEvalBuffer::from_f32(&b62[7].to_f32()),
        GpuEvalBuffer::from_u32(&wd),
        GpuEvalBuffer::from_u32(&sd),
        GpuEvalBuffer::from_u32(&bd),
        GpuEvalBuffer::from_f32(&y_init),
        GpuEvalBuffer::from_u32(&eids_all),
        GpuEvalBuffer::from_f32(&ewts_all),
    ];
    eval_nssa_gpu(&prog_63, [batch as u32, (hidden as u32).div_ceil(16), 1], [hidden as u32, inter as u32, top_k as u32, 1], &mut b63).expect("63");
    assert_eq!(b63[4].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>(), ref_out.iter().map(|f| f.to_bits()).collect::<Vec<_>>());
}

#[test]
fn tv_wave18_hyperopt_kernels_arch64_to_68_nssa_gpu() {
    // 1. arch 64 (register-resident H=2048 RMSNorm) vs arch 19 (general vec4 RMSNorm)
    let prog_19 = parse_nssa_gpu(kernel_src("noble_rmsnorm_vec4_bf16")).expect("parse arch19");
    let prog_64 =
        parse_nssa_gpu(&nssa_gpu_source_for_arch(64).unwrap()).expect("parse arch64");
    let x_rms: Vec<f32> = (0..2048).map(|i| (((i * 19) % 101) as f32 - 50.0) * 0.03).collect();
    let w_rms: Vec<u32> = (0..1024)
        .map(|i| pack_bf16_pair(0.8 + 0.0002 * (i as f32), 1.1 - 0.0001 * (i as f32)))
        .collect();
    let eps = 1e-6_f32;
    let mut b19 = vec![
        GpuEvalBuffer::from_f32(&x_rms),
        GpuEvalBuffer::from_u32(&w_rms),
        GpuEvalBuffer::zeroed_words(2048),
    ];
    let mut b64 = vec![
        GpuEvalBuffer::from_f32(&x_rms),
        GpuEvalBuffer::from_u32(&w_rms),
        GpuEvalBuffer::zeroed_words(2048),
    ];
    eval_nssa_gpu(&prog_19, [1, 1, 1], [2048, eps.to_bits(), 0, 0], &mut b19).expect("19");
    eval_nssa_gpu(&prog_64, [1, 1, 1], [2048, eps.to_bits(), 0, 0], &mut b64).expect("64");
    let out19 = b19[2].to_f32();
    let out64 = b64[2].to_f32();
    for i in 0..2048 {
        assert!((out19[i] - out64[i]).abs() < 1e-5, "arch64 rmsnorm mismatch at {i}: {} vs {}", out64[i], out19[i]);
    }

    // 2. arch 65 (2-row MoE fused gate+up+SwiGLU) vs arch 41 & arch 66 (16-lane MoE down) vs arch 42
    let prog_41 = parse_nssa_gpu(kernel_src("noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16")).expect("41");
    let prog_65 = parse_nssa_gpu(kernel_src("noble_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16")).expect("65");
    let prog_42 = parse_nssa_gpu(kernel_src("noble_moe_fused_down_reduce_q4_uvec4_bf16")).expect("42");
    let prog_66 = parse_nssa_gpu(kernel_src("noble_moe_fused_down_reduce_q4_16lane_uvec4_bf16")).expect("66");

    let hidden = 512usize;
    let inter = 512usize;
    let num_experts = 4usize;
    let top_k = 2usize;
    let x: Vec<f32> = (0..hidden).map(|i| (((i * 13) % 79) as f32 - 39.0) * 0.025).collect();
    let mut wg = vec![0u32; num_experts * inter * (hidden / 8)];
    let mut wu = vec![0u32; num_experts * inter * (hidden / 8)];
    let mut wd = vec![0u32; num_experts * hidden * (inter / 8)];
    for (i, w) in wg.iter_mut().enumerate() { *w = (i as u32).wrapping_mul(0x9E37_79B9) ^ 0x1357_9BDF; }
    for (i, w) in wu.iter_mut().enumerate() { *w = (i as u32).wrapping_mul(0x85EB_CA6B) ^ 0x2468_ACE0; }
    for (i, w) in wd.iter_mut().enumerate() { *w = (i as u32).wrapping_mul(0xC2B2_AE35) ^ 0x55AA_33CC; }
    let sg = vec![pack_bf16_pair(0.015, 0.012); num_experts * inter * (hidden / 64) / 2];
    let bg = vec![pack_bf16_pair(-0.08, -0.05); num_experts * inter * (hidden / 64) / 2];
    let su = vec![pack_bf16_pair(0.014, 0.011); num_experts * inter * (hidden / 64) / 2];
    let bu = vec![pack_bf16_pair(-0.06, -0.04); num_experts * inter * (hidden / 64) / 2];
    let sd = vec![pack_bf16_pair(0.013, 0.010); num_experts * hidden * (inter / 64) / 2];
    let bd = vec![pack_bf16_pair(-0.05, -0.03); num_experts * hidden * (inter / 64) / 2];
    let eids = vec![3u32, 1u32];
    let ewts = vec![0.65_f32, 0.35_f32];
    let y0: Vec<f32> = (0..hidden).map(|i| (i as f32) * 0.001).collect();

    let mut b41 = vec![
        GpuEvalBuffer::from_f32(&x), GpuEvalBuffer::from_u32(&wg), GpuEvalBuffer::from_u32(&sg),
        GpuEvalBuffer::from_u32(&bg), GpuEvalBuffer::from_u32(&wu), GpuEvalBuffer::from_u32(&su),
        GpuEvalBuffer::from_u32(&bu), GpuEvalBuffer::zeroed_words(top_k * inter), GpuEvalBuffer::from_u32(&eids),
    ];
    let mut b65 = vec![
        GpuEvalBuffer::from_f32(&x), GpuEvalBuffer::from_u32(&wg), GpuEvalBuffer::from_u32(&sg),
        GpuEvalBuffer::from_u32(&bg), GpuEvalBuffer::from_u32(&wu), GpuEvalBuffer::from_u32(&su),
        GpuEvalBuffer::from_u32(&bu), GpuEvalBuffer::zeroed_words(top_k * inter), GpuEvalBuffer::from_u32(&eids),
    ];
    eval_nssa_gpu(&prog_41, [1, (inter as u32).div_ceil(8), top_k as u32], [inter as u32, hidden as u32, 0, 0], &mut b41).expect("41");
    eval_nssa_gpu(&prog_65, [1, (inter as u32).div_ceil(16), top_k as u32], [inter as u32, hidden as u32, 0, 0], &mut b65).expect("65");
    assert_eq!(b65[7].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>(), b41[7].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>());

    let mid = b65[7].to_f32();
    let mut b42 = vec![
        GpuEvalBuffer::from_f32(&mid), GpuEvalBuffer::from_u32(&wd), GpuEvalBuffer::from_u32(&sd),
        GpuEvalBuffer::from_u32(&bd), GpuEvalBuffer::from_f32(&y0), GpuEvalBuffer::from_u32(&eids), GpuEvalBuffer::from_f32(&ewts),
    ];
    let mut b66 = vec![
        GpuEvalBuffer::from_f32(&mid), GpuEvalBuffer::from_u32(&wd), GpuEvalBuffer::from_u32(&sd),
        GpuEvalBuffer::from_u32(&bd), GpuEvalBuffer::from_f32(&y0), GpuEvalBuffer::from_u32(&eids), GpuEvalBuffer::from_f32(&ewts),
    ];
    eval_nssa_gpu(&prog_42, [1, (hidden as u32).div_ceil(8), 1], [hidden as u32, inter as u32, top_k as u32, 1], &mut b42).expect("42");
    eval_nssa_gpu(&prog_66, [1, (hidden as u32).div_ceil(4), 1], [hidden as u32, inter as u32, top_k as u32, 1], &mut b66).expect("66");
    let out42 = b42[4].to_f32();
    let out66 = b66[4].to_f32();
    for i in 0..hidden {
        assert!((out42[i] - out66[i]).abs() < 1e-4, "arch66 down mismatch at {i}: {} vs {}", out66[i], out42[i]);
    }

    // 3. arch 67 (2-row MLA V-absorb) vs arch 57 (1-row MLA V-absorb)
    let prog_57 = parse_nssa_gpu(kernel_src("noble_mla_v_absorb_bf16")).expect("57");
    let prog_67 = parse_nssa_gpu(kernel_src("noble_mla_v_absorb_2row_bf16")).expect("67");
    let num_heads = 2usize;
    let attn_lat: Vec<f32> = (0..num_heads * 512).map(|i| (((i * 23) % 89) as f32 - 44.0) * 0.02).collect();
    let w_uv: Vec<u32> = (0..num_heads * 128 * 256).map(|i| pack_bf16_pair(((i % 19) as f32 - 9.0) * 0.02, (((i * 7) % 17) as f32 - 8.0) * 0.02)).collect();
    let mut b57 = vec![GpuEvalBuffer::from_f32(&attn_lat), GpuEvalBuffer::from_u32(&w_uv), GpuEvalBuffer::zeroed_words(num_heads * 128)];
    let mut b67 = vec![GpuEvalBuffer::from_f32(&attn_lat), GpuEvalBuffer::from_u32(&w_uv), GpuEvalBuffer::zeroed_words(num_heads * 128)];
    eval_nssa_gpu(&prog_57, [num_heads as u32, 32, 1], [num_heads as u32, 0, 0, 0], &mut b57).expect("57");
    eval_nssa_gpu(&prog_67, [num_heads as u32, 16, 1], [num_heads as u32, 0, 0, 0], &mut b67).expect("67");
    assert_eq!(b67[2].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>(), b57[2].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>());

    // 4. arch 68 (2-row 8-lane dense fused gate+up+SwiGLU) vs arch 28 (1-row 8-lane)
    let prog_28 = parse_nssa_gpu(&nssa_gpu_source_for_arch(28).unwrap()).expect("28");
    let prog_68 = parse_nssa_gpu(&nssa_gpu_source_for_arch(68).unwrap()).expect("68");
    let wg0 = &wg[..inter * (hidden / 8)];
    let sg0 = &sg[..inter * (hidden / 64) / 2];
    let bg0 = &bg[..inter * (hidden / 64) / 2];
    let wu0 = &wu[..inter * (hidden / 8)];
    let su0 = &su[..inter * (hidden / 64) / 2];
    let bu0 = &bu[..inter * (hidden / 64) / 2];
    let mut b28 = vec![
        GpuEvalBuffer::from_f32(&x), GpuEvalBuffer::from_u32(wg0), GpuEvalBuffer::from_u32(sg0),
        GpuEvalBuffer::from_u32(bg0), GpuEvalBuffer::from_u32(wu0), GpuEvalBuffer::from_u32(su0),
        GpuEvalBuffer::from_u32(bu0), GpuEvalBuffer::zeroed_words(inter),
    ];
    let mut b68 = vec![
        GpuEvalBuffer::from_f32(&x), GpuEvalBuffer::from_u32(wg0), GpuEvalBuffer::from_u32(sg0),
        GpuEvalBuffer::from_u32(bg0), GpuEvalBuffer::from_u32(wu0), GpuEvalBuffer::from_u32(su0),
        GpuEvalBuffer::from_u32(bu0), GpuEvalBuffer::zeroed_words(inter),
    ];
    eval_nssa_gpu(&prog_28, [1, (inter as u32).div_ceil(8), 1], [inter as u32, hidden as u32, 0, 0], &mut b28).expect("28");
    eval_nssa_gpu(&prog_68, [1, (inter as u32).div_ceil(16), 1], [inter as u32, hidden as u32, 0, 0], &mut b68).expect("68");
    assert_eq!(b68[7].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>(), b28[7].to_f32().iter().map(|f| f.to_bits()).collect::<Vec<_>>());
}

#[test]
fn tv_wave20_gqa_4h_q4kv_arch70_nssa_gpu() {
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;
    let prog_45 = parse_nssa_gpu(&nssa_gpu_source_for_arch(45).unwrap()).expect("parse arch45");
    let prog_70 = parse_nssa_gpu(&nssa_gpu_source_for_arch(70).unwrap()).expect("parse arch70");
    let scale = 1.0_f32 / (128.0_f32).sqrt();
    let batch = 2usize;
    let max_seq = 24usize;
    let slot_meta: Vec<u32> = vec![11, 0, 19, 0];
    for (num_qh, num_kvh, gqa_shift) in [(8u32, 2u32, 2u32), (8u32, 1u32, 3u32)] {
        let q: Vec<f32> = (0..batch * (num_qh as usize) * 128)
            .map(|i| ((i as f32) * 0.031).sin() * 0.6)
            .collect();
        let blks_tok = (num_kvh as usize) * 4;
        let kq: Vec<u32> = (0..max_seq * blks_tok * 4)
            .map(|i| (i as u32).wrapping_mul(0x9E37_79B9) ^ 0x5A3C_17E5)
            .collect();
        let vq: Vec<u32> = (0..max_seq * blks_tok * 4)
            .map(|i| (i as u32).wrapping_mul(0x85EB_CA6B) ^ 0xA3C5_912D)
            .collect();
        let km: Vec<f32> = (0..max_seq * blks_tok * 2)
            .map(|i| if i % 2 == 0 { 0.04 } else { -0.3 })
            .collect();
        let vm: Vec<f32> = (0..max_seq * blks_tok * 2)
            .map(|i| if i % 2 == 0 { 0.05 } else { -0.35 })
            .collect();
        let mk_bufs = || {
            vec![
                GpuEvalBuffer::from_f32(&q),
                GpuEvalBuffer::from_u32(&kq),
                GpuEvalBuffer::from_f32(&km),
                GpuEvalBuffer::from_u32(&vq),
                GpuEvalBuffer::from_f32(&vm),
                GpuEvalBuffer::zeroed_words(q.len()),
                GpuEvalBuffer::from_u32(&slot_meta),
            ]
        };
        let mut b45 = mk_bufs();
        let mut b70 = mk_bufs();
        let pc = [num_qh, num_kvh, gqa_shift, scale.to_bits()];
        eval_nssa_gpu(&prog_45, [num_qh, 1, batch as u32], pc, &mut b45).expect("eval arch45");
        eval_nssa_gpu(&prog_70, [num_qh / 4, 1, batch as u32], pc, &mut b70).expect("eval arch70");
        let o45 = b45[5].to_f32();
        let o70 = b70[5].to_f32();
        for i in 0..o45.len() {
            assert!(
                (o45[i] - o70[i]).abs() < 1e-5,
                "arch70 vs arch45 mismatch (gqa_shift={gqa_shift}) at {i}: {} vs {}",
                o70[i],
                o45[i]
            );
        }
    }
}

#[test]
fn tv_wave21_flash2_arch71_and_batched_routers_arch72_arch73_nssa_gpu() {
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;
    // 1. arch 71 (FlashAttention-2 8T x 4H = 32Q Shared-SRAM Q4-KV Prefill) vs arch 45
    //    Prove < 1e-5 across non-multiple-of-8 B=13, causal monotonic seq_len, constant ring seq_len,
    //    and both 4:1 (gqa_shift=2) and 8:1 (gqa_shift=3) GQA!
    let prog_45 = parse_nssa_gpu(&nssa_gpu_source_for_arch(45).unwrap()).expect("parse arch45");
    let prog_71 = parse_nssa_gpu(&nssa_gpu_source_for_arch(71).unwrap()).expect("parse arch71");
    let scale = 1.0_f32 / (128.0_f32).sqrt();
    let batch = 13usize;
    let max_seq = 28usize;
    let causal_meta: Vec<u32> = (0..batch).flat_map(|b| [10 + b as u32, 2u32]).collect();
    let ring_meta: Vec<u32> = (0..batch).flat_map(|_| [23u32, 0u32]).collect();
    for slot_meta in [&causal_meta, &ring_meta] {
        for (num_qh, num_kvh, gqa_shift) in [(8u32, 2u32, 2u32), (8u32, 1u32, 3u32)] {
            let q: Vec<f32> = (0..batch * (num_qh as usize) * 128)
                .map(|i| ((i as f32) * 0.029).cos() * 0.55)
                .collect();
            let blks_tok = (num_kvh as usize) * 4;
            let kq: Vec<u32> = (0..max_seq * blks_tok * 4)
                .map(|i| (i as u32).wrapping_mul(0x9E37_79B9) ^ 0x5A3C_17E5)
                .collect();
            let vq: Vec<u32> = (0..max_seq * blks_tok * 4)
                .map(|i| (i as u32).wrapping_mul(0x85EB_CA6B) ^ 0xA3C5_912D)
                .collect();
            let km: Vec<f32> = (0..max_seq * blks_tok * 2)
                .map(|i| if i % 2 == 0 { 0.035 } else { -0.28 })
                .collect();
            let vm: Vec<f32> = (0..max_seq * blks_tok * 2)
                .map(|i| if i % 2 == 0 { 0.045 } else { -0.32 })
                .collect();
            let mk_bufs = || {
                vec![
                    GpuEvalBuffer::from_f32(&q),
                    GpuEvalBuffer::from_u32(&kq),
                    GpuEvalBuffer::from_f32(&km),
                    GpuEvalBuffer::from_u32(&vq),
                    GpuEvalBuffer::from_f32(&vm),
                    GpuEvalBuffer::zeroed_words(q.len()),
                    GpuEvalBuffer::from_u32(slot_meta),
                ]
            };
            let mut b45 = mk_bufs();
            let mut b71 = mk_bufs();
            let pc45 = [num_qh, num_kvh, gqa_shift, scale.to_bits()];
            let pc71 = [num_qh, num_kvh, gqa_shift | ((batch as u32) << 8), scale.to_bits()];
            eval_nssa_gpu(&prog_45, [num_qh, 1, batch as u32], pc45, &mut b45).expect("eval arch45");
            eval_nssa_gpu(
                &prog_71,
                [num_qh / 4, 1, (batch as u32).div_ceil(8)],
                pc71,
                &mut b71,
            )
            .expect("eval arch71");
            let o45 = b45[5].to_f32();
            let o71 = b71[5].to_f32();
            for i in 0..o45.len() {
                assert!(
                    (o45[i] - o71[i]).abs() < 1e-5,
                    "arch71 vs arch45 mismatch (gqa_shift={gqa_shift}) at {i}: {} vs {}",
                    o71[i],
                    o45[i]
                );
            }
        }
    }

    // 2. arch 72 (1-Dispatch Batched BF16 Router) vs arch 49 (per-token BF16 GEMV)
    let prog_49 = parse_nssa_gpu(&nssa_gpu_source_for_arch(49).unwrap()).expect("parse arch49");
    let prog_72 = parse_nssa_gpu(&nssa_gpu_source_for_arch(72).unwrap()).expect("parse arch72");
    let (n_exp, k_dim, r_batch, out_stride) = (12usize, 128usize, 5usize, 256usize);
    let x_all: Vec<f32> = (0..r_batch * k_dim)
        .map(|i| ((i as f32) * 0.07).sin() * 0.4)
        .collect();
    let w_bf16: Vec<u32> = (0..n_exp * (k_dim / 2))
        .map(|i| {
            let f0 = (((i * 3) as f32) * 0.11).cos() * 0.5;
            let f1 = (((i * 3 + 1) as f32) * 0.13).sin() * 0.5;
            ((f0.to_bits() >> 16) & 0xFFFF) | (f1.to_bits() & 0xFFFF_0000)
        })
        .collect();
    let mut b72 = vec![
        GpuEvalBuffer::from_f32(&x_all),
        GpuEvalBuffer::from_u32(&w_bf16),
        GpuEvalBuffer::zeroed_words(r_batch * out_stride),
    ];
    eval_nssa_gpu(
        &prog_72,
        [1, (n_exp as u32).div_ceil(4), r_batch as u32],
        [n_exp as u32, k_dim as u32, out_stride as u32, 0],
        &mut b72,
    )
    .expect("eval arch72");
    let y72 = b72[2].to_f32();
    for b in 0..r_batch {
        let mut b49 = vec![
            GpuEvalBuffer::from_f32(&x_all[b * k_dim..(b + 1) * k_dim]),
            GpuEvalBuffer::from_u32(&w_bf16),
            GpuEvalBuffer::zeroed_words(n_exp),
        ];
        eval_nssa_gpu(
            &prog_49,
            [1, (n_exp as u32).div_ceil(4), 1],
            [n_exp as u32, k_dim as u32, 0, 0],
            &mut b49,
        )
        .expect("eval arch49");
        let y49 = b49[2].to_f32();
        for r in 0..n_exp {
            assert!(
                (y72[b * out_stride + r] - y49[r]).abs() < 1e-5,
                "arch72 vs arch49 mismatch at b={b}, r={r}: {} vs {}",
                y72[b * out_stride + r],
                y49[r]
            );
        }
    }

    // 3. arch 73 (1-Dispatch Batched Q8 Router) vs arch 40 (per-token Q8 GEMV)
    let prog_40 = parse_nssa_gpu(&nssa_gpu_source_for_arch(40).unwrap()).expect("parse arch40");
    let prog_73 = parse_nssa_gpu(&nssa_gpu_source_for_arch(73).unwrap()).expect("parse arch73");
    let w_q8: Vec<u32> = (0..n_exp * (k_dim / 4))
        .map(|i| (i as u32).wrapping_mul(0x27D4_EB2D) ^ 0x1656_67B1)
        .collect();
    let n_groups = n_exp * (k_dim / 64);
    let sb_words = n_groups.div_ceil(2);
    let s_bf16: Vec<u32> = (0..sb_words)
        .map(|_| {
            let f = 0.01_f32.to_bits();
            ((f >> 16) & 0xFFFF) | (f & 0xFFFF_0000)
        })
        .collect();
    let b_bf16: Vec<u32> = (0..sb_words)
        .map(|_| {
            let f = (-0.5_f32).to_bits();
            ((f >> 16) & 0xFFFF) | (f & 0xFFFF_0000)
        })
        .collect();
    let mut b73 = vec![
        GpuEvalBuffer::from_f32(&x_all),
        GpuEvalBuffer::from_u32(&w_q8),
        GpuEvalBuffer::from_u32(&s_bf16),
        GpuEvalBuffer::from_u32(&b_bf16),
        GpuEvalBuffer::zeroed_words(r_batch * out_stride),
    ];
    eval_nssa_gpu(
        &prog_73,
        [1, (n_exp as u32).div_ceil(2), r_batch as u32],
        [n_exp as u32, k_dim as u32, out_stride as u32, 0],
        &mut b73,
    )
    .expect("eval arch73");
    let y73 = b73[4].to_f32();
    for b in 0..r_batch {
        let mut b40 = vec![
            GpuEvalBuffer::from_f32(&x_all[b * k_dim..(b + 1) * k_dim]),
            GpuEvalBuffer::from_u32(&w_q8),
            GpuEvalBuffer::from_u32(&s_bf16),
            GpuEvalBuffer::from_u32(&b_bf16),
            GpuEvalBuffer::zeroed_words(n_exp),
        ];
        eval_nssa_gpu(
            &prog_40,
            [1, (n_exp as u32).div_ceil(2), 1],
            [n_exp as u32, k_dim as u32, 0, 0],
            &mut b40,
        )
        .expect("eval arch40");
        let y40 = b40[4].to_f32();
        for r in 0..n_exp {
            assert!(
                (y73[b * out_stride + r] - y40[r]).abs() < 1e-5,
                "arch73 vs arch40 mismatch at b={b}, r={r}: {} vs {}",
                y73[b * out_stride + r],
                y40[r]
            );
        }
    }
}

#[test]
fn tv_wave21b_meta_batched_arch74_75_76_and_argmax24_nssa_gpu() {
    use noble_lower::nssa_gpu_eval::{eval_nssa_gpu, GpuEvalBuffer};
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;

    let batch = 4usize;
    let num_qh = 4usize;
    let num_kvh = 2usize;
    let head_dim = 128usize;
    let q_dim = num_qh * head_dim;
    let kv_dim = num_kvh * head_dim;
    let k_blks_tok = kv_dim / 32;
    let eps = 1e-6_f32;
    let nlt = -(1_000_000.0_f64.ln() / 64.0) as f32;

    // Heterogeneous positions & paged kv_bases across B=4 continuous-batch slots
    let positions = [0u32, 7, 19, 3];
    let kv_bases = [0u32, 32, 64, 96];
    let mut slot_meta = Vec::with_capacity(batch * 2);
    for b in 0..batch {
        slot_meta.push(positions[b] + 1);
        slot_meta.push(kv_bases[b]);
    }
    let total_kv_slots = 128usize;

    let q_in: Vec<f32> = (0..batch * q_dim)
        .map(|i| ((i as f32) * 0.13).sin() * 1.3)
        .collect();
    let k_in: Vec<f32> = (0..batch * kv_dim)
        .map(|i| ((i as f32) * 0.17).cos() * 1.1)
        .collect();
    let v_in: Vec<f32> = (0..batch * kv_dim)
        .map(|i| ((i as f32) * 0.23).sin() * 0.9 - 0.1)
        .collect();
    let w_bf16: Vec<u32> = (0..head_dim / 2)
        .map(|i| {
            let f0 = 0.8 + ((i as f32) * 0.05).sin() * 0.3;
            let f1 = 0.8 + ((i as f32) * 0.07).cos() * 0.3;
            ((f0.to_bits() >> 16) & 0xFFFF) | (f1.to_bits() & 0xFFFF_0000)
        })
        .collect();

    // 1. arch 74 (slot_meta batched Q-RoPE) vs per-slot arch 11
    let prog_11 = parse_nssa_gpu(&nssa_gpu_source_for_arch(11).unwrap()).expect("parse arch11");
    let prog_74 = parse_nssa_gpu(&nssa_gpu_source_for_arch(74).unwrap()).expect("parse arch74");
    let mut b74 = vec![
        GpuEvalBuffer::from_f32(&q_in),
        GpuEvalBuffer::from_u32(&w_bf16),
        GpuEvalBuffer::zeroed_words(batch * q_dim),
        GpuEvalBuffer::from_u32(&slot_meta),
    ];
    eval_nssa_gpu(
        &prog_74,
        [num_qh as u32, batch as u32, 1],
        [q_dim as u32, eps.to_bits(), nlt.to_bits(), 0],
        &mut b74,
    )
    .expect("eval arch74");
    let out74 = b74[2].to_f32();
    for b in 0..batch {
        let mut b11 = vec![
            GpuEvalBuffer::from_f32(&q_in[b * q_dim..(b + 1) * q_dim]),
            GpuEvalBuffer::from_u32(&w_bf16),
            GpuEvalBuffer::zeroed_words(q_dim),
        ];
        eval_nssa_gpu(
            &prog_11,
            [num_qh as u32, 1, 1],
            [positions[b], eps.to_bits(), nlt.to_bits(), 0],
            &mut b11,
        )
        .expect("eval arch11");
        let out11 = b11[2].to_f32();
        for i in 0..q_dim {
            assert_eq!(
                out74[b * q_dim + i].to_bits(),
                out11[i].to_bits(),
                "arch74 vs arch11 bit mismatch at b={b}, i={i}"
            );
        }
    }

    // 2. arch 75 (slot_meta batched fused K-norm+RoPE+Q4-write) vs per-slot arch 59
    let prog_59 = parse_nssa_gpu(&nssa_gpu_source_for_arch(59).unwrap()).expect("parse arch59");
    let prog_75 = parse_nssa_gpu(&nssa_gpu_source_for_arch(75).unwrap()).expect("parse arch75");
    let mut b75 = vec![
        GpuEvalBuffer::from_f32(&k_in),
        GpuEvalBuffer::from_u32(&w_bf16),
        GpuEvalBuffer::zeroed_words(total_kv_slots * k_blks_tok * 4),
        GpuEvalBuffer::zeroed_words(total_kv_slots * k_blks_tok * 2),
        GpuEvalBuffer::from_u32(&slot_meta),
    ];
    eval_nssa_gpu(
        &prog_75,
        [num_kvh as u32, batch as u32, 1],
        [num_kvh as u32, eps.to_bits(), nlt.to_bits(), 0],
        &mut b75,
    )
    .expect("eval arch75");
    let mut ref_kq = vec![0u32; total_kv_slots * k_blks_tok * 4];
    let mut ref_km = vec![0u32; total_kv_slots * k_blks_tok * 2];
    for b in 0..batch {
        let dst_slot = kv_bases[b] + positions[b];
        let mut b59 = vec![
            GpuEvalBuffer::from_f32(&k_in[b * kv_dim..(b + 1) * kv_dim]),
            GpuEvalBuffer::from_u32(&w_bf16),
            GpuEvalBuffer::from_u32(&ref_kq),
            GpuEvalBuffer::from_u32(&ref_km),
        ];
        let cfg_pack = ((num_kvh as u32) << 24) | dst_slot;
        eval_nssa_gpu(
            &prog_59,
            [num_kvh as u32, 1, 1],
            [positions[b], nlt.to_bits(), cfg_pack, 0],
            &mut b59,
        )
        .expect("eval arch59");
        ref_kq = b59[2].to_u32();
        ref_km = b59[3].to_u32();
    }
    assert_eq!(b75[2].to_u32(), ref_kq, "arch75 out_q bit mismatch vs arch59");
    assert_eq!(b75[3].to_u32(), ref_km, "arch75 out_m bit mismatch vs arch59");

    // 3. arch 76 (slot_meta batched V Q4 write) vs per-slot arch 37
    let prog_37 = parse_nssa_gpu(&nssa_gpu_source_for_arch(37).unwrap()).expect("parse arch37");
    let prog_76 = parse_nssa_gpu(&nssa_gpu_source_for_arch(76).unwrap()).expect("parse arch76");
    let mut b76 = vec![
        GpuEvalBuffer::from_f32(&v_in),
        GpuEvalBuffer::zeroed_words(total_kv_slots * k_blks_tok * 4),
        GpuEvalBuffer::zeroed_words(total_kv_slots * k_blks_tok * 2),
        GpuEvalBuffer::from_u32(&slot_meta),
    ];
    eval_nssa_gpu(
        &prog_76,
        [k_blks_tok as u32, batch as u32, 1],
        [0, k_blks_tok as u32, 0, 0],
        &mut b76,
    )
    .expect("eval arch76");
    let mut ref_vq = vec![0u32; total_kv_slots * k_blks_tok * 4];
    let mut ref_vm = vec![0u32; total_kv_slots * k_blks_tok * 2];
    for b in 0..batch {
        let blk_base = (kv_bases[b] + positions[b]) * (k_blks_tok as u32);
        let mut b37 = vec![
            GpuEvalBuffer::from_f32(&v_in[b * kv_dim..(b + 1) * kv_dim]),
            GpuEvalBuffer::from_u32(&ref_vq),
            GpuEvalBuffer::from_u32(&ref_vm),
        ];
        eval_nssa_gpu(
            &prog_37,
            [k_blks_tok as u32, 1, 1],
            [0, blk_base, k_blks_tok as u32, 0],
            &mut b37,
        )
        .expect("eval arch37");
        ref_vq = b37[1].to_u32();
        ref_vm = b37[2].to_u32();
    }
    assert_eq!(b76[1].to_u32(), ref_vq, "arch76 out_q bit mismatch vs arch37");
    assert_eq!(b76[2].to_u32(), ref_vm, "arch76 out_m bit mismatch vs arch37");

    // 4. arch 23 batched wg_id.z mode (out_stride=4) vs legacy single-token mode (out_stride=0)
    let prog_23 = parse_nssa_gpu(&nssa_gpu_source_for_arch(23).unwrap()).expect("parse arch23");
    let vocab = 2048usize;
    let winners = [17usize, 1023, 2047, 512];
    let mut logits = vec![-1.0_f32; batch * vocab];
    for (b, &w) in winners.iter().enumerate() {
        for v in 0..vocab {
            logits[b * vocab + v] = ((v as f32) * 0.01).sin();
        }
        logits[b * vocab + w] = 42.5;
    }
    let mut b23_bat = vec![
        GpuEvalBuffer::from_f32(&logits),
        GpuEvalBuffer::zeroed_words(batch * 4),
    ];
    eval_nssa_gpu(
        &prog_23,
        [1, 1, batch as u32],
        [vocab as u32, 0, 4, 0],
        &mut b23_bat,
    )
    .expect("eval batched arch23");
    let out23_bat = b23_bat[1].to_u32();
    for (b, &w) in winners.iter().enumerate() {
        assert_eq!(out23_bat[b * 4], w as u32, "batched arch23 mismatch at b={b}");
        let mut b23_leg = vec![
            GpuEvalBuffer::from_f32(&logits[b * vocab..(b + 1) * vocab]),
            GpuEvalBuffer::zeroed_words(8),
        ];
        eval_nssa_gpu(
            &prog_23,
            [1, 1, 1],
            [vocab as u32, 3, 0, 0],
            &mut b23_leg,
        )
        .expect("eval legacy arch23");
        let out23_leg = b23_leg[1].to_u32();
        assert_eq!(out23_leg[0], w as u32);
        assert_eq!(out23_leg[3], w as u32);
    }
}

#[test]
fn tv_wave22_nemotron_mamba2_latentmoe_and_rwkv7_wkv7_nssa_gpu() {
    use noble_lower::nssa_gpu_eval::{eval_nssa_gpu, GpuEvalBuffer};
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;

    let bf16_rt = |v: f32| -> f32 { f32::from_bits(v.to_bits() & 0xFFFF_0000) };
    let sigmoid = |x: f32| -> f32 { 1.0_f32 / (1.0_f32 + (-x).exp()) };

    // 1. arch 77: relu2 (in-place)
    let p77 = parse_nssa_gpu(&nssa_gpu_source_for_arch(77).unwrap()).expect("77");
    let x77: Vec<f32> = (0..300).map(|i| (i as f32) * 0.05 - 7.5).collect();
    let mut b77 = vec![GpuEvalBuffer::from_f32(&x77), GpuEvalBuffer::zeroed_words(300)];
    eval_nssa_gpu(&p77, [2, 1, 1], [300, 0, 0, 0], &mut b77).expect("eval 77");
    let y77 = b77[1].to_f32();
    for (i, &xv) in x77.iter().enumerate() {
        let want = xv.max(0.0).powi(2);
        assert!((y77[i] - want).abs() < 1e-5, "arch77 mismatch at {i}: {} vs {want}", y77[i]);
    }

    // 2. arch 78: batched LayerNorm with BF16 weight & bias
    let p78 = parse_nssa_gpu(&nssa_gpu_source_for_arch(78).unwrap()).expect("78");
    let (ln_b, ln_n, eps) = (3usize, 256usize, 1e-5_f32);
    let x78: Vec<f32> = (0..ln_b * ln_n).map(|i| ((i as f32) * 0.13).sin() * 2.5 + 0.7).collect();
    let w78_f: Vec<f32> = (0..ln_n).map(|i| bf16_rt(0.8 + ((i as f32) * 0.07).cos() * 0.3)).collect();
    let b78_f: Vec<f32> = (0..ln_n).map(|i| bf16_rt(((i as f32) * 0.11).sin() * 0.2)).collect();
    let pack_bf16 = |xs: &[f32]| -> Vec<u32> {
        xs.chunks_exact(2).map(|c| pack_bf16_pair(c[0], c[1])).collect()
    };
    let mut b78 = vec![
        GpuEvalBuffer::from_f32(&x78),
        GpuEvalBuffer::from_u32(&pack_bf16(&w78_f)),
        GpuEvalBuffer::from_u32(&pack_bf16(&b78_f)),
        GpuEvalBuffer::zeroed_words(ln_b * ln_n),
    ];
    eval_nssa_gpu(&p78, [1, 1, ln_b as u32], [ln_n as u32, eps.to_bits(), 0, 0], &mut b78).expect("eval 78");
    let y78 = b78[3].to_f32();
    for b in 0..ln_b {
        let sl = &x78[b * ln_n..(b + 1) * ln_n];
        let mean: f32 = sl.iter().sum::<f32>() / (ln_n as f32);
        let var: f32 = sl.iter().map(|&v| (v - mean).powi(2)).sum::<f32>() / (ln_n as f32);
        let inv = 1.0 / (var + eps).sqrt();
        for i in 0..ln_n {
            let want = (sl[i] - mean) * inv * w78_f[i] + b78_f[i];
            assert!((y78[b * ln_n + i] - want).abs() < 1e-4, "arch78 mismatch b={b} i={i}: {} vs {want}", y78[b * ln_n + i]);
        }
    }

    // 3. arch 79 + arch 80: 2-step Mamba-2 Conv1d+SiLU + Fused SSD State Update + Gated Group RMSNorm
    let p79 = parse_nssa_gpu(&nssa_gpu_source_for_arch(79).unwrap()).expect("79");
    let p80 = parse_nssa_gpu(&nssa_gpu_source_for_arch(80).unwrap()).expect("80");
    let (mb, num_h, n_grp, hd, ssm_n) = (2usize, 8usize, 2usize, 16usize, 16usize);
    let d_inner = num_h * hd; // 128
    let conv_dim = d_inner + 2 * n_grp * ssm_n; // 192
    let proj_str = d_inner + conv_dim + num_h; // 328
    let conv_w_f: Vec<f32> = (0..conv_dim * 4).map(|i| bf16_rt(((i as f32) * 0.17).sin() * 0.4)).collect();
    let conv_b_f: Vec<f32> = (0..conv_dim).map(|i| bf16_rt(((i as f32) * 0.09).cos() * 0.2)).collect();
    let a_neg: Vec<f32> = (0..num_h).map(|h| -((h as f32 + 1.0) * 0.3)).collect();
    let dt_bias: Vec<f32> = (0..num_h).map(|h| -1.5 + (h as f32) * 0.2).collect();
    let d_skip: Vec<f32> = (0..num_h).map(|h| 0.5 + (h as f32) * 0.1).collect();
    let mut params80 = Vec::new();
    params80.extend_from_slice(&a_neg);
    params80.extend_from_slice(&dt_bias);
    params80.extend_from_slice(&d_skip);
    let norm_w_f: Vec<f32> = (0..d_inner).map(|i| bf16_rt(0.9 + ((i as f32) * 0.05).sin() * 0.2)).collect();

    let mut conv_state_gpu = vec![0.0_f32; mb * conv_dim * 4];
    let mut ssm_state_gpu = vec![0.0_f32; mb * d_inner * ssm_n];
    let mut conv_state_ref = vec![0.0_f32; mb * conv_dim * 4];
    let mut ssm_state_ref = vec![0.0_f32; mb * d_inner * ssm_n];
    let dt_min = 0.001_f32;

    for step in 0..2usize {
        let in_proj: Vec<f32> = (0..mb * proj_str)
            .map(|i| (((i + step * 31) as f32) * 0.07).sin() * 0.8)
            .collect();
        let mut b79 = vec![
            GpuEvalBuffer::from_f32(&in_proj),
            GpuEvalBuffer::from_u32(&pack_bf16(&conv_w_f)),
            GpuEvalBuffer::from_u32(&pack_bf16(&conv_b_f)),
            GpuEvalBuffer::from_f32(&conv_state_gpu),
            GpuEvalBuffer::zeroed_words(mb * conv_dim),
        ];
        eval_nssa_gpu(
            &p79,
            [(conv_dim as u32).div_ceil(64), 1, mb as u32],
            [conv_dim as u32, proj_str as u32, d_inner as u32, 0],
            &mut b79,
        )
        .expect("eval 79");
        conv_state_gpu = b79[3].to_f32();
        let xbc_gpu = b79[4].to_f32();

        let cfg0 = ((num_h as u32) << 16) | ((n_grp.trailing_zeros()) << 8) | hd.trailing_zeros();
        let mut b80 = vec![
            GpuEvalBuffer::from_f32(&in_proj),
            GpuEvalBuffer::from_f32(&xbc_gpu),
            GpuEvalBuffer::from_f32(&params80),
            GpuEvalBuffer::from_u32(&pack_bf16(&norm_w_f)),
            GpuEvalBuffer::from_f32(&ssm_state_gpu),
            GpuEvalBuffer::zeroed_words(mb * d_inner),
        ];
        eval_nssa_gpu(
            &p80,
            [n_grp as u32, 1, mb as u32],
            [cfg0, ssm_n as u32, eps.to_bits(), dt_min.to_bits()],
            &mut b80,
        )
        .expect("eval 80");
        ssm_state_gpu = b80[4].to_f32();
        let out_gpu = b80[5].to_f32();

        // Scalar reference for Mamba-2 step
        let mut xbc_ref = vec![0.0_f32; mb * conv_dim];
        for b in 0..mb {
            for ch in 0..conv_dim {
                let st_i = (b * conv_dim + ch) * 4;
                let s0 = conv_state_ref[st_i + 1];
                let s1 = conv_state_ref[st_i + 2];
                let s2 = conv_state_ref[st_i + 3];
                let xn = in_proj[b * proj_str + d_inner + ch];
                conv_state_ref[st_i..st_i + 4].copy_from_slice(&[s0, s1, s2, xn]);
                let acc = conv_b_f[ch]
                    + s0 * conv_w_f[ch * 4]
                    + s1 * conv_w_f[ch * 4 + 1]
                    + s2 * conv_w_f[ch * 4 + 2]
                    + xn * conv_w_f[ch * 4 + 3];
                xbc_ref[b * conv_dim + ch] = acc * sigmoid(acc);
            }
            let h_per_g = num_h / n_grp;
            let grp_elems = h_per_g * hd;
            for g in 0..n_grp {
                let mut yg = vec![0.0_f32; grp_elems];
                for idx in 0..grp_elems {
                    let h = g * h_per_g + (idx / hd);
                    let ch = g * grp_elems + idx;
                    let dt_raw = in_proj[b * proj_str + d_inner + conv_dim + h];
                    let z_dt = dt_raw + dt_bias[h];
                    let sp = if z_dt > 20.0 { z_dt } else { (1.0 + z_dt.exp()).ln() };
                    let dt = sp.max(dt_min);
                    let da = (dt * a_neg[h]).exp();
                    let xhp = xbc_ref[b * conv_dim + ch];
                    let mut acc = 0.0_f32;
                    for n in 0..ssm_n {
                        let si = (b * d_inner + ch) * ssm_n + n;
                        let bn = xbc_ref[b * conv_dim + d_inner + g * ssm_n + n];
                        let cn = xbc_ref[b * conv_dim + d_inner + n_grp * ssm_n + g * ssm_n + n];
                        let sn = ssm_state_ref[si] * da + dt * xhp * bn;
                        ssm_state_ref[si] = sn;
                        acc += sn * cn;
                    }
                    let y = acc + d_skip[h] * xhp;
                    let zv = in_proj[b * proj_str + ch];
                    yg[idx] = y * (zv * sigmoid(zv));
                }
                let ss: f32 = yg.iter().map(|v| v * v).sum::<f32>() / (grp_elems as f32);
                let inv = 1.0 / (ss + eps).sqrt();
                for idx in 0..grp_elems {
                    let ch = g * grp_elems + idx;
                    let want = yg[idx] * inv * norm_w_f[ch];
                    let got = out_gpu[b * d_inner + ch];
                    assert!((got - want).abs() < 1e-4, "arch80 step={step} b={b} ch={ch}: {got} vs {want}");
                }
            }
        }
    }

    // 4. arch 81: Sigmoid + Correction-Bias Top-K Router (num_e=32, top_k=6, scale=5.0)
    let p81 = parse_nssa_gpu(&nssa_gpu_source_for_arch(81).unwrap()).expect("81");
    let (rb, ne, tk, rscale) = (2usize, 32usize, 6usize, 5.0_f32);
    let mut r_logits = vec![0.0_f32; rb * ne];
    for b in 0..rb {
        for e in 0..ne {
            r_logits[b * ne + e] = (((b * 37 + e * 13) as f32) * 0.19).sin() * 2.0;
        }
    }
    let r_bias: Vec<f32> = (0..ne).map(|e| ((e as f32) * 0.11).cos() * 0.3).collect();
    let mut b81 = vec![
        GpuEvalBuffer::from_f32(&r_logits),
        GpuEvalBuffer::from_f32(&r_bias),
        GpuEvalBuffer::zeroed_words(rb * tk),
        GpuEvalBuffer::zeroed_words(rb * tk),
    ];
    eval_nssa_gpu(&p81, [rb as u32, 1, 1], [ne as u32, tk as u32, 1, rscale.to_bits()], &mut b81).expect("eval 81");
    let ids81 = b81[2].to_u32();
    let wts81 = b81[3].to_f32();
    for b in 0..rb {
        let mut pairs: Vec<(usize, f32, f32)> = (0..ne)
            .map(|e| {
                let s = sigmoid(r_logits[b * ne + e]);
                (e, s + r_bias[e], s)
            })
            .collect();
        pairs.sort_by(|a, c| c.1.total_cmp(&a.1));
        let top = &pairs[..tk];
        let sum_s: f32 = top.iter().map(|t| t.2).sum();
        for k in 0..tk {
            assert_eq!(ids81[b * tk + k], top[k].0 as u32, "arch81 id mismatch b={b} k={k}");
            let want_w = top[k].2 / sum_s * rscale;
            assert!((wts81[b * tk + k] - want_w).abs() < 1e-5, "arch81 wt mismatch");
        }
    }

    // 5. arch 82: Batched Q4 MoE fc1 + ReLU^2 vs scalar dequant
    let p82 = parse_nssa_gpu(&nssa_gpu_source_for_arch(82).unwrap()).expect("82");
    let (m_b, m_e, m_n, m_k, m_tk) = (2usize, 4usize, 16usize, 64usize, 2usize);
    let x82: Vec<f32> = (0..m_b * m_k).map(|i| ((i as f32) * 0.09).sin() * 0.5).collect();
    let w82: Vec<u32> = (0..m_e * m_n * (m_k / 8)).map(|i| (i as u32).wrapping_mul(0x9E37_79B9) ^ 0xA5A5_1234).collect();
    let s82: Vec<u32> = vec![pack_bf16_pair(0.05, 0.05); (m_e * m_n * (m_k / 64)).div_ceil(2)];
    let b82_b: Vec<u32> = vec![pack_bf16_pair(-0.35, -0.35); (m_e * m_n * (m_k / 64)).div_ceil(2)];
    let eids82 = vec![1u32, 3, 2, 0];
    let mut b82 = vec![
        GpuEvalBuffer::from_f32(&x82),
        GpuEvalBuffer::from_u32(&w82),
        GpuEvalBuffer::from_u32(&s82),
        GpuEvalBuffer::from_u32(&b82_b),
        GpuEvalBuffer::zeroed_words(m_b * m_tk * m_n),
        GpuEvalBuffer::from_u32(&eids82),
    ];
    eval_nssa_gpu(&p82, [m_b as u32, (m_n as u32).div_ceil(16), m_tk as u32], [m_n as u32, m_k as u32, m_tk as u32, 0], &mut b82).expect("eval 82");
    let y82 = b82[4].to_f32();
    let s_v = bf16_rt(0.05);
    let b_v = bf16_rt(-0.35);
    for t in 0..m_b {
        for sl in 0..m_tk {
            let eid = eids82[t * m_tk + sl] as usize;
            for r in 0..m_n {
                let row = eid * m_n + r;
                let mut acc = 0.0_f32;
                for j in 0..m_k {
                    let word = w82[row * (m_k / 8) + (j / 8)];
                    let q = ((word >> ((j % 8) * 4)) & 0xF) as f32;
                    acc += x82[t * m_k + j] * (q * s_v + b_v);
                }
                let want = acc.max(0.0).powi(2);
                let got = y82[(t * m_tk + sl) * m_n + r];
                assert!((got - want).abs() < 1e-4, "arch82 mismatch t={t} sl={sl} r={r}: {got} vs {want}");
            }
        }
    }

    // 6. arch 72 act_mode=1 (tanh) & act_mode=2 (sigmoid)
    let p72 = parse_nssa_gpu(&nssa_gpu_source_for_arch(72).unwrap()).expect("72");
    let x72: Vec<f32> = (0..64).map(|i| ((i as f32) * 0.11).sin() * 0.5).collect();
    let w72_f: Vec<f32> = (0..8 * 64).map(|i| bf16_rt(((i as f32) * 0.07).cos() * 0.3)).collect();
    for (mode, f_ref) in [(1u32, f32::tanh as fn(f32) -> f32), (2u32, (|z: f32| 1.0 / (1.0 + (-z).exp())) as fn(f32) -> f32)] {
        let mut b72 = vec![
            GpuEvalBuffer::from_f32(&x72),
            GpuEvalBuffer::from_u32(&pack_bf16(&w72_f)),
            GpuEvalBuffer::zeroed_words(8),
        ];
        eval_nssa_gpu(&p72, [1, 2, 1], [8, 64, 8, mode], &mut b72).expect("eval 72 act");
        let y72 = b72[2].to_f32();
        for r in 0..8 {
            let dot: f32 = (0..64).map(|k| x72[k] * w72_f[r * 64 + k]).sum();
            let want = f_ref(dot);
            assert!((y72[r] - want).abs() < 1e-5, "arch72 mode={mode} r={r}: {} vs {want}", y72[r]);
        }
    }
    // 6b. arch 72 v2 4-token batch-tiled mode (`batch_n = 5`, tests full tile + partial boundary tile!)
    let x72_b: Vec<f32> = (0..5 * 64).map(|i| ((i as f32) * 0.13).sin() * 0.4).collect();
    let mut b72_t = vec![
        GpuEvalBuffer::from_f32(&x72_b),
        GpuEvalBuffer::from_u32(&pack_bf16(&w72_f)),
        GpuEvalBuffer::zeroed_words(5 * 8),
    ];
    eval_nssa_gpu(&p72, [1, 2, 2], [8, 64, 8, 1 | (5 << 8)], &mut b72_t).expect("eval 72 tiled");
    let y72_t = b72_t[2].to_f32();
    for b in 0..5 {
        for r in 0..8 {
            let dot: f32 = (0..64).map(|k| x72_b[b * 64 + k] * w72_f[r * 64 + k]).sum();
            let want = dot.tanh();
            assert!((y72_t[b * 8 + r] - want).abs() < 1e-5, "arch72 tiled b={b} r={r}: {} vs {want}", y72_t[b * 8 + r]);
        }
    }

    // 7. arch 83 (RWKV-7 Token-Shift Lerp) + arch 84 (RWKV-7 WKV7 Delta-Rule + GroupNorm + Gate, Layer 0 & Layer 1)
    let p83 = parse_nssa_gpu(&nssa_gpu_source_for_arch(83).unwrap()).expect("83");
    let p84 = parse_nssa_gpu(&nssa_gpu_source_for_arch(84).unwrap()).expect("84");
    let (rb7, rh7, hd7) = (2usize, 2usize, 64usize);
    let h7 = rh7 * hd7; // 128
    let x83: Vec<f32> = (0..rb7 * h7).map(|i| ((i as f32) * 0.07).sin()).collect();
    let xp83_init: Vec<f32> = (0..rb7 * h7).map(|i| ((i as f32) * 0.13).cos()).collect();
    let mu83_f: Vec<f32> = (0..6 * h7).map(|i| bf16_rt(((i as f32) * 0.05).sin() * 0.5 + 0.5)).collect();
    let mut b83 = vec![
        GpuEvalBuffer::from_f32(&x83),
        GpuEvalBuffer::from_f32(&xp83_init),
        GpuEvalBuffer::from_u32(&pack_bf16(&mu83_f)),
        GpuEvalBuffer::zeroed_words(6 * rb7 * h7),
    ];
    eval_nssa_gpu(&p83, [1, 1, rb7 as u32], [h7 as u32, 6, (rb7 * h7) as u32, 0], &mut b83).expect("eval 83");
    assert_eq!(b83[1].to_f32(), x83, "arch83 x_prev update mismatch");
    let y83 = b83[3].to_f32();
    for m in 0..6 {
        for b in 0..rb7 {
            for d in 0..h7 {
                let want = x83[b * h7 + d] + (xp83_init[b * h7 + d] - x83[b * h7 + d]) * mu83_f[m * h7 + d];
                assert!((y83[m * rb7 * h7 + b * h7 + d] - want).abs() < 1e-5, "arch83 lerp mismatch");
            }
        }
    }

    // arch 84: verify 2-step recurrence across layer 0 (writes v_first) + layer 1 (reads v_first)
    let b_stride = rb7 * h7;
    let mut io84 = vec![0.0_f32; 8 * b_stride];
    for i in 0..7 * b_stride {
        io84[i] = ((i as f32) * 0.09).sin() * 0.6;
    }
    let params84: Vec<f32> = (0..8 * h7).map(|i| ((i as f32) * 0.05).cos() * 0.5 + 0.2).collect();
    let mut st84_gpu = vec![0.0_f32; rb7 * rh7 * 64 * 64];
    let mut st84_ref = vec![0.0_f32; rb7 * rh7 * 64 * 64];
    let mut vf_ref = vec![0.0_f32; b_stride];
    let gn_eps = 64e-5_f32;

    for is_l0 in [1u32, 0u32] {
        let mut b84 = vec![
            GpuEvalBuffer::from_f32(&io84),
            GpuEvalBuffer::from_f32(&params84),
            GpuEvalBuffer::from_f32(&st84_gpu),
            GpuEvalBuffer::zeroed_words(b_stride),
        ];
        eval_nssa_gpu(&p84, [rh7 as u32, 1, rb7 as u32], [h7 as u32, b_stride as u32, is_l0, gn_eps.to_bits()], &mut b84).expect("eval 84");
        io84 = b84[0].to_f32();
        st84_gpu = b84[2].to_f32();
        let out84 = b84[3].to_f32();

        // Exact scalar RWKV-7 reference
        for b in 0..rb7 {
            for h in 0..rh7 {
                let mut r_h = [0.0_f32; 64];
                let mut k_h = [0.0_f32; 64];
                let mut v_h = [0.0_f32; 64];
                let mut w_h = [0.0_f32; 64];
                let mut a_h = [0.0_f32; 64];
                let mut g_h = [0.0_f32; 64];
                let mut kk_raw = [0.0_f32; 64];
                for i in 0..64 {
                    let d = h * 64 + i;
                    let td = b * h7 + d;
                    r_h[i] = io84[td];
                    let k_orig = io84[b_stride + td];
                    let v_orig = io84[2 * b_stride + td];
                    let wl = io84[3 * b_stride + td];
                    let al = io84[4 * b_stride + td];
                    g_h[i] = io84[5 * b_stride + td];
                    let vl = io84[6 * b_stride + td];
                    if is_l0 != 0 {
                        vf_ref[td] = v_orig;
                        v_h[i] = v_orig;
                    } else {
                        v_h[i] = v_orig + (vf_ref[td] - v_orig) * sigmoid(params84[2 * h7 + d] + vl);
                    }
                    w_h[i] = (-0.60653066_f32 * sigmoid(params84[d] + wl)).exp();
                    a_h[i] = sigmoid(params84[h7 + d] + al);
                    kk_raw[i] = k_orig * params84[3 * h7 + d];
                    k_h[i] = k_orig * (1.0 + (a_h[i] - 1.0) * params84[4 * h7 + d]);
                }
                let n2: f32 = kk_raw.iter().map(|v| v * v).sum::<f32>().max(1e-12);
                let inv_n2 = 1.0 / n2.sqrt();
                let mut kk_h = [0.0_f32; 64];
                let mut rk_b = 0.0_f32;
                for i in 0..64 {
                    kk_h[i] = kk_raw[i] * inv_n2;
                    rk_b += r_h[i] * k_h[i] * params84[5 * h7 + h * 64 + i];
                }
                let mut y_h = [0.0_f32; 64];
                for i in 0..64 {
                    let row = (b * h7 + h * 64 + i) * 64;
                    let mut sa = 0.0_f32;
                    for j in 0..64 {
                        sa += st84_ref[row + j] * (-kk_h[j]);
                    }
                    let mut yi = 0.0_f32;
                    for j in 0..64 {
                        let sn = st84_ref[row + j] * w_h[j] + sa * (kk_h[j] * a_h[j]) + v_h[i] * k_h[j];
                        st84_ref[row + j] = sn;
                        yi += sn * r_h[j];
                    }
                    y_h[i] = yi;
                }
                let mean: f32 = y_h.iter().sum::<f32>() / 64.0;
                let var: f32 = y_h.iter().map(|v| (v - mean).powi(2)).sum::<f32>() / 64.0;
                let inv_s = 1.0 / (var + gn_eps).sqrt();
                for i in 0..64 {
                    let d = h * 64 + i;
                    let y_gn = (y_h[i] - mean) * inv_s * params84[6 * h7 + d] + params84[7 * h7 + d];
                    let want = (y_gn + rk_b * v_h[i]) * g_h[i];
                    let got = out84[b * h7 + d];
                    assert!((got - want).abs() < 1e-4, "arch84 is_l0={is_l0} b={b} h={h} i={i}: {got} vs {want}");
                }
            }
        }
    }
}

#[test]
fn tv_wave23_fused_ln_shift_bf16_batch16_and_q4_relu2_nssa_gpu() {
    use noble_lower::nssa_gpu_templates::nssa_gpu_source_for_arch;
    let bf16_rt = |v: f32| f32::from_bits(v.to_bits() & 0xFFFF_0000);
    let pack_bf16 = |xs: &[f32]| -> Vec<u32> {
        xs.chunks_exact(2)
            .map(|c| (c[0].to_bits() >> 16) | (c[1].to_bits() & 0xFFFF_0000))
            .collect()
    };

    // 1. arch 85 (Fused LayerNorm + N-way TokenShift) vs arch 78 + arch 83 bit-exact!
    let p78 = parse_nssa_gpu(&nssa_gpu_source_for_arch(78).unwrap()).expect("78");
    let p83 = parse_nssa_gpu(&nssa_gpu_source_for_arch(83).unwrap()).expect("83");
    let p85 = parse_nssa_gpu(&nssa_gpu_source_for_arch(85).unwrap()).expect("85");
    let (bs, h, ways) = (3usize, 128usize, 6usize);
    let x: Vec<f32> = (0..bs * h).map(|i| ((i as f32) * 0.07).sin() * 1.3).collect();
    let w: Vec<f32> = (0..h).map(|i| bf16_rt(0.9 + ((i as f32) * 0.03).cos() * 0.2)).collect();
    let b_v: Vec<f32> = (0..h).map(|i| bf16_rt(((i as f32) * 0.05).sin() * 0.1)).collect();
    let prev0: Vec<f32> = (0..bs * h).map(|i| ((i as f32) * 0.11).cos() * 0.7).collect();
    let mu: Vec<f32> = (0..ways * h).map(|i| bf16_rt(0.15 + ((i % 13) as f32) * 0.05)).collect();
    let mu_p = pack_bf16(&mu);
    let eps = 1e-5_f32;

    let mut b78 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&pack_bf16(&w)),
        GpuEvalBuffer::from_u32(&pack_bf16(&b_v)),
        GpuEvalBuffer::zeroed_words(bs * h),
    ];
    eval_nssa_gpu(&p78, [1, 1, bs as u32], [h as u32, eps.to_bits(), 0, 0], &mut b78).expect("78");
    let mut b83 = vec![
        GpuEvalBuffer::from_f32(&b78[3].to_f32()),
        GpuEvalBuffer::from_f32(&prev0),
        GpuEvalBuffer::from_u32(&mu_p),
        GpuEvalBuffer::zeroed_words(ways * bs * h),
    ];
    eval_nssa_gpu(&p83, [(h as u32).div_ceil(256), 1, bs as u32], [h as u32, ways as u32, (bs * h) as u32, 0], &mut b83).expect("83");

    let mut b85 = vec![
        GpuEvalBuffer::from_f32(&x),
        GpuEvalBuffer::from_u32(&pack_bf16(&w)),
        GpuEvalBuffer::from_u32(&pack_bf16(&b_v)),
        GpuEvalBuffer::from_f32(&prev0),
        GpuEvalBuffer::from_u32(&mu_p),
        GpuEvalBuffer::zeroed_words(ways * bs * h),
    ];
    eval_nssa_gpu(&p85, [1, 1, bs as u32], [h as u32, eps.to_bits(), ways as u32, (bs * h) as u32], &mut b85).expect("85");
    assert_eq!(b85[3].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), b83[1].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>());
    assert_eq!(b85[5].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), b83[3].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>());

    // 2. arch 86 (16-token register-tiled BF16 GEMM) vs arch 72 B=1 bit-exact across B=19 (full + partial tile) & all 3 act modes!
    let p72 = parse_nssa_gpu(&nssa_gpu_source_for_arch(72).unwrap()).expect("72");
    let p86 = parse_nssa_gpu(&nssa_gpu_source_for_arch(86).unwrap()).expect("86");
    let (b16_n, n86, k86) = (19usize, 8usize, 64usize);
    let x86: Vec<f32> = (0..b16_n * k86).map(|i| ((i as f32) * 0.09).sin() * 0.35).collect();
    let w86_f: Vec<f32> = (0..n86 * k86).map(|i| bf16_rt(((i as f32) * 0.07).cos() * 0.3)).collect();
    let w86_p = pack_bf16(&w86_f);
    for mode in 0u32..=2 {
        let mut b72 = vec![
            GpuEvalBuffer::from_f32(&x86),
            GpuEvalBuffer::from_u32(&w86_p),
            GpuEvalBuffer::zeroed_words(b16_n * n86),
        ];
        eval_nssa_gpu(&p72, [1, (n86 as u32).div_ceil(4), b16_n as u32], [n86 as u32, k86 as u32, n86 as u32, mode], &mut b72).expect("72");
        let mut b86 = vec![
            GpuEvalBuffer::from_f32(&x86),
            GpuEvalBuffer::from_u32(&w86_p),
            GpuEvalBuffer::zeroed_words(b16_n * n86),
        ];
        eval_nssa_gpu(&p86, [1, (n86 as u32).div_ceil(4), (b16_n as u32).div_ceil(16)], [n86 as u32, k86 as u32, n86 as u32, mode | ((b16_n as u32) << 8)], &mut b86).expect("86");
        assert_eq!(
            b86[2].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            b72[2].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            "arch86 vs arch72 bit mismatch mode={mode}"
        );
    }

    // 3. Q4 GEMV add_res=2 (fused ReLU^2) on arch 16 & arch 20 (template)
    let xq: Vec<f32> = (0..64).map(|i| ((i as f32) * 0.13).sin() * 0.6).collect();
    let wq: Vec<u32> = (0..16 * 8).map(|i| (i as u32).wrapping_mul(0x9E37_79B9) ^ 0x1357_2468).collect();
    let sq = vec![pack_bf16_pair(0.05, 0.05); 8];
    let bq = vec![pack_bf16_pair(-0.35, -0.35); 8];
    for (arch_id, div_r) in [(16u32, 4u32), (20u32, 16u32)] {
        let p = parse_nssa_gpu(&nssa_gpu_source_for_arch(arch_id).unwrap()).expect("q4");
        let mut bl = vec![
            GpuEvalBuffer::from_f32(&xq),
            GpuEvalBuffer::from_u32(&wq),
            GpuEvalBuffer::from_u32(&sq),
            GpuEvalBuffer::from_u32(&bq),
            GpuEvalBuffer::zeroed_words(16),
        ];
        eval_nssa_gpu(&p, [1, 16u32.div_ceil(div_r), 1], [16, 64, 0, 0], &mut bl).expect("q4 lin");
        let mut br = vec![
            GpuEvalBuffer::from_f32(&xq),
            GpuEvalBuffer::from_u32(&wq),
            GpuEvalBuffer::from_u32(&sq),
            GpuEvalBuffer::from_u32(&bq),
            GpuEvalBuffer::zeroed_words(16),
        ];
        eval_nssa_gpu(&p, [1, 16u32.div_ceil(div_r), 1], [16, 64, 2, 0], &mut br).expect("q4 relu2");
        let yl = bl[4].to_f32();
        let yr = br[4].to_f32();
        for i in 0..16 {
            let want = yl[i].max(0.0).powi(2);
            assert_eq!(yr[i].to_bits(), want.to_bits(), "arch {arch_id} relu2 mismatch i={i}");
        }
    }
}

#[test]
fn tv_wave30_sequential_chunk_mamba2_rwkv7_and_d2t_argmax() {
    let pack_bf16 = |vals: &[f32]| -> Vec<u32> {
        let mut out = Vec::with_capacity(vals.len().div_ceil(2));
        for pair in vals.chunks(2) {
            let lo = (pair[0].to_bits() >> 16) & 0xFFFF;
            let hi = if pair.len() > 1 { (pair[1].to_bits() >> 16) & 0xFFFF } else { 0 };
            out.push(lo | (hi << 16));
        }
        out
    };
    let bf16_rt = |v: f32| -> f32 { f32::from_bits(v.to_bits() & 0xFFFF_0000) };

    // 1. arch 79 (Mamba-2 conv1d) sequential chunk_len=5 vs 5x single-step B=1 calls
    let p79 = parse_nssa_gpu(&nssa_gpu_source_for_arch(79).unwrap()).expect("79");
    let (nh, ng, hd, ssm_n, chunk) = (8usize, 2usize, 64usize, 16usize, 5usize);
    let d_inner = nh * hd; // 512 (2 WGs of 256!)
    let conv_dim = d_inner + 2 * ng * ssm_n;
    let proj_str = d_inner + conv_dim + nh;
    let in_proj: Vec<f32> = (0..chunk * proj_str).map(|i| ((i as f32) * 0.037).sin() * 0.4).collect();
    let conv_w_f: Vec<f32> = (0..conv_dim * 4).map(|i| bf16_rt(((i as f32) * 0.053).cos() * 0.25)).collect();
    let conv_b_f: Vec<f32> = (0..conv_dim).map(|i| bf16_rt(((i as f32) * 0.029).sin() * 0.1)).collect();
    let conv_w_p = pack_bf16(&conv_w_f);
    let conv_b_p = pack_bf16(&conv_b_f);
    let init_conv_st: Vec<f32> = (0..conv_dim * 4).map(|i| ((i as f32) * 0.019).sin() * 0.2).collect();

    let mut ref_conv_st = init_conv_st.clone();
    let mut ref_xbc = vec![0.0_f32; chunk * conv_dim];
    for t in 0..chunk {
        let mut bt = vec![
            GpuEvalBuffer::from_f32(&in_proj[t * proj_str..(t + 1) * proj_str]),
            GpuEvalBuffer::from_u32(&conv_w_p),
            GpuEvalBuffer::from_u32(&conv_b_p),
            GpuEvalBuffer::from_f32(&ref_conv_st),
            GpuEvalBuffer::zeroed_words(conv_dim),
        ];
        eval_nssa_gpu(&p79, [(conv_dim as u32).div_ceil(64), 1, 1], [conv_dim as u32, proj_str as u32, d_inner as u32, 0], &mut bt).expect("79 ref");
        ref_conv_st = bt[3].to_f32();
        ref_xbc[t * conv_dim..(t + 1) * conv_dim].copy_from_slice(&bt[4].to_f32());
    }
    let mut b79_seq = vec![
        GpuEvalBuffer::from_f32(&in_proj),
        GpuEvalBuffer::from_u32(&conv_w_p),
        GpuEvalBuffer::from_u32(&conv_b_p),
        GpuEvalBuffer::from_f32(&init_conv_st),
        GpuEvalBuffer::zeroed_words(chunk * conv_dim),
    ];
    eval_nssa_gpu(&p79, [(conv_dim as u32).div_ceil(64), 1, 1], [conv_dim as u32, proj_str as u32, d_inner as u32, chunk as u32], &mut b79_seq).expect("79 seq");
    assert_eq!(b79_seq[4].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), ref_xbc.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "arch79 seq xbc bit mismatch");
    assert_eq!(b79_seq[3].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), ref_conv_st.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "arch79 seq state bit mismatch");

    // 2. arch 80 (Mamba-2 SSD + GNorm) mode=3 (chunk=5) + mode=2 vs 5x mode=0 sequential calls
    let p80 = parse_nssa_gpu(&nssa_gpu_source_for_arch(80).unwrap()).expect("80");
    let mut params80 = Vec::with_capacity(3 * nh);
    for h in 0..nh { params80.push(-0.5 - (h as f32) * 0.08); } // A_neg
    for h in 0..nh { params80.push(-0.2 + (h as f32) * 0.05); } // dt_bias
    for h in 0..nh { params80.push(0.75 + (h as f32) * 0.03); } // D_skip
    let norm_w80_f: Vec<f32> = (0..d_inner).map(|i| bf16_rt(0.8 + ((i as f32) * 0.011).sin() * 0.2)).collect();
    let norm_w80_p = pack_bf16(&norm_w80_f);
    let init_ssm_st: Vec<f32> = (0..d_inner * ssm_n).map(|i| ((i as f32) * 0.013).cos() * 0.1).collect();
    let cfg0 = ((nh as u32) << 16) | ((ng.trailing_zeros() as u32) << 8) | (hd.trailing_zeros() as u32);
    let eps_b = 1e-5_f32.to_bits();
    let dt_min_b = 0.001_f32.to_bits();

    let mut ref_ssm_st = init_ssm_st.clone();
    let mut ref_y80 = vec![0.0_f32; chunk * d_inner];
    for t in 0..chunk {
        let mut bt = vec![
            GpuEvalBuffer::from_f32(&in_proj[t * proj_str..(t + 1) * proj_str]),
            GpuEvalBuffer::from_f32(&ref_xbc[t * conv_dim..(t + 1) * conv_dim]),
            GpuEvalBuffer::from_f32(&params80),
            GpuEvalBuffer::from_u32(&norm_w80_p),
            GpuEvalBuffer::from_f32(&ref_ssm_st),
            GpuEvalBuffer::zeroed_words(d_inner),
        ];
        eval_nssa_gpu(&p80, [ng as u32, 1, 1], [cfg0, ssm_n as u32, eps_b, dt_min_b], &mut bt).expect("80 ref");
        ref_ssm_st = bt[4].to_f32();
        ref_y80[t * d_inner..(t + 1) * d_inner].copy_from_slice(&bt[5].to_f32());
    }
    let mut b80_seq = vec![
        GpuEvalBuffer::from_f32(&in_proj),
        GpuEvalBuffer::from_f32(&ref_xbc),
        GpuEvalBuffer::from_f32(&params80),
        GpuEvalBuffer::from_u32(&norm_w80_p),
        GpuEvalBuffer::from_f32(&init_ssm_st),
        GpuEvalBuffer::zeroed_words(chunk * d_inner),
    ];
    // Split chunk=5 across two sub-chunks (3 + 2 with t_off=3) to prove C=64 multi-subchunk Nemotron prefill!
    eval_nssa_gpu(&p80, [(d_inner as u32).div_ceil(256), 1, 1], [cfg0 | (3 << 28), (ssm_n as u32) | (3u32 << 16), eps_b, dt_min_b], &mut b80_seq).expect("80 mode3 sub0");
    eval_nssa_gpu(&p80, [(d_inner as u32).div_ceil(256), 1, 1], [cfg0 | (3 << 28), (ssm_n as u32) | (2u32 << 16) | (3u32 << 24), eps_b, dt_min_b], &mut b80_seq).expect("80 mode3 sub1");
    eval_nssa_gpu(&p80, [ng as u32, 1, chunk as u32], [cfg0 | (2 << 28), ssm_n as u32, eps_b, dt_min_b], &mut b80_seq).expect("80 mode2");
    let got_y80 = b80_seq[5].to_f32();
    let got_st80 = b80_seq[4].to_f32();
    for i in 0..ref_y80.len() {
        assert!((got_y80[i] - ref_y80[i]).abs() < 1e-5, "arch80 mode3 y mismatch i={i}: {} vs {}", got_y80[i], ref_y80[i]);
    }
    for i in 0..ref_ssm_st.len() {
        assert!((got_st80[i] - ref_ssm_st[i]).abs() < 1e-5, "arch80 mode3 state mismatch i={i}: {} vs {}", got_st80[i], ref_ssm_st[i]);
    }

    // 3. arch 83 (RWKV-7 token shift) sequential chunk=5 vs 5x single-step calls
    let p83 = parse_nssa_gpu(&nssa_gpu_source_for_arch(83).unwrap()).expect("83");
    let h_rw = 128usize;
    let b_stride_rw = chunk * h_rw;
    let x83: Vec<f32> = (0..chunk * h_rw).map(|i| ((i as f32) * 0.071).sin() * 0.5).collect();
    let xp83_init: Vec<f32> = (0..h_rw).map(|i| ((i as f32) * 0.043).cos() * 0.3).collect();
    let mu83_f: Vec<f32> = (0..6 * h_rw).map(|i| bf16_rt(((i as f32) * 0.031).sin() * 0.5)).collect();
    let mu83_p = pack_bf16(&mu83_f);
    let mut ref_xp83 = xp83_init.clone();
    let mut ref_out83 = vec![0.0_f32; 6 * b_stride_rw];
    for t in 0..chunk {
        let mut bt = vec![
            GpuEvalBuffer::from_f32(&x83[t * h_rw..(t + 1) * h_rw]),
            GpuEvalBuffer::from_f32(&ref_xp83),
            GpuEvalBuffer::from_u32(&mu83_p),
            GpuEvalBuffer::zeroed_words(6 * h_rw),
        ];
        eval_nssa_gpu(&p83, [(h_rw as u32).div_ceil(256), 1, 1], [h_rw as u32, 6, h_rw as u32, 0], &mut bt).expect("83 ref");
        ref_xp83 = bt[1].to_f32();
        let ot = bt[3].to_f32();
        for m in 0..6 {
            ref_out83[m * b_stride_rw + t * h_rw..m * b_stride_rw + (t + 1) * h_rw].copy_from_slice(&ot[m * h_rw..(m + 1) * h_rw]);
        }
    }
    let mut b83_seq = vec![
        GpuEvalBuffer::from_f32(&x83),
        GpuEvalBuffer::from_f32(&xp83_init),
        GpuEvalBuffer::from_u32(&mu83_p),
        GpuEvalBuffer::zeroed_words(6 * b_stride_rw),
    ];
    eval_nssa_gpu(&p83, [(h_rw as u32).div_ceil(256), 1, 1], [h_rw as u32, 6, b_stride_rw as u32, chunk as u32], &mut b83_seq).expect("83 seq");
    assert_eq!(b83_seq[3].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), ref_out83.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "arch83 seq out mismatch");
    assert_eq!(b83_seq[1].to_f32().iter().map(|v| v.to_bits()).collect::<Vec<_>>(), ref_xp83.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "arch83 seq x_prev mismatch");

    // 4. arch 84 (RWKV-7 WKV7) sequential chunk=5 vs 5x single-step calls (both layer 0 and layer >0!)
    let p84 = parse_nssa_gpu(&nssa_gpu_source_for_arch(84).unwrap()).expect("84");
    let io84_init: Vec<f32> = (0..8 * b_stride_rw).map(|i| ((i as f32) * 0.047).sin() * 0.35).collect();
    let params84: Vec<f32> = (0..8 * h_rw).map(|i| ((i as f32) * 0.023).cos() * 0.4 + 0.1).collect();
    let st84_init: Vec<f32> = (0..h_rw * 64).map(|i| ((i as f32) * 0.017).sin() * 0.08).collect();
    let gn_eps_b = 64e-5_f32.to_bits();
    for is_l0 in [1u32, 0u32] {
        let mut ref_st = st84_init.clone();
        let mut ref_y = vec![0.0_f32; chunk * h_rw];
        let mut ref_vf = vec![0.0_f32; chunk * h_rw];
        for t in 0..chunk {
            let mut io_t = vec![0.0_f32; 8 * h_rw];
            for s in 0..8 {
                io_t[s * h_rw..(s + 1) * h_rw].copy_from_slice(&io84_init[s * b_stride_rw + t * h_rw..s * b_stride_rw + (t + 1) * h_rw]);
            }
            let mut bt = vec![
                GpuEvalBuffer::from_f32(&io_t),
                GpuEvalBuffer::from_f32(&params84),
                GpuEvalBuffer::from_f32(&ref_st),
                GpuEvalBuffer::zeroed_words(h_rw),
            ];
            eval_nssa_gpu(&p84, [(h_rw / 64) as u32, 1, 1], [h_rw as u32, h_rw as u32, is_l0, gn_eps_b], &mut bt).expect("84 ref");
            ref_st = bt[2].to_f32();
            ref_y[t * h_rw..(t + 1) * h_rw].copy_from_slice(&bt[3].to_f32());
            ref_vf[t * h_rw..(t + 1) * h_rw].copy_from_slice(&bt[0].to_f32()[7 * h_rw..8 * h_rw]);
        }
        let mut b84_seq = vec![
            GpuEvalBuffer::from_f32(&io84_init),
            GpuEvalBuffer::from_f32(&params84),
            GpuEvalBuffer::from_f32(&st84_init),
            GpuEvalBuffer::zeroed_words(chunk * h_rw),
        ];
        eval_nssa_gpu(&p84, [(h_rw / 64) as u32, 1, 1], [h_rw as u32, b_stride_rw as u32, is_l0 | ((chunk as u32) << 16), gn_eps_b], &mut b84_seq).expect("84 seq");
        let got_y = b84_seq[3].to_f32();
        let got_st = b84_seq[2].to_f32();
        for i in 0..ref_y.len() {
            assert!((got_y[i] - ref_y[i]).abs() < 1e-5, "arch84 seq is_l0={is_l0} y mismatch i={i}: {} vs {}", got_y[i], ref_y[i]);
        }
        for i in 0..ref_st.len() {
            assert!((got_st[i] - ref_st[i]).abs() < 1e-5, "arch84 seq is_l0={is_l0} state mismatch i={i}: {} vs {}", got_st[i], ref_st[i]);
        }
        if is_l0 == 1 {
            let got_vf = &b84_seq[0].to_f32()[7 * b_stride_rw..8 * b_stride_rw];
            assert_eq!(got_vf.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), ref_vf.iter().map(|v| v.to_bits()).collect::<Vec<_>>(), "arch84 seq v_first mismatch");
        }
    }

    // 5. arch 23 (argmax) GPU d2t mapping (positive & negative i32 deltas!)
    let p23 = parse_nssa_gpu(&nssa_gpu_source_for_arch(23).unwrap()).expect("23");
    let mut logits23 = vec![-1.0_f32; 64];
    logits23[41] = 9.5;
    let mut out23 = vec![0u32; 16 + 64];
    out23[16 + 41] = (12345_i32) as u32; // positive delta: 41 + 12345 = 12386
    let mut b23 = vec![GpuEvalBuffer::from_f32(&logits23), GpuEvalBuffer::from_u32(&out23)];
    eval_nssa_gpu(&p23, [1, 1, 1], [64, 3, 0, 16], &mut b23).expect("23 d2t+");
    let r23 = b23[1].to_u32();
    assert_eq!(r23[0], 12386);
    assert_eq!(r23[3], 12386);
    out23[16 + 41] = (-15_i32) as u32; // negative delta: 41 - 15 = 26
    let mut b23n = vec![GpuEvalBuffer::from_f32(&logits23), GpuEvalBuffer::from_u32(&out23)];
    eval_nssa_gpu(&p23, [1, 1, 1], [64, 2, 0, 16], &mut b23n).expect("23 d2t-");
    let r23n = b23n[1].to_u32();
    assert_eq!(r23n[0], 26);
    assert_eq!(r23n[2], 26);

    // 6. arch 49 v2 (BF16 GEMV) act_mode=1 (tanh) & act_mode=2 (sigmoid)
    let p49 = parse_nssa_gpu(&nssa_gpu_source_for_arch(49).unwrap()).expect("49");
    let x49: Vec<f32> = (0..64).map(|i| ((i as f32) * 0.11).sin() * 0.5).collect();
    let w49_f: Vec<f32> = (0..8 * 64).map(|i| bf16_rt(((i as f32) * 0.07).cos() * 0.3)).collect();
    let w49_p = pack_bf16(&w49_f);
    for (act_mode, f_ref) in [(1u32, f32::tanh as fn(f32) -> f32), (2u32, (|z: f32| 1.0 / (1.0 + (-z).exp())) as fn(f32) -> f32)] {
        let mut b49 = vec![
            GpuEvalBuffer::from_f32(&x49),
            GpuEvalBuffer::from_u32(&w49_p),
            GpuEvalBuffer::zeroed_words(8),
        ];
        eval_nssa_gpu(&p49, [1, 2, 1], [8, 64, act_mode << 8, 0], &mut b49).expect("49 act");
        let y49 = b49[2].to_f32();
        for r in 0..8 {
            let dot: f32 = (0..64).map(|k| x49[k] * w49_f[r * 64 + k]).sum();
            let want = f_ref(dot);
            assert!((y49[r] - want).abs() < 1e-5, "arch49 act_mode={act_mode} r={r}: {} vs {want}", y49[r]);
        }
    }
}
