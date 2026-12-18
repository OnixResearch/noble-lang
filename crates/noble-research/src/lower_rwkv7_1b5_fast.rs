//! `GPU-HW-32`: Vectorized 128-bit (`ld.global.v4.u32`, 8x BF16 per load) & Batched (`B=16/64`)
//! High-Throughput 1.5B RWKV-7 (`RWKV7-G1j-1.5B-20260831`) on NVIDIA GB10 (reference GPU host) +
//! Real 1.5B RWKV-7 on Apple M4 Metal (reference Apple Silicon host) via custom MSL WKV7 kernel + MLX BF16.
//!
//! Zero `unsafe` in Noble-owned Rust (`#![forbid(unsafe_code)]`).

use serde::Serialize;

fn ptx_f32(v: f32) -> String {
    format!("0f{:08x}", v.to_bits())
}

#[derive(Clone, Debug, Serialize)]
pub struct Rwkv71b5FastArtifact {
    pub model_name: String,
    pub num_layers: usize,
    pub hidden_size: usize,
    pub num_heads: usize,
    pub head_dim: usize,
    pub ffn_size: usize,
    pub vocab_size: usize,
    pub ptx_source: String,
    pub runner_c_source: String,
    pub metal_kernel_source: String,
    pub metal_py_source: String,
    pub ptx_blake3: String,
    pub metal_blake3: String,
    pub kernel_names: Vec<String>,
    pub metal_kernel_names: Vec<String>,
}

/// Emits pure PTX 8.0 (`sm_80`) high-throughput kernels for 1.5B RWKV7-G1j:
/// - `noble_bf16_matvec_scalar`: baseline scalar `ld.global.u16` GEMV for direct A/B comparison
/// - `noble_bf16x8_matvec`: vectorized 128-bit `ld.global.v4.u32` (8x BF16) + `v4.f32` GEMV
/// - `noble_bf16_matvec_batched`: shared-memory tiled `BM=64, BN=16, BK=32` BF16 weight-reuse GEMM
/// - `noble_bf16_gemm_b64`: shared-memory tiled `BM=64, BN=64, BK=32` 64x weight-reuse GEMM
/// - Batched (`B`-stream) embedding, LayerNorm, token-shift mix, fused WKV7+GroupNorm+gate,
///   bias/decay/activations, and argmax.
pub fn emit_rwkv7_1b5_fast_ptx() -> String {
    let f_log2e = ptx_f32(std::f32::consts::LOG2_E);
    let f_neg_log2e = ptx_f32(-std::f32::consts::LOG2_E);
    let f_two_log2e = ptx_f32(2.0 * std::f32::consts::LOG2_E);
    let f_neg_inv_e = ptx_f32(-0.60653067_f32);
    let f_one = ptx_f32(1.0_f32);
    let f_zero = ptx_f32(0.0_f32);
    let f_eps_norm = ptx_f32(1e-12_f32);
    let f_gn_eps = ptx_f32(64.0 * 1e-5_f32);
    let f_inv64 = ptx_f32(1.0_f32 / 64.0_f32);
    let f_clamp_hi = ptx_f32(20.0_f32);
    let f_clamp_lo = ptx_f32(-20.0_f32);
    let f_neg_inf = ptx_f32(-1e30_f32);

    format!(
        r#"// Noble-emitted PTX 8.0 (`sm_80`) High-Throughput Vectorized + Batched RWKV7-G1j-1.5B (BF16)
.version 8.0
.target sm_80
.address_size 64

// 1. Batched BF16 embedding lookup: out[b, col] = bf16(emb[toks[b] * C + col])
// Launch: gridDim.x = (C + 255) / 256, gridDim.y = B, blockDim.x = 256
.visible .entry noble_bf16_embed_lookup_batched(
    .param .u64 p_emb,
    .param .u64 p_toks,
    .param .u64 p_out,
    .param .u32 p_C
) {{
    .reg .pred %p<2>;
    .reg .u16 %w16;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_b, %r_col, %r_tok, %r_C, %r_u32;
    .reg .u64 %rd_emb, %rd_toks, %rd_out, %rd_off, %rd_ptr, %rd_col;
    .reg .f32 %f_val;

    ld.param.u64 %rd_emb, [p_emb];
    ld.param.u64 %rd_toks, [p_toks];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_C, [p_C];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.y;
    mad.lo.u32 %r_col, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_col, %r_C;
    @%p1 bra L_emb_done;

    mul.wide.u32 %rd_off, %r_b, 4;
    add.u64 %rd_ptr, %rd_toks, %rd_off;
    ld.global.u32 %r_tok, [%rd_ptr];

    mul.wide.u32 %rd_off, %r_tok, %r_C;
    cvt.u64.u32 %rd_col, %r_col;
    add.u64 %rd_off, %rd_off, %rd_col;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_ptr, %rd_emb, %rd_off;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_val, %r_u32;

    mul.wide.u32 %rd_off, %r_b, %r_C;
    add.u64 %rd_off, %rd_off, %rd_col;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_val;
L_emb_done:
    ret;
}}

// 2. Batched LayerNorm (gridDim.x = B, blockDim.x = 256, BF16 weight & bias shared across B)
.visible .entry noble_layernorm_f32_batched(
    .param .u64 p_x,
    .param .u64 p_w,
    .param .u64 p_b,
    .param .u64 p_out,
    .param .u32 p_C,
    .param .f32 p_eps
) {{
    .shared .align 8 .f32 smem[256];
    .reg .pred %p<6>;
    .reg .u16 %w16, %b16;
    .reg .u32 %lin_tid, %r_b, %r_i, %r_C, %r_s, %r_u32, %r_partner;
    .reg .u64 %rd_x, %rd_w, %rd_b, %rd_out, %rd_boff, %rd_off, %rd_ptr, %rd_sa, %rd_sp, %rd_sp2;
    .reg .f32 %f_sum, %f_val, %f_mean, %f_var, %f_eps, %f_invstd, %f_C, %f_diff, %f_w, %f_b, %f_other;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_w, [p_w];
    ld.param.u64 %rd_b, [p_b];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_C, [p_C];
    ld.param.f32 %f_eps, [p_eps];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.x;
    mul.wide.u32 %rd_boff, %r_b, %r_C;
    shl.b64 %rd_boff, %rd_boff, 2;
    add.u64 %rd_x, %rd_x, %rd_boff;
    add.u64 %rd_out, %rd_out, %rd_boff;

    mov.u64 %rd_sa, smem;

    // Pass 1: mean
    mov.f32 %f_sum, {f_zero};
    mov.u32 %r_i, %lin_tid;
L_ln_p1:
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_ln_p1_end;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_val, [%rd_ptr];
    add.f32 %f_sum, %f_sum, %f_val;
    add.u32 %r_i, %r_i, 256;
    bra L_ln_p1;
L_ln_p1_end:
    mul.wide.u32 %rd_off, %lin_tid, 4;
    add.u64 %rd_sp, %rd_sa, %rd_off;
    st.shared.f32 [%rd_sp], %f_sum;
    bar.sync 0;

    mov.u32 %r_s, 128;
L_ln_red1:
    setp.eq.u32 %p2, %r_s, 0;
    @%p2 bra L_ln_red1_end;
    setp.lt.u32 %p3, %lin_tid, %r_s;
    @!%p3 bra L_ln_red1_skip;
    add.u32 %r_partner, %lin_tid, %r_s;
    mul.wide.u32 %rd_off, %r_partner, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_off;
    ld.shared.f32 %f_val, [%rd_sp];
    ld.shared.f32 %f_other, [%rd_sp2];
    add.f32 %f_val, %f_val, %f_other;
    st.shared.f32 [%rd_sp], %f_val;
L_ln_red1_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_ln_red1;
L_ln_red1_end:
    ld.shared.f32 %f_sum, [%rd_sa];
    cvt.rn.f32.u32 %f_C, %r_C;
    div.rn.f32 %f_mean, %f_sum, %f_C;
    bar.sync 0;

    // Pass 2: variance
    mov.f32 %f_sum, {f_zero};
    mov.u32 %r_i, %lin_tid;
L_ln_p2:
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_ln_p2_end;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_val, [%rd_ptr];
    sub.f32 %f_diff, %f_val, %f_mean;
    fma.rn.f32 %f_sum, %f_diff, %f_diff, %f_sum;
    add.u32 %r_i, %r_i, 256;
    bra L_ln_p2;
L_ln_p2_end:
    st.shared.f32 [%rd_sp], %f_sum;
    bar.sync 0;

    mov.u32 %r_s, 128;
L_ln_red2:
    setp.eq.u32 %p2, %r_s, 0;
    @%p2 bra L_ln_red2_end;
    setp.lt.u32 %p3, %lin_tid, %r_s;
    @!%p3 bra L_ln_red2_skip;
    add.u32 %r_partner, %lin_tid, %r_s;
    mul.wide.u32 %rd_off, %r_partner, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_off;
    ld.shared.f32 %f_val, [%rd_sp];
    ld.shared.f32 %f_other, [%rd_sp2];
    add.f32 %f_val, %f_val, %f_other;
    st.shared.f32 [%rd_sp], %f_val;
L_ln_red2_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_ln_red2;
L_ln_red2_end:
    ld.shared.f32 %f_var, [%rd_sa];
    div.rn.f32 %f_var, %f_var, %f_C;
    add.f32 %f_var, %f_var, %f_eps;
    sqrt.rn.f32 %f_var, %f_var;
    div.rn.f32 %f_invstd, {f_one}, %f_var;

    // Pass 3: normalize + BF16 affine
    mov.u32 %r_i, %lin_tid;
L_ln_p3:
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_ln_p3_end;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_val, [%rd_ptr];
    sub.f32 %f_diff, %f_val, %f_mean;
    mul.f32 %f_diff, %f_diff, %f_invstd;

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_w, %rd_off;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_w, %r_u32;

    add.u64 %rd_ptr, %rd_b, %rd_off;
    ld.global.u16 %b16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %b16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_b, %r_u32;

    fma.rn.f32 %f_val, %f_diff, %f_w, %f_b;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_val;

    add.u32 %r_i, %r_i, 256;
    bra L_ln_p3;
L_ln_p3_end:
    ret;
}}

// 3. Baseline scalar BF16 GEMV (for direct B=1 speedup A/B comparison)
// Launch: gridDim.x = (rows + 7) / 8, blockDim.x = 256
.visible .entry noble_bf16_matvec_scalar(
    .param .u64 p_W,
    .param .u64 p_x,
    .param .u64 p_y,
    .param .u32 p_rows,
    .param .u32 p_cols
) {{
    .reg .pred %p<3>;
    .reg .u16 %w16;
    .reg .u32 %lin_tid, %r_cta, %r_warp, %r_lane, %r_row, %r_rows, %r_cols, %r_col, %r_u32;
    .reg .u64 %rd_W, %rd_x, %rd_y, %rd_row_off, %rd_wbase, %rd_off, %rd_ptr;
    .reg .f32 %f_acc, %f_w, %f_x, %f_tmp;

    ld.param.u64 %rd_W, [p_W];
    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_y, [p_y];
    ld.param.u32 %r_rows, [p_rows];
    ld.param.u32 %r_cols, [p_cols];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_cta, %ctaid.x;
    shr.u32 %r_warp, %lin_tid, 5;
    and.b32 %r_lane, %lin_tid, 31;
    shl.b32 %r_row, %r_cta, 3;
    add.u32 %r_row, %r_row, %r_warp;

    setp.ge.u32 %p1, %r_row, %r_rows;
    @%p1 bra L_mvs_done;

    mul.wide.u32 %rd_row_off, %r_row, %r_cols;
    shl.b64 %rd_row_off, %rd_row_off, 1;
    add.u64 %rd_wbase, %rd_W, %rd_row_off;

    mov.f32 %f_acc, {f_zero};
    mov.u32 %r_col, %r_lane;
L_mvs_loop:
    setp.ge.u32 %p2, %r_col, %r_cols;
    @%p2 bra L_mvs_red;
    mul.wide.u32 %rd_off, %r_col, 2;
    add.u64 %rd_ptr, %rd_wbase, %rd_off;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_w, %r_u32;

    mul.wide.u32 %rd_off, %r_col, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    fma.rn.f32 %f_acc, %f_w, %f_x, %f_acc;
    add.u32 %r_col, %r_col, 32;
    bra L_mvs_loop;

L_mvs_red:
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 16, 31, 0xffffffff; add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 8,  31, 0xffffffff; add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 4,  31, 0xffffffff; add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 2,  31, 0xffffffff; add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 1,  31, 0xffffffff; add.f32 %f_acc, %f_acc, %f_tmp;
    setp.ne.u32 %p2, %r_lane, 0;
    @%p2 bra L_mvs_done;
    mul.wide.u32 %rd_off, %r_row, 4;
    add.u64 %rd_ptr, %rd_y, %rd_off;
    st.global.f32 [%rd_ptr], %f_acc;
L_mvs_done:
    ret;
}}

// 4. Vectorized 128-bit BF16x8 GEMV: ld.global.cs.v4.u32 (8x BF16) + 2x ld.global.v4.f32
// Single-instruction BF16 unpack (shl.b32 / and.b32) into 4 independent FP32 accumulators.
// Launch: gridDim.x = (rows + 7) / 8, blockDim.x = 256 (8 warps per CTA, 1 warp per row)
.visible .entry noble_bf16x8_matvec(
    .param .u64 p_W,
    .param .u64 p_x,
    .param .u64 p_y,
    .param .u32 p_rows,
    .param .u32 p_cols
) {{
    .reg .pred %p<3>;
    .reg .u32 %lin_tid, %r_cta, %r_warp, %r_lane, %r_row, %r_rows, %r_cols, %r_col;
    .reg .u32 %u0, %u1, %u2, %u3, %r_lo, %r_hi;
    .reg .u64 %rd_W, %rd_x, %rd_y, %rd_row_off, %rd_wptr, %rd_xptr, %rd_off, %rd_ptr;
    .reg .f32 %fa0, %fa1, %fa2, %fa3, %fw0, %fw1, %fx0, %fx1, %fx2, %fx3, %fx4, %fx5, %fx6, %fx7, %f_tmp;

    ld.param.u64 %rd_W, [p_W];
    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_y, [p_y];
    ld.param.u32 %r_rows, [p_rows];
    ld.param.u32 %r_cols, [p_cols];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_cta, %ctaid.x;
    shr.u32 %r_warp, %lin_tid, 5;
    and.b32 %r_lane, %lin_tid, 31;
    shl.b32 %r_row, %r_cta, 3;
    add.u32 %r_row, %r_row, %r_warp;

    setp.ge.u32 %p1, %r_row, %r_rows;
    @%p1 bra L_mv8_done;

    shl.b32 %r_col, %r_lane, 3;
    mul.wide.u32 %rd_row_off, %r_row, %r_cols;
    shl.b64 %rd_row_off, %rd_row_off, 1;
    mul.wide.u32 %rd_off, %r_col, 2;
    add.u64 %rd_wptr, %rd_W, %rd_row_off;
    add.u64 %rd_wptr, %rd_wptr, %rd_off;

    mul.wide.u32 %rd_off, %r_col, 4;
    add.u64 %rd_xptr, %rd_x, %rd_off;

    mov.f32 %fa0, {f_zero}; mov.f32 %fa1, {f_zero};
    mov.f32 %fa2, {f_zero}; mov.f32 %fa3, {f_zero};

L_mv8_loop:
    setp.ge.u32 %p2, %r_col, %r_cols;
    @%p2 bra L_mv8_red;

    ld.global.cs.v4.u32 {{%u0, %u1, %u2, %u3}}, [%rd_wptr];
    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr];
    ld.global.v4.f32 {{%fx4, %fx5, %fx6, %fx7}}, [%rd_xptr + 16];

    shl.b32 %r_lo, %u0, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u0, 0xffff0000; mov.b32 %fw1, %r_hi;
    fma.rn.f32 %fa0, %fw0, %fx0, %fa0; fma.rn.f32 %fa1, %fw1, %fx1, %fa1;
    shl.b32 %r_lo, %u1, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u1, 0xffff0000; mov.b32 %fw1, %r_hi;
    fma.rn.f32 %fa2, %fw0, %fx2, %fa2; fma.rn.f32 %fa3, %fw1, %fx3, %fa3;
    shl.b32 %r_lo, %u2, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u2, 0xffff0000; mov.b32 %fw1, %r_hi;
    fma.rn.f32 %fa0, %fw0, %fx4, %fa0; fma.rn.f32 %fa1, %fw1, %fx5, %fa1;
    shl.b32 %r_lo, %u3, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u3, 0xffff0000; mov.b32 %fw1, %r_hi;
    fma.rn.f32 %fa2, %fw0, %fx6, %fa2; fma.rn.f32 %fa3, %fw1, %fx7, %fa3;

    add.u64 %rd_wptr, %rd_wptr, 512;
    add.u64 %rd_xptr, %rd_xptr, 1024;
    add.u32 %r_col, %r_col, 256;
    bra L_mv8_loop;

L_mv8_red:
    add.f32 %fa0, %fa0, %fa1;
    add.f32 %fa2, %fa2, %fa3;
    add.f32 %fa0, %fa0, %fa2;
    shfl.sync.bfly.b32 %f_tmp, %fa0, 16, 31, 0xffffffff; add.f32 %fa0, %fa0, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %fa0, 8,  31, 0xffffffff; add.f32 %fa0, %fa0, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %fa0, 4,  31, 0xffffffff; add.f32 %fa0, %fa0, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %fa0, 2,  31, 0xffffffff; add.f32 %fa0, %fa0, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %fa0, 1,  31, 0xffffffff; add.f32 %fa0, %fa0, %f_tmp;

    setp.ne.u32 %p2, %r_lane, 0;
    @%p2 bra L_mv8_done;
    mul.wide.u32 %rd_off, %r_row, 4;
    add.u64 %rd_ptr, %rd_y, %rd_off;
    st.global.f32 [%rd_ptr], %fa0;
L_mv8_done:
    ret;
}}

// 5. High-Occupancy Batched BF16 GEMM (BM=16, BN=16, BK=32, 64 threads/CTA, 4 KB smem, 16x weight reuse)
// Launches 128 CTAs on M=2048 (saturating all 48 GB10 SMs) with 4x unrolled outer-product inner loop!
// Launch: gridDim.x = B / 16, gridDim.y = (M + 15) / 16, blockDim.x = 64
.visible .entry noble_bf16_matvec_batched(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .f32 sX[512];  // [BK=32][BN=16] (row stride 64B)
    .shared .align 16 .f32 sW[512];  // [BK=32][BM=16] (row stride 64B)
    .reg .pred %p<5>;
    .reg .u32 %lin_tid, %r_bx_cta, %r_by_cta, %r_b0, %r_m0, %r_M, %r_K, %r_B;
    .reg .u32 %r_bx, %r_kx, %r_wm, %r_wk, %r_tx, %r_ty, %r_k0, %r_k, %r_row, %r_b, %r_tmp;
    .reg .u32 %u0, %u1, %u2, %u3, %r_lo, %r_hi;
    .reg .u64 %rd_W, %rd_X, %rd_Y, %rd_sX, %rd_sW, %rd_sxp1, %rd_sxp2, %rd_swp;
    .reg .u64 %rd_xptr1, %rd_xptr2, %rd_wptr, %rd_sx_cur, %rd_sw_cur, %rd_yptr, %rd_off;
    .reg .f32 %fc0, %fc1, %fc2, %fc3;
    .reg .f32 %fx, %fx0, %fx1, %fx2, %fx3;
    .reg .f32 %fw0, %fw1, %fw2, %fw3, %fw4, %fw5, %fw6, %fw7;

    ld.param.u64 %rd_W, [p_W];
    ld.param.u64 %rd_X, [p_X];
    ld.param.u64 %rd_Y, [p_Y];
    ld.param.u32 %r_M, [p_M];
    ld.param.u32 %r_K, [p_K];
    ld.param.u32 %r_B, [p_B];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_bx_cta, %ctaid.x;
    mov.u32 %r_by_cta, %ctaid.y;
    shl.b32 %r_b0, %r_bx_cta, 4; // ctaid.x * 16
    shl.b32 %r_m0, %r_by_cta, 4; // ctaid.y * 16

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

    // X load: bx = tid >> 3 (0..7), kx = (tid & 7) << 2 (0..28); 2 passes (+0, +8)
    shr.u32 %r_bx, %lin_tid, 3;
    and.b32 %r_kx, %lin_tid, 7;
    shl.b32 %r_kx, %r_kx, 2;

    add.u32 %r_b, %r_b0, %r_bx;
    mul.wide.u32 %rd_off, %r_b, %r_K;
    cvt.u64.u32 %rd_xptr1, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_xptr1;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr1, %rd_X, %rd_off;

    add.u32 %r_tmp, %r_b, 8;
    mul.wide.u32 %rd_off, %r_tmp, %r_K;
    cvt.u64.u32 %rd_xptr2, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_xptr2;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr2, %rd_X, %rd_off;

    // sX store: ((kx << 4) + bx) * 4; Pass B (+8) = +32B
    shl.b32 %r_tmp, %r_kx, 4;
    add.u32 %r_tmp, %r_tmp, %r_bx;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp1, %rd_sX, %rd_off;
    add.u64 %rd_sxp2, %rd_sxp1, 32;

    // W load: wm = tid >> 2 (0..15), wk = (tid & 3) << 3 (0,8,16,24) -> 1 v4.u32 per thread!
    shr.u32 %r_wm, %lin_tid, 2;
    and.b32 %r_wk, %lin_tid, 3;
    shl.b32 %r_wk, %r_wk, 3;
    add.u32 %r_row, %r_m0, %r_wm;
    setp.lt.u32 %p1, %r_row, %r_M;
    mul.wide.u32 %rd_off, %r_row, %r_K;
    cvt.u64.u32 %rd_wptr, %r_wk;
    add.u64 %rd_off, %rd_off, %rd_wptr;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_wptr, %rd_W, %rd_off;

    // sW store: ((wk << 4) + wm) * 4
    shl.b32 %r_tmp, %r_wk, 4;
    add.u32 %r_tmp, %r_tmp, %r_wm;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_swp, %rd_sW, %rd_off;

    and.b32 %r_tx, %lin_tid, 15;
    shr.u32 %r_ty, %lin_tid, 4;

    mov.f32 %fc0, {f_zero}; mov.f32 %fc1, {f_zero}; mov.f32 %fc2, {f_zero}; mov.f32 %fc3, {f_zero};

    mov.u32 %r_k0, 0;
L_b16_kloop:
    setp.ge.u32 %p2, %r_k0, %r_K;
    @%p2 bra L_b16_store;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr1];
    st.shared.f32 [%rd_sxp1],       %fx0;
    st.shared.f32 [%rd_sxp1 + 64],  %fx1;
    st.shared.f32 [%rd_sxp1 + 128], %fx2;
    st.shared.f32 [%rd_sxp1 + 192], %fx3;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr2];
    st.shared.f32 [%rd_sxp2],       %fx0;
    st.shared.f32 [%rd_sxp2 + 64],  %fx1;
    st.shared.f32 [%rd_sxp2 + 128], %fx2;
    st.shared.f32 [%rd_sxp2 + 192], %fx3;

    mov.u32 %u0, 0; mov.u32 %u1, 0; mov.u32 %u2, 0; mov.u32 %u3, 0;
    @%p1 ld.global.cs.v4.u32 {{%u0, %u1, %u2, %u3}}, [%rd_wptr];
    shl.b32 %r_lo, %u0, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u0, 0xffff0000; mov.b32 %fw1, %r_hi;
    shl.b32 %r_lo, %u1, 16; mov.b32 %fw2, %r_lo; and.b32 %r_hi, %u1, 0xffff0000; mov.b32 %fw3, %r_hi;
    shl.b32 %r_lo, %u2, 16; mov.b32 %fw4, %r_lo; and.b32 %r_hi, %u2, 0xffff0000; mov.b32 %fw5, %r_hi;
    shl.b32 %r_lo, %u3, 16; mov.b32 %fw6, %r_lo; and.b32 %r_hi, %u3, 0xffff0000; mov.b32 %fw7, %r_hi;
    st.shared.f32 [%rd_swp],       %fw0;
    st.shared.f32 [%rd_swp + 64],  %fw1;
    st.shared.f32 [%rd_swp + 128], %fw2;
    st.shared.f32 [%rd_swp + 192], %fw3;
    st.shared.f32 [%rd_swp + 256], %fw4;
    st.shared.f32 [%rd_swp + 320], %fw5;
    st.shared.f32 [%rd_swp + 384], %fw6;
    st.shared.f32 [%rd_swp + 448], %fw7;

    bar.sync 0;

    mul.wide.u32 %rd_off, %r_tx, 4;
    add.u64 %rd_sx_cur, %rd_sX, %rd_off;
    mul.wide.u32 %rd_off, %r_ty, 16;
    add.u64 %rd_sw_cur, %rd_sW, %rd_off;

    // 4x unrolled outer-product inner loop (8 iters x 4 k-steps = 32)
    mov.u32 %r_k, 0;
L_b16_inner:
    setp.ge.u32 %p3, %r_k, 8;
    @%p3 bra L_b16_inner_end;

    ld.shared.f32 %fx, [%rd_sx_cur];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur];
    fma.rn.f32 %fc0, %fw0, %fx, %fc0; fma.rn.f32 %fc1, %fw1, %fx, %fc1; fma.rn.f32 %fc2, %fw2, %fx, %fc2; fma.rn.f32 %fc3, %fw3, %fx, %fc3;

    ld.shared.f32 %fx, [%rd_sx_cur + 64];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 64];
    fma.rn.f32 %fc0, %fw0, %fx, %fc0; fma.rn.f32 %fc1, %fw1, %fx, %fc1; fma.rn.f32 %fc2, %fw2, %fx, %fc2; fma.rn.f32 %fc3, %fw3, %fx, %fc3;

    ld.shared.f32 %fx, [%rd_sx_cur + 128];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 128];
    fma.rn.f32 %fc0, %fw0, %fx, %fc0; fma.rn.f32 %fc1, %fw1, %fx, %fc1; fma.rn.f32 %fc2, %fw2, %fx, %fc2; fma.rn.f32 %fc3, %fw3, %fx, %fc3;

    ld.shared.f32 %fx, [%rd_sx_cur + 192];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 192];
    fma.rn.f32 %fc0, %fw0, %fx, %fc0; fma.rn.f32 %fc1, %fw1, %fx, %fc1; fma.rn.f32 %fc2, %fw2, %fx, %fc2; fma.rn.f32 %fc3, %fw3, %fx, %fc3;

    add.u64 %rd_sx_cur, %rd_sx_cur, 256;
    add.u64 %rd_sw_cur, %rd_sw_cur, 256;
    add.u32 %r_k, %r_k, 1;
    bra L_b16_inner;
L_b16_inner_end:

    bar.sync 0;
    add.u64 %rd_xptr1, %rd_xptr1, 128;
    add.u64 %rd_xptr2, %rd_xptr2, 128;
    add.u64 %rd_wptr,  %rd_wptr,  64;
    add.u32 %r_k0, %r_k0, 32;
    bra L_b16_kloop;

L_b16_store:
    shl.b32 %r_tmp, %r_ty, 2;
    add.u32 %r_row, %r_m0, %r_tmp;
    setp.ge.u32 %p4, %r_row, %r_M;
    @%p4 bra L_b16_done;

    add.u32 %r_b, %r_b0, %r_tx;
    mul.wide.u32 %rd_off, %r_b, %r_M;
    cvt.u64.u32 %rd_yptr, %r_row;
    add.u64 %rd_off, %rd_off, %rd_yptr;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_yptr, %rd_Y, %rd_off;
    st.global.v4.f32 [%rd_yptr], {{%fc0, %fc1, %fc2, %fc3}};
L_b16_done:
    ret;
}}

// 6. High-Reuse B=64 BF16 GEMM (BM=64, BN=64, BK=32, 256 threads/CTA, 16 KB smem, 64x weight reuse!)
// Reads W ONCE across 64 concurrent streams; 4x unrolled outer-product inner loop (16 independent FMAs
// per 2 v4.f32 shared loads, zero FMA dependency stalls); full F32 activation precision.
// Launch: gridDim.x = B / 64, gridDim.y = (M + 63) / 64, blockDim.x = 256
.visible .entry noble_bf16_gemm_b64(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .f32 sX[2048];  // [BK=32][BN=64] (row stride 256B)
    .shared .align 16 .f32 sW[2048];  // [BK=32][BM=64] (row stride 256B)
    .reg .pred %p<5>;
    .reg .u32 %lin_tid, %r_bx_cta, %r_by_cta, %r_b0, %r_m0, %r_M, %r_K, %r_B;
    .reg .u32 %r_bx, %r_kx, %r_wm, %r_wk, %r_tx, %r_ty, %r_k0, %r_k, %r_row, %r_b, %r_tmp;
    .reg .u32 %u0, %u1, %u2, %u3, %r_lo, %r_hi;
    .reg .u64 %rd_W, %rd_X, %rd_Y, %rd_sX, %rd_sW, %rd_sxp1, %rd_sxp2, %rd_swp;
    .reg .u64 %rd_xptr1, %rd_xptr2, %rd_wptr, %rd_sx_cur, %rd_sw_cur, %rd_yptr, %rd_off, %rd_M4;
    .reg .f32 %fc<16>;
    .reg .f32 %fx0, %fx1, %fx2, %fx3, %fw0, %fw1, %fw2, %fw3, %fw4, %fw5, %fw6, %fw7;

    ld.param.u64 %rd_W, [p_W];
    ld.param.u64 %rd_X, [p_X];
    ld.param.u64 %rd_Y, [p_Y];
    ld.param.u32 %r_M, [p_M];
    ld.param.u32 %r_K, [p_K];
    ld.param.u32 %r_B, [p_B];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_bx_cta, %ctaid.x;
    mov.u32 %r_by_cta, %ctaid.y;
    shl.b32 %r_b0, %r_bx_cta, 6; // ctaid.x * 64
    shl.b32 %r_m0, %r_by_cta, 6; // ctaid.y * 64

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

    // X load: bx = tid >> 3 (0..31), kx = (tid & 7) << 2 (0..28); 2 passes (+0, +32)
    shr.u32 %r_bx, %lin_tid, 3;
    and.b32 %r_kx, %lin_tid, 7;
    shl.b32 %r_kx, %r_kx, 2;

    add.u32 %r_b, %r_b0, %r_bx;
    mul.wide.u32 %rd_off, %r_b, %r_K;
    cvt.u64.u32 %rd_xptr1, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_xptr1;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr1, %rd_X, %rd_off;

    add.u32 %r_tmp, %r_b, 32;
    mul.wide.u32 %rd_off, %r_tmp, %r_K;
    cvt.u64.u32 %rd_xptr2, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_xptr2;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr2, %rd_X, %rd_off;

    // sX store ptr: ((kx << 6) + bx) * 4; Pass B (+32) = +128B
    shl.b32 %r_tmp, %r_kx, 6;
    add.u32 %r_tmp, %r_tmp, %r_bx;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp1, %rd_sX, %rd_off;
    add.u64 %rd_sxp2, %rd_sxp1, 128;

    // W load: wm = tid >> 2 (0..63), wk = (tid & 3) << 3 (0,8,16,24) -> 1 v4.u32 per thread!
    shr.u32 %r_wm, %lin_tid, 2;
    and.b32 %r_wk, %lin_tid, 3;
    shl.b32 %r_wk, %r_wk, 3;
    add.u32 %r_row, %r_m0, %r_wm;
    setp.lt.u32 %p1, %r_row, %r_M;
    mul.wide.u32 %rd_off, %r_row, %r_K;
    cvt.u64.u32 %rd_wptr, %r_wk;
    add.u64 %rd_off, %rd_off, %rd_wptr;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_wptr, %rd_W, %rd_off;

    // sW store ptr: ((wk << 6) + wm) * 4
    shl.b32 %r_tmp, %r_wk, 6;
    add.u32 %r_tmp, %r_tmp, %r_wm;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_swp, %rd_sW, %rd_off;

    and.b32 %r_tx, %lin_tid, 15;
    shr.u32 %r_ty, %lin_tid, 4;

    mov.f32 %fc0,  {f_zero}; mov.f32 %fc1,  {f_zero}; mov.f32 %fc2,  {f_zero}; mov.f32 %fc3,  {f_zero};
    mov.f32 %fc4,  {f_zero}; mov.f32 %fc5,  {f_zero}; mov.f32 %fc6,  {f_zero}; mov.f32 %fc7,  {f_zero};
    mov.f32 %fc8,  {f_zero}; mov.f32 %fc9,  {f_zero}; mov.f32 %fc10, {f_zero}; mov.f32 %fc11, {f_zero};
    mov.f32 %fc12, {f_zero}; mov.f32 %fc13, {f_zero}; mov.f32 %fc14, {f_zero}; mov.f32 %fc15, {f_zero};

    mov.u32 %r_k0, 0;
L_b64_kloop:
    setp.ge.u32 %p2, %r_k0, %r_K;
    @%p2 bra L_b64_store;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr1];
    st.shared.f32 [%rd_sxp1],       %fx0; st.shared.f32 [%rd_sxp1 + 256], %fx1;
    st.shared.f32 [%rd_sxp1 + 512], %fx2; st.shared.f32 [%rd_sxp1 + 768], %fx3;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr2];
    st.shared.f32 [%rd_sxp2],       %fx0; st.shared.f32 [%rd_sxp2 + 256], %fx1;
    st.shared.f32 [%rd_sxp2 + 512], %fx2; st.shared.f32 [%rd_sxp2 + 768], %fx3;

    mov.u32 %u0, 0; mov.u32 %u1, 0; mov.u32 %u2, 0; mov.u32 %u3, 0;
    @%p1 ld.global.cs.v4.u32 {{%u0, %u1, %u2, %u3}}, [%rd_wptr];
    shl.b32 %r_lo, %u0, 16; mov.b32 %fw0, %r_lo; and.b32 %r_hi, %u0, 0xffff0000; mov.b32 %fw1, %r_hi;
    shl.b32 %r_lo, %u1, 16; mov.b32 %fw2, %r_lo; and.b32 %r_hi, %u1, 0xffff0000; mov.b32 %fw3, %r_hi;
    shl.b32 %r_lo, %u2, 16; mov.b32 %fw4, %r_lo; and.b32 %r_hi, %u2, 0xffff0000; mov.b32 %fw5, %r_hi;
    shl.b32 %r_lo, %u3, 16; mov.b32 %fw6, %r_lo; and.b32 %r_hi, %u3, 0xffff0000; mov.b32 %fw7, %r_hi;
    st.shared.f32 [%rd_swp],        %fw0; st.shared.f32 [%rd_swp + 256],  %fw1;
    st.shared.f32 [%rd_swp + 512],  %fw2; st.shared.f32 [%rd_swp + 768],  %fw3;
    st.shared.f32 [%rd_swp + 1024], %fw4; st.shared.f32 [%rd_swp + 1280], %fw5;
    st.shared.f32 [%rd_swp + 1536], %fw6; st.shared.f32 [%rd_swp + 1792], %fw7;

    bar.sync 0;

    mul.wide.u32 %rd_off, %r_tx, 16;
    add.u64 %rd_sx_cur, %rd_sX, %rd_off;
    mul.wide.u32 %rd_off, %r_ty, 16;
    add.u64 %rd_sw_cur, %rd_sW, %rd_off;

    // 4x unrolled outer-product inner loop (8 iters x 4 k-steps = 32)
    mov.u32 %r_k, 0;
L_b64_inner:
    setp.ge.u32 %p3, %r_k, 8;
    @%p3 bra L_b64_inner_end;

    // k + 0
    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    // k + 1
    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur + 256];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 256];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    // k + 2
    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur + 512];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 512];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    // k + 3
    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur + 768];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 768];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    add.u64 %rd_sx_cur, %rd_sx_cur, 1024;
    add.u64 %rd_sw_cur, %rd_sw_cur, 1024;
    add.u32 %r_k, %r_k, 1;
    bra L_b64_inner;
L_b64_inner_end:

    bar.sync 0;
    add.u64 %rd_xptr1, %rd_xptr1, 128;
    add.u64 %rd_xptr2, %rd_xptr2, 128;
    add.u64 %rd_wptr,  %rd_wptr,  64;
    add.u32 %r_k0, %r_k0, 32;
    bra L_b64_kloop;

L_b64_store:
    shl.b32 %r_tmp, %r_ty, 2;
    add.u32 %r_row, %r_m0, %r_tmp;
    setp.ge.u32 %p4, %r_row, %r_M;
    @%p4 bra L_b64_done;

    shl.b32 %r_tmp, %r_tx, 2;
    add.u32 %r_b, %r_b0, %r_tmp;
    mul.wide.u32 %rd_off, %r_b, %r_M;
    cvt.u64.u32 %rd_yptr, %r_row;
    add.u64 %rd_off, %rd_off, %rd_yptr;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_yptr, %rd_Y, %rd_off;
    mul.wide.u32 %rd_M4, %r_M, 4;

    st.global.v4.f32 [%rd_yptr], {{%fc0,  %fc1,  %fc2,  %fc3}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M4;
    st.global.v4.f32 [%rd_yptr], {{%fc4,  %fc5,  %fc6,  %fc7}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M4;
    st.global.v4.f32 [%rd_yptr], {{%fc8,  %fc9,  %fc10, %fc11}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M4;
    st.global.v4.f32 [%rd_yptr], {{%fc12, %fc13, %fc14, %fc15}};
L_b64_done:
    ret;
}}

// 7. Batched token-shift lerp: out[b, i] = xn[b, i] + (shift[b, i] - xn[b, i]) * bf16(xm[i])
// Launch: gridDim.x = (C + 255) / 256, gridDim.y = B, blockDim.x = 256
.visible .entry noble_token_shift_mix_batched(
    .param .u64 p_xn,
    .param .u64 p_shift,
    .param .u64 p_xm,
    .param .u64 p_out,
    .param .u32 p_C
) {{
    .reg .pred %p1;
    .reg .u16 %w16;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_b, %r_i, %r_C, %r_u32;
    .reg .u64 %rd_xn, %rd_sh, %rd_xm, %rd_out, %rd_off, %rd_boff, %rd_ptr;
    .reg .f32 %f_xn, %f_sh, %f_xm, %f_diff, %f_res;

    ld.param.u64 %rd_xn, [p_xn];
    ld.param.u64 %rd_sh, [p_shift];
    ld.param.u64 %rd_xm, [p_xm];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_C, [p_C];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.y;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_mixb_done;

    mul.wide.u32 %rd_boff, %r_b, %r_C;
    cvt.u64.u32 %rd_off, %r_i;
    add.u64 %rd_off, %rd_boff, %rd_off;
    shl.b64 %rd_off, %rd_off, 2;

    add.u64 %rd_ptr, %rd_xn, %rd_off; ld.global.f32 %f_xn, [%rd_ptr];
    add.u64 %rd_ptr, %rd_sh, %rd_off; ld.global.f32 %f_sh, [%rd_ptr];

    mul.wide.u32 %rd_boff, %r_i, 2;
    add.u64 %rd_ptr, %rd_xm, %rd_boff;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_xm, %r_u32;

    sub.f32 %f_diff, %f_sh, %f_xn;
    fma.rn.f32 %f_res, %f_diff, %f_xm, %f_xn;
    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_res;
L_mixb_done:
    ret;
}}

// 8. Batched Fused RWKV-7 WKV7 Step + GroupNorm + r_k bonus + g gate
// Launch: gridDim.x = 32 (num_heads), gridDim.y = B, blockDim.x = 64 (head_dim)
// State layout per layer: H[B, 32, 64, 64]
.visible .entry noble_wkv7_g1j_step_batched(
    .param .u64 p_r,
    .param .u64 p_k,
    .param .u64 p_v,
    .param .u64 p_w,
    .param .u64 p_a,
    .param .u64 p_g,
    .param .u64 p_kk,
    .param .u64 p_ka,
    .param .u64 p_rk,
    .param .u64 p_gnw,
    .param .u64 p_gnb,
    .param .u64 p_H,
    .param .u64 p_out
) {{
    .shared .align 8 .f32 sbuf[384];
    .reg .pred %p<6>;
    .reg .u16 %u16_v;
    .reg .u32 %r_h, %r_b, %lin_tid, %r_widx, %r_u32, %r_s, %r_p, %r_key;
    .reg .u64 %rd_r, %rd_k, %rd_v, %rd_w, %rd_a, %rd_g;
    .reg .u64 %rd_kk, %rd_ka, %rd_rk, %rd_gnw, %rd_gnb, %rd_H, %rd_out;
    .reg .u64 %rd_off, %rd_off2, %rd_ptr, %rd_sa, %rd_sp, %rd_sp2, %rd_Hcol, %rd_Hcur, %rd_tmp;
    .reg .f32 %f_r, %f_k, %f_v, %f_w, %f_a, %f_g;
    .reg .f32 %f_kkw, %f_kaw, %f_rkw, %f_gnw, %f_gnb;
    .reg .f32 %f_kk_raw, %f_norm, %f_kk, %f_keff, %f_dec, %f_r1, %f_alpha;
    .reg .f32 %f_sa, %f_out, %f_h, %f_tmp, %f_sval, %f_sval2, %f_mean, %f_var, %f_diff, %f_invstd, %f_res;

    ld.param.u64 %rd_r, [p_r];
    ld.param.u64 %rd_k, [p_k];
    ld.param.u64 %rd_v, [p_v];
    ld.param.u64 %rd_w, [p_w];
    ld.param.u64 %rd_a, [p_a];
    ld.param.u64 %rd_g, [p_g];
    ld.param.u64 %rd_kk, [p_kk];
    ld.param.u64 %rd_ka, [p_ka];
    ld.param.u64 %rd_rk, [p_rk];
    ld.param.u64 %rd_gnw, [p_gnw];
    ld.param.u64 %rd_gnb, [p_gnb];
    ld.param.u64 %rd_H, [p_H];
    ld.param.u64 %rd_out, [p_out];

    mov.u32 %r_h, %ctaid.x;
    mov.u32 %r_b, %ctaid.y;
    mov.u32 %lin_tid, %tid.x;

    // Weight index: h * 64 + tid
    shl.b32 %r_widx, %r_h, 6;
    add.u32 %r_widx, %r_widx, %lin_tid;
    mul.wide.u32 %rd_off2, %r_widx, 2;

    // Activation byte offset: (b * 2048 + h * 64 + tid) * 4
    mul.wide.u32 %rd_off, %r_b, 2048;
    cvt.u64.u32 %rd_tmp, %r_widx;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;

    mov.u64 %rd_sa, sbuf;

    add.u64 %rd_ptr, %rd_r, %rd_off;   ld.global.f32 %f_r, [%rd_ptr];
    add.u64 %rd_ptr, %rd_k, %rd_off;   ld.global.f32 %f_k, [%rd_ptr];
    add.u64 %rd_ptr, %rd_v, %rd_off;   ld.global.f32 %f_v, [%rd_ptr];
    add.u64 %rd_ptr, %rd_w, %rd_off;   ld.global.f32 %f_w, [%rd_ptr];
    add.u64 %rd_ptr, %rd_a, %rd_off;   ld.global.f32 %f_a, [%rd_ptr];
    add.u64 %rd_ptr, %rd_g, %rd_off;   ld.global.f32 %f_g, [%rd_ptr];

    add.u64 %rd_ptr, %rd_kk, %rd_off2; ld.global.u16 %u16_v, [%rd_ptr];
    cvt.u32.u16 %r_u32, %u16_v; shl.b32 %r_u32, %r_u32, 16; mov.b32 %f_kkw, %r_u32;

    add.u64 %rd_ptr, %rd_ka, %rd_off2; ld.global.u16 %u16_v, [%rd_ptr];
    cvt.u32.u16 %r_u32, %u16_v; shl.b32 %r_u32, %r_u32, 16; mov.b32 %f_kaw, %r_u32;

    add.u64 %rd_ptr, %rd_rk, %rd_off2; ld.global.u16 %u16_v, [%rd_ptr];
    cvt.u32.u16 %r_u32, %u16_v; shl.b32 %r_u32, %r_u32, 16; mov.b32 %f_rkw, %r_u32;

    add.u64 %rd_ptr, %rd_gnw, %rd_off2; ld.global.u16 %u16_v, [%rd_ptr];
    cvt.u32.u16 %r_u32, %u16_v; shl.b32 %r_u32, %r_u32, 16; mov.b32 %f_gnw, %r_u32;

    add.u64 %rd_ptr, %rd_gnb, %rd_off2; ld.global.u16 %u16_v, [%rd_ptr];
    cvt.u32.u16 %r_u32, %u16_v; shl.b32 %r_u32, %r_u32, 16; mov.b32 %f_gnb, %r_u32;

    // 1. Normalize kk per head
    mul.f32 %f_kk_raw, %f_k, %f_kkw;
    mul.f32 %f_tmp, %f_kk_raw, %f_kk_raw;
    add.u32 %r_u32, %lin_tid, 320;
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp, %rd_sa, %rd_ptr;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, 32;
L_wkb_r1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_r1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_r1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wkb_r1_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wkb_r1;
L_wkb_r1_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_norm, [%rd_sp2];
    sqrt.rn.f32 %f_norm, %f_norm;
    max.f32 %f_norm, %f_norm, {f_eps_norm};
    div.rn.f32 %f_kk, %f_kk_raw, %f_norm;

    sub.f32 %f_tmp, %f_a, {f_one};
    fma.rn.f32 %f_tmp, %f_tmp, %f_kaw, {f_one};
    mul.f32 %f_keff, %f_k, %f_tmp;

    mul.f32 %f_tmp, %f_w, {f_log2e};
    ex2.approx.f32 %f_dec, %f_tmp;
    mul.f32 %f_r1, %f_kk, %f_a;

    mul.wide.u32 %rd_ptr, %lin_tid, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    st.shared.f32 [%rd_sp2], %f_r;
    add.u64 %rd_sp2, %rd_sp2, 256;
    st.shared.f32 [%rd_sp2], %f_keff;
    add.u64 %rd_sp2, %rd_sp2, 256;
    st.shared.f32 [%rd_sp2], %f_kk;
    add.u64 %rd_sp2, %rd_sp2, 256;
    st.shared.f32 [%rd_sp2], %f_dec;
    add.u64 %rd_sp2, %rd_sp2, 256;
    st.shared.f32 [%rd_sp2], %f_r1;
    bar.sync 0;

    // 2. alpha = sum r * k_eff * r_k
    mul.f32 %f_tmp, %f_r, %f_keff;
    mul.f32 %f_tmp, %f_tmp, %f_rkw;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, 32;
L_wkb_r2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_r2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_r2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wkb_r2_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wkb_r2;
L_wkb_r2_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_alpha, [%rd_sp2];
    bar.sync 0;

    // 3. H column address: ((b * 32 + h) * 4096 + lin_tid) * 4
    shl.b32 %r_u32, %r_b, 5;
    add.u32 %r_u32, %r_u32, %r_h;
    mul.wide.u32 %rd_tmp, %r_u32, 4096;
    cvt.u64.u32 %rd_ptr, %lin_tid;
    add.u64 %rd_tmp, %rd_tmp, %rd_ptr;
    shl.b64 %rd_tmp, %rd_tmp, 2;
    add.u64 %rd_Hcol, %rd_H, %rd_tmp;

    // Pass 1: sa = sum (-s_kk[key]) * H[key, val]
    mov.f32 %f_sa, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wkb_p1:
    setp.ge.u32 %p1, %r_key, 64;
    @%p1 bra L_wkb_p1_end;
    ld.global.f32 %f_h, [%rd_Hcur];
    add.u32 %r_u32, %r_key, 128;
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp2];
    neg.f32 %f_sval, %f_sval;
    fma.rn.f32 %f_sa, %f_sval, %f_h, %f_sa;
    add.u64 %rd_Hcur, %rd_Hcur, 256;
    add.u32 %r_key, %r_key, 1;
    bra L_wkb_p1;
L_wkb_p1_end:

    // Pass 2: update H and accumulate out
    mov.f32 %f_out, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wkb_p2:
    setp.ge.u32 %p1, %r_key, 64;
    @%p1 bra L_wkb_p2_end;
    ld.global.f32 %f_h, [%rd_Hcur];
    mul.wide.u32 %rd_ptr, %r_key, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval,  [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, 256;
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, 512;
    ld.shared.f32 %f_dec,   [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, 256;
    ld.shared.f32 %f_r1,    [%rd_sp2];

    mul.f32 %f_h, %f_h, %f_dec;
    fma.rn.f32 %f_h, %f_r1, %f_sa, %f_h;
    fma.rn.f32 %f_h, %f_sval2, %f_v, %f_h;
    st.global.f32 [%rd_Hcur], %f_h;
    fma.rn.f32 %f_out, %f_h, %f_sval, %f_out;

    add.u64 %rd_Hcur, %rd_Hcur, 256;
    add.u32 %r_key, %r_key, 1;
    bra L_wkb_p2;
L_wkb_p2_end:

    // GroupNorm + alpha*v + g gate
    st.shared.f32 [%rd_sp], %f_out;
    bar.sync 0;
    mov.u32 %r_s, 32;
L_wkb_gn1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_gn1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_gn1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wkb_gn1_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wkb_gn1;
L_wkb_gn1_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_mean, [%rd_sp2];
    mul.f32 %f_mean, %f_mean, {f_inv64};
    bar.sync 0;

    sub.f32 %f_diff, %f_out, %f_mean;
    mul.f32 %f_tmp, %f_diff, %f_diff;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;
    mov.u32 %r_s, 32;
L_wkb_gn2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_gn2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_gn2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wkb_gn2_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wkb_gn2;
L_wkb_gn2_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_var, [%rd_sp2];
    mul.f32 %f_var, %f_var, {f_inv64};
    add.f32 %f_var, %f_var, {f_gn_eps};
    sqrt.rn.f32 %f_var, %f_var;
    div.rn.f32 %f_invstd, {f_one}, %f_var;

    mul.f32 %f_res, %f_diff, %f_invstd;
    fma.rn.f32 %f_res, %f_res, %f_gnw, %f_gnb;
    fma.rn.f32 %f_res, %f_alpha, %f_v, %f_res;
    mul.f32 %f_res, %f_res, %f_g;

    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_res;
    ret;
}}

// 9. Batched w_decay = -0.60653067 * sigmoid(x[b, i] + bf16(bias[i]))
// Launch: gridDim.x = (C + 255) / 256, gridDim.y = B, blockDim.x = 256
.visible .entry noble_w_decay_from_raw_batched(
    .param .u64 p_x,
    .param .u64 p_bias,
    .param .u32 p_C
) {{
    .reg .pred %p1;
    .reg .u16 %b16;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_b, %r_i, %r_C, %r_u32;
    .reg .u64 %rd_x, %rd_b, %rd_off, %rd_boff, %rd_ptr;
    .reg .f32 %f_x, %f_b, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_b, [p_bias];
    ld.param.u32 %r_C, [p_C];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.y;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_wdb_done;

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_b, %rd_off;
    ld.global.u16 %b16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %b16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_b, %r_u32;

    mul.wide.u32 %rd_boff, %r_b, %r_C;
    cvt.u64.u32 %rd_off, %r_i;
    add.u64 %rd_off, %rd_boff, %rd_off;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    add.f32 %f_x, %f_x, %f_b;
    mul.f32 %f_e, %f_x, {f_neg_log2e};
    ex2.approx.f32 %f_e, %f_e;
    add.f32 %f_e, %f_e, {f_one};
    div.rn.f32 %f_res, {f_neg_inv_e}, %f_e;
    st.global.f32 [%rd_ptr], %f_res;
L_wdb_done:
    ret;
}}

// 10. Batched x[b, i] = sigmoid(x[b, i] + bf16(bias[i]))
// Launch: gridDim.x = (C + 255) / 256, gridDim.y = B, blockDim.x = 256
.visible .entry noble_add_bias_sigmoid_batched(
    .param .u64 p_x,
    .param .u64 p_bias,
    .param .u32 p_C
) {{
    .reg .pred %p1;
    .reg .u16 %b16;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_b, %r_i, %r_C, %r_u32;
    .reg .u64 %rd_x, %rd_b, %rd_off, %rd_boff, %rd_ptr;
    .reg .f32 %f_x, %f_b, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_b, [p_bias];
    ld.param.u32 %r_C, [p_C];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.y;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_absb_done;

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_b, %rd_off;
    ld.global.u16 %b16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %b16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_b, %r_u32;

    mul.wide.u32 %rd_boff, %r_b, %r_C;
    cvt.u64.u32 %rd_off, %r_i;
    add.u64 %rd_off, %rd_boff, %rd_off;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    add.f32 %f_x, %f_x, %f_b;
    mul.f32 %f_e, %f_x, {f_neg_log2e};
    ex2.approx.f32 %f_e, %f_e;
    add.f32 %f_e, %f_e, {f_one};
    div.rn.f32 %f_res, {f_one}, %f_e;
    st.global.f32 [%rd_ptr], %f_res;
L_absb_done:
    ret;
}}

// 11. Flat elementwise tanh in-place (works for any B via n = B * dim)
.visible .entry noble_tanh_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_e, %f_num, %f_den, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_tanh_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    min.f32 %f_x, %f_x, {f_clamp_hi};
    max.f32 %f_x, %f_x, {f_clamp_lo};
    mul.f32 %f_e, %f_x, {f_two_log2e};
    ex2.approx.f32 %f_e, %f_e;
    sub.f32 %f_num, %f_e, {f_one};
    add.f32 %f_den, %f_e, {f_one};
    div.rn.f32 %f_res, %f_num, %f_den;
    st.global.f32 [%rd_ptr], %f_res;
L_tanh_done:
    ret;
}}

// 12. Flat elementwise sigmoid in-place (n = B * dim)
.visible .entry noble_sigmoid_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_sig_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    mul.f32 %f_e, %f_x, {f_neg_log2e};
    ex2.approx.f32 %f_e, %f_e;
    add.f32 %f_e, %f_e, {f_one};
    div.rn.f32 %f_res, {f_one}, %f_e;
    st.global.f32 [%rd_ptr], %f_res;
L_sig_done:
    ret;
}}

// 13. Flat lerp v_first (n = B * C)
.visible .entry noble_lerp_v_first(
    .param .u64 p_v,
    .param .u64 p_vf,
    .param .u64 p_vg,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_v, %rd_vf, %rd_vg, %rd_off, %rd_ptr;
    .reg .f32 %f_v, %f_vf, %f_vg, %f_d, %f_res;

    ld.param.u64 %rd_v, [p_v];
    ld.param.u64 %rd_vf, [p_vf];
    ld.param.u64 %rd_vg, [p_vg];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_lv_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_v, %rd_off;  ld.global.f32 %f_v, [%rd_ptr];
    add.u64 %rd_ptr, %rd_vf, %rd_off; ld.global.f32 %f_vf, [%rd_ptr];
    add.u64 %rd_ptr, %rd_vg, %rd_off; ld.global.f32 %f_vg, [%rd_ptr];
    sub.f32 %f_d, %f_vf, %f_v;
    fma.rn.f32 %f_res, %f_d, %f_vg, %f_v;
    add.u64 %rd_ptr, %rd_v, %rd_off;  st.global.f32 [%rd_ptr], %f_res;
L_lv_done:
    ret;
}}

// 14. Flat squared-ReLU (n = B * F)
.visible .entry noble_sqrelu_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_sq_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    max.f32 %f_x, %f_x, {f_zero};
    mul.f32 %f_x, %f_x, %f_x;
    st.global.f32 [%rd_ptr], %f_x;
L_sq_done:
    ret;
}}

// 15. Flat residual add in-place (n = B * C)
.visible .entry noble_add_inplace_f32(
    .param .u64 p_dst,
    .param .u64 p_src,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_dst, %rd_src, %rd_off, %rd_ptr;
    .reg .f32 %f_a, %f_b;

    ld.param.u64 %rd_dst, [p_dst];
    ld.param.u64 %rd_src, [p_src];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_add_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_dst, %rd_off; ld.global.f32 %f_a, [%rd_ptr];
    add.u64 %rd_ptr, %rd_src, %rd_off; ld.global.f32 %f_b, [%rd_ptr];
    add.f32 %f_a, %f_a, %f_b;
    add.u64 %rd_ptr, %rd_dst, %rd_off; st.global.f32 [%rd_ptr], %f_a;
L_add_done:
    ret;
}}

// 16. Flat vector copy (n = B * C)
.visible .entry noble_copy_f32(
    .param .u64 p_dst,
    .param .u64 p_src,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_i, %r_n;
    .reg .u64 %rd_dst, %rd_src, %rd_off, %rd_ptr;
    .reg .f32 %f_a;

    ld.param.u64 %rd_dst, [p_dst];
    ld.param.u64 %rd_src, [p_src];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_cp_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_src, %rd_off; ld.global.f32 %f_a, [%rd_ptr];
    add.u64 %rd_ptr, %rd_dst, %rd_off; st.global.f32 [%rd_ptr], %f_a;
L_cp_done:
    ret;
}}

// 17. Batched GPU Argmax over 65,536 vocab logits (gridDim.x = B, blockDim.x = 256)
.visible .entry noble_argmax_f32_batched(
    .param .u64 p_logits,
    .param .u32 p_V,
    .param .u64 p_out_idx,
    .param .u64 p_out_val
) {{
    .shared .align 8 .f32 sval[256];
    .shared .align 8 .u32 sidx[256];
    .reg .pred %p<5>;
    .reg .u32 %lin_tid, %r_b, %r_i, %r_V, %r_best, %r_s, %r_part, %r_oidx;
    .reg .u64 %rd_l, %rd_oi, %rd_ov, %rd_boff, %rd_off, %rd_ptr, %rd_sv, %rd_si, %rd_spv, %rd_spi, %rd_spv2, %rd_spi2;
    .reg .f32 %f_best, %f_v, %f_other;

    ld.param.u64 %rd_l, [p_logits];
    ld.param.u32 %r_V, [p_V];
    ld.param.u64 %rd_oi, [p_out_idx];
    ld.param.u64 %rd_ov, [p_out_val];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.x;
    mul.wide.u32 %rd_boff, %r_b, %r_V;
    shl.b64 %rd_boff, %rd_boff, 2;
    add.u64 %rd_l, %rd_l, %rd_boff;

    mov.f32 %f_best, {f_neg_inf};
    mov.u32 %r_best, 0;
    mov.u32 %r_i, %lin_tid;
L_amb_loop:
    setp.ge.u32 %p1, %r_i, %r_V;
    @%p1 bra L_amb_red;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_l, %rd_off;
    ld.global.f32 %f_v, [%rd_ptr];
    setp.gt.f32 %p2, %f_v, %f_best;
    @!%p2 bra L_amb_next;
    mov.f32 %f_best, %f_v;
    mov.u32 %r_best, %r_i;
L_amb_next:
    add.u32 %r_i, %r_i, 256;
    bra L_amb_loop;

L_amb_red:
    mov.u64 %rd_sv, sval;
    mov.u64 %rd_si, sidx;
    mul.wide.u32 %rd_off, %lin_tid, 4;
    add.u64 %rd_spv, %rd_sv, %rd_off;
    add.u64 %rd_spi, %rd_si, %rd_off;
    st.shared.f32 [%rd_spv], %f_best;
    st.shared.u32 [%rd_spi], %r_best;
    bar.sync 0;

    mov.u32 %r_s, 128;
L_amb_tree:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_amb_out;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_amb_tskip;
    add.u32 %r_part, %lin_tid, %r_s;
    mul.wide.u32 %rd_off, %r_part, 4;
    add.u64 %rd_spv2, %rd_sv, %rd_off;
    add.u64 %rd_spi2, %rd_si, %rd_off;
    ld.shared.f32 %f_v, [%rd_spv];
    ld.shared.f32 %f_other, [%rd_spv2];
    setp.gt.f32 %p3, %f_other, %f_v;
    @!%p3 bra L_amb_tskip;
    ld.shared.u32 %r_oidx, [%rd_spi2];
    st.shared.f32 [%rd_spv], %f_other;
    st.shared.u32 [%rd_spi], %r_oidx;
L_amb_tskip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_amb_tree;

L_amb_out:
    setp.ne.u32 %p4, %lin_tid, 0;
    @%p4 bra L_amb_done;
    ld.shared.f32 %f_best, [%rd_sv];
    ld.shared.u32 %r_best, [%rd_si];
    mul.wide.u32 %rd_off, %r_b, 4;
    add.u64 %rd_ptr, %rd_oi, %rd_off; st.global.u32 [%rd_ptr], %r_best;
    add.u64 %rd_ptr, %rd_ov, %rd_off; st.global.f32 [%rd_ptr], %f_best;
L_amb_done:
    ret;
}}
"#,
        f_zero = f_zero,
        f_one = f_one,
        f_log2e = f_log2e,
        f_neg_log2e = f_neg_log2e,
        f_two_log2e = f_two_log2e,
        f_neg_inv_e = f_neg_inv_e,
        f_eps_norm = f_eps_norm,
        f_gn_eps = f_gn_eps,
        f_inv64 = f_inv64,
        f_clamp_hi = f_clamp_hi,
        f_clamp_lo = f_clamp_lo,
        f_neg_inf = f_neg_inf,
    )
}

/// Emits the standalone C CUDA Driver API runner for `GPU-HW-32` that loads the 3.05 GB BF16
/// `model.safetensors` ONCE onto NVIDIA GB10 and executes:
/// - `B = 1` scalar baseline vs `B = 1` vectorized 128-bit `v4.u32` (Prompt 1 + Prompt 2 + CPU FP32 step-0 check)
/// - `B = 16` batched concurrent streams (`noble_bf16_matvec_batched`, verifying stream 0 & stream 1 match `B = 1` token-for-token)
/// - `B = 64` batched concurrent streams (`noble_bf16_gemm_b64`, verifying stream 0 & stream 1 match `B = 1` token-for-token)
pub fn emit_rwkv7_1b5_fast_runner_c() -> String {
    r#"// Standalone Noble-emitted CUDA Driver API runner for GPU-HW-32:
// Vectorized 128-bit B=1 + Batched B=16 & B=64 1.5B RWKV7-G1j-1.5B-20260831 (BF16) on NVIDIA GB10
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <fcntl.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef int CUresult;
typedef int CUdevice;
typedef void* CUcontext;
typedef void* CUmodule;
typedef void* CUfunction;
typedef uint64_t CUdeviceptr;

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDeviceGet)(CUdevice*, int);
typedef CUresult (*fn_cuDeviceGetName)(char*, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate)(CUcontext*, unsigned int, CUdevice);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule*, const void*, unsigned int, int*, void**);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction*, CUmodule, const char*);
typedef CUresult (*fn_cuMemAlloc)(CUdeviceptr*, size_t);
typedef CUresult (*fn_cuMemFree)(CUdeviceptr);
typedef CUresult (*fn_cuMemsetD8)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD)(CUdeviceptr, const void*, size_t);
typedef CUresult (*fn_cuMemcpyDtoH)(void*, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**);
typedef CUresult (*fn_cuCtxSynchronize)(void);

#define CHECK_CU(call) do { \
    CUresult _r = (call); \
    if (_r != 0) { fprintf(stderr, "CUDA error %d at %s:%d\n", _r, __FILE__, __LINE__); exit(2); } \
} while (0)

#define NUM_LAYERS 24
#define C_DIM 2048
#define N_HEADS 32
#define HEAD_DIM 64
#define FFN_DIM 8192
#define VOCAB_SIZE 65536
#define W_LORA_DIM 96
#define A_LORA_DIM 96
#define V_LORA_DIM 64
#define G_LORA_DIM 256
#define MAX_B 64

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static inline float bf16_to_f32(uint16_t u) {
    uint32_t bits = ((uint32_t)u) << 16;
    float f;
    memcpy(&f, &bits, 4);
    return f;
}

typedef struct {
    const uint8_t* data_base;
    const char* hdr;
    size_t hdr_len;
    CUdeviceptr d_weights;
    size_t weights_bytes;
} SafeTensors;

static int find_tensor_offsets(const SafeTensors* st, const char* name, size_t* start_out, size_t* end_out) {
    char pat[256];
    snprintf(pat, sizeof(pat), "\"%s\":", name);
    const char* p = strstr(st->hdr, pat);
    if (!p) return 0;
    const char* doff = strstr(p, "\"data_offsets\":[");
    if (!doff) return 0;
    doff += strlen("\"data_offsets\":[");
    char* end1 = NULL;
    unsigned long long s0 = strtoull(doff, &end1, 10);
    if (!end1 || *end1 != ',') return 0;
    unsigned long long s1 = strtoull(end1 + 1, NULL, 10);
    *start_out = (size_t)s0;
    *end_out = (size_t)s1;
    return 1;
}

static CUdeviceptr dev_tensor(const SafeTensors* st, const char* name, size_t expected_elems) {
    size_t s0 = 0, s1 = 0;
    if (!find_tensor_offsets(st, name, &s0, &s1)) {
        fprintf(stderr, "missing tensor: %s\n", name);
        exit(3);
    }
    if (s1 - s0 != expected_elems * 2) {
        fprintf(stderr, "shape mismatch for %s: got %zu bytes, expected %zu\n", name, s1 - s0, expected_elems * 2);
        exit(3);
    }
    return st->d_weights + (CUdeviceptr)s0;
}

static const uint16_t* host_tensor(const SafeTensors* st, const char* name) {
    size_t s0 = 0, s1 = 0;
    if (!find_tensor_offsets(st, name, &s0, &s1)) {
        fprintf(stderr, "missing host tensor: %s\n", name);
        exit(3);
    }
    return (const uint16_t*)(st->data_base + s0);
}

typedef struct {
    CUdeviceptr attn_norm_w, attn_norm_b;
    CUdeviceptr x_r, x_w, x_k, x_v, x_a, x_g;
    CUdeviceptr r_proj, k_proj, v_proj, o_proj;
    CUdeviceptr w_l0, w_l2, w_b2;
    CUdeviceptr a_l0, a_l2, a_b2;
    CUdeviceptr g_l0, g_l2;
    CUdeviceptr v_l0, v_l2, v_b2;
    CUdeviceptr k_k, k_a, r_k;
    CUdeviceptr gn_w, gn_b;
    CUdeviceptr ffn_norm_w, ffn_norm_b, ffn_xk, ffn_key, ffn_val;
} LayerPtrs;

typedef struct {
    fn_cuMemsetD8 cuMemsetD8;
    fn_cuMemcpyHtoD cuMemcpyHtoD;
    fn_cuMemcpyDtoH cuMemcpyDtoH;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuCtxSynchronize cuCtxSynchronize;

    CUfunction k_emb, k_ln, k_mv_scalar, k_mv_vec8, k_mv_b16, k_mv_b64;
    CUfunction k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp, k_argmax;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs layers[NUM_LAYERS];

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_tok_hist, d_val_hist;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;
} GpuEngine;

static void cpu_layernorm(const float* x, const uint16_t* w, const uint16_t* b, float* out, int C, float eps) {
    double sum = 0.0;
    for (int i = 0; i < C; ++i) sum += x[i];
    double mean = sum / (double)C;
    double var = 0.0;
    for (int i = 0; i < C; ++i) { double d = x[i] - mean; var += d * d; }
    double inv = 1.0 / sqrt(var / (double)C + (double)eps);
    for (int i = 0; i < C; ++i) {
        out[i] = (float)(((double)x[i] - mean) * inv * (double)bf16_to_f32(w[i]) + (double)bf16_to_f32(b[i]));
    }
}

static void cpu_matvec(const uint16_t* W, const float* x, float* y, int rows, int cols) {
    for (int r = 0; r < rows; ++r) {
        const uint16_t* row = W + (size_t)r * (size_t)cols;
        float acc = 0.0f;
        for (int c = 0; c < cols; ++c) acc += bf16_to_f32(row[c]) * x[c];
        y[r] = acc;
    }
}

static void cpu_mix(const float* xn, const float* sh, const uint16_t* xm, float* out, int C) {
    for (int i = 0; i < C; ++i) out[i] = xn[i] + (sh[i] - xn[i]) * bf16_to_f32(xm[i]);
}

static void run_cpu_step0(const SafeTensors* st, uint32_t token, float* logits_out) {
    float x[C_DIM], xn[C_DIM], xm_buf[C_DIM], v_first[C_DIM];
    float r[C_DIM], k[C_DIM], v[C_DIM], w[C_DIM], a[C_DIM], g[C_DIM], o[C_DIM];
    float tmp256[256], ffn_u[FFN_DIM], out_vec[C_DIM], zero_shift[C_DIM];
    memset(zero_shift, 0, sizeof(zero_shift));

    const uint16_t* emb = host_tensor(st, "model.embeddings.weight");
    for (int i = 0; i < C_DIM; ++i) x[i] = bf16_to_f32(emb[(size_t)token * C_DIM + i]);
    cpu_layernorm(x, host_tensor(st, "model.layers.0.pre_norm.weight"), host_tensor(st, "model.layers.0.pre_norm.bias"), x, C_DIM, 1e-5f);

    for (int L = 0; L < NUM_LAYERS; ++L) {
        char n[128];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); const uint16_t* anw = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   const uint16_t* anb = host_tensor(st, n);
        cpu_layernorm(x, anw, anb, xn, C_DIM, 1e-5f);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, r, C_DIM, C_DIM);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, k, C_DIM, C_DIM);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, v, C_DIM, C_DIM);
        if (L == 0) {
            memcpy(v_first, v, sizeof(v_first));
        } else {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, V_LORA_DIM, C_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, o, C_DIM, V_LORA_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L); const uint16_t* vb = host_tensor(st, n);
            for (int i = 0; i < C_DIM; ++i) {
                float vg = 1.0f / (1.0f + expf(-(o[i] + bf16_to_f32(vb[i]))));
                v[i] = v[i] + (v_first[i] - v[i]) * vg;
            }
        }

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, W_LORA_DIM, C_DIM);
        for (int i = 0; i < W_LORA_DIM; ++i) tmp256[i] = tanhf(tmp256[i]);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, w, C_DIM, W_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L); const uint16_t* wb = host_tensor(st, n);
        for (int i = 0; i < C_DIM; ++i) w[i] = -0.60653067f / (1.0f + expf(-(w[i] + bf16_to_f32(wb[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, A_LORA_DIM, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, a, C_DIM, A_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L); const uint16_t* ab = host_tensor(st, n);
        for (int i = 0; i < C_DIM; ++i) a[i] = 1.0f / (1.0f + expf(-(a[i] + bf16_to_f32(ab[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, G_LORA_DIM, C_DIM);
        for (int i = 0; i < G_LORA_DIM; ++i) tmp256[i] = 1.0f / (1.0f + expf(-tmp256[i]));
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, g, C_DIM, G_LORA_DIM);

        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); const uint16_t* ka_w = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); const uint16_t* rk_w = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); const uint16_t* gnw = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L); const uint16_t* gnb = host_tensor(st, n);

        for (int h = 0; h < N_HEADS; ++h) {
            int base = h * HEAD_DIM;
            float keff[HEAD_DIM];
            float rk_dot = 0.0f, alpha = 0.0f;
            for (int i = 0; i < HEAD_DIM; ++i) {
                keff[i] = k[base + i] * (1.0f + (a[base + i] - 1.0f) * bf16_to_f32(ka_w[base + i]));
                rk_dot += r[base + i] * keff[i];
                alpha += r[base + i] * keff[i] * bf16_to_f32(rk_w[base + i]);
            }
            float y_h[HEAD_DIM];
            double mean = 0.0;
            for (int i = 0; i < HEAD_DIM; ++i) { y_h[i] = rk_dot * v[base + i]; mean += y_h[i]; }
            mean /= (double)HEAD_DIM;
            double var = 0.0;
            for (int i = 0; i < HEAD_DIM; ++i) { double d = y_h[i] - mean; var += d * d; }
            double inv = 1.0 / sqrt(var / (double)HEAD_DIM + 64.0 * 1e-5);
            for (int i = 0; i < HEAD_DIM; ++i) {
                float gn = (float)(((double)y_h[i] - mean) * inv * (double)bf16_to_f32(gnw[base + i]) + (double)bf16_to_f32(gnb[base + i]));
                o[base + i] = (gn + alpha * v[base + i]) * g[base + i];
            }
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); cpu_matvec(host_tensor(st, n), o, out_vec, C_DIM, C_DIM);
        for (int i = 0; i < C_DIM; ++i) x[i] += out_vec[i];

        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); const uint16_t* fnw = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   const uint16_t* fnb = host_tensor(st, n);
        cpu_layernorm(x, fnw, fnb, xn, C_DIM, 1e-5f);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, ffn_u, FFN_DIM, C_DIM);
        for (int i = 0; i < FFN_DIM; ++i) { float u = ffn_u[i] > 0.0f ? ffn_u[i] : 0.0f; ffn_u[i] = u * u; }
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); cpu_matvec(host_tensor(st, n), ffn_u, out_vec, C_DIM, FFN_DIM);
        for (int i = 0; i < C_DIM; ++i) x[i] += out_vec[i];
    }

    cpu_layernorm(x, host_tensor(st, "model.norm.weight"), host_tensor(st, "model.norm.bias"), xn, C_DIM, 1e-5f);
    cpu_matvec(host_tensor(st, "lm_head.weight"), xn, logits_out, VOCAB_SIZE, C_DIM);
}

// mode: 0 = scalar B=1, 1 = vec128 B=1, 2 = batched B=16, 3 = batched B=64
static void launch_matmul(const GpuEngine* e, int mode, int B, CUdeviceptr W, CUdeviceptr X, CUdeviceptr Y, uint32_t rows, uint32_t cols) {
    if (mode == 0) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_scalar, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 1) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_vec8, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 2) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 15u) / 16u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b16, gx, gy, 1, 64, 1, 1, 0, NULL, a, NULL));
    } else {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
}

static void run_step_gpu(const GpuEngine* e, int mode, int B, CUdeviceptr d_in_toks, int compute_logits, CUdeviceptr d_out_toks, CUdeviceptr d_out_vals) {
    uint32_t uC = C_DIM, uV = VOCAB_SIZE;
    uint32_t nBC = (uint32_t)(B * C_DIM);
    uint32_t nBF = (uint32_t)(B * FFN_DIM);
    uint32_t nBW = (uint32_t)(B * W_LORA_DIM);
    uint32_t nBG = (uint32_t)(B * G_LORA_DIM);
    float eps = 1e-5f;
    unsigned gC = (C_DIM + 255u) / 256u;
    unsigned gBC = (nBC + 255u) / 256u;
    unsigned gBF = (nBF + 255u) / 256u;
    unsigned gBW = (nBW + 255u) / 256u;
    unsigned gBG = (nBG + 255u) / 256u;
    unsigned uBu = (unsigned)B;

    // Embedding lookup
    {
        CUdeviceptr d_emb = e->d_emb, d_x = e->d_x;
        void* a[] = { &d_emb, &d_in_toks, &d_x, &uC };
        CHECK_CU(e->cuLaunchKernel(e->k_emb, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
    // pre_norm
    {
        CUdeviceptr d_x = e->d_x, pw = e->d_pre_w, pb = e->d_pre_b;
        void* a[] = { &d_x, &pw, &pb, &d_x, &uC, &eps };
        CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    }

    size_t shift_layer_bytes = (size_t)B * C_DIM * 4;
    size_t H_layer_bytes = (size_t)B * N_HEADS * HEAD_DIM * HEAD_DIM * 4;

    for (int L = 0; L < NUM_LAYERS; ++L) {
        const LayerPtrs* lp = &e->layers[L];
        CUdeviceptr d_ash = e->d_att_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_fsh = e->d_ffn_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_HL  = e->d_H + (CUdeviceptr)((size_t)L * H_layer_bytes);
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, d_xm = e->d_xm, d_vf = e->d_vf;
        CUdeviceptr d_r = e->d_r, d_k = e->d_k, d_v = e->d_v, d_w = e->d_w;
        CUdeviceptr d_a = e->d_a, d_g = e->d_g, d_o = e->d_o, d_out = e->d_out;
        CUdeviceptr d_lora = e->d_lora, d_ffnu = e->d_ffnu;

        // attn_norm
        {
            CUdeviceptr nw = lp->attn_norm_w, nb = lp->attn_norm_b;
            void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps };
            CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
        // r
        { CUdeviceptr xm = lp->x_r; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->r_proj, d_xm, d_r, C_DIM, C_DIM);
        // k
        { CUdeviceptr xm = lp->x_k; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->k_proj, d_xm, d_k, C_DIM, C_DIM);
        // v
        { CUdeviceptr xm = lp->x_v; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->v_proj, d_xm, d_v, C_DIM, C_DIM);
        if (L == 0) {
            void* a[] = { &d_vf, &d_v, &nBC };
            CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        } else {
            launch_matmul(e, mode, B, lp->v_l0, d_xm, d_lora, V_LORA_DIM, C_DIM);
            launch_matmul(e, mode, B, lp->v_l2, d_lora, d_o, C_DIM, V_LORA_DIM);
            { CUdeviceptr vb = lp->v_b2; void* a[] = { &d_o, &vb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
            { void* a[] = { &d_v, &d_vf, &d_o, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_lv, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        }
        // w
        { CUdeviceptr xm = lp->x_w; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l0, d_xm, d_lora, W_LORA_DIM, C_DIM);
        { void* a[] = { &d_lora, &nBW }; CHECK_CU(e->cuLaunchKernel(e->k_tanh, gBW, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l2, d_lora, d_w, C_DIM, W_LORA_DIM);
        { CUdeviceptr wb = lp->w_b2; void* a[] = { &d_w, &wb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_wd, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        // a
        { CUdeviceptr xm = lp->x_a; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->a_l0, d_xm, d_lora, A_LORA_DIM, C_DIM);
        launch_matmul(e, mode, B, lp->a_l2, d_lora, d_a, C_DIM, A_LORA_DIM);
        { CUdeviceptr ab = lp->a_b2; void* a[] = { &d_a, &ab, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        // g
        { CUdeviceptr xm = lp->x_g; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l0, d_xm, d_lora, G_LORA_DIM, C_DIM);
        { void* a[] = { &d_lora, &nBG }; CHECK_CU(e->cuLaunchKernel(e->k_sig, gBG, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l2, d_lora, d_g, C_DIM, G_LORA_DIM);
        // update att_shift = xn
        { void* a[] = { &d_ash, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        // Fused batched WKV7
        {
            CUdeviceptr kk = lp->k_k, ka = lp->k_a, rk = lp->r_k, gnw = lp->gn_w, gnb = lp->gn_b;
            void* a[] = { &d_r, &d_k, &d_v, &d_w, &d_a, &d_g, &kk, &ka, &rk, &gnw, &gnb, &d_HL, &d_o };
            CHECK_CU(e->cuLaunchKernel(e->k_wkv7, N_HEADS, uBu, 1, HEAD_DIM, 1, 1, 0, NULL, a, NULL));
        }
        // o_proj + residual
        launch_matmul(e, mode, B, lp->o_proj, d_o, d_out, C_DIM, C_DIM);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        // FFN
        {
            CUdeviceptr nw = lp->ffn_norm_w, nb = lp->ffn_norm_b;
            void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps };
            CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
        { CUdeviceptr xm = lp->ffn_xk; void* a[] = { &d_xn, &d_fsh, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &d_fsh, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_key, d_xm, d_ffnu, FFN_DIM, C_DIM);
        { void* a[] = { &d_ffnu, &nBF }; CHECK_CU(e->cuLaunchKernel(e->k_sqrelu, gBF, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_val, d_ffnu, d_out, C_DIM, FFN_DIM);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
    }

    if (compute_logits) {
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, nw = e->d_norm_w, nb = e->d_norm_b, d_l = e->d_logits;
        {
            void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps };
            CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
        launch_matmul(e, mode, B, e->d_lm_head, d_xn, d_l, VOCAB_SIZE, C_DIM);
        {
            void* a[] = { &d_l, &uV, &d_out_toks, &d_out_vals };
            CHECK_CU(e->cuLaunchKernel(e->k_argmax, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
    }
}

static void reset_state(const GpuEngine* e, int B) {
    CHECK_CU(e->cuMemsetD8(e->d_att_shift, 0, (size_t)NUM_LAYERS * B * C_DIM * 4));
    CHECK_CU(e->cuMemsetD8(e->d_ffn_shift, 0, (size_t)NUM_LAYERS * B * C_DIM * 4));
    CHECK_CU(e->cuMemsetD8(e->d_H, 0, (size_t)NUM_LAYERS * B * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
}

typedef struct {
    double decode_ms;
    double decode_tok_s;
    uint32_t gen_ids[64];
    double step0_max_abs_err;
    int step0_top1_match;
    uint32_t step0_gpu_tok;
    uint32_t step0_cpu_tok;
} SingleRunResult;

static SingleRunResult run_b1(
    const GpuEngine* e,
    const SafeTensors* st,
    int mode,
    const uint32_t* prompt,
    int prompt_len,
    int gen_tokens,
    int verify_step0
) {
    SingleRunResult res;
    memset(&res, 0, sizeof(res));
    res.step0_max_abs_err = -1.0;
    res.step0_top1_match = -1;
    reset_state(e, 1);

    int total_steps = prompt_len + gen_tokens - 1;
    // Upload prompt tokens to d_tok_hist[0..prompt_len-1]
    CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, prompt, (size_t)prompt_len * 4));

    // Prefill steps 0 .. prompt_len - 2
    for (int step = 0; step < prompt_len - 1; ++step) {
        int do_ver = (step == 0 && verify_step0);
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
        CUdeviceptr d_out_i = e->d_tok_hist + (CUdeviceptr)((size_t)(total_steps + 2) * 4);
        CUdeviceptr d_out_v = e->d_val_hist + (CUdeviceptr)((size_t)(total_steps + 2) * 4);
        run_step_gpu(e, mode, 1, d_in, do_ver, d_out_i, d_out_v);
        if (do_ver) {
            CHECK_CU(e->cuCtxSynchronize());
            uint32_t gtok = 0;
            CHECK_CU(e->cuMemcpyDtoH(&gtok, d_out_i, 4));
            float* gpu_l = (float*)malloc((size_t)VOCAB_SIZE * 4);
            float* cpu_l = (float*)malloc((size_t)VOCAB_SIZE * 4);
            CHECK_CU(e->cuMemcpyDtoH(gpu_l, e->d_logits, (size_t)VOCAB_SIZE * 4));
            run_cpu_step0(st, prompt[0], cpu_l);
            double max_err = 0.0;
            int nonfinite_count = 0;
            uint32_t best_c = 0;
            float best_cv = -1e30f;
            for (uint32_t i = 0; i < VOCAB_SIZE; ++i) {
                double gv = (double)gpu_l[i];
                double cv = (double)cpu_l[i];
                double err = fabs(gv - cv);
                if (!isfinite(gv) || !isfinite(cv) || !isfinite(err)) {
                    nonfinite_count++;
                } else if (err > max_err) {
                    max_err = err;
                }
                if (cpu_l[i] > best_cv) { best_cv = cpu_l[i]; best_c = i; }
            }
            if (nonfinite_count > 0 || !isfinite(max_err)) {
                printf("{\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\",\"nonfinite_count\":%d}\n", nonfinite_count);
                fflush(stdout);
                free(gpu_l);
                free(cpu_l);
                exit(1);
            }
            res.step0_max_abs_err = max_err;
            res.step0_gpu_tok = gtok;
            res.step0_cpu_tok = best_c;
            res.step0_top1_match = (gtok == best_c) ? 1 : 0;
            free(gpu_l);
            free(cpu_l);
        }
    }

    // Last prompt token + pure decode steps (zero host-device syncs inside the timed decode loop!)
    CHECK_CU(e->cuCtxSynchronize());
    double t0 = now_ms();
    for (int g = 0; g < gen_tokens; ++g) {
        int step = (prompt_len - 1) + g;
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
        CUdeviceptr d_out_i = e->d_tok_hist + (CUdeviceptr)((size_t)(step + 1) * 4);
        CUdeviceptr d_out_v = e->d_val_hist + (CUdeviceptr)((size_t)(step + 1) * 4);
        run_step_gpu(e, mode, 1, d_in, 1, d_out_i, d_out_v);
    }
    CHECK_CU(e->cuCtxSynchronize());
    double t1 = now_ms();
    res.decode_ms = t1 - t0;
    res.decode_tok_s = (res.decode_ms > 0.0) ? ((double)gen_tokens * 1000.0 / res.decode_ms) : 0.0;

    CHECK_CU(e->cuMemcpyDtoH(res.gen_ids, e->d_tok_hist + (CUdeviceptr)((size_t)prompt_len * 4), (size_t)gen_tokens * 4));
    return res;
}

typedef struct {
    int B;
    int decode_steps;
    double decode_ms;
    double aggregate_tok_s;
    double per_stream_tok_s;
    uint32_t stream0_ids[64];
    uint32_t stream1_ids[64];
} BatchedRunResult;

static BatchedRunResult run_batched(
    const GpuEngine* e,
    int mode,
    int B,
    const uint32_t* p0, int p0_len,
    const uint32_t* p1, int p1_len,
    int gen_tokens
) {
    BatchedRunResult res;
    memset(&res, 0, sizeof(res));
    res.B = B;
    reset_state(e, B);

    // Even streams run p0, odd streams run p1 (with exact per-stream prompt lengths, zero padding!)
    int max_p = (p0_len > p1_len) ? p0_len : p1_len;
    int min_p = (p0_len < p1_len) ? p0_len : p1_len;
    uint32_t cur_toks[MAX_B];
    uint32_t next_toks[MAX_B];
    int s0_pos = 0, s1_pos = 0;

    // Prefill + ragged transition up to step = max_p - 1
    for (int step = 0; step < max_p; ++step) {
        for (int b = 0; b < B; ++b) {
            if ((b & 1) == 0) {
                cur_toks[b] = (step < p0_len) ? p0[step] : next_toks[b];
            } else {
                cur_toks[b] = (step < p1_len) ? p1[step] : next_toks[b];
            }
        }
        CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, cur_toks, (size_t)B * 4));
        int need_logits = (step >= min_p - 1);
        CUdeviceptr d_out_i = e->d_tok_hist + (CUdeviceptr)((size_t)B * 4);
        CUdeviceptr d_out_v = e->d_val_hist + (CUdeviceptr)((size_t)B * 4);
        run_step_gpu(e, mode, B, e->d_tok_hist, need_logits, d_out_i, d_out_v);
        if (need_logits) {
            CHECK_CU(e->cuCtxSynchronize());
            CHECK_CU(e->cuMemcpyDtoH(next_toks, d_out_i, (size_t)B * 4));
            if (step >= p0_len - 1 && s0_pos < gen_tokens) res.stream0_ids[s0_pos++] = next_toks[0];
            if (step >= p1_len - 1 && s1_pos < gen_tokens) res.stream1_ids[s1_pos++] = next_toks[1];
        }
    }

    // Now ALL B streams are in pure steady-state autoregressive decode!
    // Run `decode_steps` consecutive GPU-resident steps with ZERO host-device syncs inside the timer!
    int rem0 = gen_tokens - s0_pos;
    int rem1 = gen_tokens - s1_pos;
    int decode_steps = (rem0 > rem1) ? rem0 : rem1;
    if (decode_steps < 20) decode_steps = 20;
    res.decode_steps = decode_steps;

    CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, next_toks, (size_t)B * 4));
    CHECK_CU(e->cuCtxSynchronize());
    double t0 = now_ms();
    for (int g = 0; g < decode_steps; ++g) {
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)g * B * 4);
        CUdeviceptr d_out_i = e->d_tok_hist + (CUdeviceptr)((size_t)(g + 1) * B * 4);
        CUdeviceptr d_out_v = e->d_val_hist + (CUdeviceptr)((size_t)(g + 1) * B * 4);
        run_step_gpu(e, mode, B, d_in, 1, d_out_i, d_out_v);
    }
    CHECK_CU(e->cuCtxSynchronize());
    double t1 = now_ms();
    res.decode_ms = t1 - t0;
    res.aggregate_tok_s = (res.decode_ms > 0.0) ? ((double)(decode_steps * B) * 1000.0 / res.decode_ms) : 0.0;
    res.per_stream_tok_s = res.aggregate_tok_s / (double)B;

    // Copy generated token history back and collect remaining tokens for stream 0 & stream 1
    uint32_t* hist = (uint32_t*)malloc((size_t)(decode_steps + 1) * B * 4);
    CHECK_CU(e->cuMemcpyDtoH(hist, e->d_tok_hist, (size_t)(decode_steps + 1) * B * 4));
    for (int g = 1; g <= decode_steps; ++g) {
        if (s0_pos < gen_tokens) res.stream0_ids[s0_pos++] = hist[g * B + 0];
        if (s1_pos < gen_tokens) res.stream1_ids[s1_pos++] = hist[g * B + 1];
    }
    free(hist);
    return res;
}

static void print_u32_arr(const uint32_t* arr, int n) {
    putchar('[');
    for (int i = 0; i < n; ++i) {
        if (i) putchar(',');
        printf("%u", arr[i]);
    }
    putchar(']');
}

static int parse_csv_u32(const char* s, uint32_t* out, int max_n) {
    int n = 0;
    const char* p = s;
    while (*p && n < max_n) {
        char* end = NULL;
        unsigned long v = strtoul(p, &end, 10);
        if (end == p) break;
        out[n++] = (uint32_t)v;
        if (*end == ',') p = end + 1;
        else break;
    }
    return n;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <ptx_path> <safetensors_path> <gen_tokens> <prompt0_csv> <prompt1_csv>\n", argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* st_path = argv[2];
    int gen_tokens = atoi(argv[3]);
    if (gen_tokens <= 0 || gen_tokens > 48) { fprintf(stderr, "gen_tokens must be in 1..48\n"); return 2; }
    uint32_t p0[64], p1[64];
    int p0_len = parse_csv_u32(argv[4], p0, 64);
    int p1_len = parse_csv_u32(argv[5], p1, 64);
    if (p0_len <= 0 || p1_len <= 0) { fprintf(stderr, "empty prompt\n"); return 2; }

    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END);
    long ptx_sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0';
    fclose(fp);

    double t_load0 = now_ms();
    int fd = open(st_path, O_RDONLY);
    if (fd < 0) { perror("open safetensors"); return 2; }
    struct stat sb;
    if (fstat(fd, &sb) != 0) { perror("fstat"); return 2; }
    const uint8_t* mapped = (const uint8_t*)mmap(NULL, (size_t)sb.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (mapped == MAP_FAILED) { perror("mmap"); return 2; }
    uint64_t hdr_len = 0;
    memcpy(&hdr_len, mapped, 8);
    char* hdr_copy = (char*)malloc((size_t)hdr_len + 1);
    memcpy(hdr_copy, mapped + 8, (size_t)hdr_len);
    hdr_copy[hdr_len] = '\0';

    SafeTensors st;
    st.hdr = hdr_copy;
    st.hdr_len = (size_t)hdr_len;
    st.data_base = mapped + 8 + hdr_len;
    st.weights_bytes = (size_t)sb.st_size - 8 - (size_t)hdr_len;

    void* lib = dlopen("/run/opengl-driver/lib/libcuda.so", RTLD_LAZY);
    if (!lib) lib = dlopen("libcuda.so.1", RTLD_LAZY);
    if (!lib) { fprintf(stderr, "dlopen libcuda failed: %s\n", dlerror()); return 2; }

    fn_cuInit p_cuInit = (fn_cuInit)dlsym(lib, "cuInit");
    fn_cuDeviceGet p_cuDeviceGet = (fn_cuDeviceGet)dlsym(lib, "cuDeviceGet");
    fn_cuDeviceGetName p_cuDeviceGetName = (fn_cuDeviceGetName)dlsym(lib, "cuDeviceGetName");
    fn_cuCtxCreate p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate_v2");
    if (!p_cuCtxCreate) p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate");
    fn_cuModuleLoadDataEx p_cuModuleLoadDataEx = (fn_cuModuleLoadDataEx)dlsym(lib, "cuModuleLoadDataEx");
    fn_cuModuleGetFunction p_cuModuleGetFunction = (fn_cuModuleGetFunction)dlsym(lib, "cuModuleGetFunction");
    fn_cuMemAlloc p_cuMemAlloc = (fn_cuMemAlloc)dlsym(lib, "cuMemAlloc_v2");
    fn_cuMemFree p_cuMemFree = (fn_cuMemFree)dlsym(lib, "cuMemFree_v2");

    GpuEngine eng;
    memset(&eng, 0, sizeof(eng));
    eng.cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    eng.cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    eng.cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    eng.cuLaunchKernel = (fn_cuLaunchKernel)dlsym(lib, "cuLaunchKernel");
    eng.cuCtxSynchronize = (fn_cuCtxSynchronize)dlsym(lib, "cuCtxSynchronize");

    CHECK_CU(p_cuInit(0));
    CUdevice dev = 0;
    CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0};
    CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL;
    CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

    CUmodule mod = NULL;
    char err_log[8192] = {0};
    int opts[2] = { 5, 6 };
    void* opt_vals[2] = { err_log, (void*)(uintptr_t)sizeof(err_log) };
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 2, opts, opt_vals);
    if (mrc != 0) {
        fprintf(stderr, "PTX JIT load failed (%d): %s\n", mrc, err_log);
        return 3;
    }

    CHECK_CU(p_cuModuleGetFunction(&eng.k_emb, mod, "noble_bf16_embed_lookup_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_ln, mod, "noble_layernorm_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_scalar, mod, "noble_bf16_matvec_scalar"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_vec8, mod, "noble_bf16x8_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b16, mod, "noble_bf16_matvec_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b64, mod, "noble_bf16_gemm_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mix, mod, "noble_token_shift_mix_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wkv7, mod, "noble_wkv7_g1j_step_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wd, mod, "noble_w_decay_from_raw_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_absig, mod, "noble_add_bias_sigmoid_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax, mod, "noble_argmax_f32_batched"));

    CHECK_CU(p_cuMemAlloc(&st.d_weights, st.weights_bytes));
    CHECK_CU(eng.cuMemcpyHtoD(st.d_weights, st.data_base, st.weights_bytes));

    eng.d_emb = dev_tensor(&st, "model.embeddings.weight", (size_t)VOCAB_SIZE * C_DIM);
    eng.d_pre_w = dev_tensor(&st, "model.layers.0.pre_norm.weight", C_DIM);
    eng.d_pre_b = dev_tensor(&st, "model.layers.0.pre_norm.bias", C_DIM);
    eng.d_norm_w = dev_tensor(&st, "model.norm.weight", C_DIM);
    eng.d_norm_b = dev_tensor(&st, "model.norm.bias", C_DIM);
    eng.d_lm_head = dev_tensor(&st, "lm_head.weight", (size_t)VOCAB_SIZE * C_DIM);

    for (int L = 0; L < NUM_LAYERS; ++L) {
        char n[128];
        LayerPtrs* lp = &eng.layers[L];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); lp->attn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   lp->attn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); lp->x_r = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); lp->x_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); lp->x_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); lp->x_v = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); lp->x_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); lp->x_g = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); lp->r_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); lp->k_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); lp->v_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); lp->o_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); lp->w_l0 = dev_tensor(&st, n, (size_t)W_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); lp->w_l2 = dev_tensor(&st, n, (size_t)C_DIM * W_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   lp->w_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); lp->a_l0 = dev_tensor(&st, n, (size_t)A_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); lp->a_l2 = dev_tensor(&st, n, (size_t)C_DIM * A_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   lp->a_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); lp->g_l0 = dev_tensor(&st, n, (size_t)G_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); lp->g_l2 = dev_tensor(&st, n, (size_t)C_DIM * G_LORA_DIM);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); lp->v_l0 = dev_tensor(&st, n, (size_t)V_LORA_DIM * C_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); lp->v_l2 = dev_tensor(&st, n, (size_t)C_DIM * V_LORA_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   lp->v_b2 = dev_tensor(&st, n, C_DIM);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); lp->k_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); lp->k_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); lp->r_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); lp->gn_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   lp->gn_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); lp->ffn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   lp->ffn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         lp->ffn_xk = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  lp->ffn_key = dev_tensor(&st, n, (size_t)FFN_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); lp->ffn_val = dev_tensor(&st, n, (size_t)C_DIM * FFN_DIM);
    }

    // Allocate batched buffers sized for MAX_B = 64
    CHECK_CU(p_cuMemAlloc(&eng.d_x,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_xn,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_xm,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_vf,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_r,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_k,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_v,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_w,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_a,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_g,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_o,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_out,  (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_lora, (size_t)MAX_B * 256 * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_ffnu, (size_t)MAX_B * FFN_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_logits, (size_t)MAX_B * VOCAB_SIZE * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_tok_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_val_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_att_shift, (size_t)NUM_LAYERS * MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_ffn_shift, (size_t)NUM_LAYERS * MAX_B * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&eng.d_H, (size_t)NUM_LAYERS * MAX_B * N_HEADS * HEAD_DIM * HEAD_DIM * 4));

    double load_ms = now_ms() - t_load0;

    // 1. Warmup + B=1 Scalar Baseline (Prompt 0)
    (void)run_b1(&eng, &st, 0, p0, p0_len, 4, 0);
    SingleRunResult b1_scalar = run_b1(&eng, &st, 0, p0, p0_len, gen_tokens, 0);

    // 2. B=1 Vectorized 128-bit (Prompt 0 with CPU FP32 step-0 verify + Prompt 1)
    (void)run_b1(&eng, &st, 1, p0, p0_len, 4, 0);
    SingleRunResult b1_vec_p0 = run_b1(&eng, &st, 1, p0, p0_len, gen_tokens, 1);
    SingleRunResult b1_vec_p1 = run_b1(&eng, &st, 1, p1, p1_len, gen_tokens, 0);

    int vec_matches_scalar = 1;
    for (int i = 0; i < gen_tokens; ++i) {
        if (b1_vec_p0.gen_ids[i] != b1_scalar.gen_ids[i]) vec_matches_scalar = 0;
    }

    // 3. B=16 Batched (Stream 0 = Prompt 0, Stream 1 = Prompt 1)
    BatchedRunResult b16 = run_batched(&eng, 2, 16, p0, p0_len, p1, p1_len, gen_tokens);
    int b16_s0_exact = 1, b16_s1_exact = 1;
    for (int i = 0; i < gen_tokens; ++i) {
        if (b16.stream0_ids[i] != b1_vec_p0.gen_ids[i]) b16_s0_exact = 0;
        if (b16.stream1_ids[i] != b1_vec_p1.gen_ids[i]) b16_s1_exact = 0;
    }

    // 4. B=64 Batched (Stream 0 = Prompt 0, Stream 1 = Prompt 1)
    BatchedRunResult b64 = run_batched(&eng, 3, 64, p0, p0_len, p1, p1_len, gen_tokens);
    int b64_s0_exact = 1, b64_s1_exact = 1;
    for (int i = 0; i < gen_tokens; ++i) {
        if (b64.stream0_ids[i] != b1_vec_p0.gen_ids[i]) b64_s0_exact = 0;
        if (b64.stream1_ids[i] != b1_vec_p1.gen_ids[i]) b64_s1_exact = 0;
    }

    double vec128_speedup = (b1_scalar.decode_tok_s > 0.0) ? (b1_vec_p0.decode_tok_s / b1_scalar.decode_tok_s) : 0.0;
    double b16_speedup = (b1_scalar.decode_tok_s > 0.0) ? (b16.aggregate_tok_s / b1_scalar.decode_tok_s) : 0.0;
    double b64_speedup = (b1_scalar.decode_tok_s > 0.0) ? (b64.aggregate_tok_s / b1_scalar.decode_tok_s) : 0.0;

    printf("{\"status\":\"ok\",\"device\":\"%s\",\"weights_bytes\":%zu,\"load_ms\":%.2f,\"gen_tokens\":%d,",
           dev_name, st.weights_bytes, load_ms, gen_tokens);
    printf("\"b1_scalar\":{\"decode_ms\":%.2f,\"decode_tok_s\":%.2f,\"generated_ids\":",
           b1_scalar.decode_ms, b1_scalar.decode_tok_s);
    print_u32_arr(b1_scalar.gen_ids, gen_tokens);
    printf("},\"b1_vec128\":{\"decode_ms\":%.2f,\"decode_tok_s\":%.2f,\"speedup_vs_scalar\":%.3f,\"matches_scalar_exact\":%s,",
           b1_vec_p0.decode_ms, b1_vec_p0.decode_tok_s, vec128_speedup, vec_matches_scalar ? "true" : "false");
    printf("\"step0_verify\":{\"max_abs_err\":%.6e,\"gpu_top1\":%u,\"cpu_top1\":%u,\"top1_match\":%s},",
           b1_vec_p0.step0_max_abs_err, b1_vec_p0.step0_gpu_tok, b1_vec_p0.step0_cpu_tok,
           b1_vec_p0.step0_top1_match == 1 ? "true" : "false");
    printf("\"prompt0_ids\":"); print_u32_arr(b1_vec_p0.gen_ids, gen_tokens);
    printf(",\"prompt1_decode_tok_s\":%.2f,\"prompt1_ids\":", b1_vec_p1.decode_tok_s);
    print_u32_arr(b1_vec_p1.gen_ids, gen_tokens);
    printf("},\"b16_batched\":{\"batch_size\":16,\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"speedup_vs_scalar\":%.2f,\"stream0_exact_match\":%s,\"stream1_exact_match\":%s,\"stream0_ids\":",
           b16.decode_steps, b16.decode_ms, b16.aggregate_tok_s, b16.per_stream_tok_s, b16_speedup,
           b16_s0_exact ? "true" : "false", b16_s1_exact ? "true" : "false");
    print_u32_arr(b16.stream0_ids, gen_tokens);
    printf(",\"stream1_ids\":"); print_u32_arr(b16.stream1_ids, gen_tokens);
    printf("},\"b64_batched\":{\"batch_size\":64,\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"speedup_vs_scalar\":%.2f,\"stream0_exact_match\":%s,\"stream1_exact_match\":%s,\"stream0_ids\":",
           b64.decode_steps, b64.decode_ms, b64.aggregate_tok_s, b64.per_stream_tok_s, b64_speedup,
           b64_s0_exact ? "true" : "false", b64_s1_exact ? "true" : "false");
    print_u32_arr(b64.stream0_ids, gen_tokens);
    printf(",\"stream1_ids\":"); print_u32_arr(b64.stream1_ids, gen_tokens);
    printf("}}\n");

    CHECK_CU(p_cuMemFree(st.d_weights));
    free(ptx_src); free(hdr_copy);
    munmap((void*)mapped, (size_t)sb.st_size);
    close(fd);
    return 0;
}
"#
    .to_string()
}

/// Emits pure Metal Shading Language (MSL) body for Noble's fused RWKV-7 Generalized Delta-Rule
/// WKV7 Step + GroupNorm + `r_k` bonus + `g` gate (`noble_wkv7_g1j_step_metal`) for Apple M4 Metal
/// (`mx.fast.metal_kernel`).
pub fn emit_rwkv7_1b5_metal_kernel() -> String {
    r#"// Noble-emitted Apple Metal Shading Language (MSL) kernel body:
// Fused RWKV7-G1j Generalized Delta-Rule WKV7 Step + GroupNorm + r_k bonus + g gate
// Launch via MLX mx.fast.metal_kernel: grid=(2048, 1, 1), threadgroup=(64, 1, 1)
// Inputs:  r, k, v, w, a, g, k_k, k_a, r_k, gn_w, gn_b ([2048] f32), H_in ([32, 64, 64] f32)
// Outputs: out ([2048] f32), H_out ([32, 64, 64] f32)

uint h = threadgroup_position_in_grid.x;
uint tid = thread_position_in_threadgroup.x;
uint idx = h * 64u + tid;

threadgroup float s_r[64];
threadgroup float s_keff[64];
threadgroup float s_kk[64];
threadgroup float s_dec[64];
threadgroup float s_r1[64];
threadgroup float s_red[64];

float f_r = r[idx];
float f_k = k[idx];
float f_v = v[idx];
float f_w = w[idx];
float f_a = a[idx];
float f_g = g[idx];

// 1. L2-normalize kk = (k * k_k) per head
float kk_raw = f_k * k_k[idx];
s_red[tid] = kk_raw * kk_raw;
threadgroup_barrier(mem_flags::mem_threadgroup);
for (uint s = 32u; s > 0u; s >>= 1u) {
    if (tid < s) {
        s_red[tid] += s_red[tid + s];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}
float norm = max(1e-12f, sqrt(s_red[0]));
float f_kk = kk_raw / norm;
float f_keff = f_k * (1.0f + (f_a - 1.0f) * k_a[idx]);
float f_dec = exp(f_w);
float f_r1 = f_kk * f_a;

s_r[tid] = f_r;
s_keff[tid] = f_keff;
s_kk[tid] = f_kk;
s_dec[tid] = f_dec;
s_r1[tid] = f_r1;
threadgroup_barrier(mem_flags::mem_threadgroup);

// 2. alpha = sum_(i in head) r[i] * k_eff[i] * r_k[i]
s_red[tid] = f_r * f_keff * r_k[idx];
threadgroup_barrier(mem_flags::mem_threadgroup);
for (uint s = 32u; s > 0u; s >>= 1u) {
    if (tid < s) {
        s_red[tid] += s_red[tid + s];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}
float alpha = s_red[0];
threadgroup_barrier(mem_flags::mem_threadgroup);

// 3. Pass 1: sa = sum_(key=0..63) (-s_kk[key]) * H_in[h, key, tid]
uint h_base = h * 4096u + tid;
float sa = 0.0f;
for (uint key = 0u; key < 64u; ++key) {
    sa = fma(-s_kk[key], H_in[h_base + key * 64u], sa);
}

// 4. Pass 2: H_out[h, key, tid] = dec*H_in + r1*sa + k_eff*v; y_out += H_out * r
float y_out = 0.0f;
for (uint key = 0u; key < 64u; ++key) {
    uint slot = h_base + key * 64u;
    float h_val = H_in[slot] * s_dec[key];
    h_val = fma(s_r1[key], sa, h_val);
    h_val = fma(s_keff[key], f_v, h_val);
    H_out[slot] = h_val;
    y_out = fma(h_val, s_r[key], y_out);
}

// 5. GroupNorm (head_dim=64, eps=64*1e-5) + alpha*v + g gate
s_red[tid] = y_out;
threadgroup_barrier(mem_flags::mem_threadgroup);
for (uint s = 32u; s > 0u; s >>= 1u) {
    if (tid < s) {
        s_red[tid] += s_red[tid + s];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}
float mean = s_red[0] * (1.0f / 64.0f);
threadgroup_barrier(mem_flags::mem_threadgroup);

float diff = y_out - mean;
s_red[tid] = diff * diff;
threadgroup_barrier(mem_flags::mem_threadgroup);
for (uint s = 32u; s > 0u; s >>= 1u) {
    if (tid < s) {
        s_red[tid] += s_red[tid + s];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}
float var = s_red[0] * (1.0f / 64.0f);
float invstd = 1.0f / sqrt(var + 64.0f * 1e-5f);

float gn = fma(diff * invstd, gn_w[idx], gn_b[idx]);
out[idx] = fma(alpha, f_v, gn) * f_g;
"#
    .to_string()
}

/// Emits the Apple M4 Metal / MLX Python driver (`rwkv7_1b5_metal.py`) executing the exact
/// 24-layer `RWKV7-G1j-1.5B` BF16 forward pass using Noble's custom MSL WKV7 kernel
/// (`mx.fast.metal_kernel` loaded from `rwkv7_1b5_kernels.metal`) + native MLX BF16 matmul.
pub fn emit_rwkv7_1b5_metal_py() -> String {
    r#"#!/usr/bin/env python3
"""Noble-emitted Apple M4 Metal / MLX 1.5B RWKV7-G1j-1.5B-20260831 live inference engine.
Uses Noble's custom MSL WKV7 kernel (`rwkv7_1b5_kernels.metal` via `mx.fast.metal_kernel`)
combined with native MLX BF16 matrix multiplies on Apple M4 GPU.
"""
import json
import os
import platform
import subprocess
import sys
import time
import mlx.core as mx

NUM_LAYERS = 24
C_DIM = 2048
N_HEADS = 32
HEAD_DIM = 64


def bytes_to_unicode():
    bs = list(range(33, 127)) + list(range(161, 173)) + list(range(174, 256))
    cs = bs[:]
    n = 0
    for b in range(256):
        if b not in bs:
            bs.append(b)
            cs.append(256 + n)
            n += 1
    return dict(zip(bs, [chr(c) for c in cs]))


def load_tokenizer(model_dir):
    tok_data = json.load(open(os.path.join(model_dir, "tokenizer.json")))
    vocab = tok_data["model"]["vocab"]
    id2tok = {v: k for k, v in vocab.items()}
    b2u = bytes_to_unicode()
    u2b = {v: k for k, v in b2u.items()}

    def encode(text):
        u = "".join(b2u[b] for b in text.encode("utf-8"))
        ids = []
        i = 0
        while i < len(u):
            matched = None
            for L in range(min(24, len(u) - i), 0, -1):
                sub = u[i : i + L]
                if sub in vocab:
                    matched = (vocab[sub], L)
                    break
            if matched is None:
                raise RuntimeError(f"unmatched char at {i}: {repr(u[i])}")
            ids.append(matched[0])
            i += matched[1]
        return ids

    def decode(ids):
        raw = bytearray()
        for tid in ids:
            s = id2tok.get(int(tid), "")
            if s == "<|endoftext|>":
                continue
            for ch in s:
                if ch in u2b:
                    raw.append(u2b[ch])
        return raw.decode("utf-8", errors="replace")

    return encode, decode


def build_wkv7_metal_kernel(metal_path):
    src = open(metal_path, "r").read()
    return mx.fast.metal_kernel(
        name="noble_wkv7_g1j_step_metal",
        input_names=[
            "r", "k", "v", "w", "a", "g",
            "k_k", "k_a", "r_k", "gn_w", "gn_b", "H_in",
        ],
        output_names=["out", "H_out"],
        source=src,
    )


def layernorm_f32(x, w, b, eps=1e-5):
    return mx.fast.layer_norm(x, w, b, eps)


def bf16_matvec(W_bf16, x_f32):
    # Native Metal BF16 GEMV (reads 2B/weight at full M4 Metal memory bandwidth) -> F32 output
    return (W_bf16 @ x_f32.astype(mx.bfloat16)).astype(mx.float32)


def load_weights(model_dir):
    t0 = time.perf_counter()
    st_path = os.path.join(model_dir, "model.safetensors")
    raw = mx.load(st_path)
    weights = {
        "emb": raw["model.embeddings.weight"],  # bf16 [65536, 2048]
        "pre_w": raw["model.layers.0.pre_norm.weight"].astype(mx.float32),
        "pre_b": raw["model.layers.0.pre_norm.bias"].astype(mx.float32),
        "norm_w": raw["model.norm.weight"].astype(mx.float32),
        "norm_b": raw["model.norm.bias"].astype(mx.float32),
        "lm_head": raw["lm_head.weight"],  # bf16 [65536, 2048]
        "layers": [],
    }
    for L in range(NUM_LAYERS):
        p = f"model.layers.{L}"
        layer = {
            "an_w": raw[f"{p}.attn_norm.weight"].astype(mx.float32),
            "an_b": raw[f"{p}.attn_norm.bias"].astype(mx.float32),
            "x_r": raw[f"{p}.attn.x_r"].astype(mx.float32).reshape(-1),
            "x_w": raw[f"{p}.attn.x_w"].astype(mx.float32).reshape(-1),
            "x_k": raw[f"{p}.attn.x_k"].astype(mx.float32).reshape(-1),
            "x_v": raw[f"{p}.attn.x_v"].astype(mx.float32).reshape(-1),
            "x_a": raw[f"{p}.attn.x_a"].astype(mx.float32).reshape(-1),
            "x_g": raw[f"{p}.attn.x_g"].astype(mx.float32).reshape(-1),
            "r_proj": raw[f"{p}.attn.r_proj.weight"],
            "k_proj": raw[f"{p}.attn.k_proj.weight"],
            "v_proj": raw[f"{p}.attn.v_proj.weight"],
            "o_proj": raw[f"{p}.attn.o_proj.weight"],
            "w_l0": raw[f"{p}.attn.w_lora.lora.0.weight"],
            "w_l2": raw[f"{p}.attn.w_lora.lora.2.weight"],
            "w_b2": raw[f"{p}.attn.w_lora.lora.2.bias"].astype(mx.float32).reshape(-1),
            "a_l0": raw[f"{p}.attn.a_lora.lora.0.weight"],
            "a_l2": raw[f"{p}.attn.a_lora.lora.2.weight"],
            "a_b2": raw[f"{p}.attn.a_lora.lora.2.bias"].astype(mx.float32).reshape(-1),
            "g_l0": raw[f"{p}.attn.g_lora.lora.0.weight"],
            "g_l2": raw[f"{p}.attn.g_lora.lora.2.weight"],
            "k_k": raw[f"{p}.attn.k_k"].astype(mx.float32).reshape(-1),
            "k_a": raw[f"{p}.attn.k_a"].astype(mx.float32).reshape(-1),
            "r_k": raw[f"{p}.attn.r_k"].astype(mx.float32).reshape(-1),
            "gn_w": raw[f"{p}.attn.g_norm.weight"].astype(mx.float32).reshape(-1),
            "gn_b": raw[f"{p}.attn.g_norm.bias"].astype(mx.float32).reshape(-1),
            "fn_w": raw[f"{p}.ffn_norm.weight"].astype(mx.float32),
            "fn_b": raw[f"{p}.ffn_norm.bias"].astype(mx.float32),
            "ffn_xk": raw[f"{p}.ffn.x_k"].astype(mx.float32).reshape(-1),
            "ffn_key": raw[f"{p}.ffn.key.weight"],
            "ffn_val": raw[f"{p}.ffn.value.weight"],
        }
        if L > 0:
            layer["v_l0"] = raw[f"{p}.attn.v_lora.lora.0.weight"]
            layer["v_l2"] = raw[f"{p}.attn.v_lora.lora.2.weight"]
            layer["v_b2"] = raw[f"{p}.attn.v_lora.lora.2.bias"].astype(mx.float32).reshape(-1)
        weights["layers"].append(layer)
    # Materialize all weights on M4 unified Metal memory before timing
    mx.eval(weights)
    load_ms = (time.perf_counter() - t0) * 1000.0
    st_bytes = os.path.getsize(st_path)
    return weights, load_ms, st_bytes


def forward_step(weights, wkv7_kernel, token_id, att_shifts, ffn_shifts, H_states, compute_logits=True):
    x = weights["emb"][token_id].astype(mx.float32)
    x = layernorm_f32(x, weights["pre_w"], weights["pre_b"], 1e-5)

    v_first = None
    for L in range(NUM_LAYERS):
        ly = weights["layers"][L]
        xn = layernorm_f32(x, ly["an_w"], ly["an_b"], 1e-5)
        ash = att_shifts[L]
        diff = ash - xn

        r = bf16_matvec(ly["r_proj"], xn + diff * ly["x_r"])
        k = bf16_matvec(ly["k_proj"], xn + diff * ly["x_k"])
        xv = xn + diff * ly["x_v"]
        v = bf16_matvec(ly["v_proj"], xv)
        if L == 0:
            v_first = v
        else:
            vg = mx.sigmoid(bf16_matvec(ly["v_l2"], bf16_matvec(ly["v_l0"], xv)) + ly["v_b2"])
            v = v + (v_first - v) * vg

        w_raw = bf16_matvec(ly["w_l2"], mx.tanh(bf16_matvec(ly["w_l0"], xn + diff * ly["x_w"]))) + ly["w_b2"]
        w = -0.60653067 * mx.sigmoid(w_raw)

        a = mx.sigmoid(bf16_matvec(ly["a_l2"], bf16_matvec(ly["a_l0"], xn + diff * ly["x_a"])) + ly["a_b2"])
        g = bf16_matvec(ly["g_l2"], mx.sigmoid(bf16_matvec(ly["g_l0"], xn + diff * ly["x_g"])))
        att_shifts[L] = xn

        # Execute Noble's custom MSL WKV7 recurrence + GroupNorm + bonus + gate kernel on M4 Metal!
        o, H_new = wkv7_kernel(
            inputs=[
                r, k, v, w, a, g,
                ly["k_k"], ly["k_a"], ly["r_k"], ly["gn_w"], ly["gn_b"], H_states[L],
            ],
            grid=(N_HEADS * HEAD_DIM, 1, 1),
            threadgroup=(HEAD_DIM, 1, 1),
            output_shapes=[(C_DIM,), (N_HEADS, HEAD_DIM, HEAD_DIM)],
            output_dtypes=[mx.float32, mx.float32],
        )
        H_states[L] = H_new
        x = x + bf16_matvec(ly["o_proj"], o)

        # Channel-Mix FFN
        xn_f = layernorm_f32(x, ly["fn_w"], ly["fn_b"], 1e-5)
        fsh = ffn_shifts[L]
        xm_f = xn_f + (fsh - xn_f) * ly["ffn_xk"]
        ffn_shifts[L] = xn_f
        u = mx.maximum(bf16_matvec(ly["ffn_key"], xm_f), 0.0)
        x = x + bf16_matvec(ly["ffn_val"], u * u)

    if not compute_logits:
        return None
    xn_out = layernorm_f32(x, weights["norm_w"], weights["norm_b"], 1e-5)
    logits = bf16_matvec(weights["lm_head"], xn_out)
    return mx.argmax(logits)


def run_prompt(weights, wkv7_kernel, encode, decode, prompt, gen_tokens):
    pids = encode(prompt)
    att_shifts = [mx.zeros((C_DIM,), dtype=mx.float32) for _ in range(NUM_LAYERS)]
    ffn_shifts = [mx.zeros((C_DIM,), dtype=mx.float32) for _ in range(NUM_LAYERS)]
    H_states = [mx.zeros((N_HEADS, HEAD_DIM, HEAD_DIM), dtype=mx.float32) for _ in range(NUM_LAYERS)]

    for t in pids[:-1]:
        forward_step(weights, wkv7_kernel, t, att_shifts, ffn_shifts, H_states, compute_logits=False)
    mx.eval(att_shifts, ffn_shifts, H_states)

    cur_tok = pids[-1]
    gen_ids = []
    t0 = time.perf_counter()
    for _ in range(gen_tokens):
        nxt = forward_step(weights, wkv7_kernel, cur_tok, att_shifts, ffn_shifts, H_states, compute_logits=True)
        mx.eval(nxt, att_shifts, ffn_shifts, H_states)
        cur_tok = int(nxt.item())
        gen_ids.append(cur_tok)
    decode_ms = (time.perf_counter() - t0) * 1000.0
    decode_tok_s = (gen_tokens * 1000.0 / decode_ms) if decode_ms > 0.0 else 0.0
    return {
        "prompt": prompt,
        "prompt_ids": pids,
        "generated_ids": gen_ids,
        "completion": decode(gen_ids),
        "gen_tokens": gen_tokens,
        "decode_ms": round(decode_ms, 2),
        "decode_tok_s": round(decode_tok_s, 2),
    }


def main():
    if len(sys.argv) < 4:
        print(f"Usage: {sys.argv[0]} <metal_kernel_path> <model_dir> <gen_tokens>", file=sys.stderr)
        sys.exit(2)
    metal_path = sys.argv[1]
    model_dir = sys.argv[2]
    gen_tokens = int(sys.argv[3])

    encode, decode = load_tokenizer(model_dir)
    wkv7_kernel = build_wkv7_metal_kernel(metal_path)
    weights, load_ms, st_bytes = load_weights(model_dir)

    # Warmup 2 tokens to compile Metal shaders + warm MLX caches
    _ = run_prompt(weights, wkv7_kernel, encode, decode, "The capital of France is", 2)

    r0 = run_prompt(weights, wkv7_kernel, encode, decode, "The capital of France is", gen_tokens)
    r1 = run_prompt(weights, wkv7_kernel, encode, decode, "In mathematics, a prime number is", gen_tokens)

    chip = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    out = {
        "status": "ok",
        "device": f"{chip} ({mx.default_device()})",
        "mlx_version": mx.__version__,
        "platform": platform.platform(),
        "weights_bytes": st_bytes,
        "load_ms": round(load_ms, 2),
        "custom_metal_kernel": "noble_wkv7_g1j_step_metal",
        "runs": [r0, r1],
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
"#
    .to_string()
}

pub fn build_rwkv7_1b5_fast_artifact() -> Rwkv71b5FastArtifact {
    let ptx_source = emit_rwkv7_1b5_fast_ptx();
    let runner_c_source = emit_rwkv7_1b5_fast_runner_c();
    let metal_kernel_source = emit_rwkv7_1b5_metal_kernel();
    let metal_py_source = emit_rwkv7_1b5_metal_py();
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    let metal_blake3 = blake3::hash(metal_kernel_source.as_bytes())
        .to_hex()
        .to_string();
    Rwkv71b5FastArtifact {
        model_name: "RWKV7-G1j-1.5B-20260831".into(),
        num_layers: 24,
        hidden_size: 2048,
        num_heads: 32,
        head_dim: 64,
        ffn_size: 8192,
        vocab_size: 65536,
        ptx_source,
        runner_c_source,
        metal_kernel_source,
        metal_py_source,
        ptx_blake3,
        metal_blake3,
        kernel_names: vec![
            "noble_bf16_embed_lookup_batched".into(),
            "noble_layernorm_f32_batched".into(),
            "noble_bf16_matvec_scalar".into(),
            "noble_bf16x8_matvec".into(),
            "noble_bf16_matvec_batched".into(),
            "noble_bf16_gemm_b64".into(),
            "noble_token_shift_mix_batched".into(),
            "noble_wkv7_g1j_step_batched".into(),
            "noble_w_decay_from_raw_batched".into(),
            "noble_add_bias_sigmoid_batched".into(),
            "noble_tanh_f32".into(),
            "noble_sigmoid_f32".into(),
            "noble_lerp_v_first".into(),
            "noble_sqrelu_f32".into(),
            "noble_add_inplace_f32".into(),
            "noble_copy_f32".into(),
            "noble_argmax_f32_batched".into(),
        ],
        metal_kernel_names: vec!["noble_wkv7_g1j_step_metal".into()],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_rwkv7_1b5_fast_ptx_and_metal_kernels() {
        let art = build_rwkv7_1b5_fast_artifact();
        assert_eq!(art.num_layers, 24);
        assert_eq!(art.kernel_names.len(), 17);
        for k in &art.kernel_names {
            assert!(
                art.ptx_source.contains(&format!(".visible .entry {k}(")),
                "missing PTX kernel {k}"
            );
        }
        // Guard against PTX register shadowing bug (`%tid` shadows `%tid.x`)
        assert!(!art.ptx_source.contains("%tid,"));
        // Verify 128-bit vectorized loads are present
        assert!(art.ptx_source.contains("ld.global.cs.v4.u32"));
        assert!(art.ptx_source.contains("ld.global.v4.f32"));
        assert!(art.ptx_source.contains("st.global.v4.f32"));
        // Verify MSL kernel and Python driver are emitted
        assert!(art.metal_kernel_source.contains("threadgroup_barrier"));
        assert!(art
            .metal_kernel_source
            .contains("fma(s_r1[key], sa, h_val)"));
        assert!(art.metal_py_source.contains("mx.fast.metal_kernel"));
        assert!(art.metal_py_source.contains("noble_wkv7_g1j_step_metal"));
    }
}
