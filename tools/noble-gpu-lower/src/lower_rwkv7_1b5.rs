//! `GPU-HW-26`: Full 1.5B RWKV-7 (`RWKV7-G1j-1.5B-20260831`, 24 layers, `C=2048`, `H=32`, `N=64`,
//! `V=65536`, `F=8192`, `BF16` weights) lowered to pure Noble-emitted PTX 8.0 (`sm_80`) kernels +
//! standalone CUDA Driver API runner + 24-layer `RWKV-ASYNC-01` linear async GPU plan receipt.
//!
//! Zero `unsafe` in Noble-owned Rust (`#![forbid(unsafe_code)]`).

use serde::Serialize;

fn ptx_f32(v: f32) -> String {
    format!("0f{:08x}", v.to_bits())
}

#[derive(Clone, Debug, Serialize)]
pub struct Rwkv71b5Artifact {
    pub model_name: String,
    pub num_layers: usize,
    pub hidden_size: usize,
    pub num_heads: usize,
    pub head_dim: usize,
    pub ffn_size: usize,
    pub vocab_size: usize,
    pub ptx_source: String,
    pub runner_c_source: String,
    pub async_plan_json: String,
    pub ptx_blake3: String,
    pub kernel_names: Vec<String>,
}

/// Emits pure PTX 8.0 (`sm_80`) kernels for full 24-layer `RWKV7-G1j-1.5B` BF16 inference.
pub fn emit_rwkv7_1b5_ptx() -> String {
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
        r#"// Noble-emitted PTX 8.0 (`sm_80`) kernels for real 1.5B RWKV7-G1j-1.5B-20260831 (BF16)
.version 8.0
.target sm_80
.address_size 64

// 1. BF16 embedding row lookup: x_out[col] = bf16_to_f32(emb[token * C + col])
.visible .entry noble_bf16_embed_lookup(
    .param .u64 p_emb,
    .param .u64 p_out,
    .param .u32 p_tok,
    .param .u32 p_C
) {{
    .reg .pred %p<2>;
    .reg .u16 %w16;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_idx, %r_tok, %r_C, %r_u32;
    .reg .u64 %rd_emb, %rd_out, %rd_off, %rd_ptr;
    .reg .f32 %f_val;

    ld.param.u64 %rd_emb, [p_emb];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_tok, [p_tok];
    ld.param.u32 %r_C, [p_C];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_idx, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_idx, %r_C;
    @%p1 bra L_emb_done;

    mul.wide.u32 %rd_off, %r_tok, %r_C;
    cvt.u64.u32 %rd_ptr, %r_idx;
    add.u64 %rd_off, %rd_off, %rd_ptr;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_ptr, %rd_emb, %rd_off;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_val, %r_u32;

    mul.wide.u32 %rd_off, %r_idx, 4;
    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_val;
L_emb_done:
    ret;
}}

// 2. LayerNorm (1 CTA x 256 threads, arbitrary C, BF16 weight & bias)
.visible .entry noble_layernorm_f32(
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
    .reg .u32 %lin_tid, %r_i, %r_C, %r_s, %r_u32, %r_partner;
    .reg .u64 %rd_x, %rd_w, %rd_b, %rd_out, %rd_off, %rd_ptr, %rd_sa, %rd_sp, %rd_sp2;
    .reg .f32 %f_sum, %f_val, %f_mean, %f_var, %f_eps, %f_invstd, %f_C, %f_diff, %f_w, %f_b, %f_other;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_w, [p_w];
    ld.param.u64 %rd_b, [p_b];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_C, [p_C];
    ld.param.f32 %f_eps, [p_eps];

    mov.u32 %lin_tid, %tid.x;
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

    // Pass 3: normalize + affine BF16 scale & bias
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

// 3. Fast Warp-per-Row BF16 GEMV: y[rows] = W_bf16[rows, cols] @ x[cols]
// Launch: gridDim.x = (rows + 7) / 8, blockDim.x = 256 (8 warps per CTA)
.visible .entry noble_bf16_matvec(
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
    @%p1 bra L_mv_done;

    mul.wide.u32 %rd_row_off, %r_row, %r_cols;
    shl.b64 %rd_row_off, %rd_row_off, 1;
    add.u64 %rd_wbase, %rd_W, %rd_row_off;

    mov.f32 %f_acc, {f_zero};
    mov.u32 %r_col, %r_lane;
L_mv_loop:
    setp.ge.u32 %p2, %r_col, %r_cols;
    @%p2 bra L_mv_red;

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
    bra L_mv_loop;

L_mv_red:
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 16, 31, 0xffffffff;
    add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 8, 31, 0xffffffff;
    add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 4, 31, 0xffffffff;
    add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 2, 31, 0xffffffff;
    add.f32 %f_acc, %f_acc, %f_tmp;
    shfl.sync.bfly.b32 %f_tmp, %f_acc, 1, 31, 0xffffffff;
    add.f32 %f_acc, %f_acc, %f_tmp;

    setp.ne.u32 %p2, %r_lane, 0;
    @%p2 bra L_mv_done;
    mul.wide.u32 %rd_off, %r_row, 4;
    add.u64 %rd_ptr, %rd_y, %rd_off;
    st.global.f32 [%rd_ptr], %f_acc;
L_mv_done:
    ret;
}}

// 4. Token-shift lerp: out[i] = xn[i] + (shift[i] - xn[i]) * bf16(xm[i])
.visible .entry noble_token_shift_mix(
    .param .u64 p_xn,
    .param .u64 p_shift,
    .param .u64 p_xm,
    .param .u64 p_out,
    .param .u32 p_C
) {{
    .reg .pred %p1;
    .reg .u16 %w16;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_C, %r_u32;
    .reg .u64 %rd_xn, %rd_sh, %rd_xm, %rd_out, %rd_off, %rd_ptr;
    .reg .f32 %f_xn, %f_sh, %f_xm, %f_diff, %f_res;

    ld.param.u64 %rd_xn, [p_xn];
    ld.param.u64 %rd_sh, [p_shift];
    ld.param.u64 %rd_xm, [p_xm];
    ld.param.u64 %rd_out, [p_out];
    ld.param.u32 %r_C, [p_C];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_i, %r_C;
    @%p1 bra L_mix_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_xn, %rd_off;
    ld.global.f32 %f_xn, [%rd_ptr];
    add.u64 %rd_ptr, %rd_sh, %rd_off;
    ld.global.f32 %f_sh, [%rd_ptr];

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_xm, %rd_off;
    ld.global.u16 %w16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %w16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_xm, %r_u32;

    sub.f32 %f_diff, %f_sh, %f_xn;
    fma.rn.f32 %f_res, %f_diff, %f_xm, %f_xn;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_out, %rd_off;
    st.global.f32 [%rd_ptr], %f_res;
L_mix_done:
    ret;
}}

// 5. Fused RWKV-7 Generalized Delta-Rule WKV7 Step + GroupNorm + r_k bonus + g gate
// Launch: gridDim.x = 32 (num_heads), blockDim.x = 64 (head_dim)
.visible .entry noble_wkv7_g1j_step(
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
    // sbuf layout (384 floats):
    //   [0..63]   s_r
    //   [64..127] s_k (modified k_eff)
    //   [128..191] s_kk (normalized kk)
    //   [192..255] s_dec (exp(w))
    //   [256..319] s_r1 (kk * a)
    //   [320..383] s_red (reduction scratch)
    .shared .align 8 .f32 sbuf[384];
    .reg .pred %p<6>;
    .reg .u16 %u16_v;
    .reg .u32 %r_h, %lin_tid, %r_idx, %r_u32, %r_s, %r_p, %r_key, %r_hslot;
    .reg .u64 %rd_r, %rd_k, %rd_v, %rd_w, %rd_a, %rd_g;
    .reg .u64 %rd_kk, %rd_ka, %rd_rk, %rd_gnw, %rd_gnb, %rd_H, %rd_out;
    .reg .u64 %rd_off, %rd_off2, %rd_ptr, %rd_sa, %rd_sp, %rd_sp2, %rd_Hcol, %rd_Hcur;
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
    mov.u32 %lin_tid, %tid.x;
    shl.b32 %r_idx, %r_h, 6;
    add.u32 %r_idx, %r_idx, %lin_tid;

    mul.wide.u32 %rd_off, %r_idx, 4;
    mul.wide.u32 %rd_off2, %r_idx, 2;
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

    // 1. Normalize kk per head: norm = max(1e-12, sqrt(sum((k*k_k)^2)))
    mul.f32 %f_kk_raw, %f_k, %f_kkw;
    mul.f32 %f_tmp, %f_kk_raw, %f_kk_raw;
    add.u32 %r_u32, %lin_tid, 320;
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp, %rd_sa, %rd_ptr;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, 32;
L_wk_r1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wk_r1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wk_r1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wk_r1_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wk_r1;
L_wk_r1_end:
    add.u64 %rd_sp2, %rd_sa, 1280; // 320 * 4
    ld.shared.f32 %f_norm, [%rd_sp2];
    sqrt.rn.f32 %f_norm, %f_norm;
    max.f32 %f_norm, %f_norm, {f_eps_norm};
    div.rn.f32 %f_kk, %f_kk_raw, %f_norm;

    // k_eff = k * (1 + (a - 1) * k_a)
    sub.f32 %f_tmp, %f_a, {f_one};
    fma.rn.f32 %f_tmp, %f_tmp, %f_kaw, {f_one};
    mul.f32 %f_keff, %f_k, %f_tmp;

    // decay = exp(w) = 2^(w * log2(e))
    mul.f32 %f_tmp, %f_w, {f_log2e};
    ex2.approx.f32 %f_dec, %f_tmp;
    mul.f32 %f_r1, %f_kk, %f_a;

    // Populate shared arrays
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

    // 2. Compute alpha = sum_(i in head) r[i] * k_eff[i] * r_k[i]
    mul.f32 %f_tmp, %f_r, %f_keff;
    mul.f32 %f_tmp, %f_tmp, %f_rkw;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, 32;
L_wk_r2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wk_r2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wk_r2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wk_r2_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wk_r2;
L_wk_r2_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_alpha, [%rd_sp2];
    bar.sync 0;

    // 3. WKV7 Pass 1: sa = sum_(key=0..63) (-s_kk[key]) * H[h, key, val=lin_tid]
    shl.b32 %r_hslot, %r_h, 12; // h * 4096
    add.u32 %r_hslot, %r_hslot, %lin_tid;
    mul.wide.u32 %rd_ptr, %r_hslot, 4;
    add.u64 %rd_Hcol, %rd_H, %rd_ptr;

    mov.f32 %f_sa, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wk_p1:
    setp.ge.u32 %p1, %r_key, 64;
    @%p1 bra L_wk_p1_end;
    ld.global.f32 %f_h, [%rd_Hcur];
    add.u32 %r_u32, %r_key, 128; // s_kk
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp2];
    neg.f32 %f_sval, %f_sval;
    fma.rn.f32 %f_sa, %f_sval, %f_h, %f_sa;
    add.u64 %rd_Hcur, %rd_Hcur, 256; // +64 floats
    add.u32 %r_key, %r_key, 1;
    bra L_wk_p1;
L_wk_p1_end:

    // 4. WKV7 Pass 2: H[key,val] = dec*H + rank1*sa + k_eff*v; out += H*r
    mov.f32 %f_out, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wk_p2:
    setp.ge.u32 %p1, %r_key, 64;
    @%p1 bra L_wk_p2_end;
    ld.global.f32 %f_h, [%rd_Hcur];

    // Load s_r[key], s_k[key], s_dec[key], s_r1[key]
    mul.wide.u32 %rd_ptr, %r_key, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp2];       // s_r[key]
    add.u64 %rd_sp2, %rd_sp2, 256;
    ld.shared.f32 %f_sval2, [%rd_sp2];      // s_k[key]
    add.u64 %rd_sp2, %rd_sp2, 512;
    ld.shared.f32 %f_dec, [%rd_sp2];        // s_dec[key]
    add.u64 %rd_sp2, %rd_sp2, 256;
    ld.shared.f32 %f_r1, [%rd_sp2];         // s_r1[key]

    mul.f32 %f_h, %f_h, %f_dec;
    fma.rn.f32 %f_h, %f_r1, %f_sa, %f_h;
    fma.rn.f32 %f_h, %f_sval2, %f_v, %f_h;
    st.global.f32 [%rd_Hcur], %f_h;
    fma.rn.f32 %f_out, %f_h, %f_sval, %f_out;

    add.u64 %rd_Hcur, %rd_Hcur, 256;
    add.u32 %r_key, %r_key, 1;
    bra L_wk_p2;
L_wk_p2_end:

    // 5. GroupNorm (head_dim=64, eps=64*1e-5) + alpha*v + gate g
    st.shared.f32 [%rd_sp], %f_out;
    bar.sync 0;
    mov.u32 %r_s, 32;
L_wk_gn1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wk_gn1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wk_gn1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wk_gn1_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wk_gn1;
L_wk_gn1_end:
    add.u64 %rd_sp2, %rd_sa, 1280;
    ld.shared.f32 %f_mean, [%rd_sp2];
    mul.f32 %f_mean, %f_mean, {f_inv64};
    bar.sync 0;

    sub.f32 %f_diff, %f_out, %f_mean;
    mul.f32 %f_tmp, %f_diff, %f_diff;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;
    mov.u32 %r_s, 32;
L_wk_gn2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wk_gn2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wk_gn2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, 320;
    mul.wide.u32 %rd_ptr, %r_p, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp];
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.f32 %f_sval, %f_sval, %f_sval2;
    st.shared.f32 [%rd_sp], %f_sval;
L_wk_gn2_skip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_wk_gn2;
L_wk_gn2_end:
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

// 6. Elementwise tanh in-place
.visible .entry noble_tanh_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_e, %f_num, %f_den, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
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

// 7. Elementwise sigmoid in-place
.visible .entry noble_sigmoid_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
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

// 8. w_decay = -0.60653067 * sigmoid(x + bf16(bias))
.visible .entry noble_w_decay_from_raw(
    .param .u64 p_x,
    .param .u64 p_bias,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u16 %b16;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n, %r_u32;
    .reg .u64 %rd_x, %rd_b, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_b, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_b, [p_bias];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_wd_done;

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_b, %rd_off;
    ld.global.u16 %b16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %b16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_b, %r_u32;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    add.f32 %f_x, %f_x, %f_b;
    mul.f32 %f_e, %f_x, {f_neg_log2e};
    ex2.approx.f32 %f_e, %f_e;
    add.f32 %f_e, %f_e, {f_one};
    div.rn.f32 %f_res, {f_neg_inv_e}, %f_e;
    st.global.f32 [%rd_ptr], %f_res;
L_wd_done:
    ret;
}}

// 9. x[i] = sigmoid(x[i] + bf16(bias[i]))
.visible .entry noble_add_bias_sigmoid(
    .param .u64 p_x,
    .param .u64 p_bias,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u16 %b16;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n, %r_u32;
    .reg .u64 %rd_x, %rd_b, %rd_off, %rd_ptr;
    .reg .f32 %f_x, %f_b, %f_e, %f_res;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u64 %rd_b, [p_bias];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_abs_done;

    mul.wide.u32 %rd_off, %r_i, 2;
    add.u64 %rd_ptr, %rd_b, %rd_off;
    ld.global.u16 %b16, [%rd_ptr];
    cvt.u32.u16 %r_u32, %b16;
    shl.b32 %r_u32, %r_u32, 16;
    mov.b32 %f_b, %r_u32;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_x, %rd_off;
    ld.global.f32 %f_x, [%rd_ptr];
    add.f32 %f_x, %f_x, %f_b;
    mul.f32 %f_e, %f_x, {f_neg_log2e};
    ex2.approx.f32 %f_e, %f_e;
    add.f32 %f_e, %f_e, {f_one};
    div.rn.f32 %f_res, {f_one}, %f_e;
    st.global.f32 [%rd_ptr], %f_res;
L_abs_done:
    ret;
}}

// 10. v[i] = v[i] + (v_first[i] - v[i]) * v_gate[i]
.visible .entry noble_lerp_v_first(
    .param .u64 p_v,
    .param .u64 p_vf,
    .param .u64 p_vg,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_v, %rd_vf, %rd_vg, %rd_off, %rd_ptr;
    .reg .f32 %f_v, %f_vf, %f_vg, %f_d, %f_res;

    ld.param.u64 %rd_v, [p_v];
    ld.param.u64 %rd_vf, [p_vf];
    ld.param.u64 %rd_vg, [p_vg];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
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

// 11. Squared-ReLU in-place: x[i] = max(0, x[i])^2
.visible .entry noble_sqrelu_f32(
    .param .u64 p_x,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_x, %rd_off, %rd_ptr;
    .reg .f32 %f_x;

    ld.param.u64 %rd_x, [p_x];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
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

// 12. Residual add in-place: dst[i] += src[i]
.visible .entry noble_add_inplace_f32(
    .param .u64 p_dst,
    .param .u64 p_src,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_dst, %rd_src, %rd_off, %rd_ptr;
    .reg .f32 %f_a, %f_b;

    ld.param.u64 %rd_dst, [p_dst];
    ld.param.u64 %rd_src, [p_src];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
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

// 13. Vector copy: dst[i] = src[i]
.visible .entry noble_copy_f32(
    .param .u64 p_dst,
    .param .u64 p_src,
    .param .u32 p_n
) {{
    .reg .pred %p1;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_i, %r_n;
    .reg .u64 %rd_dst, %rd_src, %rd_off, %rd_ptr;
    .reg .f32 %f_a;

    ld.param.u64 %rd_dst, [p_dst];
    ld.param.u64 %rd_src, [p_src];
    ld.param.u32 %r_n, [p_n];
    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_i, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_cp_done;

    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_src, %rd_off; ld.global.f32 %f_a, [%rd_ptr];
    add.u64 %rd_ptr, %rd_dst, %rd_off; st.global.f32 [%rd_ptr], %f_a;
L_cp_done:
    ret;
}}

// 14. GPU Argmax over 65,536 vocab logits (1 CTA x 256 threads)
.visible .entry noble_argmax_f32(
    .param .u64 p_logits,
    .param .u32 p_n,
    .param .u64 p_out_idx,
    .param .u64 p_out_val
) {{
    .shared .align 8 .f32 sval[256];
    .shared .align 8 .u32 sidx[256];
    .reg .pred %p<5>;
    .reg .u32 %lin_tid, %r_i, %r_n, %r_best, %r_s, %r_part, %r_oidx;
    .reg .u64 %rd_l, %rd_oi, %rd_ov, %rd_off, %rd_ptr, %rd_sv, %rd_si, %rd_spv, %rd_spi, %rd_spv2, %rd_spi2;
    .reg .f32 %f_best, %f_v, %f_other;

    ld.param.u64 %rd_l, [p_logits];
    ld.param.u32 %r_n, [p_n];
    ld.param.u64 %rd_oi, [p_out_idx];
    ld.param.u64 %rd_ov, [p_out_val];

    mov.u32 %lin_tid, %tid.x;
    mov.f32 %f_best, {f_neg_inf};
    mov.u32 %r_best, 0;
    mov.u32 %r_i, %lin_tid;
L_am_loop:
    setp.ge.u32 %p1, %r_i, %r_n;
    @%p1 bra L_am_red;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_l, %rd_off;
    ld.global.f32 %f_v, [%rd_ptr];
    setp.gt.f32 %p2, %f_v, %f_best;
    @!%p2 bra L_am_next;
    mov.f32 %f_best, %f_v;
    mov.u32 %r_best, %r_i;
L_am_next:
    add.u32 %r_i, %r_i, 256;
    bra L_am_loop;

L_am_red:
    mov.u64 %rd_sv, sval;
    mov.u64 %rd_si, sidx;
    mul.wide.u32 %rd_off, %lin_tid, 4;
    add.u64 %rd_spv, %rd_sv, %rd_off;
    add.u64 %rd_spi, %rd_si, %rd_off;
    st.shared.f32 [%rd_spv], %f_best;
    st.shared.u32 [%rd_spi], %r_best;
    bar.sync 0;

    mov.u32 %r_s, 128;
L_am_tree:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_am_out;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_am_tskip;
    add.u32 %r_part, %lin_tid, %r_s;
    mul.wide.u32 %rd_off, %r_part, 4;
    add.u64 %rd_spv2, %rd_sv, %rd_off;
    add.u64 %rd_spi2, %rd_si, %rd_off;
    ld.shared.f32 %f_v, [%rd_spv];
    ld.shared.f32 %f_other, [%rd_spv2];
    setp.gt.f32 %p3, %f_other, %f_v;
    @!%p3 bra L_am_tskip;
    ld.shared.u32 %r_oidx, [%rd_spi2];
    st.shared.f32 [%rd_spv], %f_other;
    st.shared.u32 [%rd_spi], %r_oidx;
L_am_tskip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_am_tree;

L_am_out:
    setp.ne.u32 %p4, %lin_tid, 0;
    @%p4 bra L_am_done;
    ld.shared.f32 %f_best, [%rd_sv];
    ld.shared.u32 %r_best, [%rd_si];
    st.global.u32 [%rd_oi], %r_best;
    st.global.f32 [%rd_ov], %f_best;
L_am_done:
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

/// Emits the standalone C CUDA Driver API (`dlopen libcuda.so`) runner for real
/// `RWKV7-G1j-1.5B-20260831` `model.safetensors` execution + CPU FP32 step-0 logit verification.
pub fn emit_rwkv7_1b5_runner_c() -> String {
    r#"// Standalone Noble-emitted CUDA Driver API runner for RWKV7-G1j-1.5B-20260831 (BF16)
// Loads real model.safetensors (795 BF16 tensors) onto NVIDIA GB10, executes pure Noble PTX 8.0
// kernels across all 24 layers + lm_head, and optionally cross-checks step-0 logits against CPU FP32!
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

// Independent CPU FP32 reference for step 0 verification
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
    float tmp256[256], ffn_u[FFN_DIM], out_vec[C_DIM];
    float zero_shift[C_DIM];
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

        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); const uint16_t* kk_w = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); const uint16_t* ka_w = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); const uint16_t* rk_w = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); const uint16_t* gnw = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L); const uint16_t* gnb = host_tensor(st, n);

        // At step 0, H starts at 0 so H_new[key, val] = k_eff[key] * v[val], out[val] = (sum_key r[key]*k_eff[key]) * v[val]
        for (int h = 0; h < N_HEADS; ++h) {
            int base = h * HEAD_DIM;
            float keff[HEAD_DIM];
            float rk_dot = 0.0f, alpha = 0.0f;
            for (int i = 0; i < HEAD_DIM; ++i) {
                keff[i] = k[base + i] * (1.0f + (a[base + i] - 1.0f) * bf16_to_f32(ka_w[base + i]));
                rk_dot += r[base + i] * keff[i];
                alpha += r[base + i] * keff[i] * bf16_to_f32(rk_w[base + i]);
                (void)kk_w;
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

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <ptx_path> <safetensors_path> <gen_tokens> <verify_step0:0|1> <prompt_tok0> [prompt_tok1 ...]\n", argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* st_path = argv[2];
    int gen_tokens = atoi(argv[3]);
    int verify_step0 = atoi(argv[4]);
    int prompt_len = argc - 5;
    if (prompt_len <= 0) { fprintf(stderr, "Need at least 1 prompt token\n"); return 2; }
    uint32_t* prompt = (uint32_t*)malloc((size_t)prompt_len * sizeof(uint32_t));
    for (int i = 0; i < prompt_len; ++i) prompt[i] = (uint32_t)strtoul(argv[5 + i], NULL, 10);

    // Load PTX file
    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END);
    long ptx_sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0';
    fclose(fp);

    // mmap model.safetensors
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

    // Load libcuda.so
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
    fn_cuMemsetD8 p_cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    fn_cuMemcpyHtoD p_cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    fn_cuMemcpyDtoH p_cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    fn_cuLaunchKernel p_cuLaunchKernel = (fn_cuLaunchKernel)dlsym(lib, "cuLaunchKernel");
    fn_cuCtxSynchronize p_cuCtxSynchronize = (fn_cuCtxSynchronize)dlsym(lib, "cuCtxSynchronize");

    CHECK_CU(p_cuInit(0));
    CUdevice dev = 0;
    CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0};
    CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL;
    CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

    CUmodule mod = NULL;
    char err_log[4096] = {0};
    int opts[2] = { 5 /* CU_JIT_ERROR_LOG_BUFFER */, 6 /* CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES */ };
    void* opt_vals[2] = { err_log, (void*)(uintptr_t)sizeof(err_log) };
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 2, opts, opt_vals);
    if (mrc != 0) {
        fprintf(stderr, "PTX JIT load failed (%d): %s\n", mrc, err_log);
        return 3;
    }

    CUfunction k_emb, k_ln, k_mv, k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp, k_argmax;
    CHECK_CU(p_cuModuleGetFunction(&k_emb, mod, "noble_bf16_embed_lookup"));
    CHECK_CU(p_cuModuleGetFunction(&k_ln, mod, "noble_layernorm_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_mv, mod, "noble_bf16_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&k_mix, mod, "noble_token_shift_mix"));
    CHECK_CU(p_cuModuleGetFunction(&k_wkv7, mod, "noble_wkv7_g1j_step"));
    CHECK_CU(p_cuModuleGetFunction(&k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_wd, mod, "noble_w_decay_from_raw"));
    CHECK_CU(p_cuModuleGetFunction(&k_absig, mod, "noble_add_bias_sigmoid"));
    CHECK_CU(p_cuModuleGetFunction(&k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&k_argmax, mod, "noble_argmax_f32"));

    // Upload entire safetensors BF16 weight blob in one contiguous device buffer
    CHECK_CU(p_cuMemAlloc(&st.d_weights, st.weights_bytes));
    CHECK_CU(p_cuMemcpyHtoD(st.d_weights, st.data_base, st.weights_bytes));

    CUdeviceptr d_emb = dev_tensor(&st, "model.embeddings.weight", (size_t)VOCAB_SIZE * C_DIM);
    CUdeviceptr d_pre_w = dev_tensor(&st, "model.layers.0.pre_norm.weight", C_DIM);
    CUdeviceptr d_pre_b = dev_tensor(&st, "model.layers.0.pre_norm.bias", C_DIM);
    CUdeviceptr d_norm_w = dev_tensor(&st, "model.norm.weight", C_DIM);
    CUdeviceptr d_norm_b = dev_tensor(&st, "model.norm.bias", C_DIM);
    CUdeviceptr d_lm_head = dev_tensor(&st, "lm_head.weight", (size_t)VOCAB_SIZE * C_DIM);

    LayerPtrs layers[NUM_LAYERS];
    for (int L = 0; L < NUM_LAYERS; ++L) {
        char n[128];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); layers[L].attn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   layers[L].attn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); layers[L].x_r = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); layers[L].x_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); layers[L].x_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); layers[L].x_v = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); layers[L].x_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); layers[L].x_g = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); layers[L].r_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); layers[L].k_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); layers[L].v_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); layers[L].o_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); layers[L].w_l0 = dev_tensor(&st, n, (size_t)W_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); layers[L].w_l2 = dev_tensor(&st, n, (size_t)C_DIM * W_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   layers[L].w_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); layers[L].a_l0 = dev_tensor(&st, n, (size_t)A_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); layers[L].a_l2 = dev_tensor(&st, n, (size_t)C_DIM * A_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   layers[L].a_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); layers[L].g_l0 = dev_tensor(&st, n, (size_t)G_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); layers[L].g_l2 = dev_tensor(&st, n, (size_t)C_DIM * G_LORA_DIM);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); layers[L].v_l0 = dev_tensor(&st, n, (size_t)V_LORA_DIM * C_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); layers[L].v_l2 = dev_tensor(&st, n, (size_t)C_DIM * V_LORA_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   layers[L].v_b2 = dev_tensor(&st, n, C_DIM);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); layers[L].k_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); layers[L].k_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); layers[L].r_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); layers[L].gn_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   layers[L].gn_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); layers[L].ffn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   layers[L].ffn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         layers[L].ffn_xk = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  layers[L].ffn_key = dev_tensor(&st, n, (size_t)FFN_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); layers[L].ffn_val = dev_tensor(&st, n, (size_t)C_DIM * FFN_DIM);
    }

    // Allocate activations + recurrent state
    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu, d_logits, d_arg_i, d_arg_v;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;
    CHECK_CU(p_cuMemAlloc(&d_x, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_xn, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_xm, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_vf, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_r, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_k, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_v, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_w, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_a, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_g, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_o, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_out, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_lora, 256 * 4));
    CHECK_CU(p_cuMemAlloc(&d_ffnu, FFN_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_logits, VOCAB_SIZE * 4));
    CHECK_CU(p_cuMemAlloc(&d_arg_i, 4));
    CHECK_CU(p_cuMemAlloc(&d_arg_v, 4));
    CHECK_CU(p_cuMemAlloc(&d_att_shift, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_ffn_shift, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&d_H, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
    CHECK_CU(p_cuMemsetD8(d_att_shift, 0, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemsetD8(d_ffn_shift, 0, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemsetD8(d_H, 0, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));

    double load_ms = now_ms() - t_load0;

    uint32_t uC = C_DIM, uF = FFN_DIM, uV = VOCAB_SIZE, uW = W_LORA_DIM, uA = A_LORA_DIM, uVL = V_LORA_DIM, uG = G_LORA_DIM;
    float eps = 1e-5f;

    #define LAUNCH_1D(fn, n, args) do { \
        unsigned _g = ((n) + 255u) / 256u; \
        CHECK_CU(p_cuLaunchKernel((fn), _g, 1, 1, 256, 1, 1, 0, NULL, (args), NULL)); \
    } while (0)
    #define LAUNCH_MV(W, x, y, rows, cols) do { \
        CUdeviceptr _W = (W), _x = (x), _y = (y); \
        uint32_t _r = (rows), _c = (cols); \
        void* _a[] = { &_W, &_x, &_y, &_r, &_c }; \
        unsigned _g = (_r + 7u) / 8u; \
        CHECK_CU(p_cuLaunchKernel(k_mv, _g, 1, 1, 256, 1, 1, 0, NULL, _a, NULL)); \
    } while (0)

    uint32_t* gen_ids = (uint32_t*)malloc((size_t)(gen_tokens + 1) * sizeof(uint32_t));
    float* gen_logits = (float*)malloc((size_t)(gen_tokens + 1) * sizeof(float));

    double step0_max_abs_err = -1.0;
    int step0_top1_match = -1;
    uint32_t step0_gpu_tok = 0, step0_cpu_tok = 0;

    int total_steps = prompt_len + gen_tokens;
    uint32_t cur_tok = prompt[0];
    double t_prefill0 = now_ms();
    double t_decode0 = 0.0;

    for (int step = 0; step < total_steps; ++step) {
        if (step == prompt_len) {
            CHECK_CU(p_cuCtxSynchronize());
            t_decode0 = now_ms();
        }
        // Embedding lookup
        {
            void* a[] = { &d_emb, &d_x, &cur_tok, &uC };
            LAUNCH_1D(k_emb, C_DIM, a);
        }
        // Layer 0 pre_norm
        {
            void* a[] = { &d_x, &d_pre_w, &d_pre_b, &d_x, &uC, &eps };
            CHECK_CU(p_cuLaunchKernel(k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
        for (int L = 0; L < NUM_LAYERS; ++L) {
            CUdeviceptr d_ash = d_att_shift + (CUdeviceptr)((size_t)L * C_DIM * 4);
            CUdeviceptr d_fsh = d_ffn_shift + (CUdeviceptr)((size_t)L * C_DIM * 4);
            CUdeviceptr d_HL  = d_H + (CUdeviceptr)((size_t)L * N_HEADS * HEAD_DIM * HEAD_DIM * 4);

            // attn_norm
            {
                void* a[] = { &d_x, &layers[L].attn_norm_w, &layers[L].attn_norm_b, &d_xn, &uC, &eps };
                CHECK_CU(p_cuLaunchKernel(k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            // r
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_r, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].r_proj, d_xm, d_r, C_DIM, C_DIM);
            // k
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_k, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].k_proj, d_xm, d_k, C_DIM, C_DIM);
            // v
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_v, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].v_proj, d_xm, d_v, C_DIM, C_DIM);
            if (L == 0) {
                void* a[] = { &d_vf, &d_v, &uC };
                LAUNCH_1D(k_cp, C_DIM, a);
            } else {
                LAUNCH_MV(layers[L].v_l0, d_xm, d_lora, V_LORA_DIM, C_DIM);
                LAUNCH_MV(layers[L].v_l2, d_lora, d_o, C_DIM, V_LORA_DIM);
                { void* a[] = { &d_o, &layers[L].v_b2, &uC }; LAUNCH_1D(k_absig, C_DIM, a); }
                { void* a[] = { &d_v, &d_vf, &d_o, &uC }; LAUNCH_1D(k_lv, C_DIM, a); }
            }
            // w
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_w, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].w_l0, d_xm, d_lora, W_LORA_DIM, C_DIM);
            { void* a[] = { &d_lora, &uW }; LAUNCH_1D(k_tanh, W_LORA_DIM, a); }
            LAUNCH_MV(layers[L].w_l2, d_lora, d_w, C_DIM, W_LORA_DIM);
            { void* a[] = { &d_w, &layers[L].w_b2, &uC }; LAUNCH_1D(k_wd, C_DIM, a); }
            // a
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_a, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].a_l0, d_xm, d_lora, A_LORA_DIM, C_DIM);
            LAUNCH_MV(layers[L].a_l2, d_lora, d_a, C_DIM, A_LORA_DIM);
            { void* a[] = { &d_a, &layers[L].a_b2, &uC }; LAUNCH_1D(k_absig, C_DIM, a); }
            // g
            { void* a[] = { &d_xn, &d_ash, &layers[L].x_g, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            LAUNCH_MV(layers[L].g_l0, d_xm, d_lora, G_LORA_DIM, C_DIM);
            { void* a[] = { &d_lora, &uG }; LAUNCH_1D(k_sig, G_LORA_DIM, a); }
            LAUNCH_MV(layers[L].g_l2, d_lora, d_g, C_DIM, G_LORA_DIM);
            // update att_shift = xn
            { void* a[] = { &d_ash, &d_xn, &uC }; LAUNCH_1D(k_cp, C_DIM, a); }

            // Fused WKV7 + GroupNorm + r_k bonus + g gate
            {
                void* a[] = {
                    &d_r, &d_k, &d_v, &d_w, &d_a, &d_g,
                    &layers[L].k_k, &layers[L].k_a, &layers[L].r_k,
                    &layers[L].gn_w, &layers[L].gn_b, &d_HL, &d_o
                };
                CHECK_CU(p_cuLaunchKernel(k_wkv7, N_HEADS, 1, 1, HEAD_DIM, 1, 1, 0, NULL, a, NULL));
            }
            // o_proj + residual
            LAUNCH_MV(layers[L].o_proj, d_o, d_out, C_DIM, C_DIM);
            { void* a[] = { &d_x, &d_out, &uC }; LAUNCH_1D(k_add, C_DIM, a); }

            // FFN
            {
                void* a[] = { &d_x, &layers[L].ffn_norm_w, &layers[L].ffn_norm_b, &d_xn, &uC, &eps };
                CHECK_CU(p_cuLaunchKernel(k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            { void* a[] = { &d_xn, &d_fsh, &layers[L].ffn_xk, &d_xm, &uC }; LAUNCH_1D(k_mix, C_DIM, a); }
            { void* a[] = { &d_fsh, &d_xn, &uC }; LAUNCH_1D(k_cp, C_DIM, a); }
            LAUNCH_MV(layers[L].ffn_key, d_xm, d_ffnu, FFN_DIM, C_DIM);
            { void* a[] = { &d_ffnu, &uF }; LAUNCH_1D(k_sqrelu, FFN_DIM, a); }
            LAUNCH_MV(layers[L].ffn_val, d_ffnu, d_out, C_DIM, FFN_DIM);
            { void* a[] = { &d_x, &d_out, &uC }; LAUNCH_1D(k_add, C_DIM, a); }
        }

        // Compute logits on step 0 (if verifying) or once prefill reaches last prompt token
        if ((step == 0 && verify_step0) || step >= prompt_len - 1) {
            {
                void* a[] = { &d_x, &d_norm_w, &d_norm_b, &d_xn, &uC, &eps };
                CHECK_CU(p_cuLaunchKernel(k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            LAUNCH_MV(d_lm_head, d_xn, d_logits, VOCAB_SIZE, C_DIM);
            {
                void* a[] = { &d_logits, &uV, &d_arg_i, &d_arg_v };
                CHECK_CU(p_cuLaunchKernel(k_argmax, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            CHECK_CU(p_cuCtxSynchronize());
            uint32_t next_tok = 0;
            float top_logit = 0.0f;
            CHECK_CU(p_cuMemcpyDtoH(&next_tok, d_arg_i, 4));
            CHECK_CU(p_cuMemcpyDtoH(&top_logit, d_arg_v, 4));

            if (step == 0 && verify_step0) {
                float* gpu_l = (float*)malloc((size_t)VOCAB_SIZE * 4);
                float* cpu_l = (float*)malloc((size_t)VOCAB_SIZE * 4);
                CHECK_CU(p_cuMemcpyDtoH(gpu_l, d_logits, (size_t)VOCAB_SIZE * 4));
                run_cpu_step0(&st, prompt[0], cpu_l);
                double max_err = 0.0;
                int nonfinite_count = 0;
                uint32_t best_c = 0;
                float best_cv = -1e30f;
                for (uint32_t i = 0; i < VOCAB_SIZE; ++i) {
                    double gv = (double)gpu_l[i];
                    double cv = (double)cpu_l[i];
                    double e = fabs(gv - cv);
                    if (!isfinite(gv) || !isfinite(cv) || !isfinite(e)) {
                        nonfinite_count++;
                    } else if (e > max_err) {
                        max_err = e;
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
                step0_max_abs_err = max_err;
                step0_gpu_tok = next_tok;
                step0_cpu_tok = best_c;
                step0_top1_match = (next_tok == best_c) ? 1 : 0;
                free(gpu_l);
                free(cpu_l);
                // Re-anchor timing after CPU verification pass
                t_prefill0 = now_ms();
            }

            if (step >= prompt_len - 1) {
                int gi = step - (prompt_len - 1);
                if (gi < gen_tokens) {
                    gen_ids[gi] = next_tok;
                    gen_logits[gi] = top_logit;
                }
                cur_tok = next_tok;
            } else {
                cur_tok = prompt[step + 1];
            }
        } else {
            cur_tok = prompt[step + 1];
        }
    }
    CHECK_CU(p_cuCtxSynchronize());
    double t_end = now_ms();
    double decode_ms = (gen_tokens > 0 && t_decode0 > 0.0) ? (t_end - t_decode0) : (t_end - t_prefill0);
    double decode_tok_s = (decode_ms > 0.0 && gen_tokens > 0) ? ((double)gen_tokens * 1000.0 / decode_ms) : 0.0;

    printf("{\"status\":\"ok\",\"device\":\"%s\",\"weights_bytes\":%zu,\"load_ms\":%.2f,\"prompt_len\":%d,\"gen_tokens\":%d,\"decode_ms\":%.2f,\"decode_tok_s\":%.2f,\"step0_verify\":{\"enabled\":%s,\"max_abs_err\":%.6e,\"gpu_top1\":%u,\"cpu_top1\":%u,\"top1_match\":%s},\"generated_ids\":[",
           dev_name, st.weights_bytes, load_ms, prompt_len, gen_tokens, decode_ms, decode_tok_s,
           verify_step0 ? "true" : "false",
           step0_max_abs_err, step0_gpu_tok, step0_cpu_tok,
           step0_top1_match == 1 ? "true" : "false");
    for (int i = 0; i < gen_tokens; ++i) {
        if (i) putchar(',');
        printf("%u", gen_ids[i]);
    }
    printf("],\"generated_top_logits\":[");
    for (int i = 0; i < gen_tokens; ++i) {
        if (i) putchar(',');
        printf("%.4f", gen_logits[i]);
    }
    printf("]}\n");

    CHECK_CU(p_cuMemFree(st.d_weights));
    free(gen_ids); free(gen_logits); free(prompt); free(ptx_src); free(hdr_copy);
    munmap((void*)mapped, (size_t)sb.st_size);
    close(fd);
    return 0;
}
"#
    .to_string()
}

/// Emits a 24-layer `RWKV-ASYNC-01` linear async GPU plan JSON for `noble-stepper verify-cuda-plan`.
pub fn emit_rwkv7_1b5_async_plan_json() -> String {
    let mut ops: Vec<serde_json::Value> = Vec::new();
    ops.push(serde_json::json!({
        "kind": "acquire-handle",
        "handle_id": "gb10_h0",
        "device": "gb10:0",
    }));
    // Allocate weight blob + ping-pong activation buffers + recurrent state + logits
    ops.push(serde_json::json!({
        "kind": "alloc-buffer", "buf_id": "weights_bf16",
        "desc": { "name": "weights_bf16", "dtype": "bf16", "shape": [1518000000_u64], "strides": [1_u64], "byte_offset": 0_u64, "max_bytes": 3036000000_u64, "align_bytes": 16_u64 }
    }));
    ops.push(serde_json::json!({
        "kind": "alloc-buffer", "buf_id": "act_a",
        "desc": { "name": "act_a", "dtype": "f32", "shape": [2048_u64], "strides": [1_u64], "byte_offset": 0_u64, "max_bytes": 8192_u64, "align_bytes": 16_u64 }
    }));
    ops.push(serde_json::json!({
        "kind": "alloc-buffer", "buf_id": "act_b",
        "desc": { "name": "act_b", "dtype": "f32", "shape": [2048_u64], "strides": [1_u64], "byte_offset": 0_u64, "max_bytes": 8192_u64, "align_bytes": 16_u64 }
    }));
    ops.push(serde_json::json!({
        "kind": "alloc-buffer", "buf_id": "wkv_state_24l",
        "desc": { "name": "wkv_state_24l", "dtype": "f32", "shape": [24_u64, 32_u64, 64_u64, 64_u64], "strides": [131072_u64, 4096_u64, 64_u64, 1_u64], "byte_offset": 0_u64, "max_bytes": 12582912_u64, "align_bytes": 16_u64 }
    }));
    ops.push(serde_json::json!({
        "kind": "alloc-buffer", "buf_id": "logits_vocab",
        "desc": { "name": "logits_vocab", "dtype": "f32", "shape": [65536_u64], "strides": [1_u64], "byte_offset": 0_u64, "max_bytes": 262144_u64, "align_bytes": 16_u64 }
    }));

    // 24 layers: each layer runs Wkv7Step (act_a -> act_b) + ChannelMix (act_b -> act_a) with
    // linear CudaHandle threading and move-only GpuFence completion capabilities.
    let mut h_idx = 0usize;
    for l in 0..24usize {
        let h_in = format!("gb10_h{h_idx}");
        h_idx += 1;
        let h_mid = format!("gb10_h{h_idx}");
        let f_wkv = format!("fence_wkv_l{l}");
        ops.push(serde_json::json!({
            "kind": "launch-async",
            "in_handle": h_in,
            "out_handle": h_mid,
            "fence_id": f_wkv,
            "op": "wkv7-step",
            "read_bufs": ["weights_bf16", "act_a"],
            "write_bufs": ["act_b", "wkv_state_24l"],
        }));
        ops.push(serde_json::json!({
            "kind": "await-fence",
            "fence_id": f_wkv,
        }));

        let h_out = format!("gb10_h{}", h_idx + 1);
        let f_ffn = format!("fence_ffn_l{l}");
        ops.push(serde_json::json!({
            "kind": "launch-async",
            "in_handle": h_mid,
            "out_handle": h_out,
            "fence_id": f_ffn,
            "op": "channel-mix",
            "read_bufs": ["weights_bf16", "act_b"],
            "write_bufs": ["act_a"],
        }));
        ops.push(serde_json::json!({
            "kind": "await-fence",
            "fence_id": f_ffn,
        }));
        h_idx += 1;
    }

    // lm_head -> logits_vocab -> await -> host read -> free all -> release linear CudaHandle
    let h_pre_lm = format!("gb10_h{h_idx}");
    h_idx += 1;
    let h_final = format!("gb10_h{h_idx}");
    ops.push(serde_json::json!({
        "kind": "launch-async",
        "in_handle": h_pre_lm,
        "out_handle": h_final,
        "fence_id": "fence_lm_head",
        "op": "lm-head-argmax-chunked",
        "read_bufs": ["weights_bf16", "act_a"],
        "write_bufs": ["logits_vocab"],
    }));
    ops.push(serde_json::json!({
        "kind": "await-fence",
        "fence_id": "fence_lm_head",
    }));
    ops.push(serde_json::json!({
        "kind": "host-read-buffer",
        "buf_id": "logits_vocab",
    }));
    for name in [
        "logits_vocab",
        "wkv_state_24l",
        "act_b",
        "act_a",
        "weights_bf16",
    ] {
        ops.push(serde_json::json!({
            "kind": "free-buffer",
            "buf_id": name,
        }));
    }
    ops.push(serde_json::json!({
        "kind": "release-handle",
        "handle_id": h_final,
    }));

    serde_json::json!({
        "mode": "verify-cuda-plan",
        "index_width": "i64",
        "ops": ops,
    })
    .to_string()
}

pub fn build_rwkv7_1b5_artifact() -> Rwkv71b5Artifact {
    let ptx_source = emit_rwkv7_1b5_ptx();
    let runner_c_source = emit_rwkv7_1b5_runner_c();
    let async_plan_json = emit_rwkv7_1b5_async_plan_json();
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    Rwkv71b5Artifact {
        model_name: "RWKV7-G1j-1.5B-20260831".into(),
        num_layers: 24,
        hidden_size: 2048,
        num_heads: 32,
        head_dim: 64,
        ffn_size: 8192,
        vocab_size: 65536,
        ptx_source,
        runner_c_source,
        async_plan_json,
        ptx_blake3,
        kernel_names: vec![
            "noble_bf16_embed_lookup".into(),
            "noble_layernorm_f32".into(),
            "noble_bf16_matvec".into(),
            "noble_token_shift_mix".into(),
            "noble_wkv7_g1j_step".into(),
            "noble_tanh_f32".into(),
            "noble_sigmoid_f32".into(),
            "noble_w_decay_from_raw".into(),
            "noble_add_bias_sigmoid".into(),
            "noble_lerp_v_first".into(),
            "noble_sqrelu_f32".into(),
            "noble_add_inplace_f32".into(),
            "noble_copy_f32".into(),
            "noble_argmax_f32".into(),
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_rwkv7_1b5_ptx_and_24_layer_async_plan() {
        let art = build_rwkv7_1b5_artifact();
        assert_eq!(art.num_layers, 24);
        assert_eq!(art.kernel_names.len(), 14);
        for k in &art.kernel_names {
            assert!(
                art.ptx_source.contains(&format!(".visible .entry {k}(")),
                "missing PTX kernel {k}"
            );
        }
        // Guard against PTX register shadowing bug (`%tid` shadows `%tid.x`)
        assert!(!art.ptx_source.contains("%tid,"));
        assert!(art.async_plan_json.contains("fence_ffn_l23"));
        assert!(art.async_plan_json.contains("lm-head-argmax-chunked"));
    }
}
