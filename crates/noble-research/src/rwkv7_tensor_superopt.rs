//! `GPU-HW-34`: Hardware Tensor-Core `mma.sync` BF16 1.5B RWKV-7 (`B=64`) +
//! Batched `B=16` Constrained `SSA-MASK-01` Neural Superoptimization on Live NVIDIA GB10 (reference GPU host).
//!
//! Extends the 17 pure Noble PTX 8.0 (`sm_80`) kernels from `lower_rwkv7_1b5_fast` with 3 new kernels:
//! - `noble_bf16_mma_b64`: Native BF16 Tensor Core `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`
//!   GEMM (`B_TILE=64, M_TILE=32, K_TILE=32`, 4 warps = 128 threads, bank-conflict-free 80B-strided
//!   shared memory, `cvt.rn.bf16x2.f32` on activation load, zero-unpack `ld.global.cs.v4.u32` on BF16
//!   weight load, coalesced `st.global.v2.f32` stores).
//! - `noble_apply_logit_mask_batched_f32`: Batched 2D GPU logit masking (`B` independent 65,536-vocab
//!   bitmasks applied in parallel in ONE kernel launch).
//! - `noble_argmax_batched_f32`: Batched GPU argmax across all `B` streams in ONE kernel launch.
//!
//! Zero `unsafe` in Noble-owned Rust (`#![forbid(unsafe_code)]`).

use serde::Serialize;

use crate::lower_rwkv7_1b5_fast::{build_rwkv7_1b5_fast_artifact, emit_rwkv7_1b5_fast_ptx};

pub const RWKV7_VOCAB_SIZE: usize = 65_536;
pub const RWKV7_MASK_WORDS_U32: usize = RWKV7_VOCAB_SIZE / 32;

fn ptx_f32(v: f32) -> String {
    format!("0f{:08x}", v.to_bits())
}

#[derive(Clone, Debug, Serialize)]
pub struct Rwkv7TensorSuperoptArtifact {
    pub schema: String,
    pub model_name: String,
    pub num_layers: usize,
    pub hidden_size: usize,
    pub num_heads: usize,
    pub head_dim: usize,
    pub ffn_size: usize,
    pub vocab_size: usize,
    pub mask_words_u32: usize,
    pub ptx_source: String,
    pub runner_c_source: String,
    pub ptx_blake3: String,
    pub runner_c_blake3: String,
    pub kernel_names: Vec<String>,
}

/// Emits kernel #18: `noble_bf16_mma_b64` — Hardware BF16 Tensor Core GEMM
/// `Y[B=64, M] = bf16(X[B=64, K]) @ W_bf16[M, K]^T` using PTX 8.0
/// `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`.
///
/// Tiling:
/// - CTA tile: `B_TILE = 64`, `M_TILE = 64`, `K_TILE = 32`, `blockDim.x = 256` (8 warps)
/// - Grid: `gridDim.x = B / 64`, `gridDim.y = (M + 63) / 64`
/// - Warp tile: 2x4 grid of warps -> each warp computes a `32 x 16` tile (2 `m16` x 2 `n8` = 4 MMAs
///   per `k=16` sub-tile, 8 MMAs per `K_TILE=32`, 16 FP32 accumulators/thread).
/// - Shared memory: `sX[64][20 u32]` (5,120 B) + `sW[64][20 u32]` (5,120 B) = 10 KB,
///   20-u32 (80B) row stride eliminates all 32-bank shared memory conflicts on MMA fragment loads.
pub fn emit_bf16_mma_b64_ptx_kernel() -> String {
    let f_zero = ptx_f32(0.0_f32);
    format!(
        r#"
// 18. Hardware Tensor-Core BF16 GEMM (B_TILE=64, M_TILE=64, K_TILE=32, 8 warps = 256 threads)
// Computes Y[B, M] = bf16(X[B, K]) @ W_bf16[M, K]^T using mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32.
// Launch: gridDim.x = B / 64, gridDim.y = (M + 63) / 64, blockDim.x = 256
.visible .entry noble_bf16_mma_b64(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .u32 sX[1280]; // 64 rows x 20 u32 (16 active u32 = 32 bf16 + 4 pad, 80B/row)
    .shared .align 16 .u32 sW[1280]; // 64 rows x 20 u32 (16 active u32 = 32 bf16 + 4 pad, 80B/row)

    .reg .pred %p<6>;
    .reg .u32 %lin_tid, %r_bx_cta, %r_by_cta, %r_b0, %r_m0, %r_M, %r_K, %r_B;
    .reg .u32 %r_wid, %r_lane, %r_grp, %r_tin, %r_wb, %r_wmt;
    .reg .u32 %r_bx, %r_kxg, %r_kx, %r_kxu, %r_wm, %r_wkg, %r_wkb, %r_wku;
    .reg .u32 %r_row, %r_b, %r_col, %r_col8, %r_k0, %r_tmp;
    .reg .b32 %bu0, %bu1, %bu2, %bu3;
    .reg .b32 %a00, %a01, %a02, %a03, %a10, %a11, %a12, %a13;
    .reg .b32 %b00, %b01, %b10, %b11;
    .reg .u64 %rd_W, %rd_X, %rd_Y, %rd_sX, %rd_sW, %rd_sxp, %rd_swp;
    .reg .u64 %rd_xptr, %rd_xt, %rd_xstr32, %rd_wptr, %rd_sx_a, %rd_sw_b;
    .reg .u64 %rd_yptr, %rd_M32, %rd_off, %rd_tmp;
    .reg .f32 %fx0, %fx1, %fx2, %fx3;
    .reg .f32 %d<16>;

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

    // Warp / lane coordinates: 2x4 warp grid (wb in [0,32], wmt in [0,16,32,48])
    shr.u32 %r_wid, %lin_tid, 5;      // 0..7
    and.b32 %r_lane, %lin_tid, 31;    // 0..31
    shr.u32 %r_grp, %r_lane, 2;       // 0..7
    and.b32 %r_tin, %r_lane, 3;       // 0..3
    shr.u32 %r_wb, %r_wid, 2;
    shl.b32 %r_wb, %r_wb, 5;          // 0 or 32
    and.b32 %r_wmt, %r_wid, 3;
    shl.b32 %r_wmt, %r_wmt, 4;        // 0, 16, 32, or 48

    // Global X load setup: bx = lin_tid >> 3 (0..31), kxg = lin_tid & 7 (0..7)
    // 2 passes of +32 rows cover 64x32 FP32 -> convert via cvt.rn.bf16x2.f32 -> sX[64][20 u32]
    shr.u32 %r_bx, %lin_tid, 3;
    and.b32 %r_kxg, %lin_tid, 7;
    shl.b32 %r_kx, %r_kxg, 2;         // float col 0,4,8,...,28
    shl.b32 %r_kxu, %r_kxg, 1;        // u32 col 0,2,4,...,14

    add.u32 %r_b, %r_b0, %r_bx;
    mul.wide.u32 %rd_off, %r_b, %r_K;
    cvt.u64.u32 %rd_tmp, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr, %rd_X, %rd_off;
    mul.wide.u32 %rd_xstr32, %r_K, 128; // 32 rows * K * 4 bytes

    mad.lo.u32 %r_tmp, %r_bx, 20, %r_kxu;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp, %rd_sX, %rd_off;

    // Global W load setup: wm = lin_tid >> 2 (0..63), wkg = lin_tid & 3 (0..3)
    // 1 pass: 256 threads x 1 ld.global.cs.v4.b32 = 64x32 BF16 directly into sW[64][20 u32]
    shr.u32 %r_wm, %lin_tid, 2;
    and.b32 %r_wkg, %lin_tid, 3;
    shl.b32 %r_wkb, %r_wkg, 3;        // bf16 col 0,8,16,24
    shl.b32 %r_wku, %r_wkg, 2;        // u32 col 0,4,8,12
    add.u32 %r_row, %r_m0, %r_wm;
    setp.lt.u32 %p1, %r_row, %r_M;

    mul.wide.u32 %rd_off, %r_row, %r_K;
    cvt.u64.u32 %rd_tmp, %r_wkb;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_wptr, %rd_W, %rd_off;

    mad.lo.u32 %r_tmp, %r_wm, 20, %r_wku;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_swp, %rd_sW, %rd_off;

    // Precompute bank-conflict-free MMA shared-memory read base pointers
    add.u32 %r_tmp, %r_wb, %r_grp;
    mad.lo.u32 %r_tmp, %r_tmp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sx_a, %rd_sX, %rd_off;

    add.u32 %r_tmp, %r_wmt, %r_grp;
    mad.lo.u32 %r_tmp, %r_tmp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sw_b, %rd_sW, %rd_off;

    // Zero 16 FP32 accumulators (4 m16n8 tiles per warp)
    mov.f32 %d0,  {f_zero}; mov.f32 %d1,  {f_zero}; mov.f32 %d2,  {f_zero}; mov.f32 %d3,  {f_zero};
    mov.f32 %d4,  {f_zero}; mov.f32 %d5,  {f_zero}; mov.f32 %d6,  {f_zero}; mov.f32 %d7,  {f_zero};
    mov.f32 %d8,  {f_zero}; mov.f32 %d9,  {f_zero}; mov.f32 %d10, {f_zero}; mov.f32 %d11, {f_zero};
    mov.f32 %d12, {f_zero}; mov.f32 %d13, {f_zero}; mov.f32 %d14, {f_zero}; mov.f32 %d15, {f_zero};

    mov.u32 %r_k0, 0;
L_mma_kloop:
    setp.ge.u32 %p2, %r_k0, %r_K;
    @%p2 bra L_mma_store;

    // Load X (64x32 FP32 -> BF16x2 in sX in 2 passes): cvt.rn.bf16x2.f32 d, hi_f32, lo_f32
    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr];
    cvt.rn.bf16x2.f32 %bu0, %fx1, %fx0;
    cvt.rn.bf16x2.f32 %bu1, %fx3, %fx2;
    st.shared.v2.b32 [%rd_sxp], {{%bu0, %bu1}};

    add.u64 %rd_xt, %rd_xptr, %rd_xstr32;
    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xt];
    cvt.rn.bf16x2.f32 %bu0, %fx1, %fx0;
    cvt.rn.bf16x2.f32 %bu1, %fx3, %fx2;
    st.shared.v2.b32 [%rd_sxp + 2560], {{%bu0, %bu1}};

    // Load W (64x32 BF16 directly as packed .b32 pairs, zero F32 unpacking!)
    mov.b32 %bu0, 0; mov.b32 %bu1, 0; mov.b32 %bu2, 0; mov.b32 %bu3, 0;
    @%p1 ld.global.cs.v4.b32 {{%bu0, %bu1, %bu2, %bu3}}, [%rd_wptr];
    st.shared.v4.b32 [%rd_swp], {{%bu0, %bu1, %bu2, %bu3}};

    bar.sync 0;

    // --- K sub-tile 0 (k = 0..15): 4 hardware BF16 Tensor Core MMAs ---
    ld.shared.b32 %a00, [%rd_sx_a];
    ld.shared.b32 %a01, [%rd_sx_a + 640];
    ld.shared.b32 %a02, [%rd_sx_a + 16];
    ld.shared.b32 %a03, [%rd_sx_a + 656];

    ld.shared.b32 %a10, [%rd_sx_a + 1280];
    ld.shared.b32 %a11, [%rd_sx_a + 1920];
    ld.shared.b32 %a12, [%rd_sx_a + 1296];
    ld.shared.b32 %a13, [%rd_sx_a + 1936];

    ld.shared.b32 %b00, [%rd_sw_b];
    ld.shared.b32 %b01, [%rd_sw_b + 16];
    ld.shared.b32 %b10, [%rd_sw_b + 640];
    ld.shared.b32 %b11, [%rd_sw_b + 656];

    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d0, %d1, %d2, %d3}},
        {{%a00, %a01, %a02, %a03}},
        {{%b00, %b01}},
        {{%d0, %d1, %d2, %d3}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d4, %d5, %d6, %d7}},
        {{%a00, %a01, %a02, %a03}},
        {{%b10, %b11}},
        {{%d4, %d5, %d6, %d7}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d8, %d9, %d10, %d11}},
        {{%a10, %a11, %a12, %a13}},
        {{%b00, %b01}},
        {{%d8, %d9, %d10, %d11}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d12, %d13, %d14, %d15}},
        {{%a10, %a11, %a12, %a13}},
        {{%b10, %b11}},
        {{%d12, %d13, %d14, %d15}};

    // --- K sub-tile 1 (k = 16..31): 4 hardware BF16 Tensor Core MMAs ---
    ld.shared.b32 %a00, [%rd_sx_a + 32];
    ld.shared.b32 %a01, [%rd_sx_a + 672];
    ld.shared.b32 %a02, [%rd_sx_a + 48];
    ld.shared.b32 %a03, [%rd_sx_a + 688];

    ld.shared.b32 %a10, [%rd_sx_a + 1312];
    ld.shared.b32 %a11, [%rd_sx_a + 1952];
    ld.shared.b32 %a12, [%rd_sx_a + 1328];
    ld.shared.b32 %a13, [%rd_sx_a + 1968];

    ld.shared.b32 %b00, [%rd_sw_b + 32];
    ld.shared.b32 %b01, [%rd_sw_b + 48];
    ld.shared.b32 %b10, [%rd_sw_b + 672];
    ld.shared.b32 %b11, [%rd_sw_b + 688];

    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d0, %d1, %d2, %d3}},
        {{%a00, %a01, %a02, %a03}},
        {{%b00, %b01}},
        {{%d0, %d1, %d2, %d3}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d4, %d5, %d6, %d7}},
        {{%a00, %a01, %a02, %a03}},
        {{%b10, %b11}},
        {{%d4, %d5, %d6, %d7}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d8, %d9, %d10, %d11}},
        {{%a10, %a11, %a12, %a13}},
        {{%b00, %b01}},
        {{%d8, %d9, %d10, %d11}};
    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {{%d12, %d13, %d14, %d15}},
        {{%a10, %a11, %a12, %a13}},
        {{%b10, %b11}},
        {{%d12, %d13, %d14, %d15}};

    bar.sync 0;

    add.u64 %rd_xptr, %rd_xptr, 128; // +32 floats
    add.u64 %rd_wptr, %rd_wptr, 64;  // +32 bf16
    add.u32 %r_k0, %r_k0, 32;
    bra L_mma_kloop;

L_mma_store:
    // Store coalesced pairs to Y[B, M]: row = b0 + wb + grp (+0,+8,+16,+24), col = m0 + wmt + tin*2 (+0,+8)
    add.u32 %r_b, %r_b0, %r_wb;
    add.u32 %r_b, %r_b, %r_grp;

    shl.b32 %r_col, %r_tin, 1;
    add.u32 %r_col, %r_col, %r_wmt;
    add.u32 %r_col, %r_col, %r_m0;
    add.u32 %r_col8, %r_col, 8;

    setp.lt.u32 %p3, %r_col, %r_M;
    setp.lt.u32 %p4, %r_col8, %r_M;

    mul.wide.u32 %rd_off, %r_b, %r_M;
    cvt.u64.u32 %rd_tmp, %r_col;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_yptr, %rd_Y, %rd_off;
    mul.wide.u32 %rd_M32, %r_M, 32; // +8 rows * M * 4 bytes

    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d0,  %d1}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d4,  %d5}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M32;
    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d2,  %d3}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d6,  %d7}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M32;
    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d8,  %d9}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d12, %d13}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M32;
    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d10, %d11}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d14, %d15}};
    ret;
}}
"#,
        f_zero = f_zero
    )
}

/// Emits kernel #19: `noble_apply_logit_mask_batched_f32` and kernel #20: `noble_argmax_batched_f32`.
///
/// - `noble_apply_logit_mask_batched_f32(float* logits_B_V, const uint32_t* masks_B_words, uint32_t B, uint32_t vocab_size)`:
///   Launch with `gridDim.x = (vocab_size + 255) / 256, gridDim.y = B, blockDim.x = 256`.
///   Applies `B` independent `vocab_size`-bit allow masks in parallel in ONE launch, writing `-1e30f`
///   to every disallowed logit across all `B` streams.
/// - `noble_argmax_batched_f32(const float* logits_B_V, uint32_t B, uint32_t vocab_size, uint32_t* out_idx, float* out_val)`:
///   Launch with `gridDim.x = B, blockDim.x = 256`.
pub fn emit_batched_mask_and_argmax_ptx_kernels() -> String {
    let f_neg_inf = ptx_f32(-1e30_f32);
    format!(
        r#"
// 19. Batched 2D GPU Logit Bitmask Kernel (`SSA-MASK-01` x B concurrent agents in ONE launch!)
// Applies B independent 65,536-vocab allow bitmasks directly on GB10 VRAM.
// Launch: gridDim.x = (vocab_size + 255) / 256, gridDim.y = B, blockDim.x = 256
.visible .entry noble_apply_logit_mask_batched_f32(
    .param .u64 p_logits,
    .param .u64 p_masks,
    .param .u32 p_B,
    .param .u32 p_vocab_size
) {{
    .reg .pred %p<4>;
    .reg .u32 %r_cta, %r_ntid, %lin_tid, %r_b, %r_B, %r_V, %r_v;
    .reg .u32 %r_words_per_row, %r_widx, %r_bit_idx, %r_word, %r_bit;
    .reg .u64 %rd_logits, %rd_masks, %rd_off, %rd_tmp, %rd_ptr;
    .reg .f32 %f_neg_inf;

    ld.param.u64 %rd_logits, [p_logits];
    ld.param.u64 %rd_masks, [p_masks];
    ld.param.u32 %r_B, [p_B];
    ld.param.u32 %r_V, [p_vocab_size];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.y;

    setp.ge.u32 %p1, %r_b, %r_B;
    @%p1 bra L_bmask_done;
    mad.lo.u32 %r_v, %r_cta, %r_ntid, %lin_tid;
    setp.ge.u32 %p2, %r_v, %r_V;
    @%p2 bra L_bmask_done;

    // words_per_row = (vocab_size + 31) >> 5
    add.u32 %r_words_per_row, %r_V, 31;
    shr.u32 %r_words_per_row, %r_words_per_row, 5;

    shr.u32 %r_widx, %r_v, 5;
    and.b32 %r_bit_idx, %r_v, 31;

    mul.wide.u32 %rd_off, %r_b, %r_words_per_row;
    cvt.u64.u32 %rd_tmp, %r_widx;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_ptr, %rd_masks, %rd_off;
    ld.global.u32 %r_word, [%rd_ptr];

    shr.u32 %r_word, %r_word, %r_bit_idx;
    and.b32 %r_bit, %r_word, 1;
    setp.ne.u32 %p3, %r_bit, 0;
    @%p3 bra L_bmask_done;

    mov.f32 %f_neg_inf, {f_neg_inf};
    mul.wide.u32 %rd_off, %r_b, %r_V;
    cvt.u64.u32 %rd_tmp, %r_v;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_ptr, %rd_logits, %rd_off;
    st.global.f32 [%rd_ptr], %f_neg_inf;
L_bmask_done:
    ret;
}}

// 20. Batched GPU Argmax across B independent vocab rows in ONE launch
// Launch: gridDim.x = B, blockDim.x = 256
.visible .entry noble_argmax_batched_f32(
    .param .u64 p_logits,
    .param .u32 p_B,
    .param .u32 p_V,
    .param .u64 p_out_idx,
    .param .u64 p_out_val
) {{
    .shared .align 8 .f32 sval[256];
    .shared .align 8 .u32 sidx[256];
    .reg .pred %p<6>;
    .reg .u32 %lin_tid, %r_b, %r_B, %r_i, %r_V, %r_best, %r_s, %r_part, %r_oidx;
    .reg .u64 %rd_l, %rd_oi, %rd_ov, %rd_boff, %rd_off, %rd_ptr, %rd_sv, %rd_si, %rd_spv, %rd_spi, %rd_spv2, %rd_spi2;
    .reg .f32 %f_best, %f_v, %f_other;

    ld.param.u64 %rd_l, [p_logits];
    ld.param.u32 %r_B, [p_B];
    ld.param.u32 %r_V, [p_V];
    ld.param.u64 %rd_oi, [p_out_idx];
    ld.param.u64 %rd_ov, [p_out_val];

    mov.u32 %lin_tid, %tid.x;
    mov.u32 %r_b, %ctaid.x;
    setp.ge.u32 %p5, %r_b, %r_B;
    @%p5 bra L_ab_done;

    mul.wide.u32 %rd_boff, %r_b, %r_V;
    shl.b64 %rd_boff, %rd_boff, 2;
    add.u64 %rd_l, %rd_l, %rd_boff;

    mov.f32 %f_best, {f_neg_inf};
    mov.u32 %r_best, 0;
    mov.u32 %r_i, %lin_tid;
L_ab_loop:
    setp.ge.u32 %p1, %r_i, %r_V;
    @%p1 bra L_ab_red;
    mul.wide.u32 %rd_off, %r_i, 4;
    add.u64 %rd_ptr, %rd_l, %rd_off;
    ld.global.f32 %f_v, [%rd_ptr];
    setp.gt.f32 %p2, %f_v, %f_best;
    @!%p2 bra L_ab_next;
    mov.f32 %f_best, %f_v;
    mov.u32 %r_best, %r_i;
L_ab_next:
    add.u32 %r_i, %r_i, 256;
    bra L_ab_loop;

L_ab_red:
    mov.u64 %rd_sv, sval;
    mov.u64 %rd_si, sidx;
    mul.wide.u32 %rd_off, %lin_tid, 4;
    add.u64 %rd_spv, %rd_sv, %rd_off;
    add.u64 %rd_spi, %rd_si, %rd_off;
    st.shared.f32 [%rd_spv], %f_best;
    st.shared.u32 [%rd_spi], %r_best;
    bar.sync 0;

    mov.u32 %r_s, 128;
L_ab_tree:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_ab_out;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_ab_tskip;
    add.u32 %r_part, %lin_tid, %r_s;
    mul.wide.u32 %rd_off, %r_part, 4;
    add.u64 %rd_spv2, %rd_sv, %rd_off;
    add.u64 %rd_spi2, %rd_si, %rd_off;
    ld.shared.f32 %f_v, [%rd_spv];
    ld.shared.f32 %f_other, [%rd_spv2];
    setp.gt.f32 %p3, %f_other, %f_v;
    @!%p3 bra L_ab_tskip;
    ld.shared.u32 %r_oidx, [%rd_spi2];
    st.shared.f32 [%rd_spv], %f_other;
    st.shared.u32 [%rd_spi], %r_oidx;
L_ab_tskip:
    bar.sync 0;
    shr.u32 %r_s, %r_s, 1;
    bra L_ab_tree;

L_ab_out:
    setp.ne.u32 %p4, %lin_tid, 0;
    @%p4 bra L_ab_done;
    ld.shared.f32 %f_best, [%rd_sv];
    ld.shared.u32 %r_best, [%rd_si];
    mul.wide.u32 %rd_off, %r_b, 4;
    add.u64 %rd_ptr, %rd_oi, %rd_off; st.global.u32 [%rd_ptr], %r_best;
    add.u64 %rd_ptr, %rd_ov, %rd_off; st.global.f32 [%rd_ptr], %f_best;
L_ab_done:
    ret;
}}
"#,
        f_neg_inf = f_neg_inf
    )
}

/// Emits the full 20-kernel Noble PTX 8.0 (`sm_80`) module for `GPU-HW-34`.
pub fn emit_rwkv7_tensor_superopt_ptx() -> String {
    let mut ptx = emit_rwkv7_1b5_fast_ptx();
    ptx.push_str(&emit_bf16_mma_b64_ptx_kernel());
    ptx.push_str(&emit_batched_mask_and_argmax_ptx_kernels());
    ptx
}

/// Emits the unified CUDA Driver API (`dlopen libcuda.so`) runner `rwkv7_tensor_superopt_runner.c`
/// that loads the 3.05 GB BF16 `RWKV7-G1j-1.5B-20260831/model.safetensors` ONCE onto NVIDIA GB10
/// and serves both Part A (head-to-head `B=64` Tensor Core `mma.sync` vs FP32-unpacked `B=64` +
/// `B=1` baseline + step-0 CPU FP32 65,536-logit parity) and Part B (batched `B=16` constrained
/// `SSA-MASK-01` interactive decoding with one-launch 2D GPU logit bitmasking).
pub fn emit_rwkv7_tensor_superopt_runner_c() -> String {
    r#"// Unified Noble-emitted CUDA Driver API runner for GPU-HW-34:
// Part A: Hardware Tensor-Core BF16 `mma.sync.aligned.m16n8k16` (`noble_bf16_mma_b64`) head-to-head
//         against FP32-unpacked `noble_bf16_gemm_b64` on real 3.05 GB 1.5B RWKV-7 (NVIDIA GB10).
// Part B: Batched `B=16` concurrent constrained `SSA-MASK-01` decoding via ONE-launch 2D GPU bitmask
//         `noble_apply_logit_mask_batched_f32` + `noble_argmax_batched_f32`.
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
#define MASK_WORDS (VOCAB_SIZE / 32)
#define W_LORA_DIM 96
#define A_LORA_DIM 96
#define V_LORA_DIM 64
#define G_LORA_DIM 256
#define MAX_B 64
#define B16_N 16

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

static inline uint16_t f32_to_bf16_rn(float f) {
    uint32_t bits = 0;
    memcpy(&bits, &f, 4);
    uint32_t lsb = (bits >> 16) & 1u;
    uint32_t rounding_bias = 0x7fffu + lsb;
    bits += rounding_bias;
    return (uint16_t)(bits >> 16);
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
    fn_cuMemAlloc cuMemAlloc;
    fn_cuMemFree cuMemFree;
    fn_cuMemsetD8 cuMemsetD8;
    fn_cuMemcpyHtoD cuMemcpyHtoD;
    fn_cuMemcpyDtoH cuMemcpyDtoH;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuCtxSynchronize cuCtxSynchronize;

    CUfunction k_emb, k_ln, k_mv_vec8, k_mv_b16, k_mv_b64, k_mma_b64;
    CUfunction k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp;
    CUfunction k_mask_batched, k_argmax_batched;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs layers[NUM_LAYERS];

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_mask_bits, d_tok_hist, d_val_hist;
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

static void cpu_matvec(const uint16_t* W, const float* x, float* y, int rows, int cols, int bf16_act) {
    for (int r = 0; r < rows; ++r) {
        const uint16_t* row = W + (size_t)r * (size_t)cols;
        float acc = 0.0f;
        for (int c = 0; c < cols; ++c) {
            float xv = bf16_act ? bf16_to_f32(f32_to_bf16_rn(x[c])) : x[c];
            acc += bf16_to_f32(row[c]) * xv;
        }
        y[r] = acc;
    }
}

static void cpu_mix(const float* xn, const float* sh, const uint16_t* xm, float* out, int C) {
    for (int i = 0; i < C; ++i) out[i] = xn[i] + (sh[i] - xn[i]) * bf16_to_f32(xm[i]);
}

static void run_cpu_step0(const SafeTensors* st, uint32_t token, float* logits_out, int bf16_act) {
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
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, r, C_DIM, C_DIM, bf16_act);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, k, C_DIM, C_DIM, bf16_act);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, v, C_DIM, C_DIM, bf16_act);
        if (L == 0) {
            memcpy(v_first, v, sizeof(v_first));
        } else {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, V_LORA_DIM, C_DIM, bf16_act);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, o, C_DIM, V_LORA_DIM, bf16_act);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L); const uint16_t* vb = host_tensor(st, n);
            for (int i = 0; i < C_DIM; ++i) {
                float vg = 1.0f / (1.0f + expf(-(o[i] + bf16_to_f32(vb[i]))));
                v[i] = v[i] + (v_first[i] - v[i]) * vg;
            }
        }

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, W_LORA_DIM, C_DIM, bf16_act);
        for (int i = 0; i < W_LORA_DIM; ++i) tmp256[i] = tanhf(tmp256[i]);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, w, C_DIM, W_LORA_DIM, bf16_act);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L); const uint16_t* wb = host_tensor(st, n);
        for (int i = 0; i < C_DIM; ++i) w[i] = -0.60653067f / (1.0f + expf(-(w[i] + bf16_to_f32(wb[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, A_LORA_DIM, C_DIM, bf16_act);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, a, C_DIM, A_LORA_DIM, bf16_act);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L); const uint16_t* ab = host_tensor(st, n);
        for (int i = 0; i < C_DIM; ++i) a[i] = 1.0f / (1.0f + expf(-(a[i] + bf16_to_f32(ab[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, tmp256, G_LORA_DIM, C_DIM, bf16_act);
        for (int i = 0; i < G_LORA_DIM; ++i) tmp256[i] = 1.0f / (1.0f + expf(-tmp256[i]));
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); cpu_matvec(host_tensor(st, n), tmp256, g, C_DIM, G_LORA_DIM, bf16_act);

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
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); cpu_matvec(host_tensor(st, n), o, out_vec, C_DIM, C_DIM, bf16_act);
        for (int i = 0; i < C_DIM; ++i) x[i] += out_vec[i];

        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); const uint16_t* fnw = host_tensor(st, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   const uint16_t* fnb = host_tensor(st, n);
        cpu_layernorm(x, fnw, fnb, xn, C_DIM, 1e-5f);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(st, n), xm_buf, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L); cpu_matvec(host_tensor(st, n), xm_buf, ffn_u, FFN_DIM, C_DIM, bf16_act);
        for (int i = 0; i < FFN_DIM; ++i) { float u = ffn_u[i] > 0.0f ? ffn_u[i] : 0.0f; ffn_u[i] = u * u; }
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); cpu_matvec(host_tensor(st, n), ffn_u, out_vec, C_DIM, FFN_DIM, bf16_act);
        for (int i = 0; i < C_DIM; ++i) x[i] += out_vec[i];
    }

    cpu_layernorm(x, host_tensor(st, "model.norm.weight"), host_tensor(st, "model.norm.bias"), xn, C_DIM, 1e-5f);
    cpu_matvec(host_tensor(st, "lm_head.weight"), xn, logits_out, VOCAB_SIZE, C_DIM, bf16_act);
}

// mode: 1 = vec128 B=1, 2 = batched B=16, 3 = FP32-unpacked B=64, 4 = Tensor-Core mma.sync BF16 B=64
static void launch_matmul(const GpuEngine* e, int mode, int B, CUdeviceptr W, CUdeviceptr X, CUdeviceptr Y, uint32_t rows, uint32_t cols) {
    if (mode == 1) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_vec8, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 2) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 15u) / 16u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b16, gx, gy, 1, 64, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 3) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
}

static void run_step_gpu(const GpuEngine* e, int mode, int B, CUdeviceptr d_in_toks, int compute_logits, int run_argmax, CUdeviceptr d_out_toks, CUdeviceptr d_out_vals) {
    uint32_t uC = C_DIM, uV = VOCAB_SIZE, uB = (uint32_t)B;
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

    {
        CUdeviceptr d_emb = e->d_emb, d_x = e->d_x;
        void* a[] = { &d_emb, &d_in_toks, &d_x, &uC };
        CHECK_CU(e->cuLaunchKernel(e->k_emb, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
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

        { CUdeviceptr nw = lp->attn_norm_w, nb = lp->attn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->x_r; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->r_proj, d_xm, d_r, C_DIM, C_DIM);

        { CUdeviceptr xm = lp->x_k; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->k_proj, d_xm, d_k, C_DIM, C_DIM);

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

        { CUdeviceptr xm = lp->x_w; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l0, d_xm, d_lora, W_LORA_DIM, C_DIM);
        { void* a[] = { &d_lora, &nBW }; CHECK_CU(e->cuLaunchKernel(e->k_tanh, gBW, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l2, d_lora, d_w, C_DIM, W_LORA_DIM);
        { CUdeviceptr wb = lp->w_b2; void* a[] = { &d_w, &wb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_wd, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_a; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->a_l0, d_xm, d_lora, A_LORA_DIM, C_DIM);
        launch_matmul(e, mode, B, lp->a_l2, d_lora, d_a, C_DIM, A_LORA_DIM);
        { CUdeviceptr ab = lp->a_b2; void* a[] = { &d_a, &ab, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_g; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l0, d_xm, d_lora, G_LORA_DIM, C_DIM);
        { void* a[] = { &d_lora, &nBG }; CHECK_CU(e->cuLaunchKernel(e->k_sig, gBG, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l2, d_lora, d_g, C_DIM, G_LORA_DIM);

        { void* a[] = { &d_ash, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        {
            CUdeviceptr kk = lp->k_k, ka = lp->k_a, rk = lp->r_k, gnw = lp->gn_w, gnb = lp->gn_b;
            void* a[] = { &d_r, &d_k, &d_v, &d_w, &d_a, &d_g, &kk, &ka, &rk, &gnw, &gnb, &d_HL, &d_o };
            CHECK_CU(e->cuLaunchKernel(e->k_wkv7, N_HEADS, uBu, 1, HEAD_DIM, 1, 1, 0, NULL, a, NULL));
        }

        launch_matmul(e, mode, B, lp->o_proj, d_o, d_out, C_DIM, C_DIM);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr nw = lp->ffn_norm_w, nb = lp->ffn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->ffn_xk; void* a[] = { &d_xn, &d_fsh, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &d_fsh, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_key, d_xm, d_ffnu, FFN_DIM, C_DIM);
        { void* a[] = { &d_ffnu, &nBF }; CHECK_CU(e->cuLaunchKernel(e->k_sqrelu, gBF, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_val, d_ffnu, d_out, C_DIM, FFN_DIM);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
    }

    if (compute_logits) {
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, nw = e->d_norm_w, nb = e->d_norm_b, d_l = e->d_logits;
        { void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, e->d_lm_head, d_xn, d_l, VOCAB_SIZE, C_DIM);
        if (run_argmax) {
            void* a[] = { &d_l, &uB, &uV, &d_out_toks, &d_out_vals };
            CHECK_CU(e->cuLaunchKernel(e->k_argmax_batched, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
    }
}

static void reset_state(const GpuEngine* e, int B) {
    CHECK_CU(e->cuMemsetD8(e->d_att_shift, 0, (size_t)NUM_LAYERS * B * C_DIM * 4));
    CHECK_CU(e->cuMemsetD8(e->d_ffn_shift, 0, (size_t)NUM_LAYERS * B * C_DIM * 4));
    CHECK_CU(e->cuMemsetD8(e->d_H, 0, (size_t)NUM_LAYERS * B * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
}

static void print_u32_arr(const uint32_t* arr, int n) {
    putchar('[');
    for (int i = 0; i < n; ++i) { if (i) putchar(','); printf("%u", arr[i]); }
    putchar(']');
}

static void print_f32_arr(const float* arr, int n) {
    putchar('[');
    for (int i = 0; i < n; ++i) { if (i) putchar(','); printf("%.4f", arr[i]); }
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

static void run_selftest_mma(const GpuEngine* e) {
    // Test asymmetric non-64-aligned M=96, K=64, B=64 to verify cvt.rn.bf16x2.f32 hi/lo order,
    // mma.sync.aligned.m16n8k16 register mapping, warp tiling, and M-tail predication.
    const uint32_t B = 64, M = 96, K = 64;
    float* h_X = (float*)malloc((size_t)B * K * 4);
    uint16_t* h_W = (uint16_t*)malloc((size_t)M * K * 2);
    float* h_Y = (float*)calloc((size_t)B * M, 4);

    for (uint32_t b = 0; b < B; ++b) {
        for (uint32_t k = 0; k < K; ++k) {
            int s = (int)(((b * 13 + k * 7 + (k & 1) * 19) % 31) - 15);
            h_X[b * K + k] = (float)s * 0.125f;
        }
    }
    for (uint32_t m = 0; m < M; ++m) {
        for (uint32_t k = 0; k < K; ++k) {
            int s = (int)(((m * 11 + k * 5 + (m & 1) * 13) % 29) - 14);
            h_W[m * K + k] = f32_to_bf16_rn((float)s * 0.125f);
        }
    }

    CUdeviceptr d_W, d_X, d_Y;
    CHECK_CU(e->cuMemAlloc(&d_W, (size_t)M * K * 2));
    CHECK_CU(e->cuMemAlloc(&d_X, (size_t)B * K * 4));
    CHECK_CU(e->cuMemAlloc(&d_Y, (size_t)B * M * 4));
    CHECK_CU(e->cuMemcpyHtoD(d_W, h_W, (size_t)M * K * 2));
    CHECK_CU(e->cuMemcpyHtoD(d_X, h_X, (size_t)B * K * 4));

    launch_matmul(e, 4, (int)B, d_W, d_X, d_Y, M, K);
    CHECK_CU(e->cuCtxSynchronize());
    CHECK_CU(e->cuMemcpyDtoH(h_Y, d_Y, (size_t)B * M * 4));

    double max_err = 0.0;
    int nonfinite_count = 0;
    for (uint32_t b = 0; b < B; ++b) {
        for (uint32_t m = 0; m < M; ++m) {
            double ref = 0.0;
            for (uint32_t k = 0; k < K; ++k) {
                float xb = bf16_to_f32(f32_to_bf16_rn(h_X[b * K + k]));
                float wb = bf16_to_f32(h_W[m * K + k]);
                ref += (double)xb * (double)wb;
            }
            double got = (double)h_Y[b * M + m];
            double err = fabs(got - ref);
            if (!isfinite(got) || !isfinite(ref) || !isfinite(err)) {
                nonfinite_count++;
            } else if (err > max_err) {
                max_err = err;
            }
        }
    }

    CHECK_CU(e->cuMemFree(d_W));
    CHECK_CU(e->cuMemFree(d_X));
    CHECK_CU(e->cuMemFree(d_Y));
    free(h_X); free(h_W); free(h_Y);

    if (nonfinite_count > 0 || !isfinite(max_err)) {
        printf("{\"event\":\"selftest_mma\",\"passed\":false,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\",\"nonfinite_count\":%d,\"B\":%u,\"M\":%u,\"K\":%u}\n",
               nonfinite_count, B, M, K);
        fflush(stdout);
        exit(1);
    }
    printf("{\"event\":\"selftest_mma\",\"passed\":%s,\"B\":%u,\"M\":%u,\"K\":%u,\"max_abs_err\":%.6e}\n",
           (max_err < 1e-4) ? "true" : "false", B, M, K, max_err);
    fflush(stdout);
}

static void run_selftest_mask_batch(const GpuEngine* e) {
    const uint32_t B = B16_N, V = VOCAB_SIZE;
    float* h_l = (float*)malloc((size_t)B * V * 4);
    uint32_t* h_m = (uint32_t*)calloc((size_t)B * MASK_WORDS, 4);
    uint32_t expected[B16_N];

    for (uint32_t b = 0; b < B; ++b) {
        for (uint32_t v = 0; v < V; ++v) h_l[(size_t)b * V + v] = -5.0f;
        uint32_t decoy = 1000u + b * 37u;
        uint32_t win = 200u + b * 113u;
        uint32_t runner_up = 50000u + b * 7u;
        h_l[(size_t)b * V + decoy] = 99.0f;
        h_l[(size_t)b * V + win] = 7.5f + (float)b * 0.1f;
        h_l[(size_t)b * V + runner_up] = 3.0f;
        h_m[(size_t)b * MASK_WORDS + (win >> 5)] |= 1u << (win & 31);
        h_m[(size_t)b * MASK_WORDS + (runner_up >> 5)] |= 1u << (runner_up & 31);
        expected[b] = win;
    }

    CHECK_CU(e->cuMemcpyHtoD(e->d_logits, h_l, (size_t)B * V * 4));
    CHECK_CU(e->cuMemcpyHtoD(e->d_mask_bits, h_m, (size_t)B * MASK_WORDS * 4));

    CUdeviceptr d_l = e->d_logits, d_m = e->d_mask_bits;
    uint32_t uB = B, uV = V;
    double tm0 = now_ms();
    {
        void* a[] = { &d_l, &d_m, &uB, &uV };
        CHECK_CU(e->cuLaunchKernel(e->k_mask_batched, (V + 255u) / 256u, B, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
    CUdeviceptr d_oi = e->d_tok_hist, d_ov = e->d_val_hist;
    {
        void* a[] = { &d_l, &uB, &uV, &d_oi, &d_ov };
        CHECK_CU(e->cuLaunchKernel(e->k_argmax_batched, B, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
    CHECK_CU(e->cuCtxSynchronize());
    double elapsed_us = (now_ms() - tm0) * 1000.0;

    uint32_t got_i[B16_N];
    float got_v[B16_N];
    CHECK_CU(e->cuMemcpyDtoH(got_i, d_oi, B * 4));
    CHECK_CU(e->cuMemcpyDtoH(got_v, d_ov, B * 4));
    CHECK_CU(e->cuMemcpyDtoH(h_l, d_l, (size_t)B * V * 4));

    int ok = 1;
    for (uint32_t b = 0; b < B; ++b) {
        uint32_t decoy = 1000u + b * 37u;
        if (got_i[b] != expected[b]) ok = 0;
        if (h_l[(size_t)b * V + decoy] > -9.9e29f) ok = 0;
    }

    free(h_l); free(h_m);
    printf("{\"event\":\"selftest_mask_batch\",\"passed\":%s,\"B\":%u,\"vocab_size\":%u,\"elapsed_us\":%.1f}\n",
           ok ? "true" : "false", B, V, elapsed_us);
    fflush(stdout);
}

typedef struct {
    double decode_ms;
    double decode_tok_s;
    uint32_t gen_ids[64];
} B1Result;

static B1Result run_b1_vec(const GpuEngine* e, const uint32_t* prompt, int prompt_len, int gen_tokens) {
    B1Result res;
    memset(&res, 0, sizeof(res));
    reset_state(e, 1);
    CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, prompt, (size_t)prompt_len * 4));
    for (int step = 0; step < prompt_len - 1; ++step) {
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
        run_step_gpu(e, 1, 1, d_in, 0, 0, 0, 0);
    }
    CHECK_CU(e->cuCtxSynchronize());
    double t0 = now_ms();
    for (int g = 0; g < gen_tokens; ++g) {
        int step = (prompt_len - 1) + g;
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
        CUdeviceptr d_oi = e->d_tok_hist + (CUdeviceptr)((size_t)(step + 1) * 4);
        CUdeviceptr d_ov = e->d_val_hist + (CUdeviceptr)((size_t)(step + 1) * 4);
        run_step_gpu(e, 1, 1, d_in, 1, 1, d_oi, d_ov);
    }
    CHECK_CU(e->cuCtxSynchronize());
    res.decode_ms = now_ms() - t0;
    res.decode_tok_s = (res.decode_ms > 0.0) ? ((double)gen_tokens * 1000.0 / res.decode_ms) : 0.0;
    CHECK_CU(e->cuMemcpyDtoH(res.gen_ids, e->d_tok_hist + (CUdeviceptr)((size_t)prompt_len * 4), (size_t)gen_tokens * 4));
    return res;
}

typedef struct {
    int decode_steps;
    double decode_ms;
    double aggregate_tok_s;
    double per_stream_tok_s;
    uint32_t stream0_ids[64];
    uint32_t stream1_ids[64];
    double step0_max_abs_err_fp32;
    double step0_mean_abs_err_fp32;
    double step0_cosine_sim_fp32;
    int step0_top1_match;
    uint32_t step0_gpu_tok;
    uint32_t step0_cpu_tok;
} B64Result;

static B64Result run_b64_mode(
    const GpuEngine* e,
    const SafeTensors* st,
    int mode,
    const uint32_t* p0, int p0_len,
    const uint32_t* p1, int p1_len,
    int gen_tokens,
    int verify_step0
) {
    const int B = 64;
    B64Result res;
    memset(&res, 0, sizeof(res));
    res.step0_max_abs_err_fp32 = -1.0;
    res.step0_mean_abs_err_fp32 = -1.0;
    res.step0_cosine_sim_fp32 = -1.0;
    res.step0_top1_match = -1;
    reset_state(e, B);

    int max_p = (p0_len > p1_len) ? p0_len : p1_len;
    int min_p = (p0_len < p1_len) ? p0_len : p1_len;
    uint32_t cur_toks[MAX_B], next_toks[MAX_B];
    int s0_pos = 0, s1_pos = 0;

    for (int step = 0; step < max_p; ++step) {
        for (int b = 0; b < B; ++b) {
            if ((b & 1) == 0) cur_toks[b] = (step < p0_len) ? p0[step] : next_toks[b];
            else              cur_toks[b] = (step < p1_len) ? p1[step] : next_toks[b];
        }
        CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, cur_toks, (size_t)B * 4));
        int do_ver = (step == 0 && verify_step0);
        int need_logits = (step >= min_p - 1) || do_ver;
        CUdeviceptr d_oi = e->d_tok_hist + (CUdeviceptr)((size_t)B * 4);
        CUdeviceptr d_ov = e->d_val_hist + (CUdeviceptr)((size_t)B * 4);
        run_step_gpu(e, mode, B, e->d_tok_hist, need_logits, need_logits, d_oi, d_ov);
        if (do_ver) {
            CHECK_CU(e->cuCtxSynchronize());
            uint32_t gtok0 = 0;
            CHECK_CU(e->cuMemcpyDtoH(&gtok0, d_oi, 4));
            float* gpu_l = (float*)malloc((size_t)VOCAB_SIZE * 4);
            float* cpu_l_f32 = (float*)malloc((size_t)VOCAB_SIZE * 4);
            CHECK_CU(e->cuMemcpyDtoH(gpu_l, e->d_logits, (size_t)VOCAB_SIZE * 4));
            run_cpu_step0(st, p0[0], cpu_l_f32, 0);
            double max_err_f32 = 0.0, sum_err_f32 = 0.0;
            int nonfinite_count = 0;
            double dot = 0.0, ng = 0.0, nc = 0.0;
            uint32_t best_c = 0;
            float best_cv = -1e30f;
            for (uint32_t i = 0; i < VOCAB_SIZE; ++i) {
                double gv = (double)gpu_l[i], cv = (double)cpu_l_f32[i];
                double e1 = fabs(gv - cv);
                if (!isfinite(gv) || !isfinite(cv) || !isfinite(e1)) {
                    nonfinite_count++;
                } else if (e1 > max_err_f32) {
                    max_err_f32 = e1;
                }
                sum_err_f32 += e1;
                dot += gv * cv;
                ng += gv * gv;
                nc += cv * cv;
                if (cpu_l_f32[i] > best_cv) { best_cv = cpu_l_f32[i]; best_c = i; }
            }
            if (nonfinite_count > 0 || !isfinite(max_err_f32)) {
                printf("{\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\",\"nonfinite_count\":%d}\n", nonfinite_count);
                fflush(stdout);
                free(gpu_l); free(cpu_l_f32);
                exit(1);
            }
            res.step0_max_abs_err_fp32 = max_err_f32;
            res.step0_mean_abs_err_fp32 = sum_err_f32 / (double)VOCAB_SIZE;
            res.step0_cosine_sim_fp32 = (ng > 0.0 && nc > 0.0) ? (dot / (sqrt(ng) * sqrt(nc))) : 0.0;
            res.step0_gpu_tok = gtok0;
            res.step0_cpu_tok = best_c;
            res.step0_top1_match = (gtok0 == best_c) ? 1 : 0;
            free(gpu_l); free(cpu_l_f32);
        }
        if (step >= min_p - 1) {
            CHECK_CU(e->cuCtxSynchronize());
            CHECK_CU(e->cuMemcpyDtoH(next_toks, d_oi, (size_t)B * 4));
            if (step >= p0_len - 1 && s0_pos < gen_tokens) res.stream0_ids[s0_pos++] = next_toks[0];
            if (step >= p1_len - 1 && s1_pos < gen_tokens) res.stream1_ids[s1_pos++] = next_toks[1];
        }
    }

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
        CUdeviceptr d_oi = e->d_tok_hist + (CUdeviceptr)((size_t)(g + 1) * B * 4);
        CUdeviceptr d_ov = e->d_val_hist + (CUdeviceptr)((size_t)(g + 1) * B * 4);
        run_step_gpu(e, mode, B, d_in, 1, 1, d_oi, d_ov);
    }
    CHECK_CU(e->cuCtxSynchronize());
    res.decode_ms = now_ms() - t0;
    res.aggregate_tok_s = (res.decode_ms > 0.0) ? ((double)(decode_steps * B) * 1000.0 / res.decode_ms) : 0.0;
    res.per_stream_tok_s = res.aggregate_tok_s / (double)B;

    uint32_t* hist = (uint32_t*)malloc((size_t)(decode_steps + 1) * B * 4);
    CHECK_CU(e->cuMemcpyDtoH(hist, e->d_tok_hist, (size_t)(decode_steps + 1) * B * 4));
    for (int g = 1; g <= decode_steps; ++g) {
        if (s0_pos < gen_tokens) res.stream0_ids[s0_pos++] = hist[g * B + 0];
        if (s1_pos < gen_tokens) res.stream1_ids[s1_pos++] = hist[g * B + 1];
    }
    free(hist);
    return res;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <ptx_path> <safetensors_path>\n", argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* st_path = argv[2];

    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END); long ptx_sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0'; fclose(fp);

    double t_load0 = now_ms();
    int fd = open(st_path, O_RDONLY);
    if (fd < 0) { perror("open safetensors"); return 2; }
    struct stat sb;
    if (fstat(fd, &sb) != 0) { perror("fstat"); return 2; }
    const uint8_t* mapped = (const uint8_t*)mmap(NULL, (size_t)sb.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (mapped == MAP_FAILED) { perror("mmap"); return 2; }
    uint64_t hdr_len = 0; memcpy(&hdr_len, mapped, 8);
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

    GpuEngine eng;
    memset(&eng, 0, sizeof(eng));
    eng.cuMemAlloc = (fn_cuMemAlloc)dlsym(lib, "cuMemAlloc_v2");
    eng.cuMemFree = (fn_cuMemFree)dlsym(lib, "cuMemFree_v2");
    eng.cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    eng.cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    eng.cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    eng.cuLaunchKernel = (fn_cuLaunchKernel)dlsym(lib, "cuLaunchKernel");
    eng.cuCtxSynchronize = (fn_cuCtxSynchronize)dlsym(lib, "cuCtxSynchronize");

    CHECK_CU(p_cuInit(0));
    CUdevice dev = 0; CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0}; CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL; CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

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
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_vec8, mod, "noble_bf16x8_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b16, mod, "noble_bf16_matvec_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b64, mod, "noble_bf16_gemm_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b64, mod, "noble_bf16_mma_b64"));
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
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mask_batched, mod, "noble_apply_logit_mask_batched_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax_batched, mod, "noble_argmax_batched_f32"));

    CHECK_CU(eng.cuMemAlloc(&st.d_weights, st.weights_bytes));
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

    CHECK_CU(eng.cuMemAlloc(&eng.d_x,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_xn,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_xm,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_vf,   (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_r,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_k,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_v,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_w,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_a,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_g,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_o,    (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_out,  (size_t)MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_lora, (size_t)MAX_B * 256 * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_ffnu, (size_t)MAX_B * FFN_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_logits, (size_t)MAX_B * VOCAB_SIZE * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_mask_bits, (size_t)B16_N * MASK_WORDS * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_tok_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_val_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_att_shift, (size_t)NUM_LAYERS * MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_ffn_shift, (size_t)NUM_LAYERS * MAX_B * C_DIM * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_H, (size_t)NUM_LAYERS * MAX_B * N_HEADS * HEAD_DIM * HEAD_DIM * 4));

    double load_ms = now_ms() - t_load0;
    printf("{\"event\":\"ready\",\"device\":\"%s\",\"weights_bytes\":%zu,\"load_ms\":%.2f,\"vocab_size\":%d,\"mask_words\":%d,\"kernels\":20}\n",
           dev_name, st.weights_bytes, load_ms, VOCAB_SIZE, MASK_WORDS);
    fflush(stdout);

    uint32_t* h_b16_masks = (uint32_t*)calloc((size_t)B16_N * MASK_WORDS, 4);
    char* line = NULL;
    size_t cap = 0;
    ssize_t nread;
    int b16_ready = 0;

    while ((nread = getline(&line, &cap, stdin)) != -1) {
        while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) line[--nread] = '\0';
        if (nread == 0) continue;

        if (strcmp(line, "QUIT") == 0) {
            printf("{\"event\":\"quit\"}\n"); fflush(stdout); break;
        } else if (strcmp(line, "SELFTEST_MMA") == 0) {
            run_selftest_mma(&eng);
            b16_ready = 0;
        } else if (strcmp(line, "SELFTEST_MASK_BATCH") == 0) {
            run_selftest_mask_batch(&eng);
            b16_ready = 0;
        } else if (strncmp(line, "BENCH_PART_A ", 13) == 0) {
            char* p = line + 13;
            char* sp1 = strchr(p, ' ');
            if (!sp1) { printf("{\"event\":\"error\",\"error\":\"bad BENCH_PART_A\"}\n"); fflush(stdout); continue; }
            *sp1 = '\0';
            int gen_tokens = atoi(p);
            char* p0_s = sp1 + 1;
            char* sp2 = strchr(p0_s, ' ');
            if (!sp2) { printf("{\"event\":\"error\",\"error\":\"bad BENCH_PART_A prompts\"}\n"); fflush(stdout); continue; }
            *sp2 = '\0';
            char* p1_s = sp2 + 1;
            uint32_t p0[64], p1[64];
            int p0_len = parse_csv_u32(p0_s, p0, 64);
            int p1_len = parse_csv_u32(p1_s, p1, 64);

            // Warmup & B=1 baseline
            (void)run_b1_vec(&eng, p0, p0_len, 4);
            B1Result b1_p0 = run_b1_vec(&eng, p0, p0_len, gen_tokens);
            B1Result b1_p1 = run_b1_vec(&eng, p1, p1_len, gen_tokens);

            // Warmup + B=64 FP32-unpacked (GPU-HW-32 baseline)
            (void)run_b64_mode(&eng, &st, 3, p0, p0_len, p1, p1_len, 4, 0);
            B64Result b64_f32 = run_b64_mode(&eng, &st, 3, p0, p0_len, p1, p1_len, gen_tokens, 0);

            // Warmup + B=64 Hardware Tensor-Core mma.sync BF16 (GPU-HW-34)
            (void)run_b64_mode(&eng, &st, 4, p0, p0_len, p1, p1_len, 4, 0);
            B64Result b64_mma = run_b64_mode(&eng, &st, 4, p0, p0_len, p1, p1_len, gen_tokens, 1);

            int f32_s0_exact = 1, f32_s1_exact = 1;
            int mma_s0_matches = 0, mma_s1_matches = 0;
            for (int i = 0; i < gen_tokens; ++i) {
                if (b64_f32.stream0_ids[i] != b1_p0.gen_ids[i]) f32_s0_exact = 0;
                if (b64_f32.stream1_ids[i] != b1_p1.gen_ids[i]) f32_s1_exact = 0;
                if (b64_mma.stream0_ids[i] == b1_p0.gen_ids[i]) mma_s0_matches++;
                if (b64_mma.stream1_ids[i] == b1_p1.gen_ids[i]) mma_s1_matches++;
            }
            double tc_speedup = (b64_f32.aggregate_tok_s > 0.0) ? (b64_mma.aggregate_tok_s / b64_f32.aggregate_tok_s) : 0.0;

            printf("{\"event\":\"bench_part_a\",\"gen_tokens\":%d,", gen_tokens);
            printf("\"b1_vec128\":{\"p0_tok_s\":%.2f,\"p1_tok_s\":%.2f,\"p0_ids\":", b1_p0.decode_tok_s, b1_p1.decode_tok_s);
            print_u32_arr(b1_p0.gen_ids, gen_tokens);
            printf(",\"p1_ids\":"); print_u32_arr(b1_p1.gen_ids, gen_tokens);
            printf("},\"b64_fp32_unpacked\":{\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"stream0_exact\":%s,\"stream1_exact\":%s},",
                   b64_f32.decode_steps, b64_f32.decode_ms, b64_f32.aggregate_tok_s, b64_f32.per_stream_tok_s,
                   f32_s0_exact ? "true" : "false", f32_s1_exact ? "true" : "false");
            printf("\"b64_mma_bf16\":{\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"speedup_vs_fp32_b64\":%.3f,",
                   b64_mma.decode_steps, b64_mma.decode_ms, b64_mma.aggregate_tok_s, b64_mma.per_stream_tok_s, tc_speedup);
            printf("\"stream0_matches\":%d,\"stream1_matches\":%d,\"stream0_exact\":%s,\"stream1_exact\":%s,",
                   mma_s0_matches, mma_s1_matches,
                   (mma_s0_matches == gen_tokens) ? "true" : "false",
                   (mma_s1_matches == gen_tokens) ? "true" : "false");
            printf("\"step0_verify\":{\"max_abs_err_vs_cpu_fp32\":%.6e,\"mean_abs_err_vs_cpu_fp32\":%.6e,\"cosine_sim_vs_cpu_fp32\":%.8f,\"gpu_top1\":%u,\"cpu_top1\":%u,\"top1_match\":%s},\"stream0_ids\":",
                   b64_mma.step0_max_abs_err_fp32, b64_mma.step0_mean_abs_err_fp32,
                   b64_mma.step0_cosine_sim_fp32, b64_mma.step0_gpu_tok, b64_mma.step0_cpu_tok,
                   b64_mma.step0_top1_match == 1 ? "true" : "false");
            print_u32_arr(b64_mma.stream0_ids, gen_tokens);
            printf(",\"stream1_ids\":"); print_u32_arr(b64_mma.stream1_ids, gen_tokens);
            printf("}}\n");
            fflush(stdout);
            b16_ready = 0;
        } else if (strncmp(line, "B16_PREFILL ", 12) == 0) {
            int prompt_len = atoi(line + 12);
            if (prompt_len <= 0 || prompt_len > 512) {
                printf("{\"event\":\"error\",\"error\":\"bad B16_PREFILL prompt_len\"}\n"); fflush(stdout); continue;
            }
            uint32_t* prompts = (uint32_t*)malloc((size_t)B16_N * (size_t)prompt_len * 4);
            for (int b = 0; b < B16_N; ++b) {
                ssize_t nr = getline(&line, &cap, stdin);
                if (nr <= 0) { fprintf(stderr, "EOF reading B16_PREFILL row %d\n", b); return 4; }
                const char* p = line;
                for (int t = 0; t < prompt_len; ++t) {
                    char* endp = NULL;
                    unsigned long tok = strtoul(p, &endp, 10);
                    if (endp == p || tok >= VOCAB_SIZE) { fprintf(stderr, "bad token in B16_PREFILL[%d][%d]\n", b, t); return 4; }
                    prompts[(size_t)b * prompt_len + t] = (uint32_t)tok;
                    p = endp;
                }
            }
            reset_state(&eng, B16_N);
            double t0 = now_ms();
            uint32_t step_toks[B16_N];
            for (int t = 0; t < prompt_len; ++t) {
                for (int b = 0; b < B16_N; ++b) step_toks[b] = prompts[(size_t)b * prompt_len + t];
                CHECK_CU(eng.cuMemcpyHtoD(eng.d_tok_hist, step_toks, B16_N * 4));
                int is_last = (t == prompt_len - 1);
                CUdeviceptr d_oi = eng.d_tok_hist + (CUdeviceptr)(B16_N * 4);
                CUdeviceptr d_ov = eng.d_val_hist + (CUdeviceptr)(B16_N * 4);
                run_step_gpu(&eng, 2, B16_N, eng.d_tok_hist, is_last, is_last, d_oi, d_ov);
            }
            CHECK_CU(eng.cuCtxSynchronize());
            double prefill_ms = now_ms() - t0;
            uint32_t u_ids[B16_N];
            CHECK_CU(eng.cuMemcpyDtoH(u_ids, eng.d_tok_hist + (CUdeviceptr)(B16_N * 4), B16_N * 4));
            free(prompts);
            b16_ready = 1;
            printf("{\"event\":\"b16_prefill\",\"batch_size\":%d,\"prompt_len\":%d,\"prefill_ms\":%.2f,\"unmasked_ids\":",
                   B16_N, prompt_len, prefill_ms);
            print_u32_arr(u_ids, B16_N);
            printf("}\n");
            fflush(stdout);
        } else if (strcmp(line, "B16_STEP_ALLOW") == 0) {
            if (!b16_ready) {
                printf("{\"event\":\"error\",\"error\":\"B16_STEP_ALLOW before B16_PREFILL\"}\n"); fflush(stdout); continue;
            }
            memset(h_b16_masks, 0, (size_t)B16_N * MASK_WORDS * 4);
            uint32_t allow_counts[B16_N];
            for (int b = 0; b < B16_N; ++b) {
                ssize_t nr = getline(&line, &cap, stdin);
                if (nr <= 0) { fprintf(stderr, "EOF reading B16_STEP_ALLOW row %d\n", b); return 4; }
                const char* p = line;
                char* endp = NULL;
                long k = strtol(p, &endp, 10);
                p = endp;
                uint32_t cnt = 0;
                for (long i = 0; i < k; ++i) {
                    unsigned long id = strtoul(p, &endp, 10);
                    if (endp == p || id >= VOCAB_SIZE) { fprintf(stderr, "bad id in B16_STEP_ALLOW[%d]\n", b); return 4; }
                    p = endp;
                    uint32_t bit = 1u << (id & 31);
                    size_t widx = (size_t)b * MASK_WORDS + (id >> 5);
                    if ((h_b16_masks[widx] & bit) == 0) {
                        h_b16_masks[widx] |= bit;
                        cnt++;
                    }
                }
                if (cnt == 0) { fprintf(stderr, "empty allow set for stream %d\n", b); return 4; }
                allow_counts[b] = cnt;
            }

            double t0 = now_ms();
            CUdeviceptr d_l = eng.d_logits, d_m = eng.d_mask_bits;
            CUdeviceptr d_oi = eng.d_tok_hist, d_ov = eng.d_val_hist;
            uint32_t uB = B16_N, uV = VOCAB_SIZE;

            // 1. Unmasked argmax across all 16 streams in ONE launch
            uint32_t unmasked_ids[B16_N], chosen_ids[B16_N];
            float unmasked_vals[B16_N], chosen_vals[B16_N];
            {
                void* a[] = { &d_l, &uB, &uV, &d_oi, &d_ov };
                CHECK_CU(eng.cuLaunchKernel(eng.k_argmax_batched, B16_N, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            CHECK_CU(eng.cuCtxSynchronize());
            CHECK_CU(eng.cuMemcpyDtoH(unmasked_ids, d_oi, B16_N * 4));
            CHECK_CU(eng.cuMemcpyDtoH(unmasked_vals, d_ov, B16_N * 4));

            // 2. Upload 16 x 65,536-bit masks + apply ONE-launch 2D GPU bitmask + batched argmax
            double tm0 = now_ms();
            CHECK_CU(eng.cuMemcpyHtoD(d_m, h_b16_masks, (size_t)B16_N * MASK_WORDS * 4));
            {
                void* a[] = { &d_l, &d_m, &uB, &uV };
                CHECK_CU(eng.cuLaunchKernel(eng.k_mask_batched, (VOCAB_SIZE + 255u) / 256u, B16_N, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            {
                void* a[] = { &d_l, &uB, &uV, &d_oi, &d_ov };
                CHECK_CU(eng.cuLaunchKernel(eng.k_argmax_batched, B16_N, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
            }
            CHECK_CU(eng.cuCtxSynchronize());
            double mask_us = (now_ms() - tm0) * 1000.0;
            CHECK_CU(eng.cuMemcpyDtoH(chosen_ids, d_oi, B16_N * 4));
            CHECK_CU(eng.cuMemcpyDtoH(chosen_vals, d_ov, B16_N * 4));

            int overrides = 0;
            for (int b = 0; b < B16_N; ++b) {
                uint32_t cid = chosen_ids[b];
                if (((h_b16_masks[(size_t)b * MASK_WORDS + (cid >> 5)] >> (cid & 31)) & 1u) == 0u) {
                    fprintf(stderr, "FATAL: stream %d chose disallowed token %u!\n", b, cid);
                    return 5;
                }
                if (cid != unmasked_ids[b]) overrides++;
            }

            // 3. Advance all 16 streams in ONE batched B=16 RWKV-7 forward pass!
            run_step_gpu(&eng, 2, B16_N, d_oi, 1, 0, 0, 0);
            CHECK_CU(eng.cuCtxSynchronize());
            double step_ms = now_ms() - t0;

            printf("{\"event\":\"b16_step\",\"chosen_ids\":"); print_u32_arr(chosen_ids, B16_N);
            printf(",\"chosen_logits\":"); print_f32_arr(chosen_vals, B16_N);
            printf(",\"unmasked_ids\":"); print_u32_arr(unmasked_ids, B16_N);
            printf(",\"allow_counts\":"); print_u32_arr(allow_counts, B16_N);
            printf(",\"mask_overrides\":%d,\"mask_us\":%.1f,\"step_ms\":%.2f}\n", overrides, mask_us, step_ms);
            fflush(stdout);
        } else {
            printf("{\"event\":\"error\",\"error\":\"unknown command\"}\n");
            fflush(stdout);
        }
    }

    free(h_b16_masks);
    free(line);
    CHECK_CU(eng.cuMemFree(st.d_weights));
    free(ptx_src);
    free(hdr_copy);
    munmap((void*)mapped, (size_t)sb.st_size);
    close(fd);
    return 0;
}
"#
    .to_string()
}

pub fn build_rwkv7_tensor_superopt_artifact() -> Rwkv7TensorSuperoptArtifact {
    let base = build_rwkv7_1b5_fast_artifact();
    let ptx_source = emit_rwkv7_tensor_superopt_ptx();
    let runner_c_source = emit_rwkv7_tensor_superopt_runner_c();
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    let runner_c_blake3 = blake3::hash(runner_c_source.as_bytes())
        .to_hex()
        .to_string();

    let mut kernel_names = base.kernel_names;
    kernel_names.push("noble_bf16_mma_b64".into());
    kernel_names.push("noble_apply_logit_mask_batched_f32".into());
    kernel_names.push("noble_argmax_batched_f32".into());

    Rwkv7TensorSuperoptArtifact {
        schema: "noble-rwkv7-tensor-superopt/v1".into(),
        model_name: base.model_name,
        num_layers: base.num_layers,
        hidden_size: base.hidden_size,
        num_heads: base.num_heads,
        head_dim: base.head_dim,
        ffn_size: base.ffn_size,
        vocab_size: RWKV7_VOCAB_SIZE,
        mask_words_u32: RWKV7_MASK_WORDS_U32,
        ptx_source,
        runner_c_source,
        ptx_blake3,
        runner_c_blake3,
        kernel_names,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_20_ptx_kernels_with_bf16_mma_and_batched_mask_no_tid_shadow() {
        let art = build_rwkv7_tensor_superopt_artifact();
        assert_eq!(art.schema, "noble-rwkv7-tensor-superopt/v1");
        assert_eq!(art.vocab_size, 65_536);
        assert_eq!(art.mask_words_u32, 2048);
        assert_eq!(art.kernel_names.len(), 20);
        for k in &art.kernel_names {
            assert!(
                art.ptx_source.contains(&format!(".visible .entry {k}(")),
                "missing PTX kernel {k}"
            );
        }
        assert!(art
            .ptx_source
            .contains("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32"));
        assert!(art.ptx_source.contains("cvt.rn.bf16x2.f32"));
        assert!(art.ptx_source.contains("noble_bf16_mma_b64"));
        assert!(art
            .ptx_source
            .contains("noble_apply_logit_mask_batched_f32"));
        assert!(art.ptx_source.contains("noble_argmax_batched_f32"));
        assert!(!art.ptx_source.contains(".reg .u32 %tid,"));
        assert!(!art.ptx_source.contains(".reg .u32 %tid;"));
        assert!(art.runner_c_source.contains("SELFTEST_MMA"));
        assert!(art.runner_c_source.contains("SELFTEST_MASK_BATCH"));
        assert!(art.runner_c_source.contains("BENCH_PART_A"));
        assert!(art.runner_c_source.contains("B16_STEP_ALLOW"));
    }
}
