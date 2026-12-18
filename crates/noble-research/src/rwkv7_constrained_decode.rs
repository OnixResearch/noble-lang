//! `GPU-HW-30`: Closed-Loop Live Constrained `noble-ssa/0` Generation Inside Real 1.5B RWKV-7
//! on NVIDIA GB10 (reference GPU host).
//!
//! Reuses the 14 pure Noble PTX 8.0 (`sm_80`) kernels from `lower_rwkv7_1b5` and appends
//! kernel #15: `noble_apply_logit_mask_f32(float* logits, const uint32_t* allow_mask_bits, uint32_t vocab_size)`
//! which masks all disallowed vocab IDs among all 65,536 logits to `-1e30f` directly on the
//! GB10 GPU before `noble_argmax_f32`, plus an interactive CUDA Driver API C runner
//! (`rwkv7_constrained_runner.c`) that receives per-step 65,536-bit legal masks over stdin
//! from the host `SSA-MASK-01` stepper (`noble-stepper`).
//!
//! Zero `unsafe` in Noble-owned Rust (`#![forbid(unsafe_code)]`).

use serde::Serialize;

use crate::lower_rwkv7_1b5::{build_rwkv7_1b5_artifact, emit_rwkv7_1b5_ptx};

pub const RWKV7_VOCAB_SIZE: usize = 65_536;
pub const RWKV7_MASK_WORDS_U32: usize = RWKV7_VOCAB_SIZE / 32;

fn ptx_f32(v: f32) -> String {
    format!("0f{:08x}", v.to_bits())
}

#[derive(Clone, Debug, Serialize)]
pub struct Rwkv7ConstrainedArtifact {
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

/// Packs a list of allowed vocabulary token IDs into a `ceil(vocab_size / 32)`-word
/// `u32` bitmask matching the bit layout consumed by `noble_apply_logit_mask_f32`.
pub fn pack_vocab_allow_mask_u32(allowed_ids: &[u32], vocab_size: usize) -> Vec<u32> {
    let words = vocab_size.div_ceil(32);
    let mut mask = vec![0u32; words];
    for &id in allowed_ids {
        let idx = id as usize;
        if idx < vocab_size {
            mask[idx >> 5] |= 1u32 << (idx & 31);
        }
    }
    mask
}

/// Encodes a `u32` word bitmask as contiguous 8-hex-digit words for `STEP_MASK_HEX`.
pub fn encode_mask_words_hex(words: &[u32]) -> String {
    let mut out = String::with_capacity(words.len() * 8);
    for &w in words {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{w:08x}");
    }
    out
}

/// Emits kernel #15: `noble_apply_logit_mask_f32(float* logits, const uint32_t* allow_mask_bits, uint32_t vocab_size)`.
///
/// For every vocabulary index `i < vocab_size`:
/// - Reads bit `(allow_mask_bits[i >> 5] >> (i & 31)) & 1`.
/// - If bit == 0 (disallowed by `SSA-MASK-01`), sets `logits[i] = -1e30f` in GPU VRAM.
/// - If bit == 1 (allowed), preserves `logits[i]` untouched.
pub fn emit_logit_mask_ptx_kernel() -> String {
    let f_neg_inf = ptx_f32(-1e30_f32);
    format!(
        r#"
// 15. GPU Logit Bitmask Kernel (`SSA-MASK-01` -> GB10 VRAM):
// Sets disallowed vocab IDs to -1e30f directly on GPU before noble_argmax_f32.
.visible .entry noble_apply_logit_mask_f32(
    .param .u64 p_logits,
    .param .u64 p_mask_bits,
    .param .u32 p_vocab_size
) {{
    .reg .pred %p<3>;
    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_idx, %r_n;
    .reg .u32 %r_word_idx, %r_bit_idx, %r_word, %r_bit;
    .reg .u64 %rd_logits, %rd_mask, %rd_off, %rd_ptr;
    .reg .f32 %f_neg_inf;

    ld.param.u64 %rd_logits, [p_logits];
    ld.param.u64 %rd_mask, [p_mask_bits];
    ld.param.u32 %r_n, [p_vocab_size];

    mov.u32 %r_cta, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_idx, %r_cta, %r_ntid, %r_tid;
    setp.ge.u32 %p1, %r_idx, %r_n;
    @%p1 bra L_lmask_done;

    shr.u32 %r_word_idx, %r_idx, 5;
    and.b32 %r_bit_idx, %r_idx, 31;
    mul.wide.u32 %rd_off, %r_word_idx, 4;
    add.u64 %rd_ptr, %rd_mask, %rd_off;
    ld.global.u32 %r_word, [%rd_ptr];
    shr.u32 %r_word, %r_word, %r_bit_idx;
    and.b32 %r_bit, %r_word, 1;
    setp.ne.u32 %p2, %r_bit, 0;
    @%p2 bra L_lmask_done;

    mov.f32 %f_neg_inf, {f_neg_inf};
    mul.wide.u32 %rd_off, %r_idx, 4;
    add.u64 %rd_ptr, %rd_logits, %rd_off;
    st.global.f32 [%rd_ptr], %f_neg_inf;
L_lmask_done:
    ret;
}}
"#,
        f_neg_inf = f_neg_inf
    )
}

/// Emits the full 15-kernel Noble PTX 8.0 (`sm_80`) module for constrained 1.5B RWKV-7 decoding.
pub fn emit_rwkv7_constrained_ptx() -> String {
    let mut ptx = emit_rwkv7_1b5_ptx();
    ptx.push_str(&emit_logit_mask_ptx_kernel());
    ptx
}

/// Emits the interactive CUDA Driver API (`dlopen libcuda.so`) runner `rwkv7_constrained_runner.c`.
///
/// Loads real 3.05 GB BF16 `RWKV7-G1j-1.5B-20260831` weights onto NVIDIA GB10 once, then serves
/// newline-delimited commands over stdin:
/// - `SELFTEST_MASK`
/// - `PREFILL <count> <tok_0> ... <tok_{count-1}>`
/// - `STEP_MASK_HEX <16384 hex chars>` (2048 x u32 = 65,536-bit legal mask)
/// - `STEP_ALLOW <count> <id_0> ... <id_{count-1}>`
/// - `STEP_FREE` (unconstrained baseline decode step)
/// - `QUIT`
pub fn emit_rwkv7_constrained_runner_c() -> String {
    r#"// Interactive Noble-emitted CUDA Driver API runner for constrained RWKV7-G1j-1.5B (GPU-HW-30)
// Loads real model.safetensors (24 layers, C=2048, V=65536, BF16) onto NVIDIA GB10 once,
// applies `noble_apply_logit_mask_f32` on-GPU at every constrained decode step before `noble_argmax_f32`,
// and reports masked vs unmasked top-1 token IDs & logits over JSON lines on stdout.
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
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

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static inline int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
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
    fn_cuLaunchKernel launch;
    fn_cuCtxSynchronize sync;
    fn_cuMemsetD8 memset_d8;
    fn_cuMemcpyHtoD htod;
    fn_cuMemcpyDtoH dtoh;

    CUfunction k_emb, k_ln, k_mv, k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp, k_argmax, k_mask;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs layers[NUM_LAYERS];

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_mask_bits, d_arg_i, d_arg_v;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;
} RwkvCtx;

static void launch_1d(RwkvCtx* r, CUfunction fn, uint32_t n, void** args) {
    unsigned g = (n + 255u) / 256u;
    CHECK_CU(r->launch(fn, g, 1, 1, 256, 1, 1, 0, NULL, args, NULL));
}

static void launch_mv(RwkvCtx* r, CUdeviceptr W, CUdeviceptr x, CUdeviceptr y, uint32_t rows, uint32_t cols) {
    void* a[] = { &W, &x, &y, &rows, &cols };
    unsigned g = (rows + 7u) / 8u;
    CHECK_CU(r->launch(r->k_mv, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
}

static void reset_state(RwkvCtx* r) {
    CHECK_CU(r->memset_d8(r->d_att_shift, 0, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(r->memset_d8(r->d_ffn_shift, 0, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(r->memset_d8(r->d_H, 0, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
}

static void rwkv_forward_token(RwkvCtx* r, uint32_t tok, int compute_logits) {
    uint32_t uC = C_DIM, uF = FFN_DIM, uW = W_LORA_DIM, uG = G_LORA_DIM;
    float eps = 1e-5f;

    { void* a[] = { &r->d_emb, &r->d_x, &tok, &uC }; launch_1d(r, r->k_emb, C_DIM, a); }
    { void* a[] = { &r->d_x, &r->d_pre_w, &r->d_pre_b, &r->d_x, &uC, &eps };
      CHECK_CU(r->launch(r->k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

    for (int L = 0; L < NUM_LAYERS; ++L) {
        CUdeviceptr d_ash = r->d_att_shift + (CUdeviceptr)((size_t)L * C_DIM * 4);
        CUdeviceptr d_fsh = r->d_ffn_shift + (CUdeviceptr)((size_t)L * C_DIM * 4);
        CUdeviceptr d_HL  = r->d_H + (CUdeviceptr)((size_t)L * N_HEADS * HEAD_DIM * HEAD_DIM * 4);

        { void* a[] = { &r->d_x, &r->layers[L].attn_norm_w, &r->layers[L].attn_norm_b, &r->d_xn, &uC, &eps };
          CHECK_CU(r->launch(r->k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_r, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].r_proj, r->d_xm, r->d_r, C_DIM, C_DIM);

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_k, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].k_proj, r->d_xm, r->d_k, C_DIM, C_DIM);

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_v, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].v_proj, r->d_xm, r->d_v, C_DIM, C_DIM);
        if (L == 0) {
            void* a[] = { &r->d_vf, &r->d_v, &uC }; launch_1d(r, r->k_cp, C_DIM, a);
        } else {
            launch_mv(r, r->layers[L].v_l0, r->d_xm, r->d_lora, V_LORA_DIM, C_DIM);
            launch_mv(r, r->layers[L].v_l2, r->d_lora, r->d_o, C_DIM, V_LORA_DIM);
            { void* a[] = { &r->d_o, &r->layers[L].v_b2, &uC }; launch_1d(r, r->k_absig, C_DIM, a); }
            { void* a[] = { &r->d_v, &r->d_vf, &r->d_o, &uC }; launch_1d(r, r->k_lv, C_DIM, a); }
        }

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_w, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].w_l0, r->d_xm, r->d_lora, W_LORA_DIM, C_DIM);
        { void* a[] = { &r->d_lora, &uW }; launch_1d(r, r->k_tanh, W_LORA_DIM, a); }
        launch_mv(r, r->layers[L].w_l2, r->d_lora, r->d_w, C_DIM, W_LORA_DIM);
        { void* a[] = { &r->d_w, &r->layers[L].w_b2, &uC }; launch_1d(r, r->k_wd, C_DIM, a); }

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_a, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].a_l0, r->d_xm, r->d_lora, A_LORA_DIM, C_DIM);
        launch_mv(r, r->layers[L].a_l2, r->d_lora, r->d_a, C_DIM, A_LORA_DIM);
        { void* a[] = { &r->d_a, &r->layers[L].a_b2, &uC }; launch_1d(r, r->k_absig, C_DIM, a); }

        { void* a[] = { &r->d_xn, &d_ash, &r->layers[L].x_g, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        launch_mv(r, r->layers[L].g_l0, r->d_xm, r->d_lora, G_LORA_DIM, C_DIM);
        { void* a[] = { &r->d_lora, &uG }; launch_1d(r, r->k_sig, G_LORA_DIM, a); }
        launch_mv(r, r->layers[L].g_l2, r->d_lora, r->d_g, C_DIM, G_LORA_DIM);

        { void* a[] = { &d_ash, &r->d_xn, &uC }; launch_1d(r, r->k_cp, C_DIM, a); }

        {
            void* a[] = {
                &r->d_r, &r->d_k, &r->d_v, &r->d_w, &r->d_a, &r->d_g,
                &r->layers[L].k_k, &r->layers[L].k_a, &r->layers[L].r_k,
                &r->layers[L].gn_w, &r->layers[L].gn_b, &d_HL, &r->d_o
            };
            CHECK_CU(r->launch(r->k_wkv7, N_HEADS, 1, 1, HEAD_DIM, 1, 1, 0, NULL, a, NULL));
        }

        launch_mv(r, r->layers[L].o_proj, r->d_o, r->d_out, C_DIM, C_DIM);
        { void* a[] = { &r->d_x, &r->d_out, &uC }; launch_1d(r, r->k_add, C_DIM, a); }

        { void* a[] = { &r->d_x, &r->layers[L].ffn_norm_w, &r->layers[L].ffn_norm_b, &r->d_xn, &uC, &eps };
          CHECK_CU(r->launch(r->k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &r->d_xn, &d_fsh, &r->layers[L].ffn_xk, &r->d_xm, &uC }; launch_1d(r, r->k_mix, C_DIM, a); }
        { void* a[] = { &d_fsh, &r->d_xn, &uC }; launch_1d(r, r->k_cp, C_DIM, a); }
        launch_mv(r, r->layers[L].ffn_key, r->d_xm, r->d_ffnu, FFN_DIM, C_DIM);
        { void* a[] = { &r->d_ffnu, &uF }; launch_1d(r, r->k_sqrelu, FFN_DIM, a); }
        launch_mv(r, r->layers[L].ffn_val, r->d_ffnu, r->d_out, C_DIM, FFN_DIM);
        { void* a[] = { &r->d_x, &r->d_out, &uC }; launch_1d(r, r->k_add, C_DIM, a); }
    }

    if (compute_logits) {
        { void* a[] = { &r->d_x, &r->d_norm_w, &r->d_norm_b, &r->d_xn, &uC, &eps };
          CHECK_CU(r->launch(r->k_ln, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_mv(r, r->d_lm_head, r->d_xn, r->d_logits, VOCAB_SIZE, C_DIM);
    }
}

static void gpu_argmax(RwkvCtx* r, uint32_t* out_id, float* out_val) {
    uint32_t uV = VOCAB_SIZE;
    void* a[] = { &r->d_logits, &uV, &r->d_arg_i, &r->d_arg_v };
    CHECK_CU(r->launch(r->k_argmax, 1, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    CHECK_CU(r->sync());
    CHECK_CU(r->dtoh(out_id, r->d_arg_i, 4));
    CHECK_CU(r->dtoh(out_val, r->d_arg_v, 4));
}

static void gpu_apply_mask(RwkvCtx* r, const uint32_t* host_mask_bits) {
    uint32_t uV = VOCAB_SIZE;
    CHECK_CU(r->htod(r->d_mask_bits, host_mask_bits, MASK_WORDS * sizeof(uint32_t)));
    void* a[] = { &r->d_logits, &r->d_mask_bits, &uV };
    launch_1d(r, r->k_mask, VOCAB_SIZE, a);
}

static void run_selftest_mask(RwkvCtx* r) {
    float* h_logits = (float*)malloc((size_t)VOCAB_SIZE * sizeof(float));
    uint32_t mask_bits[MASK_WORDS];
    memset(mask_bits, 0, sizeof(mask_bits));
    for (int i = 0; i < VOCAB_SIZE; ++i) h_logits[i] = -10.0f;
    h_logits[12345] = 99.0f;
    h_logits[42] = 5.0f;
    h_logits[7] = 2.0f;
    h_logits[65535] = -1.25f;

    CHECK_CU(r->htod(r->d_logits, h_logits, (size_t)VOCAB_SIZE * sizeof(float)));
    uint32_t unmasked_id = 0, masked_id = 0;
    float unmasked_val = 0.0f, masked_val = 0.0f;
    gpu_argmax(r, &unmasked_id, &unmasked_val);

    // Allow ONLY {7, 42, 65535}; token 12345 (logit +99.0) must be masked to -1e30f on GPU!
    mask_bits[7 >> 5] |= 1u << (7 & 31);
    mask_bits[42 >> 5] |= 1u << (42 & 31);
    mask_bits[65535 >> 5] |= 1u << (65535 & 31);
    gpu_apply_mask(r, mask_bits);
    gpu_argmax(r, &masked_id, &masked_val);

    CHECK_CU(r->dtoh(h_logits, r->d_logits, (size_t)VOCAB_SIZE * sizeof(float)));
    int ok = (unmasked_id == 12345u) &&
             (masked_id == 42u) &&
             (fabsf(masked_val - 5.0f) < 1e-5f) &&
             (h_logits[12345] <= -9.9e29f) &&
             (h_logits[0] <= -9.9e29f) &&
             (fabsf(h_logits[42] - 5.0f) < 1e-5f) &&
             (fabsf(h_logits[65535] - (-1.25f)) < 1e-5f);
    printf("{\"event\":\"selftest_mask\",\"passed\":%s,\"unmasked_id\":%u,\"unmasked_logit\":%.4f,\"masked_id\":%u,\"masked_logit\":%.4f,\"disallowed_logit\":%.6e}\n",
           ok ? "true" : "false", unmasked_id, unmasked_val, masked_id, masked_val, h_logits[12345]);
    fflush(stdout);
    free(h_logits);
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
    int opts[2] = { 5, 6 };
    void* opt_vals[2] = { err_log, (void*)(uintptr_t)sizeof(err_log) };
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 2, opts, opt_vals);
    if (mrc != 0) {
        fprintf(stderr, "PTX JIT load failed (%d): %s\n", mrc, err_log);
        return 3;
    }

    RwkvCtx r;
    memset(&r, 0, sizeof(r));
    r.launch = p_cuLaunchKernel;
    r.sync = p_cuCtxSynchronize;
    r.memset_d8 = p_cuMemsetD8;
    r.htod = p_cuMemcpyHtoD;
    r.dtoh = p_cuMemcpyDtoH;

    CHECK_CU(p_cuModuleGetFunction(&r.k_emb, mod, "noble_bf16_embed_lookup"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_ln, mod, "noble_layernorm_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_mv, mod, "noble_bf16_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_mix, mod, "noble_token_shift_mix"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_wkv7, mod, "noble_wkv7_g1j_step"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_wd, mod, "noble_w_decay_from_raw"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_absig, mod, "noble_add_bias_sigmoid"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_argmax, mod, "noble_argmax_f32"));
    CHECK_CU(p_cuModuleGetFunction(&r.k_mask, mod, "noble_apply_logit_mask_f32"));

    CHECK_CU(p_cuMemAlloc(&st.d_weights, st.weights_bytes));
    CHECK_CU(p_cuMemcpyHtoD(st.d_weights, st.data_base, st.weights_bytes));

    r.d_emb = dev_tensor(&st, "model.embeddings.weight", (size_t)VOCAB_SIZE * C_DIM);
    r.d_pre_w = dev_tensor(&st, "model.layers.0.pre_norm.weight", C_DIM);
    r.d_pre_b = dev_tensor(&st, "model.layers.0.pre_norm.bias", C_DIM);
    r.d_norm_w = dev_tensor(&st, "model.norm.weight", C_DIM);
    r.d_norm_b = dev_tensor(&st, "model.norm.bias", C_DIM);
    r.d_lm_head = dev_tensor(&st, "lm_head.weight", (size_t)VOCAB_SIZE * C_DIM);

    for (int L = 0; L < NUM_LAYERS; ++L) {
        char n[128];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); r.layers[L].attn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   r.layers[L].attn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); r.layers[L].x_r = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); r.layers[L].x_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); r.layers[L].x_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); r.layers[L].x_v = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); r.layers[L].x_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); r.layers[L].x_g = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); r.layers[L].r_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); r.layers[L].k_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); r.layers[L].v_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); r.layers[L].o_proj = dev_tensor(&st, n, (size_t)C_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); r.layers[L].w_l0 = dev_tensor(&st, n, (size_t)W_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); r.layers[L].w_l2 = dev_tensor(&st, n, (size_t)C_DIM * W_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   r.layers[L].w_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); r.layers[L].a_l0 = dev_tensor(&st, n, (size_t)A_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); r.layers[L].a_l2 = dev_tensor(&st, n, (size_t)C_DIM * A_LORA_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   r.layers[L].a_b2 = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); r.layers[L].g_l0 = dev_tensor(&st, n, (size_t)G_LORA_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); r.layers[L].g_l2 = dev_tensor(&st, n, (size_t)C_DIM * G_LORA_DIM);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); r.layers[L].v_l0 = dev_tensor(&st, n, (size_t)V_LORA_DIM * C_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); r.layers[L].v_l2 = dev_tensor(&st, n, (size_t)C_DIM * V_LORA_DIM);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   r.layers[L].v_b2 = dev_tensor(&st, n, C_DIM);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); r.layers[L].k_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); r.layers[L].k_a = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); r.layers[L].r_k = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); r.layers[L].gn_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   r.layers[L].gn_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); r.layers[L].ffn_norm_w = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   r.layers[L].ffn_norm_b = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         r.layers[L].ffn_xk = dev_tensor(&st, n, C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  r.layers[L].ffn_key = dev_tensor(&st, n, (size_t)FFN_DIM * C_DIM);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); r.layers[L].ffn_val = dev_tensor(&st, n, (size_t)C_DIM * FFN_DIM);
    }

    CHECK_CU(p_cuMemAlloc(&r.d_x, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_xn, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_xm, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_vf, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_r, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_k, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_v, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_w, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_a, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_g, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_o, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_out, C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_lora, 256 * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_ffnu, FFN_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_logits, VOCAB_SIZE * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_mask_bits, MASK_WORDS * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_arg_i, 4));
    CHECK_CU(p_cuMemAlloc(&r.d_arg_v, 4));
    CHECK_CU(p_cuMemAlloc(&r.d_att_shift, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_ffn_shift, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_H, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
    reset_state(&r);

    double load_ms = now_ms() - t_load0;
    printf("{\"event\":\"ready\",\"device\":\"%s\",\"weights_bytes\":%zu,\"load_ms\":%.2f,\"vocab_size\":%d,\"mask_words\":%d,\"kernels\":15}\n",
           dev_name, st.weights_bytes, load_ms, VOCAB_SIZE, MASK_WORDS);
    fflush(stdout);

    char* line = NULL;
    size_t cap = 0;
    ssize_t nread;
    int prefilled = 0;
    uint32_t mask_bits[MASK_WORDS];

    while ((nread = getline(&line, &cap, stdin)) != -1) {
        while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) {
            line[--nread] = '\0';
        }
        if (nread == 0) continue;

        if (strcmp(line, "QUIT") == 0) {
            printf("{\"event\":\"quit\"}\n");
            fflush(stdout);
            break;
        } else if (strcmp(line, "SELFTEST_MASK") == 0) {
            run_selftest_mask(&r);
            prefilled = 0;
        } else if (strncmp(line, "PREFILL ", 8) == 0) {
            const char* p = line + 8;
            char* endp = NULL;
            long count = strtol(p, &endp, 10);
            if (count <= 0) {
                printf("{\"event\":\"error\",\"error\":\"PREFILL count must be > 0\"}\n");
                fflush(stdout);
                continue;
            }
            p = endp;
            reset_state(&r);
            double t0 = now_ms();
            for (long i = 0; i < count; ++i) {
                unsigned long tok = strtoul(p, &endp, 10);
                if (endp == p || tok >= VOCAB_SIZE) {
                    fprintf(stderr, "invalid PREFILL token at %ld\n", i);
                    return 4;
                }
                p = endp;
                rwkv_forward_token(&r, (uint32_t)tok, (i == count - 1) ? 1 : 0);
            }
            uint32_t uid = 0;
            float uval = 0.0f;
            gpu_argmax(&r, &uid, &uval);
            double prefill_ms = now_ms() - t0;
            prefilled = 1;
            printf("{\"event\":\"prefill\",\"prompt_len\":%ld,\"prefill_ms\":%.2f,\"unmasked_id\":%u,\"unmasked_logit\":%.4f}\n",
                   count, prefill_ms, uid, uval);
            fflush(stdout);
        } else if (strcmp(line, "STEP_FREE") == 0) {
            if (!prefilled) {
                printf("{\"event\":\"error\",\"error\":\"STEP_FREE before PREFILL\"}\n");
                fflush(stdout);
                continue;
            }
            double t0 = now_ms();
            uint32_t uid = 0;
            float uval = 0.0f;
            gpu_argmax(&r, &uid, &uval);
            rwkv_forward_token(&r, uid, 1);
            CHECK_CU(r.sync());
            double step_ms = now_ms() - t0;
            printf("{\"event\":\"step\",\"mode\":\"unconstrained\",\"chosen_id\":%u,\"masked_logit\":%.4f,\"unmasked_id\":%u,\"unmasked_logit\":%.4f,\"mask_override\":false,\"allowed_count\":%d,\"step_ms\":%.2f}\n",
                   uid, uval, uid, uval, VOCAB_SIZE, step_ms);
            fflush(stdout);
        } else if (strncmp(line, "STEP_MASK_HEX ", 14) == 0 || strncmp(line, "STEP_ALLOW ", 11) == 0) {
            if (!prefilled) {
                printf("{\"event\":\"error\",\"error\":\"STEP_MASK before PREFILL\"}\n");
                fflush(stdout);
                continue;
            }
            uint32_t allowed_count = 0;
            if (strncmp(line, "STEP_MASK_HEX ", 14) == 0) {
                const char* hex = line + 14;
                while (*hex == ' ') ++hex;
                if (strlen(hex) < (size_t)(MASK_WORDS * 8)) {
                    printf("{\"event\":\"error\",\"error\":\"STEP_MASK_HEX requires 16384 hex chars\"}\n");
                    fflush(stdout);
                    continue;
                }
                for (int w = 0; w < MASK_WORDS; ++w) {
                    uint32_t v = 0;
                    for (int k = 0; k < 8; ++k) {
                        int nib = hex_nibble(hex[w * 8 + k]);
                        if (nib < 0) { fprintf(stderr, "bad hex in STEP_MASK_HEX\n"); return 4; }
                        v = (v << 4) | (uint32_t)nib;
                    }
                    mask_bits[w] = v;
                    allowed_count += (uint32_t)__builtin_popcount(v);
                }
            } else {
                memset(mask_bits, 0, sizeof(mask_bits));
                const char* p = line + 11;
                char* endp = NULL;
                long k = strtol(p, &endp, 10);
                p = endp;
                for (long i = 0; i < k; ++i) {
                    unsigned long id = strtoul(p, &endp, 10);
                    if (endp == p || id >= VOCAB_SIZE) { fprintf(stderr, "bad id in STEP_ALLOW\n"); return 4; }
                    p = endp;
                    uint32_t bit = 1u << (id & 31);
                    if ((mask_bits[id >> 5] & bit) == 0) {
                        mask_bits[id >> 5] |= bit;
                        allowed_count += 1;
                    }
                }
            }
            if (allowed_count == 0) {
                printf("{\"event\":\"error\",\"error\":\"empty legal token mask\"}\n");
                fflush(stdout);
                continue;
            }

            double t0 = now_ms();
            uint32_t unmasked_id = 0, chosen_id = 0;
            float unmasked_logit = 0.0f, masked_logit = 0.0f;
            gpu_argmax(&r, &unmasked_id, &unmasked_logit);

            double tm0 = now_ms();
            gpu_apply_mask(&r, mask_bits);
            gpu_argmax(&r, &chosen_id, &masked_logit);
            double mask_us = (now_ms() - tm0) * 1000.0;

            if (((mask_bits[chosen_id >> 5] >> (chosen_id & 31)) & 1u) == 0u) {
                fprintf(stderr, "FATAL: chosen_id %u not in allowed mask!\n", chosen_id);
                return 5;
            }

            rwkv_forward_token(&r, chosen_id, 1);
            CHECK_CU(r.sync());
            double step_ms = now_ms() - t0;
            int overridden = (chosen_id != unmasked_id) ? 1 : 0;
            printf("{\"event\":\"step\",\"mode\":\"constrained\",\"chosen_id\":%u,\"masked_logit\":%.4f,\"unmasked_id\":%u,\"unmasked_logit\":%.4f,\"mask_override\":%s,\"allowed_count\":%u,\"mask_us\":%.1f,\"step_ms\":%.2f}\n",
                   chosen_id, masked_logit, unmasked_id, unmasked_logit,
                   overridden ? "true" : "false", allowed_count, mask_us, step_ms);
            fflush(stdout);
        } else {
            printf("{\"event\":\"error\",\"error\":\"unknown command\"}\n");
            fflush(stdout);
        }
    }

    free(line);
    CHECK_CU(p_cuMemFree(st.d_weights));
    free(ptx_src);
    free(hdr_copy);
    munmap((void*)mapped, (size_t)sb.st_size);
    close(fd);
    return 0;
}
"#
    .to_string()
}

pub fn build_rwkv7_constrained_artifact() -> Rwkv7ConstrainedArtifact {
    let base = build_rwkv7_1b5_artifact();
    let ptx_source = emit_rwkv7_constrained_ptx();
    let runner_c_source = emit_rwkv7_constrained_runner_c();
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    let runner_c_blake3 = blake3::hash(runner_c_source.as_bytes())
        .to_hex()
        .to_string();
    let mut kernel_names = base.kernel_names;
    kernel_names.push("noble_apply_logit_mask_f32".into());

    Rwkv7ConstrainedArtifact {
        schema: "noble-rwkv7-constrained/v1".into(),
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
    fn emits_15_ptx_kernels_with_logit_mask_and_no_tid_shadowing() {
        let art = build_rwkv7_constrained_artifact();
        assert_eq!(art.vocab_size, 65_536);
        assert_eq!(art.mask_words_u32, 2048);
        assert_eq!(art.kernel_names.len(), 15);
        for k in &art.kernel_names {
            assert!(
                art.ptx_source.contains(&format!(".visible .entry {k}(")),
                "missing PTX kernel {k}"
            );
        }
        assert!(art.ptx_source.contains("noble_apply_logit_mask_f32"));
        assert!(art.ptx_source.contains(&ptx_f32(-1e30_f32)));
        // Guard against PTX register shadowing bug (`%tid` shadows `%tid.x`)
        assert!(!art.ptx_source.contains("%tid,"));
        // Verify C runner resolves the logit mask kernel and handles all commands
        assert!(art.runner_c_source.contains("noble_apply_logit_mask_f32"));
        assert!(art.runner_c_source.contains("SELFTEST_MASK"));
        assert!(art.runner_c_source.contains("STEP_MASK_HEX"));
        assert!(art.runner_c_source.contains("STEP_ALLOW"));
        assert!(art.runner_c_source.contains("STEP_FREE"));
    }

    #[test]
    fn bitmask_packing_and_hex_encoding_roundtrip() {
        let mask = pack_vocab_allow_mask_u32(&[0, 31, 32, 38, 65535], RWKV7_VOCAB_SIZE);
        assert_eq!(mask.len(), 2048);
        assert_eq!(mask[0], (1u32 << 0) | (1u32 << 31));
        assert_eq!(mask[1], (1u32 << 0) | (1u32 << 6));
        assert_eq!(mask[2047], 1u32 << 31);
        let hex = encode_mask_words_hex(&mask);
        assert_eq!(hex.len(), 2048 * 8);
        assert_eq!(&hex[0..8], "80000001");
        assert_eq!(&hex[8..16], "00000041");
        assert_eq!(&hex[hex.len() - 8..], "80000000");
    }
}
