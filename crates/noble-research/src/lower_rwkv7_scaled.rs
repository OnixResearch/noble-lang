#![forbid(unsafe_code)]
//! `GPU-HW-46A`: Generalized Parameter-Driven Noble PTX 8.0 Tensor-Core RWKV-7 Runtime
//! (`1.5B`, `2.9B`, `7.2B`, `13.3B` — or any Hugging Face `config.json` / safetensors model).
//!
//! Emits:
//! - 21 parameterized pure Noble PTX 8.0 (`sm_80`) kernels including:
//!   - `noble_bf16x8_matvec`: 128-bit coalesced BF16x8 (`ld.global.cs.v4.u32`) GEMV for `B=1`
//!   - `noble_bf16_mma_b16`: Hardware BF16 Tensor Core `mma.sync.aligned.m16n8k16` GEMM for `B=16`
//!   - `noble_bf16_mma_b64`: Hardware BF16 Tensor Core `mma.sync.aligned.m16n8k16` GEMM for `B=64`
//!   - `noble_wkv7_g1j_step_scaled`: Fully parameterized fused WKV7 + GroupNorm + `r_k` + `g` gate
//!     accepting dynamic `hidden_size` (`C`), `num_heads`, and emitted `head_dim` / `gn_eps`
//!   - Batched LayerNorm, embedding, token-shift mix, LoRA activations, 2D logit mask, and argmax.
//! - Standalone parameterized CUDA Driver API (`dlopen libcuda.so`) C host driver supporting:
//!   - Both single-file (`model.safetensors`) and sharded (`model.safetensors.index.json` +
//!     `model-00001-of-0000N.safetensors`) Hugging Face SafeTensors checkpoints
//!   - Runtime tensor-shape inference (`g_low_rank_dim`, `ffn_hidden_size`, `w/a/v` low-rank dims,
//!     `num_layers`, `hidden_size`, `num_heads`, `head_dim`, `vocab_size`)
//!   - GPU-resident `STATE_FORK` via `cuMemcpyDtoD` across all layers
//!   - Multi-threaded CPU FP32 step-0 65,536-logit parity verification (`top1_match`, `max_abs_err`,
//!     `mean_abs_err`, `cosine_sim`)
//!   - Direct `libnvidia-ptxjitcompiler.so` (`cuModuleLoadDataEx`) PTX verification mode.
//!
//! Zero `unsafe` in Noble-owned Rust (`#![forbid(unsafe_code)]`).

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;

fn ptx_f32(v: f32) -> String {
    format!("0f{:08x}", v.to_bits())
}

/// Complete architectural configuration for any RWKV-7 G1/G1j causal LM checkpoint.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Rwkv7ModelConfig {
    pub model_name: String,
    pub num_layers: usize,
    pub hidden_size: usize,
    pub num_heads: usize,
    pub head_dim: usize,
    pub ffn_hidden_size: usize,
    pub vocab_size: usize,
    pub w_low_rank_dim: usize,
    pub a_low_rank_dim: usize,
    pub v_low_rank_dim: usize,
    pub g_low_rank_dim: usize,
    pub norm_eps: f64,
}

#[derive(Deserialize)]
struct HfRwkv7ConfigRaw {
    #[serde(default)]
    model_name: Option<String>,
    #[serde(alias = "n_layer")]
    num_hidden_layers: Option<usize>,
    #[serde(alias = "n_embd")]
    hidden_size: Option<usize>,
    #[serde(alias = "head_size")]
    head_dim: Option<usize>,
    num_heads: Option<usize>,
    #[serde(alias = "ffn_hidden_size")]
    intermediate_size: Option<usize>,
    hidden_ratio: Option<f64>,
    vocab_size: Option<usize>,
    #[serde(alias = "w_low_rank_dim", alias = "w_dim")]
    decay_low_rank_dim: Option<usize>,
    #[serde(alias = "a_dim")]
    a_low_rank_dim: Option<usize>,
    #[serde(alias = "v_dim")]
    v_low_rank_dim: Option<usize>,
    #[serde(alias = "g_low_rank_dim", alias = "g_dim")]
    gate_low_rank_dim: Option<usize>,
    norm_eps: Option<f64>,
}

impl Rwkv7ModelConfig {
    /// Preset for `fla-hub/RWKV7-G1j-1.5B-20260831`.
    pub fn preset_1b5() -> Self {
        Self {
            model_name: "RWKV7-G1j-1.5B-20260831".to_string(),
            num_layers: 24,
            hidden_size: 2048,
            num_heads: 32,
            head_dim: 64,
            ffn_hidden_size: 8192,
            vocab_size: 65536,
            w_low_rank_dim: 96,
            a_low_rank_dim: 96,
            v_low_rank_dim: 64,
            g_low_rank_dim: 256,
            norm_eps: 1e-5,
        }
    }

    /// Preset for `fla-hub/RWKV7-G1j-2.9B-20260831`.
    pub fn preset_2b9() -> Self {
        Self {
            model_name: "RWKV7-G1j-2.9B-20260831".to_string(),
            num_layers: 32,
            hidden_size: 2560,
            num_heads: 40,
            head_dim: 64,
            ffn_hidden_size: 10240,
            vocab_size: 65536,
            w_low_rank_dim: 96,
            a_low_rank_dim: 96,
            v_low_rank_dim: 64,
            g_low_rank_dim: 320,
            norm_eps: 1e-5,
        }
    }

    /// Preset for `fla-hub/RWKV7-G1j-7.2B-20260831`.
    pub fn preset_7b2() -> Self {
        Self {
            model_name: "RWKV7-G1j-7.2B-20260831".to_string(),
            num_layers: 32,
            hidden_size: 4096,
            num_heads: 64,
            head_dim: 64,
            ffn_hidden_size: 16384,
            vocab_size: 65536,
            w_low_rank_dim: 128,
            a_low_rank_dim: 128,
            v_low_rank_dim: 96,
            g_low_rank_dim: 480,
            norm_eps: 1e-5,
        }
    }

    /// Preset for `fla-hub/RWKV7-G1j-13.3B-20260831`.
    pub fn preset_13b3() -> Self {
        Self {
            model_name: "RWKV7-G1j-13.3B-20260831".to_string(),
            num_layers: 61,
            hidden_size: 4096,
            num_heads: 64,
            head_dim: 64,
            ffn_hidden_size: 16384,
            vocab_size: 65536,
            w_low_rank_dim: 128,
            a_low_rank_dim: 128,
            v_low_rank_dim: 96,
            g_low_rank_dim: 480,
            norm_eps: 1e-5,
        }
    }

    /// Looks up one of the four built-in RWKV-7 G1j presets (`1.5b`, `2.9b`, `7.2b`, `13.3b`).
    pub fn from_preset(name: &str) -> Result<Self, String> {
        let key = name.trim().to_ascii_lowercase();
        match key.as_str() {
            "1.5b" | "1b5" | "rwkv7-1.5b" | "rwkv7-g1j-1.5b" => Ok(Self::preset_1b5()),
            "2.9b" | "2b9" | "rwkv7-2.9b" | "rwkv7-g1j-2.9b" => Ok(Self::preset_2b9()),
            "7.2b" | "7b2" | "rwkv7-7.2b" | "rwkv7-g1j-7.2b" => Ok(Self::preset_7b2()),
            "13.3b" | "13b3" | "rwkv7-13.3b" | "rwkv7-g1j-13.3b" => Ok(Self::preset_13b3()),
            _ => Err(format!(
                "unknown RWKV-7 preset '{name}' (expected one of: 1.5b, 2.9b, 7.2b, 13.3b)"
            )),
        }
    }

    /// Parses a Hugging Face `config.json` (FLA `RWKV7ForCausalLM` format) into `Rwkv7ModelConfig`.
    pub fn from_hf_config_json(
        json_str: &str,
        model_name_override: Option<&str>,
    ) -> Result<Self, String> {
        let raw: HfRwkv7ConfigRaw =
            serde_json::from_str(json_str).map_err(|e| format!("invalid HF config.json: {e}"))?;
        let num_layers = raw
            .num_hidden_layers
            .ok_or_else(|| "HF config.json missing num_hidden_layers".to_string())?;
        let hidden_size = raw
            .hidden_size
            .ok_or_else(|| "HF config.json missing hidden_size".to_string())?;
        let head_dim = raw.head_dim.unwrap_or(64);
        if head_dim == 0 || !hidden_size.is_multiple_of(head_dim) {
            return Err(format!(
                "hidden_size ({hidden_size}) not divisible by head_dim ({head_dim})"
            ));
        }
        let num_heads = raw.num_heads.unwrap_or(hidden_size / head_dim);
        let ffn_hidden_size = match raw.intermediate_size {
            Some(v) => v,
            None => {
                let ratio = raw.hidden_ratio.unwrap_or(4.0);
                let approx = (hidden_size as f64 * ratio).round() as usize;
                // Align to 32 as FLA RWKV7 does.
                approx.div_ceil(32) * 32
            }
        };
        let vocab_size = raw.vocab_size.unwrap_or(65536);
        let w_low_rank_dim = raw.decay_low_rank_dim.unwrap_or(64);
        let a_low_rank_dim = raw.a_low_rank_dim.unwrap_or(64);
        let v_low_rank_dim = raw.v_low_rank_dim.unwrap_or(32);
        let g_low_rank_dim = raw.gate_low_rank_dim.unwrap_or_else(|| {
            // Standard FLA fallback heuristic: round_up_32(hidden_size / 8)
            (hidden_size / 8).div_ceil(32) * 32
        });
        let norm_eps = raw.norm_eps.unwrap_or(1e-5);
        let model_name = model_name_override
            .map(ToString::to_string)
            .or(raw.model_name)
            .unwrap_or_else(|| format!("RWKV7-L{num_layers}-C{hidden_size}"));
        let cfg = Self {
            model_name,
            num_layers,
            hidden_size,
            num_heads,
            head_dim,
            ffn_hidden_size,
            vocab_size,
            w_low_rank_dim,
            a_low_rank_dim,
            v_low_rank_dim,
            g_low_rank_dim,
            norm_eps,
        };
        cfg.validate()?;
        Ok(cfg)
    }

    /// Refines `g_low_rank_dim`, `ffn_hidden_size`, `w/a/v_low_rank_dim`, `hidden_size`,
    /// `vocab_size`, `num_heads`, `head_dim`, and `num_layers` directly from SafeTensors shapes.
    pub fn infer_from_tensor_shapes(&mut self, shapes: &BTreeMap<String, Vec<usize>>) {
        if let Some(s) = shapes.get("model.embeddings.weight") {
            if s.len() == 2 && s[0] > 0 && s[1] > 0 {
                self.vocab_size = s[0];
                self.hidden_size = s[1];
            }
        }
        if let Some(s) = shapes.get("model.layers.0.attn.r_k") {
            if s.len() == 2 && s[0] > 0 && s[1] > 0 {
                self.num_heads = s[0];
                self.head_dim = s[1];
            }
        }
        if let Some(s) = shapes.get("model.layers.0.ffn.key.weight") {
            if s.len() == 2 && s[0] > 0 {
                self.ffn_hidden_size = s[0];
            }
        }
        if let Some(s) = shapes.get("model.layers.0.attn.w_lora.lora.0.weight") {
            if s.len() == 2 && s[0] > 0 {
                self.w_low_rank_dim = s[0];
            }
        }
        if let Some(s) = shapes.get("model.layers.0.attn.a_lora.lora.0.weight") {
            if s.len() == 2 && s[0] > 0 {
                self.a_low_rank_dim = s[0];
            }
        }
        if let Some(s) = shapes.get("model.layers.0.attn.g_lora.lora.0.weight") {
            if s.len() == 2 && s[0] > 0 {
                self.g_low_rank_dim = s[0];
            }
        }
        if let Some(s) = shapes.get("model.layers.1.attn.v_lora.lora.0.weight") {
            if s.len() == 2 && s[0] > 0 {
                self.v_low_rank_dim = s[0];
            }
        }
        let mut detected_layers = 0usize;
        while shapes.contains_key(&format!("model.layers.{detected_layers}.attn.r_proj.weight")) {
            detected_layers += 1;
        }
        if detected_layers > 0 {
            self.num_layers = detected_layers;
        }
        if self.head_dim > 0 && self.hidden_size.is_multiple_of(self.head_dim) {
            self.num_heads = self.hidden_size / self.head_dim;
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.num_layers == 0 {
            return Err("num_layers must be >= 1".to_string());
        }
        if self.head_dim == 0
            || !self.head_dim.is_power_of_two()
            || self.head_dim < 32
            || self.head_dim > 256
        {
            return Err(format!(
                "head_dim ({}) must be a power of two in 32..=256",
                self.head_dim
            ));
        }
        if self.hidden_size == 0 || !self.hidden_size.is_multiple_of(self.head_dim) {
            return Err(format!(
                "hidden_size ({}) must be a positive multiple of head_dim ({})",
                self.hidden_size, self.head_dim
            ));
        }
        if self.num_heads != self.hidden_size / self.head_dim {
            return Err(format!(
                "num_heads ({}) != hidden_size / head_dim ({})",
                self.num_heads,
                self.hidden_size / self.head_dim
            ));
        }
        for (label, val) in [
            ("hidden_size", self.hidden_size),
            ("ffn_hidden_size", self.ffn_hidden_size),
            ("vocab_size", self.vocab_size),
            ("w_low_rank_dim", self.w_low_rank_dim),
            ("a_low_rank_dim", self.a_low_rank_dim),
            ("v_low_rank_dim", self.v_low_rank_dim),
            ("g_low_rank_dim", self.g_low_rank_dim),
        ] {
            if val == 0 || !val.is_multiple_of(32) {
                return Err(format!(
                    "{label} ({val}) must be a positive multiple of 32 for Tensor Core K_TILE=32"
                ));
            }
        }
        if !self.norm_eps.is_finite() || self.norm_eps <= 0.0 {
            return Err(format!("norm_eps ({}) must be finite and > 0", self.norm_eps));
        }
        Ok(())
    }

    /// Maximum LoRA bottleneck width across `w`, `a`, `v`, and `g`.
    pub fn max_lora_dim(&self) -> usize {
        self.w_low_rank_dim
            .max(self.a_low_rank_dim)
            .max(self.v_low_rank_dim)
            .max(self.g_low_rank_dim)
    }

    /// Exact BF16 parameter count for an FLA RWKV-7 G1/G1j checkpoint matching this config.
    pub fn estimated_params(&self) -> u64 {
        let c = self.hidden_size as u64;
        let f = self.ffn_hidden_size as u64;
        let v = self.vocab_size as u64;
        let l = self.num_layers as u64;
        let w = self.w_low_rank_dim as u64;
        let a = self.a_low_rank_dim as u64;
        let vl = self.v_low_rank_dim as u64;
        let g = self.g_low_rank_dim as u64;

        let embed_and_head = 2 * v * c + 4 * c; // emb + lm_head + pre_norm(w,b) + norm(w,b)
        let per_layer_attn = 4 * c * c // r,k,v,o
            + 2 * w * c + c // w_lora
            + 2 * a * c + c // a_lora
            + 2 * g * c // g_lora
            + 13 * c; // attn_norm(2) + x_*(6) + k_k + k_a + r_k + g_norm(2)
        let per_layer_ffn = 2 * f * c + 3 * c; // key, val + ffn_norm(2) + ffn.x_k
        let v_lora_layers = l.saturating_sub(1) * (2 * vl * c + c);
        embed_and_head + l * (per_layer_attn + per_layer_ffn) + v_lora_layers
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Rwkv7ScaledArtifact {
    pub schema: String,
    pub config: Rwkv7ModelConfig,
    pub estimated_params: u64,
    pub ptx_source: String,
    pub runner_c_source: String,
    pub config_json: String,
    pub ptx_blake3: String,
    pub runner_c_blake3: String,
    pub kernel_names: Vec<String>,
}

/// Returns the canonical list of all 21 parameterized Noble PTX 8.0 kernels.
pub fn scaled_kernel_names() -> Vec<String> {
    vec![
        "noble_bf16_embed_lookup_batched".to_string(),
        "noble_layernorm_f32_batched".to_string(),
        "noble_bf16_matvec_scalar".to_string(),
        "noble_bf16x8_matvec".to_string(),
        "noble_bf16_matvec_batched".to_string(),
        "noble_bf16_gemm_b64".to_string(),
        "noble_bf16_mma_b16".to_string(),
        "noble_bf16_mma_b64".to_string(),
        "noble_token_shift_mix_batched".to_string(),
        "noble_wkv7_g1j_step_scaled".to_string(),
        "noble_w_decay_from_raw_batched".to_string(),
        "noble_add_bias_sigmoid_batched".to_string(),
        "noble_tanh_f32".to_string(),
        "noble_sigmoid_f32".to_string(),
        "noble_lerp_v_first".to_string(),
        "noble_sqrelu_f32".to_string(),
        "noble_add_inplace_f32".to_string(),
        "noble_copy_f32".to_string(),
        "noble_apply_logit_mask_batched_f32".to_string(),
        "noble_argmax_f32_batched".to_string(),
        "noble_argmax_batched_f32".to_string(),
    ]
}

/// Emits the parameterized 21-kernel Noble PTX 8.0 (`sm_80`) module for `cfg`.
///
/// All layer/hidden/head-count/FFN/LoRA/vocab dimensions are passed dynamically via kernel
/// parameters so a single PTX module emitted for `head_dim = 64` executes `1.5B`, `2.9B`,
/// `7.2B`, and `13.3B` identically, while also emitting exact `head_dim`-specialized WKV7
/// shared-memory / reduction strides when `head_dim` varies (e.g. `64` vs `128`).
pub fn emit_rwkv7_scaled_ptx(cfg: &Rwkv7ModelConfig) -> Result<String, String> {
    cfg.validate()?;

    let d = cfg.head_dim;
    let d_sq = d * d;
    let d_bytes = d * 4;
    let d2 = d * 2;
    let d2_bytes = d * 8;
    let d5 = d * 5;
    let d5_bytes = d5 * 4;
    let d6 = d * 6;
    let d_half = d / 2;

    let f_log2e = ptx_f32(std::f32::consts::LOG2_E);
    let f_neg_log2e = ptx_f32(-std::f32::consts::LOG2_E);
    let f_two_log2e = ptx_f32(2.0 * std::f32::consts::LOG2_E);
    let f_neg_inv_e = ptx_f32(-0.60653067_f32);
    let f_one = ptx_f32(1.0_f32);
    let f_zero = ptx_f32(0.0_f32);
    let f_eps_norm = ptx_f32(1e-12_f32);
    let f_gn_eps = ptx_f32((d as f32) * (cfg.norm_eps as f32));
    let f_inv_d = ptx_f32(1.0_f32 / (d as f32));
    let f_clamp_hi = ptx_f32(20.0_f32);
    let f_clamp_lo = ptx_f32(-20.0_f32);
    let f_neg_inf = ptx_f32(-1e30_f32);

    Ok(format!(
        r#"// Noble-emitted Parameterized PTX 8.0 (`sm_80`) Tensor-Core RWKV-7 Runtime
// Config target: {model_name} (L={num_layers}, C={hidden_size}, H={num_heads}, D={d}, FFN={ffn}, V={vocab}, w={w_dim}, a={a_dim}, v={v_dim}, g={g_dim})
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

// 3. Baseline scalar BF16 GEMV (fallback for unaligned cols)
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

// 4. Vectorized 128-bit BF16x8 Coalesced GEMV for B=1: ld.global.cs.v4.u32 + 2x ld.global.v4.f32
// Launch: gridDim.x = (rows + 7) / 8, blockDim.x = 256 (8 warps/CTA, 1 warp/row, cols % 8 == 0)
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

// 5. High-Occupancy FP32-unpacked Batched BF16 GEMM (BM=16, BN=16, BK=32, 64 threads/CTA)
// Launch: gridDim.x = B / 16, gridDim.y = (M + 15) / 16, blockDim.x = 64
.visible .entry noble_bf16_matvec_batched(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .f32 sX[512];
    .shared .align 16 .f32 sW[512];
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
    shl.b32 %r_b0, %r_bx_cta, 4;
    shl.b32 %r_m0, %r_by_cta, 4;

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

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

    shl.b32 %r_tmp, %r_kx, 4;
    add.u32 %r_tmp, %r_tmp, %r_bx;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp1, %rd_sX, %rd_off;
    add.u64 %rd_sxp2, %rd_sxp1, 32;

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

// 6. High-Reuse FP32-unpacked B=64 BF16 GEMM (BM=64, BN=64, BK=32, 256 threads/CTA)
// Launch: gridDim.x = B / 64, gridDim.y = (M + 63) / 64, blockDim.x = 256
.visible .entry noble_bf16_gemm_b64(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .f32 sX[2048];
    .shared .align 16 .f32 sW[2048];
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
    shl.b32 %r_b0, %r_bx_cta, 6;
    shl.b32 %r_m0, %r_by_cta, 6;

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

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

    shl.b32 %r_tmp, %r_kx, 6;
    add.u32 %r_tmp, %r_tmp, %r_bx;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp1, %rd_sX, %rd_off;
    add.u64 %rd_sxp2, %rd_sxp1, 128;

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

    mov.u32 %r_k, 0;
L_b64_inner:
    setp.ge.u32 %p3, %r_k, 8;
    @%p3 bra L_b64_inner_end;

    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur + 256];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 256];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

    ld.shared.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_sx_cur + 512];
    ld.shared.v4.f32 {{%fw0, %fw1, %fw2, %fw3}}, [%rd_sw_cur + 512];
    fma.rn.f32 %fc0,  %fw0, %fx0, %fc0;  fma.rn.f32 %fc1,  %fw1, %fx0, %fc1;  fma.rn.f32 %fc2,  %fw2, %fx0, %fc2;  fma.rn.f32 %fc3,  %fw3, %fx0, %fc3;
    fma.rn.f32 %fc4,  %fw0, %fx1, %fc4;  fma.rn.f32 %fc5,  %fw1, %fx1, %fc5;  fma.rn.f32 %fc6,  %fw2, %fx1, %fc6;  fma.rn.f32 %fc7,  %fw3, %fx1, %fc7;
    fma.rn.f32 %fc8,  %fw0, %fx2, %fc8;  fma.rn.f32 %fc9,  %fw1, %fx2, %fc9;  fma.rn.f32 %fc10, %fw2, %fx2, %fc10; fma.rn.f32 %fc11, %fw3, %fx2, %fc11;
    fma.rn.f32 %fc12, %fw0, %fx3, %fc12; fma.rn.f32 %fc13, %fw1, %fx3, %fc13; fma.rn.f32 %fc14, %fw2, %fx3, %fc14; fma.rn.f32 %fc15, %fw3, %fx3, %fc15;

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

// 7. Hardware Tensor-Core BF16 GEMM for B=16 (B_TILE=16, M_TILE=64, K_TILE=32, 4 warps = 128 threads)
// Computes Y[B, M] = bf16(X[B, K]) @ W_bf16[M, K]^T via mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32.
// Launch: gridDim.x = B / 16, gridDim.y = (M + 63) / 64, blockDim.x = 128
.visible .entry noble_bf16_mma_b16(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .u32 sX[320];  // 16 rows x 20 u32 (80B/row, bank-conflict-free)
    .shared .align 16 .u32 sW[1280]; // 64 rows x 20 u32 (80B/row, bank-conflict-free)

    .reg .pred %p<6>;
    .reg .u32 %lin_tid, %r_bx_cta, %r_by_cta, %r_b0, %r_m0, %r_M, %r_K, %r_B;
    .reg .u32 %r_wid, %r_lane, %r_grp, %r_tin, %r_wmt;
    .reg .u32 %r_bx, %r_kxg, %r_kx, %r_kxu, %r_wm, %r_wkg, %r_wkb, %r_wku;
    .reg .u32 %r_row, %r_row2, %r_b, %r_col, %r_col8, %r_k0, %r_tmp;
    .reg .b32 %bu0, %bu1, %bu2, %bu3;
    .reg .b32 %a00, %a01, %a02, %a03;
    .reg .b32 %b00, %b01, %b10, %b11;
    .reg .u64 %rd_W, %rd_X, %rd_Y, %rd_sX, %rd_sW, %rd_sxp, %rd_swp;
    .reg .u64 %rd_xptr, %rd_wptr, %rd_wt, %rd_wstr32, %rd_sx_a, %rd_sw_b;
    .reg .u64 %rd_yptr, %rd_M32, %rd_off, %rd_tmp;
    .reg .f32 %fx0, %fx1, %fx2, %fx3;
    .reg .f32 %d<8>;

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
    shl.b32 %r_m0, %r_by_cta, 6; // ctaid.y * 64

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

    shr.u32 %r_wid, %lin_tid, 5;   // 0..3
    and.b32 %r_lane, %lin_tid, 31; // 0..31
    shr.u32 %r_grp, %r_lane, 2;    // 0..7
    and.b32 %r_tin, %r_lane, 3;    // 0..3
    shl.b32 %r_wmt, %r_wid, 4;     // 0, 16, 32, 48

    // X load: 128 threads x 4 f32 = 16x32 f32 -> 16x16 u32 in 1 pass
    shr.u32 %r_bx, %lin_tid, 3;    // 0..15
    and.b32 %r_kxg, %lin_tid, 7;   // 0..7
    shl.b32 %r_kx, %r_kxg, 2;      // 0,4,..,28
    shl.b32 %r_kxu, %r_kxg, 1;     // 0,2,..,14

    add.u32 %r_b, %r_b0, %r_bx;
    mul.wide.u32 %rd_off, %r_b, %r_K;
    cvt.u64.u32 %rd_tmp, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr, %rd_X, %rd_off;

    mad.lo.u32 %r_tmp, %r_bx, 20, %r_kxu;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp, %rd_sX, %rd_off;

    // W load: 2 passes of 32 rows (128 threads x 8 bf16 = 32x32 bf16 per pass)
    shr.u32 %r_wm, %lin_tid, 2;    // 0..31
    and.b32 %r_wkg, %lin_tid, 3;   // 0..3
    shl.b32 %r_wkb, %r_wkg, 3;     // 0,8,16,24
    shl.b32 %r_wku, %r_wkg, 2;     // 0,4,8,12
    add.u32 %r_row, %r_m0, %r_wm;
    add.u32 %r_row2, %r_row, 32;
    setp.lt.u32 %p1, %r_row, %r_M;
    setp.lt.u32 %p5, %r_row2, %r_M;

    mul.wide.u32 %rd_off, %r_row, %r_K;
    cvt.u64.u32 %rd_tmp, %r_wkb;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 1;
    add.u64 %rd_wptr, %rd_W, %rd_off;
    mul.wide.u32 %rd_wstr32, %r_K, 64; // 32 rows * K * 2 bytes

    mad.lo.u32 %r_tmp, %r_wm, 20, %r_wku;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_swp, %rd_sW, %rd_off;

    // MMA shared-memory read base pointers
    mad.lo.u32 %r_tmp, %r_grp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sx_a, %rd_sX, %rd_off;

    add.u32 %r_tmp, %r_wmt, %r_grp;
    mad.lo.u32 %r_tmp, %r_tmp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sw_b, %rd_sW, %rd_off;

    mov.f32 %d0, {f_zero}; mov.f32 %d1, {f_zero}; mov.f32 %d2, {f_zero}; mov.f32 %d3, {f_zero};
    mov.f32 %d4, {f_zero}; mov.f32 %d5, {f_zero}; mov.f32 %d6, {f_zero}; mov.f32 %d7, {f_zero};

    mov.u32 %r_k0, 0;
L_mma16_kloop:
    setp.ge.u32 %p2, %r_k0, %r_K;
    @%p2 bra L_mma16_store;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr];
    cvt.rn.bf16x2.f32 %bu0, %fx1, %fx0;
    cvt.rn.bf16x2.f32 %bu1, %fx3, %fx2;
    st.shared.v2.b32 [%rd_sxp], {{%bu0, %bu1}};

    mov.b32 %bu0, 0; mov.b32 %bu1, 0; mov.b32 %bu2, 0; mov.b32 %bu3, 0;
    @%p1 ld.global.cs.v4.b32 {{%bu0, %bu1, %bu2, %bu3}}, [%rd_wptr];
    st.shared.v4.b32 [%rd_swp], {{%bu0, %bu1, %bu2, %bu3}};

    add.u64 %rd_wt, %rd_wptr, %rd_wstr32;
    mov.b32 %bu0, 0; mov.b32 %bu1, 0; mov.b32 %bu2, 0; mov.b32 %bu3, 0;
    @%p5 ld.global.cs.v4.b32 {{%bu0, %bu1, %bu2, %bu3}}, [%rd_wt];
    st.shared.v4.b32 [%rd_swp + 2560], {{%bu0, %bu1, %bu2, %bu3}};

    bar.sync 0;

    // K sub-tile 0 (k = 0..15)
    ld.shared.b32 %a00, [%rd_sx_a];
    ld.shared.b32 %a01, [%rd_sx_a + 640];
    ld.shared.b32 %a02, [%rd_sx_a + 16];
    ld.shared.b32 %a03, [%rd_sx_a + 656];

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

    // K sub-tile 1 (k = 16..31)
    ld.shared.b32 %a00, [%rd_sx_a + 32];
    ld.shared.b32 %a01, [%rd_sx_a + 672];
    ld.shared.b32 %a02, [%rd_sx_a + 48];
    ld.shared.b32 %a03, [%rd_sx_a + 688];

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

    bar.sync 0;

    add.u64 %rd_xptr, %rd_xptr, 128;
    add.u64 %rd_wptr, %rd_wptr, 64;
    add.u32 %r_k0, %r_k0, 32;
    bra L_mma16_kloop;

L_mma16_store:
    add.u32 %r_b, %r_b0, %r_grp;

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
    mul.wide.u32 %rd_M32, %r_M, 32;

    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d0, %d1}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d4, %d5}};
    add.u64 %rd_yptr, %rd_yptr, %rd_M32;
    @%p3 st.global.v2.f32 [%rd_yptr],      {{%d2, %d3}};
    @%p4 st.global.v2.f32 [%rd_yptr + 32], {{%d6, %d7}};
    ret;
}}

// 8. Hardware Tensor-Core BF16 GEMM for B=64 (B_TILE=64, M_TILE=64, K_TILE=32, 8 warps = 256 threads)
// Computes Y[B, M] = bf16(X[B, K]) @ W_bf16[M, K]^T via mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32.
// Launch: gridDim.x = B / 64, gridDim.y = (M + 63) / 64, blockDim.x = 256
.visible .entry noble_bf16_mma_b64(
    .param .u64 p_W,
    .param .u64 p_X,
    .param .u64 p_Y,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_B
) {{
    .shared .align 16 .u32 sX[1280];
    .shared .align 16 .u32 sW[1280];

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
    shl.b32 %r_b0, %r_bx_cta, 6;
    shl.b32 %r_m0, %r_by_cta, 6;

    mov.u64 %rd_sX, sX;
    mov.u64 %rd_sW, sW;

    shr.u32 %r_wid, %lin_tid, 5;
    and.b32 %r_lane, %lin_tid, 31;
    shr.u32 %r_grp, %r_lane, 2;
    and.b32 %r_tin, %r_lane, 3;
    shr.u32 %r_wb, %r_wid, 2;
    shl.b32 %r_wb, %r_wb, 5;
    and.b32 %r_wmt, %r_wid, 3;
    shl.b32 %r_wmt, %r_wmt, 4;

    shr.u32 %r_bx, %lin_tid, 3;
    and.b32 %r_kxg, %lin_tid, 7;
    shl.b32 %r_kx, %r_kxg, 2;
    shl.b32 %r_kxu, %r_kxg, 1;

    add.u32 %r_b, %r_b0, %r_bx;
    mul.wide.u32 %rd_off, %r_b, %r_K;
    cvt.u64.u32 %rd_tmp, %r_kx;
    add.u64 %rd_off, %rd_off, %rd_tmp;
    shl.b64 %rd_off, %rd_off, 2;
    add.u64 %rd_xptr, %rd_X, %rd_off;
    mul.wide.u32 %rd_xstr32, %r_K, 128;

    mad.lo.u32 %r_tmp, %r_bx, 20, %r_kxu;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sxp, %rd_sX, %rd_off;

    shr.u32 %r_wm, %lin_tid, 2;
    and.b32 %r_wkg, %lin_tid, 3;
    shl.b32 %r_wkb, %r_wkg, 3;
    shl.b32 %r_wku, %r_wkg, 2;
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

    add.u32 %r_tmp, %r_wb, %r_grp;
    mad.lo.u32 %r_tmp, %r_tmp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sx_a, %rd_sX, %rd_off;

    add.u32 %r_tmp, %r_wmt, %r_grp;
    mad.lo.u32 %r_tmp, %r_tmp, 20, %r_tin;
    mul.wide.u32 %rd_off, %r_tmp, 4;
    add.u64 %rd_sw_b, %rd_sW, %rd_off;

    mov.f32 %d0,  {f_zero}; mov.f32 %d1,  {f_zero}; mov.f32 %d2,  {f_zero}; mov.f32 %d3,  {f_zero};
    mov.f32 %d4,  {f_zero}; mov.f32 %d5,  {f_zero}; mov.f32 %d6,  {f_zero}; mov.f32 %d7,  {f_zero};
    mov.f32 %d8,  {f_zero}; mov.f32 %d9,  {f_zero}; mov.f32 %d10, {f_zero}; mov.f32 %d11, {f_zero};
    mov.f32 %d12, {f_zero}; mov.f32 %d13, {f_zero}; mov.f32 %d14, {f_zero}; mov.f32 %d15, {f_zero};

    mov.u32 %r_k0, 0;
L_mma_kloop:
    setp.ge.u32 %p2, %r_k0, %r_K;
    @%p2 bra L_mma_store;

    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xptr];
    cvt.rn.bf16x2.f32 %bu0, %fx1, %fx0;
    cvt.rn.bf16x2.f32 %bu1, %fx3, %fx2;
    st.shared.v2.b32 [%rd_sxp], {{%bu0, %bu1}};

    add.u64 %rd_xt, %rd_xptr, %rd_xstr32;
    ld.global.v4.f32 {{%fx0, %fx1, %fx2, %fx3}}, [%rd_xt];
    cvt.rn.bf16x2.f32 %bu0, %fx1, %fx0;
    cvt.rn.bf16x2.f32 %bu1, %fx3, %fx2;
    st.shared.v2.b32 [%rd_sxp + 2560], {{%bu0, %bu1}};

    mov.b32 %bu0, 0; mov.b32 %bu1, 0; mov.b32 %bu2, 0; mov.b32 %bu3, 0;
    @%p1 ld.global.cs.v4.b32 {{%bu0, %bu1, %bu2, %bu3}}, [%rd_wptr];
    st.shared.v4.b32 [%rd_swp], {{%bu0, %bu1, %bu2, %bu3}};

    bar.sync 0;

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

    add.u64 %rd_xptr, %rd_xptr, 128;
    add.u64 %rd_wptr, %rd_wptr, 64;
    add.u32 %r_k0, %r_k0, 32;
    bra L_mma_kloop;

L_mma_store:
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
    mul.wide.u32 %rd_M32, %r_M, 32;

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

// 9. Batched token-shift lerp: out[b, i] = xn[b, i] + (shift[b, i] - xn[b, i]) * bf16(xm[i])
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

// 10. Parameterized Batched Fused RWKV-7 WKV7 Step + GroupNorm + r_k bonus + g gate
// Launch: gridDim.x = num_heads, gridDim.y = B, blockDim.x = {d} (head_dim)
// State layout per layer: H[B, num_heads, {d}, {d}]
// Dynamic p_C = hidden_size, p_n_heads = num_heads (supports 1.5B, 2.9B, 7.2B, 13.3B+)
.visible .entry noble_wkv7_g1j_step_scaled(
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
    .param .u64 p_out,
    .param .u32 p_C,
    .param .u32 p_n_heads
) {{
    .shared .align 8 .f32 sbuf[{d6}];
    .reg .pred %p<6>;
    .reg .u16 %u16_v;
    .reg .u32 %r_h, %r_b, %lin_tid, %r_C, %r_n_heads, %r_widx, %r_u32, %r_s, %r_p, %r_key;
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
    ld.param.u32 %r_C, [p_C];
    ld.param.u32 %r_n_heads, [p_n_heads];

    mov.u32 %r_h, %ctaid.x;
    mov.u32 %r_b, %ctaid.y;
    mov.u32 %lin_tid, %tid.x;

    // Weight index: h * D + tid
    mad.lo.u32 %r_widx, %r_h, {d}, %lin_tid;
    mul.wide.u32 %rd_off2, %r_widx, 2;

    // Activation byte offset: (b * C + h * D + tid) * 4
    mul.wide.u32 %rd_off, %r_b, %r_C;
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
    add.u32 %r_u32, %lin_tid, {d5};
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp, %rd_sa, %rd_ptr;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, {d_half};
L_wkb_r1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_r1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_r1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, {d5};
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
    add.u64 %rd_sp2, %rd_sa, {d5_bytes};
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
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    st.shared.f32 [%rd_sp2], %f_keff;
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    st.shared.f32 [%rd_sp2], %f_kk;
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    st.shared.f32 [%rd_sp2], %f_dec;
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    st.shared.f32 [%rd_sp2], %f_r1;
    bar.sync 0;

    // 2. alpha = sum r * k_eff * r_k
    mul.f32 %f_tmp, %f_r, %f_keff;
    mul.f32 %f_tmp, %f_tmp, %f_rkw;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;

    mov.u32 %r_s, {d_half};
L_wkb_r2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_r2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_r2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, {d5};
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
    add.u64 %rd_sp2, %rd_sa, {d5_bytes};
    ld.shared.f32 %f_alpha, [%rd_sp2];
    bar.sync 0;

    // 3. H column address: ((b * n_heads + h) * D^2 + lin_tid) * 4
    mad.lo.u32 %r_u32, %r_b, %r_n_heads, %r_h;
    mul.wide.u32 %rd_tmp, %r_u32, {d_sq};
    cvt.u64.u32 %rd_ptr, %lin_tid;
    add.u64 %rd_tmp, %rd_tmp, %rd_ptr;
    shl.b64 %rd_tmp, %rd_tmp, 2;
    add.u64 %rd_Hcol, %rd_H, %rd_tmp;

    // Pass 1: sa = sum (-s_kk[key]) * H[key, val]
    mov.f32 %f_sa, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wkb_p1:
    setp.ge.u32 %p1, %r_key, {d};
    @%p1 bra L_wkb_p1_end;
    ld.global.f32 %f_h, [%rd_Hcur];
    add.u32 %r_u32, %r_key, {d2};
    mul.wide.u32 %rd_ptr, %r_u32, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval, [%rd_sp2];
    neg.f32 %f_sval, %f_sval;
    fma.rn.f32 %f_sa, %f_sval, %f_h, %f_sa;
    add.u64 %rd_Hcur, %rd_Hcur, {d_bytes};
    add.u32 %r_key, %r_key, 1;
    bra L_wkb_p1;
L_wkb_p1_end:

    // Pass 2: update H and accumulate out
    mov.f32 %f_out, {f_zero};
    mov.u32 %r_key, 0;
    mov.u64 %rd_Hcur, %rd_Hcol;
L_wkb_p2:
    setp.ge.u32 %p1, %r_key, {d};
    @%p1 bra L_wkb_p2_end;
    ld.global.f32 %f_h, [%rd_Hcur];
    mul.wide.u32 %rd_ptr, %r_key, 4;
    add.u64 %rd_sp2, %rd_sa, %rd_ptr;
    ld.shared.f32 %f_sval,  [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    ld.shared.f32 %f_sval2, [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, {d2_bytes};
    ld.shared.f32 %f_dec,   [%rd_sp2];
    add.u64 %rd_sp2, %rd_sp2, {d_bytes};
    ld.shared.f32 %f_r1,    [%rd_sp2];

    mul.f32 %f_h, %f_h, %f_dec;
    fma.rn.f32 %f_h, %f_r1, %f_sa, %f_h;
    fma.rn.f32 %f_h, %f_sval2, %f_v, %f_h;
    st.global.f32 [%rd_Hcur], %f_h;
    fma.rn.f32 %f_out, %f_h, %f_sval, %f_out;

    add.u64 %rd_Hcur, %rd_Hcur, {d_bytes};
    add.u32 %r_key, %r_key, 1;
    bra L_wkb_p2;
L_wkb_p2_end:

    // GroupNorm + alpha*v + g gate
    st.shared.f32 [%rd_sp], %f_out;
    bar.sync 0;
    mov.u32 %r_s, {d_half};
L_wkb_gn1:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_gn1_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_gn1_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, {d5};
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
    add.u64 %rd_sp2, %rd_sa, {d5_bytes};
    ld.shared.f32 %f_mean, [%rd_sp2];
    mul.f32 %f_mean, %f_mean, {f_inv_d};
    bar.sync 0;

    sub.f32 %f_diff, %f_out, %f_mean;
    mul.f32 %f_tmp, %f_diff, %f_diff;
    st.shared.f32 [%rd_sp], %f_tmp;
    bar.sync 0;
    mov.u32 %r_s, {d_half};
L_wkb_gn2:
    setp.eq.u32 %p1, %r_s, 0;
    @%p1 bra L_wkb_gn2_end;
    setp.lt.u32 %p2, %lin_tid, %r_s;
    @!%p2 bra L_wkb_gn2_skip;
    add.u32 %r_p, %lin_tid, %r_s;
    add.u32 %r_p, %r_p, {d5};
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
    add.u64 %rd_sp2, %rd_sa, {d5_bytes};
    ld.shared.f32 %f_var, [%rd_sp2];
    mul.f32 %f_var, %f_var, {f_inv_d};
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

// 11. Batched w_decay = -0.60653067 * sigmoid(x[b, i] + bf16(bias[i]))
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

// 12. Batched x[b, i] = sigmoid(x[b, i] + bf16(bias[i]))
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

// 13. Flat elementwise tanh in-place (n = B * dim)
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

// 14. Flat elementwise sigmoid in-place (n = B * dim)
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

// 15. Flat lerp v_first (n = B * C)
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

// 16. Flat squared-ReLU (n = B * F)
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

// 17. Flat residual add in-place (n = B * C)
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

// 18. Flat vector copy (n = B * C)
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

// 19. Batched 2D GPU Logit Bitmask Kernel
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

// 20. Batched GPU Argmax (gridDim.x = B, blockDim.x = 256)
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

// 21. Bounds-checked Batched GPU Argmax across B independent vocab rows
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
        model_name = cfg.model_name,
        num_layers = cfg.num_layers,
        hidden_size = cfg.hidden_size,
        num_heads = cfg.num_heads,
        d = d,
        d_sq = d_sq,
        d_bytes = d_bytes,
        d2 = d2,
        d2_bytes = d2_bytes,
        d5 = d5,
        d5_bytes = d5_bytes,
        d6 = d6,
        d_half = d_half,
        ffn = cfg.ffn_hidden_size,
        vocab = cfg.vocab_size,
        w_dim = cfg.w_low_rank_dim,
        a_dim = cfg.a_low_rank_dim,
        v_dim = cfg.v_low_rank_dim,
        g_dim = cfg.g_low_rank_dim,
        f_zero = f_zero,
        f_one = f_one,
        f_log2e = f_log2e,
        f_neg_log2e = f_neg_log2e,
        f_two_log2e = f_two_log2e,
        f_neg_inv_e = f_neg_inv_e,
        f_eps_norm = f_eps_norm,
        f_gn_eps = f_gn_eps,
        f_inv_d = f_inv_d,
        f_clamp_hi = f_clamp_hi,
        f_clamp_lo = f_clamp_lo,
        f_neg_inf = f_neg_inf,
    ))
}

/// Emits the parameterized standalone CUDA Driver API (`dlopen libcuda.so`) C host driver
/// supporting single-file and sharded SafeTensors checkpoints, runtime dimension inference,
/// `STATE_FORK` via `cuMemcpyDtoD`, Tensor-Core `B=16`/`B=64` + vectorized `B=1` execution,
/// multi-threaded CPU FP32 step-0 parity check, and `--verify-ptx` JIT compilation inspection.
pub fn emit_rwkv7_scaled_runner_c() -> String {
    r#"// Standalone Parameterized Noble-emitted CUDA Driver API Runner (GPU-HW-46A)
// Supports RWKV-7 1.5B / 2.9B / 7.2B / 13.3B+, single & sharded SafeTensors,
// BF16x8 B=1 GEMV + BF16 mma.sync Tensor-Core B=16/B=64 GEMM + GPU STATE_FORK +
// multi-threaded CPU FP32 step-0 65,536-logit parity verification.
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <math.h>
#include <pthread.h>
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
typedef CUresult (*fn_cuFuncGetAttribute)(int*, int, CUfunction);
typedef CUresult (*fn_cuMemAlloc)(CUdeviceptr*, size_t);
typedef CUresult (*fn_cuMemFree)(CUdeviceptr);
typedef CUresult (*fn_cuMemsetD8)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD)(CUdeviceptr, const void*, size_t);
typedef CUresult (*fn_cuMemcpyDtoH)(void*, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemcpyDtoD)(CUdeviceptr, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**);
typedef CUresult (*fn_cuCtxSynchronize)(void);

#define CHECK_CU(call) do { \
    CUresult _r = (call); \
    if (_r != 0) { fprintf(stderr, "CUDA error %d at %s:%d\n", _r, __FILE__, __LINE__); exit(2); } \
} while (0)

#define MAX_SHARDS 64
#define MAX_B 64
#define CPU_THREADS 8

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
    bits += 0x7fffu + lsb;
    return (uint16_t)(bits >> 16);
}

typedef struct {
    int num_layers;
    int hidden_size;
    int num_heads;
    int head_dim;
    int ffn_hidden_size;
    int vocab_size;
    int w_low_rank_dim;
    int a_low_rank_dim;
    int v_low_rank_dim;
    int g_low_rank_dim;
    int max_lora_dim;
    float norm_eps;
} ModelConfig;

typedef struct {
    char path[1024];
    int fd;
    size_t file_size;
    const uint8_t* mapped;
    char* hdr;
    size_t hdr_len;
    const uint8_t* data_base;
    size_t weights_bytes;
    CUdeviceptr d_weights;
} ShardFile;

typedef struct {
    int num_shards;
    int is_sharded;
    ShardFile shards[MAX_SHARDS];
    size_t total_weights_bytes;
} SafeTensorsStore;

static int file_exists(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISREG(sb.st_mode);
}

static int is_directory(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISDIR(sb.st_mode);
}

static void open_one_shard(ShardFile* sf, const char* path) {
    memset(sf, 0, sizeof(*sf));
    snprintf(sf->path, sizeof(sf->path), "%s", path);
    sf->fd = open(path, O_RDONLY);
    if (sf->fd < 0) { fprintf(stderr, "failed to open shard %s\n", path); exit(2); }
    struct stat sb;
    if (fstat(sf->fd, &sb) != 0) { perror("fstat"); exit(2); }
    sf->file_size = (size_t)sb.st_size;
    if (sf->file_size < 16) { fprintf(stderr, "safetensors file too small: %s\n", path); exit(2); }
    sf->mapped = (const uint8_t*)mmap(NULL, sf->file_size, PROT_READ, MAP_PRIVATE, sf->fd, 0);
    if (sf->mapped == MAP_FAILED) { perror("mmap"); exit(2); }
    uint64_t hdr_len = 0;
    memcpy(&hdr_len, sf->mapped, 8);
    if (8 + hdr_len > sf->file_size) { fprintf(stderr, "corrupt safetensors header in %s\n", path); exit(2); }
    sf->hdr_len = (size_t)hdr_len;
    sf->hdr = (char*)malloc(sf->hdr_len + 1);
    memcpy(sf->hdr, sf->mapped + 8, sf->hdr_len);
    sf->hdr[sf->hdr_len] = '\0';
    sf->data_base = sf->mapped + 8 + sf->hdr_len;
    sf->weights_bytes = sf->file_size - 8 - sf->hdr_len;
}

static int cmp_cstr(const void* a, const void* b) {
    return strcmp((const char*)a, (const char*)b);
}

static void load_sharded_index(SafeTensorsStore* store, const char* dir_path, const char* index_path) {
    FILE* fp = fopen(index_path, "rb");
    if (!fp) { fprintf(stderr, "failed to open index %s\n", index_path); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char* buf = (char*)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "short read on %s\n", index_path); exit(2); }
    buf[sz] = '\0';
    fclose(fp);

    const char* wm = strstr(buf, "\"weight_map\"");
    if (!wm) { fprintf(stderr, "index json missing weight_map: %s\n", index_path); exit(2); }
    const char* brace = strchr(wm, '{');
    if (!brace) { fprintf(stderr, "malformed weight_map in %s\n", index_path); exit(2); }

    char shard_names[MAX_SHARDS][256];
    int n_names = 0;
    const char* p = brace + 1;
    while (*p && *p != '}') {
        while (*p && *p != '"' && *p != '}') p++;
        if (*p != '"') break;
        p++;
        while (*p && *p != '"') { if (*p == '\\' && *(p + 1)) p += 2; else p++; }
        if (*p != '"') break;
        p++;
        while (*p && *p != ':') p++;
        if (*p != ':') break;
        p++;
        while (*p && *p != '"') p++;
        if (*p != '"') break;
        p++;
        const char* val_start = p;
        while (*p && *p != '"') p++;
        size_t vlen = (size_t)(p - val_start);
        if (*p == '"') p++;
        if (vlen > 0 && vlen < 255) {
            char name[256];
            memcpy(name, val_start, vlen);
            name[vlen] = '\0';
            int found = 0;
            for (int i = 0; i < n_names; ++i) {
                if (strcmp(shard_names[i], name) == 0) { found = 1; break; }
            }
            if (!found) {
                if (n_names >= MAX_SHARDS) { fprintf(stderr, "too many shards (>%d)\n", MAX_SHARDS); exit(2); }
                snprintf(shard_names[n_names++], 256, "%s", name);
            }
        }
    }
    free(buf);
    if (n_names == 0) { fprintf(stderr, "no shards listed in %s\n", index_path); exit(2); }
    qsort(shard_names, (size_t)n_names, 256, cmp_cstr);

    store->is_sharded = 1;
    store->num_shards = n_names;
    store->total_weights_bytes = 0;
    for (int i = 0; i < n_names; ++i) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", dir_path, shard_names[i]);
        open_one_shard(&store->shards[i], full);
        store->total_weights_bytes += store->shards[i].weights_bytes;
    }
}

static void open_safetensors_store(SafeTensorsStore* store, const char* input_path, char* model_dir_out, size_t model_dir_sz) {
    memset(store, 0, sizeof(*store));
    if (is_directory(input_path)) {
        snprintf(model_dir_out, model_dir_sz, "%s", input_path);
        char idx_path[1024], single_path[1024];
        snprintf(idx_path, sizeof(idx_path), "%s/model.safetensors.index.json", input_path);
        snprintf(single_path, sizeof(single_path), "%s/model.safetensors", input_path);
        if (file_exists(idx_path)) {
            load_sharded_index(store, input_path, idx_path);
        } else if (file_exists(single_path)) {
            store->is_sharded = 0;
            store->num_shards = 1;
            open_one_shard(&store->shards[0], single_path);
            store->total_weights_bytes = store->shards[0].weights_bytes;
        } else {
            fprintf(stderr, "directory %s contains neither model.safetensors.index.json nor model.safetensors\n", input_path);
            exit(2);
        }
    } else {
        const char* slash = strrchr(input_path, '/');
        if (slash) {
            size_t dlen = (size_t)(slash - input_path);
            if (dlen >= model_dir_sz) dlen = model_dir_sz - 1;
            memcpy(model_dir_out, input_path, dlen);
            model_dir_out[dlen] = '\0';
        } else {
            snprintf(model_dir_out, model_dir_sz, ".");
        }
        size_t plen = strlen(input_path);
        if (plen > 11 && strcmp(input_path + plen - 11, ".index.json") == 0) {
            load_sharded_index(store, model_dir_out, input_path);
        } else {
            store->is_sharded = 0;
            store->num_shards = 1;
            open_one_shard(&store->shards[0], input_path);
            store->total_weights_bytes = store->shards[0].weights_bytes;
        }
    }
}

static int find_tensor_in_hdr(const char* hdr, const char* name, size_t* s0_out, size_t* s1_out, size_t shape_out[4], int* ndim_out) {
    char pat[256];
    snprintf(pat, sizeof(pat), "\"%s\"", name);
    size_t pat_len = strlen(pat);
    const char* p = hdr;
    while ((p = strstr(p, pat)) != NULL) {
        const char* q = p + pat_len;
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q != ':') { p += pat_len; continue; }
        q++;
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q != '{') { p += pat_len; continue; }
        const char* obj_end = strchr(q, '}');
        if (!obj_end) return 0;

        const char* doff = strstr(q, "\"data_offsets\"");
        if (!doff || doff > obj_end) return 0;
        const char* lb = strchr(doff, '[');
        if (!lb || lb > obj_end) return 0;
        char* end1 = NULL;
        unsigned long long s0 = strtoull(lb + 1, &end1, 10);
        if (!end1) return 0;
        while (*end1 && isspace((unsigned char)*end1)) end1++;
        if (*end1 != ',') return 0;
        unsigned long long s1 = strtoull(end1 + 1, NULL, 10);
        *s0_out = (size_t)s0;
        *s1_out = (size_t)s1;

        if (shape_out && ndim_out) {
            int nd = 0;
            const char* sh = strstr(q, "\"shape\"");
            if (sh && sh < obj_end) {
                const char* slb = strchr(sh, '[');
                const char* srb = slb ? strchr(slb, ']') : NULL;
                if (slb && srb && srb < obj_end) {
                    const char* sp = slb + 1;
                    while (sp < srb && nd < 4) {
                        while (sp < srb && (isspace((unsigned char)*sp) || *sp == ',')) sp++;
                        if (sp >= srb || !isdigit((unsigned char)*sp)) break;
                        char* ep = NULL;
                        unsigned long long dim = strtoull(sp, &ep, 10);
                        shape_out[nd++] = (size_t)dim;
                        sp = ep;
                    }
                }
            }
            *ndim_out = nd;
        }
        return 1;
    }
    return 0;
}

static int find_tensor(const SafeTensorsStore* store, const char* name, int* shard_out, size_t* s0_out, size_t* s1_out, size_t shape_out[4], int* ndim_out) {
    for (int s = 0; s < store->num_shards; ++s) {
        if (find_tensor_in_hdr(store->shards[s].hdr, name, s0_out, s1_out, shape_out, ndim_out)) {
            if (shard_out) *shard_out = s;
            return 1;
        }
    }
    return 0;
}

static CUdeviceptr dev_tensor(const SafeTensorsStore* store, const char* name, size_t expected_elems) {
    int sidx = 0;
    size_t s0 = 0, s1 = 0;
    if (!find_tensor(store, name, &sidx, &s0, &s1, NULL, NULL)) {
        fprintf(stderr, "missing tensor: %s\n", name);
        exit(3);
    }
    if (s1 - s0 != expected_elems * 2) {
        fprintf(stderr, "shape mismatch for %s: got %zu bytes, expected %zu\n", name, s1 - s0, expected_elems * 2);
        exit(3);
    }
    return store->shards[sidx].d_weights + (CUdeviceptr)s0;
}

static const uint16_t* host_tensor(const SafeTensorsStore* store, const char* name) {
    int sidx = 0;
    size_t s0 = 0, s1 = 0;
    if (!find_tensor(store, name, &sidx, &s0, &s1, NULL, NULL)) {
        fprintf(stderr, "missing host tensor: %s\n", name);
        exit(3);
    }
    return (const uint16_t*)(store->shards[sidx].data_base + s0);
}

static double parse_json_number_field(const char* json, const char* key, double default_val) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char* p = strstr(json, pat);
    if (!p) return default_val;
    p += strlen(pat);
    while (*p && (isspace((unsigned char)*p) || *p == ':')) p++;
    char* ep = NULL;
    double v = strtod(p, &ep);
    return (ep != p) ? v : default_val;
}

static void infer_model_config(const SafeTensorsStore* store, const char* model_dir, ModelConfig* cfg) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->norm_eps = 1e-5f;
    cfg->head_dim = 64;

    // Optional config.json hints (norm_eps, head_dim, etc.)
    char cfg_path[1024];
    snprintf(cfg_path, sizeof(cfg_path), "%s/config.json", model_dir);
    if (file_exists(cfg_path)) {
        FILE* fp = fopen(cfg_path, "rb");
        if (fp) {
            fseek(fp, 0, SEEK_END);
            long sz = ftell(fp);
            fseek(fp, 0, SEEK_SET);
            char* buf = (char*)malloc((size_t)sz + 1);
            if (fread(buf, 1, (size_t)sz, fp) == (size_t)sz) {
                buf[sz] = '\0';
                cfg->norm_eps = (float)parse_json_number_field(buf, "norm_eps", 1e-5);
                cfg->head_dim = (int)parse_json_number_field(buf, "head_dim", 64.0);
                cfg->num_layers = (int)parse_json_number_field(buf, "num_hidden_layers", 0.0);
                cfg->hidden_size = (int)parse_json_number_field(buf, "hidden_size", 0.0);
                cfg->vocab_size = (int)parse_json_number_field(buf, "vocab_size", 65536.0);
                cfg->ffn_hidden_size = (int)parse_json_number_field(buf, "intermediate_size", 0.0);
                cfg->w_low_rank_dim = (int)parse_json_number_field(buf, "decay_low_rank_dim", 0.0);
                cfg->a_low_rank_dim = (int)parse_json_number_field(buf, "a_low_rank_dim", 0.0);
                cfg->v_low_rank_dim = (int)parse_json_number_field(buf, "v_low_rank_dim", 0.0);
                cfg->g_low_rank_dim = (int)parse_json_number_field(buf, "gate_low_rank_dim", 0.0);
            }
            free(buf);
            fclose(fp);
        }
    }

    // Authoritative runtime inference directly from loaded SafeTensors shapes
    size_t s0, s1, sh[4] = {0};
    int nd = 0;
    if (find_tensor(store, "model.embeddings.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->vocab_size = (int)sh[0];
        cfg->hidden_size = (int)sh[1];
    }
    if (find_tensor(store, "model.layers.0.attn.r_k", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->num_heads = (int)sh[0];
        cfg->head_dim = (int)sh[1];
    }
    if (find_tensor(store, "model.layers.0.ffn.key.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->ffn_hidden_size = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.w_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->w_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.a_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->a_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.g_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->g_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.1.attn.v_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->v_low_rank_dim = (int)sh[0];
    }
    int nl = 0;
    for (;;) {
        char nm[128];
        snprintf(nm, sizeof(nm), "model.layers.%d.attn.r_proj.weight", nl);
        if (!find_tensor(store, nm, NULL, &s0, &s1, NULL, NULL)) break;
        nl++;
    }
    if (nl > 0) cfg->num_layers = nl;
    if (cfg->head_dim > 0) cfg->num_heads = cfg->hidden_size / cfg->head_dim;

    int ml = cfg->w_low_rank_dim;
    if (cfg->a_low_rank_dim > ml) ml = cfg->a_low_rank_dim;
    if (cfg->v_low_rank_dim > ml) ml = cfg->v_low_rank_dim;
    if (cfg->g_low_rank_dim > ml) ml = cfg->g_low_rank_dim;
    if (ml < 64) ml = 64;
    cfg->max_lora_dim = ml;

    if (cfg->num_layers <= 0 || cfg->hidden_size <= 0 || cfg->ffn_hidden_size <= 0 ||
        cfg->vocab_size <= 0 || cfg->num_heads <= 0 || cfg->head_dim <= 0) {
        fprintf(stderr, "failed to infer valid RWKV-7 config from checkpoint\n");
        exit(3);
    }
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
    ModelConfig cfg;

    fn_cuMemAlloc cuMemAlloc;
    fn_cuMemFree cuMemFree;
    fn_cuMemsetD8 cuMemsetD8;
    fn_cuMemcpyHtoD cuMemcpyHtoD;
    fn_cuMemcpyDtoH cuMemcpyDtoH;
    fn_cuMemcpyDtoD cuMemcpyDtoD;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuCtxSynchronize cuCtxSynchronize;

    CUfunction k_emb, k_ln, k_mv_scalar, k_mv_vec8, k_mv_b16, k_mv_b64, k_mma_b16, k_mma_b64;
    CUfunction k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp;
    CUfunction k_mask_batched, k_argmax, k_argmax_batched;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs* layers;

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_mask_bits, d_tok_hist, d_val_hist;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;
} GpuEngine;

// Multi-threaded CPU FP32 reference helpers for fast step-0 parity check at 1.5B/2.9B/7.2B/13.3B
typedef struct {
    const uint16_t* W;
    const float* x;
    float* y;
    int r0, r1, cols;
} CpuMvTask;

static void* cpu_mv_worker(void* arg) {
    CpuMvTask* t = (CpuMvTask*)arg;
    for (int r = t->r0; r < t->r1; ++r) {
        const uint16_t* row = t->W + (size_t)r * (size_t)t->cols;
        float acc = 0.0f;
        for (int c = 0; c < t->cols; ++c) acc += bf16_to_f32(row[c]) * t->x[c];
        t->y[r] = acc;
    }
    return NULL;
}

static void cpu_matvec(const uint16_t* W, const float* x, float* y, int rows, int cols) {
    if ((size_t)rows * (size_t)cols < 1048576ULL) {
        for (int r = 0; r < rows; ++r) {
            const uint16_t* row = W + (size_t)r * (size_t)cols;
            float acc = 0.0f;
            for (int c = 0; c < cols; ++c) acc += bf16_to_f32(row[c]) * x[c];
            y[r] = acc;
        }
        return;
    }
    pthread_t th[CPU_THREADS];
    CpuMvTask tasks[CPU_THREADS];
    int chunk = (rows + CPU_THREADS - 1) / CPU_THREADS;
    int spawned = 0;
    for (int i = 0; i < CPU_THREADS; ++i) {
        int r0 = i * chunk;
        int r1 = r0 + chunk;
        if (r0 >= rows) break;
        if (r1 > rows) r1 = rows;
        tasks[i].W = W; tasks[i].x = x; tasks[i].y = y;
        tasks[i].r0 = r0; tasks[i].r1 = r1; tasks[i].cols = cols;
        pthread_create(&th[i], NULL, cpu_mv_worker, &tasks[i]);
        spawned++;
    }
    for (int i = 0; i < spawned; ++i) pthread_join(th[i], NULL);
}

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

static void cpu_mix(const float* xn, const float* sh, const uint16_t* xm, float* out, int C) {
    for (int i = 0; i < C; ++i) out[i] = xn[i] + (sh[i] - xn[i]) * bf16_to_f32(xm[i]);
}

static void run_cpu_step0(const SafeTensorsStore* store, const ModelConfig* cfg, uint32_t token, float* logits_out) {
    int C = cfg->hidden_size, F = cfg->ffn_hidden_size, H = cfg->num_heads, D = cfg->head_dim;
    float* x = (float*)malloc((size_t)C * 4);
    float* xn = (float*)malloc((size_t)C * 4);
    float* xm_buf = (float*)malloc((size_t)C * 4);
    float* v_first = (float*)malloc((size_t)C * 4);
    float* r = (float*)malloc((size_t)C * 4);
    float* k = (float*)malloc((size_t)C * 4);
    float* v = (float*)malloc((size_t)C * 4);
    float* w = (float*)malloc((size_t)C * 4);
    float* a = (float*)malloc((size_t)C * 4);
    float* g = (float*)malloc((size_t)C * 4);
    float* o = (float*)malloc((size_t)C * 4);
    float* out_vec = (float*)malloc((size_t)C * 4);
    float* zero_shift = (float*)calloc((size_t)C, 4);
    float* tmp_lora = (float*)malloc((size_t)cfg->max_lora_dim * 4);
    float* ffn_u = (float*)malloc((size_t)F * 4);
    float* keff = (float*)malloc((size_t)D * 4);
    float* y_h = (float*)malloc((size_t)D * 4);

    const uint16_t* emb = host_tensor(store, "model.embeddings.weight");
    for (int i = 0; i < C; ++i) x[i] = bf16_to_f32(emb[(size_t)token * (size_t)C + i]);
    cpu_layernorm(x, host_tensor(store, "model.layers.0.pre_norm.weight"),
                  host_tensor(store, "model.layers.0.pre_norm.bias"), x, C, cfg->norm_eps);

    double gn_eps = (double)D * (double)cfg->norm_eps;
    for (int L = 0; L < cfg->num_layers; ++L) {
        char n[128];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); const uint16_t* anw = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   const uint16_t* anb = host_tensor(store, n);
        cpu_layernorm(x, anw, anb, xn, C, cfg->norm_eps);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, r, C, C);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, k, C, C);

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, v, C, C);
        if (L == 0) {
            memcpy(v_first, v, (size_t)C * 4);
        } else {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, tmp_lora, cfg->v_low_rank_dim, C);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); cpu_matvec(host_tensor(store, n), tmp_lora, o, C, cfg->v_low_rank_dim);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   const uint16_t* vb = host_tensor(store, n);
            for (int i = 0; i < C; ++i) {
                float vg = 1.0f / (1.0f + expf(-(o[i] + bf16_to_f32(vb[i]))));
                v[i] = v[i] + (v_first[i] - v[i]) * vg;
            }
        }

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, tmp_lora, cfg->w_low_rank_dim, C);
        for (int i = 0; i < cfg->w_low_rank_dim; ++i) tmp_lora[i] = tanhf(tmp_lora[i]);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); cpu_matvec(host_tensor(store, n), tmp_lora, w, C, cfg->w_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   const uint16_t* wb = host_tensor(store, n);
        for (int i = 0; i < C; ++i) w[i] = -0.60653067f / (1.0f + expf(-(w[i] + bf16_to_f32(wb[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, tmp_lora, cfg->a_low_rank_dim, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); cpu_matvec(host_tensor(store, n), tmp_lora, a, C, cfg->a_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   const uint16_t* ab = host_tensor(store, n);
        for (int i = 0; i < C; ++i) a[i] = 1.0f / (1.0f + expf(-(a[i] + bf16_to_f32(ab[i]))));

        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, tmp_lora, cfg->g_low_rank_dim, C);
        for (int i = 0; i < cfg->g_low_rank_dim; ++i) tmp_lora[i] = 1.0f / (1.0f + expf(-tmp_lora[i]));
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); cpu_matvec(host_tensor(store, n), tmp_lora, g, C, cfg->g_low_rank_dim);

        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); const uint16_t* ka_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); const uint16_t* rk_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); const uint16_t* gnw = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   const uint16_t* gnb = host_tensor(store, n);

        for (int h = 0; h < H; ++h) {
            int base = h * D;
            float rk_dot = 0.0f, alpha = 0.0f;
            for (int i = 0; i < D; ++i) {
                keff[i] = k[base + i] * (1.0f + (a[base + i] - 1.0f) * bf16_to_f32(ka_w[base + i]));
                rk_dot += r[base + i] * keff[i];
                alpha += r[base + i] * keff[i] * bf16_to_f32(rk_w[base + i]);
            }
            double mean = 0.0;
            for (int i = 0; i < D; ++i) { y_h[i] = rk_dot * v[base + i]; mean += y_h[i]; }
            mean /= (double)D;
            double var = 0.0;
            for (int i = 0; i < D; ++i) { double d = y_h[i] - mean; var += d * d; }
            double inv = 1.0 / sqrt(var / (double)D + gn_eps);
            for (int i = 0; i < D; ++i) {
                float gn = (float)(((double)y_h[i] - mean) * inv * (double)bf16_to_f32(gnw[base + i]) + (double)bf16_to_f32(gnb[base + i]));
                o[base + i] = (gn + alpha * v[base + i]) * g[base + i];
            }
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); cpu_matvec(host_tensor(store, n), o, out_vec, C, C);
        for (int i = 0; i < C; ++i) x[i] += out_vec[i];

        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); const uint16_t* fnw = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   const uint16_t* fnb = host_tensor(store, n);
        cpu_layernorm(x, fnw, fnb, xn, C, cfg->norm_eps);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L); cpu_mix(xn, zero_shift, host_tensor(store, n), xm_buf, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L); cpu_matvec(host_tensor(store, n), xm_buf, ffn_u, F, C);
        for (int i = 0; i < F; ++i) { float u = ffn_u[i] > 0.0f ? ffn_u[i] : 0.0f; ffn_u[i] = u * u; }
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); cpu_matvec(host_tensor(store, n), ffn_u, out_vec, C, F);
        for (int i = 0; i < C; ++i) x[i] += out_vec[i];
    }

    cpu_layernorm(x, host_tensor(store, "model.norm.weight"), host_tensor(store, "model.norm.bias"), xn, C, cfg->norm_eps);
    cpu_matvec(host_tensor(store, "lm_head.weight"), xn, logits_out, cfg->vocab_size, C);

    free(x); free(xn); free(xm_buf); free(v_first); free(r); free(k); free(v);
    free(w); free(a); free(g); free(o); free(out_vec); free(zero_shift);
    free(tmp_lora); free(ffn_u); free(keff); free(y_h);
}

// mode: 0 = scalar B=1, 1 = vec128 B=1, 2 = FP32-unpacked B=16, 3 = FP32-unpacked B=64,
//       4 = Tensor-Core mma.sync BF16 B=64, 5 = Tensor-Core mma.sync BF16 B=16
static void launch_matmul(const GpuEngine* e, int mode, int B, CUdeviceptr W, CUdeviceptr X, CUdeviceptr Y, uint32_t rows, uint32_t cols) {
    if (mode == 0 || (mode == 1 && ((cols & 7u) != 0 || (W & 15ULL) != 0))) {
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
    } else if (mode == 3) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 5) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b16, gx, gy, 1, 128, 1, 1, 0, NULL, a, NULL));
    } else {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
}

static void run_step_gpu(const GpuEngine* e, int mode, int B, CUdeviceptr d_in_toks, int compute_logits, int run_argmax, CUdeviceptr d_out_toks, CUdeviceptr d_out_vals) {
    const ModelConfig* cfg = &e->cfg;
    uint32_t uC = (uint32_t)cfg->hidden_size;
    uint32_t uF = (uint32_t)cfg->ffn_hidden_size;
    uint32_t uV = (uint32_t)cfg->vocab_size;
    uint32_t uH = (uint32_t)cfg->num_heads;
    uint32_t uW = (uint32_t)cfg->w_low_rank_dim;
    uint32_t uA = (uint32_t)cfg->a_low_rank_dim;
    uint32_t uVL = (uint32_t)cfg->v_low_rank_dim;
    uint32_t uG = (uint32_t)cfg->g_low_rank_dim;
    uint32_t uB = (uint32_t)B;

    uint32_t nBC = (uint32_t)(B * cfg->hidden_size);
    uint32_t nBF = (uint32_t)(B * cfg->ffn_hidden_size);
    uint32_t nBW = (uint32_t)(B * cfg->w_low_rank_dim);
    uint32_t nBG = (uint32_t)(B * cfg->g_low_rank_dim);
    float eps = cfg->norm_eps;

    unsigned gC = (uC + 255u) / 256u;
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

    size_t shift_layer_bytes = (size_t)B * (size_t)cfg->hidden_size * 4;
    size_t H_layer_bytes = (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4;

    for (int L = 0; L < cfg->num_layers; ++L) {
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
        launch_matmul(e, mode, B, lp->r_proj, d_xm, d_r, uC, uC);

        { CUdeviceptr xm = lp->x_k; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->k_proj, d_xm, d_k, uC, uC);

        { CUdeviceptr xm = lp->x_v; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->v_proj, d_xm, d_v, uC, uC);
        if (L == 0) {
            void* a[] = { &d_vf, &d_v, &nBC };
            CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        } else {
            launch_matmul(e, mode, B, lp->v_l0, d_xm, d_lora, uVL, uC);
            launch_matmul(e, mode, B, lp->v_l2, d_lora, d_o, uC, uVL);
            { CUdeviceptr vb = lp->v_b2; void* a[] = { &d_o, &vb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
            { void* a[] = { &d_v, &d_vf, &d_o, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_lv, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        }

        { CUdeviceptr xm = lp->x_w; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l0, d_xm, d_lora, uW, uC);
        { void* a[] = { &d_lora, &nBW }; CHECK_CU(e->cuLaunchKernel(e->k_tanh, gBW, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l2, d_lora, d_w, uC, uW);
        { CUdeviceptr wb = lp->w_b2; void* a[] = { &d_w, &wb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_wd, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_a; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->a_l0, d_xm, d_lora, uA, uC);
        launch_matmul(e, mode, B, lp->a_l2, d_lora, d_a, uC, uA);
        { CUdeviceptr ab = lp->a_b2; void* a[] = { &d_a, &ab, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_g; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l0, d_xm, d_lora, uG, uC);
        { void* a[] = { &d_lora, &nBG }; CHECK_CU(e->cuLaunchKernel(e->k_sig, gBG, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l2, d_lora, d_g, uC, uG);

        { void* a[] = { &d_ash, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        {
            CUdeviceptr kk = lp->k_k, ka = lp->k_a, rk = lp->r_k, gnw = lp->gn_w, gnb = lp->gn_b;
            void* a[] = { &d_r, &d_k, &d_v, &d_w, &d_a, &d_g, &kk, &ka, &rk, &gnw, &gnb, &d_HL, &d_o, &uC, &uH };
            CHECK_CU(e->cuLaunchKernel(e->k_wkv7, (unsigned)cfg->num_heads, uBu, 1, (unsigned)cfg->head_dim, 1, 1, 0, NULL, a, NULL));
        }

        launch_matmul(e, mode, B, lp->o_proj, d_o, d_out, uC, uC);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr nw = lp->ffn_norm_w, nb = lp->ffn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->ffn_xk; void* a[] = { &d_xn, &d_fsh, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &d_fsh, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_key, d_xm, d_ffnu, uF, uC);
        { void* a[] = { &d_ffnu, &nBF }; CHECK_CU(e->cuLaunchKernel(e->k_sqrelu, gBF, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_val, d_ffnu, d_out, uC, uF);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
    }

    if (compute_logits) {
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, nw = e->d_norm_w, nb = e->d_norm_b, d_l = e->d_logits;
        { void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, e->d_lm_head, d_xn, d_l, uV, uC);
        if (run_argmax) {
            void* a[] = { &d_l, &uB, &uV, &d_out_toks, &d_out_vals };
            CHECK_CU(e->cuLaunchKernel(e->k_argmax_batched, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
    }
}

static void reset_state(const GpuEngine* e, int B) {
    const ModelConfig* cfg = &e->cfg;
    CHECK_CU(e->cuMemsetD8(e->d_att_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_ffn_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_H, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4));
}

// GPU-resident STATE_FORK: copies recurrent state (att_shift, ffn_shift, H) of stream `src`
// into streams `dst_start .. dst_start + dst_count - 1` within active batch size `B` via cuMemcpyDtoD.
static double state_fork_gpu(const GpuEngine* e, int B, int src, int dst_start, int dst_count) {
    const ModelConfig* cfg = &e->cfg;
    size_t shift_elem = (size_t)cfg->hidden_size * 4;
    size_t shift_layer = (size_t)B * shift_elem;
    size_t H_elem = (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4;
    size_t H_layer = (size_t)B * H_elem;
    size_t logits_elem = (size_t)cfg->vocab_size * 4;

    double t0 = now_ms();
    for (int L = 0; L < cfg->num_layers; ++L) {
        CUdeviceptr ash_base = e->d_att_shift + (CUdeviceptr)((size_t)L * shift_layer);
        CUdeviceptr fsh_base = e->d_ffn_shift + (CUdeviceptr)((size_t)L * shift_layer);
        CUdeviceptr H_base   = e->d_H         + (CUdeviceptr)((size_t)L * H_layer);

        CUdeviceptr ash_src = ash_base + (CUdeviceptr)((size_t)src * shift_elem);
        CUdeviceptr fsh_src = fsh_base + (CUdeviceptr)((size_t)src * shift_elem);
        CUdeviceptr H_src   = H_base   + (CUdeviceptr)((size_t)src * H_elem);

        for (int k = 0; k < dst_count; ++k) {
            int dst = dst_start + k;
            if (dst == src || dst < 0 || dst >= B) continue;
            CHECK_CU(e->cuMemcpyDtoD(ash_base + (CUdeviceptr)((size_t)dst * shift_elem), ash_src, shift_elem));
            CHECK_CU(e->cuMemcpyDtoD(fsh_base + (CUdeviceptr)((size_t)dst * shift_elem), fsh_src, shift_elem));
            CHECK_CU(e->cuMemcpyDtoD(H_base   + (CUdeviceptr)((size_t)dst * H_elem),     H_src,   H_elem));
        }
    }
    CUdeviceptr l_src = e->d_logits + (CUdeviceptr)((size_t)src * logits_elem);
    for (int k = 0; k < dst_count; ++k) {
        int dst = dst_start + k;
        if (dst == src || dst < 0 || dst >= B) continue;
        CHECK_CU(e->cuMemcpyDtoD(e->d_logits + (CUdeviceptr)((size_t)dst * logits_elem), l_src, logits_elem));
    }
    CHECK_CU(e->cuCtxSynchronize());
    return now_ms() - t0;
}

static void print_u32_arr(const uint32_t* arr, int n) {
    putchar('[');
    for (int i = 0; i < n; ++i) { if (i) putchar(','); printf("%u", arr[i]); }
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

typedef struct {
    double max_abs_err;
    double mean_abs_err;
    double cosine_sim;
    uint32_t gpu_top1;
    uint32_t cpu_top1;
    int top1_match;
    int nonfinite_count;
} ParityStats;

static ParityStats compare_logits_f32(const float* gpu_l, const float* cpu_l, int vocab_size, uint32_t gpu_top1) {
    ParityStats st;
    memset(&st, 0, sizeof(st));
    st.gpu_top1 = gpu_top1;
    double sum_err = 0.0, dot = 0.0, ng = 0.0, nc = 0.0;
    float best_cv = -1e30f;
    uint32_t best_c = 0;
    for (int i = 0; i < vocab_size; ++i) {
        double gv = (double)gpu_l[i], cv = (double)cpu_l[i];
        double err = fabs(gv - cv);
        if (!isfinite(gv) || !isfinite(cv) || !isfinite(err)) {
            st.nonfinite_count++;
        } else if (err > st.max_abs_err) {
            st.max_abs_err = err;
        }
        sum_err += err;
        dot += gv * cv;
        ng += gv * gv;
        nc += cv * cv;
        if (cpu_l[i] > best_cv) { best_cv = cpu_l[i]; best_c = (uint32_t)i; }
    }
    st.mean_abs_err = sum_err / (double)vocab_size;
    st.cosine_sim = (ng > 0.0 && nc > 0.0) ? (dot / (sqrt(ng) * sqrt(nc))) : 0.0;
    st.cpu_top1 = best_c;
    st.top1_match = (gpu_top1 == best_c) ? 1 : 0;
    return st;
}

static double selftest_mma_one(const GpuEngine* e, int mode, uint32_t B, uint32_t M, uint32_t K, int* nonfinite_out) {
    float* h_X = (float*)malloc((size_t)B * K * 4);
    uint16_t* h_W = (uint16_t*)malloc((size_t)M * K * 2);
    float* h_Y = (float*)calloc((size_t)B * M, 4);

    for (uint32_t b = 0; b < B; ++b)
        for (uint32_t k = 0; k < K; ++k)
            h_X[b * K + k] = (float)((int)(((b * 13 + k * 7 + (k & 1) * 19) % 31) - 15)) * 0.125f;
    for (uint32_t m = 0; m < M; ++m)
        for (uint32_t k = 0; k < K; ++k)
            h_W[m * K + k] = f32_to_bf16_rn((float)((int)(((m * 11 + k * 5 + (m & 1) * 13) % 29) - 14)) * 0.125f);

    CUdeviceptr d_W, d_X, d_Y;
    CHECK_CU(e->cuMemAlloc(&d_W, (size_t)M * K * 2));
    CHECK_CU(e->cuMemAlloc(&d_X, (size_t)B * K * 4));
    CHECK_CU(e->cuMemAlloc(&d_Y, (size_t)B * M * 4));
    CHECK_CU(e->cuMemcpyHtoD(d_W, h_W, (size_t)M * K * 2));
    CHECK_CU(e->cuMemcpyHtoD(d_X, h_X, (size_t)B * K * 4));

    launch_matmul(e, mode, (int)B, d_W, d_X, d_Y, M, K);
    CHECK_CU(e->cuCtxSynchronize());
    CHECK_CU(e->cuMemcpyDtoH(h_Y, d_Y, (size_t)B * M * 4));

    double max_err = 0.0;
    int nf = 0;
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
            if (!isfinite(got) || !isfinite(ref) || !isfinite(err)) nf++;
            else if (err > max_err) max_err = err;
        }
    }
    CHECK_CU(e->cuMemFree(d_W));
    CHECK_CU(e->cuMemFree(d_X));
    CHECK_CU(e->cuMemFree(d_Y));
    free(h_X); free(h_W); free(h_Y);
    *nonfinite_out = nf;
    return max_err;
}

static void run_selftest_mma(const GpuEngine* e) {
    int nf16 = 0, nf64 = 0;
    double err16 = selftest_mma_one(e, 5, 16, 96, 64, &nf16);
    double err64 = selftest_mma_one(e, 4, 64, 96, 64, &nf64);
    int passed = (nf16 == 0 && nf64 == 0 && err16 < 1e-4 && err64 < 1e-4);
    printf("{\"event\":\"selftest_mma\",\"passed\":%s,\"b16\":{\"B\":16,\"M\":96,\"K\":64,\"max_abs_err\":%.6e,\"nonfinite\":%d},\"b64\":{\"B\":64,\"M\":96,\"K\":64,\"max_abs_err\":%.6e,\"nonfinite\":%d}}\n",
           passed ? "true" : "false", err16, nf16, err64, nf64);
    fflush(stdout);
}

static void run_selftest_state_fork(const GpuEngine* e, const uint32_t* p0, int p0_len) {
    const int B = 16;
    reset_state(e, B);
    uint32_t toks[16];
    for (int step = 0; step < p0_len; ++step) {
        for (int b = 0; b < B; ++b) toks[b] = (b == 0) ? p0[step] : 1u;
        CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, toks, (size_t)B * 4));
        int is_last = (step == p0_len - 1);
        run_step_gpu(e, 5, B, e->d_tok_hist, is_last, is_last,
                     e->d_tok_hist + (CUdeviceptr)((size_t)B * 4),
                     e->d_val_hist + (CUdeviceptr)((size_t)B * 4));
    }
    CHECK_CU(e->cuCtxSynchronize());
    uint32_t pre_out[16];
    CHECK_CU(e->cuMemcpyDtoH(pre_out, e->d_tok_hist + (CUdeviceptr)((size_t)B * 4), (size_t)B * 4));
    uint32_t parent_tok = pre_out[0];

    // Fork stream 0 into streams 1..15
    double fork_ms = state_fork_gpu(e, B, 0, 1, 15);

    // Step 1: stream 0 and stream 1 both receive parent_tok; stream 2 receives a distinct token
    uint32_t alt_tok = (parent_tok == 42u) ? 43u : 42u;
    for (int b = 0; b < B; ++b) toks[b] = (b == 2) ? alt_tok : parent_tok;
    CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, toks, (size_t)B * 4));
    run_step_gpu(e, 5, B, e->d_tok_hist, 1, 1,
                 e->d_tok_hist + (CUdeviceptr)((size_t)B * 4),
                 e->d_val_hist + (CUdeviceptr)((size_t)B * 4));
    CHECK_CU(e->cuCtxSynchronize());

    uint32_t post_out[16];
    float post_val[16];
    CHECK_CU(e->cuMemcpyDtoH(post_out, e->d_tok_hist + (CUdeviceptr)((size_t)B * 4), (size_t)B * 4));
    CHECK_CU(e->cuMemcpyDtoH(post_val, e->d_val_hist + (CUdeviceptr)((size_t)B * 4), (size_t)B * 4));

    int clone_exact = (post_out[0] == post_out[1] && fabsf(post_val[0] - post_val[1]) < 1e-5f);
    int all_clones_match = 1;
    for (int b = 3; b < B; ++b) {
        if (post_out[b] != post_out[0]) all_clones_match = 0;
    }
    int diverged_branch_ok = (post_out[2] != post_out[0] || fabsf(post_val[2] - post_val[0]) > 1e-3f);
    int passed = (clone_exact && all_clones_match && diverged_branch_ok);
    printf("{\"event\":\"selftest_state_fork\",\"passed\":%s,\"B\":%d,\"fork_ms\":%.3f,\"parent_tok\":%u,\"stream0_next\":%u,\"stream1_next\":%u,\"stream2_alt_next\":%u,\"all_clones_match\":%s,\"diverged_branch_ok\":%s}\n",
           passed ? "true" : "false", B, fork_ms, parent_tok, post_out[0], post_out[1], post_out[2],
           all_clones_match ? "true" : "false", diverged_branch_ok ? "true" : "false");
    fflush(stdout);
}

typedef struct {
    double decode_ms;
    double decode_tok_s;
    uint32_t gen_ids[64];
    ParityStats step0;
} B1Result;

static B1Result run_b1_vec(const GpuEngine* e, const float* cpu_step0_ref, const uint32_t* prompt, int prompt_len, int gen_tokens) {
    B1Result res;
    memset(&res, 0, sizeof(res));
    reset_state(e, 1);
    CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, prompt, (size_t)prompt_len * 4));

    for (int step = 0; step < prompt_len - 1; ++step) {
        int do_ver = (step == 0 && cpu_step0_ref != NULL);
        CUdeviceptr d_in = e->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
        CUdeviceptr d_oi = e->d_tok_hist + (CUdeviceptr)((size_t)(prompt_len + gen_tokens + 2) * 4);
        CUdeviceptr d_ov = e->d_val_hist + (CUdeviceptr)((size_t)(prompt_len + gen_tokens + 2) * 4);
        run_step_gpu(e, 1, 1, d_in, do_ver, do_ver, d_oi, d_ov);
        if (do_ver) {
            CHECK_CU(e->cuCtxSynchronize());
            uint32_t gtok = 0;
            CHECK_CU(e->cuMemcpyDtoH(&gtok, d_oi, 4));
            float* gpu_l = (float*)malloc((size_t)e->cfg.vocab_size * 4);
            CHECK_CU(e->cuMemcpyDtoH(gpu_l, e->d_logits, (size_t)e->cfg.vocab_size * 4));
            res.step0 = compare_logits_f32(gpu_l, cpu_step0_ref, e->cfg.vocab_size, gtok);
            free(gpu_l);
            if (res.step0.nonfinite_count > 0) {
                printf("{\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\",\"nonfinite_count\":%d}\n", res.step0.nonfinite_count);
                fflush(stdout);
                exit(1);
            }
        }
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
    int B;
    int decode_steps;
    double decode_ms;
    double aggregate_tok_s;
    double per_stream_tok_s;
    uint32_t stream0_ids[64];
    uint32_t stream1_ids[64];
    ParityStats step0;
    int has_step0;
} BatchedResult;

static BatchedResult run_batched_mode(
    const GpuEngine* e,
    const float* cpu_step0_ref,
    int mode,
    int B,
    const uint32_t* p0, int p0_len,
    const uint32_t* p1, int p1_len,
    int gen_tokens
) {
    BatchedResult res;
    memset(&res, 0, sizeof(res));
    res.B = B;
    reset_state(e, B);

    int max_p = (p0_len > p1_len) ? p0_len : p1_len;
    int min_p = (p0_len < p1_len) ? p0_len : p1_len;
    uint32_t cur_toks[MAX_B], next_toks[MAX_B];
    memset(next_toks, 0, sizeof(next_toks));
    int s0_pos = 0, s1_pos = 0;

    for (int step = 0; step < max_p; ++step) {
        for (int b = 0; b < B; ++b) {
            if ((b & 1) == 0) cur_toks[b] = (step < p0_len) ? p0[step] : next_toks[b];
            else              cur_toks[b] = (step < p1_len) ? p1[step] : next_toks[b];
        }
        CHECK_CU(e->cuMemcpyHtoD(e->d_tok_hist, cur_toks, (size_t)B * 4));
        int do_ver = (step == 0 && cpu_step0_ref != NULL);
        int need_logits = (step >= min_p - 1) || do_ver;
        CUdeviceptr d_oi = e->d_tok_hist + (CUdeviceptr)((size_t)B * 4);
        CUdeviceptr d_ov = e->d_val_hist + (CUdeviceptr)((size_t)B * 4);
        run_step_gpu(e, mode, B, e->d_tok_hist, need_logits, need_logits, d_oi, d_ov);
        if (do_ver) {
            CHECK_CU(e->cuCtxSynchronize());
            uint32_t gtok0 = 0;
            CHECK_CU(e->cuMemcpyDtoH(&gtok0, d_oi, 4));
            float* gpu_l = (float*)malloc((size_t)e->cfg.vocab_size * 4);
            CHECK_CU(e->cuMemcpyDtoH(gpu_l, e->d_logits, (size_t)e->cfg.vocab_size * 4));
            res.step0 = compare_logits_f32(gpu_l, cpu_step0_ref, e->cfg.vocab_size, gtok0);
            res.has_step0 = 1;
            free(gpu_l);
            if (res.step0.nonfinite_count > 0) {
                printf("{\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\",\"nonfinite_count\":%d}\n", res.step0.nonfinite_count);
                fflush(stdout);
                exit(1);
            }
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
    if (decode_steps < 16) decode_steps = 16;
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

    uint32_t* hist = (uint32_t*)malloc((size_t)(decode_steps + 1) * (size_t)B * 4);
    CHECK_CU(e->cuMemcpyDtoH(hist, e->d_tok_hist, (size_t)(decode_steps + 1) * (size_t)B * 4));
    for (int g = 1; g <= decode_steps; ++g) {
        if (s0_pos < gen_tokens) res.stream0_ids[s0_pos++] = hist[g * B + 0];
        if (s1_pos < gen_tokens) res.stream1_ids[s1_pos++] = hist[g * B + 1];
    }
    free(hist);
    return res;
}

static const char* ALL_KERNEL_NAMES[21] = {
    "noble_bf16_embed_lookup_batched",
    "noble_layernorm_f32_batched",
    "noble_bf16_matvec_scalar",
    "noble_bf16x8_matvec",
    "noble_bf16_matvec_batched",
    "noble_bf16_gemm_b64",
    "noble_bf16_mma_b16",
    "noble_bf16_mma_b64",
    "noble_token_shift_mix_batched",
    "noble_wkv7_g1j_step_scaled",
    "noble_w_decay_from_raw_batched",
    "noble_add_bias_sigmoid_batched",
    "noble_tanh_f32",
    "noble_sigmoid_f32",
    "noble_lerp_v_first",
    "noble_sqrelu_f32",
    "noble_add_inplace_f32",
    "noble_copy_f32",
    "noble_apply_logit_mask_batched_f32",
    "noble_argmax_f32_batched",
    "noble_argmax_batched_f32"
};

static int run_verify_ptx_mode(const char* ptx_path) {
    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END); long ptx_sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0'; fclose(fp);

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
    fn_cuFuncGetAttribute p_cuFuncGetAttribute = (fn_cuFuncGetAttribute)dlsym(lib, "cuFuncGetAttribute");

    CHECK_CU(p_cuInit(0));
    CUdevice dev = 0; CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0}; CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL; CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

    CUmodule mod = NULL;
    char info_log[16384] = {0};
    char err_log[8192] = {0};
    // CU_JIT_INFO_LOG_BUFFER=3, CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES=4,
    // CU_JIT_ERROR_LOG_BUFFER=5, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES=6, CU_JIT_LOG_VERBOSE=12
    int opts[5] = { 3, 4, 5, 6, 12 };
    void* opt_vals[5] = {
        info_log, (void*)(uintptr_t)sizeof(info_log),
        err_log, (void*)(uintptr_t)sizeof(err_log),
        (void*)(uintptr_t)1
    };
    double t0 = now_ms();
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 5, opts, opt_vals);
    double jit_ms = now_ms() - t0;
    if (mrc != 0) {
        fprintf(stderr, "PTX JIT verification failed (%d): %s\n", mrc, err_log);
        free(ptx_src);
        return 3;
    }

    printf("{\"status\":\"ok\",\"device\":\"%s\",\"ptx_bytes\":%ld,\"jit_ms\":%.2f,\"kernels_verified\":21,\"kernels\":[",
           dev_name, ptx_sz, jit_ms);
    for (int i = 0; i < 21; ++i) {
        CUfunction fn = NULL;
        CHECK_CU(p_cuModuleGetFunction(&fn, mod, ALL_KERNEL_NAMES[i]));
        int num_regs = 0, smem = 0, max_threads = 0;
        if (p_cuFuncGetAttribute) {
            (void)p_cuFuncGetAttribute(&num_regs, 4, fn);
            (void)p_cuFuncGetAttribute(&smem, 1, fn);
            (void)p_cuFuncGetAttribute(&max_threads, 0, fn);
        }
        if (i) putchar(',');
        printf("{\"name\":\"%s\",\"num_regs\":%d,\"shared_bytes\":%d,\"max_threads\":%d}",
               ALL_KERNEL_NAMES[i], num_regs, smem, max_threads);
    }
    printf("]}\n");
    fflush(stdout);
    free(ptx_src);
    return 0;
}

static int run_selftest_sharded_mode(const char* sharded_dir) {
    SafeTensorsStore store;
    char model_dir[1024];
    open_safetensors_store(&store, sharded_dir, model_dir, sizeof(model_dir));
    ModelConfig cfg;
    infer_model_config(&store, model_dir, &cfg);

    const uint16_t* emb = host_tensor(&store, "model.embeddings.weight");
    const uint16_t* lmh = host_tensor(&store, "lm_head.weight");
    float v_emb = bf16_to_f32(emb[0]);
    float v_lmh = bf16_to_f32(lmh[0]);

    printf("{\"status\":\"ok\",\"is_sharded\":%s,\"num_shards\":%d,\"total_weights_bytes\":%zu,\"num_layers\":%d,\"hidden_size\":%d,\"ffn_hidden_size\":%d,\"g_low_rank_dim\":%d,\"emb0\":%.4f,\"lm_head0\":%.4f}\n",
           store.is_sharded ? "true" : "false", store.num_shards, store.total_weights_bytes,
           cfg.num_layers, cfg.hidden_size, cfg.ffn_hidden_size, cfg.g_low_rank_dim, v_emb, v_lmh);
    fflush(stdout);
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3 && strcmp(argv[1], "--verify-ptx") == 0) {
        return run_verify_ptx_mode(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--selftest-sharded") == 0) {
        return run_selftest_sharded_mode(argv[2]);
    }
    if (argc < 3) {
        fprintf(stderr, "Usage:\n  %s --verify-ptx <ptx_path>\n  %s --selftest-sharded <sharded_dir>\n  %s <ptx_path> <model_dir_or_safetensors>\n", argv[0], argv[0], argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* model_input = argv[2];

    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END); long ptx_sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0'; fclose(fp);

    double t_load0 = now_ms();
    SafeTensorsStore store;
    char model_dir[1024];
    open_safetensors_store(&store, model_input, model_dir, sizeof(model_dir));

    ModelConfig cfg;
    infer_model_config(&store, model_dir, &cfg);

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
    eng.cfg = cfg;
    eng.cuMemAlloc = (fn_cuMemAlloc)dlsym(lib, "cuMemAlloc_v2");
    eng.cuMemFree = (fn_cuMemFree)dlsym(lib, "cuMemFree_v2");
    eng.cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    eng.cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    eng.cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    eng.cuMemcpyDtoD = (fn_cuMemcpyDtoD)dlsym(lib, "cuMemcpyDtoD_v2");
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
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_scalar, mod, "noble_bf16_matvec_scalar"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_vec8, mod, "noble_bf16x8_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b16, mod, "noble_bf16_matvec_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b64, mod, "noble_bf16_gemm_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b16, mod, "noble_bf16_mma_b16"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b64, mod, "noble_bf16_mma_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mix, mod, "noble_token_shift_mix_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wkv7, mod, "noble_wkv7_g1j_step_scaled"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wd, mod, "noble_w_decay_from_raw_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_absig, mod, "noble_add_bias_sigmoid_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mask_batched, mod, "noble_apply_logit_mask_batched_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax, mod, "noble_argmax_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax_batched, mod, "noble_argmax_batched_f32"));

    for (int s = 0; s < store.num_shards; ++s) {
        CHECK_CU(eng.cuMemAlloc(&store.shards[s].d_weights, store.shards[s].weights_bytes));
        CHECK_CU(eng.cuMemcpyHtoD(store.shards[s].d_weights, store.shards[s].data_base, store.shards[s].weights_bytes));
        (void)posix_madvise((void*)store.shards[s].mapped, store.shards[s].file_size, POSIX_MADV_DONTNEED);
    }

    size_t C = (size_t)cfg.hidden_size;
    size_t F = (size_t)cfg.ffn_hidden_size;
    size_t V = (size_t)cfg.vocab_size;

    eng.d_emb = dev_tensor(&store, "model.embeddings.weight", V * C);
    eng.d_pre_w = dev_tensor(&store, "model.layers.0.pre_norm.weight", C);
    eng.d_pre_b = dev_tensor(&store, "model.layers.0.pre_norm.bias", C);
    eng.d_norm_w = dev_tensor(&store, "model.norm.weight", C);
    eng.d_norm_b = dev_tensor(&store, "model.norm.bias", C);
    eng.d_lm_head = dev_tensor(&store, "lm_head.weight", V * C);

    eng.layers = (LayerPtrs*)calloc((size_t)cfg.num_layers, sizeof(LayerPtrs));
    for (int L = 0; L < cfg.num_layers; ++L) {
        char n[128];
        LayerPtrs* lp = &eng.layers[L];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); lp->attn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   lp->attn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); lp->x_r = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); lp->x_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); lp->x_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); lp->x_v = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); lp->x_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); lp->x_g = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); lp->r_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); lp->k_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); lp->v_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); lp->o_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); lp->w_l0 = dev_tensor(&store, n, (size_t)cfg.w_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); lp->w_l2 = dev_tensor(&store, n, C * (size_t)cfg.w_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   lp->w_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); lp->a_l0 = dev_tensor(&store, n, (size_t)cfg.a_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); lp->a_l2 = dev_tensor(&store, n, C * (size_t)cfg.a_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   lp->a_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); lp->g_l0 = dev_tensor(&store, n, (size_t)cfg.g_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); lp->g_l2 = dev_tensor(&store, n, C * (size_t)cfg.g_low_rank_dim);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); lp->v_l0 = dev_tensor(&store, n, (size_t)cfg.v_low_rank_dim * C);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); lp->v_l2 = dev_tensor(&store, n, C * (size_t)cfg.v_low_rank_dim);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   lp->v_b2 = dev_tensor(&store, n, C);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); lp->k_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); lp->k_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); lp->r_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); lp->gn_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   lp->gn_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); lp->ffn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   lp->ffn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         lp->ffn_xk = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  lp->ffn_key = dev_tensor(&store, n, F * C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); lp->ffn_val = dev_tensor(&store, n, C * F);
    }

    size_t mask_words = (V + 31) / 32;
    CHECK_CU(eng.cuMemAlloc(&eng.d_x,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_xn,   (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_xm,   (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_vf,   (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_r,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_k,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_v,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_w,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_a,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_g,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_o,    (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_out,  (size_t)MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_lora, (size_t)MAX_B * (size_t)cfg.max_lora_dim * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_ffnu, (size_t)MAX_B * F * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_logits, (size_t)MAX_B * V * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_mask_bits, (size_t)MAX_B * mask_words * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_tok_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_val_hist, (size_t)128 * MAX_B * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_att_shift, (size_t)cfg.num_layers * MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_ffn_shift, (size_t)cfg.num_layers * MAX_B * C * 4));
    CHECK_CU(eng.cuMemAlloc(&eng.d_H, (size_t)cfg.num_layers * MAX_B * (size_t)cfg.num_heads * (size_t)cfg.head_dim * (size_t)cfg.head_dim * 4));

    double load_ms = now_ms() - t_load0;
    printf("{\"event\":\"ready\",\"device\":\"%s\",\"is_sharded\":%s,\"num_shards\":%d,\"weights_bytes\":%zu,\"load_ms\":%.2f,\"kernels\":21,\"inferred_config\":{\"num_layers\":%d,\"hidden_size\":%d,\"num_heads\":%d,\"head_dim\":%d,\"ffn_hidden_size\":%d,\"vocab_size\":%d,\"w_low_rank_dim\":%d,\"a_low_rank_dim\":%d,\"v_low_rank_dim\":%d,\"g_low_rank_dim\":%d,\"norm_eps\":%.6e}}\n",
           dev_name, store.is_sharded ? "true" : "false", store.num_shards, store.total_weights_bytes, load_ms,
           cfg.num_layers, cfg.hidden_size, cfg.num_heads, cfg.head_dim, cfg.ffn_hidden_size, cfg.vocab_size,
           cfg.w_low_rank_dim, cfg.a_low_rank_dim, cfg.v_low_rank_dim, cfg.g_low_rank_dim, (double)cfg.norm_eps);
    fflush(stdout);

    char* line = NULL;
    size_t cap = 0;
    ssize_t nread;
    while ((nread = getline(&line, &cap, stdin)) != -1) {
        while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) line[--nread] = '\0';
        if (nread == 0) continue;

        if (strcmp(line, "QUIT") == 0) {
            printf("{\"event\":\"quit\"}\n"); fflush(stdout); break;
        } else if (strcmp(line, "SELFTEST_MMA") == 0) {
            run_selftest_mma(&eng);
        } else if (strncmp(line, "SELFTEST_STATE_FORK ", 20) == 0) {
            uint32_t p0[64];
            int p0_len = parse_csv_u32(line + 20, p0, 64);
            if (p0_len <= 0) { printf("{\"event\":\"error\",\"error\":\"empty prompt\"}\n"); fflush(stdout); continue; }
            run_selftest_state_fork(&eng, p0, p0_len);
        } else if (strncmp(line, "STATE_FORK ", 11) == 0) {
            int B = 16, src = 0, dst_start = 1, dst_count = 1;
            int nargs = sscanf(line + 11, "%d %d %d %d", &B, &src, &dst_start, &dst_count);
            if (nargs < 3 || B <= 0 || B > MAX_B || src < 0 || src >= B) {
                printf("{\"event\":\"error\",\"error\":\"usage: STATE_FORK <B> <src> <dst_start> [dst_count]\"}\n");
                fflush(stdout);
                continue;
            }
            double fork_ms = state_fork_gpu(&eng, B, src, dst_start, dst_count);
            printf("{\"event\":\"state_fork\",\"B\":%d,\"src\":%d,\"dst_start\":%d,\"dst_count\":%d,\"fork_ms\":%.3f}\n",
                   B, src, dst_start, dst_count, fork_ms);
            fflush(stdout);
        } else if (strncmp(line, "BENCH_SCALE ", 12) == 0) {
            char* p = line + 12;
            char* sp1 = strchr(p, ' ');
            if (!sp1) { printf("{\"event\":\"error\",\"error\":\"bad BENCH_SCALE\"}\n"); fflush(stdout); continue; }
            *sp1 = '\0';
            int gen_tokens = atoi(p);
            char* p0_s = sp1 + 1;
            char* sp2 = strchr(p0_s, ' ');
            if (!sp2) { printf("{\"event\":\"error\",\"error\":\"bad BENCH_SCALE prompts\"}\n"); fflush(stdout); continue; }
            *sp2 = '\0';
            char* p1_s = sp2 + 1;
            uint32_t p0[64], p1[64];
            int p0_len = parse_csv_u32(p0_s, p0, 64);
            int p1_len = parse_csv_u32(p1_s, p1, 64);
            if (gen_tokens <= 0 || gen_tokens > 48 || p0_len <= 0 || p1_len <= 0) {
                printf("{\"event\":\"error\",\"error\":\"invalid BENCH_SCALE args\"}\n");
                fflush(stdout);
                continue;
            }

            // Compute multi-threaded CPU FP32 step-0 65,536-logit ground truth ONCE
            double t_cpu0 = now_ms();
            float* cpu_l = (float*)malloc(V * 4);
            run_cpu_step0(&store, &cfg, p0[0], cpu_l);
            double cpu_step0_ms = now_ms() - t_cpu0;
            for (int s = 0; s < store.num_shards; ++s) {
                (void)posix_madvise((void*)store.shards[s].mapped, store.shards[s].file_size, POSIX_MADV_DONTNEED);
            }

            // 1. B=1 BF16x8 Coalesced GEMV (warmup + timed P0 with step-0 verify + P1)
            (void)run_b1_vec(&eng, NULL, p0, p0_len, 4);
            B1Result b1_p0 = run_b1_vec(&eng, cpu_l, p0, p0_len, gen_tokens);
            B1Result b1_p1 = run_b1_vec(&eng, NULL, p1, p1_len, gen_tokens);

            // 2. B=16 Tensor-Core mma.sync BF16
            (void)run_batched_mode(&eng, NULL, 5, 16, p0, p0_len, p1, p1_len, 4);
            BatchedResult b16_mma = run_batched_mode(&eng, cpu_l, 5, 16, p0, p0_len, p1, p1_len, gen_tokens);

            // 3. B=64 FP32-unpacked baseline
            (void)run_batched_mode(&eng, NULL, 3, 64, p0, p0_len, p1, p1_len, 4);
            BatchedResult b64_f32 = run_batched_mode(&eng, NULL, 3, 64, p0, p0_len, p1, p1_len, gen_tokens);

            // 4. B=64 Tensor-Core mma.sync BF16 (with step-0 verify vs CPU FP32)
            (void)run_batched_mode(&eng, NULL, 4, 64, p0, p0_len, p1, p1_len, 4);
            BatchedResult b64_mma = run_batched_mode(&eng, cpu_l, 4, 64, p0, p0_len, p1, p1_len, gen_tokens);

            free(cpu_l);

            int b16_s0_m = 0, b16_s1_m = 0, b64_s0_m = 0, b64_s1_m = 0, f32_s0_m = 0, f32_s1_m = 0;
            for (int i = 0; i < gen_tokens; ++i) {
                if (b16_mma.stream0_ids[i] == b1_p0.gen_ids[i]) b16_s0_m++;
                if (b16_mma.stream1_ids[i] == b1_p1.gen_ids[i]) b16_s1_m++;
                if (b64_mma.stream0_ids[i] == b1_p0.gen_ids[i]) b64_s0_m++;
                if (b64_mma.stream1_ids[i] == b1_p1.gen_ids[i]) b64_s1_m++;
                if (b64_f32.stream0_ids[i] == b1_p0.gen_ids[i]) f32_s0_m++;
                if (b64_f32.stream1_ids[i] == b1_p1.gen_ids[i]) f32_s1_m++;
            }
            double tc_speedup = (b64_f32.aggregate_tok_s > 0.0) ? (b64_mma.aggregate_tok_s / b64_f32.aggregate_tok_s) : 0.0;

            printf("{\"event\":\"bench_scale\",\"gen_tokens\":%d,\"cpu_step0_ms\":%.2f,", gen_tokens, cpu_step0_ms);
            printf("\"b1_vec128\":{\"decode_ms\":%.2f,\"p0_tok_s\":%.2f,\"p1_tok_s\":%.2f,\"step0_verify\":{\"top1_match\":%s,\"gpu_top1\":%u,\"cpu_top1\":%u,\"max_abs_err\":%.6e,\"mean_abs_err\":%.6e,\"cosine_sim\":%.8f},\"p0_ids\":",
                   b1_p0.decode_ms, b1_p0.decode_tok_s, b1_p1.decode_tok_s,
                   b1_p0.step0.top1_match ? "true" : "false", b1_p0.step0.gpu_top1, b1_p0.step0.cpu_top1,
                   b1_p0.step0.max_abs_err, b1_p0.step0.mean_abs_err, b1_p0.step0.cosine_sim);
            print_u32_arr(b1_p0.gen_ids, gen_tokens);
            printf(",\"p1_ids\":"); print_u32_arr(b1_p1.gen_ids, gen_tokens);

            printf("},\"b16_mma_bf16\":{\"batch_size\":16,\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"stream0_matches\":%d,\"stream1_matches\":%d,\"step0_verify\":{\"top1_match\":%s,\"gpu_top1\":%u,\"cpu_top1\":%u,\"max_abs_err\":%.6e,\"mean_abs_err\":%.6e,\"cosine_sim\":%.8f}},",
                   b16_mma.decode_steps, b16_mma.decode_ms, b16_mma.aggregate_tok_s, b16_mma.per_stream_tok_s,
                   b16_s0_m, b16_s1_m,
                   b16_mma.step0.top1_match ? "true" : "false", b16_mma.step0.gpu_top1, b16_mma.step0.cpu_top1,
                   b16_mma.step0.max_abs_err, b16_mma.step0.mean_abs_err, b16_mma.step0.cosine_sim);

            printf("\"b64_fp32_unpacked\":{\"batch_size\":64,\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"stream0_matches\":%d,\"stream1_matches\":%d},",
                   b64_f32.decode_steps, b64_f32.decode_ms, b64_f32.aggregate_tok_s, b64_f32.per_stream_tok_s, f32_s0_m, f32_s1_m);

            printf("\"b64_mma_bf16\":{\"batch_size\":64,\"decode_steps\":%d,\"decode_ms\":%.2f,\"aggregate_tok_s\":%.2f,\"per_stream_tok_s\":%.2f,\"speedup_vs_fp32_b64\":%.3f,\"stream0_matches\":%d,\"stream1_matches\":%d,\"step0_verify\":{\"top1_match\":%s,\"gpu_top1\":%u,\"cpu_top1\":%u,\"max_abs_err\":%.6e,\"mean_abs_err\":%.6e,\"cosine_sim\":%.8f},\"stream0_ids\":",
                   b64_mma.decode_steps, b64_mma.decode_ms, b64_mma.aggregate_tok_s, b64_mma.per_stream_tok_s,
                   tc_speedup, b64_s0_m, b64_s1_m,
                   b64_mma.step0.top1_match ? "true" : "false", b64_mma.step0.gpu_top1, b64_mma.step0.cpu_top1,
                   b64_mma.step0.max_abs_err, b64_mma.step0.mean_abs_err, b64_mma.step0.cosine_sim);
            print_u32_arr(b64_mma.stream0_ids, gen_tokens);
            printf(",\"stream1_ids\":"); print_u32_arr(b64_mma.stream1_ids, gen_tokens);
            printf("}}\n");
            fflush(stdout);
        } else {
            printf("{\"event\":\"error\",\"error\":\"unknown command\"}\n");
            fflush(stdout);
        }
    }

    free(line);
    free(eng.layers);
    free(ptx_src);
    return 0;
}
"#.to_string()
}

/// Builds the complete `GPU-HW-46A` parameterized artifact for `cfg`.
pub fn build_rwkv7_scaled_artifact(cfg: Rwkv7ModelConfig) -> Result<Rwkv7ScaledArtifact, String> {
    cfg.validate()?;
    let ptx_source = emit_rwkv7_scaled_ptx(&cfg)?;
    let runner_c_source = emit_rwkv7_scaled_runner_c();
    let config_json =
        serde_json::to_string_pretty(&cfg).map_err(|e| format!("serialize config: {e}"))?;
    let ptx_blake3 = blake3_domain("noble-rwkv7-scaled-ptx/v1", ptx_source.as_bytes());
    let runner_c_blake3 = blake3_domain("noble-rwkv7-scaled-runner/v1", runner_c_source.as_bytes());
    let estimated_params = cfg.estimated_params();
    Ok(Rwkv7ScaledArtifact {
        schema: "noble-rwkv7-scaled/v1".to_string(),
        config: cfg,
        estimated_params,
        ptx_source,
        runner_c_source,
        config_json,
        ptx_blake3,
        runner_c_blake3,
        kernel_names: scaled_kernel_names(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_ptx_for_all_four_rwkv7_scales() {
        let presets = [
            ("1.5b", Rwkv7ModelConfig::preset_1b5(), 1_400_000_000u64, 1_700_000_000u64),
            ("2.9b", Rwkv7ModelConfig::preset_2b9(), 2_800_000_000u64, 3_200_000_000u64),
            ("7.2b", Rwkv7ModelConfig::preset_7b2(), 7_000_000_000u64, 7_600_000_000u64),
            ("13.3b", Rwkv7ModelConfig::preset_13b3(), 12_800_000_000u64, 13_800_000_000u64),
        ];
        for (name, cfg, lo_params, hi_params) in presets {
            assert_eq!(Rwkv7ModelConfig::from_preset(name).unwrap(), cfg);
            let art = build_rwkv7_scaled_artifact(cfg.clone()).unwrap();
            assert_eq!(art.schema, "noble-rwkv7-scaled/v1");
            assert_eq!(art.kernel_names.len(), 21);
            assert!(
                art.estimated_params >= lo_params && art.estimated_params <= hi_params,
                "{name} estimated_params {} outside [{lo_params}, {hi_params}]",
                art.estimated_params
            );
            assert!(art.ptx_source.contains(".version 8.0"));
            assert!(art.ptx_source.contains(".target sm_80"));
            assert!(art
                .ptx_source
                .contains("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32"));
            assert!(art.ptx_source.contains("ld.global.cs.v4.u32"));
            for kname in &art.kernel_names {
                assert!(
                    art.ptx_source.contains(&format!(".visible .entry {kname}(")),
                    "{name}: PTX missing kernel entry {kname}"
                );
            }
            // Must NOT hardcode 1.5B hidden_size=2048 inside WKV7 kernel!
            assert!(art.ptx_source.contains(".param .u32 p_C,"));
            assert!(art.ptx_source.contains(".param .u32 p_n_heads"));
            assert!(!art.ptx_source.contains("mul.wide.u32 %rd_off, %r_b, 2048;"));
            // Runner must support sharded safetensors, STATE_FORK, and both B=16 and B=64 MMA.
            assert!(art.runner_c_source.contains("model.safetensors.index.json"));
            assert!(art.runner_c_source.contains("STATE_FORK"));
            assert!(art.runner_c_source.contains("noble_bf16_mma_b16"));
            assert!(art.runner_c_source.contains("noble_bf16_mma_b64"));
            assert!(art.runner_c_source.contains("noble_wkv7_g1j_step_scaled"));
        }
    }

    #[test]
    fn parses_hf_config_json_and_infers_tensor_shapes() {
        let hf_2b9 = r#"{
            "a_low_rank_dim": 96,
            "decay_low_rank_dim": 96,
            "gate_low_rank_dim": 320,
            "head_dim": 64,
            "hidden_size": 2560,
            "intermediate_size": 10240,
            "norm_eps": 1e-05,
            "num_heads": 40,
            "num_hidden_layers": 32,
            "v_low_rank_dim": 64,
            "vocab_size": 65536
        }"#;
        let cfg = Rwkv7ModelConfig::from_hf_config_json(hf_2b9, Some("RWKV7-G1j-2.9B-20260831"))
            .unwrap();
        assert_eq!(cfg, Rwkv7ModelConfig::preset_2b9());

        // Test inference when gate_low_rank_dim and intermediate_size are omitted in config.json
        let hf_minimal = r#"{
            "a_low_rank_dim": 128,
            "decay_low_rank_dim": 128,
            "head_dim": 64,
            "hidden_size": 4096,
            "num_hidden_layers": 32,
            "v_low_rank_dim": 96,
            "vocab_size": 65536
        }"#;
        let mut cfg7 = Rwkv7ModelConfig::from_hf_config_json(hf_minimal, None).unwrap();
        let mut shapes = BTreeMap::new();
        shapes.insert("model.embeddings.weight".to_string(), vec![65536, 4096]);
        shapes.insert("model.layers.0.attn.r_k".to_string(), vec![64, 64]);
        shapes.insert("model.layers.0.ffn.key.weight".to_string(), vec![16384, 4096]);
        shapes.insert(
            "model.layers.0.attn.g_lora.lora.0.weight".to_string(),
            vec![480, 4096],
        );
        cfg7.infer_from_tensor_shapes(&shapes);
        assert_eq!(cfg7.g_low_rank_dim, 480);
        assert_eq!(cfg7.ffn_hidden_size, 16384);
        assert_eq!(cfg7.num_heads, 64);
        assert_eq!(cfg7.head_dim, 64);
    }

    #[test]
    fn emits_custom_head_dim_128_ptx_cleanly() {
        let cfg = Rwkv7ModelConfig {
            model_name: "RWKV7-HeadDim128-Test".to_string(),
            num_layers: 8,
            hidden_size: 4096,
            num_heads: 32,
            head_dim: 128,
            ffn_hidden_size: 16384,
            vocab_size: 65536,
            w_low_rank_dim: 128,
            a_low_rank_dim: 128,
            v_low_rank_dim: 96,
            g_low_rank_dim: 512,
            norm_eps: 1e-5,
        };
        let art = build_rwkv7_scaled_artifact(cfg).unwrap();
        assert!(art.ptx_source.contains(".shared .align 8 .f32 sbuf[768];"));
        assert!(art.ptx_source.contains("mul.wide.u32 %rd_tmp, %r_u32, 16384;"));
        assert!(art.ptx_source.contains("setp.ge.u32 %p1, %r_key, 128;"));
    }
}
