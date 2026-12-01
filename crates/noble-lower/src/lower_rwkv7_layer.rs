use serde::{Deserialize, Serialize};

use noble_pcc::equiv::InputRelation;
use noble_ssa::ir::blake3_domain;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Rwkv7LayerConfig {
    pub seq_len: usize,
    pub d_model: usize,
    pub n_heads: usize,
    pub d_ffn: usize,
    pub eps: f64,
    pub max_abs_x: f64,
    pub max_abs_w: f64,
    pub max_abs_gamma: f64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Rwkv7StageBound {
    pub stage: String,
    pub max_magnitude: f64,
    pub max_abs_error: f64,
}

/// Compositional `NGRAPH-ERR-01` IEEE-754 binary32 rounding-error certificate across an entire
/// RWKV-7 Transformer Layer: RMSNorm-1 -> TimeMix GEMMs -> Bounded-Scan WKV7 -> OutProj + Resid
/// -> RMSNorm-2 -> ChannelMix Squared-ReLU FFN + Resid.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Rwkv7LayerErrorCert {
    pub schema: String,
    pub config: Rwkv7LayerConfig,
    pub head_dim: usize,
    pub input_relation: InputRelation,
    pub stages: Vec<Rwkv7StageBound>,
    pub final_max_magnitude: f64,
    pub final_max_abs_error: f64,
    pub certificate_blake3: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Rwkv7LayerArtifacts {
    pub schema: String,
    pub seed: u64,
    pub error_cert: Rwkv7LayerErrorCert,
    pub stepper_tensor_descs: serde_json::Value,
    pub cpu_ref_driver_c: String,
    pub nvptx_layer_ptx: String,
    pub cuda_layer_runner_c: String,
    pub mlx_metal_layer_py: String,
}

const U_F32: f64 = 5.960464477539063e-8; // 2^-24
const ETA_F32: f64 = 7.006492321624085e-46; // 2^-150
const MAX_FINITE_F32: f64 = 3.4028234e38;

fn prop_mul(ma: f64, ea: f64, mb: f64, eb: f64) -> (f64, f64) {
    let exact = ma * mb;
    let prop = ma * eb + mb * ea + ea * eb;
    let rnd = U_F32 * (exact + prop) + ETA_F32;
    (exact + prop + rnd, prop + rnd)
}

fn prop_add(ma: f64, ea: f64, mb: f64, eb: f64) -> (f64, f64) {
    let exact = ma + mb;
    let prop = ea + eb;
    let rnd = U_F32 * (exact + prop) + ETA_F32;
    (exact + prop + rnd, prop + rnd)
}

fn ensure_finite_bound(stage: &str, mag: f64, err: f64) -> Result<(), String> {
    if !mag.is_finite() || !err.is_finite() {
        return Err(format!(
            "E_NONFINITE_CERT: RWKV7-LAYER NGRAPH-ERR-01 non-finite bound at {stage} (mag={mag}, err={err})"
        ));
    }
    if mag > MAX_FINITE_F32 {
        return Err(format!(
            "RWKV7-LAYER NGRAPH-ERR-01 refusal: f32 overflow at {stage} (mag={mag})"
        ));
    }
    Ok(())
}

fn prop_dot(k: usize, ma: f64, ea: f64, mb: f64, eb: f64) -> Result<(f64, f64), String> {
    let (pm, pe) = prop_mul(ma, ea, mb, eb);
    ensure_finite_bound("dot_prod", pm, pe)?;
    let mut am = 0.0f64;
    let mut ae = 0.0f64;
    for step in 0..k {
        let (nm, ne) = prop_add(am, ae, pm, pe);
        am = nm;
        ae = ne;
        if !am.is_finite() || !ae.is_finite() {
            return Err(format!(
                "E_NONFINITE_CERT: RWKV7-LAYER NGRAPH-ERR-01 non-finite dot bound at step {step}"
            ));
        }
        if am > MAX_FINITE_F32 {
            return Err(format!(
                "RWKV7-LAYER NGRAPH-ERR-01 refusal: f32 overflow at dot step {step}"
            ));
        }
    }
    Ok((am, ae))
}

/// Cauchy-Schwarz RMSNorm projection bound:
/// Since RMSNorm produces `||h||_2 <= sqrt(D) * m_gamma` and `||w||_2 <= sqrt(D) * m_w`,
/// by Cauchy-Schwarz `|<h, w>| <= D * m_gamma * m_w` (a factor of `sqrt(D)` tighter than
/// naive L-inf interval arithmetic, while remaining 100% sound for every input!).
fn prop_rmsnorm_dot(d: usize, m_gamma: f64, h_err: f64, m_w: f64) -> Result<(f64, f64), String> {
    let df = d as f64;
    let exact = df * m_gamma * m_w;
    let prop = df * h_err * m_w;
    let rnd = (df + 1.0) * U_F32 * (exact + prop) + df * ETA_F32;
    let mag = exact + prop + rnd;
    let err = prop + rnd;
    ensure_finite_bound("rmsnorm_gemm", mag, err)?;
    Ok((mag, err))
}

fn validate_eps_f32(eps: f64) -> Result<f32, String> {
    if !(eps.is_finite() && eps > 0.0) {
        return Err(
            "E_EPS_INVALID: RWKV7-LAYER NGRAPH-ERR-01 refusal: eps must be > 0 and finite"
                .to_string(),
        );
    }
    let eps_f32 = eps as f32;
    if !(eps_f32.is_finite() && eps_f32 > 0.0) {
        return Err(format!(
            "E_EPS_UNDERFLOW_F32: RWKV7-LAYER NGRAPH-ERR-01 refusal: eps ({eps:e}) is not strictly positive and finite in IEEE-754 binary32 (as f32 = {eps_f32:e})"
        ));
    }
    let inv_sqrt_f32 = 1.0f32 / eps_f32.sqrt();
    if !inv_sqrt_f32.is_finite() {
        return Err(format!(
            "E_EPS_UNDERFLOW_F32: RWKV7-LAYER NGRAPH-ERR-01 refusal: 1/sqrt(eps) overflows in IEEE-754 binary32 for eps={eps:e}"
        ));
    }
    Ok(eps_f32)
}

fn prop_rmsnorm(d: usize, mx: f64, ex: f64, mgamma: f64, eps: f64) -> Result<(f64, f64), String> {
    let eps_f32 = validate_eps_f32(eps)?;
    let eps_eff = eps.min(f64::from(eps_f32));
    // inv_rms <= 1/sqrt(eps_eff); Lipschitz sensitivity of x/sqrt(mean(x^2)+eps) wrt x is bounded by 2/sqrt(eps_eff)
    let inv_eps_sqrt = 1.0 / eps_eff.sqrt();
    if !inv_eps_sqrt.is_finite() {
        return Err(
            "E_NONFINITE_CERT: RWKV7-LAYER NGRAPH-ERR-01 non-finite 1/sqrt(eps)".to_string(),
        );
    }
    let norm_mag = (mx * inv_eps_sqrt).min((d as f64).sqrt()) + U_F32 * (d as f64);
    let norm_err = (2.0 * inv_eps_sqrt) * ex + ((d as f64) + 6.0) * U_F32 * norm_mag + ETA_F32;
    ensure_finite_bound("rmsnorm_inner", norm_mag, norm_err)?;
    let (out_m, out_e) = prop_mul(norm_mag, norm_err, mgamma, 0.0);
    ensure_finite_bound("rmsnorm", out_m, out_e)?;
    Ok((out_m, out_e))
}

/// Compositional analytical `NGRAPH-ERR-01` error certifier for a complete RWKV-7 Transformer Layer.
/// Refuses omitted `input_relation`, invalid dimensions, non-positive/f32-underflowing `eps`, or any non-finite/overflow bound.
pub fn certify_rwkv7_layer_error_bound(
    cfg: &Rwkv7LayerConfig,
    input_relation: Option<InputRelation>,
) -> Result<Rwkv7LayerErrorCert, String> {
    if cfg.seq_len == 0 || cfg.d_model == 0 || cfg.n_heads == 0 || cfg.d_ffn == 0 {
        return Err("RWKV7-LAYER NGRAPH-ERR-01 refusal: all dimensions must be >= 1".to_string());
    }
    if !cfg.d_model.is_multiple_of(cfg.n_heads) {
        return Err(format!(
            "RWKV7-LAYER NGRAPH-ERR-01 refusal: d_model ({}) must be divisible by n_heads ({})",
            cfg.d_model, cfg.n_heads
        ));
    }
    let _eps_f32 = validate_eps_f32(cfg.eps)?;
    if !(cfg.max_abs_x >= 0.0
        && cfg.max_abs_x.is_finite()
        && cfg.max_abs_w >= 0.0
        && cfg.max_abs_w.is_finite()
        && cfg.max_abs_gamma >= 0.0
        && cfg.max_abs_gamma.is_finite())
    {
        return Err("RWKV7-LAYER NGRAPH-ERR-01 refusal: invalid magnitude bounds".to_string());
    }
    let rel = input_relation.ok_or_else(|| {
        "RWKV7-LAYER NGRAPH-ERR-01 refusal: input_relation omitted (MUST be stated explicitly)"
            .to_string()
    })?;
    let init_err = match rel {
        InputRelation::ExactDyadic => 0.0f64,
        InputRelation::BoundedInputError {
            max_input_abs_error,
        } => {
            if !(max_input_abs_error >= 0.0 && max_input_abs_error.is_finite()) {
                return Err("RWKV7-LAYER NGRAPH-ERR-01 refusal: invalid input error bound".into());
            }
            max_input_abs_error
        }
    };

    let head_dim = cfg.d_model / cfg.n_heads;
    let mut stages = Vec::new();

    // Stage 1: RMSNorm-1
    let (h1_m, h1_e) = prop_rmsnorm(
        cfg.d_model,
        cfg.max_abs_x,
        init_err,
        cfg.max_abs_gamma,
        cfg.eps,
    )?;
    ensure_finite_bound("rmsnorm_1", h1_m, h1_e)?;
    stages.push(Rwkv7StageBound {
        stage: "rmsnorm_1".into(),
        max_magnitude: h1_m,
        max_abs_error: h1_e,
    });

    // Stage 2: TimeMix Projections (R, W_raw, K, V) — Cauchy-Schwarz RMSNorm dot product
    let (proj_m, proj_e) = prop_rmsnorm_dot(cfg.d_model, cfg.max_abs_gamma, h1_e, cfg.max_abs_w)?;
    // Contractive decay w = 0.5 + 0.25 * clamp(W_raw, -1, 1) in [0.25, 0.75]
    let w_mag = 0.75f64;
    let w_err = 0.25 * proj_e + 2.0 * U_F32;
    ensure_finite_bound("timemix_proj_rwkv", proj_m, proj_e)?;
    ensure_finite_bound("timemix_decay", w_mag, w_err)?;
    stages.push(Rwkv7StageBound {
        stage: "timemix_proj_rwkv".into(),
        max_magnitude: proj_m,
        max_abs_error: proj_e,
    });

    // Stage 3: T-step Bounded-Scan WKV7 recurrence + mean readout `y_t = (1/N_head) * sum_j S_t[i,j] * r_t[j]`
    let (kv_m, kv_e) = prop_mul(proj_m, proj_e, proj_m, proj_e);
    ensure_finite_bound("wkv7_kv", kv_m, kv_e)?;
    let mut s_m = 0.0f64;
    let mut s_e = 0.0f64;
    for step in 0..cfg.seq_len {
        let (ws_m, ws_e) = prop_mul(w_mag, w_err, s_m, s_e);
        let (ns_m, ns_e) = prop_add(ws_m, ws_e, kv_m, kv_e);
        s_m = ns_m;
        s_e = ns_e;
        if !s_m.is_finite() || !s_e.is_finite() {
            return Err(format!(
                "E_NONFINITE_CERT: RWKV7-LAYER NGRAPH-ERR-01 non-finite WKV7 state at t={step}"
            ));
        }
        if s_m > MAX_FINITE_F32 {
            return Err(format!(
                "RWKV7-LAYER NGRAPH-ERR-01 refusal: WKV7 state overflow at t={step}"
            ));
        }
    }
    let (y_raw_m, y_raw_e) = prop_dot(head_dim, s_m, s_e, proj_m, proj_e)?;
    let inv_n = 1.0 / (head_dim as f64);
    let (y_m, y_e) = prop_mul(y_raw_m, y_raw_e, inv_n, 0.0);
    ensure_finite_bound("wkv7_bounded_scan", y_m, y_e)?;
    stages.push(Rwkv7StageBound {
        stage: "wkv7_bounded_scan".into(),
        max_magnitude: y_m,
        max_abs_error: y_e,
    });

    // Stage 4: TimeMix OutProj (y @ W_o) + Residual (X + out)
    let (wo_m, wo_e) = prop_dot(cfg.d_model, y_m, y_e, cfg.max_abs_w, 0.0)?;
    let (x1_m, x1_e) = prop_add(cfg.max_abs_x, init_err, wo_m, wo_e);
    ensure_finite_bound("timemix_out_resid", x1_m, x1_e)?;
    stages.push(Rwkv7StageBound {
        stage: "timemix_out_resid".into(),
        max_magnitude: x1_m,
        max_abs_error: x1_e,
    });

    // Stage 5: RMSNorm-2 + ChannelMix Squared-ReLU FFN (W_k_ffn -> max(0, u)^2 -> W_v_ffn) + Residual
    let (h2_m, h2_e) = prop_rmsnorm(cfg.d_model, x1_m, x1_e, cfg.max_abs_gamma, cfg.eps)?;
    ensure_finite_bound("rmsnorm_2", h2_m, h2_e)?;
    let (u_m, u_e) = prop_rmsnorm_dot(cfg.d_model, cfg.max_abs_gamma, h2_e, cfg.max_abs_w)?;
    let (u2_m, u2_e) = prop_mul(u_m, u_e, u_m, u_e);
    ensure_finite_bound("channelmix_sqrelu", u2_m, u2_e)?;
    let (ffn_m, ffn_e) = prop_dot(cfg.d_ffn, u2_m, u2_e, cfg.max_abs_w, 0.0)?;
    let (out_m, out_e) = prop_add(x1_m, x1_e, ffn_m, ffn_e);
    ensure_finite_bound("channelmix_sqrelu_resid", out_m, out_e)?;
    stages.push(Rwkv7StageBound {
        stage: "channelmix_sqrelu_resid".into(),
        max_magnitude: out_m,
        max_abs_error: out_e,
    });

    for s in &stages {
        ensure_finite_bound(&s.stage, s.max_magnitude, s.max_abs_error)?;
    }

    let payload = format!(
        "rwkv7-layer-err01|T={}|D={}|H={}|F={}|{rel:?}|{out_m:.17e}|{out_e:.17e}",
        cfg.seq_len, cfg.d_model, cfg.n_heads, cfg.d_ffn
    );
    Ok(Rwkv7LayerErrorCert {
        schema: "noble-rwkv7-layer-err01-cert/v1".to_string(),
        config: cfg.clone(),
        head_dim,
        input_relation: rel,
        stages,
        final_max_magnitude: out_m,
        final_max_abs_error: out_e,
        certificate_blake3: blake3_domain("noble-rwkv7-layer-err01/v1", payload.as_bytes()),
    })
}

fn build_stepper_tensor_descs(cfg: &Rwkv7LayerConfig) -> serde_json::Value {
    let t = cfg.seq_len as u64;
    let d = cfg.d_model as u64;
    let h = cfg.n_heads as u64;
    let n = (cfg.d_model / cfg.n_heads) as u64;
    let f = cfg.d_ffn as u64;
    serde_json::json!([
        {
            "name": "rwkv7_x_in",
            "dtype": "f32",
            "shape": [t, d],
            "strides": [d, 1],
            "byte_offset": 0,
            "max_bytes": t * d * 4,
            "align_bytes": 16
        },
        {
            "name": "rwkv7_wkv_state",
            "dtype": "f32",
            "shape": [h, n, n],
            "strides": [n * n, n, 1],
            "byte_offset": 0,
            "max_bytes": h * n * n * 4,
            "align_bytes": 16
        },
        {
            "name": "rwkv7_w_proj",
            "dtype": "f32",
            "shape": [d, d],
            "strides": [d, 1],
            "byte_offset": 0,
            "max_bytes": d * d * 4,
            "align_bytes": 16
        },
        {
            "name": "rwkv7_w_ffn_up",
            "dtype": "f32",
            "shape": [d, f],
            "strides": [f, 1],
            "byte_offset": 0,
            "max_bytes": d * f * 4,
            "align_bytes": 16
        },
        {
            "name": "rwkv7_y_out",
            "dtype": "f32",
            "shape": [t, d],
            "strides": [d, 1],
            "byte_offset": 0,
            "max_bytes": t * d * 4,
            "align_bytes": 16
        }
    ])
}

/// CPU FP64 + FP32 reference implementation of the exact RWKV-7 Transformer Layer.
fn emit_rwkv7_cpu_ref_c() -> String {
    r#"#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_scaled(uint64_t u, float scale) {
  int q = (int)(u >> 53) - 1024;
  return (float)q * (scale / 1024.0f);
}
static uint32_t canon_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0; memcpy(&b, &f, 4); return b;
}
static uint64_t now_ns(void) {
  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void gemm_f32(const float* A, const float* B, float* C, int M, int K, int N) {
  for (int i = 0; i < M; i++) {
    for (int j = 0; j < N; j++) {
      float acc = 0.0f;
      for (int k = 0; k < K; k++) acc = acc + A[i * K + k] * B[k * N + j];
      C[i * N + j] = acc;
    }
  }
}
static void gemm_f64(const double* A, const double* B, double* C, int M, int K, int N) {
  for (int i = 0; i < M; i++) {
    for (int j = 0; j < N; j++) {
      double acc = 0.0;
      for (int k = 0; k < K; k++) acc += A[i * K + k] * B[k * N + j];
      C[i * N + j] = acc;
    }
  }
}

int main(void) {
  unsigned long long seed_u = 0;
  int T = 0, D = 0, H = 0, F = 0, iters = 1;
  double eps = 1e-4;
  if (scanf("%llu %d %d %d %d %lf %d", &seed_u, &T, &D, &H, &F, &eps, &iters) != 7) return 2;
  if (T <= 0 || D <= 0 || H <= 0 || F <= 0 || (D % H) != 0 || iters <= 0) {
    printf("{\"target\":\"cpu-f32\",\"status\":\"failed\",\"error\":\"E_INVALID_DIMS\"}\n");
    return 2;
  }
  float eps_f = (float)eps;
  if (!isfinite(eps) || !(eps > 0.0) || !isfinite(eps_f) || !(eps_f > 0.0f) || !isfinite(1.0f / sqrtf(eps_f))) {
    printf("{\"target\":\"cpu-f32\",\"status\":\"failed\",\"error\":\"E_EPS_UNDERFLOW_F32\",\"eps\":%.17e,\"eps_f32\":%.9e}\n", eps, (double)eps_f);
    return 2;
  }
  int N = D / H;
  uint64_t st = (uint64_t)seed_u ^ 0x243f6a8885a308d3ULL;

  float* X = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* g1 = (float*)malloc((size_t)D * sizeof(float));
  float* g2 = (float*)malloc((size_t)D * sizeof(float));
  float* Wr = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Ww = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wk = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wv = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wo = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wfu = (float*)malloc((size_t)(D * F) * sizeof(float));
  float* Wfd = (float*)malloc((size_t)(F * D) * sizeof(float));

  for (int i = 0; i < T * D; i++) X[i] = dyadic_scaled(splitmix64(&st), 0.5f);
  for (int i = 0; i < D; i++) g1[i] = 0.5f + 0.5f * fabsf(dyadic_scaled(splitmix64(&st), 1.0f));
  for (int i = 0; i < D; i++) g2[i] = 0.5f + 0.5f * fabsf(dyadic_scaled(splitmix64(&st), 1.0f));
  for (int i = 0; i < D * D; i++) Wr[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Ww[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wk[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wv[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wo[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * F; i++) Wfu[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < F * D; i++) Wfd[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);

  float* h1 = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* R = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* W = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* K = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* V = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* Yw = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* X1 = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* h2 = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* U = (float*)malloc((size_t)(T * F) * sizeof(float));
  float* Yout = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* S = (float*)calloc((size_t)(H * N * N), sizeof(float));

  uint64_t t0 = now_ns();
  for (int it = 0; it < iters; it++) {
    // 1. RMSNorm-1
    for (int t = 0; t < T; t++) {
      float ss = 0.0f;
      for (int d = 0; d < D; d++) ss += X[t * D + d] * X[t * D + d];
      float inv = 1.0f / sqrtf(ss / (float)D + (float)eps);
      for (int d = 0; d < D; d++) h1[t * D + d] = (X[t * D + d] * inv) * g1[d];
    }
    // 2. TimeMix GEMMs
    gemm_f32(h1, Wr, R, T, D, D);
    gemm_f32(h1, Ww, W, T, D, D);
    gemm_f32(h1, Wk, K, T, D, D);
    gemm_f32(h1, Wv, V, T, D, D);
    // 3. WKV7 Scan
    memset(S, 0, (size_t)(H * N * N) * sizeof(float));
    for (int t = 0; t < T; t++) {
      for (int h = 0; h < H; h++) {
        int base = t * D + h * N;
        float* Sh = S + h * N * N;
        for (int i = 0; i < N; i++) {
          float wr = W[base + i];
          if (wr < -1.0f) wr = -1.0f;
          if (wr > 1.0f) wr = 1.0f;
          float dec = 0.5f + 0.25f * wr;
          float vi = V[base + i];
          float acc = 0.0f;
          for (int j = 0; j < N; j++) {
            float ns = dec * Sh[i * N + j] + K[base + j] * vi;
            Sh[i * N + j] = ns;
            acc += ns * R[base + j];
          }
          Yw[base + i] = acc / (float)N;
        }
      }
    }
    // 4. OutProj + Residual
    gemm_f32(Yw, Wo, X1, T, D, D);
    for (int i = 0; i < T * D; i++) X1[i] += X[i];
    // 5. RMSNorm-2 + ChannelMix Squared-ReLU FFN + Residual
    for (int t = 0; t < T; t++) {
      float ss = 0.0f;
      for (int d = 0; d < D; d++) ss += X1[t * D + d] * X1[t * D + d];
      float inv = 1.0f / sqrtf(ss / (float)D + (float)eps);
      for (int d = 0; d < D; d++) h2[t * D + d] = (X1[t * D + d] * inv) * g2[d];
    }
    gemm_f32(h2, Wfu, U, T, D, F);
    for (int i = 0; i < T * F; i++) { float u = U[i] > 0.0f ? U[i] : 0.0f; U[i] = u * u; }
    gemm_f32(U, Wfd, Yout, T, F, D);
    for (int i = 0; i < T * D; i++) Yout[i] += X1[i];
  }
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)((long long)iters * 1000LL);

  // FP64 golden oracle
  double* dX = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dg1 = (double*)malloc((size_t)D * sizeof(double));
  double* dg2 = (double*)malloc((size_t)D * sizeof(double));
  double* dWr = (double*)malloc((size_t)(D * D) * sizeof(double));
  double* dWw = (double*)malloc((size_t)(D * D) * sizeof(double));
  double* dWk = (double*)malloc((size_t)(D * D) * sizeof(double));
  double* dWv = (double*)malloc((size_t)(D * D) * sizeof(double));
  double* dWo = (double*)malloc((size_t)(D * D) * sizeof(double));
  double* dWfu = (double*)malloc((size_t)(D * F) * sizeof(double));
  double* dWfd = (double*)malloc((size_t)(F * D) * sizeof(double));
  for (int i = 0; i < T * D; i++) dX[i] = (double)X[i];
  for (int i = 0; i < D; i++) { dg1[i] = (double)g1[i]; dg2[i] = (double)g2[i]; }
  for (int i = 0; i < D * D; i++) { dWr[i]=Wr[i]; dWw[i]=Ww[i]; dWk[i]=Wk[i]; dWv[i]=Wv[i]; dWo[i]=Wo[i]; }
  for (int i = 0; i < D * F; i++) dWfu[i] = (double)Wfu[i];
  for (int i = 0; i < F * D; i++) dWfd[i] = (double)Wfd[i];

  double* dh1 = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dR = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dW = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dK = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dV = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dYw = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dX1 = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dh2 = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dU = (double*)malloc((size_t)(T * F) * sizeof(double));
  double* dYout = (double*)malloc((size_t)(T * D) * sizeof(double));
  double* dS = (double*)calloc((size_t)(H * N * N), sizeof(double));

  for (int t = 0; t < T; t++) {
    double ss = 0.0; for (int d = 0; d < D; d++) ss += dX[t*D+d]*dX[t*D+d];
    double inv = 1.0 / sqrt(ss / (double)D + eps);
    for (int d = 0; d < D; d++) dh1[t*D+d] = (dX[t*D+d]*inv)*dg1[d];
  }
  gemm_f64(dh1, dWr, dR, T, D, D);
  gemm_f64(dh1, dWw, dW, T, D, D);
  gemm_f64(dh1, dWk, dK, T, D, D);
  gemm_f64(dh1, dWv, dV, T, D, D);
  for (int t = 0; t < T; t++) {
    for (int h = 0; h < H; h++) {
      int base = t * D + h * N;
      double* Sh = dS + h * N * N;
      for (int i = 0; i < N; i++) {
        double wr = dW[base + i];
        if (wr < -1.0) wr = -1.0;
        if (wr > 1.0) wr = 1.0;
        double dec = 0.5 + 0.25 * wr;
        double vi = dV[base + i];
        double acc = 0.0;
        for (int j = 0; j < N; j++) {
          double ns = dec * Sh[i * N + j] + dK[base + j] * vi;
          Sh[i * N + j] = ns;
          acc += ns * dR[base + j];
        }
        dYw[base + i] = acc / (double)N;
      }
    }
  }
  gemm_f64(dYw, dWo, dX1, T, D, D);
  for (int i = 0; i < T * D; i++) dX1[i] += dX[i];
  for (int t = 0; t < T; t++) {
    double ss = 0.0; for (int d = 0; d < D; d++) ss += dX1[t*D+d]*dX1[t*D+d];
    double inv = 1.0 / sqrt(ss / (double)D + eps);
    for (int d = 0; d < D; d++) dh2[t*D+d] = (dX1[t*D+d]*inv)*dg2[d];
  }
  gemm_f64(dh2, dWfu, dU, T, D, F);
  for (int i = 0; i < T * F; i++) { double u = dU[i] > 0.0 ? dU[i] : 0.0; dU[i] = u * u; }
  gemm_f64(dU, dWfd, dYout, T, F, D);
  for (int i = 0; i < T * D; i++) dYout[i] += dX1[i];

  uint64_t csum = 0xcbf29ce484222325ULL;
  double max_err = 0.0;
  double max_mag = 0.0;
  int nonfinite_count = 0;
  for (int i = 0; i < T * D; i++) {
    float got = Yout[i];
    double ref = dYout[i];
    csum ^= (uint64_t)canon_bits(got);
    csum *= 0x100000001b3ULL;
    double e = fabs((double)got - ref);
    if (!isfinite((double)got) || !isfinite(ref) || !isfinite(e)) {
      nonfinite_count++;
    } else if (e > max_err) {
      max_err = e;
    }
    double m = fabs(ref);
    if (isfinite(m) && m > max_mag) max_mag = m;
  }
  if (nonfinite_count > 0 || !isfinite(max_err) || !isfinite(max_mag)) {
    printf("{\"target\":\"cpu-f32\",\"T\":%d,\"D\":%d,\"H\":%d,\"F\":%d,\"nonfinite_count\":%d,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\"}\n",
           T, D, H, F, nonfinite_count);
    return 1;
  }
  double tok_s = (avg_us > 0) ? ((double)T * 1e6 / (double)avg_us) : 0.0;
  printf("{\"target\":\"cpu-f32\",\"T\":%d,\"D\":%d,\"H\":%d,\"F\":%d,\"checksum_str\":\"%llu\",\"max_err\":%.17e,\"max_mag\":%.17e,\"avg_us\":%llu,\"tokens_per_sec\":%.1f}\n",
         T, D, H, F, (unsigned long long)csum, max_err, max_mag, (unsigned long long)avg_us, tok_s);
  return 0;
}
"#
    .to_string()
}

/// Complete 5-kernel PTX 8.0 suite for executing the full RWKV-7 Transformer Layer on NVIDIA GB10
/// with zero host round-trips between stages:
/// 1. `noble_rwkv7_rmsnorm`
/// 2. `noble_rwkv7_gemm16` (16x16 shared-memory tiled GEMM)
/// 3. `noble_rwkv7_wkv7_scan` (fused per-head-row bounded-Scan recurrence)
/// 4. `noble_rwkv7_sqrelu` (in-place squared-ReLU)
/// 5. `noble_rwkv7_add_resid` (residual add)
fn emit_rwkv7_nvptx_layer_ptx() -> String {
    r#"// Noble Certified RWKV-7 Transformer Layer -> PTX 8.0 (sm_80+)
.version 8.0
.target sm_80
.address_size 64

// 1. RMSNorm: one block per token t (1 thread per block for deterministic exact sum ordering)
.visible .entry noble_rwkv7_rmsnorm(
    .param .u64 p_X,
    .param .u64 p_G,
    .param .u64 p_Out,
    .param .u32 p_T,
    .param .u32 p_D,
    .param .f32 p_eps
) {
    .reg .pred %p<4>;
    .reg .u32 %t, %T, %D, %d;
    .reg .u64 %X, %G, %Out, %base, %off, %addr;
    .reg .f32 %eps, %ss, %x, %g, %df, %mean, %inv, %y;

    ld.param.u64 %X, [p_X];
    ld.param.u64 %G, [p_G];
    ld.param.u64 %Out, [p_Out];
    ld.param.u32 %T, [p_T];
    ld.param.u32 %D, [p_D];
    ld.param.f32 %eps, [p_eps];

    mov.u32 %t, %ctaid.x;
    setp.ge.u32 %p0, %t, %T;
    @%p0 bra L_RN_END;

    mul.wide.u32 %base, %t, %D;
    mov.f32 %ss, 0f00000000;
    mov.u32 %d, 0;
L_RN_SUM:
    setp.ge.u32 %p1, %d, %D;
    @%p1 bra L_RN_NORM;
    cvt.u64.u32 %off, %d; add.u64 %off, %base, %off; shl.b64 %off, %off, 2;
    add.u64 %addr, %X, %off; ld.global.f32 %x, [%addr];
    fma.rn.f32 %ss, %x, %x, %ss;
    add.u32 %d, %d, 1;
    bra L_RN_SUM;

L_RN_NORM:
    cvt.rn.f32.u32 %df, %D;
    div.rn.f32 %mean, %ss, %df;
    add.rn.f32 %mean, %mean, %eps;
    sqrt.rn.f32 %inv, %mean;
    mov.f32 %x, 0f3F800000;
    div.rn.f32 %inv, %x, %inv;

    mov.u32 %d, 0;
L_RN_SCALE:
    setp.ge.u32 %p2, %d, %D;
    @%p2 bra L_RN_END;
    cvt.u64.u32 %off, %d; add.u64 %off, %base, %off; shl.b64 %off, %off, 2;
    add.u64 %addr, %X, %off; ld.global.f32 %x, [%addr];
    cvt.u64.u32 %off, %d; shl.b64 %off, %off, 2;
    add.u64 %addr, %G, %off; ld.global.f32 %g, [%addr];
    mul.rn.f32 %y, %x, %inv;
    mul.rn.f32 %y, %y, %g;
    cvt.u64.u32 %off, %d; add.u64 %off, %base, %off; shl.b64 %off, %off, 2;
    add.u64 %addr, %Out, %off; st.global.f32 [%addr], %y;
    add.u32 %d, %d, 1;
    bra L_RN_SCALE;

L_RN_END:
    ret;
}

// 2. 16x16 Shared-Memory Tiled GEMM
.visible .entry noble_rwkv7_gemm16(
    .param .u64 p_A,
    .param .u64 p_B,
    .param .u64 p_C,
    .param .u32 p_M,
    .param .u32 p_K,
    .param .u32 p_N
) {
    .shared .align 16 .f32 smem_a[256];
    .shared .align 16 .f32 smem_b[256];
    .reg .pred %p<8>;
    .reg .u32 %tx, %ty, %bx, %by, %row, %col, %M, %K, %N, %kt, %kk, %ac, %br, %idx;
    .reg .u64 %A, %B, %C, %off, %addr, %sa, %sb, %sptr;
    .reg .f32 %va, %vb, %acc;

    ld.param.u64 %A, [p_A];
    ld.param.u64 %B, [p_B];
    ld.param.u64 %C, [p_C];
    ld.param.u32 %M, [p_M];
    ld.param.u32 %K, [p_K];
    ld.param.u32 %N, [p_N];

    mov.u64 %sa, smem_a;
    mov.u64 %sb, smem_b;
    mov.u32 %tx, %tid.x; mov.u32 %ty, %tid.y;
    mov.u32 %bx, %ctaid.x; mov.u32 %by, %ctaid.y;
    mad.lo.u32 %col, %bx, 16, %tx;
    mad.lo.u32 %row, %by, 16, %ty;
    mov.f32 %acc, 0f00000000;
    mov.u32 %kt, 0;
L_G_KT:
    setp.ge.u32 %p0, %kt, %K;
    @%p0 bra L_G_STORE;

    add.u32 %ac, %kt, %tx;
    setp.lt.u32 %p1, %row, %M; setp.lt.u32 %p2, %ac, %K; and.pred %p3, %p1, %p2;
    mov.f32 %va, 0f00000000;
    @%p3 mul.wide.u32 %off, %row, %K; @%p3 cvt.u64.u32 %addr, %ac; @%p3 add.u64 %off, %off, %addr;
    @%p3 shl.b64 %off, %off, 2; @%p3 add.u64 %addr, %A, %off; @%p3 ld.global.f32 %va, [%addr];
    mad.lo.u32 %idx, %ty, 16, %tx; mul.wide.u32 %off, %idx, 4; add.u64 %sptr, %sa, %off; st.shared.f32 [%sptr], %va;

    add.u32 %br, %kt, %ty;
    setp.lt.u32 %p1, %br, %K; setp.lt.u32 %p2, %col, %N; and.pred %p3, %p1, %p2;
    mov.f32 %vb, 0f00000000;
    @%p3 mul.wide.u32 %off, %br, %N; @%p3 cvt.u64.u32 %addr, %col; @%p3 add.u64 %off, %off, %addr;
    @%p3 shl.b64 %off, %off, 2; @%p3 add.u64 %addr, %B, %off; @%p3 ld.global.f32 %vb, [%addr];
    mad.lo.u32 %idx, %ty, 16, %tx; mul.wide.u32 %off, %idx, 4; add.u64 %sptr, %sb, %off; st.shared.f32 [%sptr], %vb;

    bar.sync 0;
    mov.u32 %kk, 0;
L_G_KK:
    setp.ge.u32 %p4, %kk, 16;
    @%p4 bra L_G_KK_END;
    mad.lo.u32 %idx, %ty, 16, %kk; mul.wide.u32 %off, %idx, 4; add.u64 %sptr, %sa, %off; ld.shared.f32 %va, [%sptr];
    mad.lo.u32 %idx, %kk, 16, %tx; mul.wide.u32 %off, %idx, 4; add.u64 %sptr, %sb, %off; ld.shared.f32 %vb, [%sptr];
    fma.rn.f32 %acc, %va, %vb, %acc;
    add.u32 %kk, %kk, 1;
    bra L_G_KK;
L_G_KK_END:
    bar.sync 0;
    add.u32 %kt, %kt, 16;
    bra L_G_KT;

L_G_STORE:
    setp.lt.u32 %p5, %row, %M; setp.lt.u32 %p6, %col, %N; and.pred %p7, %p5, %p6;
    @%p7 mul.wide.u32 %off, %row, %N; @%p7 cvt.u64.u32 %addr, %col; @%p7 add.u64 %off, %off, %addr;
    @%p7 shl.b64 %off, %off, 2; @%p7 add.u64 %addr, %C, %off; @%p7 st.global.f32 [%addr], %acc;
    ret;
}

// 3. Fused Bounded-Scan WKV7 Recurrence: grid=(H, 1, 1), block=(N_head, 1, 1)
// Thread i in head h owns state row S[h, i, 0..N-1] and scans t = 0..T-1!
.visible .entry noble_rwkv7_wkv7_scan(
    .param .u64 p_R,
    .param .u64 p_W,
    .param .u64 p_K,
    .param .u64 p_V,
    .param .u64 p_S,
    .param .u64 p_Y,
    .param .u32 p_T,
    .param .u32 p_D,
    .param .u32 p_N
) {
    .reg .pred %p<6>;
    .reg .u32 %h, %i, %T, %D, %N, %t, %j, %hd, %row_s, %base;
    .reg .u64 %R, %W, %K, %V, %S, %Y, %off, %addr;
    .reg .f32 %wr, %dec, %vi, %kj, %rj, %sv, %acc, %c_neg1, %c_pos1, %c_half, %c_qtr;

    ld.param.u64 %R, [p_R]; ld.param.u64 %W, [p_W];
    ld.param.u64 %K, [p_K]; ld.param.u64 %V, [p_V];
    ld.param.u64 %S, [p_S]; ld.param.u64 %Y, [p_Y];
    ld.param.u32 %T, [p_T]; ld.param.u32 %D, [p_D]; ld.param.u32 %N, [p_N];

    mov.u32 %h, %ctaid.x;
    mov.u32 %i, %tid.x;
    setp.ge.u32 %p0, %i, %N;
    @%p0 bra L_W_END;

    mul.lo.u32 %hd, %h, %N;
    mul.lo.u32 %row_s, %h, %N;
    add.u32 %row_s, %row_s, %i;
    mul.lo.u32 %row_s, %row_s, %N;

    // Zero initial state row S[h, i, 0..N-1]
    mov.u32 %j, 0;
L_W_ZERO:
    setp.ge.u32 %p1, %j, %N;
    @%p1 bra L_W_TLOOP_INIT;
    add.u32 %base, %row_s, %j; mul.wide.u32 %off, %base, 4; add.u64 %addr, %S, %off;
    mov.f32 %sv, 0f00000000; st.global.f32 [%addr], %sv;
    add.u32 %j, %j, 1;
    bra L_W_ZERO;

L_W_TLOOP_INIT:
    mov.f32 %c_neg1, 0fBF800000; // -1.0
    mov.f32 %c_pos1, 0f3F800000; //  1.0
    mov.f32 %c_half, 0f3F000000; //  0.5
    mov.f32 %c_qtr,  0f3E800000; //  0.25
    mov.u32 %t, 0;
L_W_TLOOP:
    setp.ge.u32 %p2, %t, %T;
    @%p2 bra L_W_END;

    mad.lo.u32 %base, %t, %D, %hd;
    add.u32 %j, %base, %i;
    mul.wide.u32 %off, %j, 4;
    add.u64 %addr, %W, %off; ld.global.f32 %wr, [%addr];
    add.u64 %addr, %V, %off; ld.global.f32 %vi, [%addr];
    max.f32 %wr, %wr, %c_neg1;
    min.f32 %wr, %wr, %c_pos1;
    fma.rn.f32 %dec, %wr, %c_qtr, %c_half;

    mov.f32 %acc, 0f00000000;
    mov.u32 %j, 0;
L_W_JLOOP:
    setp.ge.u32 %p3, %j, %N;
    @%p3 bra L_W_STORE_Y;

    // Load S[h, i, j], K[t, h*N+j], R[t, h*N+j]
    add.u32 %t, %t, 0;
    add.u32 %hd, %hd, 0;
    mul.wide.u32 %off, %row_s, 4;
    cvt.u64.u32 %addr, %j; shl.b64 %addr, %addr, 2; add.u64 %off, %off, %addr;
    add.u64 %addr, %S, %off; ld.global.f32 %sv, [%addr];

    mul.wide.u32 %off, %base, 4;
    cvt.u64.u32 %addr, %j; shl.b64 %addr, %addr, 2; add.u64 %off, %off, %addr;
    add.u64 %addr, %K, %off; ld.global.f32 %kj, [%addr];
    add.u64 %addr, %R, %off; ld.global.f32 %rj, [%addr];

    mul.rn.f32 %sv, %dec, %sv;
    fma.rn.f32 %sv, %kj, %vi, %sv;
    mul.wide.u32 %off, %row_s, 4;
    cvt.u64.u32 %addr, %j; shl.b64 %addr, %addr, 2; add.u64 %off, %off, %addr;
    add.u64 %addr, %S, %off; st.global.f32 [%addr], %sv;

    fma.rn.f32 %acc, %sv, %rj, %acc;
    add.u32 %j, %j, 1;
    bra L_W_JLOOP;

L_W_STORE_Y:
    cvt.rn.f32.u32 %rj, %N;
    div.rn.f32 %acc, %acc, %rj;
    add.u32 %j, %base, %i;
    mul.wide.u32 %off, %j, 4;
    add.u64 %addr, %Y, %off;
    st.global.f32 [%addr], %acc;

    add.u32 %t, %t, 1;
    bra L_W_TLOOP;

L_W_END:
    ret;
}

// 4. In-place Squared-ReLU: x = max(0, x)^2
.visible .entry noble_rwkv7_sqrelu(
    .param .u64 p_U,
    .param .u32 p_len
) {
    .reg .pred %p0;
    .reg .u32 %idx, %bx, %nt, %tx, %len;
    .reg .u64 %U, %off, %addr;
    .reg .f32 %v, %z;
    ld.param.u64 %U, [p_U];
    ld.param.u32 %len, [p_len];
    mov.u32 %bx, %ctaid.x;
    mov.u32 %nt, %ntid.x;
    mov.u32 %tx, %tid.x;
    mad.lo.u32 %idx, %bx, %nt, %tx;
    setp.ge.u32 %p0, %idx, %len;
    @%p0 bra L_SQ_END;
    mul.wide.u32 %off, %idx, 4; add.u64 %addr, %U, %off;
    ld.global.f32 %v, [%addr];
    mov.f32 %z, 0f00000000;
    max.f32 %v, %v, %z;
    mul.rn.f32 %v, %v, %v;
    st.global.f32 [%addr], %v;
L_SQ_END:
    ret;
}

// 5. Residual Add: Out[i] = A[i] + B[i]
.visible .entry noble_rwkv7_add_resid(
    .param .u64 p_A,
    .param .u64 p_B,
    .param .u64 p_Out,
    .param .u32 p_len
) {
    .reg .pred %p0;
    .reg .u32 %idx, %bx, %nt, %tx, %len;
    .reg .u64 %A, %B, %Out, %off, %addr;
    .reg .f32 %a, %b, %c;
    ld.param.u64 %A, [p_A]; ld.param.u64 %B, [p_B]; ld.param.u64 %Out, [p_Out];
    ld.param.u32 %len, [p_len];
    mov.u32 %bx, %ctaid.x;
    mov.u32 %nt, %ntid.x;
    mov.u32 %tx, %tid.x;
    mad.lo.u32 %idx, %bx, %nt, %tx;
    setp.ge.u32 %p0, %idx, %len;
    @%p0 bra L_AD_END;
    mul.wide.u32 %off, %idx, 4;
    add.u64 %addr, %A, %off; ld.global.f32 %a, [%addr];
    add.u64 %addr, %B, %off; ld.global.f32 %b, [%addr];
    add.rn.f32 %c, %a, %b;
    add.u64 %addr, %Out, %off; st.global.f32 [%addr], %c;
L_AD_END:
    ret;
}
"#
    .to_string()
}

fn emit_rwkv7_cuda_layer_runner_c() -> String {
    r#"#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int CUresult;
typedef int CUdevice;
typedef void* CUcontext;
typedef void* CUmodule;
typedef void* CUfunction;
typedef uint64_t CUdeviceptr;
#define CHECK(c) do { CUresult r = (c); if (r != 0) { fprintf(stderr, "CUDA error %d at %d\n", r, __LINE__); return 4; } } while (0)

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL; uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_scaled(uint64_t u, float scale) { return (float)((int)(u >> 53) - 1024) * (scale / 1024.0f); }
static uint32_t canon_bits(float f) { if (f == 0.0f) return 0u; uint32_t b = 0; memcpy(&b, &f, 4); return b; }
static uint64_t now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec*1000000000ULL + (uint64_t)ts.tv_nsec; }

static void gemm_f64(const double* A, const double* B, double* C, int M, int K, int N) {
  for (int i = 0; i < M; i++)
    for (int j = 0; j < N; j++) {
      double acc = 0.0;
      for (int k = 0; k < K; k++) acc += A[i*K+k] * B[k*N+j];
      C[i*N+j] = acc;
    }
}

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  FILE* f = fopen(argv[1], "rb"); if (!f) return 2;
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  char* ptx = (char*)malloc((size_t)sz + 1);
  if (!ptx || fread(ptx, 1, (size_t)sz, f) != (size_t)sz) return 2;
  ptx[sz] = '\0'; fclose(f);

  unsigned long long seed_u = 0;
  int T = 0, D = 0, H = 0, F = 0, iters = 1;
  double eps_d = 1e-4;
  if (scanf("%llu %d %d %d %d %lf %d", &seed_u, &T, &D, &H, &F, &eps_d, &iters) != 7) return 3;
  if (T <= 0 || D <= 0 || H <= 0 || F <= 0 || (D % H) != 0 || iters <= 0) {
    printf("{\"target\":\"cuda-f32\",\"status\":\"failed\",\"error\":\"E_INVALID_DIMS\"}\n");
    return 2;
  }
  uint32_t uT = (uint32_t)T, uD = (uint32_t)D, uN = (uint32_t)(D / H), uF = (uint32_t)F;
  uint32_t uTD = uT * uD, uTF = uT * uF;
  float eps = (float)eps_d;
  if (!isfinite(eps_d) || !(eps_d > 0.0) || !isfinite(eps) || !(eps > 0.0f) || !isfinite(1.0f / sqrtf(eps))) {
    printf("{\"target\":\"cuda-f32\",\"status\":\"failed\",\"error\":\"E_EPS_UNDERFLOW_F32\",\"eps\":%.17e,\"eps_f32\":%.9e}\n", eps_d, (double)eps);
    return 2;
  }
  int N = D / H;

  uint64_t st = (uint64_t)seed_u ^ 0x243f6a8885a308d3ULL;
  float* X = (float*)malloc((size_t)(T * D) * sizeof(float));
  float* g1 = (float*)malloc((size_t)D * sizeof(float));
  float* g2 = (float*)malloc((size_t)D * sizeof(float));
  float* Wr = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Ww = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wk = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wv = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wo = (float*)malloc((size_t)(D * D) * sizeof(float));
  float* Wfu = (float*)malloc((size_t)(D * F) * sizeof(float));
  float* Wfd = (float*)malloc((size_t)(F * D) * sizeof(float));
  float* Yout = (float*)calloc((size_t)(T * D), sizeof(float));
  for (int i = 0; i < T * D; i++) X[i] = dyadic_scaled(splitmix64(&st), 0.5f);
  for (int i = 0; i < D; i++) g1[i] = 0.5f + 0.5f * fabsf(dyadic_scaled(splitmix64(&st), 1.0f));
  for (int i = 0; i < D; i++) g2[i] = 0.5f + 0.5f * fabsf(dyadic_scaled(splitmix64(&st), 1.0f));
  for (int i = 0; i < D * D; i++) Wr[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Ww[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wk[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wv[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * D; i++) Wo[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < D * F; i++) Wfu[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);
  for (int i = 0; i < F * D; i++) Wfd[i] = dyadic_scaled(splitmix64(&st), 0.00390625f);

  const char* lib_path = getenv("NOBLE_LIBCUDA_PATH");
  if (!lib_path) lib_path = "/run/opengl-driver/lib/libcuda.so";
  void* lib = dlopen(lib_path, RTLD_NOW);
  if (!lib) lib = dlopen("libcuda.so.1", RTLD_NOW);
  if (!lib) return 5;
  CUresult (*cuInit)(unsigned) = dlsym(lib, "cuInit");
  CUresult (*cuDeviceGet)(CUdevice*, int) = dlsym(lib, "cuDeviceGet");
  CUresult (*cuDeviceGetName)(char*, int, CUdevice) = dlsym(lib, "cuDeviceGetName");
  CUresult (*cuCtxCreate)(CUcontext*, unsigned, CUdevice) = dlsym(lib, "cuCtxCreate_v2");
  CUresult (*cuModuleLoadData)(CUmodule*, const void*) = dlsym(lib, "cuModuleLoadData");
  CUresult (*cuModuleGetFunction)(CUfunction*, CUmodule, const char*) = dlsym(lib, "cuModuleGetFunction");
  CUresult (*cuMemAlloc)(CUdeviceptr*, size_t) = dlsym(lib, "cuMemAlloc_v2");
  CUresult (*cuMemcpyHtoD)(CUdeviceptr, const void*, size_t) = dlsym(lib, "cuMemcpyHtoD_v2");
  CUresult (*cuMemcpyDtoH)(void*, CUdeviceptr, size_t) = dlsym(lib, "cuMemcpyDtoH_v2");
  CUresult (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**) = dlsym(lib, "cuLaunchKernel");
  CUresult (*cuCtxSynchronize)(void) = dlsym(lib, "cuCtxSynchronize");

  CHECK(cuInit(0));
  CUdevice dev = 0; CHECK(cuDeviceGet(&dev, 0));
  char gpu_name[128] = {0}; CHECK(cuDeviceGetName(gpu_name, sizeof(gpu_name), dev));
  CUcontext ctx = NULL; CHECK(cuCtxCreate(&ctx, 0, dev));
  CUmodule mod = NULL; CHECK(cuModuleLoadData(&mod, ptx));
  CUfunction fn_rn, fn_gemm, fn_wkv, fn_sq, fn_add;
  CHECK(cuModuleGetFunction(&fn_rn, mod, "noble_rwkv7_rmsnorm"));
  CHECK(cuModuleGetFunction(&fn_gemm, mod, "noble_rwkv7_gemm16"));
  CHECK(cuModuleGetFunction(&fn_wkv, mod, "noble_rwkv7_wkv7_scan"));
  CHECK(cuModuleGetFunction(&fn_sq, mod, "noble_rwkv7_sqrelu"));
  CHECK(cuModuleGetFunction(&fn_add, mod, "noble_rwkv7_add_resid"));

  CUdeviceptr dX, dg1, dg2, dWr, dWw, dWk, dWv, dWo, dWfu, dWfd;
  CUdeviceptr dh1, dR, dW, dK, dV, dS, dYw, dTmp, dX1, dh2, dU, dYout;
  size_t sTD = (size_t)(T*D)*4, sD = (size_t)D*4, sDD = (size_t)(D*D)*4, sDF = (size_t)(D*F)*4, sTF = (size_t)(T*F)*4, sS = (size_t)(H*N*N)*4;
  CHECK(cuMemAlloc(&dX, sTD)); CHECK(cuMemcpyHtoD(dX, X, sTD));
  CHECK(cuMemAlloc(&dg1, sD)); CHECK(cuMemcpyHtoD(dg1, g1, sD));
  CHECK(cuMemAlloc(&dg2, sD)); CHECK(cuMemcpyHtoD(dg2, g2, sD));
  CHECK(cuMemAlloc(&dWr, sDD)); CHECK(cuMemcpyHtoD(dWr, Wr, sDD));
  CHECK(cuMemAlloc(&dWw, sDD)); CHECK(cuMemcpyHtoD(dWw, Ww, sDD));
  CHECK(cuMemAlloc(&dWk, sDD)); CHECK(cuMemcpyHtoD(dWk, Wk, sDD));
  CHECK(cuMemAlloc(&dWv, sDD)); CHECK(cuMemcpyHtoD(dWv, Wv, sDD));
  CHECK(cuMemAlloc(&dWo, sDD)); CHECK(cuMemcpyHtoD(dWo, Wo, sDD));
  CHECK(cuMemAlloc(&dWfu, sDF)); CHECK(cuMemcpyHtoD(dWfu, Wfu, sDF));
  CHECK(cuMemAlloc(&dWfd, sDF)); CHECK(cuMemcpyHtoD(dWfd, Wfd, sDF));
  CHECK(cuMemAlloc(&dh1, sTD)); CHECK(cuMemAlloc(&dR, sTD)); CHECK(cuMemAlloc(&dW, sTD));
  CHECK(cuMemAlloc(&dK, sTD)); CHECK(cuMemAlloc(&dV, sTD)); CHECK(cuMemAlloc(&dS, sS));
  CHECK(cuMemAlloc(&dYw, sTD)); CHECK(cuMemAlloc(&dTmp, sTD)); CHECK(cuMemAlloc(&dX1, sTD));
  CHECK(cuMemAlloc(&dh2, sTD)); CHECK(cuMemAlloc(&dU, sTF)); CHECK(cuMemAlloc(&dYout, sTD));

  unsigned gxD = (uD + 15) / 16, gyT = (uT + 15) / 16, gxF = (uF + 15) / 16;
  unsigned gTD = (uTD + 255) / 256, gTF = (uTF + 255) / 256;

  void* a_rn1[6] = { &dX, &dg1, &dh1, &uT, &uD, &eps };
  void* a_gr[6]  = { &dh1, &dWr, &dR, &uT, &uD, &uD };
  void* a_gw[6]  = { &dh1, &dWw, &dW, &uT, &uD, &uD };
  void* a_gk[6]  = { &dh1, &dWk, &dK, &uT, &uD, &uD };
  void* a_gv[6]  = { &dh1, &dWv, &dV, &uT, &uD, &uD };
  void* a_wkv[9] = { &dR, &dW, &dK, &dV, &dS, &dYw, &uT, &uD, &uN };
  void* a_go[6]  = { &dYw, &dWo, &dTmp, &uT, &uD, &uD };
  void* a_ad1[4] = { &dX, &dTmp, &dX1, &uTD };
  void* a_rn2[6] = { &dX1, &dg2, &dh2, &uT, &uD, &eps };
  void* a_gfu[6] = { &dh2, &dWfu, &dU, &uT, &uD, &uF };
  void* a_sq[2]  = { &dU, &uTF };
  void* a_gfd[6] = { &dU, &dWfd, &dTmp, &uT, &uF, &uD };
  void* a_ad2[4] = { &dX1, &dTmp, &dYout, &uTD };

  // Warmup + timed runs
  for (int it = -1; it < iters; it++) {
    uint64_t t_start = (it == 0) ? now_ns() : 0;
    CHECK(cuLaunchKernel(fn_rn, uT, 1, 1, 1, 1, 1, 0, NULL, a_rn1, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gr, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gw, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gk, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gv, NULL));
    CHECK(cuLaunchKernel(fn_wkv, (unsigned)H, 1, 1, uN, 1, 1, 0, NULL, a_wkv, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_go, NULL));
    CHECK(cuLaunchKernel(fn_add, gTD, 1, 1, 256, 1, 1, 0, NULL, a_ad1, NULL));
    CHECK(cuLaunchKernel(fn_rn, uT, 1, 1, 1, 1, 1, 0, NULL, a_rn2, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxF, gyT, 1, 16, 16, 1, 0, NULL, a_gfu, NULL));
    CHECK(cuLaunchKernel(fn_sq, gTF, 1, 1, 256, 1, 1, 0, NULL, a_sq, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gfd, NULL));
    CHECK(cuLaunchKernel(fn_add, gTD, 1, 1, 256, 1, 1, 0, NULL, a_ad2, NULL));
    if (it == -1) CHECK(cuCtxSynchronize());
    (void)t_start;
  }
  uint64_t t0 = now_ns();
  for (int it = 0; it < iters; it++) {
    CHECK(cuLaunchKernel(fn_rn, uT, 1, 1, 1, 1, 1, 0, NULL, a_rn1, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gr, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gw, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gk, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gv, NULL));
    CHECK(cuLaunchKernel(fn_wkv, (unsigned)H, 1, 1, uN, 1, 1, 0, NULL, a_wkv, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_go, NULL));
    CHECK(cuLaunchKernel(fn_add, gTD, 1, 1, 256, 1, 1, 0, NULL, a_ad1, NULL));
    CHECK(cuLaunchKernel(fn_rn, uT, 1, 1, 1, 1, 1, 0, NULL, a_rn2, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxF, gyT, 1, 16, 16, 1, 0, NULL, a_gfu, NULL));
    CHECK(cuLaunchKernel(fn_sq, gTF, 1, 1, 256, 1, 1, 0, NULL, a_sq, NULL));
    CHECK(cuLaunchKernel(fn_gemm, gxD, gyT, 1, 16, 16, 1, 0, NULL, a_gfd, NULL));
    CHECK(cuLaunchKernel(fn_add, gTD, 1, 1, 256, 1, 1, 0, NULL, a_ad2, NULL));
  }
  CHECK(cuCtxSynchronize());
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)((long long)iters * 1000LL);
  CHECK(cuMemcpyDtoH(Yout, dYout, sTD));

  // FP64 golden oracle check
  double* fX = (double*)malloc((size_t)(T*D)*8); double* fg1 = (double*)malloc((size_t)D*8); double* fg2 = (double*)malloc((size_t)D*8);
  double* fWr = (double*)malloc((size_t)(D*D)*8); double* fWw = (double*)malloc((size_t)(D*D)*8);
  double* fWk = (double*)malloc((size_t)(D*D)*8); double* fWv = (double*)malloc((size_t)(D*D)*8);
  double* fWo = (double*)malloc((size_t)(D*D)*8); double* fWfu = (double*)malloc((size_t)(D*F)*8); double* fWfd = (double*)malloc((size_t)(F*D)*8);
  for (int i=0;i<T*D;i++) fX[i]=X[i];
  for (int i=0;i<D;i++) { fg1[i]=g1[i]; fg2[i]=g2[i]; }
  for (int i=0;i<D*D;i++) { fWr[i]=Wr[i]; fWw[i]=Ww[i]; fWk[i]=Wk[i]; fWv[i]=Wv[i]; fWo[i]=Wo[i]; }
  for (int i=0;i<D*F;i++) fWfu[i]=Wfu[i];
  for (int i=0;i<F*D;i++) fWfd[i]=Wfd[i];
  double* fh1=(double*)malloc((size_t)(T*D)*8); double* fR=(double*)malloc((size_t)(T*D)*8); double* fW=(double*)malloc((size_t)(T*D)*8);
  double* fK=(double*)malloc((size_t)(T*D)*8); double* fV=(double*)malloc((size_t)(T*D)*8); double* fYw=(double*)malloc((size_t)(T*D)*8);
  double* fX1=(double*)malloc((size_t)(T*D)*8); double* fh2=(double*)malloc((size_t)(T*D)*8); double* fU=(double*)malloc((size_t)(T*F)*8);
  double* fYout=(double*)malloc((size_t)(T*D)*8); double* fS=(double*)calloc((size_t)(H*N*N), 8);
  for (int t=0;t<T;t++) { double ss=0; for(int d=0;d<D;d++) ss+=fX[t*D+d]*fX[t*D+d]; double inv=1.0/sqrt(ss/D+eps_d); for(int d=0;d<D;d++) fh1[t*D+d]=fX[t*D+d]*inv*fg1[d]; }
  gemm_f64(fh1,fWr,fR,T,D,D); gemm_f64(fh1,fWw,fW,T,D,D); gemm_f64(fh1,fWk,fK,T,D,D); gemm_f64(fh1,fWv,fV,T,D,D);
  for (int t=0;t<T;t++) for (int h=0;h<H;h++) {
    int base=t*D+h*N; double* Sh=fS+h*N*N;
    for (int i=0;i<N;i++) {
      double wr=fW[base+i]; if(wr<-1.0) wr=-1.0; if(wr>1.0) wr=1.0; double dec=0.5+0.25*wr; double vi=fV[base+i]; double acc=0;
      for (int j=0;j<N;j++) { double ns=dec*Sh[i*N+j]+fK[base+j]*vi; Sh[i*N+j]=ns; acc+=ns*fR[base+j]; }
      fYw[base+i]=acc/(double)N;
    }
  }
  gemm_f64(fYw,fWo,fX1,T,D,D); for(int i=0;i<T*D;i++) fX1[i]+=fX[i];
  for (int t=0;t<T;t++) { double ss=0; for(int d=0;d<D;d++) ss+=fX1[t*D+d]*fX1[t*D+d]; double inv=1.0/sqrt(ss/D+eps_d); for(int d=0;d<D;d++) fh2[t*D+d]=fX1[t*D+d]*inv*fg2[d]; }
  gemm_f64(fh2,fWfu,fU,T,D,F); for(int i=0;i<T*F;i++){ double u=fU[i]>0?fU[i]:0; fU[i]=u*u; }
  gemm_f64(fU,fWfd,fYout,T,F,D); for(int i=0;i<T*D;i++) fYout[i]+=fX1[i];

  uint64_t csum = 0xcbf29ce484222325ULL;
  double max_err = 0.0;
  int nonfinite_count = 0;
  for (int i = 0; i < T * D; i++) {
    float got = Yout[i];
    double ref = fYout[i];
    csum ^= (uint64_t)canon_bits(got); csum *= 0x100000001b3ULL;
    double e = fabs((double)got - ref);
    if (!isfinite((double)got) || !isfinite(ref) || !isfinite(e)) {
      nonfinite_count++;
    } else if (e > max_err) {
      max_err = e;
    }
  }
  if (nonfinite_count > 0 || !isfinite(max_err)) {
    printf("{\"gpu\":\"%s\",\"T\":%d,\"D\":%d,\"H\":%d,\"F\":%d,\"nonfinite_count\":%d,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\"}\n",
           gpu_name, T, D, H, F, nonfinite_count);
    return 1;
  }
  double tok_s = (avg_us > 0) ? ((double)T * 1e6 / (double)avg_us) : 0.0;
  printf("{\"gpu\":\"%s\",\"T\":%d,\"D\":%d,\"H\":%d,\"F\":%d,\"checksum_str\":\"%llu\",\"max_err\":%.17e,\"avg_us\":%llu,\"tokens_per_sec\":%.1f}\n",
         gpu_name, T, D, H, F, (unsigned long long)csum, max_err, (unsigned long long)avg_us, tok_s);
  return 0;
}
"#
    .to_string()
}

/// Apple M4 MLX + Custom Fused Metal MSL WKV7 Scan Transformer Layer runner.
fn emit_rwkv7_mlx_layer_py() -> String {
    r#"import json, math, struct, sys, time
import numpy as np
import mlx.core as mx

def splitmix64(st):
    st = (st + 0x9e3779b97f4a7c15) & 0xFFFFFFFFFFFFFFFF
    z = st
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & 0xFFFFFFFFFFFFFFFF
    return st, (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

def gen_arr(st, n, scale):
    out = np.empty(n, dtype=np.float32)
    for i in range(n):
        st, u = splitmix64(st)
        out[i] = np.float32(((u >> 53) - 1024) * (scale / 1024.0))
    return st, out

def gen_gamma(st, n):
    out = np.empty(n, dtype=np.float32)
    for i in range(n):
        st, u = splitmix64(st)
        out[i] = np.float32(0.5 + 0.5 * abs(((u >> 53) - 1024) / 1024.0))
    return st, out

seed, T, D, H, F, eps, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
eps_f32 = float(np.float32(eps))
if not (math.isfinite(eps) and eps > 0.0 and math.isfinite(eps_f32) and eps_f32 > 0.0 and math.isfinite(1.0 / math.sqrt(eps_f32))):
    print(json.dumps({"target": "mlx-f32", "status": "failed", "error": "E_EPS_UNDERFLOW_F32", "eps": eps, "eps_f32": eps_f32}))
    sys.exit(2)
N = D // H
st = seed ^ 0x243f6a8885a308d3
st, X_np = gen_arr(st, T * D, 0.5)
st, g1_np = gen_gamma(st, D)
st, g2_np = gen_gamma(st, D)
st, Wr_np = gen_arr(st, D * D, 0.00390625)
st, Ww_np = gen_arr(st, D * D, 0.00390625)
st, Wk_np = gen_arr(st, D * D, 0.00390625)
st, Wv_np = gen_arr(st, D * D, 0.00390625)
st, Wo_np = gen_arr(st, D * D, 0.00390625)
st, Wfu_np = gen_arr(st, D * F, 0.00390625)
st, Wfd_np = gen_arr(st, F * D, 0.00390625)

X = mx.array(X_np.reshape(T, D))
g1 = mx.array(g1_np); g2 = mx.array(g2_np)
Wr = mx.array(Wr_np.reshape(D, D)); Ww = mx.array(Ww_np.reshape(D, D))
Wk = mx.array(Wk_np.reshape(D, D)); Wv = mx.array(Wv_np.reshape(D, D))
Wo = mx.array(Wo_np.reshape(D, D))
Wfu = mx.array(Wfu_np.reshape(D, F)); Wfd = mx.array(Wfd_np.reshape(F, D))

wkv7_metal_src = f"""
uint h = threadgroup_position_in_grid.x;
uint i = thread_position_in_threadgroup.x;
uint T_len = {T}u;
uint D_dim = {D}u;
uint N_dim = {N}u;
if (i >= N_dim) return;
float state[{N}];
for (uint j = 0; j < N_dim; ++j) state[j] = 0.0f;
uint hd = h * N_dim;
for (uint t = 0; t < T_len; ++t) {{
    uint base = t * D_dim + hd;
    float wr = clamp(W[base + i], -1.0f, 1.0f);
    float dec = 0.5f + 0.25f * wr;
    float vi = V[base + i];
    float acc = 0.0f;
    for (uint j = 0; j < N_dim; ++j) {{
        float ns = fma(K[base + j], vi, dec * state[j]);
        state[j] = ns;
        acc = fma(ns, R[base + j], acc);
    }}
    Y[base + i] = acc / (float)N_dim;
}}
"""

wkv7_kern = mx.fast.metal_kernel(
    name="noble_m4_rwkv7_wkv7_scan",
    input_names=["R", "W", "K", "V"],
    output_names=["Y"],
    source=wkv7_metal_src,
)

def run_layer():
    inv1 = mx.rsqrt(mx.mean(X * X, axis=-1, keepdims=True) + eps)
    h1 = (X * inv1) * g1
    R = mx.matmul(h1, Wr)
    W = mx.matmul(h1, Ww)
    K = mx.matmul(h1, Wk)
    V = mx.matmul(h1, Wv)
    Yw = wkv7_kern(
        inputs=[R.reshape(-1), W.reshape(-1), K.reshape(-1), V.reshape(-1)],
        grid=(H * N, 1, 1),
        threadgroup=(N, 1, 1),
        output_shapes=[(T * D,)],
        output_dtypes=[mx.float32],
    )[0].reshape(T, D)
    X1 = X + mx.matmul(Yw, Wo)
    inv2 = mx.rsqrt(mx.mean(X1 * X1, axis=-1, keepdims=True) + eps)
    h2 = (X1 * inv2) * g2
    U = mx.maximum(mx.matmul(h2, Wfu), 0.0)
    U2 = U * U
    return X1 + mx.matmul(U2, Wfd)

out = run_layer()
mx.eval(out)
t0 = time.perf_counter_ns()
for _ in range(iters):
    out = run_layer()
    mx.eval(out)
avg_us = int((time.perf_counter_ns() - t0) / (iters * 1000))
y_m4 = np.array(out, dtype=np.float32).reshape(-1)

# FP64 NumPy golden reference
dX = X_np.reshape(T, D).astype(np.float64)
dg1 = g1_np.astype(np.float64); dg2 = g2_np.astype(np.float64)
dh1 = (dX / np.sqrt(np.mean(dX * dX, axis=-1, keepdims=True) + eps)) * dg1
dR = dh1 @ Wr_np.reshape(D, D).astype(np.float64)
dW = dh1 @ Ww_np.reshape(D, D).astype(np.float64)
dK = dh1 @ Wk_np.reshape(D, D).astype(np.float64)
dV = dh1 @ Wv_np.reshape(D, D).astype(np.float64)
dS = np.zeros((H, N, N), dtype=np.float64)
dYw = np.zeros((T, D), dtype=np.float64)
for t in range(T):
    for h in range(H):
        sl = slice(h * N, (h + 1) * N)
        dec = 0.5 + 0.25 * np.clip(dW[t, sl], -1.0, 1.0)
        dS[h] = dec[:, None] * dS[h] + dV[t, sl][:, None] * dK[t, sl][None, :]
        dYw[t, sl] = (dS[h] @ dR[t, sl]) / float(N)
dX1 = dX + dYw @ Wo_np.reshape(D, D).astype(np.float64)
dh2 = (dX1 / np.sqrt(np.mean(dX1 * dX1, axis=-1, keepdims=True) + eps)) * dg2
dU = np.maximum(dh2 @ Wfu_np.reshape(D, F).astype(np.float64), 0.0)
dYout = (dX1 + (dU * dU) @ Wfd_np.reshape(F, D).astype(np.float64)).reshape(-1)

diff = np.abs(y_m4.astype(np.float64) - dYout)
nonfinite_mask = (~np.isfinite(y_m4)) | (~np.isfinite(dYout)) | (~np.isfinite(diff))
nonfinite_count = int(np.count_nonzero(nonfinite_mask))
if nonfinite_count > 0:
    print(json.dumps({
        "device": str(mx.default_device()),
        "T": T, "D": D, "H": H, "F": F,
        "nonfinite_count": nonfinite_count,
        "status": "failed",
        "error": "E_NONFINITE_OUTPUT",
    }))
    sys.exit(1)
max_err = float(np.max(diff))
if not math.isfinite(max_err):
    print(json.dumps({
        "device": str(mx.default_device()),
        "T": T, "D": D, "H": H, "F": F,
        "nonfinite_count": 1,
        "status": "failed",
        "error": "E_NONFINITE_OUTPUT",
    }))
    sys.exit(1)
csum = 0xcbf29ce484222325
for v in y_m4:
    bits = 0 if float(v) == 0.0 else struct.unpack("<I", struct.pack("<f", float(v)))[0]
    csum = ((csum ^ bits) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
tok_s = (T * 1e6 / avg_us) if avg_us > 0 else 0.0
print(json.dumps({
    "device": str(mx.default_device()),
    "T": T, "D": D, "H": H, "F": F,
    "checksum_str": str(csum),
    "max_err": max_err,
    "avg_us": avg_us,
    "tokens_per_sec": round(tok_s, 1),
}))
"#
    .to_string()
}

pub fn emit_rwkv7_layer_bundle(
    cfg: Rwkv7LayerConfig,
    seed: u64,
    input_relation: Option<InputRelation>,
) -> Result<Rwkv7LayerArtifacts, String> {
    let error_cert = certify_rwkv7_layer_error_bound(&cfg, input_relation)?;
    Ok(Rwkv7LayerArtifacts {
        schema: "noble-rwkv7-layer-bundle/v1".to_string(),
        seed,
        stepper_tensor_descs: build_stepper_tensor_descs(&cfg),
        error_cert,
        cpu_ref_driver_c: emit_rwkv7_cpu_ref_c(),
        nvptx_layer_ptx: emit_rwkv7_nvptx_layer_ptx(),
        cuda_layer_runner_c: emit_rwkv7_cuda_layer_runner_c(),
        mlx_metal_layer_py: emit_rwkv7_mlx_layer_py(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rwkv7_layer_certifies_and_refuses_omitted_relation() {
        let cfg = Rwkv7LayerConfig {
            seq_len: 32,
            d_model: 256,
            n_heads: 4,
            d_ffn: 512,
            eps: 1e-4,
            max_abs_x: 0.5,
            max_abs_w: 0.0625,
            max_abs_gamma: 1.0,
        };
        assert!(certify_rwkv7_layer_error_bound(&cfg, None).is_err());
        let cert = certify_rwkv7_layer_error_bound(&cfg, Some(InputRelation::ExactDyadic)).unwrap();
        assert_eq!(cert.head_dim, 64);
        assert_eq!(cert.stages.len(), 5);
        assert!(cert.final_max_abs_error > 0.0 && cert.final_max_abs_error.is_finite());
    }

    #[test]
    fn rwkv7_layer_refuses_eps_underflow_f32_and_nonfinite() {
        let mut cfg = Rwkv7LayerConfig {
            seq_len: 1,
            d_model: 1,
            n_heads: 1,
            d_ffn: 1,
            eps: 1e-46,
            max_abs_x: 0.5,
            max_abs_w: 0.00390625,
            max_abs_gamma: 1.0,
        };
        let err =
            certify_rwkv7_layer_error_bound(&cfg, Some(InputRelation::ExactDyadic)).unwrap_err();
        assert!(
            err.contains("E_EPS_UNDERFLOW_F32"),
            "expected E_EPS_UNDERFLOW_F32 for eps=1e-46, got: {err}"
        );

        for bad_eps in [0.0, -1e-4, f64::NAN, f64::INFINITY] {
            cfg.eps = bad_eps;
            assert!(
                certify_rwkv7_layer_error_bound(&cfg, Some(InputRelation::ExactDyadic)).is_err(),
                "expected refusal for eps={bad_eps}"
            );
        }

        // eps = 1e40 overflows f32 to +inf -> must also be refused with E_EPS_UNDERFLOW_F32
        cfg.eps = 1e40;
        let err_ovf =
            certify_rwkv7_layer_error_bound(&cfg, Some(InputRelation::ExactDyadic)).unwrap_err();
        assert!(
            err_ovf.contains("E_EPS_UNDERFLOW_F32"),
            "expected E_EPS_UNDERFLOW_F32 for eps=1e40, got: {err_ovf}"
        );
    }
}
