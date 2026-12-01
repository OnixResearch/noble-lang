use serde::{Deserialize, Serialize};

use noble_pcc::equiv::InputRelation;
use noble_ssa::ir::blake3_domain;
use crate::lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE};

/// Input magnitude bounds for the RWKV-7 WKV7 bounded-`Scan` recurrence:
/// `S_t = w_t * S_{t-1} + k_t * v_t`, `y_t = r_t * S_t` for `t = 0..T-1`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Wkv7ScanBounds {
    pub max_abs_s0: f64,
    pub max_abs_w: f64,
    pub max_abs_k: f64,
    pub max_abs_v: f64,
    pub max_abs_r: f64,
}

/// Multi-step `NGRAPH-ERR-01` analytical rounding-error certificate over `T` scan steps.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Wkv7ScanErrorCert {
    pub schema: String,
    pub steps: usize,
    pub input_relation: InputRelation,
    pub max_state_magnitude: f64,
    pub max_output_magnitude: f64,
    pub max_state_abs_err: f64,
    pub max_output_abs_err: f64,
    pub certificate_blake3: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Wkv7ScanArtifacts {
    pub schema: String,
    pub batch_lanes: usize,
    pub steps: usize,
    pub seed: u64,
    pub error_cert: Wkv7ScanErrorCert,
    pub ref_y_checksum_str: String,
    pub ref_s_checksum_str: String,
    pub ref_max_y_err_vs_f64: f64,
    pub ref_max_s_err_vs_f64: f64,
    pub mlir_source: String,
    pub mlir_host_driver_c: String,
    pub nvptx_kernel_ir: String,
    pub nvptx_entry_name: String,
    pub cuda_driver_runner_c: String,
    pub amdgpu_kernel_ir: String,
    pub amdgpu_entry_name: String,
    pub mlx_metal_kernel_source: String,
    pub mlx_cpp_driver_source: String,
}

/// Certifies multi-step IEEE-754 binary32 rounding error for a `T`-step bounded-`Scan` WKV7
/// recurrence (`S_t = w_t * S_{t-1} + k_t * v_t`, `y_t = r_t * S_t`) under `NGRAPH-ERR-01`.
/// Refuses omitted `input_relation`, `steps == 0`, negative/non-finite bounds, or overflow.
pub fn certify_wkv7_scan_error_bound(
    steps: usize,
    input_relation: Option<InputRelation>,
    bounds: &Wkv7ScanBounds,
) -> Result<Wkv7ScanErrorCert, String> {
    if steps == 0 {
        return Err("WKV7 NGRAPH-ERR-01 refusal: steps must be >= 1".to_string());
    }
    let rel = input_relation.ok_or_else(|| {
        "WKV7 NGRAPH-ERR-01 refusal: input_relation omitted (initial representation error MUST be stated explicitly)"
            .to_string()
    })?;
    let init_err = match rel {
        InputRelation::ExactDyadic => 0.0f64,
        InputRelation::BoundedInputError {
            max_input_abs_error,
        } => {
            if !(max_input_abs_error >= 0.0 && max_input_abs_error.is_finite()) {
                return Err("WKV7 NGRAPH-ERR-01 refusal: invalid max_input_abs_error".to_string());
            }
            max_input_abs_error
        }
    };
    for (name, val) in [
        ("max_abs_s0", bounds.max_abs_s0),
        ("max_abs_w", bounds.max_abs_w),
        ("max_abs_k", bounds.max_abs_k),
        ("max_abs_v", bounds.max_abs_v),
        ("max_abs_r", bounds.max_abs_r),
    ] {
        if !(val >= 0.0 && val.is_finite()) {
            return Err(format!("WKV7 NGRAPH-ERR-01 refusal: invalid {name}={val}"));
        }
    }

    const U_F32: f64 = 5.960464477539063e-8; // 2^-24
    const ETA_F32: f64 = 7.006492321624085e-46; // 2^-150
    const MAX_FINITE_F32: f64 = 3.4028234e38;

    let fmul_b = |ma: f64, ea: f64, mb: f64, eb: f64| -> (f64, f64) {
        let exact_m = ma * mb;
        let prop_e = ma * eb + mb * ea + ea * eb;
        let round_e = U_F32 * (exact_m + prop_e) + ETA_F32;
        (exact_m + prop_e + round_e, prop_e + round_e)
    };
    let fadd_b = |ma: f64, ea: f64, mb: f64, eb: f64| -> (f64, f64) {
        let exact_m = ma + mb;
        let prop_e = ea + eb;
        let round_e = U_F32 * (exact_m + prop_e) + ETA_F32;
        (exact_m + prop_e + round_e, prop_e + round_e)
    };

    let mut s_mag = bounds.max_abs_s0;
    let mut s_err = init_err;
    let mut max_s_mag = s_mag;
    let mut max_s_err = s_err;
    let mut max_y_mag = 0.0f64;
    let mut max_y_err = 0.0f64;

    for step in 0..steps {
        let (pw_m, pw_e) = fmul_b(bounds.max_abs_w, init_err, s_mag, s_err);
        let (kv_m, kv_e) = fmul_b(bounds.max_abs_k, init_err, bounds.max_abs_v, init_err);
        let (ns_m, ns_e) = fadd_b(pw_m, pw_e, kv_m, kv_e);
        let (y_m, y_e) = fmul_b(bounds.max_abs_r, init_err, ns_m, ns_e);
        if !ns_m.is_finite() || !y_m.is_finite() || !ns_e.is_finite() || !y_e.is_finite() {
            return Err(format!(
                "E_NONFINITE_CERT: WKV7 NGRAPH-ERR-01 non-finite bound at step {step}"
            ));
        }
        if ns_m > MAX_FINITE_F32 || y_m > MAX_FINITE_F32 {
            return Err(format!(
                "WKV7 NGRAPH-ERR-01 refusal: recurrence overflow at step {step} (state_mag={ns_m})"
            ));
        }
        s_mag = ns_m;
        s_err = ns_e;
        if s_mag > max_s_mag {
            max_s_mag = s_mag;
        }
        if s_err > max_s_err {
            max_s_err = s_err;
        }
        if y_m > max_y_mag {
            max_y_mag = y_m;
        }
        if y_e > max_y_err {
            max_y_err = y_e;
        }
    }

    let payload = format!(
        "wkv7-scan-err01|{}|{:?}|{:.17e}|{:.17e}|{:.17e}|{:.17e}",
        steps, rel, max_s_mag, max_y_mag, max_s_err, max_y_err
    );
    Ok(Wkv7ScanErrorCert {
        schema: "noble-wkv7-scan-err01-cert/v1".to_string(),
        steps,
        input_relation: rel,
        max_state_magnitude: max_s_mag,
        max_output_magnitude: max_y_mag,
        max_state_abs_err: max_s_err,
        max_output_abs_err: max_y_err,
        certificate_blake3: blake3_domain("noble-wkv7-scan-err01/v1", payload.as_bytes()),
    })
}

/// Deterministic SplitMix64 helper producing exact dyadic binary32 values in `[-max_abs, max_abs]`
/// or `[0.25, max_abs]` (for stable decay `w`) using power-of-2 quantized fractions (`k / 1024.0f`).
/// Identical bit-for-bit across Rust, C11, C++20, and Python!
fn splitmix64_step(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn dyadic_signed_f32(rng_u64: u64, scale_quarters: i32) -> f32 {
    // Map top 11 bits to [-1024, 1023], multiply by scale_quarters / 4096.0 -> exact binary32 dyadic in [-scale/4, scale/4]
    let q = ((rng_u64 >> 53) as i32) - 1024;
    ((q * scale_quarters) as f32) * (1.0f32 / 4096.0f32)
}

fn dyadic_decay_f32(rng_u64: u64) -> f32 {
    // Exact dyadic decay w in [0.5, 0.9375] (step 1/4096): strictly contractive (`|w| <= 0.9375`)
    let q = 2048 + ((rng_u64 >> 53) as i32 % 1793);
    (q as f32) * (1.0f32 / 4096.0f32)
}

fn canonical_f32_bits(v: f32) -> u32 {
    if v == 0.0 {
        0
    } else {
        v.to_bits()
    }
}

fn eval_wkv7_reference(batch_lanes: usize, steps: usize, seed: u64) -> (u64, u64, f64, f64) {
    let mut st = seed ^ 0x517c_c1b7_2722_0a95;
    let mut s0_f32 = vec![0.0f32; batch_lanes];
    for slot in &mut s0_f32 {
        *slot = dyadic_signed_f32(splitmix64_step(&mut st), 4); // [-1.0, 1.0]
    }
    let total = batch_lanes * steps;
    let mut w_f32 = vec![0.0f32; total];
    let mut k_f32 = vec![0.0f32; total];
    let mut v_f32 = vec![0.0f32; total];
    let mut r_f32 = vec![0.0f32; total];
    for i in 0..total {
        w_f32[i] = dyadic_decay_f32(splitmix64_step(&mut st));
        k_f32[i] = dyadic_signed_f32(splitmix64_step(&mut st), 4);
        v_f32[i] = dyadic_signed_f32(splitmix64_step(&mut st), 4);
        r_f32[i] = dyadic_signed_f32(splitmix64_step(&mut st), 4);
    }

    let mut y_csum: u64 = 0xcbf29ce484222325;
    let mut s_csum: u64 = 0xcbf29ce484222325;
    let mut max_y_err = 0.0f64;
    let mut max_s_err = 0.0f64;

    for (b, &s0_val) in s0_f32.iter().enumerate() {
        let mut s_f32 = s0_val;
        let mut s_f64 = f64::from(s0_val);
        for t in 0..steps {
            let idx = b * steps + t;
            let pw32 = w_f32[idx] * s_f32;
            let kv32 = k_f32[idx] * v_f32[idx];
            s_f32 = pw32 + kv32;
            let y32 = r_f32[idx] * s_f32;

            s_f64 = f64::from(w_f32[idx]) * s_f64 + f64::from(k_f32[idx]) * f64::from(v_f32[idx]);
            let y64 = f64::from(r_f32[idx]) * s_f64;

            let y_bits = canonical_f32_bits(y32);
            y_csum ^= u64::from(y_bits);
            y_csum = y_csum.wrapping_mul(0x100000001b3);

            let ye = (f64::from(y32) - y64).abs();
            if !y32.is_finite() || !y64.is_finite() || !ye.is_finite() {
                max_y_err = f64::NAN;
            } else if ye > max_y_err {
                max_y_err = ye;
            }
        }
        let s_bits = canonical_f32_bits(s_f32);
        s_csum ^= u64::from(s_bits);
        s_csum = s_csum.wrapping_mul(0x100000001b3);
        let se = (f64::from(s_f32) - s_f64).abs();
        if !s_f32.is_finite() || !s_f64.is_finite() || !se.is_finite() {
            max_s_err = f64::NAN;
        } else if se > max_s_err {
            max_s_err = se;
        }
    }

    (y_csum, s_csum, max_y_err, max_s_err)
}

fn emit_wkv7_mlir() -> String {
    r#"// Noble bounded-Scan RWKV-7 WKV7 recurrence -> MLIR (`scf.for` + `arith.*f` + `memref`)
module {
  func.func @noble_mlir_wkv7_scan(
      %s0: memref<?xf32>,
      %w: memref<?xf32>,
      %k: memref<?xf32>,
      %v: memref<?xf32>,
      %r: memref<?xf32>,
      %y: memref<?xf32>,
      %s_out: memref<?xf32>,
      %B: index,
      %T: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %b = %c0 to %B step %c1 {
      %s_init = memref.load %s0[%b] : memref<?xf32>
      %base = arith.muli %b, %T : index
      %s_final = scf.for %t = %c0 to %T step %c1 iter_args(%s = %s_init) -> (f32) {
        %idx = arith.addi %base, %t : index
        %wt = memref.load %w[%idx] : memref<?xf32>
        %kt = memref.load %k[%idx] : memref<?xf32>
        %vt = memref.load %v[%idx] : memref<?xf32>
        %rt = memref.load %r[%idx] : memref<?xf32>
        %pw = arith.mulf %wt, %s : f32
        %kv = arith.mulf %kt, %vt : f32
        %s_next = arith.addf %pw, %kv : f32
        %yt = arith.mulf %rt, %s_next : f32
        memref.store %yt, %y[%idx] : memref<?xf32>
        scf.yield %s_next : f32
      }
      memref.store %s_final, %s_out[%b] : memref<?xf32>
    }
    return
  }
}
"#
    .to_string()
}

fn emit_wkv7_mlir_host_driver_c() -> String {
    r#"#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// MLIR memref<?xf32> lowers to 5-arg descriptor (alloc, aligned, offset, size0, stride0)
extern void noble_mlir_wkv7_scan(
    float* s0_a, float* s0_p, int64_t s0_o, int64_t s0_sz, int64_t s0_st,
    float* w_a, float* w_p, int64_t w_o, int64_t w_sz, int64_t w_st,
    float* k_a, float* k_p, int64_t k_o, int64_t k_sz, int64_t k_st,
    float* v_a, float* v_p, int64_t v_o, int64_t v_sz, int64_t v_st,
    float* r_a, float* r_p, int64_t r_o, int64_t r_sz, int64_t r_st,
    float* y_a, float* y_p, int64_t y_o, int64_t y_sz, int64_t y_st,
    float* so_a, float* so_p, int64_t so_o, int64_t so_sz, int64_t so_st,
    int64_t B, int64_t T);

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_signed(uint64_t u, int scale_q) {
  int q = (int)(u >> 53) - 1024;
  return (float)(q * scale_q) * (1.0f / 4096.0f);
}
static float dyadic_decay(uint64_t u) {
  int q = 2048 + (int)((u >> 53) % 1793ULL);
  return (float)q * (1.0f / 4096.0f);
}
static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static uint32_t canon_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0;
  memcpy(&b, &f, sizeof(b));
  return b;
}

int main(void) {
  unsigned long long seed_u = 0;
  long long B = 0, T = 0, iters = 1;
  if (scanf("%llu %lld %lld %lld", &seed_u, &B, &T, &iters) != 4) return 2;
  int64_t total = B * T;
  float* s0 = (float*)malloc((size_t)B * sizeof(float));
  float* w = (float*)malloc((size_t)total * sizeof(float));
  float* k = (float*)malloc((size_t)total * sizeof(float));
  float* v = (float*)malloc((size_t)total * sizeof(float));
  float* r = (float*)malloc((size_t)total * sizeof(float));
  float* y = (float*)calloc((size_t)total, sizeof(float));
  float* so = (float*)calloc((size_t)B, sizeof(float));

  uint64_t st = (uint64_t)seed_u ^ 0x517cc1b727220a95ULL;
  for (int64_t b = 0; b < B; b++) s0[b] = dyadic_signed(splitmix64(&st), 4);
  for (int64_t i = 0; i < total; i++) {
    w[i] = dyadic_decay(splitmix64(&st));
    k[i] = dyadic_signed(splitmix64(&st), 4);
    v[i] = dyadic_signed(splitmix64(&st), 4);
    r[i] = dyadic_signed(splitmix64(&st), 4);
  }

  // Warmup + timed runs
  noble_mlir_wkv7_scan(s0,s0,0,B,1, w,w,0,total,1, k,k,0,total,1, v,v,0,total,1, r,r,0,total,1, y,y,0,total,1, so,so,0,B,1, B, T);
  uint64_t t0 = now_ns();
  for (long long it = 0; it < iters; it++) {
    noble_mlir_wkv7_scan(s0,s0,0,B,1, w,w,0,total,1, k,k,0,total,1, v,v,0,total,1, r,r,0,total,1, y,y,0,total,1, so,so,0,B,1, B, T);
  }
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);

  uint64_t y_csum = 0xcbf29ce484222325ULL, s_csum = 0xcbf29ce484222325ULL;
  double max_y_err = 0.0, max_s_err = 0.0;
  int nonfinite_count = 0;
  for (int64_t b = 0; b < B; b++) {
    double s64 = (double)s0[b];
    for (int64_t t = 0; t < T; t++) {
      int64_t idx = b * T + t;
      s64 = (double)w[idx] * s64 + (double)k[idx] * (double)v[idx];
      double y64 = (double)r[idx] * s64;
      float yg = y[idx];
      y_csum ^= (uint64_t)canon_bits(yg);
      y_csum *= 0x100000001b3ULL;
      double ye = fabs((double)yg - y64);
      if (!isfinite((double)yg) || !isfinite(y64) || !isfinite(ye)) {
        nonfinite_count++;
      } else if (ye > max_y_err) {
        max_y_err = ye;
      }
    }
    float sg = so[b];
    s_csum ^= (uint64_t)canon_bits(sg);
    s_csum *= 0x100000001b3ULL;
    double se = fabs((double)sg - s64);
    if (!isfinite((double)sg) || !isfinite(s64) || !isfinite(se)) {
      nonfinite_count++;
    } else if (se > max_s_err) {
      max_s_err = se;
    }
  }
  if (nonfinite_count > 0 || !isfinite(max_y_err) || !isfinite(max_s_err)) {
    printf("{\"B\":%lld,\"T\":%lld,\"nonfinite_count\":%d,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\"}\n",
           (long long)B, (long long)T, nonfinite_count);
    return 1;
  }
  printf("{\"y_checksum_str\":\"%llu\",\"s_checksum_str\":\"%llu\",\"max_y_err\":%.17e,\"max_s_err\":%.17e,\"avg_us\":%llu}\n",
         (unsigned long long)y_csum, (unsigned long long)s_csum, max_y_err, max_s_err, (unsigned long long)avg_us);
  return 0;
}
"#
    .to_string()
}

fn emit_wkv7_nvptx_ir() -> String {
    r#"; Noble bounded-Scan RWKV-7 WKV7 recurrence -> NVPTX64 register-resident GPU kernel
target datalayout = "e-i64:64-i128:128-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()

define ptx_kernel void @noble_ptx_wkv7_scan(
    ptr %s0, ptr %w, ptr %k, ptr %v, ptr %r, ptr %y, ptr %s_out, i64 %B, i64 %T) {
entry:
  %bx = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %bd = call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
  %tx = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %bx64 = zext i32 %bx to i64
  %bd64 = zext i32 %bd to i64
  %tx64 = zext i32 %tx to i64
  %mulb = mul i64 %bx64, %bd64
  %b = add i64 %mulb, %tx64
  %in_b = icmp ult i64 %b, %B
  br i1 %in_b, label %lane_init, label %exit

lane_init:
  %p_s0 = getelementptr inbounds float, ptr %s0, i64 %b
  %s_init = load float, ptr %p_s0, align 4
  %base = mul i64 %b, %T
  %has_steps = icmp sgt i64 %T, 0
  br i1 %has_steps, label %loop, label %store_s

loop:
  %t = phi i64 [ 0, %lane_init ], [ %t_next, %loop ]
  %s = phi float [ %s_init, %lane_init ], [ %s_next, %loop ]
  %idx = add i64 %base, %t
  %p_w = getelementptr inbounds float, ptr %w, i64 %idx
  %p_k = getelementptr inbounds float, ptr %k, i64 %idx
  %p_v = getelementptr inbounds float, ptr %v, i64 %idx
  %p_r = getelementptr inbounds float, ptr %r, i64 %idx
  %wt = load float, ptr %p_w, align 4
  %kt = load float, ptr %p_k, align 4
  %vt = load float, ptr %p_v, align 4
  %rt = load float, ptr %p_r, align 4
  %pw = fmul float %wt, %s
  %kv = fmul float %kt, %vt
  %s_next = fadd float %pw, %kv
  %yt = fmul float %rt, %s_next
  %p_y = getelementptr inbounds float, ptr %y, i64 %idx
  store float %yt, ptr %p_y, align 4
  %t_next = add nuw nsw i64 %t, 1
  %done = icmp eq i64 %t_next, %T
  br i1 %done, label %store_s, label %loop

store_s:
  %s_final = phi float [ %s_init, %lane_init ], [ %s_next, %loop ]
  %p_so = getelementptr inbounds float, ptr %s_out, i64 %b
  store float %s_final, ptr %p_so, align 4
  br label %exit

exit:
  ret void
}
"#
    .to_string()
}

fn emit_wkv7_amdgpu_ir() -> String {
    r#"; Noble bounded-Scan RWKV-7 WKV7 recurrence -> AMDGPU CDNA2 register-resident GPU kernel
target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workgroup.id.x()
declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @noble_amdgpu_wkv7_scan(
    ptr addrspace(1) %s0, ptr addrspace(1) %w, ptr addrspace(1) %k, ptr addrspace(1) %v,
    ptr addrspace(1) %r, ptr addrspace(1) %y, ptr addrspace(1) %s_out, i64 %B, i64 %T) {
entry:
  %wg = call i32 @llvm.amdgcn.workgroup.id.x()
  %wi = call i32 @llvm.amdgcn.workitem.id.x()
  %wg64 = zext i32 %wg to i64
  %wi64 = zext i32 %wi to i64
  %mulb = mul i64 %wg64, 128
  %b = add i64 %mulb, %wi64
  %in_b = icmp ult i64 %b, %B
  br i1 %in_b, label %lane_init, label %exit

lane_init:
  %p_s0 = getelementptr inbounds float, ptr addrspace(1) %s0, i64 %b
  %s_init = load float, ptr addrspace(1) %p_s0, align 4
  %base = mul i64 %b, %T
  %has_steps = icmp sgt i64 %T, 0
  br i1 %has_steps, label %loop, label %store_s

loop:
  %t = phi i64 [ 0, %lane_init ], [ %t_next, %loop ]
  %s = phi float [ %s_init, %lane_init ], [ %s_next, %loop ]
  %idx = add i64 %base, %t
  %p_w = getelementptr inbounds float, ptr addrspace(1) %w, i64 %idx
  %p_k = getelementptr inbounds float, ptr addrspace(1) %k, i64 %idx
  %p_v = getelementptr inbounds float, ptr addrspace(1) %v, i64 %idx
  %p_r = getelementptr inbounds float, ptr addrspace(1) %r, i64 %idx
  %wt = load float, ptr addrspace(1) %p_w, align 4
  %kt = load float, ptr addrspace(1) %p_k, align 4
  %vt = load float, ptr addrspace(1) %p_v, align 4
  %rt = load float, ptr addrspace(1) %p_r, align 4
  %pw = fmul float %wt, %s
  %kv = fmul float %kt, %vt
  %s_next = fadd float %pw, %kv
  %yt = fmul float %rt, %s_next
  %p_y = getelementptr inbounds float, ptr addrspace(1) %y, i64 %idx
  store float %yt, ptr addrspace(1) %p_y, align 4
  %t_next = add nuw nsw i64 %t, 1
  %done = icmp eq i64 %t_next, %T
  br i1 %done, label %store_s, label %loop

store_s:
  %s_final = phi float [ %s_init, %lane_init ], [ %s_next, %loop ]
  %p_so = getelementptr inbounds float, ptr addrspace(1) %s_out, i64 %b
  store float %s_final, ptr addrspace(1) %p_so, align 4
  br label %exit

exit:
  ret void
}
"#
    .to_string()
}

fn emit_wkv7_cuda_runner_c() -> String {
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

#define CHECK(expr) do { CUresult _r = (expr); if (_r != 0) { fprintf(stderr, "CUDA error %d at %s\n", _r, #expr); return 1; } } while(0)

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_signed(uint64_t u, int scale_q) {
  int q = (int)(u >> 53) - 1024;
  return (float)(q * scale_q) * (1.0f / 4096.0f);
}
static float dyadic_decay(uint64_t u) {
  int q = 2048 + (int)((u >> 53) % 1793ULL);
  return (float)q * (1.0f / 4096.0f);
}
static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static uint32_t canon_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0;
  memcpy(&b, &f, sizeof(b));
  return b;
}

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  FILE* f = fopen(argv[1], "rb");
  if (!f) { perror("fopen ptx"); return 2; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  char* ptx = (char*)malloc((size_t)sz + 1);
  if (!ptx || fread(ptx, 1, (size_t)sz, f) != (size_t)sz) return 2;
  ptx[sz] = '\0';
  fclose(f);

  unsigned long long seed_u = 0;
  long long B_ll = 0, T_ll = 0, iters = 1;
  if (scanf("%llu %lld %lld %lld", &seed_u, &B_ll, &T_ll, &iters) != 4) return 3;
  int64_t B = (int64_t)B_ll, T = (int64_t)T_ll, total = B * T;
  size_t b_bytes = (size_t)B * sizeof(float);
  size_t t_bytes = (size_t)total * sizeof(float);

  float* s0 = (float*)malloc(b_bytes);
  float* w = (float*)malloc(t_bytes);
  float* k = (float*)malloc(t_bytes);
  float* v = (float*)malloc(t_bytes);
  float* r = (float*)malloc(t_bytes);
  float* y = (float*)calloc((size_t)total, sizeof(float));
  float* so = (float*)calloc((size_t)B, sizeof(float));

  uint64_t st = (uint64_t)seed_u ^ 0x517cc1b727220a95ULL;
  for (int64_t b = 0; b < B; b++) s0[b] = dyadic_signed(splitmix64(&st), 4);
  for (int64_t i = 0; i < total; i++) {
    w[i] = dyadic_decay(splitmix64(&st));
    k[i] = dyadic_signed(splitmix64(&st), 4);
    v[i] = dyadic_signed(splitmix64(&st), 4);
    r[i] = dyadic_signed(splitmix64(&st), 4);
  }

  const char* lib_path = getenv("NOBLE_LIBCUDA_PATH");
  if (!lib_path) lib_path = "/run/opengl-driver/lib/libcuda.so";
  void* lib = dlopen(lib_path, RTLD_NOW);
  if (!lib) lib = dlopen("libcuda.so.1", RTLD_NOW);
  if (!lib) { fprintf(stderr, "dlopen libcuda failed: %s\n", dlerror()); return 5; }

  CUresult (*cuInit)(unsigned int) = dlsym(lib, "cuInit");
  CUresult (*cuDeviceGet)(CUdevice*, int) = dlsym(lib, "cuDeviceGet");
  CUresult (*cuDeviceGetName)(char*, int, CUdevice) = dlsym(lib, "cuDeviceGetName");
  CUresult (*cuCtxCreate)(CUcontext*, unsigned int, CUdevice) = dlsym(lib, "cuCtxCreate_v2");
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
  CUfunction fn = NULL; CHECK(cuModuleGetFunction(&fn, mod, "noble_ptx_wkv7_scan"));

  CUdeviceptr d_s0, d_w, d_k, d_v, d_r, d_y, d_so;
  CHECK(cuMemAlloc(&d_s0, b_bytes)); CHECK(cuMemcpyHtoD(d_s0, s0, b_bytes));
  CHECK(cuMemAlloc(&d_w, t_bytes));  CHECK(cuMemcpyHtoD(d_w, w, t_bytes));
  CHECK(cuMemAlloc(&d_k, t_bytes));  CHECK(cuMemcpyHtoD(d_k, k, t_bytes));
  CHECK(cuMemAlloc(&d_v, t_bytes));  CHECK(cuMemcpyHtoD(d_v, v, t_bytes));
  CHECK(cuMemAlloc(&d_r, t_bytes));  CHECK(cuMemcpyHtoD(d_r, r, t_bytes));
  CHECK(cuMemAlloc(&d_y, t_bytes));
  CHECK(cuMemAlloc(&d_so, b_bytes));

  void* args[9] = { &d_s0, &d_w, &d_k, &d_v, &d_r, &d_y, &d_so, &B, &T };
  unsigned block = 128;
  unsigned grid = (unsigned)((B + (int64_t)block - 1) / (int64_t)block);

  // Warmup launch (compiles PTX JIT)
  CHECK(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, NULL, args, NULL));
  CHECK(cuCtxSynchronize());

  uint64_t t0 = now_ns();
  for (long long it = 0; it < iters; it++) {
    CHECK(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, NULL, args, NULL));
  }
  CHECK(cuCtxSynchronize());
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);

  CHECK(cuMemcpyDtoH(y, d_y, t_bytes));
  CHECK(cuMemcpyDtoH(so, d_so, b_bytes));

  uint64_t y_csum = 0xcbf29ce484222325ULL, s_csum = 0xcbf29ce484222325ULL;
  double max_y_err = 0.0, max_s_err = 0.0;
  int nonfinite_count = 0;
  for (int64_t b = 0; b < B; b++) {
    double s64 = (double)s0[b];
    for (int64_t t = 0; t < T; t++) {
      int64_t idx = b * T + t;
      s64 = (double)w[idx] * s64 + (double)k[idx] * (double)v[idx];
      double y64 = (double)r[idx] * s64;
      float yg = y[idx];
      y_csum ^= (uint64_t)canon_bits(yg);
      y_csum *= 0x100000001b3ULL;
      double ye = fabs((double)yg - y64);
      if (!isfinite((double)yg) || !isfinite(y64) || !isfinite(ye)) {
        nonfinite_count++;
      } else if (ye > max_y_err) {
        max_y_err = ye;
      }
    }
    float sg = so[b];
    s_csum ^= (uint64_t)canon_bits(sg);
    s_csum *= 0x100000001b3ULL;
    double se = fabs((double)sg - s64);
    if (!isfinite((double)sg) || !isfinite(s64) || !isfinite(se)) {
      nonfinite_count++;
    } else if (se > max_s_err) {
      max_s_err = se;
    }
  }
  if (nonfinite_count > 0 || !isfinite(max_y_err) || !isfinite(max_s_err)) {
    printf("{\"gpu\":\"%s\",\"B\":%lld,\"T\":%lld,\"nonfinite_count\":%d,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\"}\n",
           gpu_name, (long long)B, (long long)T, nonfinite_count);
    return 1;
  }
  printf("{\"gpu\":\"%s\",\"B\":%lld,\"T\":%lld,\"y_checksum_str\":\"%llu\",\"s_checksum_str\":\"%llu\",\"max_y_err\":%.17e,\"max_s_err\":%.17e,\"avg_us\":%llu}\n",
         gpu_name, (long long)B, (long long)T, (unsigned long long)y_csum, (unsigned long long)s_csum, max_y_err, max_s_err, (unsigned long long)avg_us);
  return 0;
}
"#
    .to_string()
}

fn emit_wkv7_mlx_metal_source() -> String {
    r#"// Noble bounded-Scan RWKV-7 WKV7 recurrence -> Apple Metal Shading Language (mx.fast.metal_kernel)
uint b = thread_position_in_grid.x;
uint B = (uint)s0_shape[0];
uint T = (uint)w_shape[1];
if (b >= B) return;
float s = s0[b];
uint base = b * T;
for (uint t = 0; t < T; ++t) {
    uint idx = base + t;
    float pw = w[idx] * s;
    float kv = k[idx] * v[idx];
    s = pw + kv;
    y[idx] = r[idx] * s;
}
s_out[b] = s;
"#
    .to_string()
}

fn emit_wkv7_mlx_cpp_driver() -> String {
    r#"// Noble bounded-Scan RWKV-7 WKV7 recurrence -> Native Apple MLX C++20 (`libmlx.dylib`)
#include "mlx/mlx.h"
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <sstream>
#include <vector>

namespace mx = mlx::core;

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_signed(uint64_t u, int scale_q) {
  int q = static_cast<int>(u >> 53) - 1024;
  return static_cast<float>(q * scale_q) * (1.0f / 4096.0f);
}
static float dyadic_decay(uint64_t u) {
  int q = 2048 + static_cast<int>((u >> 53) % 1793ULL);
  return static_cast<float>(q) * (1.0f / 4096.0f);
}
static uint32_t canon_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0;
  std::memcpy(&b, &f, sizeof(b));
  return b;
}

int main() {
  unsigned long long seed_u = 0;
  long long B_ll = 0, T_ll = 0, iters = 1;
  if (std::scanf("%llu %lld %lld %lld", &seed_u, &B_ll, &T_ll, &iters) != 4) return 2;
  int B = static_cast<int>(B_ll), T = static_cast<int>(T_ll);
  int64_t total = static_cast<int64_t>(B) * static_cast<int64_t>(T);

  std::vector<float> s0_v(B), w_v(total), k_v(total), v_v(total), r_v(total);
  uint64_t st = static_cast<uint64_t>(seed_u) ^ 0x517cc1b727220a95ULL;
  for (int b = 0; b < B; ++b) s0_v[b] = dyadic_signed(splitmix64(&st), 4);
  for (int64_t i = 0; i < total; ++i) {
    w_v[i] = dyadic_decay(splitmix64(&st));
    k_v[i] = dyadic_signed(splitmix64(&st), 4);
    v_v[i] = dyadic_signed(splitmix64(&st), 4);
    r_v[i] = dyadic_signed(splitmix64(&st), 4);
  }

  // Transpose to [T, B] for step-vectorized MLX C++ scan over B=2048 lanes simultaneously
  std::vector<float> w_tb(total), k_tb(total), v_tb(total), r_tb(total);
  for (int b = 0; b < B; ++b) {
    for (int t = 0; t < T; ++t) {
      int64_t src = static_cast<int64_t>(b) * T + t;
      int64_t dst = static_cast<int64_t>(t) * B + b;
      w_tb[dst] = w_v[src];
      k_tb[dst] = k_v[src];
      v_tb[dst] = v_v[src];
      r_tb[dst] = r_v[src];
    }
  }

  mx::array s0_a(s0_v.data(), mx::Shape{B}, mx::float32);
  mx::array w_a(w_tb.data(), mx::Shape{T, B}, mx::float32);
  mx::array k_a(k_tb.data(), mx::Shape{T, B}, mx::float32);
  mx::array v_a(v_tb.data(), mx::Shape{T, B}, mx::float32);
  mx::array r_a(r_tb.data(), mx::Shape{T, B}, mx::float32);

  auto run_scan = [&]() -> std::pair<mx::array, mx::array> {
    mx::array s = s0_a;
    std::vector<mx::array> ys;
    ys.reserve(T);
    for (int t = 0; t < T; ++t) {
      mx::array wt = mx::slice(w_a, {t, 0}, {t + 1, B});
      mx::array kt = mx::slice(k_a, {t, 0}, {t + 1, B});
      mx::array vt = mx::slice(v_a, {t, 0}, {t + 1, B});
      mx::array rt = mx::slice(r_a, {t, 0}, {t + 1, B});
      wt = mx::squeeze(wt, 0);
      kt = mx::squeeze(kt, 0);
      vt = mx::squeeze(vt, 0);
      rt = mx::squeeze(rt, 0);
      s = mx::add(mx::multiply(wt, s), mx::multiply(kt, vt));
      ys.push_back(mx::multiply(rt, s));
    }
    mx::array y_tb = mx::stack(ys, 0);
    return {mx::transpose(y_tb, {1, 0}), s};
  };

  // Warmup
  auto [yw, sw] = run_scan();
  mx::eval({yw, sw});

  auto t0 = std::chrono::steady_clock::now();
  mx::array y_out = yw, s_out = sw;
  for (long long it = 0; it < iters; ++it) {
    auto p = run_scan();
    y_out = p.first;
    s_out = p.second;
    mx::eval({y_out, s_out});
  }
  auto avg_us = std::chrono::duration_cast<std::chrono::microseconds>(
                    std::chrono::steady_clock::now() - t0)
                    .count() /
                iters;

  y_out = mx::contiguous(y_out);
  s_out = mx::contiguous(s_out);
  mx::eval({y_out, s_out});
  const float* yp = y_out.data<float>();
  const float* sp = s_out.data<float>();

  uint64_t y_csum = 0xcbf29ce484222325ULL, s_csum = 0xcbf29ce484222325ULL;
  double max_y_err = 0.0, max_s_err = 0.0;
  int nonfinite_count = 0;
  for (int b = 0; b < B; ++b) {
    double s64 = static_cast<double>(s0_v[b]);
    for (int t = 0; t < T; ++t) {
      int64_t idx = static_cast<int64_t>(b) * T + t;
      s64 = static_cast<double>(w_v[idx]) * s64 + static_cast<double>(k_v[idx]) * static_cast<double>(v_v[idx]);
      double y64 = static_cast<double>(r_v[idx]) * s64;
      float yg = yp[idx];
      y_csum ^= static_cast<uint64_t>(canon_bits(yg));
      y_csum *= 0x100000001b3ULL;
      double ye = std::fabs(static_cast<double>(yg) - y64);
      if (!std::isfinite(static_cast<double>(yg)) || !std::isfinite(y64) || !std::isfinite(ye)) {
        nonfinite_count++;
      } else if (ye > max_y_err) {
        max_y_err = ye;
      }
    }
    float sg = sp[b];
    s_csum ^= static_cast<uint64_t>(canon_bits(sg));
    s_csum *= 0x100000001b3ULL;
    double se = std::fabs(static_cast<double>(sg) - s64);
    if (!std::isfinite(static_cast<double>(sg)) || !std::isfinite(s64) || !std::isfinite(se)) {
      nonfinite_count++;
    } else if (se > max_s_err) {
      max_s_err = se;
    }
  }

  std::ostringstream dev_ss;
  dev_ss << mx::default_device();
  if (nonfinite_count > 0 || !std::isfinite(max_y_err) || !std::isfinite(max_s_err)) {
    std::printf("{\"device\":\"%s\",\"B\":%d,\"T\":%d,\"nonfinite_count\":%d,\"status\":\"failed\",\"error\":\"E_NONFINITE_OUTPUT\"}\n",
                dev_ss.str().c_str(), B, T, nonfinite_count);
    return 1;
  }
  std::printf("{\"device\":\"%s\",\"B\":%d,\"T\":%d,\"y_checksum_str\":\"%llu\",\"s_checksum_str\":\"%llu\",\"max_y_err\":%.17e,\"max_s_err\":%.17e,\"avg_us\":%lld}\n",
              dev_ss.str().c_str(), B, T,
              static_cast<unsigned long long>(y_csum),
              static_cast<unsigned long long>(s_csum),
              max_y_err, max_s_err, static_cast<long long>(avg_us));
  return 0;
}
"#
    .to_string()
}

pub fn emit_wkv7_scan_bundle(
    batch_lanes: usize,
    steps: usize,
    seed: u64,
    input_relation: Option<InputRelation>,
    bounds: &Wkv7ScanBounds,
) -> Result<Wkv7ScanArtifacts, String> {
    if batch_lanes == 0 {
        return Err("batch_lanes must be >= 1".to_string());
    }
    let error_cert = certify_wkv7_scan_error_bound(steps, input_relation, bounds)?;
    let (y_csum, s_csum, max_y_err, max_s_err) = eval_wkv7_reference(batch_lanes, steps, seed);
    if !max_y_err.is_finite() || !max_s_err.is_finite() {
        return Err(format!(
            "E_NONFINITE_OUTPUT: WKV7 reference produced non-finite error ({max_y_err}, {max_s_err})"
        ));
    }
    if max_y_err > error_cert.max_output_abs_err || max_s_err > error_cert.max_state_abs_err {
        return Err(format!(
            "WKV7 reference error ({max_y_err}, {max_s_err}) exceeded NGRAPH-ERR-01 bound ({}, {})",
            error_cert.max_output_abs_err, error_cert.max_state_abs_err
        ));
    }
    let _ = (X86_64_TRIPLE, X86_64_DATALAYOUT);
    Ok(Wkv7ScanArtifacts {
        schema: "noble-wkv7-scan-bundle/v1".to_string(),
        batch_lanes,
        steps,
        seed,
        error_cert,
        ref_y_checksum_str: y_csum.to_string(),
        ref_s_checksum_str: s_csum.to_string(),
        ref_max_y_err_vs_f64: max_y_err,
        ref_max_s_err_vs_f64: max_s_err,
        mlir_source: emit_wkv7_mlir(),
        mlir_host_driver_c: emit_wkv7_mlir_host_driver_c(),
        nvptx_kernel_ir: emit_wkv7_nvptx_ir(),
        nvptx_entry_name: "noble_ptx_wkv7_scan".to_string(),
        cuda_driver_runner_c: emit_wkv7_cuda_runner_c(),
        amdgpu_kernel_ir: emit_wkv7_amdgpu_ir(),
        amdgpu_entry_name: "noble_amdgpu_wkv7_scan".to_string(),
        mlx_metal_kernel_source: emit_wkv7_mlx_metal_source(),
        mlx_cpp_driver_source: emit_wkv7_mlx_cpp_driver(),
    })
}
