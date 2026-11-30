use serde::{Deserialize, Serialize};

use crate::equiv::InputRelation;
use crate::ir::blake3_domain;

pub const GEMM_TILE: usize = 16;

/// Analytical `NGRAPH-ERR-01` IEEE-754 binary32 rounding-error certificate for 2D Matrix Multiplication
/// `C[M, N] = A[M, K] * B[K, N]` computed via K-step dot product in binary32 without FMA contraction.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct GemmErrorCert {
    pub schema: String,
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub tile: usize,
    pub input_relation: InputRelation,
    pub max_abs_a: f64,
    pub max_abs_b: f64,
    pub max_output_magnitude: f64,
    pub max_abs_rounding_error: f64,
    pub certificate_blake3: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct TiledGemmArtifacts {
    pub schema: String,
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub tile: usize,
    pub seed: u64,
    pub error_cert: GemmErrorCert,
    pub mlir_source: String,
    pub mlir_host_driver_c: String,
    pub nvptx_kernel_ir: String,
    pub nvptx_entry_name: String,
    pub cuda_driver_runner_c: String,
    pub amdgpu_kernel_ir: String,
    pub amdgpu_entry_name: String,
    pub mlx_metal_kernel_source: String,
}

/// Certifies `NGRAPH-ERR-01` rounding-error upper bound for `C[M,N] = A[M,K] * B[K,N]`.
/// Refuses omitted `input_relation`, non-positive dimensions, negative/non-finite bounds, or overflow.
pub fn certify_gemm_error_bound(
    m: usize,
    k: usize,
    n: usize,
    input_relation: Option<InputRelation>,
    max_abs_a: f64,
    max_abs_b: f64,
) -> Result<GemmErrorCert, String> {
    if m == 0 || k == 0 || n == 0 {
        return Err("GEMM NGRAPH-ERR-01 refusal: M, K, N must be >= 1".to_string());
    }
    let rel = input_relation.ok_or_else(|| {
        "GEMM NGRAPH-ERR-01 refusal: input_relation omitted (initial representation error MUST be stated explicitly)"
            .to_string()
    })?;
    let init_err = match rel {
        InputRelation::ExactDyadic => 0.0f64,
        InputRelation::BoundedInputError {
            max_input_abs_error,
        } => {
            if !(max_input_abs_error >= 0.0 && max_input_abs_error.is_finite()) {
                return Err("GEMM NGRAPH-ERR-01 refusal: invalid max_input_abs_error".to_string());
            }
            max_input_abs_error
        }
    };
    if !(max_abs_a >= 0.0 && max_abs_a.is_finite() && max_abs_b >= 0.0 && max_abs_b.is_finite()) {
        return Err("GEMM NGRAPH-ERR-01 refusal: invalid matrix magnitude bounds".to_string());
    }

    const U_F32: f64 = 5.960464477539063e-8; // 2^-24
    const ETA_F32: f64 = 7.006492321624085e-46; // 2^-150
    const MAX_FINITE_F32: f64 = 3.4028234e38;

    // Product bound for a single term p_t = a * b
    let prod_exact = max_abs_a * max_abs_b;
    let prod_prop = max_abs_a * init_err + max_abs_b * init_err + init_err * init_err;
    let prod_round = U_F32 * (prod_exact + prod_prop) + ETA_F32;
    let prod_mag = prod_exact + prod_prop + prod_round;
    let prod_err = prod_prop + prod_round;

    let mut acc_mag = 0.0f64;
    let mut acc_err = 0.0f64;
    for step in 0..k {
        let exact_sum = acc_mag + prod_mag;
        let prop_sum = acc_err + prod_err;
        let round_sum = U_F32 * (exact_sum + prop_sum) + ETA_F32;
        acc_mag = exact_sum + prop_sum + round_sum;
        acc_err = prop_sum + round_sum;
        if !acc_mag.is_finite() || acc_mag > MAX_FINITE_F32 {
            return Err(format!(
                "GEMM NGRAPH-ERR-01 refusal: potential f32 overflow at K-step {step} (mag={acc_mag})"
            ));
        }
    }

    let payload = format!(
        "gemm-err01|{m}x{k}x{n}|tile={GEMM_TILE}|{rel:?}|{max_abs_a:.17e}|{max_abs_b:.17e}|{acc_mag:.17e}|{acc_err:.17e}"
    );
    Ok(GemmErrorCert {
        schema: "noble-gemm-err01-cert/v1".to_string(),
        m,
        k,
        n,
        tile: GEMM_TILE,
        input_relation: rel,
        max_abs_a,
        max_abs_b,
        max_output_magnitude: acc_mag,
        max_abs_rounding_error: acc_err,
        certificate_blake3: blake3_domain("noble-gemm-err01/v1", payload.as_bytes()),
    })
}

fn emit_gemm_mlir() -> String {
    r#"// Noble 2D Tiled GEMM (`C[M,N] = A[M,K] * B[K,N]`) -> MLIR (`scf.for` + `arith.*f` + `memref`)
module {
  func.func @noble_mlir_gemm_tiled(
      %A: memref<?xf32>,
      %B: memref<?xf32>,
      %C: memref<?xf32>,
      %M: index,
      %K: index,
      %N: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %M step %c1 {
      %row_a = arith.muli %i, %K : index
      %row_c = arith.muli %i, %N : index
      scf.for %j = %c0 to %N step %c1 {
        %acc_final = scf.for %kt = %c0 to %K step %c16 iter_args(%acc_outer = %z) -> (f32) {
          %k_end_raw = arith.addi %kt, %c16 : index
          %in_k = arith.cmpi slt, %k_end_raw, %K : index
          %k_end = arith.select %in_k, %k_end_raw, %K : index
          %acc_tile = scf.for %kk = %kt to %k_end step %c1 iter_args(%acc = %acc_outer) -> (f32) {
            %ia = arith.addi %row_a, %kk : index
            %rk = arith.muli %kk, %N : index
            %ib = arith.addi %rk, %j : index
            %av = memref.load %A[%ia] : memref<?xf32>
            %bv = memref.load %B[%ib] : memref<?xf32>
            %prod = arith.mulf %av, %bv : f32
            %next = arith.addf %acc, %prod : f32
            scf.yield %next : f32
          }
          scf.yield %acc_tile : f32
        }
        %ic = arith.addi %row_c, %j : index
        memref.store %acc_final, %C[%ic] : memref<?xf32>
      }
    }
    return
  }
}
"#
    .to_string()
}

fn emit_gemm_mlir_host_driver_c() -> String {
    r#"#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void noble_mlir_gemm_tiled(
    float* a_a, float* a_p, int64_t a_o, int64_t a_sz, int64_t a_st,
    float* b_a, float* b_p, int64_t b_o, int64_t b_sz, int64_t b_st,
    float* c_a, float* c_p, int64_t c_o, int64_t c_sz, int64_t c_st,
    int64_t M, int64_t K, int64_t N);

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_mat(uint64_t u) {
  int q = (int)(u >> 53) - 1024;
  return (float)q * (1.0f / 1024.0f); // exact dyadic in [-1.0, 1.0)
}
static uint32_t canon_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0; memcpy(&b, &f, 4); return b;
}
static uint64_t now_ns(void) {
  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
  unsigned long long seed_u = 0;
  long long M = 0, K = 0, N = 0, iters = 1;
  if (scanf("%llu %lld %lld %lld %lld", &seed_u, &M, &K, &N, &iters) != 5) return 2;
  float* A = (float*)malloc((size_t)(M * K) * sizeof(float));
  float* B = (float*)malloc((size_t)(K * N) * sizeof(float));
  float* C = (float*)calloc((size_t)(M * N), sizeof(float));
  uint64_t st = (uint64_t)seed_u ^ 0x6a09e667f3bcc908ULL;
  for (int64_t i = 0; i < M * K; i++) A[i] = dyadic_mat(splitmix64(&st));
  for (int64_t i = 0; i < K * N; i++) B[i] = dyadic_mat(splitmix64(&st));

  noble_mlir_gemm_tiled(A,A,0,M*K,1, B,B,0,K*N,1, C,C,0,M*N,1, M, K, N);
  uint64_t t0 = now_ns();
  for (long long it = 0; it < iters; it++) {
    noble_mlir_gemm_tiled(A,A,0,M*K,1, B,B,0,K*N,1, C,C,0,M*N,1, M, K, N);
  }
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);

  uint64_t csum = 0xcbf29ce484222325ULL;
  double max_err = 0.0;
  for (int64_t i = 0; i < M; i++) {
    for (int64_t j = 0; j < N; j++) {
      double acc64 = 0.0;
      for (int64_t kk = 0; kk < K; kk++) acc64 += (double)A[i * K + kk] * (double)B[kk * N + j];
      float cv = C[i * N + j];
      csum ^= (uint64_t)canon_bits(cv);
      csum *= 0x100000001b3ULL;
      double e = fabs((double)cv - acc64);
      if (e > max_err) max_err = e;
    }
  }
  printf("{\"checksum_str\":\"%llu\",\"max_err\":%.17e,\"avg_us\":%llu}\n",
         (unsigned long long)csum, max_err, (unsigned long long)avg_us);
  return 0;
}
"#
    .to_string()
}

/// Real 2D 16x16 Shared-Memory (`addrspace(3)`) Tiled GEMM NVPTX64 Kernel with `llvm.nvvm.barrier0()`.
fn emit_gemm_nvptx_ir() -> String {
    r#"; Noble 2D Shared-Memory Tiled GEMM (16x16 tile, addrspace(3) + barrier0) -> NVPTX64
target datalayout = "e-i64:64-i128:128-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@tile_a = internal addrspace(3) global [256 x float] undef, align 4
@tile_b = internal addrspace(3) global [256 x float] undef, align 4

declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.y()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.y()
declare void @llvm.nvvm.barrier0()

define ptx_kernel void @noble_ptx_gemm_tiled16(
    ptr %A, ptr %B, ptr %C, i64 %M, i64 %K, i64 %N) {
entry:
  %bx32 = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %by32 = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.y()
  %tx32 = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %ty32 = call i32 @llvm.nvvm.read.ptx.sreg.tid.y()
  %bx = zext i32 %bx32 to i64
  %by = zext i32 %by32 to i64
  %tx = zext i32 %tx32 to i64
  %ty = zext i32 %ty32 to i64

  %bx16 = shl i64 %bx, 4
  %col = add i64 %bx16, %tx
  %by16 = shl i64 %by, 4
  %row = add i64 %by16, %ty
  %ty16 = shl i64 %ty, 4
  %smem_idx = add i64 %ty16, %tx

  %k_plus = add i64 %K, 15
  %num_tiles = lshr i64 %k_plus, 4
  %has_tiles = icmp ugt i64 %num_tiles, 0
  br i1 %has_tiles, label %tile_loop, label %store_check

tile_loop:
  %t = phi i64 [ 0, %entry ], [ %t_next, %tile_end ]
  %acc = phi float [ 0.0, %entry ], [ %acc_inner, %tile_end ]

  %t16 = shl i64 %t, 4
  %a_col = add i64 %t16, %tx
  %a_in_r = icmp ult i64 %row, %M
  %a_in_c = icmp ult i64 %a_col, %K
  %a_ok = and i1 %a_in_r, %a_in_c
  br i1 %a_ok, label %load_a, label %zero_a

load_a:
  %row_k = mul i64 %row, %K
  %a_idx = add i64 %row_k, %a_col
  %p_a = getelementptr inbounds float, ptr %A, i64 %a_idx
  %a_val_ld = load float, ptr %p_a, align 4
  br label %store_a

zero_a:
  br label %store_a

store_a:
  %a_val = phi float [ %a_val_ld, %load_a ], [ 0.0, %zero_a ]
  %p_sa = getelementptr inbounds [256 x float], ptr addrspace(3) @tile_a, i64 0, i64 %smem_idx
  store float %a_val, ptr addrspace(3) %p_sa, align 4

  %b_row = add i64 %t16, %ty
  %b_in_r = icmp ult i64 %b_row, %K
  %b_in_c = icmp ult i64 %col, %N
  %b_ok = and i1 %b_in_r, %b_in_c
  br i1 %b_ok, label %load_b, label %zero_b

load_b:
  %br_n = mul i64 %b_row, %N
  %b_idx = add i64 %br_n, %col
  %p_b = getelementptr inbounds float, ptr %B, i64 %b_idx
  %b_val_ld = load float, ptr %p_b, align 4
  br label %store_b

zero_b:
  br label %store_b

store_b:
  %b_val = phi float [ %b_val_ld, %load_b ], [ 0.0, %zero_b ]
  %p_sb = getelementptr inbounds [256 x float], ptr addrspace(3) @tile_b, i64 0, i64 %smem_idx
  store float %b_val, ptr addrspace(3) %p_sb, align 4
  call void @llvm.nvvm.barrier0()
  br label %inner_loop

inner_loop:
  %kk = phi i64 [ 0, %store_b ], [ %kk_next, %inner_loop ]
  %acc_cur = phi float [ %acc, %store_b ], [ %acc_next, %inner_loop ]
  %sa_i = add i64 %ty16, %kk
  %kk16 = shl i64 %kk, 4
  %sb_i = add i64 %kk16, %tx
  %psa = getelementptr inbounds [256 x float], ptr addrspace(3) @tile_a, i64 0, i64 %sa_i
  %psb = getelementptr inbounds [256 x float], ptr addrspace(3) @tile_b, i64 0, i64 %sb_i
  %av = load float, ptr addrspace(3) %psa, align 4
  %bv = load float, ptr addrspace(3) %psb, align 4
  %prod = fmul float %av, %bv
  %acc_next = fadd float %acc_cur, %prod
  %kk_next = add nuw nsw i64 %kk, 1
  %inner_done = icmp eq i64 %kk_next, 16
  br i1 %inner_done, label %tile_end, label %inner_loop

tile_end:
  %acc_inner = phi float [ %acc_next, %inner_loop ]
  call void @llvm.nvvm.barrier0()
  %t_next = add nuw nsw i64 %t, 1
  %tiles_done = icmp eq i64 %t_next, %num_tiles
  br i1 %tiles_done, label %store_check, label %tile_loop

store_check:
  %acc_final = phi float [ 0.0, %entry ], [ %acc_inner, %tile_end ]
  %c_in_r = icmp ult i64 %row, %M
  %c_in_c = icmp ult i64 %col, %N
  %c_ok = and i1 %c_in_r, %c_in_c
  br i1 %c_ok, label %do_store, label %exit

do_store:
  %row_n = mul i64 %row, %N
  %c_idx = add i64 %row_n, %col
  %p_c = getelementptr inbounds float, ptr %C, i64 %c_idx
  store float %acc_final, ptr %p_c, align 4
  br label %exit

exit:
  ret void
}
"#
    .to_string()
}

/// Real 2D 16x16 LDS Shared-Memory (`addrspace(3)`) Tiled GEMM AMDGPU CDNA2 (`gfx90a`) Kernel.
fn emit_gemm_amdgpu_ir() -> String {
    r#"; Noble 2D LDS Shared-Memory Tiled GEMM (16x16 tile, addrspace(3) + s_barrier) -> AMDGPU CDNA2
target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

@lds_a = internal addrspace(3) global [256 x float] undef, align 4
@lds_b = internal addrspace(3) global [256 x float] undef, align 4

declare i32 @llvm.amdgcn.workgroup.id.x()
declare i32 @llvm.amdgcn.workgroup.id.y()
declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.amdgcn.workitem.id.y()
declare void @llvm.amdgcn.s.barrier()

define amdgpu_kernel void @noble_amdgpu_gemm_tiled16(
    ptr addrspace(1) %A, ptr addrspace(1) %B, ptr addrspace(1) %C, i64 %M, i64 %K, i64 %N) {
entry:
  %bx32 = call i32 @llvm.amdgcn.workgroup.id.x()
  %by32 = call i32 @llvm.amdgcn.workgroup.id.y()
  %tx32 = call i32 @llvm.amdgcn.workitem.id.x()
  %ty32 = call i32 @llvm.amdgcn.workitem.id.y()
  %bx = zext i32 %bx32 to i64
  %by = zext i32 %by32 to i64
  %tx = zext i32 %tx32 to i64
  %ty = zext i32 %ty32 to i64

  %col = add i64 %tx, 0
  %bx16 = shl i64 %bx, 4
  %gcol = add i64 %bx16, %col
  %by16 = shl i64 %by, 4
  %grow = add i64 %by16, %ty
  %ty16 = shl i64 %ty, 4
  %smem_idx = add i64 %ty16, %tx
  %smem32 = trunc i64 %smem_idx to i32

  %k_plus = add i64 %K, 15
  %num_tiles = lshr i64 %k_plus, 4
  %has_tiles = icmp ugt i64 %num_tiles, 0
  br i1 %has_tiles, label %tile_loop, label %store_check

tile_loop:
  %t = phi i64 [ 0, %entry ], [ %t_next, %tile_end ]
  %acc = phi float [ 0.0, %entry ], [ %acc_inner, %tile_end ]
  %t16 = shl i64 %t, 4
  %a_col = add i64 %t16, %tx
  %a_ok = and i1 true, true
  %a_in_r = icmp ult i64 %grow, %M
  %a_in_c = icmp ult i64 %a_col, %K
  %a_cond = and i1 %a_in_r, %a_in_c
  %a_cond2 = and i1 %a_cond, %a_ok
  br i1 %a_cond2, label %load_a, label %zero_a

load_a:
  %rk = mul i64 %grow, %K
  %ai = add i64 %rk, %a_col
  %pa = getelementptr inbounds float, ptr addrspace(1) %A, i64 %ai
  %av_ld = load float, ptr addrspace(1) %pa, align 4
  br label %store_a

zero_a:
  br label %store_a

store_a:
  %av_s = phi float [ %av_ld, %load_a ], [ 0.0, %zero_a ]
  %psa = getelementptr inbounds [256 x float], ptr addrspace(3) @lds_a, i32 0, i32 %smem32
  store float %av_s, ptr addrspace(3) %psa, align 4

  %b_row = add i64 %t16, %ty
  %b_in_r = icmp ult i64 %b_row, %K
  %b_in_c = icmp ult i64 %gcol, %N
  %b_cond = and i1 %b_in_r, %b_in_c
  br i1 %b_cond, label %load_b, label %zero_b

load_b:
  %brn = mul i64 %b_row, %N
  %bi = add i64 %brn, %gcol
  %pb = getelementptr inbounds float, ptr addrspace(1) %B, i64 %bi
  %bv_ld = load float, ptr addrspace(1) %pb, align 4
  br label %store_b

zero_b:
  br label %store_b

store_b:
  %bv_s = phi float [ %bv_ld, %load_b ], [ 0.0, %zero_b ]
  %psb = getelementptr inbounds [256 x float], ptr addrspace(3) @lds_b, i32 0, i32 %smem32
  store float %bv_s, ptr addrspace(3) %psb, align 4
  call void @llvm.amdgcn.s.barrier()
  br label %inner_loop

inner_loop:
  %kk = phi i32 [ 0, %store_b ], [ %kk_next, %inner_loop ]
  %acc_cur = phi float [ %acc, %store_b ], [ %acc_next, %inner_loop ]
  %ty16_32 = trunc i64 %ty16 to i32
  %tx_32 = trunc i64 %tx to i32
  %sai = add i32 %ty16_32, %kk
  %kk16 = shl i32 %kk, 4
  %sbi = add i32 %kk16, %tx_32
  %pa_s = getelementptr inbounds [256 x float], ptr addrspace(3) @lds_a, i32 0, i32 %sai
  %pb_s = getelementptr inbounds [256 x float], ptr addrspace(3) @lds_b, i32 0, i32 %sbi
  %av = load float, ptr addrspace(3) %pa_s, align 4
  %bv = load float, ptr addrspace(3) %pb_s, align 4
  %prod = fmul float %av, %bv
  %acc_next = fadd float %acc_cur, %prod
  %kk_next = add nuw nsw i32 %kk, 1
  %inner_done = icmp eq i32 %kk_next, 16
  br i1 %inner_done, label %tile_end, label %inner_loop

tile_end:
  %acc_inner = phi float [ %acc_next, %inner_loop ]
  call void @llvm.amdgcn.s.barrier()
  %t_next = add nuw nsw i64 %t, 1
  %tiles_done = icmp eq i64 %t_next, %num_tiles
  br i1 %tiles_done, label %store_check, label %tile_loop

store_check:
  %acc_final = phi float [ 0.0, %entry ], [ %acc_inner, %tile_end ]
  %c_in_r = icmp ult i64 %grow, %M
  %c_in_c = icmp ult i64 %gcol, %N
  %c_ok = and i1 %c_in_r, %c_in_c
  br i1 %c_ok, label %do_store, label %exit

do_store:
  %rn = mul i64 %grow, %N
  %ci = add i64 %rn, %gcol
  %pc = getelementptr inbounds float, ptr addrspace(1) %C, i64 %ci
  store float %acc_final, ptr addrspace(1) %pc, align 4
  br label %exit

exit:
  ret void
}
"#
    .to_string()
}

fn emit_gemm_cuda_runner_c() -> String {
    r#"#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int CUresult; typedef int CUdevice; typedef void* CUcontext; typedef void* CUmodule; typedef void* CUfunction; typedef uint64_t CUdeviceptr;
#define CHECK(expr) do { CUresult _r = (expr); if (_r != 0) { fprintf(stderr, "CUDA error %d at %s\n", _r, #expr); return 1; } } while(0)

static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL; uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_mat(uint64_t u) { return (float)((int)(u >> 53) - 1024) * (1.0f / 1024.0f); }
static uint32_t canon_bits(float f) { if (f == 0.0f) return 0u; uint32_t b = 0; memcpy(&b, &f, 4); return b; }
static uint64_t now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec*1000000000ULL + (uint64_t)ts.tv_nsec; }

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  FILE* f = fopen(argv[1], "rb"); if (!f) return 2;
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  char* ptx = (char*)malloc((size_t)sz + 1);
  if (!ptx || fread(ptx, 1, (size_t)sz, f) != (size_t)sz) return 2;
  ptx[sz] = '\0'; fclose(f);

  unsigned long long seed_u = 0;
  long long M_ll = 0, K_ll = 0, N_ll = 0, iters = 1;
  if (scanf("%llu %lld %lld %lld %lld", &seed_u, &M_ll, &K_ll, &N_ll, &iters) != 5) return 3;
  int64_t M = (int64_t)M_ll, K = (int64_t)K_ll, N = (int64_t)N_ll;
  size_t a_bytes = (size_t)(M * K) * sizeof(float);
  size_t b_bytes = (size_t)(K * N) * sizeof(float);
  size_t c_bytes = (size_t)(M * N) * sizeof(float);
  float* A = (float*)malloc(a_bytes);
  float* B = (float*)malloc(b_bytes);
  float* C = (float*)calloc((size_t)(M * N), sizeof(float));
  uint64_t st = (uint64_t)seed_u ^ 0x6a09e667f3bcc908ULL;
  for (int64_t i = 0; i < M * K; i++) A[i] = dyadic_mat(splitmix64(&st));
  for (int64_t i = 0; i < K * N; i++) B[i] = dyadic_mat(splitmix64(&st));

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
  CUfunction fn = NULL; CHECK(cuModuleGetFunction(&fn, mod, "noble_ptx_gemm_tiled16"));

  CUdeviceptr d_A, d_B, d_C;
  CHECK(cuMemAlloc(&d_A, a_bytes)); CHECK(cuMemcpyHtoD(d_A, A, a_bytes));
  CHECK(cuMemAlloc(&d_B, b_bytes)); CHECK(cuMemcpyHtoD(d_B, B, b_bytes));
  CHECK(cuMemAlloc(&d_C, c_bytes));

  void* args[6] = { &d_A, &d_B, &d_C, &M, &K, &N };
  unsigned gx = (unsigned)((N + 15) / 16);
  unsigned gy = (unsigned)((M + 15) / 16);
  CHECK(cuLaunchKernel(fn, gx, gy, 1, 16, 16, 1, 0, NULL, args, NULL));
  CHECK(cuCtxSynchronize());

  uint64_t t0 = now_ns();
  for (long long it = 0; it < iters; it++) {
    CHECK(cuLaunchKernel(fn, gx, gy, 1, 16, 16, 1, 0, NULL, args, NULL));
  }
  CHECK(cuCtxSynchronize());
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);
  CHECK(cuMemcpyDtoH(C, d_C, c_bytes));

  uint64_t csum = 0xcbf29ce484222325ULL;
  double max_err = 0.0;
  for (int64_t i = 0; i < M; i++) {
    for (int64_t j = 0; j < N; j++) {
      double acc64 = 0.0;
      for (int64_t kk = 0; kk < K; kk++) acc64 += (double)A[i * K + kk] * (double)B[kk * N + j];
      float cv = C[i * N + j];
      csum ^= (uint64_t)canon_bits(cv);
      csum *= 0x100000001b3ULL;
      double e = fabs((double)cv - acc64);
      if (e > max_err) max_err = e;
    }
  }
  double gflops = (2.0 * (double)M * (double)K * (double)N) / ((double)(avg_us > 0 ? avg_us : 1) * 1000.0);
  printf("{\"gpu\":\"%s\",\"M\":%lld,\"K\":%lld,\"N\":%lld,\"checksum_str\":\"%llu\",\"max_err\":%.17e,\"avg_us\":%llu,\"gflops\":%.2f}\n",
         gpu_name, (long long)M, (long long)K, (long long)N, (unsigned long long)csum, max_err, (unsigned long long)avg_us, gflops);
  return 0;
}
"#
    .to_string()
}

/// Real 2D 16x16 `threadgroup` Shared-Memory Tiled GEMM in Apple Metal Shading Language (MSL).
fn emit_gemm_mlx_metal_source() -> String {
    r#"// Noble 2D Threadgroup Shared-Memory Tiled GEMM (16x16 tile) -> Apple Metal MSL (mx.fast.metal_kernel)
uint M = (uint)A_shape[0];
uint K = (uint)A_shape[1];
uint N = (uint)B_shape[1];
uint col = thread_position_in_grid.x;
uint row = thread_position_in_grid.y;
uint tx = thread_position_in_threadgroup.x;
uint ty = thread_position_in_threadgroup.y;

threadgroup float As[16][16];
threadgroup float Bs[16][16];

float acc = 0.0f;
uint num_tiles = (K + 15u) / 16u;
for (uint t = 0; t < num_tiles; ++t) {
    uint a_col = t * 16u + tx;
    As[ty][tx] = (row < M && a_col < K) ? A[row * K + a_col] : 0.0f;
    uint b_row = t * 16u + ty;
    Bs[ty][tx] = (b_row < K && col < N) ? B[b_row * N + col] : 0.0f;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint kk = 0; kk < 16u; ++kk) {
        acc = acc + (As[ty][kk] * Bs[kk][tx]);
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}
if (row < M && col < N) {
    C[row * N + col] = acc;
}
"#
    .to_string()
}

pub fn emit_tiled_gemm_bundle(
    m: usize,
    k: usize,
    n: usize,
    seed: u64,
    input_relation: Option<InputRelation>,
    max_abs_a: f64,
    max_abs_b: f64,
) -> Result<TiledGemmArtifacts, String> {
    let error_cert = certify_gemm_error_bound(m, k, n, input_relation, max_abs_a, max_abs_b)?;
    Ok(TiledGemmArtifacts {
        schema: "noble-tiled-gemm-bundle/v1".to_string(),
        m,
        k,
        n,
        tile: GEMM_TILE,
        seed,
        error_cert,
        mlir_source: emit_gemm_mlir(),
        mlir_host_driver_c: emit_gemm_mlir_host_driver_c(),
        nvptx_kernel_ir: emit_gemm_nvptx_ir(),
        nvptx_entry_name: "noble_ptx_gemm_tiled16".to_string(),
        cuda_driver_runner_c: emit_gemm_cuda_runner_c(),
        amdgpu_kernel_ir: emit_gemm_amdgpu_ir(),
        amdgpu_entry_name: "noble_amdgpu_gemm_tiled16".to_string(),
        mlx_metal_kernel_source: emit_gemm_mlx_metal_source(),
    })
}
