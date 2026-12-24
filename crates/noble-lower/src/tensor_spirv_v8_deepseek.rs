#![forbid(unsafe_code)]
//! Wave 8 + Wave 9 Noble DeepSeek-V2/V3/V4 Multi-Head Latent Attention (MLA), True Latent Weight
//! Absorption, Unquantized BF16 Router, and Fused Residual+RMSNorm Compute Kernels
//! (`arch_id = 49..=52, 54..=58`) — **100% compiled from genuine Noble SSA GPU (`.nssa.gpu`)
//! source files** via [`crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15`].
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`). Each `.nssa.gpu` source file compiles to
//! all 3 GPU backends (`SPIR-V 1.5`, `Apple Metal 3.1 MSL`, `NVIDIA PTX 8.8 sm_121a`) and is
//! differentially translation-validated on [`crate::nssa_gpu_eval`]:
//! - `arch_id = 49`: `kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu`
//! - `arch_id = 50`: `kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu`
//! - `arch_id = 51`: `kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu`
//! - `arch_id = 52`: `kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu`
//! - `arch_id = 54`: `kernels/gpu/noble_mla_kv_norm_rope_latent_write.nssa.gpu` (Wave 9 MLA absorb)
//! - `arch_id = 55`: `kernels/gpu/noble_mla_q_absorb_rope_d576.nssa.gpu` (Wave 9 MLA absorb)
//! - `arch_id = 56`: `kernels/gpu/noble_mla_latent_attn_flash8_d576.nssa.gpu` (Wave 9 8.89x latent KV)
//! - `arch_id = 57`: `kernels/gpu/noble_mla_v_absorb_bf16.nssa.gpu` (Wave 9 MLA absorb)
//! - `arch_id = 58`: `kernels/gpu/noble_residual_rmsnorm_vec4_bf16.nssa.gpu` (Wave 9 fused res+norm)

use crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15;
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_BF16_GEMV_VEC4_ARCH_ID: u32 = 49;
pub const BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID: u32 = 50;
pub const BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID: u32 = 51;
pub const BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID: u32 = 52;
pub const BOREALIS_MLA_KV_NORM_ROPE_LATENT_WRITE_ARCH_ID: u32 = 54;
pub const BOREALIS_MLA_Q_ABSORB_ROPE_D576_ARCH_ID: u32 = 55;
pub const BOREALIS_MLA_LATENT_ATTN_FLASH8_D576_ARCH_ID: u32 = 56;
pub const BOREALIS_MLA_V_ABSORB_BF16_ARCH_ID: u32 = 57;
pub const BOREALIS_RESIDUAL_RMSNORM_VEC4_BF16_ARCH_ID: u32 = 58;
pub const BOREALIS_K_NORM_ROPE_Q4_WRITE_FUSED_ARCH_ID: u32 = 59;
pub const BOREALIS_KV_Q4_PROMOTE_SLOT_ARCH_ID: u32 = 60;
pub const BOREALIS_GQA_ATTN_FLASH8_Q4KV_SCORE_D128_ARCH_ID: u32 = 61;
pub const BOREALIS_MOE_BATCHED_GATE_UP_SWIGLU_Q4_ARCH_ID: u32 = 62;
pub const BOREALIS_MOE_BATCHED_DOWN_REDUCE_Q4_ARCH_ID: u32 = 63;
pub const BOREALIS_RMSNORM_REG_VEC4_2048_ARCH_ID: u32 = 64;
pub const BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW_ARCH_ID: u32 = 65;
pub const BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_16LANE_ARCH_ID: u32 = 66;
pub const BOREALIS_MLA_V_ABSORB_2ROW_BF16_ARCH_ID: u32 = 67;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_2ROW_UVEC4_ARCH_ID: u32 = 68;

pub const NSSA_GPU_BF16_GEMV_VEC4: &str =
    include_str!("../../../kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu");
pub const NSSA_GPU_MLA_QK_ROPE_D192_KV_PACK: &str =
    include_str!("../../../kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu");
pub const NSSA_GPU_MLA_ATTN_FLASH8_D192_V128: &str =
    include_str!("../../../kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu");
pub const NSSA_GPU_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128: &str =
    include_str!("../../../kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu");
pub const NSSA_GPU_MLA_KV_NORM_ROPE_LATENT_WRITE: &str =
    include_str!("../../../kernels/gpu/noble_mla_kv_norm_rope_latent_write.nssa.gpu");
pub const NSSA_GPU_MLA_Q_ABSORB_ROPE_D576: &str =
    include_str!("../../../kernels/gpu/noble_mla_q_absorb_rope_d576.nssa.gpu");
pub const NSSA_GPU_MLA_LATENT_ATTN_FLASH8_D576: &str =
    include_str!("../../../kernels/gpu/noble_mla_latent_attn_flash8_d576.nssa.gpu");
pub const NSSA_GPU_MLA_V_ABSORB_BF16: &str =
    include_str!("../../../kernels/gpu/noble_mla_v_absorb_bf16.nssa.gpu");
pub const NSSA_GPU_RESIDUAL_RMSNORM_VEC4_BF16: &str =
    include_str!("../../../kernels/gpu/noble_residual_rmsnorm_vec4_bf16.nssa.gpu");

pub fn compile_borealis_bf16_gemv_vec4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_BF16_GEMV_VEC4)
}

pub fn compile_borealis_mla_qk_rope_d192_kv_pack() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_QK_ROPE_D192_KV_PACK)
}

pub fn compile_borealis_mla_attn_flash8_d192_v128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_ATTN_FLASH8_D192_V128)
}

pub fn compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128)
}

pub fn compile_borealis_mla_kv_norm_rope_latent_write(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_KV_NORM_ROPE_LATENT_WRITE)
}

pub fn compile_borealis_mla_q_absorb_rope_d576() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_Q_ABSORB_ROPE_D576)
}

pub fn compile_borealis_mla_latent_attn_flash8_d576(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_LATENT_ATTN_FLASH8_D576)
}

pub fn compile_borealis_mla_v_absorb_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_V_ABSORB_BF16)
}

pub fn compile_borealis_residual_rmsnorm_vec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_RESIDUAL_RMSNORM_VEC4_BF16)
}

pub const NSSA_GPU_K_NORM_ROPE_Q4_WRITE_FUSED: &str =
    include_str!("../../../kernels/gpu/noble_k_norm_rope_q4_write_fused.nssa.gpu");
pub const NSSA_GPU_KV_Q4_PROMOTE_SLOT: &str =
    include_str!("../../../kernels/gpu/noble_kv_q4_promote_slot.nssa.gpu");

pub fn compile_borealis_k_norm_rope_q4_write_fused(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_K_NORM_ROPE_Q4_WRITE_FUSED)
}

pub fn compile_borealis_kv_q4_promote_slot() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_KV_Q4_PROMOTE_SLOT)
}

pub const NSSA_GPU_GQA_ATTN_FLASH8_Q4KV_SCORE_D128: &str =
    include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_score_d128.nssa.gpu");
pub const NSSA_GPU_MOE_BATCHED_GATE_UP_SWIGLU_Q4: &str =
    include_str!("../../../kernels/gpu/noble_moe_batched_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu");
pub const NSSA_GPU_MOE_BATCHED_DOWN_REDUCE_Q4: &str =
    include_str!("../../../kernels/gpu/noble_moe_batched_down_reduce_q4_uvec4_bf16.nssa.gpu");

pub fn compile_borealis_gqa_attn_flash8_q4kv_score_d128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_GQA_ATTN_FLASH8_Q4KV_SCORE_D128)
}

pub fn compile_borealis_moe_batched_gate_up_swiglu_q4_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MOE_BATCHED_GATE_UP_SWIGLU_Q4)
}

pub fn compile_borealis_moe_batched_down_reduce_q4_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MOE_BATCHED_DOWN_REDUCE_Q4)
}

pub const NSSA_GPU_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW: &str =
    include_str!("../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16.nssa.gpu");
pub const NSSA_GPU_MOE_FUSED_DOWN_REDUCE_Q4_16LANE: &str =
    include_str!("../../../kernels/gpu/noble_moe_fused_down_reduce_q4_16lane_uvec4_bf16.nssa.gpu");
pub const NSSA_GPU_MLA_V_ABSORB_2ROW_BF16: &str =
    include_str!("../../../kernels/gpu/noble_mla_v_absorb_2row_bf16.nssa.gpu");

pub fn compile_borealis_rmsnorm_reg_vec4_2048_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(
        BOREALIS_RMSNORM_REG_VEC4_2048_ARCH_ID,
    )
}

pub fn compile_borealis_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW)
}

pub fn compile_borealis_moe_fused_down_reduce_q4_16lane_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MOE_FUSED_DOWN_REDUCE_Q4_16LANE)
}

pub fn compile_borealis_mla_v_absorb_2row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_V_ABSORB_2ROW_BF16)
}

pub fn compile_borealis_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(
        BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_2ROW_UVEC4_ARCH_ID,
    )
}
