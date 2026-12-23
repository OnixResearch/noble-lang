#![forbid(unsafe_code)]
//! Wave 8 Noble DeepSeek-V2/V3/V4 Multi-Head Latent Attention (MLA) & Unquantized BF16 Router
//! Compute Kernels (`arch_id = 49..=52`) — compiled from genuine Noble SSA GPU (`.nssa.gpu`)
//! source files via [`crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15`].
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`). Each `.nssa.gpu` source file is also
//! cross-compiled to NVIDIA PTX 8.5 (`sm_121a`) via [`crate::nssa_gpu_ptx`] and differentially
//! translation-validated on the deterministic workgroup CPU interpreter [`crate::nssa_gpu_eval`]:
//! - `arch_id = 49`: `kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu`
//! - `arch_id = 50`: `kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu`
//! - `arch_id = 51`: `kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu`
//! - `arch_id = 52`: `kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu`

use crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15;
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_BF16_GEMV_VEC4_ARCH_ID: u32 = 49;
pub const BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID: u32 = 50;
pub const BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID: u32 = 51;
pub const BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID: u32 = 52;

/// Canonical `.nssa.gpu` source for `arch_id = 49` (`noble_bf16_gemv_vec4`).
pub const NSSA_GPU_BF16_GEMV_VEC4: &str =
    include_str!("../../../kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu");

/// Canonical `.nssa.gpu` source for `arch_id = 50` (`noble_mla_qk_rope_d192_kv_pack`).
pub const NSSA_GPU_MLA_QK_ROPE_D192_KV_PACK: &str =
    include_str!("../../../kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu");

/// Canonical `.nssa.gpu` source for `arch_id = 51` (`noble_mla_attn_flash8_d192_v128`).
pub const NSSA_GPU_MLA_ATTN_FLASH8_D192_V128: &str =
    include_str!("../../../kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu");

/// Canonical `.nssa.gpu` source for `arch_id = 52` (`noble_mla_attn_flash8_q4kv_batch_d192_v128`).
pub const NSSA_GPU_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128: &str =
    include_str!("../../../kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu");

/// `arch_id = 49`: Compile `kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu` to SPIR-V 1.5.
pub fn compile_borealis_bf16_gemv_vec4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_BF16_GEMV_VEC4)
}

/// `arch_id = 50`: Compile `kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu` to SPIR-V 1.5.
pub fn compile_borealis_mla_qk_rope_d192_kv_pack() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_QK_ROPE_D192_KV_PACK)
}

/// `arch_id = 51`: Compile `kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu` to SPIR-V 1.5.
pub fn compile_borealis_mla_attn_flash8_d192_v128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_ATTN_FLASH8_D192_V128)
}

/// `arch_id = 52`: Compile `kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu` to SPIR-V 1.5.
pub fn compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_nssa_gpu_source_to_spirv15(NSSA_GPU_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128)
}
