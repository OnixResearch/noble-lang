#![forbid(unsafe_code)]
//! Wave 2 Profile-Guided Superoptimized Borealis SPIR-V 1.5 Qwen3 Kernels (`arch_id = 22..=29`).
//!
//! 100% single-source `.nssa.gpu` compiled with static VC verification (uniform barriers,
//! `<= 32 KiB` SRAM ceiling, bounded loops) — identical source compiles to SPIR-V 1.5, Apple
//! Metal 3.1 MSL (`arch 1022..=1029`), and NVIDIA Blackwell PTX 8.8 `sm_121a` (`arch 2022..=2029`).

use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID: u32 = 22;
pub const BOREALIS_ARGMAX_VEC4_F32_ARCH_ID: u32 = 23;
pub const BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID: u32 = 24;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID: u32 = 25;
pub const BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID: u32 = 26;
pub const BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID: u32 = 27;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID: u32 = 28;
pub const BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID: u32 = 29;

/// Emit `arch_id = 22`: 8-SIMDgroup workgroup-parallel `vec4` FlashDecoding GQA attention.
pub fn emit_spirv15_borealis_gqa_attn_flash8_vec4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(22)
}

/// Emit `arch_id = 23`: 512-thread `vec4` vectorized argmax (`LocalSize = (512, 1, 1)`).
pub fn emit_spirv15_borealis_argmax_vec4_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(23)
}

/// Emit `arch_id = 24`: Full 32-lane SIMDgroup `uvec4` Q4 GEMV (`LocalSize = (32, 2, 1)`, 2 rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(24)
}

/// Emit `arch_id = 25`: 1-row/half-warp fused `SiLU(gate(x)) * up(x)` (`4` MLP rows/WG).
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(25)
}

/// Emit `arch_id = 26`: Single-pass register-cached `vec4` RMSNorm (`N = 2560`, `LocalSize = (128, 1, 1)`).
pub fn emit_spirv15_borealis_rmsnorm_reg_vec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(26)
}

/// Emit `arch_id = 27`: 8-lane quarter-warp `uvec4` Q4 GEMV (`8` rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(27)
}

/// Emit `arch_id = 28`: 8-lane quarter-warp fused `SiLU(gate(x)) * up(x)` (`8` MLP rows/WG).
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(28)
}

/// Emit `arch_id = 29`: 8-lane 2-row/quarter-warp `uvec4` Q4 GEMV (`16` rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(29)
}
