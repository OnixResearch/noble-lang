#![forbid(unsafe_code)]
//! Superoptimized Borealis SPIR-V 1.5 Qwen3 Compute Kernels (`arch_id = 16..=21`).
//!
//! 100% single-source `.nssa.gpu` compiled with static VC verification (uniform barriers,
//! `<= 32 KiB` SRAM ceiling, bounded loops) — identical source compiles to SPIR-V 1.5, Apple
//! Metal 3.1 MSL (`arch 1016..=1021`), and NVIDIA Blackwell PTX 8.8 `sm_121a` (`arch 2016..=2021`).

use crate::spirv_qwen3_borealis::{IdGen, Qwen3SpirvInst, OP_FADD, OP_IADD};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID: u32 = 16;
pub const BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID: u32 = 17;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID: u32 = 18;
pub const BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID: u32 = 19;
pub const BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID: u32 = 20;
pub const BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID: u32 = 21;

#[derive(Clone, Copy)]
pub(crate) struct XLoadCtx {
    pub(crate) id_u32: u32,
    pub(crate) id_f32: u32,
    pub(crate) id_vec4: u32,
    pub(crate) id_ptr_sb_vec4: u32,
    pub(crate) var_x: u32,
    pub(crate) c0: u32,
    pub(crate) offs_1_to_7: [u32; 7],
}

/// Load 8 `vec4` activations (`32` FP32 elements) starting at `x_v4_base` and return both the
/// 32 scalar SSA IDs and their exact vector-reduced sum `xsum = sum(x[0..31])`.
pub(crate) fn emit_load_8x_vec4_x_and_sum(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: XLoadCtx,
    x_v4_base: u32,
) -> ([u32; 32], u32) {
    let mut vecs = [0u32; 8];
    let mut scalars = [0u32; 32];
    for i in 0..8 {
        let v_idx = if i == 0 {
            x_v4_base
        } else {
            let idx = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: ctx.id_u32,
                result_id: idx,
                lhs: x_v4_base,
                rhs: ctx.offs_1_to_7[i - 1],
            });
            idx
        };
        let ptr = g.id();
        let v = g.id();
        insts.push(Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_vec4,
            result_id: ptr,
            base: ctx.var_x,
            indexes: vec![ctx.c0, v_idx],
        });
        insts.push(Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_vec4,
            result_id: v,
            ptr,
        });
        vecs[i] = v;
        for c in 0..4 {
            let s = g.id();
            insts.push(Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f32,
                result_id: s,
                composite: v,
                index: c as u32,
            });
            scalars[i * 4 + c] = s;
        }
    }
    let mut pair_add = |a: u32, b: u32| -> u32 {
        let r = g.id();
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: ctx.id_vec4,
            result_id: r,
            lhs: a,
            rhs: b,
        });
        r
    };
    let s01 = pair_add(vecs[0], vecs[1]);
    let s23 = pair_add(vecs[2], vecs[3]);
    let s45 = pair_add(vecs[4], vecs[5]);
    let s67 = pair_add(vecs[6], vecs[7]);
    let s03 = pair_add(s01, s23);
    let s47 = pair_add(s45, s67);
    let s07 = pair_add(s03, s47);
    let mut e = [0u32; 4];
    for (c, slot) in e.iter_mut().enumerate() {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: ctx.id_f32,
            result_id: id,
            composite: s07,
            index: c as u32,
        });
        *slot = id;
    }
    let e01 = g.id();
    let e23 = g.id();
    let xsum = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: ctx.id_f32,
            result_id: e01,
            lhs: e[0],
            rhs: e[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: ctx.id_f32,
            result_id: e23,
            lhs: e[2],
            rhs: e[3],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: ctx.id_f32,
            result_id: xsum,
            lhs: e01,
            rhs: e23,
        },
    ]);
    (scalars, xsum)
}

/// Emit `arch_id = 16`: 16-lane half-warp `uvec4` Q4 GEMV (`4` rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(16)
}

/// Emit `arch_id = 17`: 16-lane 2-row/half-warp `uvec4` Q4 GEMV (`8` rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(17)
}

/// Emit `arch_id = 20`: 16-lane 4-row/half-warp `uvec4` Q4 GEMV (`16` rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(20)
}

/// Emit `arch_id = 18`: 2-row/half-warp fused `SiLU(gate(x)) * up(x)` Q4 `uvec4` MLP kernel.
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(18)
}

/// Emit `arch_id = 19`: 128-bit `vec4` RMSNorm with 64-bit `uvec2` BF16 weights (`LocalSize = (256, 1, 1)`).
pub fn emit_spirv15_borealis_rmsnorm_vec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(19)
}

/// Emit `arch_id = 21`: 4-token weight-reusing prefill Q4 GEMM (`16` lanes/row, `4` rows/WG).
pub fn emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(21)
}
