#![forbid(unsafe_code)]
//! Parameterized Noble Tensor-Schedule Compiler (`NobleTensorOp` + `BorealisTarget` -> SPIR-V 1.5).
//!
//! Replaces one-off per-model shader authoring with a structured, model-generic compiler pass:
//! - Takes declarative tensor operations (`QuantGemv`, `MoeGatheredQuantGemv`, `MoeTopKRouter`,
//!   `RopeKv`, `GqaFlashDecode`, `RmsNorm`) parameterized by `(QuantSpec, head_dim, qk_norm,
//!   group_size ∈ {32, 64, 128}, scale_dtype ∈ {Bf16, Fp16}, lanes_per_row ∈ {8, 16, 32},
//!   rows_per_lane_group ∈ {1, 2, 4}, specialized_n)`.
//! - Applies an empirical hardware cost model (`select_gemv_schedule`) targeting Apple M2 Ultra
//!   (`G14D B1`: 76 cores, 128B cache line, 32-lane SIMDgroup, 625 GB/s STREAM).
//! - Emits Khronos `spirv-val --target-env vulkan1.3`-clean SPIR-V 1.5 modules packed into
//!   universal `NFAT` v3 slices (`arch_id = 30..=34`) and LMS-pinned inside `.npkg` v3.

use serde::Serialize;

use crate::spirv_qwen3_borealis::{
    emit_load_bf16_as_f32, finalize_spirv15, Bf16LoadCtx, IdGen, Qwen3SpirvInst, ADDR_LOGICAL,
    BARRIER_WG_ACQREL, BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_COS, GLSL_EXP, GLSL_FMA, GLSL_FMAX, GLSL_INVERSE_SQRT,
    GLSL_SIN, GLSL_UNPACK_HALF_2X16, MEM_VULKAN, MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV,
    OP_FMUL, OP_FORD_GREATER_THAN, OP_FSUB, OP_IADD, OP_IEQUAL, OP_IMUL, OP_INOT_EQUAL,
    OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT, SC_PUSH_CONSTANT,
    SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::spirv_qwen3_superopt::{emit_load_8x_vec4_x_and_sum, XLoadCtx};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

// Universal model-generic compiler-emitted NFAT v3 arch IDs (`30..=34`)
pub const BOREALIS_MOE_Q4_GEMV_UVEC4_BF16_ARCH_ID: u32 = 30;
pub const BOREALIS_MOE_TOPK_ROUTER_F32_ARCH_ID: u32 = 31;
pub const BOREALIS_ROPE_KV_NONORM_D128_ARCH_ID: u32 = 32;
pub const BOREALIS_GQA_ATTN_FLASH8_D64_ARCH_ID: u32 = 33;
pub const BOREALIS_RMSNORM_REG_VEC4_4096_ARCH_ID: u32 = 34;

/// Supported 16-bit quantization scale / norm weight storage types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum QuantScaleDtype {
    Bf16,
    Fp16,
}

/// Declarative affine weight quantization specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct QuantSpec {
    /// Elements per quantization group (`32`, `64`, or `128`).
    pub group_size: u32,
    pub scale_dtype: QuantScaleDtype,
}

impl QuantSpec {
    pub const MLX_Q4_G64_BF16: Self = Self {
        group_size: 64,
        scale_dtype: QuantScaleDtype::Bf16,
    };

    fn group_log2(&self) -> Result<u32, TensorKernelError> {
        match self.group_size {
            32 => Ok(5),
            64 => Ok(6),
            128 => Ok(7),
            other => Err(TensorKernelError::SpirvValidation(format!(
                "unsupported Q4 group_size={other} (expected 32, 64, or 128)"
            ))),
        }
    }

    fn uvec4_to_group_shift(&self) -> Result<u32, TensorKernelError> {
        // Each uvec4 holds 32 nibbles (`2^5`), so `group_idx = k_uvec4 >> (log2(gs) - 5)`.
        Ok(self.group_log2()? - 5)
    }
}

/// Hardware parameters for cost-model schedule selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct BorealisTarget {
    pub name: &'static str,
    pub gpu_cores: u32,
    pub subgroup_size: u32,
    pub cache_line_bytes: u32,
    pub stream_gbs: u32,
}

impl BorealisTarget {
    pub const APPLE_M2_ULTRA_G14D_B1: Self = Self {
        name: "Apple M2 Ultra (G14D B1)",
        gpu_cores: 76,
        subgroup_size: 32,
        cache_line_bytes: 128,
        stream_gbs: 625,
    };
}

/// Tiling & reduction schedule for vectorized `uvec4` quantized GEMV.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct GemvSchedule {
    /// Lanes cooperating on one output row (`8`, `16`, or `32`).
    pub lanes_per_row: u32,
    /// Output rows computed per lane-group sharing a single `8x vec4` activation load (`1`, `2`, or `4`).
    pub rows_per_lane_group: u32,
    /// SIMDgroups per workgroup (`LocalSize = (32, workgroup_y, 1)`).
    pub workgroup_y: u32,
}

impl GemvSchedule {
    pub fn rows_per_workgroup(&self) -> u32 {
        (32 / self.lanes_per_row) * self.workgroup_y * self.rows_per_lane_group
    }

    fn validate(&self) -> Result<(), TensorKernelError> {
        if !matches!(self.lanes_per_row, 8 | 16 | 32) {
            return Err(TensorKernelError::SpirvValidation(format!(
                "invalid lanes_per_row={} (expected 8, 16, or 32)",
                self.lanes_per_row
            )));
        }
        if !matches!(self.rows_per_lane_group, 1 | 2 | 4) {
            return Err(TensorKernelError::SpirvValidation(format!(
                "invalid rows_per_lane_group={} (expected 1, 2, or 4)",
                self.rows_per_lane_group
            )));
        }
        if self.lanes_per_row == 32 && self.rows_per_lane_group != 1 {
            return Err(TensorKernelError::SpirvValidation(
                "32-lane schedule supports rows_per_lane_group=1".into(),
            ));
        }
        if !matches!(self.workgroup_y, 1 | 2 | 4) {
            return Err(TensorKernelError::SpirvValidation(format!(
                "invalid workgroup_y={} (expected 1, 2, or 4)",
                self.workgroup_y
            )));
        }
        Ok(())
    }
}

/// Empirical Apple M2 Ultra hardware cost model for selecting optimal Q4 GEMV schedules.
pub fn select_gemv_schedule(n: u32, k: u32, target: &BorealisTarget) -> GemvSchedule {
    // Massive vocab heads (lm_head): maximize X reuse across 4 rows/half-warp (~400 GB/s).
    if n >= 32_768 && n.is_multiple_of(16) && k.is_multiple_of(512) {
        return GemvSchedule {
            lanes_per_row: 16,
            rows_per_lane_group: 4,
            workgroup_y: 2,
        };
    }
    // Medium-K projections matching exact 128B cache-line bursts (8 lanes * 16B uvec4 = 128B)
    // with 4 lockstep quarter-warps broadcasting X in L1.
    if target.cache_line_bytes == 128
        && k <= 2560
        && n >= 1024
        && k.is_multiple_of(256)
        && n.is_multiple_of(16)
    {
        return GemvSchedule {
            lanes_per_row: 8,
            rows_per_lane_group: 2,
            workgroup_y: 2,
        };
    }
    // Large-K projections (K >= 4096: o_proj, down_proj, Qwen3-8B/Llama-3-8B):
    // low-register 16-lane 1-row avoids AGX register spill and sustains 475-536 GB/s DRAM.
    if k.is_multiple_of(512) && n.is_multiple_of(4) {
        return GemvSchedule {
            lanes_per_row: 16,
            rows_per_lane_group: 1,
            workgroup_y: 2,
        };
    }
    // Universal fallback for any K divisible by 256 (e.g. K=768, 1536, 3072, 3584).
    GemvSchedule {
        lanes_per_row: 8,
        rows_per_lane_group: 1,
        workgroup_y: 2,
    }
}

/// Declarative model-generic Noble Tensor IR operation compiled directly to SPIR-V 1.5.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum NobleTensorOp {
    /// Generic quantized `uvec4` GEMV (`y = W_q * x [+ y]`).
    QuantGemv {
        quant: QuantSpec,
        schedule: GemvSchedule,
    },
    /// MoE gathered top-K expert quantized `uvec4` GEMV:
    /// reads `expert_id = ExpertIds[slot]` and `weight = ExpertWeights[slot]` on GPU,
    /// indexes stacked `[num_experts, N, K]` Q4 banks, scales by routing weight (optional).
    MoeGatheredQuantGemv {
        quant: QuantSpec,
        schedule: GemvSchedule,
    },
    /// On-GPU Softmax + Top-K expert router (`num_experts <= 256`, dynamic `top_k` & renormalization).
    MoeTopKRouter { max_experts: u32 },
    /// NeoX half-split RoPE + KV write, parameterized by `head_dim ∈ {64, 128}` and `apply_qk_norm`.
    RopeKv { head_dim: u32, apply_qk_norm: bool },
    /// Workgroup-parallel FlashDecoding GQA attention (`head_dim ∈ {64, 128}`, `flash_splits = 8`).
    GqaFlashDecode { head_dim: u32, flash_splits: u32 },
    /// Register-cached zero-loop `vec4` RMSNorm for exact `specialized_n` (`N % 512 == 0`),
    /// supporting both `Bf16` and `Fp16` weights.
    RmsNormRegVec4 {
        weight_dtype: QuantScaleDtype,
        specialized_n: u32,
    },
}

/// High-level transformer architecture specification (parsed from HuggingFace `config.json`).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ModelGraphSpec {
    pub model_name: String,
    pub num_layers: u32,
    pub hidden_size: u32,
    pub intermediate_size: u32,
    pub num_attention_heads: u32,
    pub num_key_value_heads: u32,
    pub head_dim: u32,
    pub vocab_size: u32,
    pub apply_qk_norm: bool,
    pub tie_word_embeddings: bool,
    pub quant: QuantSpec,
    pub num_experts: Option<u32>,
    pub experts_per_tok: Option<u32>,
}

/// Summary of auto-selected schedules and compiled SPIR-V 1.5 kernels for a model graph.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CompiledModelPlan {
    pub model_name: String,
    pub target_name: String,
    pub qkv_schedule: GemvSchedule,
    pub o_proj_schedule: GemvSchedule,
    pub mlp_down_schedule: GemvSchedule,
    pub lm_head_schedule: GemvSchedule,
    pub compiled_kernels: Vec<(String, usize, String)>,
}

#[derive(Clone, Copy)]
struct ScaleLoadCtx {
    scale_dtype: QuantScaleDtype,
    bf16: Bf16LoadCtx,
    id_bool: u32,
    id_vec2: u32,
    id_glsl: u32,
}

/// Emit exact `Bf16` or `Fp16` scalar load from a packed `u32` storage buffer (`2 elems/u32`).
fn emit_load_scale16_as_f32(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: ScaleLoadCtx,
    var_buf: u32,
    idx: u32,
) -> u32 {
    match ctx.scale_dtype {
        QuantScaleDtype::Bf16 => emit_load_bf16_as_f32(g, insts, ctx.bf16, var_buf, idx),
        QuantScaleDtype::Fp16 => {
            let w_idx = g.id();
            let ptr = g.id();
            let word = g.id();
            let pair = g.id();
            let lo = g.id();
            let hi = g.id();
            let parity = g.id();
            let is_odd = g.id();
            let val = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_SHIFT_RIGHT_LOGICAL,
                    result_type: ctx.bf16.id_u32,
                    result_id: w_idx,
                    lhs: idx,
                    rhs: ctx.bf16.c1,
                },
                Qwen3SpirvInst::OpAccessChain {
                    result_type: ctx.bf16.id_ptr_sb_u32,
                    result_id: ptr,
                    base: var_buf,
                    indexes: vec![ctx.bf16.c0, w_idx],
                },
                Qwen3SpirvInst::OpLoad {
                    result_type: ctx.bf16.id_u32,
                    result_id: word,
                    ptr,
                },
                Qwen3SpirvInst::OpExtInst {
                    result_type: ctx.id_vec2,
                    result_id: pair,
                    ext_set: ctx.id_glsl,
                    inst: GLSL_UNPACK_HALF_2X16,
                    operands: vec![word],
                },
                Qwen3SpirvInst::OpCompositeExtract {
                    result_type: ctx.bf16.id_f32,
                    result_id: lo,
                    composite: pair,
                    index: 0,
                },
                Qwen3SpirvInst::OpCompositeExtract {
                    result_type: ctx.bf16.id_f32,
                    result_id: hi,
                    composite: pair,
                    index: 1,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_BITWISE_AND,
                    result_type: ctx.bf16.id_u32,
                    result_id: parity,
                    lhs: idx,
                    rhs: ctx.bf16.c1,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_INOT_EQUAL,
                    result_type: ctx.id_bool,
                    result_id: is_odd,
                    lhs: parity,
                    rhs: ctx.bf16.c0,
                },
                Qwen3SpirvInst::OpSelect {
                    result_type: ctx.bf16.id_f32,
                    result_id: val,
                    cond: is_odd,
                    obj1: hi,
                    obj2: lo,
                },
            ]);
            val
        }
    }
}

#[derive(Clone, Copy)]
struct ParamDotCtx {
    id_u32: u32,
    id_f32: u32,
    id_uvec4: u32,
    id_ptr_sb_uvec4: u32,
    id_glsl: u32,
    scale_ctx: ScaleLoadCtx,
    c0: u32,
    c15: u32,
    cf0: u32,
    shifts: [u32; 7],
}

#[derive(Clone, Copy)]
struct ParamDotStep {
    var_w: u32,
    var_s: u32,
    var_b: u32,
    w_idx: u32,
    g_idx: u32,
    xsum: u32,
    acc: u32,
}

fn emit_param_uvec4_q4_dot(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: ParamDotCtx,
    step: ParamDotStep,
    x_floats: &[u32; 32],
) -> u32 {
    let ptr_w = g.id();
    let w_vec = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_uvec4,
            result_id: ptr_w,
            base: step.var_w,
            indexes: vec![ctx.c0, step.w_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_uvec4,
            result_id: w_vec,
            ptr: ptr_w,
        },
    ]);
    let scale = emit_load_scale16_as_f32(g, insts, ctx.scale_ctx, step.var_s, step.g_idx);
    let bias = emit_load_scale16_as_f32(g, insts, ctx.scale_ctx, step.var_b, step.g_idx);

    let mut dq = ctx.cf0;
    for wi in 0..4 {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: ctx.id_u32,
            result_id: word,
            composite: w_vec,
            index: wi as u32,
        });
        for ni in 0..8 {
            let nib = match ni {
                0 => {
                    let m = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_BITWISE_AND,
                        result_type: ctx.id_u32,
                        result_id: m,
                        lhs: word,
                        rhs: ctx.c15,
                    });
                    m
                }
                7 => {
                    let s = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_SHIFT_RIGHT_LOGICAL,
                        result_type: ctx.id_u32,
                        result_id: s,
                        lhs: word,
                        rhs: ctx.shifts[6],
                    });
                    s
                }
                _ => {
                    let s = g.id();
                    let m = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary {
                            opcode: OP_SHIFT_RIGHT_LOGICAL,
                            result_type: ctx.id_u32,
                            result_id: s,
                            lhs: word,
                            rhs: ctx.shifts[ni - 1],
                        },
                        Qwen3SpirvInst::OpBinary {
                            opcode: OP_BITWISE_AND,
                            result_type: ctx.id_u32,
                            result_id: m,
                            lhs: s,
                            rhs: ctx.c15,
                        },
                    ]);
                    m
                }
            };
            let qf = g.id();
            let dq_next = g.id();
            insts.extend([
                Qwen3SpirvInst::OpConvertUToF {
                    result_type: ctx.id_f32,
                    result_id: qf,
                    val: nib,
                },
                Qwen3SpirvInst::OpExtInst {
                    result_type: ctx.id_f32,
                    result_id: dq_next,
                    ext_set: ctx.id_glsl,
                    inst: GLSL_FMA,
                    operands: vec![x_floats[wi * 8 + ni], qf, dq],
                },
            ]);
            dq = dq_next;
        }
    }
    let acc_b = g.id();
    let acc_s = g.id();
    insts.extend([
        Qwen3SpirvInst::OpExtInst {
            result_type: ctx.id_f32,
            result_id: acc_b,
            ext_set: ctx.id_glsl,
            inst: GLSL_FMA,
            operands: vec![bias, step.xsum, step.acc],
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: ctx.id_f32,
            result_id: acc_s,
            ext_set: ctx.id_glsl,
            inst: GLSL_FMA,
            operands: vec![scale, dq, acc_b],
        },
    ]);
    acc_s
}

/// Unified parametric `uvec4` Q4 GEMV / MoE Gathered Expert compiler.
///
/// Compiles ANY `(group_size ∈ {32, 64, 128}, scale_dtype ∈ {Bf16, Fp16}, lanes ∈ {8, 16, 32},
/// rows_per_lane_group ∈ {1, 2, 4}, moe_gathered ∈ {false, true})` directly to SPIR-V 1.5!
///
/// For `moe_gathered = true` (bindings 0..7):
/// - `0: X (vec4[])`, `1: W_stack (uvec4[])`, `2: S_stack (u32[])`, `3: B_stack (u32[])`,
///   `4: Y (f32[])`, `5: ExpertIds (u32[])`, `6: ExpertWeights (f32[])`
/// - Push constants (4x u32): `[N, K, flags, slot_idx]` where:
///   - `flags & 1 != 0`: `add_residual` (`Y[row] += val`)
///   - `flags & 2 != 0`: multiply result by `ExpertWeights[slot_idx]` (used on MoE `down_proj`!)
fn emit_spirv_u32_const(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    id_u32: u32,
    word: u32,
) -> u32 {
    let result_id = g.id();
    insts.push(Qwen3SpirvInst::OpConstant {
        result_type: id_u32,
        result_id,
        word,
    });
    result_id
}

fn emit_spirv_binary(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    opcode: u16,
    result_type: u32,
    lhs: u32,
    rhs: u32,
) -> u32 {
    let result_id = g.id();
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode,
        result_type,
        result_id,
        lhs,
        rhs,
    });
    result_id
}

fn compile_quant_gemv_impl(
    entry_name: &str,
    quant: QuantSpec,
    schedule: GemvSchedule,
    moe_gathered: bool,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    schedule.validate()?;
    let g_log2 = quant.group_log2()?;
    let g_shift = quant.uvec4_to_group_shift()?;
    let lanes = schedule.lanes_per_row;
    let rows_per_lg = schedule.rows_per_lane_group as usize;
    let lgs_per_sg = 32 / lanes; // 4 for 8-lane, 2 for 16-lane, 1 for 32-lane
    let lgs_per_wg = lgs_per_sg * schedule.workgroup_y;

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(800);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec2 = g.id();
    let id_uvec3 = g.id();
    let id_uvec4 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_uvec4 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_uvec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_uvec4_st = g.id();
    let id_ptr_sb_uvec4 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_y = g.id();
    let var_eids = if moe_gathered { Some(g.id()) } else { None };
    let var_ewts = if moe_gathered { Some(g.id()) } else { None };

    let mut iface = vec![
        var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y,
    ];
    if let (Some(ve), Some(vw)) = (var_eids, var_ewts) {
        iface.push(ve);
        iface.push(vw);
    }

    insts.push(Qwen3SpirvInst::OpCapability(CAP_SHADER));
    insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM));
    if lanes == 32 {
        insts.push(Qwen3SpirvInst::OpCapability(
            CAP_GROUP_NON_UNIFORM_ARITHMETIC,
        ));
    } else {
        insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE));
    }
    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: iface,
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, schedule.workgroup_y, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wg_id,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_uvec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_vec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_uvec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_uvec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_vec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_vec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    let mut sb_vars = vec![var_x, var_w, var_s, var_b, var_y];
    if let (Some(ve), Some(vw)) = (var_eids, var_ewts) {
        sb_vars.push(ve);
        sb_vars.push(vw);
    }
    for (bind, var) in sb_vars.into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec2,
            component: id_f32,
            count: 2,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec4,
            component: id_u32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec4,
            component: id_f32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_uvec4,
            element: id_uvec4,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_vec4,
            element: id_vec4,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_u32,
            members: vec![id_ra_u32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_f32,
            members: vec![id_ra_f32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_uvec4,
            members: vec![id_ra_uvec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_vec4,
            members: vec![id_ra_vec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_vec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_vec4,
        },
    ]);

    let mut mk_u = |w: u32| emit_spirv_u32_const(&mut g, &mut insts, id_u32, w);
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c12 = mk_u(12);
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c20 = mk_u(20);
    let c24 = mk_u(24);
    let c28 = mk_u(28);
    let c_lanes = mk_u(lanes);
    let c_lane_mask = mk_u(lanes - 1);
    let c_lane_shift = mk_u(lanes.trailing_zeros());
    let c_lgs_per_sg = mk_u(lgs_per_sg);
    let c_lgs_per_wg = mk_u(lgs_per_wg);
    let c_g_log2 = mk_u(g_log2);
    let c_g_shift = mk_u(g_shift);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    let cf1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf0,
            word: 0,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf1,
            word: 1.0_f32.to_bits(),
        },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_wg_id,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec4_st,
            result_id: var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_uvec4_st,
            result_id: var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: var_s,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: var_b,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);
    if let (Some(ve), Some(vw)) = (var_eids, var_ewts) {
        insts.push(Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: ve,
            storage_class: SC_STORAGE_BUFFER,
        });
        insts.push(Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: vw,
            storage_class: SC_STORAGE_BUFFER,
        });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let lg_in_sg = g.id();
    let ly_mul = g.id();
    let lg_local = g.id();
    let wgy_mul = g.id();
    let lg_global = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_flags = g.id();
    let flags_val = g.id();
    let p_arg3 = g.id();
    let arg3_val = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_wgy,
            base: var_wg_id,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: wg_y,
            ptr: p_wgy,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_lx,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: lx,
            ptr: p_lx,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_ly,
            base: var_lid,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: ly,
            ptr: p_ly,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lane,
            lhs: lx,
            rhs: c_lane_mask,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: lg_in_sg,
            lhs: lx,
            rhs: c_lane_shift,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: ly_mul,
            lhs: ly,
            rhs: c_lgs_per_sg,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lg_local,
            lhs: ly_mul,
            rhs: lg_in_sg,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: wgy_mul,
            lhs: wg_y,
            rhs: c_lgs_per_wg,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lg_global,
            lhs: wgy_mul,
            rhs: lg_local,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: n_val,
            ptr: p_n,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: k_val,
            ptr: p_k,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_flags,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: flags_val,
            ptr: p_flags,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_arg3,
            base: var_pc,
            indexes: vec![c3],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: arg3_val,
            ptr: p_arg3,
        },
    ]);

    let row_base = match rows_per_lg {
        1 => lg_global,
        2 => emit_spirv_binary(
            &mut g,
            &mut insts,
            OP_SHIFT_LEFT_LOGICAL,
            id_u32,
            lg_global,
            c1,
        ),
        _ => emit_spirv_binary(
            &mut g,
            &mut insts,
            OP_SHIFT_LEFT_LOGICAL,
            id_u32,
            lg_global,
            c2,
        ),
    };

    let row_ok = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: row_ok,
            lhs: row_base,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_done,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: row_ok,
            t: lbl_in,
            f: lbl_done,
        },
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_uvec4,
            lhs: k_val,
            rhs: c5,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_groups,
            lhs: k_val,
            rhs: c_g_log2,
        },
    ]);

    // For MoE gathered expert mode, compute expert_row_base = ExpertIds[slot_idx] * N and load routing weight
    let (exp_row_off, routing_wt) = if let (Some(ve), Some(vw)) = (var_eids, var_ewts) {
        let p_eid = g.id();
        let eid = g.id();
        let e_row = g.id();
        let p_ew = g.id();
        let ew = g.id();
        let scale_bit = g.id();
        let use_wt = g.id();
        let eff_wt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_u32,
                result_id: p_eid,
                base: ve,
                indexes: vec![c0, arg3_val],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_u32,
                result_id: eid,
                ptr: p_eid,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IMUL,
                result_type: id_u32,
                result_id: e_row,
                lhs: eid,
                rhs: n_val,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: p_ew,
                base: vw,
                indexes: vec![c0, arg3_val],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: ew,
                ptr: p_ew,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_BITWISE_AND,
                result_type: id_u32,
                result_id: scale_bit,
                lhs: flags_val,
                rhs: c2,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_INOT_EQUAL,
                result_type: id_bool,
                result_id: use_wt,
                lhs: scale_bit,
                rhs: c0,
            },
            Qwen3SpirvInst::OpSelect {
                result_type: id_f32,
                result_id: eff_wt,
                cond: use_wt,
                obj1: ew,
                obj2: cf1,
            },
        ]);
        (Some(e_row), Some(eff_wt))
    } else {
        (None, None)
    };

    let mut row_ids = Vec::with_capacity(rows_per_lg);
    let mut w_bases = Vec::with_capacity(rows_per_lg);
    let mut g_bases = Vec::with_capacity(rows_per_lg);
    let row_offs = [c0, c1, c2, c3];
    for (r, &off) in row_offs.iter().enumerate().take(rows_per_lg) {
        let rid = if r == 0 {
            row_base
        } else {
            emit_spirv_binary(&mut g, &mut insts, OP_IADD, id_u32, row_base, off)
        };
        let eff_row = if let Some(ero) = exp_row_off {
            emit_spirv_binary(&mut g, &mut insts, OP_IADD, id_u32, ero, rid)
        } else {
            rid
        };
        let wb = g.id();
        let gb = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IMUL,
                result_type: id_u32,
                result_id: wb,
                lhs: eff_row,
                rhs: k_uvec4,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IMUL,
                result_type: id_u32,
                result_id: gb,
                lhs: eff_row,
                rhs: k_groups,
            },
        ]);
        row_ids.push(rid);
        w_bases.push(wb);
        g_bases.push(gb);
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_k = g.id();
    let k_next = g.id();
    let phi_accs: Vec<u32> = (0..rows_per_lg).map(|_| g.id()).collect();
    let acc_nexts: Vec<u32> = (0..rows_per_lg).map(|_| g.id()).collect();
    let cmp_k = g.id();

    insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(lane, lbl_in), (k_next, lbl_cont)],
    });
    for r in 0..rows_per_lg {
        insts.push(Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_accs[r],
            pairs: vec![(cf0, lbl_in), (acc_nexts[r], lbl_cont)],
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: k_uvec4,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_merge,
            cont: lbl_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_k,
            t: lbl_body,
            f: lbl_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let x_v4_base = g.id();
    let g_off = if g_shift == 0 {
        phi_k
    } else {
        emit_spirv_binary(
            &mut g,
            &mut insts,
            OP_SHIFT_RIGHT_LOGICAL,
            id_u32,
            phi_k,
            c_g_shift,
        )
    };
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode: OP_SHIFT_LEFT_LOGICAL,
        result_type: id_u32,
        result_id: x_v4_base,
        lhs: phi_k,
        rhs: c3,
    });

    let x_ctx = XLoadCtx {
        id_u32,
        id_f32,
        id_vec4,
        id_ptr_sb_vec4,
        var_x,
        c0,
        offs_1_to_7: [c1, c2, c3, c4, c5, c6, c7],
    };
    let (x_floats, xsum) = emit_load_8x_vec4_x_and_sum(&mut g, &mut insts, x_ctx, x_v4_base);
    let dot_ctx = ParamDotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        scale_ctx: ScaleLoadCtx {
            scale_dtype: quant.scale_dtype,
            bf16: Bf16LoadCtx {
                id_u32,
                id_f32,
                id_ptr_sb_u32,
                c0,
                c1,
                c4,
                c_hi_mask,
            },
            id_bool,
            id_vec2,
            id_glsl,
        },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };

    let mut body_results = Vec::with_capacity(rows_per_lg);
    for r in 0..rows_per_lg {
        let w_idx = g.id();
        let g_idx = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: w_idx,
                lhs: w_bases[r],
                rhs: phi_k,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: g_idx,
                lhs: g_bases[r],
                rhs: g_off,
            },
        ]);
        body_results.push(emit_param_uvec4_q4_dot(
            &mut g,
            &mut insts,
            dot_ctx,
            ParamDotStep {
                var_w,
                var_s,
                var_b,
                w_idx,
                g_idx,
                xsum,
                acc: phi_accs[r],
            },
            &x_floats,
        ));
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
    ]);
    for r in 0..rows_per_lg {
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: acc_nexts[r],
            lhs: body_results[r],
            rhs: cf0,
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: c_lanes,
        },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Parametric reduction: 32-lane FAdd, 16-lane ShuffleXor(8,4,2,1), or 8-lane ShuffleXor(4,2,1)
    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let mut reduced = Vec::with_capacity(rows_per_lg);
    for &acc in &phi_accs {
        let r_val = if lanes == 32 {
            let s = g.id();
            insts.push(Qwen3SpirvInst::OpGroupNonUniformFAdd {
                result_type: id_f32,
                result_id: s,
                exec_scope: c3,
                group_op: 0,
                val: acc,
            });
            s
        } else {
            let masks: &[u32] = if lanes == 16 {
                &[c8, c4, c2, c1]
            } else {
                &[c4, c2, c1]
            };
            let mut cur = acc;
            for &mask in masks {
                let shuf = g.id();
                let sum = g.id();
                insts.push(Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
                    result_type: id_f32,
                    result_id: shuf,
                    exec_scope: c3,
                    val: cur,
                    mask,
                });
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_FADD,
                    result_type: id_f32,
                    result_id: sum,
                    lhs: cur,
                    rhs: shuf,
                });
                cur = sum;
            }
            cur
        };
        let final_v = if let Some(wt) = routing_wt {
            emit_spirv_binary(&mut g, &mut insts, OP_FMUL, id_f32, r_val, wt)
        } else {
            r_val
        };
        reduced.push(final_v);
    }

    let is_l0 = g.id();
    let res_bit = g.id();
    let has_res = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_after_l0,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_l0,
            t: lbl_l0,
            f: lbl_after_l0,
        },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: res_bit,
            lhs: flags_val,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: id_bool,
            result_id: has_res,
            lhs: res_bit,
            rhs: c0,
        },
    ]);

    for r in 0..rows_per_lg {
        let y_idx = if moe_gathered {
            row_ids[r]
        } else {
            emit_spirv_binary(&mut g, &mut insts, OP_IADD, id_u32, arg3_val, row_ids[r])
        };
        let ptr_y = g.id();
        let lbl_res = g.id();
        let lbl_ow = g.id();
        let lbl_rmerge = g.id();
        let old_y = g.id();
        let sum_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: ptr_y,
                base: var_y,
                indexes: vec![c0, y_idx],
            },
            Qwen3SpirvInst::OpSelectionMerge {
                merge: lbl_rmerge,
                control: 0,
            },
            Qwen3SpirvInst::OpBranchConditional {
                cond: has_res,
                t: lbl_res,
                f: lbl_ow,
            },
            Qwen3SpirvInst::OpLabel(lbl_res),
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: old_y,
                ptr: ptr_y,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: id_f32,
                result_id: sum_y,
                lhs: old_y,
                rhs: reduced[r],
            },
            Qwen3SpirvInst::OpStore {
                ptr: ptr_y,
                obj: sum_y,
            },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_ow),
            Qwen3SpirvInst::OpStore {
                ptr: ptr_y,
                obj: reduced[r],
            },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_rmerge),
        ]);
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Compile on-GPU MoE Softmax + Top-K Router (`LocalSize = (1, 1, 1)` for deterministic tiny-E
/// `num_experts <= 256` routing with zero CPU round-trips).
///
/// Bindings: `0: Logits (f32[])`, `1: OutIds (u32[])`, `2: OutWeights (f32[])`
/// Push constants: `[num_experts, top_k, norm_topk_prob, 0]`
fn compile_moe_topk_router_impl(
    entry_name: &str,
    max_experts: u32,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if max_experts == 0 || max_experts > 512 {
        return Err(TensorKernelError::SpirvValidation(
            "max_experts must be in 1..=512".into(),
        ));
    }
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_pc_st = g.id();
    let c_max_e = g.id();
    let id_arr_probs = g.id();

    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_f = g.id();

    let var_pc = g.id();
    let var_logits = g.id();
    let var_ids = g.id();
    let var_wts = g.id();
    let var_probs = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![var_pc, var_logits, var_ids, var_wts, var_probs],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![1, 1, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    for (bind, var) in [var_logits, var_ids, var_wts].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c_max_e,
            word: max_experts,
        },
        Qwen3SpirvInst::OpTypeArray {
            result_id: id_arr_probs,
            element: id_f32,
            length_id: c_max_e,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_u32,
            members: vec![id_ra_u32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_f32,
            members: vec![id_ra_f32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_arr,
            storage_class: SC_WORKGROUP,
            pointee: id_arr_probs,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f,
            storage_class: SC_WORKGROUP,
            pointee: id_f32,
        },
    ]);

    let mut mk_u = |w: u32| emit_spirv_u32_const(&mut g, &mut insts, id_u32, w);
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let cf0 = g.id();
    let cf1 = g.id();
    let cf_neg_big = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf0,
            word: 0,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf1,
            word: 1.0_f32.to_bits(),
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf_neg_big,
            word: (-1.0e30_f32).to_bits(),
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: var_logits,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: var_ids,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: var_wts,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_arr,
            result_id: var_probs,
            storage_class: SC_WORKGROUP,
        },
    ]);

    let lbl_entry = g.id();
    let lbl_m_hdr = g.id();
    let lbl_m_body = g.id();
    let lbl_m_cont = g.id();
    let lbl_m_merge = g.id();
    let lbl_e_hdr = g.id();
    let lbl_e_body = g.id();
    let lbl_e_cont = g.id();
    let lbl_e_merge = g.id();
    let lbl_k_hdr = g.id();
    let lbl_k_body = g.id();
    let lbl_s_hdr = g.id();
    let lbl_s_body = g.id();
    let lbl_s_cont = g.id();
    let lbl_s_merge = g.id();
    let lbl_k_cont = g.id();
    let lbl_k_merge = g.id();
    let lbl_n_hdr = g.id();
    let lbl_n_body = g.id();
    let lbl_n_cont = g.id();
    let lbl_n_merge = g.id();

    let p_ne = g.id();
    let num_e = g.id();
    let p_tk = g.id();
    let top_k = g.id();
    let p_norm = g.id();
    let norm_flag = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_ne,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: num_e,
            ptr: p_ne,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_tk,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: top_k,
            ptr: p_tk,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_norm,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: norm_flag,
            ptr: p_norm,
        },
        Qwen3SpirvInst::OpBranch(lbl_m_hdr),
    ]);

    // Pass 1: find max logit
    let phi_i1 = g.id();
    let phi_mx = g.id();
    let i1_n = g.id();
    let mx_n = g.id();
    let cmp1 = g.id();
    let p_l1 = g.id();
    let v_l1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_m_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_i1,
            pairs: vec![(c0, lbl_entry), (i1_n, lbl_m_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_mx,
            pairs: vec![(cf_neg_big, lbl_entry), (mx_n, lbl_m_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp1,
            lhs: phi_i1,
            rhs: num_e,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_m_merge,
            cont: lbl_m_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp1,
            t: lbl_m_body,
            f: lbl_m_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_m_body),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: p_l1,
            base: var_logits,
            indexes: vec![c0, phi_i1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: v_l1,
            ptr: p_l1,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: mx_n,
            ext_set: id_glsl,
            inst: GLSL_FMAX,
            operands: vec![phi_mx, v_l1],
        },
        Qwen3SpirvInst::OpBranch(lbl_m_cont),
        Qwen3SpirvInst::OpLabel(lbl_m_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: i1_n,
            lhs: phi_i1,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBranch(lbl_m_hdr),
        Qwen3SpirvInst::OpLabel(lbl_m_merge),
        Qwen3SpirvInst::OpBranch(lbl_e_hdr),
    ]);

    // Pass 2: compute unnormalized exp(logit - max) into var_probs + sum
    let phi_i2 = g.id();
    let phi_sum = g.id();
    let i2_n = g.id();
    let sum_n = g.id();
    let cmp2 = g.id();
    let p_l2 = g.id();
    let v_l2 = g.id();
    let diff = g.id();
    let ev = g.id();
    let p_pr = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_e_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_i2,
            pairs: vec![(c0, lbl_m_merge), (i2_n, lbl_e_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_sum,
            pairs: vec![(cf0, lbl_m_merge), (sum_n, lbl_e_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp2,
            lhs: phi_i2,
            rhs: num_e,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_e_merge,
            cont: lbl_e_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp2,
            t: lbl_e_body,
            f: lbl_e_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_e_body),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: p_l2,
            base: var_logits,
            indexes: vec![c0, phi_i2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: v_l2,
            ptr: p_l2,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FSUB,
            result_type: id_f32,
            result_id: diff,
            lhs: v_l2,
            rhs: phi_mx,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: ev,
            ext_set: id_glsl,
            inst: GLSL_EXP,
            operands: vec![diff],
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: p_pr,
            base: var_probs,
            indexes: vec![phi_i2],
        },
        Qwen3SpirvInst::OpStore { ptr: p_pr, obj: ev },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: sum_n,
            lhs: phi_sum,
            rhs: ev,
        },
        Qwen3SpirvInst::OpBranch(lbl_e_cont),
        Qwen3SpirvInst::OpLabel(lbl_e_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: i2_n,
            lhs: phi_i2,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBranch(lbl_e_hdr),
        Qwen3SpirvInst::OpLabel(lbl_e_merge),
    ]);

    let inv_sum = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FDIV,
            result_type: id_f32,
            result_id: inv_sum,
            lhs: cf1,
            rhs: phi_sum,
        },
        Qwen3SpirvInst::OpBranch(lbl_k_hdr),
    ]);

    // Pass 3: greedy Top-K selection (`k in 0..top_k`), masking selected slot to -1e30
    let phi_k = g.id();
    let phi_ksum = g.id();
    let k_n = g.id();
    let ksum_n = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_k_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_k,
            pairs: vec![(c0, lbl_e_merge), (k_n, lbl_k_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_ksum,
            pairs: vec![(cf0, lbl_e_merge), (ksum_n, lbl_k_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: top_k,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_k_merge,
            cont: lbl_k_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_k,
            t: lbl_k_body,
            f: lbl_k_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_k_body),
        Qwen3SpirvInst::OpBranch(lbl_s_hdr),
    ]);

    let phi_j = g.id();
    let phi_bv = g.id();
    let phi_bi = g.id();
    let j_n = g.id();
    let bv_n = g.id();
    let bi_n = g.id();
    let cmp_j = g.id();
    let p_pj = g.id();
    let v_pj = g.id();
    let is_gt = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_s_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_j,
            pairs: vec![(c0, lbl_k_body), (j_n, lbl_s_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_bv,
            pairs: vec![(cf_neg_big, lbl_k_body), (bv_n, lbl_s_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_bi,
            pairs: vec![(c0, lbl_k_body), (bi_n, lbl_s_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_j,
            lhs: phi_j,
            rhs: num_e,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_s_merge,
            cont: lbl_s_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_j,
            t: lbl_s_body,
            f: lbl_s_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_s_body),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: p_pj,
            base: var_probs,
            indexes: vec![phi_j],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: v_pj,
            ptr: p_pj,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FORD_GREATER_THAN,
            result_type: id_bool,
            result_id: is_gt,
            lhs: v_pj,
            rhs: phi_bv,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: id_f32,
            result_id: bv_n,
            cond: is_gt,
            obj1: v_pj,
            obj2: phi_bv,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: id_u32,
            result_id: bi_n,
            cond: is_gt,
            obj1: phi_j,
            obj2: phi_bi,
        },
        Qwen3SpirvInst::OpBranch(lbl_s_cont),
        Qwen3SpirvInst::OpLabel(lbl_s_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: j_n,
            lhs: phi_j,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBranch(lbl_s_hdr),
    ]);

    let p_mask = g.id();
    let prob_k = g.id();
    let p_oid = g.id();
    let p_owt = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_s_merge),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: p_mask,
            base: var_probs,
            indexes: vec![phi_bi],
        },
        Qwen3SpirvInst::OpStore {
            ptr: p_mask,
            obj: cf_neg_big,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FMUL,
            result_type: id_f32,
            result_id: prob_k,
            lhs: phi_bv,
            rhs: inv_sum,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: p_oid,
            base: var_ids,
            indexes: vec![c0, phi_k],
        },
        Qwen3SpirvInst::OpStore {
            ptr: p_oid,
            obj: phi_bi,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: p_owt,
            base: var_wts,
            indexes: vec![c0, phi_k],
        },
        Qwen3SpirvInst::OpStore {
            ptr: p_owt,
            obj: prob_k,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: ksum_n,
            lhs: phi_ksum,
            rhs: prob_k,
        },
        Qwen3SpirvInst::OpBranch(lbl_k_cont),
        Qwen3SpirvInst::OpLabel(lbl_k_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: k_n,
            lhs: phi_k,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBranch(lbl_k_hdr),
    ]);

    // Pass 4: optional renormalization (`norm_topk_prob != 0`)
    let do_norm = g.id();
    let inv_ksum = g.id();
    let scale_f = g.id();
    let phi_n = g.id();
    let n_next = g.id();
    let cmp_n = g.id();
    let p_wn = g.id();
    let v_wn = g.id();
    let v_wn_s = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_k_merge),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: id_bool,
            result_id: do_norm,
            lhs: norm_flag,
            rhs: c0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FDIV,
            result_type: id_f32,
            result_id: inv_ksum,
            lhs: cf1,
            rhs: phi_ksum,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: id_f32,
            result_id: scale_f,
            cond: do_norm,
            obj1: inv_ksum,
            obj2: cf1,
        },
        Qwen3SpirvInst::OpBranch(lbl_n_hdr),
        Qwen3SpirvInst::OpLabel(lbl_n_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_n,
            pairs: vec![(c0, lbl_k_merge), (n_next, lbl_n_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_n,
            lhs: phi_n,
            rhs: top_k,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_n_merge,
            cont: lbl_n_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_n,
            t: lbl_n_body,
            f: lbl_n_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_n_body),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: p_wn,
            base: var_wts,
            indexes: vec![c0, phi_n],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: v_wn,
            ptr: p_wn,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FMUL,
            result_type: id_f32,
            result_id: v_wn_s,
            lhs: v_wn,
            rhs: scale_f,
        },
        Qwen3SpirvInst::OpStore {
            ptr: p_wn,
            obj: v_wn_s,
        },
        Qwen3SpirvInst::OpBranch(lbl_n_cont),
        Qwen3SpirvInst::OpLabel(lbl_n_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: n_next,
            lhs: phi_n,
            rhs: c1,
        },
        Qwen3SpirvInst::OpBranch(lbl_n_hdr),
        Qwen3SpirvInst::OpLabel(lbl_n_merge),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Compile parametric NeoX RoPE + optional per-head RMSNorm + KV cache write
/// (`head_dim ∈ {64, 128}`, `apply_qk_norm ∈ {false, true}`).
///
/// Bindings: `0: X (f32[])`, `1: NormW (u32[] bf16, unused when apply_qk_norm=false)`, `2: Out (f32[])`
/// Push constants: `[pos, eps_bits, neg_ln_theta_div_halfdim_bits, out_offset]`
/// Dispatch: `(num_heads, 1, 1)` with `LocalSize = (32, 1, 1)`.
fn compile_rope_kv_impl(
    entry_name: &str,
    head_dim: u32,
    apply_qk_norm: bool,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if !matches!(head_dim, 64 | 128) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "unsupported RopeKv head_dim={head_dim} (expected 64 or 128)"
        )));
    }
    let pairs_per_lane = (head_dim / 64) as usize; // 1 pair for d=64, 2 pairs for d=128
    let elems_per_lane = pairs_per_lane * 2;
    let half_dim = head_dim / 2;

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(260);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_fn = g.id();
    let id_ra_f32 = g.id();
    let id_ra_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_u32 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_out = g.id();

    insts.push(Qwen3SpirvInst::OpCapability(CAP_SHADER));
    if apply_qk_norm {
        insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM));
        insts.push(Qwen3SpirvInst::OpCapability(
            CAP_GROUP_NON_UNIFORM_ARITHMETIC,
        ));
    }
    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_out],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 1, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wg_id,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    for (bind, var) in [var_x, var_w, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_f32,
            members: vec![id_ra_f32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_u32,
            members: vec![id_ra_u32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
    ]);

    let mut mk_u = |w: u32| emit_spirv_u32_const(&mut g, &mut insts, id_u32, w);
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c32 = mk_u(32);
    let c_half = mk_u(half_dim);
    let c_hdim = mk_u(head_dim);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf_inv_hd = g.id();
    insts.push(Qwen3SpirvInst::OpConstant {
        result_type: id_f32,
        result_id: cf_inv_hd,
        word: (1.0_f32 / (head_dim as f32)).to_bits(),
    });

    insts.extend([
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_wg_id,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_f32_st,
            result_id: var_out,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);

    let lbl_entry = g.id();
    let p_head = g.id();
    let head = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let h_off = g.id();
    let p_pos = g.id();
    let pos_u = g.id();
    let p_eps = g.id();
    let eps_u = g.id();
    let p_nlt = g.id();
    let nlt_u = g.id();
    let p_doff = g.id();
    let out_off = g.id();
    let eps_f = g.id();
    let nlt_f = g.id();
    let pos_f = g.id();
    let out_h_off = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_head,
            base: var_wg_id,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: head,
            ptr: p_head,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_lane,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: lane,
            ptr: p_lane,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: h_off,
            lhs: head,
            rhs: c_hdim,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_pos,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: pos_u,
            ptr: p_pos,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_eps,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: eps_u,
            ptr: p_eps,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_nlt,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: nlt_u,
            ptr: p_nlt,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_doff,
            base: var_pc,
            indexes: vec![c3],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: out_off,
            ptr: p_doff,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: eps_f,
            val: eps_u,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: nlt_f,
            val: nlt_u,
        },
        Qwen3SpirvInst::OpConvertUToF {
            result_type: id_f32,
            result_id: pos_f,
            val: pos_u,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: out_h_off,
            lhs: out_off,
            rhs: h_off,
        },
    ]);

    // Build NeoX local dims: for d=64: [lane, lane+32]; for d=128: [lane, lane+32, lane+64, lane+96]
    let mut dims = Vec::with_capacity(elems_per_lane);
    for p in 0..pairs_per_lane {
        let lo = if p == 0 {
            lane
        } else {
            emit_spirv_binary(&mut g, &mut insts, OP_IADD, id_u32, lane, c32)
        };
        dims.push(lo);
    }
    for p in 0..pairs_per_lane {
        let hi = g.id();
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: hi,
            lhs: dims[p],
            rhs: c_half,
        });
        dims.push(hi);
    }

    let mut xv = Vec::with_capacity(elems_per_lane);
    for &d in &dims {
        let xi = g.id();
        let ptr = g.id();
        let val = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: xi,
                lhs: h_off,
                rhs: d,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: ptr,
                base: var_x,
                indexes: vec![c0, xi],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: val,
                ptr,
            },
        ]);
        xv.push(val);
    }

    if apply_qk_norm {
        let mut ss = 0u32;
        for (i, &x_elem) in xv.iter().enumerate() {
            let sq = emit_spirv_binary(&mut g, &mut insts, OP_FMUL, id_f32, x_elem, x_elem);
            ss = if i == 0 {
                sq
            } else {
                emit_spirv_binary(&mut g, &mut insts, OP_FADD, id_f32, ss, sq)
            };
        }
        let tot_ss = g.id();
        let mean = g.id();
        let mean_eps = g.id();
        let inv_rms = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformFAdd {
                result_type: id_f32,
                result_id: tot_ss,
                exec_scope: c3,
                group_op: 0,
                val: ss,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: mean,
                lhs: tot_ss,
                rhs: cf_inv_hd,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: id_f32,
                result_id: mean_eps,
                lhs: mean,
                rhs: eps_f,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: inv_rms,
                ext_set: id_glsl,
                inst: GLSL_INVERSE_SQRT,
                operands: vec![mean_eps],
            },
        ]);
        let bf16 = Bf16LoadCtx {
            id_u32,
            id_f32,
            id_ptr_sb_u32,
            c0,
            c1,
            c4,
            c_hi_mask,
        };
        for i in 0..elems_per_lane {
            let w_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_w, dims[i]);
            let xn = g.id();
            let xw = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: id_f32,
                    result_id: xn,
                    lhs: xv[i],
                    rhs: inv_rms,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: id_f32,
                    result_id: xw,
                    lhs: xn,
                    rhs: w_val,
                },
            ]);
            xv[i] = xw;
        }
    }

    // NeoX half-split RoPE on each pair `(p, p + pairs_per_lane)` and store to Out
    for p in 0..pairs_per_lane {
        let d_lo = dims[p];
        let d_hi = dims[p + pairs_per_lane];
        let x_lo = xv[p];
        let x_hi = xv[p + pairs_per_lane];
        let df = g.id();
        let ex_arg = g.id();
        let inv_freq = g.id();
        let angle = g.id();
        let c_val = g.id();
        let s_val = g.id();
        let a1 = g.id();
        let a2 = g.id();
        let r_lo = g.id();
        let b1 = g.id();
        let b2 = g.id();
        let r_hi = g.id();
        let o_lo = g.id();
        let o_hi = g.id();
        let p_lo = g.id();
        let p_hi = g.id();
        insts.extend([
            Qwen3SpirvInst::OpConvertUToF {
                result_type: id_f32,
                result_id: df,
                val: d_lo,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: ex_arg,
                lhs: df,
                rhs: nlt_f,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: inv_freq,
                ext_set: id_glsl,
                inst: GLSL_EXP,
                operands: vec![ex_arg],
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: angle,
                lhs: pos_f,
                rhs: inv_freq,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: c_val,
                ext_set: id_glsl,
                inst: GLSL_COS,
                operands: vec![angle],
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: s_val,
                ext_set: id_glsl,
                inst: GLSL_SIN,
                operands: vec![angle],
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: a1,
                lhs: x_lo,
                rhs: c_val,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: a2,
                lhs: x_hi,
                rhs: s_val,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FSUB,
                result_type: id_f32,
                result_id: r_lo,
                lhs: a1,
                rhs: a2,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: b1,
                lhs: x_hi,
                rhs: c_val,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: b2,
                lhs: x_lo,
                rhs: s_val,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: id_f32,
                result_id: r_hi,
                lhs: b1,
                rhs: b2,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: o_lo,
                lhs: out_h_off,
                rhs: d_lo,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: p_lo,
                base: var_out,
                indexes: vec![c0, o_lo],
            },
            Qwen3SpirvInst::OpStore {
                ptr: p_lo,
                obj: r_lo,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: o_hi,
                lhs: out_h_off,
                rhs: d_hi,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: p_hi,
                base: var_out,
                indexes: vec![c0, o_hi],
            },
            Qwen3SpirvInst::OpStore {
                ptr: p_hi,
                obj: r_hi,
            },
        ]);
    }

    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);
    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Compile parametric 8-SIMDgroup FlashDecoding GQA attention for `head_dim ∈ {64, 128}`:
/// - `head_dim = 64`: `vec2` × 32 lanes = 64 dims (`ArrayStride = 8`), `kv_stride_vec = kv_stride >> 1`
/// - `head_dim = 128`: `vec4` × 32 lanes = 128 dims (`ArrayStride = 16`), `kv_stride_vec = kv_stride >> 2`
fn compile_gqa_flash_decode_impl(
    entry_name: &str,
    head_dim: u32,
    flash_splits: u32,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if !matches!(head_dim, 64 | 128) || !matches!(flash_splits, 4 | 8) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "unsupported FlashDecode head_dim={head_dim} flash_splits={flash_splits}"
        )));
    }
    let vec_elems = (head_dim / 32) as usize; // 2 for d=64, 4 for d=128
    let vec_stride_bytes = (vec_elems * 4) as u32;
    let vec_shift = (vec_elems as u32).trailing_zeros(); // 1 for vec2, 2 for vec4
    let splits = flash_splits as usize;

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(500);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec = g.id();
    let id_fn = g.id();
    let id_ra_vec = g.id();
    let id_sb_vec = g.id();
    let id_pc_st = g.id();

    let c_splits = g.id();
    let c_wgo_len = g.id();
    let id_arr_f_splits = g.id();
    let id_arr_v_wgo = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec_st = g.id();
    let id_ptr_sb_vec = g.id();
    let id_ptr_wg_f_arr = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_v_arr = g.id();
    let id_ptr_wg_v = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_q = g.id();
    let var_k = g.id();
    let var_v = g.id();
    let var_o = g.id();
    let var_wg_m = g.id();
    let var_wg_l = g.id();
    let var_wg_o = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_q, var_k, var_v, var_o, var_wg_m, var_wg_l,
                var_wg_o,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, flash_splits, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wg_id,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_vec,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![vec_stride_bytes],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_vec,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_vec,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    for (bind, var) in [var_q, var_k, var_v, var_o].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec,
            component: id_f32,
            count: vec_elems as u32,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c_splits,
            word: flash_splits,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c_wgo_len,
            word: flash_splits * 32,
        },
        Qwen3SpirvInst::OpTypeArray {
            result_id: id_arr_f_splits,
            element: id_f32,
            length_id: c_splits,
        },
        Qwen3SpirvInst::OpTypeArray {
            result_id: id_arr_v_wgo,
            element: id_vec,
            length_id: c_wgo_len,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_vec,
            element: id_vec,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_vec,
            members: vec![id_ra_vec],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_vec,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_vec,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f_arr,
            storage_class: SC_WORKGROUP,
            pointee: id_arr_f_splits,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f,
            storage_class: SC_WORKGROUP,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_v_arr,
            storage_class: SC_WORKGROUP,
            pointee: id_arr_v_wgo,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_v,
            storage_class: SC_WORKGROUP,
            pointee: id_vec,
        },
    ]);

    let mut mk_u = |w: u32| emit_spirv_u32_const(&mut g, &mut insts, id_u32, w);
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c5 = mk_u(5);
    let c_vshift = mk_u(vec_shift);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_slots: Vec<u32> = (0..flash_splits).map(&mut mk_u).collect();
    let c_sg_offs: Vec<u32> = (0..flash_splits).map(|s| mk_u(s * 32)).collect();
    let cf0 = g.id();
    let cf1 = g.id();
    let cf_neg_big = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf0,
            word: 0,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf1,
            word: 1.0_f32.to_bits(),
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf_neg_big,
            word: (-1.0e30_f32).to_bits(),
        },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_wg_id,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec_st,
            result_id: var_q,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec_st,
            result_id: var_k,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec_st,
            result_id: var_v,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec_st,
            result_id: var_o,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_f_arr,
            result_id: var_wg_m,
            storage_class: SC_WORKGROUP,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_f_arr,
            result_id: var_wg_l,
            storage_class: SC_WORKGROUP,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_v_arr,
            result_id: var_wg_o,
            storage_class: SC_WORKGROUP,
        },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_after_l0 = g.id();
    let lbl_sg0 = g.id();
    let lbl_done = g.id();

    let p_head = g.id();
    let head = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_seq = g.id();
    let seq_len = g.id();
    let p_kvs = g.id();
    let kv_stride = g.id();
    let p_gqa = g.id();
    let gqa_shift = g.id();
    let p_sc = g.id();
    let scale_u = g.id();
    let scale_f = g.id();
    let kv_stride_vec = g.id();
    let kv_head = g.id();
    let q_h_off = g.id();
    let q_idx = g.id();
    let kv_h_off = g.id();
    let kv_h_vec = g.id();
    let ptr_q = g.id();
    let qv = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_head,
            base: var_wg_id,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: head,
            ptr: p_head,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_lane,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: lane,
            ptr: p_lane,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_sg,
            base: var_lid,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: sg,
            ptr: p_sg,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_seq,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: seq_len,
            ptr: p_seq,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_kvs,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: kv_stride,
            ptr: p_kvs,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_gqa,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: gqa_shift,
            ptr: p_gqa,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_sc,
            base: var_pc,
            indexes: vec![c3],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: scale_u,
            ptr: p_sc,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: scale_f,
            val: scale_u,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: kv_stride_vec,
            lhs: kv_stride,
            rhs: c_vshift,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: kv_head,
            lhs: head,
            rhs: gqa_shift,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: q_h_off,
            lhs: head,
            rhs: c5,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: q_idx,
            lhs: q_h_off,
            rhs: lane,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: kv_h_off,
            lhs: kv_head,
            rhs: c5,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: kv_h_vec,
            lhs: kv_h_off,
            rhs: lane,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_vec,
            result_id: ptr_q,
            base: var_q,
            indexes: vec![c0, q_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_vec,
            result_id: qv,
            ptr: ptr_q,
        },
    ]);
    let mut qc = Vec::with_capacity(vec_elems);
    for c in 0..vec_elems {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_f32,
            result_id: id,
            composite: qv,
            index: c as u32,
        });
        qc.push(id);
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_t = g.id();
    let t_next = g.id();
    let phi_m = g.id();
    let m_next = g.id();
    let phi_l = g.id();
    let l_next = g.id();
    let phi_o: Vec<u32> = (0..vec_elems).map(|_| g.id()).collect();
    let o_next: Vec<u32> = (0..vec_elems).map(|_| g.id()).collect();
    let cmp_t = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_t,
            pairs: vec![(sg, lbl_entry), (t_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_m,
            pairs: vec![(cf_neg_big, lbl_entry), (m_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_l,
            pairs: vec![(cf0, lbl_entry), (l_next, lbl_cont)],
        },
    ]);
    for c in 0..vec_elems {
        insts.push(Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_o[c],
            pairs: vec![(cf0, lbl_entry), (o_next[c], lbl_cont)],
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_t,
            lhs: phi_t,
            rhs: seq_len,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_merge,
            cont: lbl_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_t,
            t: lbl_body,
            f: lbl_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let t_off = g.id();
    let kv_idx = g.id();
    let ptr_k = g.id();
    let kv = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: t_off,
            lhs: phi_t,
            rhs: kv_stride_vec,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: kv_idx,
            lhs: t_off,
            rhs: kv_h_vec,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_vec,
            result_id: ptr_k,
            base: var_k,
            indexes: vec![c0, kv_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_vec,
            result_id: kv,
            ptr: ptr_k,
        },
    ]);
    let mut partial = cf0;
    for (c, &q_elem) in qc.iter().enumerate() {
        let kc = g.id();
        let nxt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: id_f32,
                result_id: kc,
                composite: kv,
                index: c as u32,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: nxt,
                ext_set: id_glsl,
                inst: GLSL_FMA,
                operands: vec![q_elem, kc, partial],
            },
        ]);
        partial = nxt;
    }

    let dot_raw = g.id();
    let score = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let ptr_v = g.id();
    let vv = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd {
            result_type: id_f32,
            result_id: dot_raw,
            exec_scope: c3,
            group_op: 0,
            val: partial,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FMUL,
            result_type: id_f32,
            result_id: score,
            lhs: dot_raw,
            rhs: scale_f,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: m_next,
            ext_set: id_glsl,
            inst: GLSL_FMAX,
            operands: vec![phi_m, score],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FSUB,
            result_type: id_f32,
            result_id: dm,
            lhs: phi_m,
            rhs: m_next,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: alpha,
            ext_set: id_glsl,
            inst: GLSL_EXP,
            operands: vec![dm],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FSUB,
            result_type: id_f32,
            result_id: ds,
            lhs: score,
            rhs: m_next,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: p_val,
            ext_set: id_glsl,
            inst: GLSL_EXP,
            operands: vec![ds],
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: l_next,
            ext_set: id_glsl,
            inst: GLSL_FMA,
            operands: vec![phi_l, alpha, p_val],
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_vec,
            result_id: ptr_v,
            base: var_v,
            indexes: vec![c0, kv_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_vec,
            result_id: vv,
            ptr: ptr_v,
        },
    ]);
    for c in 0..vec_elems {
        let vc = g.id();
        let oa = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: id_f32,
                result_id: vc,
                composite: vv,
                index: c as u32,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FMUL,
                result_type: id_f32,
                result_id: oa,
                lhs: phi_o[c],
                rhs: alpha,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: o_next[c],
                ext_set: id_glsl,
                inst: GLSL_FMA,
                operands: vec![p_val, vc, oa],
            },
        ]);
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: t_next,
            lhs: phi_t,
            rhs: c_splits,
        },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let sg_sh5 = g.id();
    let wg_o_idx = g.id();
    let ov_pack = g.id();
    let ptr_wgo = g.id();
    let is_l0 = g.id();
    let ptr_wgm = g.id();
    let ptr_wgl = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: sg_sh5,
            lhs: sg,
            rhs: c5,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: wg_o_idx,
            lhs: sg_sh5,
            rhs: lane,
        },
        Qwen3SpirvInst::OpCompositeConstruct {
            result_type: id_vec,
            result_id: ov_pack,
            constituents: phi_o,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_v,
            result_id: ptr_wgo,
            base: var_wg_o,
            indexes: vec![wg_o_idx],
        },
        Qwen3SpirvInst::OpStore {
            ptr: ptr_wgo,
            obj: ov_pack,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_after_l0,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_l0,
            t: lbl_l0,
            f: lbl_after_l0,
        },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: ptr_wgm,
            base: var_wg_m,
            indexes: vec![sg],
        },
        Qwen3SpirvInst::OpStore {
            ptr: ptr_wgm,
            obj: phi_m,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: ptr_wgl,
            base: var_wg_l,
            indexes: vec![sg],
        },
        Qwen3SpirvInst::OpStore {
            ptr: ptr_wgl,
            obj: phi_l,
        },
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpControlBarrier {
            exec_scope: c2,
            mem_scope: c2,
            semantics: c_bar,
        },
    ]);

    let is_sg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_sg0,
            lhs: sg,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_done,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_sg0,
            t: lbl_sg0,
            f: lbl_done,
        },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    let mut m_vals = Vec::with_capacity(splits);
    let mut l_vals = Vec::with_capacity(splits);
    let mut m_max = cf_neg_big;
    for &cslot in &c_slots {
        let pm = g.id();
        let vm = g.id();
        let pl = g.id();
        let vl = g.id();
        let nm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f,
                result_id: pm,
                base: var_wg_m,
                indexes: vec![cslot],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: vm,
                ptr: pm,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f,
                result_id: pl,
                base: var_wg_l,
                indexes: vec![cslot],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: vl,
                ptr: pl,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: nm,
                ext_set: id_glsl,
                inst: GLSL_FMAX,
                operands: vec![m_max, vm],
            },
        ]);
        m_vals.push(vm);
        l_vals.push(vl);
        m_max = nm;
    }

    let mut l_tot = cf0;
    let mut o_tot = vec![cf0; vec_elems];
    for s in 0..splits {
        let diff = g.id();
        let w = g.id();
        let lt_n = g.id();
        let o_idx = if s == 0 {
            lane
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: id,
                lhs: c_sg_offs[s],
                rhs: lane,
            });
            id
        };
        let po = g.id();
        let vo = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FSUB,
                result_type: id_f32,
                result_id: diff,
                lhs: m_vals[s],
                rhs: m_max,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: w,
                ext_set: id_glsl,
                inst: GLSL_EXP,
                operands: vec![diff],
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: lt_n,
                ext_set: id_glsl,
                inst: GLSL_FMA,
                operands: vec![l_vals[s], w, l_tot],
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_wg_v,
                result_id: po,
                base: var_wg_o,
                indexes: vec![o_idx],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_vec,
                result_id: vo,
                ptr: po,
            },
        ]);
        l_tot = lt_n;
        for (c, o_slot) in o_tot.iter_mut().enumerate() {
            let oc = g.id();
            let on = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract {
                    result_type: id_f32,
                    result_id: oc,
                    composite: vo,
                    index: c as u32,
                },
                Qwen3SpirvInst::OpExtInst {
                    result_type: id_f32,
                    result_id: on,
                    ext_set: id_glsl,
                    inst: GLSL_FMA,
                    operands: vec![oc, w, *o_slot],
                },
            ]);
            *o_slot = on;
        }
    }

    let inv_l = g.id();
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode: OP_FDIV,
        result_type: id_f32,
        result_id: inv_l,
        lhs: cf1,
        rhs: l_tot,
    });
    let mut final_comps = Vec::with_capacity(vec_elems);
    for &ot in &o_tot {
        let scaled = g.id();
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FMUL,
            result_type: id_f32,
            result_id: scaled,
            lhs: ot,
            rhs: inv_l,
        });
        final_comps.push(scaled);
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct {
            result_type: id_vec,
            result_id: out_v,
            constituents: final_comps,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_vec,
            result_id: ptr_out,
            base: var_o,
            indexes: vec![c0, q_idx],
        },
        Qwen3SpirvInst::OpStore {
            ptr: ptr_out,
            obj: out_v,
        },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Compile parametric single-pass register-cached `vec4` RMSNorm for ANY `N % 512 == 0`
/// (e.g. `2048` -> 4 vec4/t, `2560` -> 5 vec4/t, `4096` -> 8 vec4/t, `5120` -> 10 vec4/t),
/// supporting both `Bf16` and `Fp16` weights!
fn compile_rmsnorm_reg_vec4_impl(
    entry_name: &str,
    weight_dtype: QuantScaleDtype,
    specialized_n: u32,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if specialized_n == 0 || !specialized_n.is_multiple_of(512) || specialized_n > 16_384 {
        return Err(TensorKernelError::SpirvValidation(format!(
            "specialized_n={specialized_n} must be a non-zero multiple of 512 <= 16384"
        )));
    }
    let vecs_per_thread = (specialized_n / 512) as usize; // 128 threads * 4 floats = 512/pass

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320 + vecs_per_thread * 48);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec2 = g.id();
    let id_uvec2 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_vec4 = g.id();
    let id_ra_uvec2 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_uvec2 = g.id();
    let id_pc_st = g.id();

    let c4 = g.id();
    let id_arr_f4 = g.id();
    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_sb_uvec2_st = g.id();
    let id_ptr_sb_uvec2 = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_f = g.id();

    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_y = g.id();
    let var_wg = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![var_lid, var_pc, var_x, var_w, var_y, var_wg],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![128, 1, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_vec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_uvec2,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_vec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_vec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_uvec2,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_uvec2,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    for (bind, var) in [var_x, var_w, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec2,
            component: id_f32,
            count: 2,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec2,
            component: id_u32,
            count: 2,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec4,
            component: id_f32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c4,
            word: 4,
        },
        Qwen3SpirvInst::OpTypeArray {
            result_id: id_arr_f4,
            element: id_f32,
            length_id: c4,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_vec4,
            element: id_vec4,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_uvec2,
            element: id_uvec2,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_vec4,
            members: vec![id_ra_vec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_uvec2,
            members: vec![id_ra_uvec2],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_vec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_vec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec2_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_uvec2,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec2,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_uvec2,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_arr,
            storage_class: SC_WORKGROUP,
            pointee: id_arr_f4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f,
            storage_class: SC_WORKGROUP,
            pointee: id_f32,
        },
    ]);

    let mut mk_u = |w: u32| emit_spirv_u32_const(&mut g, &mut insts, id_u32, w);
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c5 = mk_u(5);
    let c16 = mk_u(16);
    let c31 = mk_u(31);
    let c_strides: Vec<u32> = (0..vecs_per_thread)
        .map(|k| mk_u((k as u32) * 128))
        .collect();
    let c_slots4 = [c0, c1, c2, c3];
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant {
        result_type: id_f32,
        result_id: cf0,
        word: 0,
    });

    insts.extend([
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec4_st,
            result_id: var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_uvec2_st,
            result_id: var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec4_st,
            result_id: var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_arr,
            result_id: var_wg,
            storage_class: SC_WORKGROUP,
        },
    ]);

    let lbl_entry = g.id();
    let lbl_store_sg = g.id();
    let lbl_after_sg = g.id();

    let p_tid = g.id();
    let tid = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_eps = g.id();
    let eps_u = g.id();
    let eps_f = g.id();
    let lane = g.id();
    let sg_id = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_tid,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: tid,
            ptr: p_tid,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: n_val,
            ptr: p_n,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_eps,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: eps_u,
            ptr: p_eps,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: eps_f,
            val: eps_u,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lane,
            lhs: tid,
            rhs: c31,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: sg_id,
            lhs: tid,
            rhs: c5,
        },
    ]);

    let mut idxs = Vec::with_capacity(vecs_per_thread);
    let mut x_regs = Vec::with_capacity(vecs_per_thread);
    let mut ss = cf0;
    for (k, &stride_c) in c_strides.iter().enumerate() {
        let idx = if k == 0 {
            tid
        } else {
            emit_spirv_binary(&mut g, &mut insts, OP_IADD, id_u32, tid, stride_c)
        };
        let ptr_x = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_vec4,
                result_id: ptr_x,
                base: var_x,
                indexes: vec![c0, idx],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_vec4,
                result_id: xv,
                ptr: ptr_x,
            },
        ]);
        idxs.push(idx);
        let mut regs = [0u32; 4];
        for (c, slot) in regs.iter_mut().enumerate() {
            let xc = g.id();
            let ss_n = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract {
                    result_type: id_f32,
                    result_id: xc,
                    composite: xv,
                    index: c as u32,
                },
                Qwen3SpirvInst::OpExtInst {
                    result_type: id_f32,
                    result_id: ss_n,
                    ext_set: id_glsl,
                    inst: GLSL_FMA,
                    operands: vec![xc, xc, ss],
                },
            ]);
            *slot = xc;
            ss = ss_n;
        }
        x_regs.push(regs);
    }

    let sg_sum = g.id();
    let is_l0 = g.id();
    let p_wg_s = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd {
            result_type: id_f32,
            result_id: sg_sum,
            exec_scope: c3,
            group_op: 0,
            val: ss,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_after_sg,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_l0,
            t: lbl_store_sg,
            f: lbl_after_sg,
        },
        Qwen3SpirvInst::OpLabel(lbl_store_sg),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f,
            result_id: p_wg_s,
            base: var_wg,
            indexes: vec![sg_id],
        },
        Qwen3SpirvInst::OpStore {
            ptr: p_wg_s,
            obj: sg_sum,
        },
        Qwen3SpirvInst::OpBranch(lbl_after_sg),
        Qwen3SpirvInst::OpLabel(lbl_after_sg),
        Qwen3SpirvInst::OpControlBarrier {
            exec_scope: c2,
            mem_scope: c2,
            semantics: c_bar,
        },
    ]);

    let mut tot = cf0;
    for cslot in c_slots4 {
        let p_w = g.id();
        let v_w = g.id();
        let nxt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f,
                result_id: p_w,
                base: var_wg,
                indexes: vec![cslot],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_f32,
                result_id: v_w,
                ptr: p_w,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: id_f32,
                result_id: nxt,
                lhs: tot,
                rhs: v_w,
            },
        ]);
        tot = nxt;
    }
    let nf = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConvertUToF {
            result_type: id_f32,
            result_id: nf,
            val: n_val,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FDIV,
            result_type: id_f32,
            result_id: mean,
            lhs: tot,
            rhs: nf,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: mean_eps,
            lhs: mean,
            rhs: eps_f,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: inv_rms,
            ext_set: id_glsl,
            inst: GLSL_INVERSE_SQRT,
            operands: vec![mean_eps],
        },
    ]);

    for (k, &idx) in idxs.iter().enumerate() {
        let ptr_w = g.id();
        let wv = g.id();
        let w01 = g.id();
        let w23 = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_uvec2,
                result_id: ptr_w,
                base: var_w,
                indexes: vec![c0, idx],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: id_uvec2,
                result_id: wv,
                ptr: ptr_w,
            },
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: id_u32,
                result_id: w01,
                composite: wv,
                index: 0,
            },
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: id_u32,
                result_id: w23,
                composite: wv,
                index: 1,
            },
        ]);
        let w_floats = match weight_dtype {
            QuantScaleDtype::Bf16 => {
                let mut wf = [0u32; 4];
                for (c, (w_src, is_hi)) in [(w01, false), (w01, true), (w23, false), (w23, true)]
                    .into_iter()
                    .enumerate()
                {
                    let bits = g.id();
                    let val = g.id();
                    if is_hi {
                        insts.push(Qwen3SpirvInst::OpBinary {
                            opcode: OP_BITWISE_AND,
                            result_type: id_u32,
                            result_id: bits,
                            lhs: w_src,
                            rhs: c_hi_mask,
                        });
                    } else {
                        insts.push(Qwen3SpirvInst::OpBinary {
                            opcode: OP_SHIFT_LEFT_LOGICAL,
                            result_type: id_u32,
                            result_id: bits,
                            lhs: w_src,
                            rhs: c16,
                        });
                    }
                    insts.push(Qwen3SpirvInst::OpBitcast {
                        result_type: id_f32,
                        result_id: val,
                        val: bits,
                    });
                    wf[c] = val;
                }
                wf
            }
            QuantScaleDtype::Fp16 => {
                let p01 = g.id();
                let p23 = g.id();
                let f0 = g.id();
                let f1 = g.id();
                let f2 = g.id();
                let f3 = g.id();
                insts.extend([
                    Qwen3SpirvInst::OpExtInst {
                        result_type: id_vec2,
                        result_id: p01,
                        ext_set: id_glsl,
                        inst: GLSL_UNPACK_HALF_2X16,
                        operands: vec![w01],
                    },
                    Qwen3SpirvInst::OpExtInst {
                        result_type: id_vec2,
                        result_id: p23,
                        ext_set: id_glsl,
                        inst: GLSL_UNPACK_HALF_2X16,
                        operands: vec![w23],
                    },
                    Qwen3SpirvInst::OpCompositeExtract {
                        result_type: id_f32,
                        result_id: f0,
                        composite: p01,
                        index: 0,
                    },
                    Qwen3SpirvInst::OpCompositeExtract {
                        result_type: id_f32,
                        result_id: f1,
                        composite: p01,
                        index: 1,
                    },
                    Qwen3SpirvInst::OpCompositeExtract {
                        result_type: id_f32,
                        result_id: f2,
                        composite: p23,
                        index: 0,
                    },
                    Qwen3SpirvInst::OpCompositeExtract {
                        result_type: id_f32,
                        result_id: f3,
                        composite: p23,
                        index: 1,
                    },
                ]);
                [f0, f1, f2, f3]
            }
        };
        let mut y_comps = Vec::with_capacity(4);
        for (c, &wf) in w_floats.iter().enumerate() {
            let xs = g.id();
            let yc = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: id_f32,
                    result_id: xs,
                    lhs: x_regs[k][c],
                    rhs: inv_rms,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: id_f32,
                    result_id: yc,
                    lhs: xs,
                    rhs: wf,
                },
            ]);
            y_comps.push(yc);
        }
        let yv = g.id();
        let ptr_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeConstruct {
                result_type: id_vec4,
                result_id: yv,
                constituents: y_comps,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: id_ptr_sb_vec4,
                result_id: ptr_y,
                base: var_y,
                indexes: vec![c0, idx],
            },
            Qwen3SpirvInst::OpStore {
                ptr: ptr_y,
                obj: yv,
            },
        ]);
    }

    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);
    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Primary Noble Tensor-Schedule Compiler entry point: lowers any declarative `NobleTensorOp`
/// directly to a fail-closed validated SPIR-V 1.5 compute shader artifact.
pub fn compile_tensor_op(
    entry_name: &str,
    op: NobleTensorOp,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    match op {
        NobleTensorOp::QuantGemv { quant, schedule } => {
            compile_quant_gemv_impl(entry_name, quant, schedule, false)
        }
        NobleTensorOp::MoeGatheredQuantGemv { quant, schedule } => {
            compile_quant_gemv_impl(entry_name, quant, schedule, true)
        }
        NobleTensorOp::MoeTopKRouter { max_experts } => {
            compile_moe_topk_router_impl(entry_name, max_experts)
        }
        NobleTensorOp::RopeKv {
            head_dim,
            apply_qk_norm,
        } => compile_rope_kv_impl(entry_name, head_dim, apply_qk_norm),
        NobleTensorOp::GqaFlashDecode {
            head_dim,
            flash_splits,
        } => compile_gqa_flash_decode_impl(entry_name, head_dim, flash_splits),
        NobleTensorOp::RmsNormRegVec4 {
            weight_dtype,
            specialized_n,
        } => compile_rmsnorm_reg_vec4_impl(entry_name, weight_dtype, specialized_n),
    }
}

/// Compile a full model graph specification using the Borealis hardware cost model.
pub fn compile_model_plan(
    spec: &ModelGraphSpec,
    target: &BorealisTarget,
) -> Result<CompiledModelPlan, TensorKernelError> {
    let q_dim = spec.num_attention_heads * spec.head_dim;
    let qkv_schedule = select_gemv_schedule(q_dim, spec.hidden_size, target);
    let o_proj_schedule = select_gemv_schedule(spec.hidden_size, q_dim, target);
    let mlp_down_schedule = select_gemv_schedule(spec.hidden_size, spec.intermediate_size, target);
    let lm_head_schedule = select_gemv_schedule(spec.vocab_size, spec.hidden_size, target);

    let mut kernels = Vec::new();
    let mut emit = |name: &str, op: NobleTensorOp| -> Result<(), TensorKernelError> {
        let art = compile_tensor_op(name, op)?;
        kernels.push((art.entry_name, art.binary_bytes.len(), art.spirv_blake3));
        Ok(())
    };

    emit(
        "noble_compiled_qkv",
        NobleTensorOp::QuantGemv {
            quant: spec.quant,
            schedule: qkv_schedule,
        },
    )?;
    emit(
        "noble_compiled_o_proj",
        NobleTensorOp::QuantGemv {
            quant: spec.quant,
            schedule: o_proj_schedule,
        },
    )?;
    emit(
        "noble_compiled_lm_head",
        NobleTensorOp::QuantGemv {
            quant: spec.quant,
            schedule: lm_head_schedule,
        },
    )?;
    emit(
        "noble_compiled_rope_kv",
        NobleTensorOp::RopeKv {
            head_dim: spec.head_dim,
            apply_qk_norm: spec.apply_qk_norm,
        },
    )?;
    emit(
        "noble_compiled_gqa_flash",
        NobleTensorOp::GqaFlashDecode {
            head_dim: spec.head_dim,
            flash_splits: 8,
        },
    )?;
    if spec.hidden_size.is_multiple_of(512) {
        emit(
            "noble_compiled_rmsnorm",
            NobleTensorOp::RmsNormRegVec4 {
                weight_dtype: spec.quant.scale_dtype,
                specialized_n: spec.hidden_size,
            },
        )?;
    }
    if let Some(ne) = spec.num_experts {
        let moe_sched = select_gemv_schedule(spec.intermediate_size, spec.hidden_size, target);
        emit(
            "noble_compiled_moe_gemv",
            NobleTensorOp::MoeGatheredQuantGemv {
                quant: spec.quant,
                schedule: moe_sched,
            },
        )?;
        emit(
            "noble_compiled_moe_router",
            NobleTensorOp::MoeTopKRouter {
                max_experts: ne.max(64),
            },
        )?;
    }

    Ok(CompiledModelPlan {
        model_name: spec.model_name.clone(),
        target_name: target.name.to_string(),
        qkv_schedule,
        o_proj_schedule,
        mlp_down_schedule,
        lm_head_schedule,
        compiled_kernels: kernels,
    })
}

/// `arch_id = 30`: Single-source `.nssa.gpu` MoE Gathered Top-K Expert Q4 GEMV (`16-lane`, `gs=64`, `BF16`).
pub fn compile_borealis_moe_q4_gemv_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(30)
}

/// `arch_id = 31`: Compiler-emitted on-GPU Softmax + Top-K Expert Router (`max_experts = 256`).
pub fn compile_borealis_moe_topk_router_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_moe_topk_router_f32.nssa.gpu"
    ))
}

/// `arch_id = 32`: Compiler-emitted NeoX RoPE + KV write WITHOUT QK-Norm (`head_dim = 128`,
/// enabling Llama-3 / Qwen2.5 / Mistral architectures).
/// Compiled directly from `kernels/gpu/noble_rope_kv_nonorm_d128.nssa.gpu`.
pub fn compile_borealis_rope_kv_nonorm_d128() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_rope_kv_nonorm_d128.nssa.gpu"
    ))
}

/// `arch_id = 33`: Single-source `.nssa.gpu` Flash8 GQA Decode for `head_dim = 64` (`vec2` × 32 lanes).
pub fn compile_borealis_gqa_flash8_d64() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(33)
}

/// `arch_id = 34`: Single-source `.nssa.gpu` 1-pass register-cached `vec4` RMSNorm for `hidden_size = 4096`.
pub fn compile_borealis_rmsnorm_reg_vec4_4096_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(34)
}
